// This file is a part of Julia. License is MIT: https://julialang.org/license

// Keeps LLVM from breaking the drops that the borrow checker inserts.
//
// The borrow checker proves on typed Julia IR that an object is not used after it is dropped. LLVM
// does not know that proof, and it can break it: codegen marks loads from immutable fields and of
// the data pointer of a `Memory` as invariant, which permits LLVM to move them past any call,
// including the drop.
//
// OwnDropPreparePass takes away that permission, before any optimization, from the functions that
// have a drop. That has to happen first: an alias of the dropped object may come from a callee, such
// as `m` in `m = f(v); n = length(m); drop(v); use(n)`. Once LLVM has moved the load of the length
// past the drop, nothing in the function shows that this is a use of the dropped object.
//
// Other transformations remain, such as hoisting an allocation out of the loop that drops it. So
// once LLVM is done optimizing, and before the drops are lowered to calls of the runtime,
// OwnDropCheckPass looks for uses of each dropped object that can execute after the drop, and
// erases the drop if there are any. That leaks the object, but it is never unsound.
//
// The uses of an object that this finds are those through pointers that are derived from it within
// the function: by address computations, casts, phis and selects, or by loading an interior pointer
// (such as the data pointer of a `Memory`) from it. For a deep drop, this includes the fields of the
// object. References that LLVM cannot introduce, such as those that some callee returned, are up to
// the borrow checker.

#include "llvm-version.h"
#include "passes.h"

#include <llvm/ADT/BitVector.h>
#include <llvm/ADT/DenseMap.h>
#include <llvm/ADT/MapVector.h>
#include <llvm/ADT/SetVector.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/ADT/Statistic.h>
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/MDBuilder.h>
#include <llvm/IR/Module.h>
#include <llvm/Support/Debug.h>

#include "llvm-codegen-shared.h"
#include "llvm-pass-helpers.h"
#include "julia.h"
#include "julia_internal.h"
#include "julia_assert.h"

#define DEBUG_TYPE "own_drop_check"
STATISTIC(CheckedDrops, "Number of drops checked");
STATISTIC(ErasedDrops, "Number of drops erased since a use may follow");
STATISTIC(StrippedLoads, "Number of loads that lost their invariance");

using namespace llvm;

namespace {

struct OwnDropPrepare : public JuliaPassContext {
    bool runOnFunction(Function &F);
};

struct OwnDropCheck : public JuliaPassContext {
    bool runOnFunction(Function &F, DominatorTree &DT);
};

// Give up on a drop (and erase it) if more values than this are derived from the object
constexpr size_t MaxDerived = 4096;

// The analysis of a single drop
struct DropAnalysis {
    // How a value points to memory that the drop frees
    enum Level : uint8_t {
        Object, // into the dropped object
        Field, // only for a deep drop: into a field of the dropped object, or the data of it
    };

    const JuliaPassContext &pass;
    DominatorTree &DT;
    CallInst *drop;
    bool deep;
    MapVector<Value*, Level> derived;
    DenseMap<Value*, bool> backward_done;
    SmallVector<std::pair<Value*, bool>, 32> worklist; // the flag is whether to look at the operands
    bool gave_up = false;

    DropAnalysis(const JuliaPassContext &pass, DominatorTree &DT, CallInst *drop)
        : pass(pass), DT(DT), drop(drop), deep(drop->getCalledOperand() == pass.own_drop_deep_func)
    {}

    static bool isTracked(Type *T)
    {
        return T->isPointerTy() && T->getPointerAddressSpace() == AddressSpace::Tracked;
    }

    void add(Value *V, Level level, bool backward)
    {
        if (isa<Constant>(V) || isa<MetadataAsValue>(V) || isa<BasicBlock>(V) || isa<InlineAsm>(V))
            return;
        auto [it, inserted] = derived.insert({V, level});
        if (!inserted) {
            if (it->second <= level && !backward)
                return;
            if (it->second <= level && backward_done.lookup(V))
                return;
            it->second = std::min(it->second, level);
        }
        if (backward)
            backward_done[V] = true;
        if (derived.size() > MaxDerived)
            gave_up = true;
        worklist.push_back({V, backward});
    }

    // If `I` computes a pointer to the same object as one of its operands, add these operands
    // to `sources`. This is how an instruction is derived from another without accessing memory.
    void getSources(Instruction *I, SmallVectorImpl<Value*> &sources) const
    {
        if (auto PN = dyn_cast<PHINode>(I)) {
            append_range(sources, PN->incoming_values());
        }
        else if (auto SI = dyn_cast<SelectInst>(I)) {
            sources.push_back(SI->getTrueValue());
            sources.push_back(SI->getFalseValue());
        }
        else if (auto CB = dyn_cast<CallBase>(I)) {
            Value *callee = CB->getCalledOperand();
            if (callee && (callee == pass.gc_loaded_func || callee == pass.pointer_from_objref_func ||
                           callee == pass.pointer_to_objref_func || callee == pass.blackbox_func ||
                           callee == pass.gc_preserve_begin_func))
                append_range(sources, CB->args());
            else if (Value *V = CB->getReturnedArgOperand())
                sources.push_back(V);
            else if (auto II = dyn_cast<IntrinsicInst>(CB)) {
                // pure computations, such as `llvm.ptrmask`
                if (II->doesNotAccessMemory() && !II->getType()->isVoidTy())
                    append_range(sources, CB->args());
            }
        }
        else if (!I->mayReadOrWriteMemory() && !isa<CmpInst>(I) && !I->isTerminator() &&
                 !isa<AllocaInst>(I)) {
            // address computations, casts, integer arithmetic, aggregates, vectors, freeze
            append_range(sources, I->operands());
        }
    }

    // Whether loading `T` from memory at `level` gives a pointer to what the drop frees, and which
    bool loadedLevel(Type *T, Level level, Level &result) const
    {
        if (T->isVectorTy())
            T = T->getScalarType();
        if (T->isAggregateType()) {
            // look for the lowest level of any element
            bool any = false;
            for (Type *E : T->subtypes()) {
                Level l;
                if (loadedLevel(E, level, l)) {
                    result = any ? std::min(result, l) : l;
                    any = true;
                }
            }
            return any;
        }
        if (!T->isPointerTy())
            return false;
        if (isTracked(T)) {
            // Another object. A deep drop also frees it if it is a `Memory`, which cannot be known.
            if (!deep || level != Object)
                return false;
            result = Field;
            return true;
        }
        // An interior pointer
        result = deep && level == Object ? Field : level;
        return true;
    }

    // Whether the phi's incoming value `V` is a new object by the time of the drop, rather than the
    // one that the phi still holds, as in `x = phi(..., V); ...; V = f(); drop(x)`.
    // `V` must not be derived from another value.
    bool isRedefinedBeforeDrop(PHINode *PN, Value *V) const
    {
        auto def = dyn_cast<Instruction>(V);
        if (!def)
            return false;
        SmallVector<Value*, 4> sources;
        getSources(def, sources);
        if (!sources.empty() || isa<AllocaInst>(def))
            return false;
        if (auto LI = dyn_cast<LoadInst>(def)) {
            if (!isTracked(LI->getType()))
                return false;
        }
        return DT.dominates(PN, def) && DT.dominates(def, drop);
    }

    // Find all values that may point to memory that the drop frees, and uses of these
    void collect()
    {
        add(drop->getArgOperand(0), Object, true);
        SmallVector<Value*, 8> sources;
        while (!worklist.empty() && !gave_up) {
            auto [V, backward] = worklist.pop_back_val();
            Level level = derived.lookup(V);
            auto I = dyn_cast<Instruction>(V);
            if (backward && I) {
                sources.clear();
                getSources(I, sources);
                bool arithmetic = isa<BinaryOperator>(I);
                for (Value *S : sources) {
                    if (auto PN = dyn_cast<PHINode>(I)) {
                        if (isRedefinedBeforeDrop(PN, S))
                            continue;
                    }
                    // the index or offset is not a pointer to the object
                    if (auto GEP = dyn_cast<GetElementPtrInst>(I)) {
                        if (S != GEP->getPointerOperand())
                            continue;
                    }
                    if (arithmetic && !isa<PtrToIntInst>(S))
                        continue;
                    add(S, level, true);
                }
                if (auto LI = dyn_cast<LoadInst>(I)) {
                    if (isTracked(LI->getType())) {
                        // LLVM may have several copies of an invariant load
                        if (LI->hasMetadata(LLVMContext::MD_invariant_load)) {
                            for (User *U : LI->getPointerOperand()->users()) {
                                auto LI2 = dyn_cast<LoadInst>(U);
                                if (LI2 && LI2->getType() == LI->getType() && LI2->getFunction() == LI->getFunction() &&
                                    LI2->hasMetadata(LLVMContext::MD_invariant_load))
                                    add(LI2, level, false);
                            }
                        }
                    }
                    else if (LI->getType()->isPointerTy()) {
                        // The data belongs to the object that the pointer is loaded from
                        Value *base = LI->getPointerOperand()->stripInBoundsOffsets();
                        if (!isa<AllocaInst>(getUnderlyingObject(base)))
                            add(LI->getPointerOperand(), level, true);
                    }
                }
            }
            for (User *U : V->users()) {
                auto UI = dyn_cast<Instruction>(U);
                if (!UI)
                    continue;
                Level loaded;
                if (auto LI = dyn_cast<LoadInst>(UI)) {
                    if (loadedLevel(LI->getType(), level, loaded))
                        add(LI, loaded, false);
                    continue;
                }
                if (auto SI = dyn_cast<StoreInst>(UI)) {
                    // LLVM forwards what is stored to the loads of it
                    Value *stored = SI->getValueOperand();
                    if (deep && level == Object && SI->getPointerOperand() == V &&
                        loadedLevel(stored->getType(), level, loaded))
                        add(stored, loaded, true);
                    continue;
                }
                sources.clear();
                getSources(UI, sources);
                if (is_contained(sources, V))
                    add(UI, level, false);
            }
        }
    }

    // Whether `I` accesses memory through its operand `V`, or passes it on, or might
    bool isUse(Instruction *I, Value *V) const
    {
        if (isa<PHINode>(I) || isa<SelectInst>(I) || isa<CmpInst>(I))
            return false;
        if (auto CB = dyn_cast<CallBase>(I)) {
            Value *callee = CB->getCalledOperand();
            // these don't access the object, or nothing depends on it
            if (callee && (callee == pass.gc_loaded_func || callee == pass.pointer_from_objref_func ||
                           pass.isWriteBarrierFunc(callee)))
                return false;
            if (auto II = dyn_cast<IntrinsicInst>(CB)) {
                if (II->isAssumeLikeIntrinsic() || isa<DbgInfoIntrinsic>(II))
                    return false;
                if (II->getIntrinsicID() != Intrinsic::not_intrinsic && II->doesNotAccessMemory() &&
                    !II->getType()->isVoidTy())
                    return false;
            }
            return true;
        }
        // also a `ret` or a `switch`
        return I->mayReadOrWriteMemory() || I->isTerminator();
    }

    // Whether there may be a use of the object after the drop
    bool hasUseAfterDrop()
    {
        collect();
        if (gave_up)
            return true;
        // What happens in each block to the values that point to the dropped object, in order.
        // At the drop, that may be true for all of the values above. From there on, whether it is
        // true for a value after it is computed again depends on what it is computed from.
        DenseMap<Value*, unsigned> index;
        for (auto &entry : derived)
            index.insert({entry.first, index.size()});
        struct BlockInfo {
            SmallVector<PHINode*, 2> phis; // derived ones
            SmallSetVector<Instruction*, 8> insts; // derived ones, and users
        };
        DenseMap<BasicBlock*, BlockInfo> blocks;
        for (auto &entry : derived) {
            if (auto PN = dyn_cast<PHINode>(entry.first))
                blocks[PN->getParent()].phis.push_back(PN);
            else if (auto I = dyn_cast<Instruction>(entry.first))
                blocks[I->getParent()].insts.insert(I);
            for (User *U : entry.first->users()) {
                auto I = dyn_cast<Instruction>(U);
                if (I && !isa<PHINode>(I))
                    blocks[I->getParent()].insts.insert(I);
            }
        }
        for (auto &entry : blocks) {
            auto insts = entry.second.insts.takeVector();
            llvm::sort(insts, [](Instruction *a, Instruction *b) { return a->comesBefore(b); });
            entry.second.insts.insert(insts.begin(), insts.end());
        }
        SmallVector<Value*, 8> sources;
        // returns true if there is a use
        auto transfer = [&](BasicBlock *BB, BitVector &state, Instruction *after) {
            auto it = blocks.find(BB);
            if (it == blocks.end())
                return false;
            for (Instruction *I : it->second.insts) {
                if (after && (I == after || I->comesBefore(after)))
                    continue;
                for (Value *V : I->operands()) {
                    auto found = index.find(V);
                    if (found != index.end() && state.test(found->second) && isUse(I, V)) {
                        LLVM_DEBUG(dbgs() << "  use after drop: " << *I << "\n");
                        return true;
                    }
                }
                auto self = index.find(I);
                if (self == index.end())
                    continue;
                // any load of a dropped object would have been a use
                sources.clear();
                getSources(I, sources);
                state[self->second] = any_of(sources, [&](Value *V) {
                    auto found = index.find(V);
                    return found != index.end() && state.test(found->second);
                });
            }
            return false;
        };
        DenseMap<BasicBlock*, BitVector> entry_states;
        SetVector<BasicBlock*> pending;
        auto propagate = [&](BasicBlock *BB, const BitVector &state) {
            if (state.none())
                return;
            SmallPtrSet<BasicBlock*, 4> seen;
            for (BasicBlock *succ : successors(BB)) {
                if (!seen.insert(succ).second)
                    continue;
                BitVector next = state;
                auto it = blocks.find(succ);
                if (it != blocks.end()) {
                    for (PHINode *PN : it->second.phis) {
                        auto found = index.find(PN->getIncomingValueForBlock(BB));
                        next[index.lookup(PN)] = found != index.end() && state.test(found->second);
                    }
                }
                auto [entry, inserted] = entry_states.insert({succ, next});
                if (!inserted) {
                    if (!next.test(entry->second))
                        continue; // no new values
                    entry->second |= next;
                }
                pending.insert(succ);
            }
        };
        BitVector state(index.size(), true);
        if (transfer(drop->getParent(), state, drop))
            return true;
        propagate(drop->getParent(), state);
        while (!pending.empty()) {
            BasicBlock *BB = pending.pop_back_val();
            BitVector state = entry_states.lookup(BB);
            if (transfer(BB, state, nullptr))
                return true;
            propagate(BB, state);
        }
        return false;
    }
};

bool OwnDropPrepare::runOnFunction(Function &F)
{
    initAll(*F.getParent());
    if (!own_drop_func && !own_drop_deep_func && !own_drop_memory_func)
        return false;
    bool has_drop = any_of(instructions(F), [&](Instruction &I) {
        auto CI = dyn_cast<CallInst>(&I);
        return CI && isOwnDropFunc(CI->getCalledOperand());
    });
    if (!has_drop)
        return false;
    SmallVector<CallInst*, 0> typeofs;
    for (auto &I : instructions(F)) {
        if (Value *ptr = getLoadStorePointerOperand(&I)) {
            // not on the heap
            if (isa<GlobalValue>(ptr->stripInBoundsOffsets()))
                continue;
        }
        if (removeInvariance(I))
            ++StrippedLoads;
        auto CI = dyn_cast<CallInst>(&I);
        if (CI && typeof_func && CI->getCalledOperand() == typeof_func)
            typeofs.push_back(CI);
    }
    // `julia.typeof` claims not to access memory, but it will load the header of the object. LLVM
    // assumes that a call with an operand bundle that it does not know reads any memory.
    for (CallInst *CI : typeofs) {
        OperandBundleDef reads("julia.reads_header", ArrayRef<Value*>());
        CallInst *NewCI = CallInst::Create(CI, {reads}, CI->getIterator());
        NewCI->takeName(CI);
        CI->replaceAllUsesWith(NewCI);
        CI->eraseFromParent();
    }
    return true;
}

bool OwnDropCheck::runOnFunction(Function &F, DominatorTree &DT)
{
    initAll(*F.getParent());
    if (!own_drop_func && !own_drop_deep_func && !own_drop_memory_func)
        return false;
    SmallVector<CallInst*, 0> drops;
    for (auto &BB : F) {
        for (auto &I : BB) {
            auto CI = dyn_cast<CallInst>(&I);
            if (CI && isOwnDropFunc(CI->getCalledOperand()))
                drops.push_back(CI);
        }
    }
    if (drops.empty())
        return false;
    bool any_left = false;
    for (CallInst *drop : drops) {
        ++CheckedDrops;
        LLVM_DEBUG(dbgs() << "checking " << *drop << " in " << F.getName() << "\n");
        if (isa<Constant>(drop->getArgOperand(0)) || !DT.isReachableFromEntry(drop->getParent()) ||
            DropAnalysis(*this, DT, drop).hasUseAfterDrop()) {
            ++ErasedDrops;
            drop->eraseFromParent();
        }
        else {
            any_left = true;
        }
    }
    if (!any_left)
        return true;
    // Most of these are gone already, but passes may have added some since OwnDropPreparePass
    for (auto &BB : F) {
        for (auto &I : BB) {
            if (removeInvariance(I))
                ++StrippedLoads;
        }
    }
    return true;
}

} // anonymous namespace

bool removeInvariance(Instruction &I)
{
    bool changed = false;
    if (I.getMetadata(LLVMContext::MD_invariant_load)) {
        I.setMetadata(LLVMContext::MD_invariant_load, nullptr);
        changed = true;
    }
    if (MDNode *TBAA = I.getMetadata(LLVMContext::MD_tbaa)) {
        MDNode *MutableTBAA = TBAA->getNumOperands() < 3 ? TBAA :
            MDBuilder(I.getContext()).createMutableTBAAAccessTag(TBAA);
        if (MutableTBAA != TBAA) {
            I.setMetadata(LLVMContext::MD_tbaa, MutableTBAA);
            changed = true;
        }
    }
    return changed;
}

PreservedAnalyses OwnDropPreparePass::run(Function &F, FunctionAnalysisManager &AM)
{
    if (!OwnDropPrepare().runOnFunction(F))
        return PreservedAnalyses::all();
#ifdef JL_VERIFY_PASSES
    assert(!verifyLLVMIR(F));
#endif
    PreservedAnalyses PA;
    PA.preserveSet<CFGAnalyses>();
    return PA;
}

PreservedAnalyses OwnDropCheckPass::run(Function &F, FunctionAnalysisManager &AM)
{
    if (!OwnDropCheck().runOnFunction(F, AM.getResult<DominatorTreeAnalysis>(F)))
        return PreservedAnalyses::all();
#ifdef JL_VERIFY_PASSES
    assert(!verifyLLVMIR(F));
#endif
    PreservedAnalyses PA;
    PA.preserveSet<CFGAnalyses>();
    return PA;
}
