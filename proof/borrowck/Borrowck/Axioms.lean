import Borrowck.Corollaries
import Borrowck.Examples
/-! # The main theorems and what they depend on

Expected: at most `propext`, `Classical.choice` and `Quot.sound` everywhere. The `#guard_msgs` make the build
fail otherwise. -/
open Borrowck

/-- info: 'Borrowck.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_sound
/-- info: 'Borrowck.frames_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frames_live
#print axioms freed_only_by_drop
#print axioms trace_unsafe
#print axioms trace_rejected

#print axioms Examples.good_ok
#print axioms Examples.good_frees
#print axioms Examples.goodDeep_ok
#print axioms Examples.goodRec_ok
#print axioms Examples.throwing_ok
#print axioms Examples.callback_ok
#print axioms Examples.callback_frees
#print axioms Examples.leaky_ok
#print axioms Examples.leaky_leaks
#print axioms Examples.useAfterDrop_rejected
#print axioms Examples.doubleDrop_rejected
#print axioms Examples.escapedDrop_rejected
#print axioms Examples.aliasedDrop_rejected
#print axioms Examples.containedDrop_rejected
#print axioms Examples.calleeDrops_rejected
#print axioms Examples.lyingRec_rejected
#print axioms Examples.ce1_rejected
#print axioms Examples.ce2_rejected
#print axioms Examples.ce3_rejected
#print axioms Examples.ce4a_rejected
#print axioms Examples.ce4b_rejected
#print axioms Examples.ce4c_rejected
#print axioms Examples.ce4d_rejected
#print axioms Examples.ce6_rejected
#print axioms Examples.ce9_rejected
#print axioms Examples.ce10_rejected
#print axioms Examples.ce11_rejected
#print axioms Examples.ok1_ok
#print axioms Examples.ok9_ok
#print axioms Examples.ok10_ok

#check @check_sound
#print Safe
