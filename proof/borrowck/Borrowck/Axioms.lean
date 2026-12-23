import Borrowck.Soundness
/-! The build fails if the main theorem depends on anything but the usual axioms of Lean: no `sorry`, and no compiler
(`Lean.ofReduceBool`) in the trusted base. -/

/-- info: 'Borrowck.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Borrowck.check_sound
