import P05MixedReduction
import P05MixedPreimages

namespace Census.P05Mixed

/-- The complete set of 13,840 proposed keys and the mixed seed are preserved
under both original chart generators. -/
theorem checkedClosure : MixedOrbit.Closed seeds keys 13840 :=
  closedOf (fun i => keyTest_at i (Nat.zero_le _))

/-- Every finite word in the checked original relabelings carries a hypothetical
missing marking to another such marking, with all 528 option bits transported. -/
theorem missing_preserved (m : Nat) (anyMissing : MixedOrbit.Bad seeds keys 13840 m)
    (word : List Nat) :
    ∃ v, MixedOrbit.Bad seeds keys 13840 v ∧
      ∀ i<528, v.testBit (MixedOrbit.move word i)=m.testBit i :=
  MixedOrbit.transport checkedClosure anyMissing word

#print axioms checkedClosure
#print axioms missing_preserved
end Census.P05Mixed
