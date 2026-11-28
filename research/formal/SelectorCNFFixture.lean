import SelectorCNFChecker
import Fixture
import Tables

-- Generated from the exact archived core and the independent endpoint fixture.
namespace Census.SelectorCNF.FixtureBridge
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def names : Array (Array Var) := #[
  #[.base (.option 0),.base (.option 1),.base (.option 2),.base (.option 3),.base (.option 4),.base (.option 5),.base (.option 6),.base (.option 7),.base (.option 8),.base (.option 9),.base (.option 10),.base (.option 11),.base (.option 12),.base (.option 13),.base (.option 14),.base (.option 15),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.initial [(.option 2)],.initial [(.option 2),(.option 11)],.base (.option 0),.base (.option 0),.initial [(.option 1)],.initial [(.option 1),(.option 2)],.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 6 3),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 15 47),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 18 29),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 26 19),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 27 18),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 40 9),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.second 43 48),.base (.option 0),.base (.option 0),.base (.second 44 3),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 3 18),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 6 18),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 15 40),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 18 44),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 26 43),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 27 44),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 36 43),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 37 44),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.half 40 47),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.initial [(.half 3 18)],.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.initial [(.half 3 40),(.half 6 40),(.half 15 40)],.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.initial [(.half 8 43),(.half 19 43),(.half 26 43)],.initial [(.half 8 43),(.half 19 43),(.half 26 43),(.half 28 43)],.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0)],
  #[.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.base (.option 0),.initial [(.half 9 44),(.half 18 44)],.initial [(.half 9 44),(.half 18 44),(.half 27 44)],.initial [(.half 9 44),(.half 18 44),(.half 27 44),(.half 29 44)]]]
def naming (i : Nat) : Var := (names[i/32]!)[i%32]!
def bans : List (List Nat) := [[0,1,4,6,10,11,14,15],[0,2,4,6,9,14,15]]
def rules : List Rule := [
  .row 37,
  .row 27,
  .row 17,
  .row 42,
  .insert (.row 42) [] 2,
  .carry (.row 42) [2] 11,
  .clash (.row 42) [2,11] 12,
  .row 6,
  .row 55,
  .row 11,
  .insert (.row 11) [] 1,
  .insert (.row 11) [1] 2,
  .carry (.row 11) [1] 2,
  .clash (.row 11) [1,2] 3,
  .row 50,
  .hexStart 6 29 3 0 7,
  .triangle 10 54 10 3 3,
  .hexStart 15 9 47 4 2,
  .hexStart 18 6 29 7 0,
  .triangle 21 17 21 5 4,
  .hexStart 26 4 19 6 0,
  .hexStart 27 3 18 6 0,
  .triangle 34 38 34 9 11,
  .triangle 35 16 20 8 4,
  .triangle 39 10 35 2 2,
  .hexStart 40 15 9 2 4,
  .hexStart 43 52 48 14 12,
  .hexStart 44 27 3 13 6,
  .hexEnd 6 3 18 0,
  .hexEnd 15 47 40 13,
  .hexEnd 18 29 3 7,
  .hexEnd 26 19 43 6,
  .hexEnd 27 18 44 6,
  .hexEnd 40 9 47 2,
  .hexEnd 43 48 36 14,
  .hexEnd 44 3 18 0,
  .insert (.half 18) [] 3,
  .clash (.half 18) [3] 6,
  .insert (.half 40) [3,6] 15,
  .clash (.half 40) [3,6,15] 47,
  .insert (.half 43) [8,19] 26,
  .carry (.half 43) [8,19,26] 28,
  .clash (.half 43) [8,19,26,28] 36,
  .insert (.half 44) [9] 18,
  .clash (.half 44) [9,18] 27,
  .insert (.half 44) [9,18] 27,
  .carry (.half 44) [9,18,27] 29,
  .clash (.half 44) [9,18,27,29] 37,
  .block [0,1,4,6,10,11,14,15],
  .block [0,2,4,6,9,14,15]]
theorem core_checked : Certified p0_0 bans naming Census.Fixture.core := by
  apply certified_of_zip (rules:=rules) <;> decide +kernel
theorem fixture_clean : PositiveSearch.clean p0_0 = true := by decide +kernel
theorem fixture_coherent : coherent p0_0 = true := by decide +kernel
theorem fixture_exhaustive {ids : List Nat} (hv : valid p0_0 ids = true) :
    ∃ b ∈ bans, ∀ i ∈ b, i ∈ ids :=
  blocked_complete fixture_clean fixture_coherent core_checked Census.Fixture.core_unsat hv
theorem bans_valid : bans.all (valid p0_0) = true := by decide +kernel
/-- Both rows are valid, and every valid selector has the same complete
endpoint map on all 56 flags as one of these two independently recorded rows. -/
theorem fixture_endpoints {ids : List Nat} {e : Nat} (he : assembled p0_0 ids = some e)
    (hv : validEnd p0_0 e = true) : ∃ b ∈ bans, ∃ v, assembled p0_0 b = some v ∧
      validEnd p0_0 v = true ∧ ∀ x < p0_0.n, slot e x = slot v x := by
  let m : Model p0_0 ids e := ⟨fixture_clean,fixture_coherent,he,hv⟩
  obtain ⟨b,hb,sub⟩ := fixture_exhaustive (ids:=ids) (by simpa [valid,he] using hv)
  obtain ⟨v,t⟩ := model_of_valid fixture_clean fixture_coherent (List.all_eq_true.mp bans_valid b hb)
  exact ⟨b,hb,v,t.assembly,t.closes,equal_lanes_of_block m t sub⟩
#print axioms fixture_exhaustive
#print axioms fixture_endpoints
end Census.SelectorCNF.FixtureBridge
