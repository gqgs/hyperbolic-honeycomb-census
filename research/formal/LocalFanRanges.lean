import LocalFanTrace

namespace Census.LocalFanTrace
theorem check_block (f : Nat→Bool) (a n : Nat) (h : ∀ t : Fin n, f (a+t.val)=true)
    (i : Nat) (lo : a≤i) (hi : i<a+n) : f i=true := by
  let k : Fin n := ⟨i-a,by omega⟩
  have e : a+k.val=i := by dsimp [k]; omega
  exact e ▸ h k

theorem check_join (f : Nat→Bool) (a b c : Nat)
    (u : ∀ i, a≤i → i<b → f i=true) (v : ∀ i, b≤i → i<c → f i=true) :
    ∀ i, a≤i → i<c → f i=true := by
  intro i l r
  by_cases h : i<b
  · exact u i l h
  · exact v i (Nat.le_of_not_gt h) r

theorem root_complete {d : Data} (last root : Nat)
    (check : ∀ j,0≤j → j<last+1 → legal d j=true) (first : (d.node last).mask=2^root)
    {v : Nat → Prop} (M : Model d v) (h : v root) : Found d v := by
  apply node_sound M last (fun j hj => check j (Nat.zero_le _) (by omega))
  rw [first]
  intro j bit
  obtain rfl : root=j := by simpa [Nat.testBit_two_pow,eq_comm] using bit
  exact h
end Census.LocalFanTrace
