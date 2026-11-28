import trivial_search_compact

namespace Census.TrivialCompact
open TrivialMask BitRup.Sparse

theorem equality_of_rowOK {p : Problem} (good : Good p) {ids : List Nat} {b : Nat}
    (sol : ids∈fullSolutions p) (row : rowOK p b=true) (h : below b (mask ids)=true) : mask ids=b := by
  apply exact_of_meets good _ sol h
  intro r hr
  have c := beq_iff_eq.mp (List.all_eq_true.mp row r hr)
  obtain ⟨a,one⟩ := List.length_eq_one_iff.mp
    (show (r.filter b.testBit).length=1 by simpa [List.countP_eq_length_filter] using c)
  exact ⟨a,List.mem_filter.mp (one ▸ (by simp : a∈[a]))⟩

theorem singleOutside {p : Problem} (good : Good p) {ids : List Nat} {b : Nat}
    (sol : ids∈fullSolutions p) (row : rowOK p b=true) (ne : mask ids≠b) :
    Outside (fun _ => b) 1 ids := fun _ _ inc => ne (equality_of_rowOK good sol row inc)

theorem unitPositive {ids : List Nat} {i : Nat} (sel : i∈ids) :
    Satisfies (mask ids).testBit [2*i+1] := by
  refine ⟨2*i+1,by simp,?_⟩
  have a : (2*i+1)/2=i := by omega
  have b : (2*i+1)%2=1 := by omega
  simp [BitRup.Lit,a,b,sel]

theorem count_unique {p : Problem} (good : Good p) {seed b : Nat}
    (includesSeed : below seed b=true) (hits : rowOK p b=true) (accepted : leaf p b=1)
    (unique : ∀ ids, Subproblem p seed ids → mask ids=b) : count p seed=1 := by
  have eq : count p seed = count p b := by
    apply List.countP_congr
    intro ids sol
    constructor
    · intro h
      rw [unique ids ⟨sol,h⟩]
      simp [below]
    · intro h
      exact (below_iff _ _).mpr fun j bit => (below_iff _ _).mp h j ((below_iff _ _).mp includesSeed j bit)
  exact eq.trans ((terminal p good b hits).trans accepted)

def segment (f : Nat → Bool) (lo len : Nat) := (List.range len).all fun j => f (lo+j)
theorem segment_join {f : Nat → Bool} {lo a b : Nat}
    (one : segment f lo a = true) (two : segment f (lo+a) b=true) : segment f lo (a+b)=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h:=List.mem_range.mp hj
  by_cases lt : j<a
  · exact List.all_eq_true.mp one j (List.mem_range.mpr lt)
  · have right := List.all_eq_true.mp two (j-a) (List.mem_range.mpr (by omega))
    simpa only [show lo+a+(j-a)=lo+j by omega] using right

end Census.TrivialCompact
