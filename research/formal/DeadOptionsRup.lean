import DeadOptions

namespace Census.DeadOptions
open PositiveSearch TrivialMask TrivialChain TrivialCompact BitRup BitRup.Sparse

/-- Kernel-level clause elimination. The concrete proof chooses one of these
two branches for each literal; clause permutations are never implicit. -/
theorem discard {a c k} {P : Prop} (no : ¬Lit a k) (tail : Satisfies a c → P) :
    Satisfies a (k::c) → P := by
  rintro ⟨j,m,lj⟩
  rcases List.mem_cons.mp m with rfl | hj
  · exact (no lj).elim
  · exact tail ⟨j,hj,lj⟩

theorem keep {a c k} (tail : Satisfies a c → Lit a k) : Satisfies a (k::c) → Lit a k := by
  rintro ⟨j,m,lj⟩
  rcases List.mem_cons.mp m with rfl | hj
  · exact lj
  · exact tail ⟨j,hj,lj⟩

theorem empty {a} {P : Prop} : Satisfies a [] → P := by
  rintro ⟨_,h,_⟩
  exact (List.not_mem_nil h).elim

theorem opposite {a k} (lit : Lit a k) : ¬Lit a (BitRup.flip k) := by
  have q : k%2<2 := Nat.mod_lt _ (by decide)
  by_cases even : k%2=0
  · have d : (k+1)/2=k/2 := by omega
    have odd : (k+1)%2=1 := by omega
    simp [Lit,BitRup.flip,even,d,odd] at lit ⊢
    simpa using lit
  · have d : (k-1)/2=k/2 := by omega
    have zero : (k-1)%2=0 := by omega
    have odd : k%2=1 := by omega
    simp [Lit,BitRup.flip,d,odd,zero] at lit ⊢
    simpa using lit

theorem single_clause {ids : List Nat} {i : Nat} (absent : i ∉ ids) :
    Satisfies (mask ids).testBit [2*i] := by
  exact ⟨_,List.mem_singleton_self _,by simp [Lit,absent]⟩

theorem from_clause {ids : List Nat} {i : Nat} (sat : Satisfies (mask ids).testBit [2*i]) :
    i ∉ ids := by
  obtain ⟨k,mem,lit⟩ := sat
  obtain rfl := List.mem_singleton.mp mem
  simpa [Lit] using lit

theorem geometric {p : Problem} (hc : clean p=true) (good : Good p) (index : Index)
    (rep : Represents p index) (raw : List Nat) (hint : Hint)
    (h : check p index (fun _ => 0) 0 raw hint=true) {ids : List Nat}
    (sol : ids∈fullSolutions p) : Satisfies (mask ids).testBit raw :=
  clause_sound p hc good index rep (fun _ => 0) 0 ids sol
    (fun b hb => (Nat.not_lt_zero b hb).elim) raw hint h

#print axioms geometric
end Census.DeadOptions
