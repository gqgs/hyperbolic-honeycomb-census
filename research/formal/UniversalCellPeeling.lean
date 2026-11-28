import UniversalCellTarget

/-! A word-level marking theorem for any omitted rank. Each non-tree
edge is justified by a relator whose remaining path uses strictly lower
edge depths. No topological recognition of an abstract surface is needed. -/
namespace Census.UniversalCell.Peeling

variable {I S : Type*}
def lighter (next : Fin 4 → I → I) (depth : I → Fin 4 → Nat) (missing : Fin 4)
    (l : Nat) (i : I) : List (Fin 4) → Prop
  | [] => True
  | r::w => r≠missing ∧ depth i r<l ∧ lighter next depth missing l (next r i) w

/-- A closed target relator is needed only where it is actually used;
the root type or other finite features may determine that relation. -/
theorem mark (next : Fin 4 → I → I) (rank : Fin 4 → S → S)
    (inv : ∀ r, Function.Involutive (rank r)) (missing : Fin 4)
    (q : S) (word : I → List (Fin 4)) (depth : I → Fin 4 → Nat)
    (edges : ∀ i r, r≠missing →
      (word (next r i)=word i++[r]) ∨ (word i=word (next r i)++[r]) ∨
      ∃ detour : List (Fin 4),
        lighter next depth missing (depth i r) i detour ∧ run next i detour=next r i ∧
        run rank (run rank q (word i)) (detour++[r])=run rank q (word i)) :
    ∀ i r, r≠missing → run rank q (word (next r i))=rank r (run rank q (word i)) := by
  let f := fun i => run rank q (word i)
  have trace (l : Nat) (h : ∀ i r, r≠missing → depth i r<l → f (next r i)=rank r (f i))
      (i : I) (w : List (Fin 4)) (ok : lighter next depth missing l i w) :
      f (run next i w)=run rank (f i) w := by
    induction w generalizing i with
    | nil => rfl
    | cons t w ih =>
      change f (run next (next t i) w)=run rank (rank t (f i)) w
      rw [ih _ ok.2.2,h i t ok.1 ok.2.1]
  have step (l : Nat) : ∀ i r, r≠missing → depth i r=l → f (next r i)=rank r (f i) := by
    induction l using Nat.strong_induction_on with | h l ih =>
      intro i r nr d
      rcases edges i r nr with w|w|⟨w,small,reach,relation⟩
      · change run rank q (word (next r i))=_
        rw [w,append]; rfl
      · change _=rank r (run rank q (word i))
        rw [w,append]; exact (inv r _).symm
      · have walk := trace l (fun j t nt lt => ih _ lt j t nt rfl) i w (d ▸ small)
        rw [reach] at walk
        rw [append] at relation
        change rank r (run rank (f i) w)=f i at relation
        exact walk.trans (((inv r _).symm).trans (congrArg (rank r) relation))
  exact fun i r h => step _ i r h rfl

#print axioms mark
end Census.UniversalCell.Peeling
