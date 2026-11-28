import ArchiveOrientationTotals

namespace Census.ArchiveOrientation
open Geometry Geometry.Recovery.Machine EndpointRegister EndpointLanguage TrivialMask EndpointPartition
variable {p : Problem} (hp : p∈suppliedTables) {ids : List Nat} (good : ids∈fullSolutions p)

/-- For any already selected original realization, the orientation of the
tagged mask agrees with that realization, independently of its chosen base. -/
theorem every_realization (q : Fin p.n) : RealPreserving p (mask ids) ↔ Preserves hp good q := by
  constructor
  · rintro ⟨other,js,ok,root,eq,h⟩
    have nd := selection_nodup p.rows [] _ (by simp) (List.mem_filter.mp good).1
    have nj := selection_nodup p.rows [] _ (by simp) (List.mem_filter.mp ok).1
    have perm : js.Perm ids := (List.perm_ext_iff_of_nodup nj nd).mpr fun i => by
      have bit := congrArg (fun m : Nat => m.testBit i) eq
      simpa only [bit_mask,decide_eq_decide] using bit
    have asm := assembly other ok
    rw [assembled_perm (p:=p) perm,assembly hp good] at asm
    have matchColor {e f : Nat} (same : e=f) (a : Accepted p e) (b : Accepted p f) :
        (∃ c, Alternates a.rank c ∧ ∀ x y, Same a a x y → c x=c y) ↔
        (∃ c, Alternates b.rank c ∧ ∀ x y, Same b b x y → c x=c y) := by
      cases same
      rfl
    exact (named_iff hp good q).mpr
      ((matchColor (Option.some.inj asm).symm (endpoint other ok) (endpoint hp good)).mp
        ((named_iff other ok root).mp h))
  · intro h
    exact ⟨hp,ids,good,q,rfl,h⟩

theorem reversing_iff (q : Fin p.n) : ¬RealPreserving p (mask ids) ↔
    ∃ g : Motion, maps g (tiling hp good q).val (tiling hp good q).val ∧ ¬preservesOrientation g := by
  classical
  rw [every_realization hp good q]
  simp [Preserves]

#print axioms every_realization
#print axioms reversing_iff
end Census.ArchiveOrientation
