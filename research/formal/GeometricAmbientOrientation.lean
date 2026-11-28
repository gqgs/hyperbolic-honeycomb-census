import GeometricFlagParity
import GeometricMotionOrientation

namespace Census.Geometry.Orientation
open Recovery Recovery.Machine

def flagQuad {X : Family} (f : Flag X) : Quad := Fin.cases f.x f.neighbor
noncomputable def flagColor {X : Family} (f : Flag X) : Bool := decide (0 < volume (flagQuad f))

theorem matched_quad {X : Family} {g : Motion} {f h : Flag X} (matchFlag : Matches g f h) :
    g.toEquiv ∘ flagQuad f = flagQuad h := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact matchFlag.2.2.1
  · exact matchFlag.2.2.2 j

private theorem exists_positive (X : Tiling) (law : Alternates (move (X:=X)) flagColor) :
    ∃ f : Flag X.val, 0 < volume (flagQuad f) := by
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp (state_card X).1).1
  obtain ⟨f,_⟩ := Quotient.exists_rep s
  by_cases h : 0 < volume (flagQuad f)
  · exact ⟨f,h⟩
  · have no : flagColor f = false := by simp [flagColor,h]
    have yes : flagColor (move (X:=X) 0 f) = true := by rw [law 0 f,no]; rfl
    exact ⟨_,of_decide_eq_true yes⟩

/-- This graph is the quotient by every actual ambient symmetry. Once the
native orientation switches at each rank, bipartiteness is exactly the absence
of orientation-reversing ambient symmetries. -/
theorem bipartite_iff_ambient (X : Tiling) (law : Alternates (move (X:=X)) flagColor) :
    Bipartite X ↔ ∀ g : Motion, maps g X.val X.val → Preserving g := by
  rw [bipartite_iff_preserves X flagColor law]
  constructor
  · intro all g m
    obtain ⟨f,hf⟩ := exists_positive X law
    apply (preserving_iff g (flagQuad f) hf).mpr
    let h := mapsFlag g m f
    have mt : Matches g f h := ⟨rfl,rfl,rfl,fun _ => rfl⟩
    rw [matched_quad mt]
    apply of_decide_eq_true
    change flagColor h = true
    rw [←all g m f h mt]
    exact decide_eq_true hf
  · intro all g m f h mt
    unfold flagColor
    apply decide_eq_decide.mpr
    rw [←matched_quad mt]
    exact (all g m (flagQuad f)).symm

#print axioms bipartite_iff_ambient
end Census.Geometry.Orientation
