import GeometricSiteTangent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Census.Geometry.Recovery.SiteSphere
open Machine Matrix
def entries (t : Fin 7) := [gramEntry t 0 1,gramEntry t 0 2,gramEntry t 1 2]
def threeTypes (k : Kind) (t : Fin 7) : Bool :=
  let a := entries t
  match k with
  | .tetra => a.count 72 == 3
  | .truncatedTetra => a.count 54 == 2 && a.count 72 == 1
  | .truncatedOcta => a.count 54 == 2 && a.count 63 == 1

private theorem rowsMatch (k : Kind) : (rows k).all (fun w => threeTypes k (tag k w))=true := by
  cases k <;> decide +kernel

theorem triangle_metric {Y : Family} (f : Geometry.Flag Y) : threeTypes f.kind (flagType f)=true := by
  obtain ⟨g,c,_,_⟩ := f.cornerFrame
  obtain ⟨w,h⟩ := has_name (f:=f) rfl c
  rw [h.tag_eq]
  exact List.all_eq_true.mp (rowsMatch _) w (mem_rows.mpr h.good)

private noncomputable def see {Y : Family} (f : Geometry.Flag Y) : Triple →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v i := 81*form f.x v (edgePoint f i).val
  map_add' u v := by ext i; simp [form,dot]; ring
  map_smul' c v := by ext i; simp [form,dot]; ring

private def intGram (t : Fin 7) : Matrix (Fin 3) (Fin 3) Int := Matrix.of (gramEntry t)
private theorem gram_det (t : Fin 7) : (intGram t).det≠0 := by
  rw [Matrix.det_fin_three]
  fin_cases t <;> decide +kernel

theorem independent {Y : Family} (f : Geometry.Flag Y) : LinearIndependent ℝ (fun i => (edgePoint f i).val) := by
  let A := (intGram (flagType f)).map (fun z : Int => (z : ℝ))
  have nz : A.det≠0 := by
    change ((intGram _).map _).det≠0
    rw [←Int.cast_det]
    exact_mod_cast gram_det (flagType f)
  apply LinearIndependent.of_comp (see f)
  have eq : (see f) ∘ (fun i => (edgePoint f i).val)=fun i => A i := by
    funext i j
    change 81*form f.x (edgePoint f i).val (edgePoint f j).val=(gramEntry _ i j : ℝ)
    rw [edge_gram]; ring
  rw [eq]
  exact Matrix.linearIndependent_rows_of_det_ne_zero nz

noncomputable def edgeBasis {Y : Family} (f : Geometry.Flag Y) : Module.Basis (Fin 3) ℝ Triple :=
  basisOfLinearIndependentOfCardEqFinrank (independent f) (by simp [Fintype.card_fin,Module.finrank_prod,Triple])

theorem edgeBasis_apply {Y : Family} (f : Geometry.Flag Y) (i : Fin 3) : edgeBasis f i=(edgePoint f i).val := by simp [edgeBasis]

#print axioms triangle_metric
#print axioms independent
end Census.Geometry.Recovery.SiteSphere
