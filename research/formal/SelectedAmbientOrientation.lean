import GeometricAmbientOrientation
import UniversalFlagOrientation

namespace Census.Geometry.Orientation
open Matrix EndpointRegister
set_option maxHeartbeats 1800000

/-- Swapping the middle two rows compensates the homogeneous last-column sign. -/
theorem volume_affine (a b c d : Point) :
    volume ![a,c,b,d] = det3 (difference b.val a.val) (difference c.val a.val)
      (difference d.val a.val) := by
  rw [volume,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  dsimp [homogeneous,coord,Fin.succAbove,Fin.insertNth,det3,difference]
  norm_num
  ring

theorem preserving_iff_original (g : Motion) : Preserving g ↔ preservesOrientation g := by
  constructor
  · intro preserves a b c d
    have z := preserves ![a,c,b,d]
    have comp : g.toEquiv ∘ ![a,c,b,d] = ![g.toEquiv a,g.toEquiv c,g.toEquiv b,g.toEquiv d] := by
      funext i; fin_cases i <;> rfl
    rw [comp,volume_affine,volume_affine] at z
    exact z.symm
  · intro preserves p
    have q : p = ![p 0,p 1,p 2,p 3] := by funext i; fin_cases i <;> rfl
    have t : g.toEquiv ∘ p = ![g.toEquiv (p 0),g.toEquiv (p 1),g.toEquiv (p 2),g.toEquiv (p 3)] := by
      funext i; fin_cases i <;> rfl
    rw [t,volume_affine]
    conv_rhs => rw [q,volume_affine]
    exact (preserves (p 0) (p 2) (p 1) (p 3)).symm

/-- Unconditional on the original supplied solutions. The orbit machine here
uses the full ambient symmetry group of the physically developed tiling. -/
theorem selected_bipartite_iff {p : Problem} (hp : p∈suppliedTables) {ids : List Nat}
    (good : ids∈fullSolutions p) (q : Fin p.n) :
    Recovery.Machine.Bipartite (EndpointLanguage.tiling hp good q) ↔
      ∀ g : Motion, maps g (EndpointLanguage.tiling hp good q).val
        (EndpointLanguage.tiling hp good q).val → preservesOrientation g := by
  let a := EndpointLanguage.endpoint hp good
  have glob := EndpointLanguage.global hp good q
  have alt := UniversalSite.FlagSign.alternates hp a glob.1 glob.2.2
  rw [bipartite_iff_ambient (EndpointLanguage.tiling hp good q) alt]
  exact forall_congr' fun g => forall_congr' fun _ => preserving_iff_original g

#print axioms volume_affine
#print axioms selected_bipartite_iff
end Census.Geometry.Orientation
