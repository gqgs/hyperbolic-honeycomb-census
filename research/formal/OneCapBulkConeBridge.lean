import OneCapBulkConeData
import OneCapBulkIndex
import OneCapResidueGeo
import FlagStarArithmetic

/-! Reconstruct each compressed row's three spatial tangent-normal
comparisons with the inward integral facets of the actual developed simplex.
The octant search is untrusted; every leaf, cut and row identity is checked. -/
namespace Census.OneCap.BulkConeData
open VertexConeCover ConeTreeProgram Projective Bulk FlagStarArithmetic
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem sizePositive (b : ComponentId) : 0 < size b := by
  exact Nat.zero_lt_succ _

def owner (b : ComponentId) (i : Owner b) : Row b :=
  ⟨i.val % size b,Nat.mod_lt _ (sizePositive b)⟩

def actual (b : ComponentId) (i : Owner b) (h k : Fin 3) : Int :=
  let row := embed b (owner b i)
  prod (OneCap.adjoint (ResidueData.state row))
    (ResidueData.back (ResidueData.frameMat (ResidueData.frame row)))
    ((omitted b).succAbove h) k.castSucc

def scalarProduct (A B : Projective.M4) (r : Fin 4) (k : Fin 3) : Int :=
  7*(A r 0 * B k.castSucc 0 + A r 1 * B k.castSucc 1 + A r 2 * B k.castSucc 2 -
        7*A r 3 * B k.castSucc 3)

theorem prod_spatial (A B : Projective.M4) (r : Fin 4) (k : Fin 3) :
    prod A (ResidueData.back B) r k.castSucc = scalarProduct A B r k := by
  have w : ResidueData.rawWeight k.castSucc = -7 := by fin_cases k <;> rfl
  simp [prod,ResidueData.back,Fin.sum_univ_four,w,scalarProduct]
  ring

def simplified (b : ComponentId) (i : Owner b) (h k : Fin 3) : Int :=
  let row := embed b (owner b i)
  scalarProduct (OneCap.adjoint (ResidueData.state row)) (ResidueData.frameMat (ResidueData.frame row))
    ((omitted b).succAbove h) k

def rowPass (b : ComponentId) (i : Owner b) :=
  decide (∀ h k : Fin 3, simplified b i h k = fast b i h k)
abbrev Chunk (b : ComponentId) := Fin ((entry b).sizePred / 4+1)
def chunkPass (b : ComponentId) (t : Nat) : Bool :=
  (List.range 4).all (fun x => rowPass b (Fin.ofNat _ (4*t+x)))

theorem rawActual (b : ComponentId) (cert : ∀ t : Chunk b, chunkPass b t.val = true)
    (i : Owner b) (h k : Fin 3) : actual b i h k = fast b i h k := by
  let t : Chunk b := ⟨i.val/4,by have h : i.val < (entry b).sizePred+1 := i.isLt; omega⟩
  have test := List.all_eq_true.mp (cert t) (i.val%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 4*t.val+i.val%4 = i.val := by dsimp [t]; omega
  have ii : (Fin.ofNat ((entry b).sizePred+1) i.val) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  change rowPass b (Fin.ofNat _ (4*t.val+i.val%4)) = true at test
  rw [eq,ii] at test
  exact (prod_spatial _ _ _ _).trans (of_decide_eq_true test h k)

theorem transfer (b : ComponentId) (o : Octants (fast b))
    (cert : ∀ t : Chunk b, chunkPass b t.val = true) :
    Octants (fun i : Row b => normal (ResidueGeo.placed (embed b i)) (omitted b)) := by
  intro s
  apply relabelOwners (owner b) _ (o s)
  intro i r
  obtain ⟨h,he⟩ := Fin.exists_succAbove_eq r.property
  refine ⟨h,?_⟩
  funext k
  simp only [normal,ResidueGeo.adj,← he]
  exact rawActual b cert i h k

end Census.OneCap.BulkConeData
