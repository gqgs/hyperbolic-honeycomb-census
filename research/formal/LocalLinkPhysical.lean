import LocalLinkRows
import LocalLinkGraph
import GeometricCoordinateMark
import GeometricLocalFanArchive

namespace Census.LocalLinkTables
open Geometry.Recovery.SiteSphere

noncomputable def point (c : Case) (x : Flag) (i : Rank) : Geometry.Triple := ArchiveLink.src (location c x i)

private theorem vertices_eq (c : Case) : vertices c = ArchiveLink.vertices c := by fin_cases c <;> rfl
private theorem faces_eq (c : Case) : faces c = ArchiveLink.faces c := by fin_cases c <;> rfl
private theorem corner_eq (f : Links.Face) (i : Rank) : faceCorner f i = ![f.i,f.j,f.k] i := by fin_cases i <;> rfl
private theorem source_eq (c : Case) (x : Flag) (i : Rank) :
    point c x i = ArchiveLink.src (ArchiveLink.sourcePoint c (faceNum c x) (facePerm c x i)) := by
  apply congrArg ArchiveLink.src
  unfold location ArchiveLink.sourcePoint
  rw [← vertices_eq,← faces_eq,(rawRows c x).2.1 i,corner_eq]
private theorem src_inj : Function.Injective ArchiveLink.src := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have one (m n : Int) (eq : (m:ℝ)/3=(n:ℝ)/3) : m=n := by
    exact_mod_cast (show (m:ℝ)=n by linarith)
  simp only [ArchiveLink.src,Prod.mk.injEq] at h ⊢
  exact ⟨one _ _ h.1,one _ _ h.2.1,one _ _ h.2.2⟩
private theorem src_dot (a b : Links.V) : dot (ArchiveLink.src a) (ArchiveLink.src b) = (Links.dot a b : ℝ)/9 := by
  unfold dot ArchiveLink.src Links.dot
  push_cast
  ring
private theorem gram_code : ∀ t : Fin 7, ∀ i j : Rank, rawGram t i j = 9 * gval t i j := by decide +kernel
private theorem exchange₁ : ∀ i : Rank, swap01 i = Equiv.swap 0 1 i := by decide +kernel
private theorem exchange₂ : ∀ i : Rank, swap12 i = Equiv.swap 1 2 i := by decide +kernel

theorem rows (c : Case) : FanRecognition.Rows (graph c) (point c) (ArchiveLink.originalTriangles c) := by
  constructor
  · intro x
    obtain ⟨small,_,sur,_,_,_,_,_,_,_⟩ := rawRows c x
    refine ⟨⟨faceNum c x, by simpa only [←faces_eq] using small⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := sur j
      exact ⟨i,source_eq c x i⟩
    · rintro ⟨i,rfl⟩
      exact ⟨facePerm c x i,(source_eq c x i).symm⟩
  · intro x i j h
    by_contra neq
    exact (rawRows c x).2.2.2.1 i j neq (src_inj h)
  · intro x i
    apply congrArg (fun j => ArchiveLink.src ((vertices c)[j]!))
    rw [←exchange₁]
    exact (rawRows c x).2.2.2.2.1 i
  · intro x i
    apply congrArg (fun j => ArchiveLink.src ((vertices c)[j]!))
    rw [←exchange₂]
    exact (rawRows c x).2.2.2.2.2.1 i
  · intro x
    exact congrArg (fun j => ArchiveLink.src ((vertices c)[j]!)) (rawRows c x).2.2.2.2.2.2.1
  · intro x
    exact congrArg (fun j => ArchiveLink.src ((vertices c)[j]!)) (rawRows c x).2.2.2.2.2.2.2.1
  · intro x h
    exact (rawRows c x).2.2.2.2.2.2.2.2.1 (src_inj h)
  · intro x i j
    change dot (ArchiveLink.src _) (ArchiveLink.src _) = (gval (tag c x) i j : ℝ)
    rw [src_dot,(rawRows c x).2.2.2.2.2.2.2.2.2 i j,gram_code]
    push_cast
    ring

#print axioms rows
end Census.LocalLinkTables
