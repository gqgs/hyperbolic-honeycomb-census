import UniversalCoarseCoverage
import UniversalSiteIntersection

namespace Census.UniversalSite
open Geometry Set RegisterGauge RegisterMarks EndpointRegister FlagDevelopment.Models
variable {p : Problem} {e : Nat} (hp : p ∈ suppliedTables) (a : Accepted p e) {q : Fin p.n}

/-- Compactness of one cell leaves only finitely many incident flags. A
point in its intersection with a second cell lies in an entire common
exposed face. Midpoint closure forces a single such face to contain the
whole intersection. -/
theorem face_to_face (dev : Develops hp a q) {A B : Cell}
    (ha : A ∈ family hp a q) (hb : B ∈ family hp a q) (ne : A≠B) :
    A ∩ B = ∅ ∨ face A (A ∩ B) ∧ face B (A ∩ B) := by
  classical
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  let A := owner hp a u
  let B := owner hp a v
  rcases (A ∩ B).eq_empty_or_nonempty with h|inh
  · exact Or.inl h
  right
  have compact : IsCompact A := by
    rw [show A= _ from owner_copy hp a u]
    exact (compactSolid _).image (Motion.continuous _)
  have development := dev
  obtain ⟨_,_,_,lf,_⟩ := development
  let hits := {i : (system hp a).Lift q | ((models hp a).body i ∩ A).Nonempty}
  have fin : hits.Finite := lf.finite_nonempty_inter_compact compact
  let pool := (fin.toFinset ×ˢ (Finset.univ : Finset (Fin 4))).image
    (fun ir => level hp a ir.1 ir.2)
  let faces := pool.filter (fun F => face A F ∧ face B F)
  have exposed (F) (h : F ∈ faces) : face A F ∧ face B F := (Finset.mem_filter.mp h).2
  have cover : ∀ x∈A∩B, ∃ F∈faces, x∈F := by
    intro x hx
    obtain ⟨i,r,body,inside,aa,bb⟩ := intersection_face hp a dev u v ne hx
    refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i,r),?_,rfl⟩,aa,bb⟩,inside⟩
    exact Finset.mem_product.mpr ⟨fin.mem_toFinset.mpr ⟨x,body,hx.1⟩,Finset.mem_univ _⟩
  obtain ⟨F,mem,le⟩ := finite_face_cover faces inh (fun _ h => h.1)
    (fun _ hx _ hy => ⟨owner_mid hp a u hx.1 hy.1,owner_mid hp a v hx.2 hy.2⟩)
    (fun f m => (exposed f m).1) cover
  have sub {C : Cell} (f : face C F) : F ⊆ C := by
    obtain ⟨_,_,n,b,_,eq⟩ := f
    exact fun x hx => (show x ∈ {x | x∈C ∧ n.dot x.val=b} from eq ▸ hx).1
  obtain ⟨fa,fb⟩ := exposed F mem
  have eq : A ∩ B = F := le.antisymm (fun x h => ⟨sub fa h,sub fb h⟩)
  exact eq.symm ▸ And.intro fa fb

#print axioms face_to_face
end Census.UniversalSite
