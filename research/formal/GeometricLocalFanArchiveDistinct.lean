import GeometricLocalFanArchive
import LocalFanArchiveInvariant

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Census.LocalFanTrace Set

private theorem int_mem (c : Fin 6) (z : Z) : z∈intVertices c ↔
    ∃ i : Fin (faces c).length, ∃ j : Fin 3, sourcePoint c i.val j=z := by
  simp only [intVertices,List.mem_toFinset,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi,j,e⟩; exact ⟨⟨i,hi⟩,j,e⟩
  · rintro ⟨i,j,e⟩; exact ⟨i.val,i.isLt,j,e⟩

theorem support_vertices (c : Fin 6) (x : Triple) : x∈⋃₀(originalTriangles c) ↔
    ∃ z∈intVertices c, src z=x := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,rfl⟩
    exact ⟨_,(int_mem _ _).mpr ⟨i,j,rfl⟩,rfl⟩
  · rintro ⟨z,mem,rfl⟩
    obtain ⟨i,j,rfl⟩ := (int_mem c z).mp mem
    exact ⟨_,⟨i,rfl⟩,j,rfl⟩

private theorem src_inj : Function.Injective src := by
  intro a b h
  have x := congrArg Prod.fst h
  have y := congrArg (fun t : Triple => t.2.1) h
  have z := congrArg (fun t : Triple => t.2.2) h
  simp [src] at x y z
  have cancel {u v : Int} (h : (u:ℝ)/3=(v:ℝ)/3) : u=v := by
    have eq : (u:ℝ)=(v:ℝ) := by linarith
    exact_mod_cast eq
  exact Prod.ext (cancel x) (Prod.ext (cancel y) (cancel z))
private theorem scale_dot (a b : Z) : dot (src a) (src b)=(Metric.dot a b:ℝ)/9 := by
  simp [src,dot,Metric.dot]; ring

def Perpendicular (c : Fin 6) := {p : Triple×Triple // p.1∈⋃₀(originalTriangles c) ∧
    p.2∈⋃₀(originalTriangles c) ∧ dot p.1 p.2=0}

private theorem pair_iff (c : Fin 6) (t : Z×Z) : t∈zeroPairs c ↔ t.1∈intVertices c ∧ t.2∈intVertices c ∧ Metric.dot t.1 t.2=0 := by
  simp [zeroPairs,and_assoc]

noncomputable def scaledPairs (c : Fin 6) : ↑(zeroPairs c) ≃ Perpendicular c := by
  let f (q : ↑(zeroPairs c)) : Perpendicular c := ⟨(src q.val.1,src q.val.2),
    (support_vertices c _).mpr ⟨_,((pair_iff _ _).mp q.property).1,rfl⟩,
    (support_vertices c _).mpr ⟨_,((pair_iff _ _).mp q.property).2.1,rfl⟩,
    by rw [scale_dot,((pair_iff _ _).mp q.property).2.2]; norm_num⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    exact Subtype.ext (Prod.ext (src_inj (congrArg (fun q : Perpendicular c => q.val.1) eq))
      (src_inj (congrArg (fun q : Perpendicular c => q.val.2) eq)))
  · rintro ⟨⟨x,y⟩,hx,hy,hz⟩
    obtain ⟨a,ai,rfl⟩ := (support_vertices c x).mp hx
    obtain ⟨b,bi,rfl⟩ := (support_vertices c y).mp hy
    have kill : Metric.dot a b=0 := by simpa [scale_dot] using hz
    exact ⟨⟨(a,b),(pair_iff c _).mpr ⟨ai,bi,kill⟩⟩,rfl⟩

/-- Congruence of the actual real unordered face complexes preserves the
orthogonal-pair count of all their vertices. -/
theorem archive_class_unique {a b : Fin 6} (R : Triple ≃ₗ[ℝ] Triple)
    (metric : ∀ x y,dot (R x) (R y)=dot x y)
    (image : (fun C : Set Triple => R '' C) '' originalTriangles a=originalTriangles b) : a=b := by
  have moves (x : Triple) : x∈⋃₀(originalTriangles a) ↔ R x∈⋃₀(originalTriangles b) := by
    rw [←image]
    constructor
    · rintro ⟨C,hC,hx⟩; exact ⟨_,⟨C,hC,rfl⟩,x,hx,rfl⟩
    · rintro ⟨_,⟨C,hC,rfl⟩,w,hw,e⟩; exact ⟨C,hC,(R.injective e) ▸ hw⟩
  let e : Perpendicular a ≃ Perpendicular b := {
    toFun p := ⟨(R p.val.1,R p.val.2),(moves _).mp p.property.1,(moves _).mp p.property.2.1,
      (metric _ _).trans p.property.2.2⟩
    invFun p := ⟨(R.symm p.val.1,R.symm p.val.2),
      (moves _).mpr (by simpa using p.property.1),(moves _).mpr (by simpa using p.property.2.1),
      by rw [←metric]; simpa using p.property.2.2⟩
    left_inv p := Subtype.ext (Prod.ext (R.symm_apply_apply _) (R.symm_apply_apply _))
    right_inv p := Subtype.ext (Prod.ext (R.apply_symm_apply _) (R.apply_symm_apply _)) }
  apply signature_inj
  rw [←zero_count,←zero_count]
  simpa using Nat.card_congr ((scaledPairs a).trans (e.trans (scaledPairs b).symm))

#print axioms archive_class_unique
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
