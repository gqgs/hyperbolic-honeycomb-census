import LocalFanArchiveCheck
import GeometricLocalFanMetric
import GeometricLocalFanEquality

namespace Census.Geometry.Recovery.SiteSphere.ArchiveLink
open Census.LocalFanTrace Set
noncomputable def src (z : Z) : Triple := ((z.1:ℝ)/3,(z.2.1:ℝ)/3,(z.2.2:ℝ)/3)
def lin (r : Z) (v : Triple) : ℝ := r.1*v.1+r.2.1*v.2.1+r.2.2*v.2.2
noncomputable def transform (B : Mat) : Triple →ₗ[ℝ] Triple where
  toFun v := (lin B.1 v/15,lin B.2.1 v/15,lin B.2.2 v/15)
  map_add' v w := by ext <;> simp [lin] <;> ring
  map_smul' a v := by ext <;> simp [lin] <;> ring

theorem preserves (B : Mat) (ok : orthogonal B=true) (x y : Triple) :
    dot (transform B x) (transform B y)=dot x y := by
  have h : ∀ i j : Fin 3, Metric.dot (col B i) (col B j)=if i=j then 225 else 0 := by
    simpa [orthogonal,List.all_eq_true] using ok
  let c (i j : Fin 3) : ℝ := Metric.dot (col B i) (col B j)
  have law : 225*dot (transform B x) (transform B y) =
      c 0 0*(x.1*y.1)+c 1 1*(x.2.1*y.2.1)+c 2 2*(x.2.2*y.2.2)+
      c 0 1*(x.1*y.2.1+x.2.1*y.1)+c 0 2*(x.1*y.2.2+x.2.2*y.1)+c 1 2*(x.2.1*y.2.2+x.2.2*y.2.1) := by
    simp [c,Metric.dot,col,ix,transform,lin,dot]; ring
  simp [c,h,Fin.ext_iff] at law
  unfold dot at law ⊢
  linarith only [law]

noncomputable def orthEquiv (B : Mat) (ok : orthogonal B=true) : Triple ≃ₗ[ℝ] Triple := by
  let T := transform B
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    have eq := preserves B ok v v
    change dot (T v) (T v)=dot v v at eq
    rw [hv] at eq
    obtain ⟨x,y,z⟩ := v
    change 0*0+0*0+0*0=x*x+y*y+z*z at eq
    exact Prod.ext (by change x=0; nlinarith only [eq,sq_nonneg x,sq_nonneg y,sq_nonneg z])
      (Prod.ext (by change y=0; nlinarith only [eq,sq_nonneg x,sq_nonneg y,sq_nonneg z])
        (by change z=0; nlinarith only [eq,sq_nonneg x,sq_nonneg y,sq_nonneg z]))
  exact LinearEquiv.ofBijective T ⟨inj,LinearMap.surjective_of_injective inj⟩

theorem exact_scale (B : Mat) (v : Z) :
    transform B (src v)=FanRecognition.point (fun _ => placed B v) 0 := by
  ext <;> simp [transform,src,lin,FanRecognition.point,placed,Metric.dot,Metric.scale] <;> ring

def originalTriangles (c : Fin 6) : Set (Set Triple) :=
  Set.range fun i : Fin (faces c).length => Set.range (fun j => src (sourcePoint c i.val j))
def targetTriangles (d : Data) (p : Nat→Z) (n mask : Nat) : Set (Set Triple) :=
  Set.range fun i : VertexFan.Trace.TargetRows n mask => Set.range (FanRecognition.coord d p i.val)

theorem congruence_class {d : Data} {p : Nat→Z} {n mask : Nat} {w : Witness} (checked : test d p n mask w=true) :
    ∃ R : Triple ≃ₗ[ℝ] Triple, (∀ x y, dot (R x) (R y)=dot x y) ∧
      targetTriangles d p n mask=(fun C : Set Triple => R '' C) '' originalTriangles w.cls := by
  obtain ⟨⟨⟨ort,tar⟩,srcs⟩,localOK⟩ := (show ((orthogonal w.B=true ∧ w.rows.map Row.target=(List.range n).filter mask.testBit) ∧
    ∀ i∈List.range (faces w.cls).length, i∈w.rows.map Row.source) ∧ ∀ r∈w.rows,rowTest d p w r=true from by
      simpa only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff_mem] using checked)
  let R := orthEquiv w.B ort
  refine ⟨R,preserves w.B ort,?_⟩
  have data (r : Row) (mem : r∈w.rows) : (r.source<(faces w.cls).length ∧ r.first≠r.second ∧ r.first≠r.third ∧ r.second≠r.third) ∧
      ∀ j, p (Metric.slot (d.face r.target) j)=placed w.B (sourcePoint w.cls r.source (r.perm j)) := by
    simpa only [rowTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,forall_const] using localOK r mem
  have target (r : Row) (h : r∈w.rows) : r.target<n ∧ mask.testBit r.target=true := by
    have e : r.target∈(List.range n).filter mask.testBit := by
      rw [←tar]; exact List.mem_map.mpr ⟨r,h,rfl⟩
    simpa only [List.mem_filter,List.mem_range] using e
  have row (r : Row) (hr : r∈w.rows) :
      Set.range (FanRecognition.coord d p r.target)=R '' Set.range (fun j => src (sourcePoint w.cls r.source j)) := by
    obtain ⟨⟨_,ab,ac,bc⟩,loc⟩ := data r hr
    have inj : Function.Injective r.perm := by
      intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | exact (ab e).elim | exact (ab e.symm).elim | exact (ac e).elim | exact (ac e.symm).elim | exact (bc e).elim | exact (bc e.symm).elim
    have sur := Finite.injective_iff_surjective.mp inj
    have all (j : Fin 3) : FanRecognition.coord d p r.target j=R (src (sourcePoint w.cls r.source (r.perm j))) := by
      let v := sourcePoint w.cls r.source (r.perm j)
      have trans := exact_scale w.B v
      change FanRecognition.point p (Metric.slot (d.face r.target) j)=transform w.B (src v)
      rw [trans]
      unfold FanRecognition.point; rw [loc j]
    ext v
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨_,⟨r.perm j,rfl⟩,(all j).symm⟩
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      obtain ⟨j,hj⟩ := sur k
      exact ⟨j,hj ▸ all j⟩
  ext S
  constructor
  · rintro ⟨i,rfl⟩
    have hit : i.val∈w.rows.map Row.target := by rw [tar]; exact List.mem_filter.mpr ⟨List.mem_range.mpr i.property.1,i.property.2⟩
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hit
    exact ⟨_,⟨⟨r.source,(data r hr).1.1⟩,rfl⟩,(row r hr).symm.trans (congrArg (fun j => Set.range (FanRecognition.coord d p j)) eq)⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (srcs i.val (List.mem_range.mpr i.isLt))
    exact ⟨⟨r.target,target r hr⟩,(row r hr).trans (congrArg (fun j => R '' Set.range (fun t => src (sourcePoint w.cls j t))) eq)⟩

#print axioms preserves
#print axioms congruence_class
end Census.Geometry.Recovery.SiteSphere.ArchiveLink
