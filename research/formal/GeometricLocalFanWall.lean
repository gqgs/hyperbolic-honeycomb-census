import GeometricVertexFanTurn
import GeometricSiteRootFrame

namespace Census.Geometry.Recovery.SiteSphere.FanRecognition
open Machine
variable {X : Tiling} {o : Point}

def Occupied (X : Tiling) (o : Point) (F : Triple → Triple) (a b c : Triple) := ∃ f : AtSite X.val o,
  F (xyz3 f.val 0)=a ∧ F (xyz3 f.val 1)=b ∧ F (xyz3 f.val 2)=c

private theorem reorder_hit {F : Triple → Triple} (f : AtSite X.val o) (p : Equiv.Perm (Fin 3)) :
    Occupied X o F (F (xyz3 f.val (p 0))) (F (xyz3 f.val (p 1))) (F (xyz3 f.val (p 2))) :=
  ⟨⟨reorder p f.val,f.property⟩,rfl,rfl,rfl⟩

theorem cycle {F : Triple → Triple} {a b c} (hit : Occupied X o F a b c) : Occupied X o F b c a := by
  obtain ⟨f,rfl,rfl,rfl⟩ := hit
  exact reorder_hit f ((Equiv.swap (1:Fin 3) 2).trans (Equiv.swap 0 1))

theorem swap {F : Triple → Triple} {a b c} (hit : Occupied X o F a b c) : Occupied X o F b a c := by
  obtain ⟨f,rfl,rfl,rfl⟩ := hit
  exact reorder_hit f (Equiv.swap (0:Fin 3) 1)

private theorem mixed (a b c u v w : Triple) :
    triple a b c*triple u v w =
      dot a u*(dot b v*dot c w-dot b w*dot c v)
      -dot a v*(dot b u*dot c w-dot b w*dot c u)
      +dot a w*(dot b u*dot c v-dot b v*dot c u) := by
  simp only [triple,cross,dot]; ring

theorem mixed_orth (F : Triple → Triple) (orth : ∀ u v, dot (F u) (F v)=dot u v)
    (a b c u v w : Triple) :
    triple (F a) (F b) (F c)*triple (F u) (F v) (F w)=triple a b c*triple u v w := by
  rw [mixed,mixed]
  simp only [orth]

/-- In any fixed orthogonal frame an actual occupied oriented wall has a
third vertex on the other side from the original triangle. -/
theorem across {F : Triple → Triple} (orth : ∀ u v, dot (F u) (F v)=dot u v) {a b c}
    (hit : Occupied X o F a b c) (side : triple a b c<0) :
    ∃ f : AtSite X.val o, F (xyz3 f.val 0)=a ∧ F (xyz3 f.val 1)=b ∧
      0<triple a b (F (xyz3 f.val 2)) := by
  obtain ⟨f,rfl,rfl,rfl⟩ := hit
  let h := FacetRank.next f.val
  have law := FacetRank.step f.val
  let v : AtSite X.val o := ⟨h,law.root.trans f.property⟩
  have zero : xyz3 h 0=xyz3 f.val 0 := by
    change direction h.x (h.neighbor 0)=direction f.val.x (f.val.neighbor 0)
    rw [law.root,law.first]
  have one : xyz3 h 1=xyz3 f.val 1 := by
    change direction h.x (h.neighbor 1)=direction f.val.x (f.val.neighbor 1)
    rw [law.root,law.second]
  refine ⟨v,congrArg F zero,congrArg F one,?_⟩
  have opposite := VertexFan.across_sign f.val
  change triple (xyz3 f.val 0) (xyz3 f.val 1) (xyz3 f.val 2) *
    triple (xyz3 h 0) (xyz3 h 1) (xyz3 h 2)<0 at opposite
  rw [←mixed_orth F orth,zero,one] at opposite
  exact pos_of_mul_neg_right opposite side.le

private theorem expand_dir (a b c : Triple) :
    (dot a a*dot b b-(dot a b)^2) • c =
      (dot b b*dot a c-dot a b*dot b c) • a+
      (dot a a*dot b c-dot a b*dot a c) • b+
      triple a b c • cross a b := by ext <;> simp [triple,cross,dot] <;> ring

/-- The positive-side third point is unique for each of the metric
alternatives, entirely in real Cartesian coordinates. -/
theorem unique_third {a b x y : Triple} (g : 0<dot a a*dot b b-(dot a b)^2)
    (h : dot a x=dot a y) (k : dot b x=dot b y) (rad : dot x x=dot y y)
    (sx : 0<triple a b x) (sy : 0<triple a b y) : x=y := by
  have sym (u v : Triple) : dot u v=dot v u := by simp [dot]; ring
  have e : triple a b x*triple a b x=triple a b y*triple a b y := by
    rw [mixed,mixed,h,k,rad,sym x a,sym x b,sym y a,sym y b,h,k]
  have vol : triple a b x=triple a b y := by nlinarith only [e,sx,sy]
  have p := expand_dir a b x
  rw [h,k,vol,←expand_dir] at p
  exact (smul_right_inj g.ne').mp p

#print axioms across
#print axioms unique_third
end Census.Geometry.Recovery.SiteSphere.FanRecognition
