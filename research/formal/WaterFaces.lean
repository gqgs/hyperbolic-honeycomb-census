import WaterCover
namespace Census.Waterman
open Geometry Set SiteSolids Projective

/-- The root model spans affine three-space. Propagate its affine span by
pulling a vanishing functional back through each projective reflection. -/
def Spans (A : Cell) := ∀ l : R4, (∀ x ∈ A, linear l (hom x.val) = 0) → ∀ x : Point, linear l (hom x.val) = 0

theorem rootSpans (f : Fin 56) : Spans (cell (motion physical) setup4.kind f) := by
  intro l zero x
  have present : ∀ p ∈ placedSeeds physical f, p ∈ cell (motion physical) setup4.kind f := by
    rw [cellHull]; exact fun p hp l hl => hl p hp
  have b := zero _ (present _ (seed_zero physical f))
  have atZero : l 3 = 0 := by simpa [affineLinear,origin,V.dot] using b
  let n : T ℝ := (l 0,l 1,l 2)
  have proj (p : Point) : linear l (hom p.val) = dot n (flat p) := by
    simp [atZero,affineLinear,n,dot,flat,xyz,V.dot]
  have rayZero (k : Fin 3) : dot n (castT (ray f k)) = 0 := by
    obtain ⟨y,hy,eq⟩ := seed_ray physical f k
    have h := zero _ (present _ hy)
    rw [proj,eq] at h
    change dot n ((1/24:ℝ) • castT (ray f k)) = 0 at h
    have res (z : T ℝ) : dot n ((1/24:ℝ) • z) = (1/24)*dot n z := by
      change _ * (_ * _) + _ * (_ * _) + _ * (_ * _) = _; unfold dot; ring
    rw [res] at h; linarith
  rw [proj,expandLinear f n (flat x)]; simp [rayZero]

theorem orbitSpans (us : List Dir) (f : Fin 56) : Spans (orbitCell us f) := by
  induction us with
  | nil => simpa [orbitCell,word,Frame.id,Motion.id] using rootSpans f
  | cons u us ih =>
    intro l zero x
    have back : ∀ p ∈ orbitCell us f, linear (reflectedForm u l) (hom p.val) = 0 := by
      rintro p ⟨y,hy,rfl⟩
      have b := zero (changeFrame u ((word us).motion.toEquiv y)) ⟨y,hy,rfl⟩
      rw [reflectForm] at b; exact (mul_eq_zero.mp b).resolve_left (scale_pos _ _).ne'
    have all := ih _ back (changeFrame u x)
    simpa only [reflectForm,all,mul_zero] using
      (congrArg (fun z : Point => linear l (hom z.val)) (change_twice u x)).symm

noncomputable def minimum (p : Point) := cost p (regionCover p).choose
theorem minimum_le (p : Point) (s : Site) : minimum p ≤ cost p s := (regionCover p).choose_spec s
theorem atMin (p : Point) (s : Site) : p ∈ region s ↔ cost p s = minimum p :=
  ⟨fun h => le_antisymm (h _) (minimum_le _ _),fun h z => h ▸ minimum_le _ z⟩

theorem minPositive (p : Point) : 0 < minimum p := by
  let q := (1+speed p)/2
  have sp : speed p < 1 := p.property
  have nn' : 0 ≤ speed p := mul_nonneg (by norm_num) (nn _)
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq' : q < 1 := by dsimp [q]; linarith
  have sq : speed p ≤ q^2 := by dsimp [q]; nlinarith [sq_nonneg (1-speed p)]
  let s := (regionCover p).choose
  have pos : (0:ℝ)<s.val.2 := by exact_mod_cast s.property.2.1
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hq') pos) (cost_lower p s hq sq)

noncomputable def supportAt (c : Point) : R4 :=
  four (-7*c.val.x) (-7*c.val.y) (-7*c.val.z) 1
theorem supportVal (c : Point) (s : Site) : linear (supportAt c) (hom (located s).val) = cost c s/s.val.2 := by
  rw [← dualPoint,liftLocated,dualScale]
  simp [supportAt,dualEval,cost,pair,liftPoint,dot,four,castH,flat,xyz]; ring
noncomputable def separating (c d : Point) : R4 := fun k => minimum d*supportAt c k - minimum c*supportAt d k
theorem separatingEval (c d : Point) (s : Site) : linear (separating c d) (hom (located s).val) =
    (minimum d*cost c s - minimum c*cost d s)/s.val.2 := by
  have eq (q : R4) : linear (separating c d) q =
      minimum d*linear (supportAt c) q-minimum c*linear (supportAt d) q := by
    simp [linear,separating,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [eq,supportVal,supportVal]; ring
def seedsAt (p : Point) := located '' {s : Site | p ∈ region s}
theorem finiteAt (p : Point) : (seedsAt p).Finite := by
  obtain ⟨U,_,hp,fin⟩ := finNear p
  apply Set.Finite.image
  exact fin.subset (fun s hs => ⟨p,hp,(hs root).trans (cost_root _).le⟩)
theorem separatorSign (c d : Point) {s : Site} (hs : c ∈ region s) :
    linear (separating c d) (hom (located s).val) ≤ 0 ∧
    (linear (separating c d) (hom (located s).val) = 0 ↔ d ∈ region s) := by
  rw [separatingEval,(atMin _ _).mp hs,atMin]
  have pos : (0:ℝ) < s.val.2 := by exact_mod_cast s.property.2.1
  rw [div_eq_zero_iff]; simp only [pos.ne',or_false]
  constructor
  · apply div_nonpos_of_nonpos_of_nonneg _ pos.le
    rw [sub_nonpos,mul_comm (minimum d)]
    exact mul_le_mul_of_nonneg_left (minimum_le d s) (minPositive c).le
  · rw [sub_eq_zero,mul_comm (minimum d),mul_right_inj' (minPositive c).ne']
    exact eq_comm

theorem swapEval (c d : Point) (p : Point) : linear (separating d c) (hom p.val) =
    -linear (separating c d) (hom p.val) := by
  simp [linear,separating,sub_mul,Finset.sum_sub_distrib]

theorem primalFace (c d : Point) (full : Spans (primal c))
    (diff : primal c ≠ primal d) (meets : (primal c ∩ primal d).Nonempty) :
    face (primal c) (primal c ∩ primal d) := by
  let l := separating c d
  have upper (c d : Point) (x : Point) (hx : x ∈ primal c) : linear (separating c d) (hom x.val) ≤ 0 :=
    hx _ (by rintro _ ⟨s,hs,rfl⟩; exact (separatorSign c d hs).1)
  have equality (x : Point) (hx : x ∈ primal c ∩ primal d) : linear l (hom x.val) = 0 := by
    have a := upper c d x hx.1
    have b := upper d c x hx.2; rw [swapEval] at b
    exact le_antisymm a (by linarith)
  have onFace (x : Point) (hx : x ∈ primal c) (h : linear l (hom x.val) = 0) : x ∈ primal d := by
    intro a ha
    have support : ∀ y ∈ seedsAt c, linear l (hom y.val) ≤ 0 := by
      rintro _ ⟨s,hs,rfl⟩; exact (separatorSign c d hs).1
    apply exposed_vertices (seedsAt c) (finiteAt c) l support hx h a
    rintro _ ⟨⟨s,hs,rfl⟩,eq⟩; exact ha _ ⟨s,(separatorSign c d hs).2.mp eq,rfl⟩
  refine ⟨meets,?_,⟨V.mk (l 0) (l 1) (l 2),-(l 3),?_,?_⟩⟩
  · intro whole
    have sub : primal c ⊆ primal d := by rw [← whole]; exact inter_subset_right
    have all := full l (fun x hx => equality x ⟨hx,sub hx⟩)
    apply diff; apply Set.Subset.antisymm sub
    intro x hx a bound
    apply hx a; rintro _ ⟨s,hs,rfl⟩
    have zero : linear (separating d c) (hom (located s).val) = 0 := (swapEval _ _ _).trans (by
      change -linear l _ = 0; rw [all,neg_zero])
    exact bound _ ⟨s,(separatorSign d c hs).2.mp zero,rfl⟩
  · intro x hx; have a : linear l (hom x.val) ≤ 0 := upper _ _ _ hx
    rw [affineLinear] at a; linarith
  · ext x; constructor
    · intro hx; have a := equality x hx; rw [affineLinear] at a; exact ⟨hx.1,by linarith⟩
    · rintro ⟨hx,eq⟩; exact ⟨hx,onFace x hx (by rw [affineLinear]; linarith)⟩

theorem orbitFace (us vs : List Dir) (f g : Fin 56)
    (diff : orbitCell us f ≠ orbitCell vs g) (meets : (orbitCell us f ∩ orbitCell vs g).Nonempty) :
    face (orbitCell us f) (orbitCell us f ∩ orbitCell vs g) := by
  have full := orbitSpans us f
  rw [orbitDelaunay] at full
  rw [orbitDelaunay,orbitDelaunay] at diff meets ⊢
  exact primalFace _ _ full diff meets
#print axioms orbitFace
end Census.Waterman
