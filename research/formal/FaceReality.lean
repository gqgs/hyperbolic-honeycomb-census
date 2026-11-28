import ActualStar
namespace Census.SiteSolids
open Geometry Projective SiteFan Set

private theorem linear_add_scaled (a b x : R4) (M : ℝ) :
    linear (fun j => a j + M*b j) x = linear a x + M*linear b x := by
  simp [linear,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

/-- For a finite vertex set, an exposed section of its halfspace hull is
contained in the hull of just the maximizing vertices. The multiplier is
bounded using the finitely many ratios of the two affine functionals. -/
theorem exposed_vertices (S : Set Point) (finite : S.Finite) (a : R4)
    (support : ∀ y ∈ S, linear a (hom y.val) ≤ 0) {x : Point}
    (hx : x ∈ hull S) (flatFace : linear a (hom x.val) = 0) :
    x ∈ hull {y | y ∈ S ∧ linear a (hom y.val) = 0} := by
  classical
  intro l bound
  letI := finite.fintype
  let ratio (y : S) := linear l (hom y.val.val) / (-linear a (hom y.val.val))
  obtain ⟨M,hM⟩ := (Set.finite_range ratio).bddAbove
  have test := hx (fun j => l j + M*a j) (by
    intro y hy
    rw [linear_add_scaled]
    by_cases eq : linear a (hom y.val) = 0
    · simpa [eq] using bound y ⟨hy,eq⟩
    · have neg := lt_of_le_of_ne (support y hy) eq
      have b := (div_le_iff₀ (neg_pos.mpr neg)).mp (hM (Set.mem_range_self (⟨y,hy⟩ : S)))
      linarith)
  simpa [linear_add_scaled,flatFace] using test

variable {I : Type*} {F : Setup I}
structure FaceTable (I : Type*) where
  key : Nat → Z4
  row : I → List (Z3 × Nat)

def decodeSites (F : Setup (Fin 56)) (keys rows : Array Nat) : FaceTable (Fin 56) where
  key i j := Int.ofNat ((keys[i / 16]! >>> (40*(i%16)+10*j.val)) % 1024) - 128
  row f := let zs := sites (F.kind f)
           zs.zip ((List.range zs.length).map fun j => (rows[f.val]! >>> (10*j)) % 1024)

def samePlace (q r : Z4) := 0 < r 3 ∧ ∀ i : Fin 4, q i*r 3 = r i*q 3
instance (q r) : Decidable (samePlace q r) := inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin 4, _))
def FaceTable.coords (T : FaceTable I) (F : Setup I) (i : I) : Bool :=
  ((T.row i).map Prod.fst == sites (F.kind i)) && (T.row i).all (fun a =>
    decide (samePlace (rawImage (F.place i) (F.kind i) a.1) (T.key a.2)))
def onWall (F : Data I) (f g : I) (q : Z4) :=
  Setup.evalN (F.normal f) q * F.height g = Setup.evalN (F.normal g) q * F.height f
instance (A : Data I) (f g q) : Decidable (onWall A f g q) := Int.decEq _ _
def FaceTable.agrees (T : FaceTable I) (F : Data I) (f g : I) : Bool :=
  (T.row f).all fun a => !(decide (onWall F f g (T.key a.2))) || ((T.row g).map Prod.snd).contains a.2

noncomputable def keyPoint (q : Z4) : XYZ := ((q 0 : ℝ)/q 3,(q 1 : ℝ)/q 3,(q 2 : ℝ)/q 3)
theorem key_coord {v : F.Valid} {f : I} {z : Z3} (hz : z ∈ sites (F.kind f)) {q : Z4}
    (hc : samePlace (rawImage (F.place f) (F.kind f) z) q) :
    flat ((motion v f).toEquiv (placedSite _ z hz)) = keyPoint q := by
  rw [transformed v z hz]
  have coord (i : Fin 4) : ((rawImage (F.place f) (F.kind f) z i : Int) : ℝ) /
      rawImage (F.place f) (F.kind f) z 3 = (q i : ℝ) / q 3 := by
    rw [div_eq_div_iff (by exact_mod_cast (rawTime_pos (v.motions f) _ z hz).ne') (by exact_mod_cast hc.1.ne')]
    exact_mod_cast hc.2 i
  exact Prod.ext (coord 0) (Prod.ext (coord 1) (coord 2))

theorem scores_key {A : Data I} (h : A.Certificate) (f g : I) (q : Z4) (pos : 0 < q 3) :
    A.score f (keyPoint q) = A.score g (keyPoint q) ↔ onWall A f g q := by
  have eval (u : I) : A.score u (keyPoint q) =
      (Setup.evalN (A.normal u) q : ℝ) / ((q 3 : ℝ)*A.height u) := by
    simp [Data.score,keyPoint,dot,castV,Setup.evalN]; ring
  rw [eval,eval,div_eq_div_iff (ne_of_gt (mul_pos (by exact_mod_cast pos) (by exact_mod_cast h.positive f)))
    (ne_of_gt (mul_pos (by exact_mod_cast pos) (by exact_mod_cast h.positive g)))]
  unfold onWall
  have mulR (a b c : ℝ) : a*(c*b) = (a*b)*c := by ring
  simp only [mulR (Setup.evalN (A.normal f) q) (A.height g),mulR (Setup.evalN (A.normal g) q) (A.height f)]
  rw [mul_left_inj' (by exact_mod_cast pos.ne' : (q 3 : ℝ) ≠ 0)]
  norm_cast

theorem seed_table (T : FaceTable I) (c : ∀ f, T.coords F f = true) (v : F.Valid) (f : I) (p : Point) :
    p ∈ placedSeeds v f ↔ ∃ a ∈ T.row f, flat p = keyPoint (T.key a.2) := by
  obtain ⟨same,coord⟩ := Bool.and_eq_true_iff.mp (c f)
  have someSites : (T.row f).map Prod.fst = sites (F.kind f) := by simpa using same
  have entry {a} (ha : a ∈ T.row f) := of_decide_eq_true (List.all_eq_true.mp coord a ha)
  constructor
  · rintro ⟨y,⟨z,hz,hy⟩,rfl⟩
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (someSites ▸ hz)
    have hzy : y = placedSite _ z hz := Subtype.ext hy
    subst y
    rcases a with ⟨z',n⟩; change z' = z at eq; subst z'
    exact ⟨_,ha,key_coord hz (entry ha)⟩
  · rintro ⟨a,ha,he⟩
    have hz : a.1 ∈ sites (F.kind f) := someSites ▸ List.mem_map_of_mem ha
    exact ⟨placedSite _ a.1 hz,⟨a.1,hz,rfl⟩,flat_inj ((key_coord hz (entry ha)).trans he.symm)⟩

theorem finiteSeeds (T : FaceTable I) (c : ∀ f, T.coords F f = true) (v : F.Valid) (i : I) :
    (placedSeeds v i).Finite := by
  apply Set.Finite.of_finite_image (f := flat) _ flat_inj.injOn
  apply ((T.row i).finite_toSet.image (fun a => keyPoint (T.key a.2))).subset
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨a,ha,eq⟩ := (seed_table T c v i p).mp hp
  exact ⟨a,ha,eq.symm⟩

noncomputable def separator (A : Data I) (f g : I) : R4 := fun j => plane A g j - plane A f j
theorem separator_eq (A : Data I) (f g : I) (x : Point) :
    linear (separator A f g) (hom x.val) = A.score g (flat x) - A.score f (flat x) := by
  rw [← linear_plane,← linear_plane]; simp [linear,separator,sub_mul,Finset.sum_sub_distrib]

theorem completeFace (T : FaceTable I) (c : ∀ i, T.coords F i = true)
    (matchFaces : ∀ i j, T.agrees F.fan i j = true) (v : F.Valid) (h : F.fan.Certificate)
    (f g : I) (ne : f ≠ g) :
    face (cell (motion v) F.kind f) (cell (motion v) F.kind f ∩ cell (motion v) F.kind g) := by
  let C := cell (motion v) F.kind
  let a := separator F.fan f g
  have seedMem (i : I) {p : Point} (hp : p ∈ placedSeeds v i) : p ∈ C i := by
    change p ∈ cell _ _ _; rw [cellHull]; exact fun l b => b _ hp
  have upper {p : Point} (hc : p ∈ C f) : linear a (hom p.val) ≤ 0 := by
    rw [separator_eq,sub_nonpos]
    exact (Data.mem_cone_iff_max h f _).mp (insideCone v h f hc) g
  have converse {p : Point} (hf : p ∈ C f) (hg : p ∈ C g) : linear a (hom p.val) = 0 := by
    rw [separator_eq,sub_eq_zero]
    exact le_antisymm ((Data.mem_cone_iff_max h f _).mp (insideCone v h f hf) g)
      ((Data.mem_cone_iff_max h g _).mp (insideCone v h g hg) f)
  have bridge (p : Point) (hp : p ∈ placedSeeds v f) (e : linear a (hom p.val) = 0) :
      p ∈ placedSeeds v g := by
    obtain ⟨entry,he,eq⟩ := (seed_table T c v f p).mp hp
    rw [separator_eq,eq,sub_eq_zero] at e
    have pos := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (c f)).2 entry he) :
      samePlace _ _).1
    have matchWall := (scores_key h f g _ pos).mp e.symm
    have target := List.all_eq_true.mp (matchFaces f g) entry he
    simp only [matchWall,decide_true,Bool.not_true,Bool.false_or] at target
    have ht : entry.2 ∈ (T.row g).map Prod.snd := by simpa using target
    obtain ⟨b,hb,be⟩ := List.mem_map.mp ht
    exact (seed_table T c v g p).mpr ⟨b,hb,by rw [be]; exact eq⟩
  have facet : C f ∩ C g = {p | p ∈ C f ∧ linear a (hom p.val) = 0} := by
    ext p
    constructor
    · exact fun hp => ⟨hp.1,converse hp.1 hp.2⟩
    · rintro ⟨hf,eq⟩
      refine ⟨hf,?_⟩
      change p ∈ cell _ _ _ at hf ⊢
      rw [cellHull] at hf ⊢
      exact fun l bound => exposed_vertices _ (finiteSeeds T c v f) a
        (fun _ hp => upper (seedMem f hp)) hf eq l (fun y hy => bound y (bridge y hy.1 hy.2))
  refine ⟨⟨origin,seedMem _ (seed_zero v f),seedMem _ (seed_zero v g)⟩,?_,?_⟩
  · intro equal
    have sub : C f ⊆ C g := by rw [← show C f ∩ C g = C f from equal]; exact inter_subset_right
    let k := F.fan.next f g
    obtain ⟨p,hp,coord⟩ := seed_ray v f k
    have e := converse (seedMem f hp) (sub (seedMem f hp))
    rw [separator_eq,coord,sub_eq_zero] at e
    have scale (i : I) : F.fan.score i ((1/24 : ℝ) • F.fan.v f k) = (1/24 : ℝ)*F.fan.score i (F.fan.v f k) := by
      simp [Data.score,dot]; ring
    rw [scale,scale,Data.score_eq h (h.own f k)] at e
    linarith [Data.score_lt h (h.separates f g ne)]
  · refine ⟨V.mk (a 0) (a 1) (a 2),-(a 3),?_,?_⟩
    · intro p hp
      have b := upper hp; rw [affineLinear] at b; linarith
    · rw [facet]; ext p
      simp only [mem_setOf_eq,affineLinear]; constructor <;> rintro ⟨hp,e⟩ <;> exact ⟨hp,by linarith⟩

def FaceStar (F : Setup I) : Prop := ∃ (g : I → Motion),
  ChartFor F g (nearSite F.fan) ∧ ∀ i j, i ≠ j →
    face (cell g F.kind i) (cell g F.kind i ∩ cell g F.kind j)

theorem fullStar [Fintype I] [Nonempty I] (T : FaceTable I) (c : ∀ i, T.coords F i = true)
    (m : ∀ i j, T.agrees F.fan i j = true) (v : F.Valid) (h : F.fan.Certificate) :
    FaceStar F := ⟨motion v,placedChart h v,completeFace T c m v h⟩

#print axioms completeFace
#print axioms fullStar
end Census.SiteSolids
