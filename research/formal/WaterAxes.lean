import WaterTiling
namespace Census.Waterman
open Geometry Projective SiteSolids Set

inductive AxisMove | signX | swapXY | swapYZ deriving DecidableEq, Inhabited
def AxisMove.act {A : Type*} [Neg A] (m : AxisMove) (v : T A) : T A :=
  match m with
  | .signX => (-v.1,v.2.1,v.2.2)
  | .swapXY => (v.2.1,v.1,v.2.2)
  | .swapYZ => (v.1,v.2.2,v.2.1)
theorem twiceAct {A : Type*} [CommRing A] (m : AxisMove) (v : T A) : m.act (m.act v) = v := by
  cases m <;> simp [AxisMove.act]
theorem dotAct {A : Type*} [CommRing A] (m : AxisMove) (u v : T A) : dot (m.act u) (m.act v) = dot u v := by
  cases m <;> simp [AxisMove.act,dot] <;> ring
theorem castAct (m : AxisMove) (t : T Int) : castT (m.act t) = m.act (castT t) := by cases m <;> simp [castT,AxisMove.act]
def axisDir (m : AxisMove) (d : Dir) : Dir := ⟨m.act d.val,(dotAct _ _ _).trans d.property⟩
def axisSite (m : AxisMove) (s : Site) : Site := ⟨(m.act s.val.1,s.val.2),by
  simpa only [pair,dotAct] using s.property⟩
theorem twiceSite (m : AxisMove) (s : Site) : axisSite m (axisSite m s)=s := Subtype.ext (Prod.ext (twiceAct _ _) rfl)
noncomputable def axisPoint (m : AxisMove) (p : Point) : Point := ⟨vec (m.act (flat p)),by
  change 7*dot (m.act (flat p)) (m.act (flat p)) < 1; rw [dotAct]; exact p.property⟩
theorem twicePoint (m : AxisMove) (p : Point) : axisPoint m (axisPoint m p)=p := flat_inj (twiceAct _ _)
noncomputable def axisMotion (m : AxisMove) : Motion where
  toEquiv := ⟨axisPoint m,axisPoint m,twicePoint m,twicePoint m⟩
  metric p q := by change (1-7*dot (m.act (flat p)) (m.act (flat q)))^2/((1-7*dot (m.act (flat p)) (m.act (flat p)))*
      (1-7*dot (m.act (flat q)) (m.act (flat q)))) = _; simp only [dotAct]; rfl

theorem axisCost (m : AxisMove) (p : Point) (s : Site) : cost (axisPoint m p) (axisSite m s) = cost p s := by
  change 1*(s.val.2:ℝ)-7*dot (m.act (flat p)) (castT (m.act s.val.1)) = _
  rw [castAct,dotAct]; rfl
theorem axisRegion (m : AxisMove) (p : Point) (s : Site) : axisPoint m p ∈ region (axisSite m s) ↔ p ∈ region s := by
  constructor
  · intro h t; simpa only [axisCost] using h (axisSite m t)
  · intro h t; rw [← twiceSite m t,axisCost,axisCost]; exact h _
theorem axisLocated (m : AxisMove) (s : Site) : axisPoint m (located s)=located (axisSite m s) := by
  apply flat_inj
  cases m <;> simp [axisPoint,located,axisSite,project,castH,castT,flat,xyz,vec,AxisMove.act,neg_div]

noncomputable def axisForm (m : AxisMove) (l : R4) : R4 :=
  let v := m.act (l 0,l 1,l 2); four v.1 v.2.1 v.2.2 (l 3)
theorem evalAxis (m : AxisMove) (l : R4) (p : Point) :
    linear l (hom (axisPoint m p).val)=linear (axisForm m l) (hom p.val) := by
  cases m <;> simp [affineLinear,axisForm,axisPoint,four,flat,xyz,vec,AxisMove.act,V.dot] <;> ring
theorem axisPrimal (m : AxisMove) (c : Point) : axisPoint m '' primal c = primal (axisPoint m c) := by
  have into (d : Point) {x : Point} (h : x ∈ primal d) : axisPoint m x ∈ primal (axisPoint m d) := by
    intro l b; rw [evalAxis]; apply h
    rintro _ ⟨s,hs,rfl⟩; rw [← evalAxis,axisLocated]
    exact b _ ⟨_,(axisRegion m d s).mpr hs,rfl⟩
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩; exact into c hp
  · intro hx
    exact ⟨_,by simpa only [twicePoint] using into _ hx,twicePoint m _⟩

def axisMatch (m : AxisMove) (f g : Fin 56) := timesT (m.act (waterRow f).normal) (waterRow g).height =
  timesT (waterRow g).normal (waterRow f).height
instance (m f g) : Decidable (axisMatch m f g) := inferInstanceAs (Decidable (_ = _))
theorem axisTest (m : AxisMove) (f : Fin 56) : ∃ g : Fin 56, axisMatch m f g := by
  cases m <;> fin_cases f <;> decide +kernel

theorem axisBase (m : AxisMove) (f : Fin 56) : ∃ g, axisPoint m (circumcenter f) = circumcenter g := by
  obtain ⟨g,e⟩ := axisTest m f
  refine ⟨g,flat_inj ?_⟩
  let a := (waterRow f).normal; let b := (waterRow g).normal
  let h := (waterRow f).height; let k := (waterRow g).height
  have hp : 0 < h := (waterValid f).positive
  have kp : 0 < k := (waterValid g).positive
  change timesT (m.act a) k = timesT b h at e
  obtain ⟨ex,ey,ez⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have cv (A B : Int) (eq : A*k = B*h) : (A:ℝ)/h = (B:ℝ)/k :=
    (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast kp.ne')).mpr (by exact_mod_cast eq)
  change m.act ((a.1:ℝ)/h,(a.2.1:ℝ)/h,(a.2.2:ℝ)/h) = ((b.1:ℝ)/k,(b.2.1:ℝ)/k,(b.2.2:ℝ)/k)
  have out : (((m.act a).1:ℝ)/h,((m.act a).2.1:ℝ)/h,((m.act a).2.2:ℝ)/h) =
      ((b.1:ℝ)/k,(b.2.1:ℝ)/k,(b.2.2:ℝ)/k) := Prod.ext (cv _ _ ex) (Prod.ext (cv _ _ ey) (cv _ _ ez))
  cases m <;> simpa [AxisMove.act,neg_div] using out

def onH {A : Type*} [Neg A] (m : AxisMove) (s : H A) : H A := (m.act s.1,s.2)
theorem axisFlip {A : Type*} [CommRing A] (m : AxisMove) (u : T A) (v : H A) :
    onH m (flip u v) = flip (m.act u) (onH m v) := by
  unfold flip; simp only [onH,dotAct]; cases m <;> simp [AxisMove.act,add_comm]
theorem axisProject (m : AxisMove) (a : H ℝ) (h : 0 < pair a a) (h' : 0 < pair (onH m a) (onH m a)) :
    axisPoint m (project a h) = project (onH m a) h' := by
  apply flat_inj
  cases m <;> simp [axisPoint,project,flat,xyz,vec,AxisMove.act,onH,neg_div]
theorem axisConjugate (m : AxisMove) (u : Dir) (p : Point) :
    axisPoint m (changeFrame u p) = changeFrame (axisDir m u) (axisPoint m p) := by
  unfold changeFrame
  have h : onH m (flip (castT u.val) (liftPoint p)) =
      flip (castT (axisDir m u).val) (liftPoint (axisPoint m p)) := by
    rw [axisFlip]; change flip (m.act (castT u.val)) _ = flip (castT (m.act u.val)) _
    rw [castAct]; rfl
  have pos : 0 < pair (onH m (flip (castT u.val) (liftPoint p))) (onH m (flip (castT u.val) (liftPoint p))) := by
    rw [h,flip_pair _ (normDir _)]; exact lift_pos _
  rw [axisProject _ _ _ pos]; congr 1

theorem axisOrbit (m : AxisMove) (ws : List Dir) (f : Fin 56) : axisPoint m '' orbitCell ws f ∈ family := by
  induction ws with
  | nil =>
    obtain ⟨g,eg⟩ := axisBase m f
    refine ⟨[],g,?_⟩
    rw [orbitDelaunay,orbitDelaunay,axisPrimal]; exact congrArg primal eg
  | cons u ws ih =>
    obtain ⟨w,g,eq⟩ := ih
    have route : axisPoint m '' (changeFrame u '' orbitCell ws f) =
        changeFrame (axisDir m u) '' (axisPoint m '' orbitCell ws f) := by
      rw [Set.image_image,Set.image_image]
      exact congrArg (fun fn => fn '' orbitCell ws f) (funext (axisConjugate m u))
    exact ⟨axisDir m u :: w,g,by rw [← reflectOrbit,route,eq,reflectOrbit]⟩
theorem axisSymmetry (m : AxisMove) : maps (axisMotion m) family family := by
  intro A; constructor
  · rintro ⟨w,f,rfl⟩; exact axisOrbit m w f
  · rintro ⟨w,f,eq⟩
    have h := axisOrbit m w f
    change axisPoint m '' A = _ at eq; rw [← eq,Set.image_image] at h
    simpa [twicePoint] using h

#print axioms axisSymmetry
end Census.Waterman
