import WaterCells
namespace Census.Waterman
open Geometry SiteSolids Projective Set

def dualEval (l : R4) (a : H ℝ) := dot (l 0,l 1,l 2) a.1 + l 3*a.2
theorem dualPoint (l : R4) (x : Point) : dualEval l (liftPoint x) = linear l (hom x.val) := by
  simp [dualEval,liftPoint,affineLinear,flat,xyz,V.dot,dot]
theorem dualScale (l : R4) (a : H ℝ) (k : ℝ) : dualEval l (scaled a k) = k*dualEval l a := by
  simp [dualEval,dot,scaled]; ring
noncomputable def reflectedForm (u : Dir) (l : R4) : R4 :=
  let t := castT u.val
  let d := dot (l 0,l 1,l 2) t+7*l 3
  four (l 0-d*t.1) (l 1-d*t.2.1) (l 2-d*t.2.2) (l 3+d)
theorem evalFlip (u : Dir) (l : R4) (a : H ℝ) :
    dualEval l (flip (castT u.val) a) = dualEval (reflectedForm u l) a := by
  simp [dualEval,flip,dot,reflectedForm,four]; ring
theorem reflectForm (u : Dir) (l : R4) (x : Point) :
    linear l (hom (changeFrame u x).val) = scaleAt u x * linear (reflectedForm u l) (hom x.val) := by
  rw [← dualPoint,changed,dualScale,evalFlip,dualPoint]

theorem mapHull (u : Dir) (S : Set Point) {p : Point} (h : p ∈ hull S) :
    changeFrame u p ∈ hull (changeFrame u '' S) := by
  intro l bound
  rw [reflectForm]
  apply mul_nonpos_of_nonneg_of_nonpos (scale_pos u p).le
  apply h
  intro x hx
  have b := bound (changeFrame u x) ⟨_,hx,rfl⟩
  rw [reflectForm] at b
  exact nonpos_of_mul_nonpos_right b (scale_pos u x)

theorem flipHull (u : Dir) (S : Set Point) :
    changeFrame u '' hull S = hull (changeFrame u '' S) := by
  have back : changeFrame u '' (changeFrame u '' S) = S := by
    ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; simpa using ha
    · intro hx; exact ⟨_,⟨_,hx,rfl⟩,change_twice u x⟩
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩; exact mapHull u S hp
  · intro hx; refine ⟨_,?_,change_twice u x⟩
    simpa only [back] using mapHull u _ hx

theorem liftLocated (s : Site) : liftPoint (located s) = scaled (castH s.val) (1/(s.val.2:ℝ)) :=
  projLift _ _ (by change 0 < (s.val.2 : ℝ); exact_mod_cast s.property.2.1)

theorem locatedStep (u : Dir) (s : Site) : changeFrame u (located s) = located (step u s) := by
  apply flat_inj
  have eq := changed u (located s)
  rw [liftLocated,scaled_flip,← cast_flip] at eq
  let a := castH (step u s).val
  let k := (1/(s.val.2:ℝ))*scaleAt u (located s)
  have comp (j : T ℝ → ℝ) (scale : ∀ a b, j (scaled a b).1 = j a.1*b) :
      j (flat (changeFrame u (located s))) = j a.1*k := by
    change j (liftPoint (changeFrame u (located s))).1 = _
    rw [eq,scale,scale]; dsimp [a,k,step]; ring
  have time := congrArg Prod.snd eq
  change 1 = a.2*(1/(s.val.2:ℝ))*scaleAt u (located s) at time
  have tk : a.2*k = 1 := by dsimp [k]; linarith only [time, mul_assoc a.2 (1/(s.val.2:ℝ)) (scaleAt u (located s))]
  have pos : a.2 ≠ 0 := by change ((step u s).val.2 : ℝ) ≠ 0; exact_mod_cast (step u s).property.2.1.ne'
  have hk : k = 1/a.2 := (eq_div_iff pos).mpr (by linarith only [mul_comm k a.2,tk])
  apply Prod.ext
  · exact (comp Prod.fst (fun _ _ => rfl)).trans (by rw [hk]; change _ = a.1.1/a.2; ring)
  · apply Prod.ext
    · exact (comp (fun x => x.2.1) (fun _ _ => rfl)).trans (by rw [hk]; change _ = a.1.2.1/a.2; ring)
    · exact (comp (fun x => x.2.2) (fun _ _ => rfl)).trans (by rw [hk]; change _ = a.1.2.2/a.2; ring)

theorem distanceToSite (p : Point) (s : Site) : coshSq p (located s) =
    (cost p s)^2 / pair (liftPoint p) (liftPoint p) := by
  rw [cformula,liftLocated]
  have scaledOne : liftPoint p = scaled (liftPoint p) 1 := by simp [scaled]
  conv_lhs => lhs; lhs; lhs; rw [scaledOne]
  rw [scaled_pair,scaled_pair,cast_pair,s.property.1]
  have ht : (s.val.2 : ℝ) ≠ 0 := by exact_mod_cast s.property.2.1.ne'
  unfold cost; push_cast; field_simp [(lift_pos p).ne',ht]

theorem nearestImage (u : Dir) (c : Point) :
    changeFrame u '' (located '' {s : Site | c ∈ region s}) =
      located '' {s : Site | changeFrame u c ∈ region s} := by
  ext p; constructor
  · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩
    exact ⟨step u s,(equivRegion u c s).mpr h,(locatedStep u s).symm⟩
  · rintro ⟨s,h,rfl⟩
    have hs := (equivRegion u c (step u s)).mp (by simpa using h)
    exact ⟨_,⟨_,hs,rfl⟩,by rw [locatedStep,step_step]⟩

noncomputable def primal (c : Point) := hull (located '' {s : Site | c ∈ region s})
theorem primalReflect (u : Dir) (c : Point) : changeFrame u '' primal c = primal (changeFrame u c) := by
  rw [primal,flipHull,nearestImage,primal]

theorem fixedCell (f : Fin 56) (u : Dir) (wall : dot u.val (waterRow f).normal = (waterRow f).height) :
    changeFrame u '' cell (motion physical) setup4.kind f = cell (motion physical) setup4.kind f := by
  rw [delaunayCell]; change changeFrame u '' primal (circumcenter f) = _
  have eq : changeFrame u (circumcenter f) = circumcenter f :=
    wallFixed u (circumcenter f) (((waterRow f).wall (waterValid f) u).mpr wall)
  rw [primalReflect,eq]; rfl

#print axioms distanceToSite
#print axioms primalReflect
#print axioms fixedCell
end Census.Waterman
