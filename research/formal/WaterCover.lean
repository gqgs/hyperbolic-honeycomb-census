import WaterSubdivision
import WaterIsometries
namespace Census.Waterman
open Geometry Set SiteSolids Projective

theorem castAddEval (n : T ℝ) (a b : T Int) : dot n (castT (addT a b)) =
    dot n (castT a)+dot n (castT b) := by simp [addT,castT,dot]; ring
theorem castTimesEval (n : T ℝ) (v : T Int) (d : Int) :
    dot n (castT (timesT v d)) = dot n (castT v)*(d:ℝ) := by simp [timesT,castT,dot]; ring

theorem totalBound (n : T ℝ) (b : ℝ) (vs : List (H Int))
    (h : ∀ v ∈ vs, dot n (castT v.1) ≤ b*v.2) : dot n (castT (total vs).1) ≤ b*(total vs).2 := by
  induction vs with
  | nil => simp [total,castT,dot]
  | cons a vs ih =>
    have tailBound := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have headBound := h a List.mem_cons_self
    simp only [total,castAddEval,Int.cast_add,mul_add]
    exact add_le_add headBound tailBound

theorem collinearBound (n : T ℝ) (b : ℝ) (p : H Int) (u v : T Int)
    (bound : dot n (castT p.1) ≤ b*p.2) (tpos : 0 < p.2) (dpos : 0 < dot u v)
    (eq : timesT p.1 (dot u v) = timesT v p.2) :
    dot n (castT v) ≤ b * dot (castT u) (castT v) := by
  have relation := congrArg (fun a => dot n (castT a)) eq
  change dot n (castT (timesT _ _)) = dot n (castT (timesT _ _)) at relation
  simp only [castTimesEval] at relation
  rw [cast_dot]
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast tpos : 0 < (p.2:ℝ))).mp
  rw [← relation]
  linarith only [mul_le_mul_of_nonneg_right bound (by exact_mod_cast dpos.le : 0 ≤ ((dot u v : Int) : ℝ)),
    mul_right_comm b (p.2:ℝ) ((dot u v : Int) : ℝ)]

theorem verticesBound (f : Fin 56) (l : R4)
    (h : ∀ y ∈ placedSeeds physical f, linear l (hom y.val) ≤ 0)
    (v : H Int) (hv : v ∈ (waterRow f).vertices) :
    dot (l 0,l 1,l 2) (castT v.1) ≤ (-l 3)*v.2 := by
  obtain ⟨eq,pos,mod7,_⟩ := (waterValid f).tied _ hv
  let s : Site := ⟨v,eq,pos,mod7⟩
  have hs : located s ∈ placedSeeds physical f := by
    rw [placed_eq_nearest]; exact ⟨s,((waterRow f).nearest (waterValid f) s).mpr hv,rfl⟩
  have bd := h _ hs
  rw [← dualPoint,liftLocated,dualScale] at bd
  have b' := nonpos_of_mul_nonpos_right bd (one_div_pos.mpr (by exact_mod_cast pos : 0 < (v.2:ℝ)))
  change dot (l 0,l 1,l 2) (castT v.1) + l 3 * (v.2:ℝ) ≤ 0 at b'
  linarith only [b']

theorem rootSector (f : Fin 56) (x : Point) (window : x ∈ region root)
    (sector : flat x ∈ setup4.fan.cone f) : x ∈ cell (motion physical) setup4.kind f := by
  rw [cellHull]; intro l all
  let n : T ℝ := (l 0,l 1,l 2)
  let b := -l 3
  have base := all origin (seed_zero physical f)
  have bn : 0 ≤ b := by simpa [b,affineLinear,origin,V.dot] using base
  have bound := verticesBound f l all
  let d (i k : Fin 3) := dot n (castT (ray f k)) -
    b * dot (castT (sideDir f i)) (castT (ray f k))
  have expand (i : Fin 3) (y : T ℝ) : ∑ k, setup4.fan.coeff f y k * d i k =
      dot n y-b*dot (castT (sideDir f i)) y := by
    rw [expandLinear f n y,expandLinear f (castT (sideDir f i)) y,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; dsimp [d]; ring
  have test := of_decide_eq_true (subdivisionTest f)
  have edge (i) : d i i ≤ 0 := by
    obtain ⟨norm,eq,mem,_⟩ := test i
    have h := bound (_,8) mem
    have base' : dot n (castT (sideDir f i)) ≤ b*8 := h
    dsimp only [d]
    rw [eq,castTimesEval,castTimesEval,cast_dot,norm]
    push_cast
    linarith only [base',bn]
  have polygon (i j : Fin 3) (ne : i ≠ j) : d i i + d i j ≤ 0 := by
    let p := total (polygonSites f i j)
    let u := sideDir f i
    let v := addT (ray f i) (ray f j)
    obtain ⟨hp,hd,eq⟩ := (test i).2.2.2.2.2 j ne
    have bp : dot n (castT p.1) ≤ b*p.2 := totalBound _ _ _ (fun a ha => bound a (List.mem_filter.mp ha).1)
    have res := collinearBound n b p u v bp hp hd eq
    dsimp only [v] at res
    rw [castAddEval,castAddEval] at res
    dsimp only [d]; dsimp only [u] at res; linarith only [res]
  have center (i : Fin 3) : ∑ k, setup4.fan.coeff f (castT (mean f).1) k * d i k ≤ 0 := by
    rw [expand,cast_dot,(test i).2.2.2.1]
    exact sub_nonpos.mpr (totalBound _ _ _ bound)
  obtain ⟨i,hi⟩ := flagInequality (setup4.fan.coeff f (flat x)) (setup4.fan.coeff f (castT (mean f).1))
    sector (meanInterior f) d edge polygon center
  rw [expand] at hi
  have wall := (rootWindow x).mp window (⟨sideDir f i,(test i).1⟩ : Dir)
  change dot (castT (sideDir f i)) (flat x) ≤ 1 at wall
  rw [← dualPoint]
  change dot n (flat x) + l 3 * 1 ≤ 0
  dsimp only [b] at bn hi
  linarith only [hi,mul_le_mul_of_nonneg_left wall bn]

theorem coversRoot (x : Point) (hx : x ∈ region root) :
    ∃ f, x ∈ cell (motion physical) setup4.kind f := by
  obtain ⟨f,hf⟩ := SiteFan.Data.covers SiteFan.cert4 (flat x)
  exact ⟨f,rootSector f x hx hf⟩

noncomputable def word : List Dir → Frame
  | [] => Frame.id
  | u :: us => (word us).then (.reflect u)

theorem wordReach (s : Site) : ∃ us, (word us).site root = s := by
  by_cases h : s = root
  · exact ⟨[],h.symm⟩
  · obtain ⟨u,less⟩ := descending h
    obtain ⟨us,m⟩ := wordReach (step u s)
    exact ⟨u::us,by change step u ((word us).site root) = s; rw [m,step_step]⟩
termination_by s.val.2.toNat
decreasing_by exact (Int.toNat_lt_toNat s.property.2.1).mpr less

noncomputable def orbitCell (us : List Dir) (f : Fin 56) : Cell :=
  (word us).motion.toEquiv '' cell (motion physical) setup4.kind f

theorem orbitCovers (x : Point) : ∃ us f, x ∈ orbitCell us f := by
  obtain ⟨s,hs⟩ := regionCover x
  obtain ⟨us,eq⟩ := wordReach s
  let g := word us
  let y := g.motion.toEquiv.symm x
  have hy : y ∈ region root := (g.preserves y root).mp (by
    rw [g.motion.toEquiv.apply_symm_apply,eq]; exact hs)
  obtain ⟨f,hf⟩ := coversRoot y hy
  exact ⟨us,f,y,hf,g.motion.toEquiv.apply_symm_apply _⟩

theorem orbitDelaunay (us : List Dir) (f : Fin 56) : orbitCell us f = primal ((word us).motion.toEquiv (circumcenter f)) := by
  induction us with
  | nil => simpa [orbitCell,word,Frame.id,Motion.id] using delaunayCell f
  | cons u us ih =>
    change (fun x => changeFrame u ((word us).motion.toEquiv x)) '' _ = _
    rw [← Set.image_image]; change changeFrame u '' orbitCell us f = _
    rw [ih,primalReflect]; rfl

#print axioms rootSector
#print axioms orbitCovers
#print axioms orbitDelaunay
end Census.Waterman
