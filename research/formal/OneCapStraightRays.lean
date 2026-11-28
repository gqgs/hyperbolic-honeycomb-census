import OneCapStraightChecks
import OneCapRootStar

/-! Actual geometric edge endpoints and both ends of the certified edge moves. -/
namespace Census.OneCap.Straight
open Geometry Projective SiteSolids SiteFan PrimalOrbit Physical Set Coarse FlagDevelopment.Models

private theorem coord_eq (f : Fin 56) (i : Fin 3) (d : Dir) (h : setup0.fan.ray f i = vec d) :
    (1/24:ℝ) • setup0.fan.v f i = keyPoint (col d) := by
  rw [SiteFan.Data.v,h]
  ext <;> simp [keyPoint,col,Projective.four,castV,div_eq_inv_mul]

theorem dir_seed (d : Dir) :
    ∃ (f : Fin 56) (y : Point), y ∈ placedSeeds physical f ∧
      Represents y (col d) ∧ coshSq origin y = 64 := by
  obtain ⟨f,i,matchRay⟩ := origin_hit d
  obtain ⟨b,hb,coords,metric,_⟩ := edges0 f i
  exact ⟨f,b,hb,represents_flat.mpr ⟨by change (0:Int)<24; decide,coords.trans (coord_eq f i d matchRay)⟩,metric⟩

noncomputable def sitePoint (d : Dir) := (dir_seed d).choose_spec.choose
theorem site_info (d : Dir) :
    sitePoint d ∈ placedSeeds physical (dir_seed d).choose ∧
      Represents (sitePoint d) (col d) ∧ coshSq origin (sitePoint d) = 64 := (dir_seed d).choose_spec.choose_spec

theorem point_inj : Function.Injective sitePoint := by
  intro d s h
  have coord := ((represents_flat.mp (site_info d).2.1).2).symm.trans
    ((congrArg flat h).trans (represents_flat.mp (site_info s).2.1).2)
  have eq : vec d = vec s := by
    have a := congrArg Prod.fst coord
    have b := congrArg (fun z : XYZ => z.2.1) coord
    have c := congrArg (fun z : XYZ => z.2.2) coord
    simp [keyPoint,col,Projective.four] at a b c
    have peel (m n : Int) (eq : (m:ℝ)/24 = (n:ℝ)/24) : m=n := by
      exact_mod_cast (show (m:ℝ)=(n:ℝ) by linarith)
    exact Prod.ext (peel _ _ a) (Prod.ext (peel _ _ b) (peel _ _ c))
  exact (show ∀ a b : Dir, vec a = vec b → a=b from by decide +kernel) d s eq

theorem orig_rep : Represents origin orig := by
  apply represents_flat.mpr
  have a : orig 0 = 0 := by decide
  have b : orig 1 = 0 := by decide
  have c : orig 2 = 0 := by decide
  have t : orig 3 = 1 := by decide
  refine ⟨t ▸ (by decide : (0:Int)<1),?_⟩
  simp [keyPoint,a,b,c,t,flat,origin,xyz]

theorem root_cell_ray {f : Fin 56} {y : Point} (hy : y ∈ placedSeeds physical f)
    (edge : coshSq origin y = 64) : ∃ d : Dir, y = sitePoint d := by
  obtain ⟨y,⟨z,hz,hy⟩,rfl⟩ := hy
  have e : y = placedSite _ z hz := Subtype.ext hy
  subst y
  let v := RootData.column f z
  have rep : Represents ((motion physical f).toEquiv (placedSite _ z hz)) v :=
    ⟨rawTime_pos (physical.motions _) _ z hz,placedHom (physical.motions _) _ z hz⟩
  have dist := score_homogeneous orig_rep.2 rep.2 orig_rep.1 rep.1
  have norm0 : ip4 orig orig = 1 := by decide
  have n : ip4 orig v = v 3 := by simp [ip4,orig,Projective.four]
  rw [edge,n,norm0,Int.cast_one,one_mul] at dist
  have nz : (ip4 v v:ℝ) ≠ 0 := by
    intro eq
    rw [eq,div_zero] at dist
    norm_num at dist
  have test : v 3 ^ 2 = 64 * ip4 v v := by exact_mod_cast (eq_div_iff nz).mp dist |>.symm
  obtain ⟨d,same⟩ := of_decide_eq_true (List.all_eq_true.mp (seed_checked f) z hz) test
  exact ⟨d,flat_inj ((key_coord (v:=physical) hz same).trans
    (represents_flat.mp (site_info d).2.1).2.symm)⟩

theorem straight_dist (d s : Dir) : coshSq (sitePoint d) (sitePoint s) = 16129 ↔
    ip4 (col d) (col s)^2 = 16129*81 := by
  have a := (site_info d).2.1
  have b := (site_info s).2.1
  rw [score_homogeneous a.2 b.2 a.1 b.1,(lengths d).1,(lengths s).1]
  norm_num
  rw [div_eq_iff (by norm_num : (81:ℝ) ≠ 0)]
  norm_cast

noncomputable def rootFlag (e : Fin 2) (d : Dir) :=
  finish ((system e).base 0) (path d)

noncomputable def crossed (e : Fin 2) (d : Dir) := (system e).rank 0 0 (rootFlag e d)

theorem cross_points (e : Fin 2) (d : Dir) :
    (crossed e d).val.2.val origin = sitePoint d ∧
    (crossed e d).val.2.val (sitePoint (backDir e d)) = origin := by
  obtain ⟨off,a,b,c,fix⟩ := edgeCode e d
  have frame0 : ResidueData.actualFrame (ResidueData.frame (RootData.start e)) = 1 := by
    apply Subtype.ext
    exact ResidueFan.lifts_unique (ResidueData.row_lifts _) (ResidueFan.lifts_id
      (d:=1) (by decide) (RootData.first_row e).2)
  obtain ⟨hs,hf⟩ := Coarse.Root.read_word ((system e).base 0) (RootData.start e)
    (RootData.first_row e).1.symm frame0.symm (path d) off
  change (rootFlag e d).val.1 = st e d at hs
  change (rootFlag e d).val.2 = ResidueData.actualFrame (ResidueData.frame (row e d)) at hf
  let f := ResidueData.frame (row e d)
  let sh := index e (st e d) 0
  have stepO : Represents ((mapFrame sh).val origin) (col (nativeDir d)) :=
    represents_act (validPlacement sh).forwardSim orig_rep a
  have stepB : Represents ((mapFrame sh).val (sitePoint (backDir e d))) orig :=
    represents_act (validPlacement sh).forwardSim (site_info _).2.1 c
  change ((rootFlag e d).val.2 * (system e).shift 0 (rootFlag e d).val.1).val origin = _ ∧
    ((rootFlag e d).val.2 * (system e).shift 0 (rootFlag e d).val.1).val _ = _
  rw [hs,hf]
  exact ⟨represents_unique (represents_act (ResidueData.validPlacement f).forwardSim stepO b) (site_info _).2.1,
    represents_unique (represents_act (ResidueData.validPlacement f).forwardSim stepB fix) orig_rep⟩

#print axioms root_cell_ray
#print axioms cross_points
end Census.OneCap.Straight
