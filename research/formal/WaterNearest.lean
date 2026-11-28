import WaterMosaic
namespace Census.Waterman
open Set Geometry

def componentList : List Int := [-3,-2,-1,0,1,2,3]
def directions : List (T Int) := (componentList.flatMap fun a =>
  componentList.flatMap fun b => componentList.map fun c => (a,b,c)).filter fun u => dot u u == 9

theorem mem_directions (u : Dir) : u.val ∈ directions := by
  rcases u with ⟨⟨a,b,c⟩,eq⟩
  change a*a+b*b+c*c = 9 at eq
  have component (i : Int) (h : i*i ≤ 9) : i ∈ componentList := by
    have lo : -3 ≤ i := by by_contra! e; nlinarith [show i ≤ -4 by omega,sq_nonneg (i+4)]
    have hi : i ≤ 3 := by by_contra! e; nlinarith [show 4 ≤ i by omega,sq_nonneg (i-4)]
    simp [componentList]; omega
  have ha := component a (by nlinarith [sq_nonneg b,sq_nonneg c])
  have hb := component b (by nlinarith [sq_nonneg a,sq_nonneg c])
  have hc := component c (by nlinarith [sq_nonneg a,sq_nonneg b])
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
    ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩,by simpa [dot] using eq⟩

/-- A rational circumcenter and its proposed list of homogeneous lattice sites. -/
structure SphereRow where
  normal : T Int
  height : Int
  vertices : List (H Int)

def SphereRow.test (r : SphereRow) : Bool :=
  decide (0 < r.height) && r.vertices.contains root.val &&
  directions.all (fun u => decide (dot u r.normal ≤ r.height)) &&
  r.vertices.all (fun a => decide (pair a a = 1 ∧ 0 < a.2 ∧ a.2 % 7 = 1 ∧
    a.2*r.height-7*dot a.1 r.normal = r.height)) &&
  directions.all (fun u => decide (dot u r.normal ≠ r.height) ||
    r.vertices.all (fun a => r.vertices.contains (flip u a)))

structure SphereRow.Valid (r : SphereRow) : Prop where
  positive : 0 < r.height
  base : root.val ∈ r.vertices
  support : ∀ u : Dir, dot u.val r.normal ≤ r.height
  tied : ∀ v ∈ r.vertices, pair v v = 1 ∧ 0 < v.2 ∧ v.2 % 7 = 1 ∧
    v.2*r.height-7*dot v.1 r.normal = r.height
  closed : ∀ u : Dir, dot u.val r.normal = r.height → ∀ v ∈ r.vertices, flip u.val v ∈ r.vertices

theorem SphereRow.verify {r : SphereRow} (h : r.test = true) : r.Valid := by
  simp only [SphereRow.test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp,base⟩,sp⟩,ti⟩,cl⟩ := h
  refine ⟨of_decide_eq_true hp,by simpa using base,fun u => of_decide_eq_true
    (List.all_eq_true.mp sp u.val (mem_directions u)),fun v hv => of_decide_eq_true
    (List.all_eq_true.mp ti v hv),?_⟩
  intro u eq v hv
  have row := List.all_eq_true.mp cl u.val (mem_directions u)
  have sub : r.vertices.all (fun a => r.vertices.contains (flip u.val a)) = true := by
    simpa only [eq,ne_eq,not_true_eq_false,decide_false,Bool.false_or] using row
  simpa using List.all_eq_true.mp sub v hv

noncomputable def SphereRow.xyz (r : SphereRow) : T ℝ :=
  ((r.normal.1:ℝ)/r.height,(r.normal.2.1:ℝ)/r.height,(r.normal.2.2:ℝ)/r.height)

theorem SphereRow.eval (r : SphereRow) (u : T Int) :
    dot (castT u) r.xyz = ((dot u r.normal : Int) : ℝ)/r.height := by
  simp [SphereRow.xyz,castT,dot]; ring

theorem SphereRow.window {r : SphereRow} (v : r.Valid) : Window r.xyz := by
  intro u; rw [r.eval,div_le_one (by exact_mod_cast v.positive)]; exact_mod_cast v.support u
noncomputable def SphereRow.center {r : SphereRow} (v : r.Valid) : Point := embedWindow ⟨_,r.window v⟩

theorem SphereRow.wall {r : SphereRow} (v : r.Valid) (u : Dir) :
    dot (castT u.val) (flat (r.center v)) = 1 ↔ dot u.val r.normal = r.height := by
  change dot (castT u.val) r.xyz = 1 ↔ _
  rw [r.eval,div_eq_one_iff_eq (by exact_mod_cast v.positive.ne')]; norm_cast

theorem SphereRow.complete {r : SphereRow} (v : r.Valid) (s : Site) (hs : r.center v ∈ region s) :
    s.val ∈ r.vertices := by
  by_cases eq : s = root
  · simpa [eq] using v.base
  · obtain ⟨u,less⟩ := descending eq
    have hr := (rootWindow (r.center v)).mpr (r.window v)
    have eqn := firstWallEq _ s hr hs u less
    have fix := wallFixed u _ eqn
    have shifted := (equivRegion u (r.center v) s).mpr hs
    rw [fix] at shifted
    have prev := SphereRow.complete v (step u s) shifted
    have endpt := v.closed u ((r.wall v u).mp eqn) (step u s).val prev
    change (step u (step u s)).val ∈ r.vertices at endpt
    simpa using endpt
termination_by s.val.2.toNat
decreasing_by exact (Int.toNat_lt_toNat s.property.2.1).mpr less

theorem SphereRow.nearest {r : SphereRow} (v : r.Valid) (s : Site) :
    r.center v ∈ region s ↔ s.val ∈ r.vertices := by
  refine ⟨r.complete v s,?_⟩
  intro hs
  have eqn := (v.tied _ hs).2.2.2
  have symm : dot r.xyz (castT s.val.1) = dot (castT s.val.1) r.xyz := by unfold dot; ring
  have ce : cost (r.center v) s = 1 := by
    change 1*(s.val.2:ℝ)-7*dot r.xyz (castT s.val.1) = 1
    rw [symm,r.eval]
    have d : (r.height : ℝ) ≠ 0 := by exact_mod_cast v.positive.ne'
    field_simp [d]; exact_mod_cast eqn
  intro z
  rw [ce]
  simpa [cost,pair,liftPoint,castH,castT,dot,root] using (rootWindow (r.center v)).mpr (r.window v) z

noncomputable def located (s : Site) : Point := project (castH s.val) (by rw [cast_pair,s.property.1]; norm_num)

#print axioms SphereRow.nearest
end Census.Waterman
