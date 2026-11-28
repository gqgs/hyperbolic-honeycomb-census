import GeometricMarkedCell
import GeometricLinkLanguage
import GeometricVertexFanPrefix
import GeometricRoundEdgeCount

namespace Census.Geometry.Recovery.SiteSphere.FanRecognition
open Machine
variable {X : Tiling} {o : Point} {L : Type*} {G : RootLink.Graph L}

/-- Coordinate checks on the ordered rows of a proposed local graph.
The third rank crosses the unique physical facet through the two retained edges. -/
structure Rows (G : RootLink.Graph L) (Z : L → Fin 3 → Triple) (A : Set (Set Triple)) : Prop where
  member : ∀ l, Set.range (Z l) ∈ A
  separate : ∀ l, Function.Injective (Z l)
  first : ∀ l i, Z (G.step 0 l) i = Z l ((Equiv.swap 0 1) i)
  second : ∀ l i, Z (G.step 1 l) i = Z l ((Equiv.swap 1 2) i)
  facet0 : ∀ l, Z (G.step 2 l) 0 = Z l 0
  facet1 : ∀ l, Z (G.step 2 l) 1 = Z l 1
  facetChanged : ∀ l, Z (G.step 2 l) 2 ≠ Z l 2
  gram : ∀ l i j, dot (Z l i) (Z l j) = (gval (G.tag l) i j : ℝ)

private noncomputable def placed (F : Triple → Triple) (u : AtSite X.val o) (i : Fin 3) := F (xyz3 u.val i)

private theorem ray (u : AtSite X.val o) (i : Fin 3) : xyz3 u.val i=direction o (u.val.neighbor i) := by
  change direction u.val.x (u.val.neighbor i)=_
  rw [u.property]

private theorem tip {F : Triple→Triple} (inj : Function.Injective F) {u v : AtSite X.val o} {i : Fin 3}
    (h : placed F u i=placed F v i) : u.val.neighbor i=v.val.neighbor i := by
  have h' := inj h
  rw [ray u i,ray v i] at h'
  have eu := u.val.edges i
  have ev := v.val.edges i
  rw [u.property] at eu
  rw [v.property] at ev
  exact direction_injective o eu ev h'

private theorem ext_points {Y : Family} {a b : Geometry.Flag Y}
    (k : a.kind=b.kind) (c : a.cell=b.cell) (x : a.x=b.x) (n : ∀ i, a.neighbor i=b.neighbor i) : a=b := by
  have := funext n
  cases a; cases b; congr

private theorem placed_injective {F : Triple→Triple} (inj : Function.Injective F) :
    Function.Injective (placed (X:=X) (o:=o) F) := by
  intro u v h
  have n (i) := tip inj (congrFun h i)
  have x := u.property.trans v.property.symm
  obtain ⟨_,m,_⟩ := (MarkedCell.matching u.val v.val).mp (type_invariant (g:=Motion.id) n)
  exact Subtype.ext (ext_points m.kind (MarkedCell.cell_of_tips x n) x n)

private theorem across {u v : AtSite X.val o} (a : v.val.neighbor 0=u.val.neighbor 0)
    (b : v.val.neighbor 1=u.val.neighbor 1) (ne : v≠u) : v=siteMove 2 u := by
  have e : ends u=ends v := by unfold ends; rw [a,b]
  obtain ⟨⟨s,t⟩,eq,_⟩ := (four_flags u v).mp e
  have diff : u.val.neighbor 1≠u.val.neighbor 0 := fun h => (by decide : (1:Fin 3)≠0) (u.val.separate h)
  cases t
  · cases s
    · exact (ne eq.symm).elim
    · exact eq.symm
  · have wrong := (congrArg (fun w : AtSite X.val o => w.val.neighbor 0) eq).trans a
    cases s
    · exact (diff wrong).elim
    · exact (diff ((FacetRank.step u.val).second.symm.trans wrong)).elim

private theorem realize {F : Triple→Triple} {Z : Fin 3→Triple} (zinj : Function.Injective Z)
    {u : AtSite X.val o} (eq : VertexFan.vertexSet F u.val=Set.range Z) :
    ∃ v : AtSite X.val o, placed F v=Z := by
  classical
  have hit (i) : ∃ j, placed F u j=Z i := by
    change Z i ∈ VertexFan.vertexSet F u.val
    rw [eq]
    exact Set.mem_range_self i
  let e (i) := (hit i).choose
  have he i : placed F u (e i)=Z i := (hit i).choose_spec
  have ei : Function.Injective e := by
    intro i j q
    exact zinj ((he i).symm.trans ((congrArg (placed F u) q).trans (he j)))
  let s := Equiv.ofBijective e ⟨ei,Finite.surjective_of_injective ei⟩
  exact ⟨⟨reorder s u.val,u.property⟩,funext he⟩

/-- Setwise coordinate recognition recovers the three actual site ranks and
the complete Gram type of each ordered flag. -/
noncomputable def markOfCoordinates (count : Nat.card L=336) (root : L)
    (F : Triple→Triple) (inj : Function.Injective F)
    (metric : ∀ a b, dot (F a) (F b)=dot a b)
    {Z : L → Fin 3 → Triple} {A : Set (Set Triple)} (rows : Rows G Z A)
    (physical : Set.range (fun u : AtSite X.val o => VertexFan.vertexSet F u.val)=A) : RootLink.Mark X o G := by
  classical
  have found (l : L) : ∃ v : AtSite X.val o, placed F v=Z l := by
    obtain ⟨u,hu⟩ := physical ▸ rows.member l
    exact realize (rows.separate l) hu
  let row l := (found l).choose
  have hrow l : placed F (row l)=Z l := (found l).choose_spec
  apply RootLink.ofRows count root row
  · intro l r
    fin_cases r
    · apply placed_injective inj
      ext1 i
      exact (congrFun (hrow _) i).trans ((rows.first l i).trans (congrFun (hrow l) _).symm)
    · apply placed_injective inj
      ext1 i
      exact (congrFun (hrow _) i).trans ((rows.second l i).trans (congrFun (hrow l) _).symm)
    · have lift (i) (h : Z (G.step 2 l) i=Z l i) :=
        tip inj ((congrFun (hrow _) i).trans (h.trans (congrFun (hrow _) i).symm))
      apply across (lift 0 (rows.facet0 l)) (lift 1 (rows.facet1 l))
      intro same
      exact rows.facetChanged l ((congrFun (hrow _) 2).symm.trans
        ((congrArg (fun u : AtSite X.val o => placed F u 2) same).trans (congrFun (hrow _) 2)))
  · intro l
    have uniq : ∀ s t : Fin 7, (∀ i j : Fin 3, gval s i j=gval t i j) → s=t := by decide +kernel
    apply uniq
    intro i j
    have h := (rows.gram l i j).symm
    rw [←hrow l] at h
    exact_mod_cast h.trans ((metric _ _).trans (xyz_dot (row l).val i j))

#print axioms markOfCoordinates
end Census.Geometry.Recovery.SiteSphere.FanRecognition
