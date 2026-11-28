import GeometricSphericalLink

/-! Unordered pairs of actual edge-neighbor endpoints index the link edges.
The two endpoint orders and the two incident owners give the four physical
ordered flags in every fiber. -/
namespace Census.Geometry.Recovery.SiteSphere
open Machine Set
variable {X : Tiling} {o : Point}

def ends (u : AtSite X.val o) : Set Point := {u.val.neighbor 0,u.val.neighbor 1}
abbrev EdgeSet (X : Tiling) (o : Point) := Set.range (ends (X:=X) (o:=o))
def edgeKey (u : AtSite X.val o) : EdgeSet X o := ⟨ends u,u,rfl⟩

private noncomputable def side (u : AtSite X.val o) (b : Bool) : AtSite X.val o :=
  if b then siteMove 2 u else u
private noncomputable def copies (u : AtSite X.val o) (b : Bool × Bool) : AtSite X.val o :=
  if b.2 then siteMove 0 (side u b.1) else side u b.1

private theorem first (u : AtSite X.val o) (b : Bool × Bool) :
    (copies u b).val.neighbor 0=if b.2 then u.val.neighbor 1 else u.val.neighbor 0 := by
  rcases b with ⟨i,j⟩; cases i <;> cases j
  · rfl
  · rfl
  · exact (FacetRank.step u.val).first
  · exact (FacetRank.step u.val).second

private theorem second (u : AtSite X.val o) (b : Bool × Bool) :
    (copies u b).val.neighbor 1=if b.2 then u.val.neighbor 0 else u.val.neighbor 1 := by
  rcases b with ⟨i,j⟩; cases i <;> cases j
  · rfl
  · rfl
  · exact (FacetRank.step u.val).second
  · exact (FacetRank.step u.val).first

private theorem owner (u : AtSite X.val o) (b : Bool × Bool) :
    (copies u b).val.cell=if b.1 then (FacetRank.next u.val).cell else u.val.cell := by
  rcases b with ⟨i,j⟩; cases i <;> cases j <;> rfl

private theorem unmarked (u : AtSite X.val o) (b : Bool × Bool) : ends (copies u b)=ends u := by
  apply Set.pair_eq_pair_iff.mpr
  rcases b with ⟨i,j⟩
  cases j
  · left; exact ⟨first u _,second u _⟩
  · right; exact ⟨first u _,second u _⟩

private theorem separate (u : AtSite X.val o) : Function.Injective (copies u) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have h := (owner u _).symm.trans ((congrArg (fun v : AtSite X.val o => v.val.cell) eq).trans (owner u _))
  have k := (first u _).symm.trans ((congrArg (fun v : AtSite X.val o => v.val.neighbor 0) eq).trans (first u _))
  have cel : (FacetRank.next u.val).cell≠u.val.cell := (FacetRank.step u.val).cell ▸ (Flag.incidence u.val).incident.2.1
  have tip : u.val.neighbor 0≠u.val.neighbor 1 := fun e => (by decide : (0:Fin 3)≠1) (u.val.separate e)
  have ac : a=c := by cases a <;> cases c <;> simp_all
  have bd : b=d := by cases b <;> cases d <;> simp_all
  exact Prod.ext ac bd

private theorem ordered (u v : AtSite X.val o) (firstEq : v.val.neighbor 0=u.val.neighbor 0)
    (secondEq : v.val.neighbor 1=u.val.neighbor 1) : ∃ b, side u b=v := by
  let f := u.val
  let g := v.val
  have root : g.x=f.x := v.property.trans u.property.symm
  by_cases owners : g.cell=f.cell
  · refine ⟨false,Subtype.ext ?_⟩
    let opp := (FacetRank.step f).symm
    exact FacetRank.deterministic opp
      ⟨owners.trans opp.cell,root.trans opp.root,firstEq.trans opp.first,secondEq.trans opp.second⟩
  · refine ⟨true,Subtype.ext (FacetRank.deterministic (FacetRank.step f) ?_)⟩
    have inside {s : Geometry.Flag X.val} : flagTriple s ⊆ s.cell := by
      intro z hz
      rcases hz with h|h|h
      · exact h ▸ (corner_peak (Edge.flag_corner s)).1
      · exact h ▸ (corner_peak (Edge.edge_corner s 0)).1
      · exact h ▸ (corner_peak (Edge.edge_corner s 1)).1
    have trio : flagTriple g=flagTriple f := by unfold flagTriple; rw [root,firstEq,secondEq]
    have common : flagTriple f⊆f.cell∩g.cell := fun z hz => ⟨inside hz,inside (trio ▸ hz)⟩
    have contact : (f.cell∩g.cell).Nonempty := ⟨f.x,common (Set.mem_insert ..)⟩
    have faces := (X.property.faceToFace _ f.memberX _ g.memberX (Ne.symm owners)).resolve_left contact.ne_empty
    have inter := selected_unique faces.1 common
    exact ⟨(unique_facet_neighbor X f.memberX (selected_face f).1 (selected_face f).2.2).unique ⟨g.memberX,owners,inter,inter ▸ faces.2⟩ (Flag.incidence f).incident,
      root,firstEq,secondEq⟩

theorem four_flags (u v : AtSite X.val o) : ends u=ends v ↔ ∃! b, copies u b=v := by
  constructor
  · intro eq
    have choose : ∃ b, copies u b=v := by
      rcases Set.pair_eq_pair_iff.mp eq.symm with h|h
      · obtain ⟨b,hit⟩ := ordered u v h.1 h.2
        exact ⟨(b,false),hit⟩
      · let w := siteMove 0 v
        obtain ⟨b,hit⟩ := ordered u w h.2 h.1
        refine ⟨(b,true),?_⟩
        change siteMove 0 (side u b)=v
        rw [hit]; apply Subtype.ext
        exact move_involutive (X:=X) 1 v.val
    obtain ⟨b,h⟩ := choose
    exact ⟨b,h,fun c hc => separate u (hc.trans h.symm)⟩
  · rintro ⟨b,rfl,_⟩
    exact (unmarked u b).symm

noncomputable def edgeFiber (s : EdgeSet X o) : (Bool×Bool) ≃ {v : AtSite X.val o // edgeKey v=s} := by
  let u := s.property.choose
  have hit : ends u=s.val := s.property.choose_spec
  apply Equiv.ofBijective (fun b => ⟨copies u b,Subtype.ext ((unmarked u b).trans hit)⟩)
  constructor
  · intro b c eq
    exact separate u (congrArg Subtype.val eq)
  · intro ⟨v,eq⟩
    obtain ⟨b,h,_⟩ := (four_flags u v).mp (hit.trans ((congrArg Subtype.val eq).symm))
    exact ⟨b,Subtype.ext h⟩

theorem edges_count (ho : site X.val o) : Nat.card (EdgeSet X o)=84 := by
  let parts := (Equiv.sigmaFiberEquiv (edgeKey (X:=X) (o:=o))).symm.trans
    ((Equiv.sigmaCongrRight (fun s => (edgeFiber s).symm)).trans (Equiv.sigmaEquivProd _ _))
  have h := (Nat.card_congr parts).symm.trans (card_root_flags X ho)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool)] at h
  change Nat.card (EdgeSet X o)*(2*2)=336 at h
  omega

#print axioms four_flags
#print axioms edges_count
end Census.Geometry.Recovery.SiteSphere
