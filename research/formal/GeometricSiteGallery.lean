import GeometricMachinePacking

/-! At a site, test adjacency of cells by the three actual vertices of
a facet flag. The 56-node graph controls connectivity of the larger
336-flag site graph under ranks one, two and three. -/
namespace Census.Geometry.Recovery.Machine
open Set
variable {X : Tiling} {o : Point}

abbrev Node (X : Tiling) (o : Point) := Σ k : Kind, Incident X.val o k
def node (u : AtSite X.val o) : Node X o :=
  ⟨u.val.kind,u.val.cell,u.val.memberX,Eq.mp (congrArg (corner u.val.kind u.val.cell) u.property) (Edge.flag_corner u.val)⟩

noncomputable def atNode (a : Node X o) (n : Fin 3 ≃ Neighbors a.1 a.2.val o) : AtSite X.val o :=
  describe.symm ⟨a.1,a.2,n⟩
theorem node_hits (a : Node X o) : ∃ u : AtSite X.val o, node u=a :=
  ⟨atNode a (three a.2.property.2).some,by cases a; rfl⟩

theorem node_count (X : Tiling) {o : Point} (site : Geometry.site X.val o) : Nat.card (Node X o)=56 := by
  let e : Node X o ≃ ((k : Kind) × Fin (inventory k)) :=
    Equiv.sigmaCongrRight (fun k => (X.property.incidence o site k).some)
  let split : ((k : Kind) × Fin (inventory k)) ≃ (Fin 8 ⊕ (Fin 24 ⊕ Fin 24)) := {
    toFun := fun | ⟨.tetra,v⟩ => .inl v | ⟨.truncatedTetra,v⟩ => .inr (.inl v) | ⟨.truncatedOcta,v⟩ => .inr (.inr v)
    invFun := fun | .inl v => ⟨.tetra,v⟩ | .inr (.inl v) => ⟨.truncatedTetra,v⟩ | .inr (.inr v) => ⟨.truncatedOcta,v⟩
    left_inv := by rintro ⟨k,x⟩; cases k <;> rfl
    right_inv := by rintro (a|b); · rfl
                    rcases b with b|b <;> rfl }
  rw [Nat.card_congr (e.trans split),Nat.card_eq_fintype_card]; decide +kernel

noncomputable def siteMove (r : Fin 3) (f : AtSite X.val o) : AtSite X.val o :=
  Fin.cases ⟨reorder (Equiv.swap 0 1) f.val,f.property⟩
    (Fin.cases ⟨reorder (Equiv.swap 1 2) f.val,f.property⟩
      (fun _ => ⟨FacetRank.next f.val,(FacetRank.step f.val).root.trans f.property⟩)) r

abbrev SitePath (u v : AtSite X.val o) :=
  Relation.EqvGen (fun f h : AtSite X.val o => ∃ r : Fin 3, siteMove r f=h) u v

/-- Two distinct incident cells share the root and two different
metric edge neighbors of the first cell. -/
def linked (a b : Node X o) : Prop := a.2.val≠b.2.val ∧
  ∃ u v : Neighbors a.1 a.2.val o, u≠v ∧ o∈b.2.val ∧ u.val∈b.2.val ∧ v.val∈b.2.val

private theorem sameNode {u v : AtSite X.val o} (eq : node u=node v) : SitePath u v := by
  classical
  generalize a : describe u = du
  generalize b : describe v = dv
  obtain ⟨k,C,n⟩ := du
  obtain ⟨j,D,m⟩ := dv
  have ueq : atNode ⟨k,C⟩ n=u := congrArg describe.symm a.symm |>.trans (describe.symm_apply_apply u)
  have veq : atNode ⟨j,D⟩ m=v := congrArg describe.symm b.symm |>.trans (describe.symm_apply_apply v)
  rw [←ueq,←veq] at eq ⊢
  change (⟨k,C⟩ : Node X o)=⟨j,D⟩ at eq
  obtain rfl := congrArg Sigma.fst eq
  obtain rfl := Sigma.mk.inj_iff.mp eq |>.2.eq
  let α := m.trans n.symm
  have generate : ∀ i j l : Fin 3, i≠j → i≠l → j≠l →
      ∃ w ∈ ([[],[false],[true],[false,true],[true,false],[false,true,false]] : List (List Bool)),
        let perm := w.foldl (fun e r => (if r then Equiv.swap (1:Fin 3) 2 else Equiv.swap 0 1).trans e) (Equiv.refl _)
        perm 0=i ∧ perm 1=j ∧ perm 2=l := by decide +kernel
  obtain ⟨w,_,same⟩ := generate (α 0) (α 1) (α 2)
    (fun h => (by decide : (0:Fin 3)≠1) (α.injective h))
    (fun h => (by decide : (0:Fin 3)≠2) (α.injective h))
    (fun h => (by decide : (1:Fin 3)≠2) (α.injective h))
  let perm (r : Bool) := if r then Equiv.swap (1:Fin 3) 2 else Equiv.swap 0 1
  have walk (v : List Bool) (e : Equiv.Perm (Fin 3)) :
      SitePath (atNode (X:=X) ⟨k,C⟩ (e.trans n))
        (atNode ⟨k,C⟩ ((v.foldl (fun z r => (perm r).trans z) e).trans n)) := by
    induction v generalizing e with
    | nil => exact .refl _
    | cons r w ih =>
      refine .trans _ _ _ (.rel _ _ ⟨if r then 1 else 0,?_⟩) (ih ((perm r).trans e))
      cases r <;> rfl
  let endperm := w.foldl (fun z r => (perm r).trans z) (Equiv.refl _)
  have final : endperm=α := by
    apply Equiv.ext
    intro i; fin_cases i
    · exact same.1
    · exact same.2.1
    · exact same.2.2
  have endname : endperm.trans n=m := by apply Equiv.ext; intro i; change n (endperm i)=m i; rw [final]; exact n.apply_symm_apply _
  have path := walk w (Equiv.refl _)
  change SitePath (atNode ⟨k,C⟩ n) (atNode ⟨k,C⟩ (endperm.trans n)) at path
  rwa [endname] at path

private theorem order_two (a : Node X o) (u v : Neighbors a.1 a.2.val o) (diff : u≠v) :
    ∃ e : Fin 3 ≃ Neighbors a.1 a.2.val o, e 0=u ∧ e 1=v := by
  let n := (three a.2.property.2).some
  let s := Equiv.swap (0:Fin 3) (n.symm u)
  let k := s (n.symm v)
  let e := (Equiv.swap (1:Fin 3) k).trans (s.trans n)
  have nz : k≠0 := by
    intro eq
    have x : s (n.symm v)=s (n.symm u) := eq.trans (Equiv.swap_apply_right _ _).symm
    exact diff (n.symm.injective (s.injective x)).symm
  refine ⟨e,?_,?_⟩
  · change n (s (Equiv.swap (1:Fin 3) k 0))=u
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) nz.symm]
    simp [s]
  · change n (s (Equiv.swap (1:Fin 3) k 1))=v
    simp [k,s]

private theorem node_ext {a b : Node X o} (k : a.1=b.1) (c : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨i,A⟩
  rcases b with ⟨j,B⟩
  change i=j at k
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext c)

private theorem crosses {a b : Node X o} (adj : linked a b) :
    ∃ f : AtSite X.val o, node f=a ∧ node (siteMove 2 f)=b := by
  obtain ⟨ne,u,v,diff,ob,ub,vb⟩ := adj
  obtain ⟨e,eu,ev⟩ := order_two a u v diff
  let f := atNode a e
  let g := FacetRank.next f.val
  have both : a.2.val ∩ b.2.val ≠ ∅ :=
    (show (a.2.val ∩ b.2.val).Nonempty from ⟨o,(corner_peak a.2.property.2).1,ob⟩).ne_empty
  have faces := (X.property.faceToFace a.2.val a.2.property.1 b.2.val b.2.property.1 ne).resolve_left both
  have sub : flagTriple f.val ⊆ a.2.val ∩ b.2.val := by
    intro z hz
    have orig : flagTriple f.val ⊆ f.val.cell := by
      obtain ⟨_,_,n,k,_,eq⟩ := (selected_face f.val).1
      intro y m; exact (show y∈{t | t∈f.val.cell ∧ n.dot t.val=k} from eq ▸ (selected_face f.val).2.1 m).1
    refine ⟨orig hz,?_⟩
    change z∈({o,(e 0).val,(e 1).val} : Cell) at hz
    rw [eu,ev] at hz
    rcases hz with h|h|h
    · exact h ▸ ob
    · exact h ▸ ub
    · exact h ▸ vb
  have eq : a.2.val ∩ b.2.val=flagFacet f.val := selected_unique faces.1 sub
  have opposite : b.2.val=(Flag.incidence f.val).opposite.cell :=
    (unique_facet_neighbor X f.val.memberX (selected_face f.val).1 (selected_face f.val).2.2).unique
      ⟨b.2.property.1,ne.symm,eq,eq ▸ faces.2⟩ (Flag.incidence f.val).incident
  have cb : g.cell=b.2.val := (FacetRank.step f.val).cell.trans opposite.symm
  obtain ⟨m,copy,_,_⟩ := g.cornerFrame
  have bk := ((intrinsicCorners (cb ▸ copy) b.1 o).mp b.2.property.2).1
  refine ⟨f,by cases a; rfl,?_⟩
  exact node_ext bk.symm cb

abbrev CellPath (a b : Node X o) := Relation.EqvGen (linked (X:=X) (o:=o)) a b

theorem lift_cell_path {u v : AtSite X.val o} (p : CellPath (node u) (node v)) : SitePath u v := by
  generalize ha : node u=a at p
  generalize hb : node v=b at p
  induction p generalizing u v with
  | rel a b adj =>
    obtain ⟨w,hw,other⟩ := crosses adj
    exact .trans _ _ _ (sameNode (ha.trans hw.symm)) (.trans _ _ _ (.rel _ _ ⟨2,rfl⟩) (sameNode (other.trans hb.symm)))
  | refl => exact sameNode (ha.trans hb.symm)
  | symm _ _ _ ih => exact .symm _ _ (ih hb ha)
  | trans a b c _ _ left right =>
    obtain ⟨m,hm⟩ := node_hits b
    exact .trans _ _ _ (left ha hm) (right hm hb)

#print axioms lift_cell_path
end Census.Geometry.Recovery.Machine
