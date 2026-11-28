import GeometricVertexFanTurn
import GeometricVertexFanChart

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set Orientation
variable {X : Tiling} {o : Point}

abbrev OrientedAt (X : Tiling) (o y : Point) :=
  {u : AtSite X.val o // u.val.neighbor 0=y ∧ 0<signed u.val}

noncomputable def orderedIndex (u : AtSite X.val o) : Equiv.Perm (Fin 3) := by
  let s := node u
  let n (k : Fin 3) : Neighbors s.1 s.2.val o :=
    ⟨u.val.neighbor k,Edge.edge_corner u.val k,by simpa only [u.property] using u.val.edges k⟩
  let f := (names s).symm ∘ n
  have inj : Function.Injective f := (names s).symm.injective.comp (fun i j e => u.val.separate (congrArg Subtype.val e))
  exact Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem ordered_basis (u : AtSite X.val o) (k : Fin 3) :
    edgeBasis u.val k=basis (node u) (orderedIndex u k) := by
  rw [basis_point, edgeBasis_apply]
  change edgeDir u.val.x (u.val.neighbor k)=edgeDir o (((names (node u)) ((names (node u)).symm _)).val)
  rw [Equiv.apply_symm_apply,u.property]

theorem ordered_coord (u : AtSite X.val o) (k : Fin 3) :
    (basis (node u)).coord (orderedIndex u k)=(edgeBasis u.val).coord k := by
  apply (edgeBasis u.val).ext
  intro j
  conv_lhs => rw [ordered_basis u j]
  change (basis _).repr _ _=(edgeBasis _).repr _ _
  simp only [Module.Basis.repr_self_apply,Equiv.apply_eq_iff_eq]

def openFlag (u : AtSite X.val o) : Set Triple := {v | ∀ k, k≠0 → 0<(edgeBasis u.val).coord k v}

theorem openFlag_eq (u : AtSite X.val o) : openFlag u = strictSector (node u) (orderedIndex u 0) := by
  ext v
  constructor
  · intro h k ne
    obtain ⟨j,rfl⟩ := (orderedIndex u).surjective k
    rw [ordered_coord]
    exact h j (fun eq => ne (congrArg _ eq))
  · intro h k ne
    rw [←ordered_coord]
    exact h _ (fun eq => ne ((orderedIndex u).injective eq))

private theorem swap_twice {Y : Family} (f : Geometry.Flag Y) : swapSides (swapSides f)=f := by
  change reorder _ (reorder _ f)=f
  rw [reorder_comp,show (Equiv.swap (1:Fin 3) 2).trans (Equiv.swap 1 2)=Equiv.refl _ from Equiv.ext (fun i => Equiv.swap_apply_self ..)]; rfl

theorem successor_inj : Function.Injective (successor (X:=X)) := by
  intro f g h
  have eq := congrArg (FacetRank.next (X:=X)) h
  change FacetRank.next (FacetRank.next (swapSides f))=FacetRank.next (FacetRank.next (swapSides g)) at eq
  rw [FacetRank.involution,FacetRank.involution] at eq
  simpa only [swap_twice] using congrArg swapSides eq

noncomputable def orientedPerm {y : Point} (ho : site X.val o) : Equiv.Perm (OrientedAt X o y) := by
  letI := Fintype.ofEquiv (Fin 336) (flagNumbering X o ho).symm
  let step (u : OrientedAt X o y) : OrientedAt X o y := ⟨⟨successor u.val.val,(successor_boundary _).1.trans u.val.property⟩,
    (successor_boundary u.val.val).2.1.trans u.property.1,successor_pos _ u.property.2⟩
  have inj : Function.Injective step := fun _ _ e => Subtype.ext (Subtype.ext (successor_inj (congrArg (fun s : OrientedAt X o y => s.val.val) e)))
  exact Equiv.ofBijective step ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem perm_apply {y : Point} (ho : site X.val o) (u : OrientedAt X o y) :
    (orientedPerm ho u).val.val = successor u.val.val := rfl

theorem shared_node {y : Point} (u v : OrientedAt X o y) (h : node u.val=node v.val) : u=v := by
  let p := (orderedIndex v.val).trans (orderedIndex u.val).symm
  have e (i : Fin 3) : edgeBasis v.val.val i=edgeBasis u.val.val (p i) := by
    rw [ordered_basis v.val,ordered_basis u.val,h]
    simp [p]
  have n (i : Fin 3) : v.val.val.neighbor i=u.val.val.neighbor (p i) := by
    apply direction_injective o (by simpa only [v.val.property] using v.val.val.edges i) (by simpa only [u.val.property] using u.val.val.edges (p i))
    have hv := congrArg (fun z : Triple => (3:ℝ) • roundMap o z) (e i)
    rw [edgeBasis_apply,edgeBasis_apply] at hv
    change (3:ℝ) • roundMap o (edgeDir v.val.val.x _)=3 • roundMap o (edgeDir u.val.val.x _) at hv
    simpa only [v.val.property,u.val.property] using hv
  have base : p 0=0 := u.val.val.separate ((n 0).symm.trans (v.property.1.trans u.property.1.symm))
  have two : p=Equiv.refl _ ∨ p=Equiv.swap 1 2 := by
    have all : ∀ p : Equiv.Perm (Fin 3), p 0=0 → (∀ i,p i=i) ∨ (∀ i,p i=Equiv.swap 1 2 i) := by decide +kernel
    exact (all p base).imp Equiv.ext Equiv.ext
  have rel : v.val.val=reorder p u.val.val := by
    have k : v.val.val.kind=u.val.val.kind := (congrArg Sigma.fst h).symm
    have c : v.val.val.cell=u.val.val.cell := (congrArg (fun t : Node X o => t.2.val) h).symm
    have root := v.val.property.trans u.val.property.symm
    have ns : v.val.val.neighbor=(reorder p u.val.val).neighbor := funext n
    generalize vf : v.val.val = s at *; generalize uf : u.val.val=t at *
    cases s; cases t; simp_all [reorder]
  rcases two with eq|eq
  · rw [eq] at rel; exact Subtype.ext (Subtype.ext rel.symm)
  · rw [eq] at rel
    have z := congrArg signed rel
    change signed v.val.val=signed (swapSides u.val.val) at z
    rw [swap_sign] at z
    linarith only [z,u.property.2,v.property.2]

theorem oriented_disjoint {y : Point} {u v : OrientedAt X o y} (ne : u≠v) :
    Disjoint (openFlag u.val) (openFlag v.val) := by
  rw [openFlag_eq,openFlag_eq]
  apply sector_disjoint (fun eq => ne (shared_node u v eq))
  rw [←ordered_basis,←ordered_basis,edgeBasis_apply,edgeBasis_apply]
  change edgeDir v.val.val.x (v.val.val.neighbor 0)=edgeDir u.val.val.x (u.val.val.neighbor 0)
  rw [v.val.property,u.val.property,v.property.1,u.property.1]

#print axioms orientedPerm
#print axioms oriented_disjoint
end Census.Geometry.Recovery.SiteSphere.VertexFan
