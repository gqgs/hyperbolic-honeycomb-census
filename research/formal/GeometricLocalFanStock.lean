import GeometricLocalFanDictionary

namespace Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
open Machine Set Census.LocalFanTrace
variable {d : Data} {nFaces : Nat} {point : Nat→Triple} {F : Triple→Triple} {X : Tiling} {o : Point}
theorem node_eq_of_cell {f g : AtSite X.val o} (eq : f.val.cell=g.val.cell) : node f=node g := by
  obtain ⟨m,copy,_,_⟩ := f.val.cornerFrame
  have c : corner g.val.kind g.val.cell o := (node g).2.property.2
  have k : g.val.kind=f.val.kind := ((intrinsicCorners (eq ▸ copy) g.val.kind o).mp c).1
  have ext {a b : Node X o} (kk : a.1=b.1) (cc : a.2.val=b.2.val) : a=b := by
    rcases a with ⟨i,A⟩; rcases b with ⟨j,B⟩
    change i=j at kk
    subst j; exact congrArg (Sigma.mk i) (Subtype.ext cc)
  exact ext k.symm eq

theorem stock (D : Dictionary d nFaces point) (orth : ∀ a b,dot (F a) (F b)=dot a b)
    {present : Nat→Prop} (valid : ∀ i, present i → i<nFaces ∧ Hit d point F X o i)
    (k : Nat) (xs : List Nat) (nd : xs.Nodup) (h : ∀ i∈xs,present i ∧ (d.face i).shape=k) :
    xs.length≤stockSize k := by
  classical
  by_cases empty : xs=[]
  · simp [empty]
  let I := Fin xs.length
  have record (i : I) := valid _ (h _ (xs.get_mem i)).1
  let f (i : I) := (record i).2.choose
  have place (i : I) := (record i).2.choose_spec
  let b : I := ⟨0,List.length_pos_iff.mpr empty⟩
  let K := (f b).val.kind
  have code (i : I) : kindCode (f i).val.kind=k :=
    (physical_shape D orth (record i).1 (f i) (place i)).symm.trans (h _ (xs.get_mem i)).2
  have ci : Function.Injective kindCode := by intro a b; cases a <;> cases b <;> decide
  have kind (i : I) : (f i).val.kind=K := ci ((code i).trans (code b).symm)
  let id (i : I) : Incident X.val o K :=
    ⟨(f i).val.cell,(f i).val.memberX,Eq.mp (congrArg (fun k => corner k (f i).val.cell o) (kind i)) (node (f i)).2.property.2⟩
  have inj : Function.Injective id := by
    intro i j e
    exact (List.nodup_iff_injective_get.mp nd) (common_node D (record i).1 (record j).1 (f i) (f j) (place i) (place j)
      (node_eq_of_cell (congrArg Subtype.val e)))
  have ho : site X.val o := ⟨(id b).val,(id b).property.1,K,(id b).property.2⟩
  let e := (X.property.incidence o ho K).some
  have cmp := Nat.card_le_card_of_injective (fun i => e (id i)) (e.injective.comp inj)
  have nk : inventory K=stockSize k := by rw [←code b]; change inventory K=stockSize (kindCode K); cases K <;> rfl
  simpa only [I,Nat.card_fin,nk] using cmp

#print axioms stock
end Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
