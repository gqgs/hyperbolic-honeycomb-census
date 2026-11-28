import GeometricEdgeChecks
namespace Census.Geometry.Recovery.Edge
open Set

def Turn (a b c d : Point) : Prop := coshSq a d = coshSq b c ∧
  ((coshSq b c=64 ∧ coshSq c d=1) ∨ (coshSq b c=225 ∧ coshSq c d=64) ∨
    (coshSq b c=484 ∧ coshSq c d=841))

private theorem symmetric (a b : Point) : coshSq a b=coshSq b a := by
  simp only [coshSq,V.dot]
  ring

theorem reverse {a b c d : Point} (h : Turn a b c d) : Turn b a d c := by
  exact ⟨h.1.symm,by rw [← symmetric c d,h.1]; exact h.2⟩

theorem transport (g : Motion) (a b c d : Point) :
    Turn (g.toEquiv a) (g.toEquiv b) (g.toEquiv c) (g.toEquiv d) ↔ Turn a b c d := by
  simp only [Turn,g.metric]

theorem physicalTest {k : Kind} {a b c d : Z3} (ha : a∈sites k) (hb : b∈sites k)
    (hc : c∈sites k) (hd : d∈sites k) :
    test k a b c d=true ↔ Turn (placedSite k a ha) (placedSite k b hb)
      (placedSite k c hc) (placedSite k d hd) := by
  simp only [test,table,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Turn,square k ha hd,
    square k hb hc,square k hc hd]
  exact_mod_cast Iff.rfl

private theorem placed_inj (k : Kind) (g : Motion) {a b : Z3} (ha : a∈sites k) (hb : b∈sites k)
    (eq : g.toEquiv (placedSite k a ha)=g.toEquiv (placedSite k b hb)) : a=b :=
  coord_inj k (congrArg Subtype.val (g.toEquiv.injective eq))

theorem rep {k A g p} (copy : modelCopy A k g) (c : corner k A p) :
    ∃ b : Z3, ∃ hb : b∈sites k, g.toEquiv (placedSite k b hb)=p := by
  obtain ⟨_,y,⟨b,hb,h⟩,rfl⟩ := (intrinsicCorners copy k p).mp c
  exact ⟨b,hb,congrArg g.toEquiv (Subtype.ext h.symm)⟩

def Pick (k : Kind) (A : Cell) (a b c d : Point) : Prop :=
  corner k A d ∧ coshSq b d=64 ∧ d≠a ∧ Turn a b c d

theorem unique_pick {k A a b c} (ca : corner k A a) (cb : corner k A b) (cc : corner k A c)
    (ab : coshSq a b=64) (ac : coshSq a c=64) (ne : b≠c) : ∃! d, Pick k A a b c d := by
  obtain ⟨g,copy,_,_,_⟩ := (show corner k A a from ca)
  obtain ⟨x,hx,rfl⟩ := rep copy ca
  obtain ⟨y,hy,rfl⟩ := rep copy cb
  obtain ⟨z,hz,rfl⟩ := rep copy cc
  rw [g.metric] at ab ac
  have uy : y∈around k x := List.mem_filter.mpr ⟨hy,(edge_iff_distance _ hx hy).mpr ab⟩
  have uz : z∈around k x := List.mem_filter.mpr ⟨hz,(edge_iff_distance _ hx hz).mpr ac⟩
  have distinct : y≠z := fun h => by subst z; exact ne rfl
  have h := of_decide_eq_true (checked hx uy uz distinct)
  let d := result k x y z
  have hd : d∈around k y := h.1
  obtain ⟨hm,he⟩ := List.mem_filter.mp hd
  refine ⟨g.toEquiv (placedSite k d hm),⟨⟨g,copy,_,⟨d,hm,rfl⟩,rfl⟩,
    (g.metric _ _).trans ((edge_iff_distance _ hy hm).mp he),
    (fun eq => h.2.1 (placed_inj k g hm hx eq)),
    (transport g ..).mpr ((physicalTest hx hy hz hm).mp h.2.2.1)⟩,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := rep copy hv.1
  have edgeT := (edge_iff_distance k hy ht).mpr ((g.metric _ _).symm.trans hv.2.1)
  have pass := (physicalTest hx hy hz ht).mpr ((transport g ..).mp hv.2.2.2)
  have neq : t≠x := fun eq => by subst t; exact hv.2.2.1 rfl
  have t_eq := (of_decide_eq_true (List.all_eq_true.mp h.2.2.2.1 t (List.mem_filter.mpr ⟨ht,edgeT⟩))) neq pass
  subst t
  rfl

#print axioms unique_pick
end Census.Geometry.Recovery.Edge
