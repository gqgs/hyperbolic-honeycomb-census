import FlagResidueCertificate

/-! Transport a geometrically embedded finite residue through a map of
rank-coloured state graphs. Every non-tree transition in the finite graph
is part of the hypothesis.  The state map can identify arbitrarily many
template rows; the full-frame lift recovers them individually. -/
namespace Census.EndpointContinuation.System
open Set FlagDevelopment.Models
variable {Q R G I T : Type*} [Group G]
variable (A : EndpointContinuation.System Q R G)

/-- A state-independent library of relative isometries in metric-type gauges. -/
structure Gauge (T : Type*) where
  tag : Q → T
  move : T → R → T → G
  realizes : ∀ q r, A.shift r q = move (tag q) r (tag (A.next r q))

variable {A} (B : A.Gauge T)

/-- The local template is rooted. The full developed frame is measured in
its own ambient coordinates, independent of the target marking. -/
structure Template (k : R) (I : Type*) where
  root : I
  tag : I → T
  frame : I → G
  next : R → I → I
  product : ∀ i r, r ≠ k →
    frame (next r i) = frame i * B.move (tag i) r (tag (next r i))
  separate : Function.Injective (fun i => (tag i,frame i))
  connected : ∀ i, Relation.ReflTransGen (fun x y => ∃ r ≠ k, next r x = y) root i

namespace Template
variable {B} {k : R} (C : Template B k I)

/-- The verifier needs the correct metric type and all target transitions;
injectivity on the printed target states would be an incorrect requirement. -/
structure Marking where
  state : I → Q
  observed : ∀ i, B.tag (state i) = C.tag i
  edge : ∀ i r, r ≠ k → state (C.next r i) = A.next r (state i)

variable (D : C.Marking) {q : Q} (u : A.Lift q)

def castRow (i : I) : Q × G :=
  (D.state i,(u.val.2*(C.frame C.root)⁻¹)*C.frame i)

theorem castRoot (eq : D.state C.root = u.val.1) : C.castRow D u C.root = u.val :=
  Prod.ext eq (by simp [castRow,mul_assoc])

theorem castStep (i : I) (r : R) (hr : r ≠ k) :
    C.castRow D u (C.next r i) = A.step r (C.castRow D u i) := by
  refine Prod.ext (D.edge i r hr) ?_
  change _ * C.frame (C.next r i) = (_ * C.frame i) * A.shift r (D.state i)
  rw [B.realizes,← D.edge i r hr,D.observed,D.observed,C.product i r hr]
  simp only [mul_assoc]

theorem castInjective : Function.Injective (C.castRow D u) := by
  intro i j eq
  have s : D.state i = D.state j := congrArg Prod.fst eq
  have g : C.frame i = C.frame j := mul_left_cancel (congrArg Prod.snd eq)
  apply C.separate
  exact Prod.ext ((D.observed i).symm.trans ((congrArg B.tag s).trans (D.observed j))) g

theorem castReached (eq : D.state C.root = u.val.1) (i : I) :
    C.castRow D u i ∈ A.reachable q := by
  have h := C.connected i
  induction h with
  | refl => simpa only [C.castRoot D u eq] using u.property
  | tail _ h ih =>
    obtain ⟨r,hr,rfl⟩ := h
    exact ih.tail ⟨r,(C.castStep D u _ r hr).symm⟩

def liftRow (eq : D.state C.root = u.val.1) (i : I) : A.Lift q :=
  ⟨C.castRow D u i,C.castReached D u eq i⟩

theorem liftStep (eq : D.state C.root = u.val.1) (r : R) (hr : r ≠ k) (i : I) :
    C.liftRow D u eq (C.next r i) = A.rank q r (C.liftRow D u eq i) :=
  Subtype.ext (C.castStep D u i r hr)

theorem exactRange (eq : D.state C.root = u.val.1) :
    Set.range (C.liftRow D u eq) = restricted u {r | r ≠ k} := by
  have root : C.liftRow D u eq C.root = u := Subtype.ext (C.castRoot D u eq)
  apply Set.ext
  intro v
  constructor
  · rintro ⟨i,rfl⟩
    induction C.connected i with
    | refl => exact ⟨[],List.forall_mem_nil _,root.symm⟩
    | tail _ edge old =>
      obtain ⟨r,hr,rfl⟩ := edge
      obtain ⟨w,hw,hv⟩ := old
      refine ⟨w++[r],?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact hw a h
        · exact (List.mem_singleton.mp h) ▸ hr
      · rw [finish_append,hv,C.liftStep D u eq r hr]; rfl
  · rintro ⟨w,hw,rfl⟩
    have follow (i : I) (v : List R) (good : ∀ r ∈ v, r ≠ k) :
        finish (C.liftRow D u eq i) v ∈ Set.range (C.liftRow D u eq) := by
      induction v generalizing i with
      | nil => exact Set.mem_range_self i
      | cons r v ih =>
        change finish (A.rank q r (C.liftRow D u eq i)) v ∈ _
        rw [← C.liftStep D u eq r (good r List.mem_cons_self)]
        exact ih _ (fun a ha => good a (List.mem_cons_of_mem _ ha))
    simpa only [root] using follow C.root w hw

/-- This is a bijection on the actual three-rank lifted residue and
intertwines every allowed rank by `liftStep`. Therefore folds or
multiplicities cannot be hidden by a quotient of the state labels. -/
noncomputable def equivalence (eq : D.state C.root = u.val.1) :
    I ≃ ↥(restricted u {r | r ≠ k}) :=
  (Equiv.ofInjective (C.liftRow D u eq)
    (fun _ _ h => C.castInjective D u (congrArg Subtype.val h))).trans
      (Equiv.setCongr (C.exactRange D u eq))

theorem bodyAt (M : FlagDevelopment.Models A) (body : T → Set Geometry.Point)
    (semantic : ∀ s, M.proto s = body (B.tag s)) (eq : D.state C.root = u.val.1) (i : I) :
    M.body (C.liftRow D u eq i) =
      M.act (u.val.2*(C.frame C.root)⁻¹) '' (M.act (C.frame i) '' body (C.tag i)) := by
  change M.act (_ * C.frame i) '' M.proto (D.state i) = _
  rw [semantic,D.observed,map_mul,Set.image_image]; rfl

theorem sideAt (M : FlagDevelopment.Models A) (face : R → T → Set Geometry.Point)
    (semantic : ∀ r s, M.facet r s = face r (B.tag s)) (eq : D.state C.root = u.val.1)
    (r : R) (i : I) :
    M.side r (C.liftRow D u eq i) =
      M.act (u.val.2*(C.frame C.root)⁻¹) '' (M.act (C.frame i) '' face r (C.tag i)) := by
  change M.act (_ * C.frame i) '' M.facet r (D.state i) = _
  rw [semantic,D.observed,map_mul,Set.image_image]; rfl

#print axioms equivalence
#print axioms liftStep
#print axioms bodyAt
#print axioms sideAt
end Template
end Census.EndpointContinuation.System
