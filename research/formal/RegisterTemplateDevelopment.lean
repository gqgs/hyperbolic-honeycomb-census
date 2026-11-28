import FlagTemplateGeometry
import FlagTemplateMarking
import RegisterGaugeFrames
import KleinFlagPush

/-! A library entry contains only integer placements, frame products and the
support/route evidence of a physical template. It has no endpoint parameter.
A target marking is only a state at every row with matching types and all
non-omitted transitions. The chosen root can be any row of an entry. -/
namespace Census.RegisterGauge
open Projective Geometry KleinFlagSimplex FlagVertexStars FlagStarArithmetic FlagTemplateGeometry
open EndpointRegister EndpointContinuation FlagDevelopment.Models Set

structure Entry (k : Fin 4) (I : Type*) where
  tag : I → Fin 7
  place : I → Placement
  valid : ∀ i, (place i).Valid
  step : I → Fin 4 → I
  scale : I → Fin 4 → Int
  positive : ∀ i r, r ≠ k → 0 < scale i r
  multiply : ∀ i r, r ≠ k → ∀ s t,
    prod (place i).forward (matrixAt (index (tag i) r (tag (step i r)))) s t =
      scale i r * (place (step i r)).forward s t
  evidence : Evidence (fun i => (proto (tag i)).push (place i)) k step

variable {p : Problem} {endWord : Nat}
noncomputable def gauge (hp : p ∈ suppliedTables) (a : Accepted p endWord) :
    (system hp a).Gauge (Fin 7) where
  tag := stateType
  move s r t := isometry (index s r t)
  realizes _ _ := rfl

namespace Entry
variable {k : Fin 4} {I : Type*} (E : Entry k I)

abbrev flag (i : I) := (proto (E.tag i)).push (E.place i)
theorem good (i : I) : (E.flag i).Valid :=
  (proto _).push_valid (validProto _) (E.valid i) (Data.product_positive (E.valid i))

noncomputable def frame (i : I) : OneCap.Frame :=
  ⟨((E.place i).motion (E.valid i)).toEquiv,((E.place i).motion (E.valid i)).metric⟩
theorem frameProduct (i : I) (r : Fin 4) (ne : r ≠ k) :
    E.frame (E.step i r) = E.frame i * isometry (index (E.tag i) r (E.tag (E.step i r))) := by
  apply Subtype.ext
  exact ResidueFan.lifts_unique (ResidueFan.lifts_act (E.valid _).forwardSim (fun _ => rfl))
    (ResidueFan.lifts_comp (E.positive i r ne) (E.multiply i r ne)
      (ResidueFan.lifts_act (E.valid i).forwardSim (fun _ => rfl))
      (ResidueFan.lifts_act (sim _) (fun _ => rfl)))

theorem frame_separate : Function.Injective (fun i => (E.tag i,E.frame i)) := by
  intro i j eq
  have ht := congrArg Prod.fst eq
  have hf := congrArg Prod.snd eq
  change E.tag i = E.tag j at ht
  change E.frame i = E.frame j at hf
  apply E.evidence.rows_of_ids
  intro r
  apply E.evidence.id_of_point_eq E.good
  have move (s : I) : (E.flag s).point (E.good s) r =
      (E.frame s).val ((proto (E.tag s)).point (validProto _) r) :=
    (proto _).push_point (validProto _) (E.valid s) (Data.product_positive (E.valid s)) r
  rw [move,move,ht,hf]

theorem reached (i j : I) :
    Relation.ReflTransGen (fun x y => ∃ r ≠ k, E.step x r=y) i j := by
  let w := E.evidence.path i j
  have allowed (r : Fin 4) (hr : r ∈ w) : r ≠ k := fun eq =>
    E.evidence.crosses i j r hr (eq ▸ E.evidence.tip i j)
  have follow (s : I) (v : List (Fin 4)) (ok : ∀ r ∈ v, r ≠ k) :
      Relation.ReflTransGen (fun x y => ∃ r ≠ k, E.step x r=y) s (v.foldl E.step s) := by
    induction v generalizing s with
    | nil => exact .refl
    | cons r v ih =>
      exact (ih (E.step s r) (fun t ht => ok t (List.mem_cons_of_mem _ ht))).head
        ⟨r,ok r List.mem_cons_self,rfl⟩
  exact E.evidence.path_end i j ▸ follow i w allowed

variable (hp : p ∈ suppliedTables) (a : Accepted p endWord)

noncomputable def template (root : I) : (system hp a).Template (gauge hp a) k I where
  root := root
  tag := E.tag
  frame := E.frame
  next r i := E.step i r
  product _ _ hr := E.frameProduct _ _ hr
  separate := E.frame_separate
  connected := E.reached root

variable {hp a}
theorem bodies {root : I} (m : (E.template hp a root).Marking) (i : I) :
    (models hp a).act (E.frame i) '' (models hp a).proto (m.state i) = (E.flag i).body := by
  have ht : stateType (m.state i) = E.tag i := m.observed i
  change (E.frame i).val '' (proto (stateType _)).body = _
  rw [ht]
  exact ((proto _).push_body (validProto _) (E.valid i) (Data.product_positive (E.valid i))).symm

theorem sides {root : I} (m : (E.template hp a root).Marking) (i : I) (r : Fin 4) :
    (models hp a).act (E.frame i) '' (models hp a).facet r (m.state i) = (E.flag i).panel r := by
  have ht : stateType (m.state i) = E.tag i := m.observed i
  change (E.frame i).val '' (proto (stateType _)).panel r = _
  rw [ht]
  exact ((proto _).push_panel (validProto _) (E.valid i) (Data.product_positive (E.valid i)) r).symm

private theorem walk_eq (i : I) (w : List (Fin 4)) :
    FlagVertexStars.walk E.step i w = w.foldl E.step i := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih => exact ih _

noncomputable def component {root : I} (m : (E.template hp a root).Marking) :
    Component (models hp a) k I where
  state := m.state
  frame := E.frame
  next := E.step
  states i r h := m.edge i r h
  frames i r h := by
    have dst : m.state (E.step i r) = (system hp a).next r (m.state i) := m.edge i r h
    have ht (j : I) : stateType (m.state j) = E.tag j := m.observed j
    rw [(gauge hp a).realizes,← dst]
    change _ = _ * isometry (index (stateType (m.state i)) _ (stateType (m.state (E.step i r))))
    rw [ht,ht,E.frameProduct i r h]
  simplex := E.flag
  body := E.bodies m
  side := E.sides m
  apex := (E.flag root).point (E.good root) k
  apexZero i r := by
    rw [← E.evidence.apex_eq E.good i root,Data.side_point,if_neg r.property,zero_div]
  cover := .scores (E.evidence.cover E.good)
  clip i j := (E.evidence.marks i j).clip (E.good i) (E.good j)
  path := E.evidence.path
  allowed i j r hr h := E.evidence.crosses i j r hr (h ▸ E.evidence.tip i j)
  ends i j := (E.walk_eq i _).trans (E.evidence.path_end i j)
  forced i j r hr := (E.evidence.marks i j).panel (E.good i) (E.good j) r (E.evidence.crosses i j r hr)

theorem footprint {root : I} (m : (E.template hp a root).Marking)
    {q : Fin p.n} (u : (system hp a).Lift q) (hr : m.state root = u.val.1) (i : I) :
    let C := E.template hp a root
    let g := (models hp a).act (u.val.2*(E.frame root)⁻¹)
    (models hp a).body (C.liftRow m u hr i) = g '' (E.flag i).body ∧
    ∀ r, (models hp a).side r (C.liftRow m u hr i) = g '' (E.flag i).panel r := by
  let C := E.template hp a root
  constructor
  · rw [C.bodyAt m u (models hp a) (fun t => (proto t).body) (fun _ => rfl) hr i]
    exact congrArg (_ '' ·) ((proto _).push_body (validProto _) (E.valid i)
      (Data.product_positive (E.valid i))).symm
  · intro r
    rw [C.sideAt m u (models hp a) (fun r t => (proto t).panel r) (fun _ _ => rfl) hr r i]
    exact congrArg (_ '' ·) ((proto _).push_panel (validProto _) (E.valid i)
      (Data.product_positive (E.valid i)) r).symm
end Entry

/-- The physical entry, its root row, and a full transition-preserving
marking for every state and possible omitted rank. Entries may be reused. -/
structure FullMarking (hp : p ∈ suppliedTables) (a : Accepted p endWord)
    (I : Fin p.n → Fin 4 → Type*) where
  entry : ∀ s k, Entry k (I s k)
  root : ∀ s k, I s k
  mark : ∀ s k, ((entry s k).template hp a (root s k)).Marking
  hit : ∀ s k, (mark s k).state (root s k) = s

namespace FullMarking
variable {hp : p ∈ suppliedTables} {a : Accepted p endWord} {I : Fin p.n → Fin 4 → Type*}
variable [∀ s k, Finite (I s k)] (D : FullMarking hp a I) (q : Fin p.n)

noncomputable def windows (u : (system hp a).Lift q) : (models hp a).Window u :=
  (models hp a).vertexWindow ((models hp a).preserves_of_ridges (ridgeMatch hp a)) u
    ((models hp a).noCommonSide (noCommon hp a) u) (fun k => by
      let C := (D.entry u.val.1 k).template hp a (D.root u.val.1 k)
      let e := C.equivalence (D.mark u.val.1 k) u (D.hit u.val.1 k)
      letI : Finite ↥(restricted u {r | r ≠ k}) := Finite.of_equiv _ e
      exact Set.toFinite _)

theorem development :
    let P := (models hp a).panels (D.windows q)
    ∃ h : P.Space ≃ₜ Point, (∀ z, h z = P.develop z) ∧ LocallyFinite P.body ∧
      ∀ z, ∃ i : (system hp a).Lift q, z ∈ (models hp a).body i := by
  let seed : (models hp a).body ((system hp a).base q) := ⟨point (stateType q) 0,by
    change point (stateType q) 0 ∈ (models hp a).act 1 '' (proto (stateType q)).body
    exact ⟨_,(proto _).point_mem (validProto _) _,rfl⟩⟩
  exact fromComponents (D.windows q) ((models hp a).preserves_of_ridges (ridgeMatch hp a))
    (noCommon hp a) (fun s k => (D.entry s k).component (D.mark s k)) D.root D.hit seed

end FullMarking
#print axioms Entry.template
#print axioms Entry.footprint
#print axioms FullMarking.development
end Census.RegisterGauge
