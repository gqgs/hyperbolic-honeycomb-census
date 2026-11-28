import RegisterMarkVerifier
import RegisterGaugeFrames

/-! A passing packed certificate gives an actual map on Fin-indexed
target flags commuting with every allowed move, based at any given state. -/
namespace Census.RegisterMarks
open EndpointRegister RegisterGauge
set_option maxHeartbeats 0

structure Located {p : Problem} {e : Nat} (a : Accepted p e) (lib : Fin 17 → Graph)
    (k : Fin 4) (q : Fin p.n) where
  t : Fin 17
  omitted : (lib t).omitted = k
  state : (lib t).Row → Fin p.n
  root : (lib t).Row
  atRoot : state root = q
  tag : ∀ i, stateType (state i) = Fin.ofNat 7 (slot (lib t).tags i.val)
  edge : ∀ i r, r ≠ k → state ((lib t).next i r) = a.rank r (state i)

def locate {p : Problem} {w : Witness} {lib : Fin 17 → Graph}
    (pass : passes lib p w = true) (a : Accepted p w.endpoint)
    (k : Fin 4) (q : Fin p.n) : Located a lib k q := by
  let j := pick p w k q
  let m := w.charts.getD j default
  let g := lib m.template
  let root := anchor p w k q
  simp only [passes,Bool.and_eq_true_iff,decide_eq_true_eq] at pass
  have selected := pass.2 k q
  change j < w.charts.size ∧ g.omitted = k ∧ root < g.last+1 ∧ slot m.image root=q.val at selected
  have mem : m ∈ w.charts.toList := by
    apply Array.mem_toList_iff.mpr
    simpa [m, Array.getD,selected.1] using Array.getElem_mem (xs:=w.charts) selected.1
  have checked := List.all_eq_true.mp pass.1 m mem
  have atRow (i : g.Row) : slot m.image i.val < p.n ∧
      slot p.tags (slot m.image i.val) = slot g.tags i.val ∧ ∀ r : Fin 4, r ≠ g.omitted →
      slot m.image (g.next i r).val = slot (move p w.endpoint r) (slot m.image i.val) :=
    of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_ofFn.mpr ⟨i,rfl⟩))
  let label (i : g.Row) : Fin p.n := ⟨_,(atRow i).1⟩
  refine ⟨m.template,selected.2.1,label,⟨root,selected.2.2.1⟩,
    Fin.ext selected.2.2.2,?_,?_⟩
  · intro i
    exact congrArg (Fin.ofNat 7) (atRow i).2.1
  · intro i r hr
    exact Fin.ext ((atRow i).2.2 r (fun eq => hr (eq.trans selected.2.1)))

#print axioms locate
end Census.RegisterMarks
