import RegisterMarkMeaning

/-! Omitted ranks zero and one use a graph map into fixed table moves.
For an edge-midpoint star, the zero-rank direction switches its two
ends and commutes with the retained ranks two and three. -/
namespace Census.RegisterMarks.Static
open EndpointRegister RegisterGauge

def raw (p : Problem) (r : Fin 4) (x : Nat) := if r = 0 then x else slot (move p 0 r) x

structure Cover where
  charts : Array Chart
  selection : Nat
  roots : Nat

def chartOK (lib : Fin 17 → Graph) (p : Problem) (k : Fin 4) (m : Chart) : Bool :=
  let g := lib m.template
  decide (g.omitted = k) && (List.finRange (g.last+1)).all fun i =>
    let x := slot m.image i.val
    decide (x < p.n ∧ slot p.tags x = slot g.tags i.val ∧
      ∀ r : Fin 4, r ≠ k → slot m.image (g.next i r).val = raw p r x)

def ok (lib : Fin 17 → Graph) (p : Problem) (k : Fin 4) (w : Cover) : Bool :=
  w.charts.toList.all (chartOK lib p k) && decide (∀ q : Fin p.n,
    let j := slot w.selection q.val
    let m := w.charts.getD j default
    let i := slot w.roots q.val
    j < w.charts.size ∧ i < (lib m.template).last+1 ∧ slot m.image i = q.val)

variable {p : Problem} {e : Nat} {a : Accepted p e} {k : Fin 4} {lib : Fin 17 → Graph}

structure MapAt (a : Accepted p e) (lib : Fin 17 → Graph) (k : Fin 4) (q : Fin p.n) where
  t : Fin 17
  omitted : (lib t).omitted = k
  base : (lib t).Row → Fin p.n
  root : (lib t).Row
  hit : base root = q
  tag : ∀ i, stateType (base i) = Fin.ofNat 7 (slot (lib t).tags i.val)
  edge : ∀ i r, r ≠ k → base ((lib t).next i r) = if r=0 then base i else a.rank r (base i)

def readMap {w : Cover} (pass : ok lib p k w = true) (a : Accepted p e) (q : Fin p.n) :
    MapAt a lib k q := by
  let j := slot w.selection q.val
  let m := w.charts.getD j default
  let g := lib m.template
  let i := slot w.roots q.val
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at pass
  have sel := pass.2 q
  change j < w.charts.size ∧ i < g.last+1 ∧ slot m.image i = q.val at sel
  have mem : m ∈ w.charts.toList := by
    apply Array.mem_toList_iff.mpr
    simpa [m, Array.getD,sel.1] using Array.getElem_mem (xs:=w.charts) sel.1
  have checked := List.all_eq_true.mp pass.1 m mem
  simp only [chartOK,Bool.and_eq_true,decide_eq_true_eq] at checked
  have row (u : g.Row) : slot m.image u.val < p.n ∧
      slot p.tags (slot m.image u.val) = slot g.tags u.val ∧
      ∀ r : Fin 4, r ≠ k → slot m.image (g.next u r).val = raw p r (slot m.image u.val) :=
    of_decide_eq_true (List.all_eq_true.mp checked.2 u (List.mem_ofFn.mpr ⟨u,rfl⟩))
  let base (u : g.Row) : Fin p.n := ⟨_,(row u).1⟩
  refine ⟨m.template,checked.1,base,⟨i,sel.2.1⟩,Fin.ext sel.2.2,?_,?_⟩
  · intro u
    exact congrArg (Fin.ofNat 7) (row u).2.1
  · intro u r hr
    have step := (row u).2.2 r hr
    fin_cases r <;> apply Fin.ext <;> exact step

def atVertex {q : Fin p.n} (A : MapAt a lib 0 q) : Located a lib 0 q :=
  ⟨A.t,A.omitted,A.base,A.root,A.hit,A.tag,fun i r hr => by simpa [hr] using A.edge i r hr⟩

def switches (g : Graph) (color : Nat) := decide (∀ (i : g.Row) (r : Fin 4), r ≠ 1 →
  color.testBit (g.next i r).val = if r=0 then !color.testBit i.val else color.testBit i.val)

def atEdge {q : Fin p.n} (A : MapAt a lib 1 q) (color : Nat)
    (twists : switches (lib A.t) color = true) : Located a lib 1 q := by
  let b := fun i : (lib A.t).Row => color.testBit i.val
  let st (i : (lib A.t).Row) := if b i = b A.root then A.base i else a.rank 0 (A.base i)
  refine ⟨A.t,A.omitted,st,A.root,by simpa [st] using A.hit,?_,?_⟩
  · intro i
    by_cases side : b i = b A.root
    · simpa [st,side] using A.tag i
    · have h := congrArg (Fin.ofNat 7) (a.preserves_tag (A.base i))
      exact (show stateType (st i) = stateType (A.base i) by simpa [st,side,stateType,decodeType] using h.symm).trans (A.tag i)
  · intro i r hr
    have flip : b ((lib A.t).next i r) = if r=0 then !(b i) else b i :=
      of_decide_eq_true twists i r hr
    have step := A.edge i r hr
    by_cases z : r=0
    · subst r
      simp only [if_pos rfl] at step flip
      cases hi : b i <;> cases hb : b A.root <;>
        simp [st,flip,step,hi,hb,a.rank_back 0 (A.base i)]
    · simp only [if_neg z] at step flip
      have commute : Function.Commute (a.rank 0) (a.rank r) := by
        fin_cases r
        · exact False.elim (z rfl)
        · exact False.elim (hr rfl)
        · exact a.commute02
        · exact a.commute03
      by_cases h : b i=b A.root <;> simp [st,flip,step,h,commute.eq]

#print axioms atVertex
#print axioms atEdge
end Census.RegisterMarks.Static
