import TrivialMaskReplay

/-! A polygon of prescribed period k+1 with k installed directed steps forces
its remaining chart. The index needs only the forward lookup property on actual
option lanes. A missing entry therefore certifies impossibility as well. -/
namespace Census.TrivialChain
open TrivialMask PositiveSearch EndpointPartition

abbrev Index := Nat → Nat → Option Nat

def Represents (p : Problem) (index : Index) : Prop :=
  ∀ i a, p.options[i]? = some a → ∀ x < p.n, a.domain.testBit x = true →
    index x (slot p.s₁ (slot a.value x)) = some i

def indexBlock (p : Problem) (index : Index) (start count : Nat) : Bool :=
  (List.range count).all fun k =>
    let i := start+k
    match p.options[i]? with
    | none => true
    | some a => (List.range p.n).all fun x =>
        !a.domain.testBit x || index x (slot p.s₁ (slot a.value x)) == some i

theorem index_checked (p : Problem) (index : Index)
    (ok : indexBlock p index 0 p.options.size = true) : Represents p index := by
  intro i a hi x hx bit
  have hi' := (Array.getElem?_eq_some_iff.mp hi).1
  have c := List.all_eq_true.mp ok i (List.mem_range.mpr hi')
  simp only [Nat.zero_add,hi] at c
  simpa [bit] using List.all_eq_true.mp c x (List.mem_range.mpr hx)

theorem index_join (p : Problem) (index : Index) (start a b : Nat)
    (l : indexBlock p index start a = true) (r : indexBlock p index (start+a) b = true) :
    indexBlock p index start (a+b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  by_cases lo : i<a
  · exact List.all_eq_true.mp l i (List.mem_range.mpr lo)
  · have q := List.all_eq_true.mp r (i-a) (List.mem_range.mpr (by omega))
    simpa only [show start+a+(i-a)=start+i by omega] using q

abbrev Supports := Nat → List Nat

def sparse (p : Problem) (index : Index) (sup : Supports) (start count : Nat) : Bool :=
  (List.range count).all fun k =>
    let i := start+k
    match p.options[i]? with
    | none => true
    | some a => (mask (sup i) == a.domain) && (sup i).all fun x =>
        index x (slot p.s₁ (slot a.value x)) == some i

theorem sparse_checked (p : Problem) (index : Index) (sup : Supports)
    (ok : sparse p index sup 0 p.options.size = true) : Represents p index := by
  intro i a hi x hx bit
  have hi' := (Array.getElem?_eq_some_iff.mp hi).1
  have c := List.all_eq_true.mp ok i (List.mem_range.mpr hi')
  simp only [Nat.zero_add,hi,Bool.and_eq_true,beq_iff_eq] at c
  have activeBit : (mask (sup i)).testBit x = true := by rw [c.1]; exact bit
  have member : x ∈ sup i := by simpa using activeBit
  exact beq_iff_eq.mp (List.all_eq_true.mp c.2 x member)

theorem sparse_join (p : Problem) (index : Index) (sup : Supports) (start a b : Nat)
    (l : sparse p index sup start a = true) (r : sparse p index sup (start+a) b = true) :
    sparse p index sup start (a+b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  by_cases lo : i<a
  · exact List.all_eq_true.mp l i (List.mem_range.mpr lo)
  · have q := List.all_eq_true.mp r (i-a) (List.mem_range.mpr (by omega))
    simpa only [show start+a+(i-a)=start+i by omega] using q

def cleanBlock (p : Problem) (start count : Nat) : Bool :=
  (List.range count).all fun k =>
    match p.options[start+k]? with
    | none => true
    | some a => (List.range p.n).all fun x => a.domain.testBit x || slot a.value x == 0

theorem clean_join (p : Problem) (start a b : Nat)
    (l : cleanBlock p start a = true) (r : cleanBlock p (start+a) b = true) :
    cleanBlock p start (a+b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  by_cases lo : i<a
  · exact List.all_eq_true.mp l i (List.mem_range.mpr lo)
  · have q := List.all_eq_true.mp r (i-a) (List.mem_range.mpr (by omega))
    simpa only [show start+a+(i-a)=start+i by omega] using q

theorem clean_checked (p : Problem) (ok : cleanBlock p 0 p.options.size = true) :
    clean p = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have e := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simpa [hi] using e

def readIndex (data : Array (Array Nat)) : Index := fun x z =>
  let row := data[x/16]!.getD (x%16) 0
  let v := (row >>> (10*z)) % 1024
  if v=0 then none else some (v-1)

def readSupport (data : Array (Array Nat)) : Supports := fun i =>
  let w := data[i/16]!.getD (i%16) 0
  (List.range (w%64)).map fun k => (w >>> (6+9*k)) % 512

private theorem present (p : Problem) (index : Index) (rep : Represents p index)
    (hc : clean p = true) (ids : List Nat) (e x : Nat) (he : assembled p ids = some e)
    (hx : x<p.n) : ∃ i ∈ ids, index x (step p e x) = some i := by
  have part := of_assembly p ids e he
  have one : (ids.filter (active p x)).length = 1 := by
    rw [← List.countP_eq_length_filter,part.count]
    simp [hx]
  obtain ⟨i,only⟩ := List.length_eq_one_iff.mp one
  have hm : i ∈ ids.filter (active p x) := by simp [only]
  obtain ⟨mem,act⟩ := List.mem_filter.mp hm
  let a := p.options[i]'(part.bounds i mem)
  have ha : p.options[i]? = some a := Array.getElem?_eq_some_iff.mpr ⟨part.bounds i mem,rfl⟩
  have bit : a.domain.testBit x = true := by simpa [active,ha] using act
  exact ⟨i,mem,by simpa [step,installed_lane hc he mem hx ha bit] using rep i a ha x hx bit⟩

def trace (p : Problem) (m : Nat) (x : Nat) : List Nat → Option Nat
  | [] => some x
  | i::tail => do
    if !m.testBit i then none else
      let y ← prediction p i x
      trace p m (slot p.s₁ y) tail

private theorem trace_sound {p : Problem} {m e : Nat} {ids : List Nat}
    (hc : clean p = true) (sub : Subproblem p m ids) (he : assembled p ids = some e)
    (route : List Nat) (x z : Nat) (h : trace p m x route = some z) :
    walk p e route.length x = z := by
  induction route generalizing x z with
  | nil => simpa [trace,walk] using h
  | cons i tail ih =>
    by_cases bit : m.testBit i = true
    · have mem : i ∈ ids := by simpa using (below_iff _ _).mp sub.2 i bit
      cases ho : p.options[i]? with
      | none => simp [trace,bit,prediction,ho] at h
      | some a =>
        by_cases activeAt : x<p.n ∧ a.domain.testBit x=true
        · have lane := installed_lane hc he mem activeAt.1 ho activeAt.2
          have rest : trace p m (slot p.s₁ (slot a.value x)) tail = some z := by
            simpa [trace,bit,prediction,ho,activeAt.1,activeAt.2] using h
          simpa [walk,step,lane] using ih _ _ rest
        · simp [trace,bit,prediction,ho,activeAt] at h
    · simp [trace,bit] at h

private theorem walk_last (p : Problem) (e n x : Nat) :
    walk p e (n+1) x = step p e (walk p e n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (step p e x)

structure Witness where
  start : Nat
  route : List Nat
  tail : Nat
deriving Inhabited

def verified (p : Problem) (m : Nat) (w : Witness) :=
  decide (w.start < p.n ∧ w.tail < p.n ∧ slot p.orders w.start = w.route.length+1) &&
  (trace p m w.start w.route == some w.tail)

private theorem requiredStep {p : Problem} {m : Nat} {w : Witness}
    (hc : clean p=true) (ok : verified p m w=true) {ids : List Nat}
    (hs : Subproblem p m ids) : ∃ e, assembled p ids = some e ∧ step p e w.tail = w.start := by
  have v := (List.mem_filter.mp hs.1).2
  cases he : assembled p ids with
  | none => simp [valid,he] at v
  | some e =>
    have hv : validEnd p e = true := by simpa [valid,he] using v
    obtain ⟨⟨hx,_,len⟩,trail⟩ := (by simpa [verified] using ok :
      (w.start<p.n ∧ w.tail<p.n ∧ slot p.orders w.start=w.route.length+1) ∧ trace p m w.start w.route = some w.tail)
    have loop := List.all_eq_true.mp hv w.start (List.mem_range.mpr hx)
    simp only [Bool.and_eq_true,beq_iff_eq] at loop
    have endLoop : walk p e (slot p.orders w.start) w.start = w.start := loop.2
    rw [len,walk_last,trace_sound hc hs he w.route w.start w.tail trail] at endLoop
    exact ⟨_,rfl,endLoop⟩

theorem force {p : Problem} (hc : clean p=true) (index : Index) (rep : Represents p index)
    {m i : Nat} (w : Witness) (ok : verified p m w=true) (hit : index w.tail w.start = some i) :
    Forces p m (2^i) := by
  intro ids hs
  obtain ⟨e,he,required⟩ := requiredStep hc ok hs
  have bound : w.tail < p.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  obtain ⟨j,mj,hj⟩ := present p index rep hc ids e w.tail he bound
  rw [required,hit] at hj
  have ij := Option.some.inj hj
  subst j
  apply (below_iff _ _).mpr
  intro h hh
  have eq : i=h := by simpa [Nat.testBit_two_pow] using hh
  simpa [← eq] using mj

theorem reject {p : Problem} (hc : clean p=true) (index : Index) (rep : Represents p index)
    {m : Nat} (w : Witness) (ok : verified p m w=true) (miss : index w.tail w.start = none) :
    Impossible p m := by
  intro ids hs
  obtain ⟨e,he,required⟩ := requiredStep hc ok hs
  have bound : w.tail < p.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  obtain ⟨j,_,hj⟩ := present p index rep hc ids e w.tail he bound
  simp [required,miss] at hj

#print axioms force
#print axioms reject
end Census.TrivialChain
