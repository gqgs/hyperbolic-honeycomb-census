import UniversalCellTarget

/-! Tree paths determine the row labels. The depth-zero entries are tree
edges, in either orientation. At positive depth one uses the other path
around a two-rank polygon, every edge of which has smaller depth.
This proves all transitions of each actual row graph, including folds in
the target. -/
namespace Census.UniversalCell
open RegisterMarks RegisterGauge EndpointRegister
set_option maxRecDepth 60000

structure Packed where
  paths : Array Nat
  labels : Array Nat

def decode : Nat → Nat → List (Fin 4)
  | 0,_ => []
  | fuel+1,n => if n≤1 then [] else Fin.ofNat 4 (n%4)::decode fuel (n/4)

def path (g : Graph) (d : Packed) (i : g.Row) := decode 48 (d.paths.getD i.val 1)
def tag (g : Graph) (i : g.Row) := Fin.ofNat 7 (slot g.tags i.val)
def lane (g : Graph) (d : Packed) (i : g.Row) (r : Fin 4) :=
  ((d.labels.getD i.val 0) >>> (8*r.val)) % 256
def depth (g : Graph) (d : Packed) (i : g.Row) (r : Fin 4) := lane g d i r / 4
def other (g : Graph) (d : Packed) (i : g.Row) (r : Fin 4) := Fin.ofNat 4 (lane g d i r % 4)
def detour (t : Fin 7) (r s : Fin 4) := alternating s r (per t s r-1) ++ [s]

private def lower (g : Graph) (d : Packed) (l : Nat) (i : g.Row) : List (Fin 4) → Bool
  | [] => true
  | r::w => decide (r≠3 ∧ depth g d i r<l) && lower g d l (g.next i r) w

private def edgeOK (g : Graph) (d : Packed) (i : g.Row) (r : Fin 4) :=
  let j := g.next i r
  let l := depth g d i r
  if l=0 then decide (path g d j=path g d i++[r] ∨ path g d i=path g d j++[r])
  else
    let s := other g d i r
    let w := detour (tag g i) r s
    decide (s≠3 ∧ s≠r ∧ 0<per (tag g i) s r ∧
      lower g d l i w=true ∧ run (fun t x => g.next x t) i w=j)

private def rowOK (g : Graph) (d : Packed) (i : g.Row) := decide (
  (∀ r ∈ path g d i, r≠3) ∧
  run (fun r t => predict t r) (tag g 0) (path g d i) = tag g i ∧
  run (fun r t => predict t r) (tag g i) (path g d i).reverse = tag g 0 ∧
  ∀ r : Fin 4, r≠3 → edgeOK g d i r=true)

def passes (g : Graph) (d : Packed) := (List.finRange (g.last+1)).all (rowOK g d)

private theorem rows {g : Graph} {d : Packed} (pass : passes g d=true) (i : g.Row) :
    (∀ r ∈ path g d i, r≠3) ∧
    run (fun r t => predict t r) (tag g 0) (path g d i) = tag g i ∧
    run (fun r t => predict t r) (tag g i) (path g d i).reverse = tag g 0 ∧
    ∀ r : Fin 4, r≠3 → edgeOK g d i r=true :=
  of_decide_eq_true (List.all_eq_true.mp pass i (List.mem_ofFn.mpr ⟨i,rfl⟩))

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)

include hp in
private theorem observed (q : Fin p.n) (w : List (Fin 4)) (ok : ∀ r∈w, r≠3) :
    stateType (run a.rank q w)=run (fun r t => predict t r) (stateType q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    change stateType (run _ (a.rank r q) w)=run _ (predict (stateType q) r) w
    rw [ih _ (fun t ht => ok t (List.mem_cons_of_mem r ht)),predicted hp a q r (ok _ List.mem_cons_self)]

variable {g : Graph} {d : Packed} (pass : passes g d=true)

include hp in
private theorem finish_detour (q : Fin p.n) (t : Fin 7) (ht : stateType q=t) (r s : Fin 4)
    (hr : r≠3) (hs : s≠3) (ne : s≠r) (pos : 0<per t s r) :
    run a.rank q (detour t r s)=a.rank r q := by
  have word : detour t r s++[r]=alternating s r (per t s r) := by
    calc
      _ = alternating s r (per t s r-1) ++ [s,r] := List.append_assoc _ _ _
      _ = alternating s r (per t s r-1+1) := last_pair .. 
      _ = _ := congrArg _ (by omega)
  have h := closed hp a q s r hs hr ne
  rw [ht,← word,append] at h
  change a.rank r (run _ _ _) = q at h
  exact (a.rank_back r _).symm.trans (congrArg (a.rank r) h)

private theorem lower_walk (f : g.Row → Fin p.n) (l : Nat)
    (good : ∀ i r, r≠3 → depth g d i r<l → f (g.next i r)=a.rank r (f i))
    (i : g.Row) (w : List (Fin 4)) (ok : lower g d l i w=true) :
    f (run (fun r x => g.next x r) i w)=run a.rank (f i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    obtain ⟨⟨nr,small⟩,rest⟩ := (by simpa only [lower,Bool.and_eq_true,decide_eq_true_eq] using ok :
      (r≠3 ∧ depth g d i r<l) ∧ lower g d l (g.next i r) w=true)
    change f (run _ (g.next i r) w)=run _ (a.rank r (f i)) w
    rw [ih _ rest,good i r nr small]

include hp pass in
theorem all_edges (q : Fin p.n) (hq : stateType q=tag g 0) :
    let f := fun i => run a.rank q (path g d i)
    ∀ i r, r≠3 → f (g.next i r)=a.rank r (f i) := by
  let f := fun i => run a.rank q (path g d i)
  have tags (i : g.Row) : stateType (f i)=tag g i := by
    rw [show f i=run a.rank q (path g d i) from rfl,observed hp a q _ (rows pass i).1,hq]
    exact (rows pass i).2.1
  have handle (l : Nat) : ∀ i r, r≠3 → depth g d i r=l → f (g.next i r)=a.rank r (f i) := by
    induction l using Nat.strong_induction_on with | h l less =>
      intro i r ne lev
      have data := (rows pass i).2.2.2 r ne
      by_cases z : depth g d i r=0
      all_goals simp only [edgeOK,z,if_true,if_false] at data
      · obtain x|x := of_decide_eq_true data
        · change run _ q (path g d (g.next i r))=a.rank r _
          rw [x,append]; rfl
        · change _=a.rank r (run _ q (path g d i))
          rw [x,append]
          exact (a.rank_back r _).symm
      · obtain ⟨not3,diff,pos,low,ends⟩ := of_decide_eq_true data
        have walk := lower_walk a f l (fun v t nr sm => less _ sm v t nr rfl) i _
          (lev ▸ low)
        rw [ends] at walk
        exact walk.trans (finish_detour hp a (f i) _ (tags i) r _ ne not3 diff pos)
  exact fun i r nr => handle _ i r nr rfl

/-- Rebase the single tree/peeling certificate at any physical row in
the template whose type matches the chosen target state. -/
def locate {lib : Fin 17 → Graph} (t : Fin 17) {d : Packed} (pass : passes (lib t) d=true)
    (om : (lib t).omitted=3) (i : (lib t).Row) (x : Fin p.n) (type : stateType x=tag (lib t) i) :
    Located a lib 3 x := by
  let base := run a.rank x (path (lib t) d i).reverse
  have baseTag : stateType base=tag (lib t) 0 := by
    rw [show base=run _ x _ from rfl,observed hp a x _ (fun r hr => (rows pass i).1 r (List.mem_reverse.mp hr)),type]
    exact (rows pass i).2.2.1
  refine ⟨t,om,fun j => run a.rank base (path (lib t) d j),i,?_,?_,all_edges hp a pass base baseTag⟩
  · simpa only [List.reverse_reverse] using back a.rank a.rank_back (path (lib t) d i).reverse x
  · intro j
    rw [observed hp a base _ (rows pass j).1,baseTag]
    exact (rows pass j).2.1

#print axioms all_edges
#print axioms locate

end Census.UniversalCell
