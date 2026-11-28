import FiberComplement
import EndpointTransportWide
import TrivialMaskBounds
import P05RelabelG1
import P05RelabelG2
import TrivialMaskTables
import trivial_search_p0_5

namespace Census.MixedOrbit
open TrivialMask FiberComplement BitRup EndpointTransport
set_option maxHeartbeats 0
set_option maxRecDepth 16000
attribute [local irreducible] fullSolutions

def generator (b : Nat) : Code := if b=1 then P05Relabel.c1 else P05Relabel.c2
def step (b i : Nat) := (generator b).optionAt 10 i
def move : List Nat → Nat → Nat
  | [], i => i
  | b::tail, i => move tail (step b i)

private theorem compatible (b : Nat) : WideCompatible p0_5 p0_5 (generator b) 10 := by
  unfold generator
  split
  · exact P05Relabel.compatible1
  · exact P05Relabel.compatible2

abbrev Has (m : Nat) (xs : List Nat) := ∀ i ∈ xs, m.testBit i = true

structure Bad (seed : List Nat) (keys : Nat → List Nat) (n m : Nat) : Prop where
  real : m ∈ rawMasks p0_5
  seedOn : Has m seed
  missing : ∀ j < n, ¬Has m (keys j)

/-- Register closure is checked on the preimage of *each* key for each generator. -/
def closedAt (keys : Nat → List Nat) (n : Nat) (pre : Nat → Nat → Nat) (b j : Nat) : Bool :=
  let k := pre b j
  decide (k<n) && (keys k).all (fun i => decide (i<528)) &&
    (mask ((keys k).map (step b)) == mask (keys j))

def seedAt (seed : List Nat) (b : Nat) : Bool :=
  seed.all (fun i => decide (i<528)) && (mask (seed.map (step b)) == mask seed)

private theorem same_mem {xs ys : List Nat} (h : mask xs=mask ys) (i : Nat) :
    i∈xs ↔ i∈ys := by
  have e := congrArg (fun j : Nat => j.testBit i) h
  simpa only [bit_mask,decide_eq_decide] using e

structure Closed (seed : List Nat) (keys : Nat → List Nat) (n : Nat) : Prop where
  validSeed : ∀ b, seedAt seed b = true
  preimages : ∃ pre, ∀ b j, j<n → closedAt keys n pre b j = true
  images : ∀ b m, m∈rawMasks p0_5 → ∃ v ∈ rawMasks p0_5, ∀ i<528, v.testBit (step b i)=m.testBit i

theorem single {seed keys n m} (closed : Closed seed keys n) (bad : Bad seed keys n m) (b : Nat) :
    ∃ v, Bad seed keys n v ∧ ∀ i<528, v.testBit (step b i)=m.testBit i := by
  obtain ⟨v,hv,images⟩ := closed.images b m bad.real
  have image (i : Nat) (hi : i<528) : v.testBit (step b i)=m.testBit i := images i hi
  refine ⟨v, ⟨hv,?_,?_⟩,image⟩
  · obtain ⟨bounded,eq⟩ := Bool.and_eq_true_iff.mp (closed.validSeed b)
    intro i hi
    have mem := (same_mem (beq_iff_eq.mp eq) i).mpr hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    rw [image _ (of_decide_eq_true (List.all_eq_true.mp bounded _ hj))]
    exact bad.seedOn _ hj
  · obtain ⟨pre,table⟩ := closed.preimages
    intro j hj yes
    obtain ⟨left,eq⟩ := Bool.and_eq_true_iff.mp (table b j hj)
    obtain ⟨small,bounded⟩ := Bool.and_eq_true_iff.mp left
    apply bad.missing (pre b j) (of_decide_eq_true small)
    intro k hk
    rw [←image k (of_decide_eq_true (List.all_eq_true.mp bounded k hk))]
    exact yes _ ((same_mem (beq_iff_eq.mp eq) _).mp (List.mem_map_of_mem hk))

theorem transport {seed keys n m} (closed : Closed seed keys n) (bad : Bad seed keys n m)
    (w : List Nat) : ∃ v, Bad seed keys n v ∧ ∀ i<528, v.testBit (move w i)=m.testBit i := by
  induction w generalizing m with
  | nil => exact ⟨m,bad,fun _ _ => rfl⟩
  | cons b rest ih =>
    obtain ⟨v,hv,one⟩ := single closed bad b
    obtain ⟨u,hu,tail⟩ := ih hv
    refine ⟨u,hu,fun i hi => ?_⟩
    have small : step b i < 528 := ((compatible b).charts i hi).valid
    exact (tail _ small).trans (one _ hi)

def pick (row : List Nat) (m : Nat) := ((row.filter m.testBit).head?.getD 0) % 528
def score (A B : List Nat) (m : Nat) := 1024*(pick A m) + pick B m

private theorem least {P : Nat → Prop} (x : Nat) (hx : P x) :
    ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  classical
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases prior : ∃ i, i < x ∧ P i
    · obtain ⟨i,lt,hi⟩ := prior
      exact ih i lt hi
    · refine ⟨x,hx,fun i hi => ?_⟩
      by_cases lt : i < x
      · exact (prior ⟨i,lt,hi⟩).elim
      · omega

theorem best {seed keys n m} (bad : Bad seed keys n m) (A B : List Nat) :
    ∃ v, Bad seed keys n v ∧ ∀ w, Bad seed keys n w → score A B w ≤ score A B v := by
  classical
  let P (k : Nat) := ∃ v, Bad seed keys n v ∧ 1000000-score A B v = k
  obtain ⟨j,⟨v,hv,eq⟩,minimal⟩ := least (P:=P) (1000000-score A B m) ⟨m,bad,rfl⟩
  refine ⟨v,hv,fun w hw => ?_⟩
  have le := minimal _ (show P (1000000-score A B w) from ⟨w,hw,rfl⟩)
  rw [←eq] at le
  have small (z : Nat) : score A B z ≤ 1000000 := by
    unfold score pick
    omega
  have sv := small v
  have sw := small w
  omega

private theorem pick_of {r : List Nat} {m k : Nat} (real : m ∈ rawMasks p0_5)
    (row : r ∈ p0_5.rows) (mem : k∈r) (bit : m.testBit k=true) (small : k<528) :
    pick r m=k := by
  obtain ⟨ids,actual,rfl⟩ := List.mem_map.mp real
  obtain ⟨a,hit⟩ := one_hit good_p0_5 actual row
  have one := List.mem_filter.mpr ⟨mem,bit⟩
  rw [hit] at one
  have same := List.mem_singleton.mp one
  simpa [pick,hit,same,Nat.mod_eq_of_lt small] using (Nat.mod_eq_of_lt small)

theorem has_neg {m : Nat} {xs : List Nat} :
    Has m xs ↔ ¬Sat m.testBit (negative xs) := by
  constructor
  · intro all sat
    obtain ⟨k,mem,lit⟩ := sat
    have m' : k ∈ xs.map (2 * ·) := by simpa only [negative,bit_mask,decide_eq_true_eq] using mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m'
    simp [Lit,all i hi] at lit
  · intro no i hi
    cases h : m.testBit i with
    | true => rfl
    | false => exact (no (negative_holds i hi h)).elim

structure Cut where
  word : List Nat
  a : Nat
  q : Nat
  second : Bool
  c : Nat
  t : Nat

def cutKeys (h : Cut) := if h.second then [h.a,h.q,h.c,h.t] else [h.a,h.q]

def cutOK (A B : List Nat) (raw : Nat) (h : Cut) := decide (
  raw=negative (cutKeys h) ∧ h.a∈A ∧ move h.word h.q ∈ A ∧ h.q<528 ∧
    (if h.second then h.a=move h.word h.q ∧ h.c∈B ∧ move h.word h.t∈B ∧ h.t<528 ∧ h.c<move h.word h.t
     else h.a<move h.word h.q))

theorem cut_sound {seed keys n m} (closed : Closed seed keys n) (bad : Bad seed keys n m)
    (A B : List Nat) (aRow : A∈p0_5.rows) (bRow : B∈p0_5.rows)
    (aBound : ∀ k∈A,k<528) (bBound : ∀ k∈B,k<528)
    (maximal : ∀ v, Bad seed keys n v → score A B v ≤ score A B m)
    (raw : Nat) (h : Cut) (ok : cutOK A B raw h=true) : Sat m.testBit raw := by
  classical
  obtain ⟨wordEq,ha,hq,small,order⟩ := of_decide_eq_true ok
  rw [wordEq]
  apply Classical.byContradiction
  intro none
  have yes := has_neg.mpr none
  obtain ⟨v,hv,images⟩ := transport closed bad h.word
  have bound := maximal v hv
  have a := pick_of bad.real aRow ha (yes h.a (by cases z : h.second <;> simp [cutKeys,z])) (aBound _ ha)
  have qb : v.testBit (move h.word h.q)=true := (images _ small).trans
    (yes _ (by cases z : h.second <;> simp [cutKeys,z]))
  have b := pick_of hv.real aRow hq qb (aBound _ hq)
  simp only [score,a,b] at bound
  cases flag : h.second with
  | false =>
    simp only [flag, Bool.false_eq_true, if_false] at order
    have mlo := Nat.mod_lt ((B.filter m.testBit).head?.getD 0) (by decide : 0<528)
    unfold pick at bound
    omega
  | true =>
    simp only [flag, if_true] at order
    obtain ⟨eq,hc,ht,st,lt⟩ := order
    have c := pick_of bad.real bRow hc (yes _ (by simp [cutKeys,flag])) (bBound _ hc)
    have tb : v.testBit (move h.word h.t)=true := (images _ st).trans (yes _ (by simp [cutKeys,flag]))
    have t := pick_of hv.real bRow ht tb (bBound _ ht)
    rw [c,t] at bound
    omega

#print axioms transport
#print axioms best
#print axioms cut_sound
end Census.MixedOrbit
