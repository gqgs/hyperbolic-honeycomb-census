import LocalLinkSubCheck
import RegisterGaugeTypes

namespace Census.LocalQuotient
open LocalLinkTables

/-- A concrete full flag label presents the original table, with precisely the listed orbit fibers. -/
structure Certificate (c : Case) (m : Nat) (p : Problem) where
  label : Flag → Fin p.n
  onto : Function.Surjective label
  one : ∀ x, slot p.s₁ (label x).val=(label (LocalLinkTables.step c 0 x)).val
  two : ∀ x, slot p.s₂ (label x).val=(label (LocalLinkTables.step c 1 x)).val
  three : ∀ x, slot p.s₃ (label x).val=(label (LocalLinkTables.step c 2 x)).val
  tag : ∀ x, slot p.tags (label x).val=(LocalLinkTables.tag c x).val
  order : ∀ x, slot p.orders (label x).val=RegisterGauge.orderOf (LocalLinkTables.tag c x)
  fiber : ∀ x y, label x=label y ↔ ∃ i : Fin (LocalLinkTables.order c),
    m.testBit i.val=true ∧ action c i.val x=y
  size : p.n * (activeIds c m).length=336

structure Data where
  labels : Nat
  reps : Nat
  phases : Nat

def Data.code (q : Data) (x : Flag) := slot q.labels x.val
def Data.rep (q : Data) (l : Nat) : Flag := Fin.ofNat 336 (slot q.reps l)
def Data.phase (q : Data) (x : Flag) := slot q.phases x.val

def baseTest (c : Case) (m : Nat) (p : Problem) (q : Data) :=
  decide (p.n*(activeIds c m).length=336) &&
  (List.range p.n).all fun l => decide (q.code (q.rep l)=l)

def laneTest (c : Case) (m : Nat) (p : Problem) (q : Data) (n : Nat) : Bool :=
  let x := Fin.ofNat 336 n
  let l := q.code x
  let t := q.phase x
  decide (l < p.n ∧ slot p.s₁ l=q.code (LocalLinkTables.step c 0 x) ∧
    slot p.s₂ l=q.code (LocalLinkTables.step c 1 x) ∧ slot p.s₃ l=q.code (LocalLinkTables.step c 2 x) ∧
    slot p.tags l=(tag c x).val ∧ slot p.orders l=RegisterGauge.orderOf (tag c x) ∧
    t < order c ∧ m.testBit t=true ∧ action c t (q.rep l)=x) &&
  (activeIds c m).all fun i =>
    let g := productIndex c i (inverseIndex c t)
    decide (q.code (action c i x)=l ∧ g < order c ∧ m.testBit g=true ∧ action c g x=action c i (q.rep l))

theorem precise {c m p q} (base : baseTest c m p q=true)
    (lanes : block (laneTest c m p q) 0 336=true) : ∃ D : Certificate c m p, ∀ x, (D.label x).val=q.code x := by
  have init : p.n*(activeIds c m).length=336 ∧ ∀ l, l<p.n → q.code (q.rep l)=l := by
    simpa only [baseTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] using base
  have facts (x : Flag) := block_at lanes x.val (Nat.zero_le _) x.isLt
  simp only [laneTest,Fin.ofNat_val_eq_self,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at facts
  let code (x : Flag) : Fin p.n := ⟨q.code x,(facts x).1.1⟩
  refine ⟨⟨code,?_,fun x => (facts x).1.2.1,fun x => (facts x).1.2.2.1,fun x => (facts x).1.2.2.2.1,
    fun x => (facts x).1.2.2.2.2.1,fun x => (facts x).1.2.2.2.2.2.1,?_,init.1⟩,fun _ => rfl⟩
  · intro l
    exact ⟨q.rep l.val,Fin.ext (init.2 l.val l.isLt)⟩
  · intro x y
    constructor
    · intro eq
      have same : q.code x=q.code y := congrArg Fin.val eq
      obtain ⟨lt,bit,trans⟩ := (facts y).1.2.2.2.2.2.2
      have mem : q.phase y ∈ activeIds c m := List.mem_filter.mpr ⟨List.mem_range.mpr lt,bit⟩
      obtain ⟨_,bound,hit,act⟩ := (facts x).2 (q.phase y) mem
      exact ⟨⟨_,bound⟩,hit,act.trans ((congrArg (fun l => action c (q.phase y) (q.rep l)) same).trans trans)⟩
    · rintro ⟨i,hi,rfl⟩
      exact Fin.ext ((facts x).2 i.val (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,hi⟩)).1.symm

theorem certificate {c m p q} (base : baseTest c m p q=true)
    (lanes : block (laneTest c m p q) 0 336=true) : Nonempty (Certificate c m p) :=
  ⟨(precise base lanes).choose⟩

#print axioms precise
end Census.LocalQuotient
