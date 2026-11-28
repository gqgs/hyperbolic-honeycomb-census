import CoverageColumns

/-! For an invertible flag map one target chart is pulled back to one source
chart. Verify that relation once on the target chart's exact finite domain. -/
namespace Census.CoveragePermutation
open TrivialMask TrivialPositive EndpointPartition CoverageColumns
structure Pullback where
  chart : Nat
  flags : List Nat
deriving Inhabited

def inverses (_p : Problem) (h g : Nat) (x : Nat) := slot g (slot h x) == x
def chartOK (p : Problem) (h g : Nat) (xs : Nat → Pullback) (k : Nat) :=
  let r := xs k
  (p.options[k]?).any fun opt => (mask r.flags == opt.domain) &&
    decide (r.chart<p.options.size) && r.flags.all (fun x => matching p p h (slot g x) r.chart k)

theorem chart_match {p h g xs k x} (inv : inverses p h g x=true)
    (checked : chartOK p h g xs k=true) (present : active p (slot h x) k=true) :
    (xs k).chart<p.options.size ∧ matching p p h x (xs k).chart k=true := by
  cases eq : p.options[k]? with
  | none => simp [chartOK,eq] at checked
  | some opt =>
    have dom : opt.domain.testBit (slot h x)=true := by simpa [active,eq] using present
    obtain ⟨⟨keys,lt⟩,good⟩ := (by simpa [chartOK,eq] using checked :
      (mask (xs k).flags=opt.domain ∧ (xs k).chart<p.options.size) ∧ _)
    have hit : slot h x ∈ (xs k).flags := by
      simpa only [←keys,bit_mask,decide_eq_true_eq] using dom
    have step := good _ hit
    rw [show slot g (slot h x)=x from beq_iff_eq.mp inv] at step
    exact ⟨lt,step⟩

structure Entry where
  raw : Nat
  options : List Nat

def batch (c : Columns) (xs : Nat → Pullback) : List Nat → List Entry → Bool
  | [],[] => true
  | m::ms,en::es => (mask en.options==m) &&
      en.options.all (fun k => (c (xs k).chart).testBit en.raw) && batch c xs ms es
  | _,_ => false

def positions (es : List Entry) := mask (es.map Entry.raw)

theorem included {p : Problem} {c h g xs ms es j}
    (inv : ∀ x<p.n, inverses p h g x=true)
    (pull : ∀ k<p.options.size, chartOK p h g xs k=true)
    (checks : batch c xs ms es=true) (hit : (positions es).testBit j=true) :
    ∃ m∈ms, ∀ k, m.testBit k=true → ∀ x : Fin p.n, active p (slot h x.val) k=true →
      ∃ i, (mask (ids p c j)).testBit i=true ∧ matching p p h x.val i k=true := by
  have belongs : j∈es.map Entry.raw := by simpa [positions] using hit
  clear hit
  induction ms generalizing es with
  | nil =>
    cases es with
    | nil => simp at belongs
    | cons => contradiction
  | cons m ms ih =>
    cases es with
    | nil => contradiction
    | cons en es =>
      obtain ⟨⟨key,choices⟩,rest⟩ := (by simpa only [batch,Bool.and_eq_true,beq_iff_eq] using checks :
        (mask en.options=m ∧ _) ∧ _)
      rcases List.mem_cons.mp belongs with same|later
      · refine ⟨m,List.mem_cons_self,?_⟩
        intro k picked x activeAt
        have member : k∈en.options := by simpa only [←key,bit_mask,decide_eq_true_eq] using picked
        have existsOption : k<p.options.size := by
          by_cases b : k < p.options.size
          · exact b
          · have gone : p.options[k]?=none := Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt b)
            simp only [active,gone,Option.getD_none] at activeAt
            change (0:Nat).testBit _=true at activeAt
            simp at activeAt
        obtain ⟨lt,ok⟩ := chart_match (inv _ x.isLt) (pull k existsOption) activeAt
        have chosen := List.all_eq_true.mp choices k member
        refine ⟨(xs k).chart,?_,ok⟩
        simp [ids,TrivialPositive.chosen,col,same,chosen,lt]
      · obtain ⟨z,mem,cert⟩ := ih rest later
        exact ⟨z,List.mem_cons_of_mem _ mem,cert⟩

def Image (p : Problem) (c : Columns) (h : Nat) (ms : List Nat) (live : Nat) : Prop :=
  ∀ j, live.testBit j=true → ∃ m∈ms, ∀ k, m.testBit k=true → ∀ x : Fin p.n,
    active p (slot h x.val) k=true → ∃ i, (mask (ids p c j)).testBit i=true ∧ matching p p h x.val i k=true

theorem image_block {p c h g xs ms es live}
    (inv : ∀ x<p.n, inverses p h g x=true)
    (pull : ∀ k<p.options.size, chartOK p h g xs k=true)
    (checks : batch c xs ms es=true) (positionsOK : positions es=live) : Image p c h ms live := by
  intro j hit
  exact included inv pull checks (positionsOK ▸ hit)

theorem image_join {p c h ms ns a b} (left : Image p c h ms a) (right : Image p c h ns b) :
    Image p c h (ms++ns) (a ||| b) := by
  intro j hit
  rcases Bool.or_eq_true_iff.mp (show (a.testBit j || b.testBit j)=true by simpa using hit) with l|r
  · obtain ⟨m,mem,z⟩ := left j l
    exact ⟨m,List.mem_append_left _ mem,z⟩
  · obtain ⟨m,mem,z⟩ := right j r
    exact ⟨m,List.mem_append_right _ mem,z⟩

end Census.CoveragePermutation
