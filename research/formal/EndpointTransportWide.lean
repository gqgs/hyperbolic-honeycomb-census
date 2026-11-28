import EndpointTransportChecks

namespace Census.EndpointTransport
open EndpointPartition
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Option indices can require more bits than flag-state indices. Existing
transport files use nine for both. -/
def optionSlot (width packed i : Nat) : Nat := (packed >>> (width*i)) % 2^width
def Code.optionAt (c : Code) (width i : Nat) := optionSlot width c.options i

structure WideCharts (p q : Problem) (c : Code) (i : Nat) (width : Nat := 9) : Prop where
  valid : c.optionAt width i < q.options.size
  leftInv : optionSlot width c.inverseOptions (c.optionAt width i) = i
  bounded : (side q (c.optionAt width i)).domain < 2^q.n
  dom : ∀ x < p.n, active q (c.F x) (c.optionAt width i) = active p x i
  lane : ∀ x < p.n, active p x i = true →
    slot (side q (c.optionAt width i)).value (c.F x) = c.F (slot (side p i).value x)

structure WideCompatible (p q : Problem) (c : Code) (width : Nat := 9) : Prop where
  state : ∀ x < p.n, c.F x < q.n ∧ slot c.inverseStates (c.F x) = x
  onto : ∀ y < q.n, ∃ x < p.n, c.F x = y
  moves : ∀ x < p.n, Moves p q c x
  charts : ∀ i < p.options.size, WideCharts p q c i width

namespace WideCompatible
variable {p q : Problem} {c : Code} {width : Nat} (h : WideCompatible p q c width)
include h

theorem map_partition (ids : List Nat) (a : Partition p ids) : Partition q (ids.map (c.optionAt width)) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (h.charts _ (a.bounds _ hj)).valid
  · intro y
    by_cases hy : y < q.n
    · obtain ⟨x,hx,rfl⟩ := h.onto _ hy
      rw [List.countP_map]
      have eq := List.countP_congr (l := ids) (p := active q (c.F x) ∘ c.optionAt width)
        (q := active p x) (fun i hi => by
          change active q (c.F x) (c.optionAt width i) = true ↔ active p x i = true
          rw [(h.charts _ (a.bounds _ hi)).dom _ hx])
      rw [eq,a.count]
      simp [hx,hy]
    · simp only [hy,decide_false,Bool.toNat_false]
      apply List.countP_eq_zero.mpr
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have small := Nat.lt_of_lt_of_le (h.charts _ (a.bounds _ hj)).bounded
        (Nat.pow_le_pow_right (by decide) (show q.n ≤ y by omega))
      have absent := Nat.testBit_lt_two_pow small
      simp [active,side] at absent ⊢
      exact absent

theorem map_nodup (ids : List Nat) (bound : ∀ i ∈ ids, i < p.options.size)
    (nd : ids.Nodup) : (ids.map (c.optionAt width)).Nodup := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)) tail⟩
    intro hi
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hi
    have a := (h.charts i (bound _ (by simp))).leftInv
    have b := (h.charts j (bound _ (List.mem_cons_of_mem _ hj))).leftInv
    rw [eq,a] at b
    exact notIn (b ▸ hj)

private theorem valid_push (e f : Nat) (hv : validEnd p e = true)
    (image : ∀ x < p.n, slot f (c.F x) = c.F (slot e x)) : validEnd q f = true := by
  have facts (x : Nat) (hx : x < p.n) := List.all_eq_true.mp hv x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at facts
  have eb (x : Nat) (hx : x < p.n) : slot e x < p.n := (facts x hx).1.1.1.1.1
  have walks (n x : Nat) (hx : x < p.n) : walk q f n (c.F x) = c.F (walk p e n x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      simp only [walk,step,image _ hx,(h.moves _ (eb x hx)).r1]
      exact ih _ (h.moves _ (eb x hx)).b1
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto _ (List.mem_range.mp hy)
  obtain ⟨⟨⟨⟨⟨hb,back⟩,tag⟩,two⟩,three⟩,polygon⟩ := facts x hx
  have m := h.moves x hx
  have m' := h.moves _ hb
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [image _ hx]; exact (h.state _ hb).1
  · rw [image _ hx,image _ hb,back]
  · rw [image _ hx,m.tag,m'.tag,tag]
  · rw [image _ hx,m.r2,image _ m.b2,m'.r2,two]
  · rw [image _ hx,m.r3,image _ m.b3,m'.r3,three]
  · rw [m.order,walks _ _ hx,polygon]

/-- Every accepted endpoint has an accepted image on the destination
table, with pointwise conjugacy on every flag-state lane. -/
theorem push_marks {ids : List Nat} {e : Nat} (member : ids ∈ fullSolutions p)
    (he : assembled p ids = some e) (cp : PositiveSearch.clean p = true)
    (cq : PositiveSearch.clean q = true) (layout : Layout q) :
    ∃ out ∈ fullSolutions q, (ids.map (c.optionAt width)).Perm out ∧ ∃ f, assembled q out = some f ∧
      ∀ x < p.n, slot f (c.F x) = c.F (slot e x) := by
  obtain ⟨sel,valid⟩ := List.mem_filter.mp member
  have old := of_assembly p ids e he
  have part := h.map_partition ids old
  have ndup := h.map_nodup ids old.bounds (selection_nodup _ [] _ (by simp) sel)
  obtain ⟨out,chosen,perm⟩ := normalize layout _ part ndup
  obtain ⟨f,hf⟩ := assembly_of _ _ (part.perm perm)
  have image (x : Nat) (hx : x < p.n) : slot f (c.F x) = c.F (slot e x) := by
    have one : (ids.filter (active p x)).length = 1 := by
      rw [← List.countP_eq_length_filter,old.count]
      simp [hx]
    obtain ⟨i,only⟩ := List.length_eq_one_iff.mp one
    obtain ⟨hi,bit⟩ := List.mem_filter.mp (show i ∈ ids.filter (active p x) by simp [only])
    have bi := old.bounds i hi
    have chart := h.charts i bi
    have hit := chart.dom x hx
    have va : p.options[i]? = some (side p i) := by simp [side,bi]
    have vb : q.options[c.optionAt width i]? = some (side q (c.optionAt width i)) := by simp [side,chart.valid]
    have src := PositiveSearch.installed_lane cp he hi hx va bit
    have inOut : c.optionAt width i ∈ out := perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have dst := PositiveSearch.installed_lane cq hf inOut (h.state _ hx).1 vb (hit.trans bit)
    rw [src,dst,chart.lane _ hx bit]
  have vq := h.valid_push e f (by simpa only [Census.valid,he] using valid) image
  refine ⟨out,List.mem_filter.mpr ⟨chosen,?_⟩,perm,f,hf,image⟩
  simpa [Census.valid,hf] using vq

end WideCompatible

def chartsAt (width : Nat) (p q : Problem) (c : Code) (i : Nat) : Bool :=
  let j := c.optionAt width i
  decide (j < q.options.size) && optionSlot width c.inverseOptions j == i &&
  decide ((side q j).domain < 2^q.n) &&
  (List.range p.n).all (fun x =>
    (active q (c.F x) j == active p x i) &&
      (!active p x i || slot (side q j).value (c.F x) == c.F (slot (side p i).value x)))


def chartRangeAt (width : Nat) (p q : Problem) (c : Code) (start count : Nat) : Bool :=
  (List.range' start count).all (chartsAt width p q c)


theorem range_join_at (width : Nat) (p q : Problem) (c : Code) (s a b : Nat)
    (h : chartRangeAt width p q c s a = true) (k : chartRangeAt width p q c (s+a) b = true) :
    chartRangeAt width p q c s (a+b) = true := by
  unfold chartRangeAt at *
  rw [← List.range'_append_1,List.all_append,h,k]
  rfl


theorem compatible_at (width : Nat) (p q : Problem) (c : Code)
    (states : pointsOK p q c = true) (inverse : pointsOK q p c.swap = true)
    (charts : chartRangeAt width p q c 0 p.options.size = true) : WideCompatible p q c width := by
  have point (x : Nat) (hx : x < p.n) := List.all_eq_true.mp states x (List.mem_range.mpr hx)
  have back (y : Nat) (hy : y < q.n) := List.all_eq_true.mp inverse y (List.mem_range.mpr hy)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at point back
  constructor
  · intro x hx
    exact (point x hx).1.1.1.1.1.1.1.1
  · intro y hy
    exact ⟨slot c.inverseStates y,(back y hy).1.1.1.1.1.1.1.1⟩
  · intro x hx
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,b1⟩,b2⟩,b3⟩,r1⟩,r2⟩,r3⟩,tag⟩,order⟩ := point x hx
    exact ⟨b1,b2,b3,r1,r2,r3,tag,order⟩
  · intro i hi
    have hi' : i ∈ List.range' 0 p.options.size :=
      List.mem_range'.mpr ⟨i,hi,by simp⟩
    have cc := List.all_eq_true.mp charts i hi'
    simp only [chartsAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
      List.mem_range] at cc
    refine ⟨cc.1.1.1,cc.1.1.2,cc.1.2,fun x hx => (cc.2 x hx).1,?_⟩
    intro x hx hb
    simpa [hb] using (cc.2 x hx).2

#print axioms compatible_at
end Census.EndpointTransport
