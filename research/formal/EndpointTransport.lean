import EndpointPartition

/-! Transport applies to every accepted packed endpoint of the source
table. The destination's own row order is recovered by partition
normalization. Corresponding ordered ID lists need not agree. -/
namespace Census.EndpointTransport
open EndpointPartition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def side (p : Problem) (i : Nat) : Side := p.options[i]?.getD default

structure Code where
  states : Nat
  inverseStates : Nat
  options : Nat
  inverseOptions : Nat

def Code.F (c : Code) (x : Nat) := slot c.states x
def Code.O (c : Code) (i : Nat) := slot c.options i

structure Moves (p q : Problem) (c : Code) (x : Nat) : Prop where
  b1 : slot p.s₁ x < p.n
  b2 : slot p.s₂ x < p.n
  b3 : slot p.s₃ x < p.n
  r1 : slot q.s₁ (c.F x) = c.F (slot p.s₁ x)
  r2 : slot q.s₂ (c.F x) = c.F (slot p.s₂ x)
  r3 : slot q.s₃ (c.F x) = c.F (slot p.s₃ x)
  tag : slot q.tags (c.F x) = slot p.tags x
  order : slot q.orders (c.F x) = slot p.orders x

structure Charts (p q : Problem) (c : Code) (i : Nat) : Prop where
  valid : c.O i < q.options.size
  leftInv : slot c.inverseOptions (c.O i) = i
  bounded : (side q (c.O i)).domain < 2^q.n
  dom : ∀ x < p.n, active q (c.F x) (c.O i) = active p x i
  lane : ∀ x < p.n, active p x i = true →
    slot (side q (c.O i)).value (c.F x) = c.F (slot (side p i).value x)

structure Compatible (p q : Problem) (c : Code) : Prop where
  state : ∀ x < p.n, c.F x < q.n ∧ slot c.inverseStates (c.F x) = x
  onto : ∀ y < q.n, ∃ x < p.n, c.F x = y
  moves : ∀ x < p.n, Moves p q c x
  charts : ∀ i < p.options.size, Charts p q c i

namespace Compatible
variable {p q : Problem} {c : Code} (h : Compatible p q c)
include h

theorem map_partition (ids : List Nat) (a : Partition p ids) : Partition q (ids.map c.O) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (h.charts _ (a.bounds _ hj)).valid
  · intro y
    by_cases hy : y < q.n
    · obtain ⟨x,hx,rfl⟩ := h.onto _ hy
      rw [List.countP_map]
      have eq := List.countP_congr (l := ids) (p := active q (c.F x) ∘ c.O)
        (q := active p x) (fun i hi => by
          change active q (c.F x) (c.O i) = true ↔ active p x i = true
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
    (nd : ids.Nodup) : (ids.map c.O).Nodup := by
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
theorem push {ids : List Nat} {e : Nat} (member : ids ∈ fullSolutions p)
    (he : assembled p ids = some e) (cp : PositiveSearch.clean p = true)
    (cq : PositiveSearch.clean q = true) (layout : Layout q) :
    ∃ out ∈ fullSolutions q, ∃ f, assembled q out = some f ∧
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
    have vb : q.options[c.O i]? = some (side q (c.O i)) := by simp [side,chart.valid]
    have src := PositiveSearch.installed_lane cp he hi hx va bit
    have inOut : c.O i ∈ out := perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have dst := PositiveSearch.installed_lane cq hf inOut (h.state _ hx).1 vb (hit.trans bit)
    rw [src,dst,chart.lane _ hx bit]
  have vq := h.valid_push e f (by simpa only [Census.valid,he] using valid) image
  refine ⟨out,List.mem_filter.mpr ⟨chosen,?_⟩,f,hf,image⟩
  simpa [Census.valid,hf] using vq

end Compatible

def maps (p : Problem) : List (List Nat) :=
  ((fullSolutions p).filterMap (assembled p)).map (fun e => (List.range p.n).map (slot e))

def pull (p : Problem) (c : Code) (e : Nat) : List Nat :=
  (List.range p.n).map fun x => slot c.inverseStates (slot e (c.F x))

def Code.swap (c : Code) : Code :=
  ⟨c.inverseStates,c.states,c.inverseOptions,c.options⟩

/-- Membership equality for the actual lane maps. Selectors can list the
same endpoints in different orders when the rows are reindexed. -/
theorem map_set {p q : Problem} {c : Code} (h : Compatible p q c)
    (k : Compatible q p c.swap) (cp : PositiveSearch.clean p = true)
    (cq : PositiveSearch.clean q = true) (lp : Layout p) (lq : Layout q)
    (z : List Nat) :
    z ∈ maps p ↔ z ∈ ((fullSolutions q).filterMap (assembled q)).map (pull p c) := by
  constructor
  · intro mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ids,hi,ass⟩ := List.mem_filterMap.mp he
    obtain ⟨out,ho,f,hf,image⟩ := h.push hi ass cp cq lq
    refine List.mem_map.mpr ⟨f,List.mem_filterMap.mpr ⟨out,ho,hf⟩,?_⟩
    have valid := (List.mem_filter.mp hi).2
    have ve : validEnd p e = true := by simpa only [Census.valid,ass] using valid
    apply List.map_congr_left
    intro x hx
    have small := List.all_eq_true.mp ve x hx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at small
    rw [image x (List.mem_range.mp hx),(h.state _ small.1.1.1.1.1).2]
  · intro mem
    obtain ⟨f,memberF,eqF⟩ := List.mem_map.mp mem
    subst z
    obtain ⟨out,ho,hf⟩ := List.mem_filterMap.mp memberF
    obtain ⟨ids,hi,e,ass,image⟩ := k.push ho hf cq cp lp
    refine List.mem_map.mpr ⟨e,List.mem_filterMap.mpr ⟨ids,hi,ass⟩,?_⟩
    apply List.map_congr_left
    intro x hx
    obtain ⟨bound,back⟩ := h.state x (List.mem_range.mp hx)
    have hi := image (c.F x) bound
    change slot e (slot c.inverseStates (c.F x)) = _ at hi
    simpa only [back] using hi

#print axioms map_set

#print axioms Compatible.push
end Census.EndpointTransport
