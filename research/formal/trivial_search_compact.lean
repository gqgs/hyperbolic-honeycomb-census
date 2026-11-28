import trivial_search_rules
import BitRupSparse

/-! Soundness of option-only RUP antecedents under a real selector assignment.
One hint checks its actual sparse integer clause. Literal 2*i is negative;
literal 2*i+1 is positive. Additional literals can only weaken the clause. -/
namespace Census.TrivialCompact
open TrivialMask EndpointPartition PositiveSearch TrivialChain BitRup.Sparse

def negatives (raw : List Nat) : List Nat :=
  (raw.filter (fun l => l%2==0)).map (fun l => l/2)

def overlap (p : Problem) (i j : Nat) := decide (i≠j) &&
  ((p.options[i]?.getD default).domain &&& (p.options[j]?.getD default).domain != 0)

private theorem overlap_excludes {p : Problem} {ids : List Nat} (sol : ids ∈ fullSolutions p)
    {i j : Nat} (hi : i∈ids) (hj : j∈ids) (wrong : overlap p i j=true) : False := by
  have validIds := (List.mem_filter.mp sol).2
  cases he : assembled p ids with
  | none => simp [valid,he] at validIds
  | some e =>
    obtain ⟨ne,nz⟩ := (by simpa [overlap] using wrong :
      i≠j ∧ (p.options[i]?.getD default).domain &&& (p.options[j]?.getD default).domain ≠ 0)
    obtain ⟨x,has⟩ := Nat.exists_testBit_of_ne_zero nz
    have both := Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using has)
    let r := ids.filter (active p x)
    have ai : i∈r := List.mem_filter.mpr ⟨hi,both.1⟩
    have aj : j∈r := List.mem_filter.mpr ⟨hj,both.2⟩
    have l : r.length≤1 := by
      change (ids.filter (active p x)).length ≤ 1
      rw [← List.countP_eq_length_filter,(of_assembly p ids e he).count]
      by_cases h : x<p.n <;> simp [h]
    cases hr : r with
    | nil => simp [hr] at ai
    | cons a t =>
      cases ht : t with
      | nil => exact ne ((List.mem_singleton.mp (by simpa [hr,ht] using ai : i ∈ [a])).trans
          (List.mem_singleton.mp (by simpa [hr,ht] using aj : j ∈ [a])).symm)
      | cons b ts => simp [hr,ht] at l

def inferRoute (p : Problem) (options : List Nat) (x : Nat) : Nat → Option (List Nat × Nat)
  | 0 => some ([],x)
  | k+1 => do
    let i ← options.find? (active p x)
    let y ← prediction p i x
    let (tail,z) ← inferRoute p options (slot p.s₁ y) k
    return (i::tail,z)

inductive Hint where
  | row (j : Nat)
  | clash
  | polygon (start : Nat)
  | blocker (id : Nat)
deriving Inhabited

def blockOK (bans : Nat → Nat) (limit : Nat) (raw : List Nat) (id : Nat) :=
  decide (id < limit) && below (bans id) (mask (negatives raw))

def hornOK (p : Problem) (index : Index) (raw : List Nat) (start : Nat) : Bool :=
  let ns := negatives raw
  match inferRoute p ns start (slot p.orders start-1) with
  | none => false
  | some (r,z) => verified p (mask ns) ⟨start,r,z⟩ &&
    match index z start with
    | none => true
    | some i => raw.contains (2*i+1) || ns.any (overlap p i)

def check (p : Problem) (index : Index) (bans : Nat → Nat) (limit : Nat) (raw : List Nat) : Hint → Bool
  | .row j => (p.rows[j]?).any (fun r => r.all (fun i => raw.contains (2*i+1)))
  | .clash => match negatives raw with
    | [i,j] => overlap p i j
    | _ => false
  | .polygon x => hornOK p index raw x
  | .blocker id => blockOK bans limit raw id

def Outside (bans : Nat → Nat) (limit : Nat) (ids : List Nat) :=
  ∀ b < limit, ¬ below (bans b) (mask ids) = true

private theorem carryNeg {ids raw : List Nat}
    (no : ¬ Satisfies (mask ids).testBit raw) {i : Nat} (hi : i∈negatives raw) : i ∈ ids := by
  obtain ⟨l,inRaw,rfl⟩ := List.mem_map.mp hi
  obtain ⟨mem,even⟩ := List.mem_filter.mp inRaw
  have eq : l%2=0 := beq_iff_eq.mp even
  by_cases h : l/2∈ids
  · exact h
  · exact False.elim (no ⟨l,mem,by simp [BitRup.Lit,bit_mask,h,eq]⟩)

private theorem emitPos {ids raw : List Nat} {i : Nat} (hit : i∈ids)
    (mem : 2*i+1∈raw) : Satisfies (mask ids).testBit raw := by
  exact ⟨2*i+1,mem,by
    have a : (2*i+1)/2=i := by omega
    have b : (2*i+1)%2=1 := by omega
    simp [BitRup.Lit,a,b,hit]⟩

private theorem subNeg {p : Problem} {ids raw : List Nat}
    (sol : ids∈fullSolutions p) (no : ¬ Satisfies (mask ids).testBit raw) :
    Subproblem p (mask (negatives raw)) ids :=
  ⟨sol,(below_iff _ _).mpr (fun j bit => by
    have mem : j∈negatives raw := by simpa using bit
    simpa using carryNeg no mem)⟩

theorem clause_sound (p : Problem) (hc : clean p=true) (good : Good p) (index : Index)
    (rep : Represents p index) (bans : Nat → Nat) (limit : Nat) (ids : List Nat)
    (sol : ids∈fullSolutions p) (outside : Outside bans limit ids) (raw : List Nat)
    (hint : Hint) (ok : check p index bans limit raw hint=true) :
    Satisfies (mask ids).testBit raw := by
  classical
  apply Classical.byContradiction
  intro no
  have sub := subNeg sol no
  cases hint with
  | row j =>
    cases hr : p.rows[j]? with
    | none => simp [check,hr] at ok
    | some r =>
      have hrm := List.mem_of_getElem? hr
      obtain ⟨i,eq⟩ := one_hit good sol hrm
      have hi : i ∈ r.filter (mask ids).testBit := by simp [eq]
      have ⟨mem,bt⟩ := List.mem_filter.mp hi
      have chk : r.all (fun t => raw.contains (2*t+1))=true := by simpa [check,hr] using ok
      exact no (emitPos (by simpa using bt) (by simpa using List.all_eq_true.mp chk i mem))
  | clash =>
    cases h : negatives raw with
    | nil => simp [check,h] at ok
    | cons a r =>
      cases h2 : r with
      | nil => simp [check,h,h2] at ok
      | cons b t =>
        cases h3 : t with
        | nil =>
          exact overlap_excludes sol (carryNeg no (by simp [h,h2,h3])) (carryNeg no (by simp [h,h2,h3]))
            (by simpa [check,h,h2,h3] using ok : overlap p a b=true)
        | cons c cs => simp [check,h,h2,h3] at ok
  | blocker i =>
    obtain ⟨h,le⟩ := (by simpa [check,blockOK] using ok :
      i<limit ∧ below (bans i) (mask (negatives raw))=true)
    exact outside i h ((below_iff _ _).mpr (fun j bj =>
      (below_iff _ _).mp sub.2 j ((below_iff _ _).mp le j bj)))
  | polygon x =>
    change hornOK p index raw x = true at ok
    unfold hornOK at ok
    dsimp only at ok
    split at ok
    · contradiction
    next pair route z hit =>
      obtain ⟨validRoute,head⟩ := Bool.and_eq_true_iff.mp ok
      let w : Witness := ⟨x,route,z⟩
      change verified p (mask (negatives raw)) w=true at validRoute
      cases he : index z x with
      | none => exact reject hc index rep w validRoute he ids sub
      | some i =>
        have inc := force hc index rep w validRoute he ids sub
        have actual := (below_iff _ _).mp inc i (by simp [Nat.testBit_two_pow_self])
        have mem : i∈ids := by simpa using actual
        have h : raw.contains (2*i+1)=true ∨ (negatives raw).any (overlap p i)=true := by
          simpa [he] using head
        rcases h with yes | killed
        · exact no (emitPos mem (by simpa using yes))
        · obtain ⟨j,hj,clash⟩ := List.any_eq_true.mp killed
          exact overlap_excludes sol mem (carryNeg no hj) clash

#print axioms clause_sound
end Census.TrivialCompact
