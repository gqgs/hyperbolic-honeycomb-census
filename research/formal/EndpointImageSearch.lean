import EndpointTransport

/-! Recover the original order of every selection after an endpoint-set
transport. The candidate masks may only prune when each transported map
has a certified incompatible lane for any omitted chart. -/
namespace Census.EndpointImageSearch
open EndpointPartition EndpointTransport

structure Entry where
  word : Nat
  mask : Nat

def signature (p : Problem) (word : Nat) := (List.range p.n).map (slot word)

def allowed (p : Problem) (anchors : Nat) (entry : Entry) : Bool :=
  (List.range p.options.size).all fun i =>
    let x := slot anchors i
    entry.mask.testBit i ||
      (decide (x < p.n) && active p x i && (slot (side p i).value x != slot entry.word x))

private def Covers (p : Problem) (rs : List (List Nat)) (ids masks : List Nat) : Prop :=
  ∀ out ∈ selections rs ids, valid p out = true →
    ∃ m ∈ masks, ∀ i ∈ out, m.testBit i = true

def replay (p : Problem) : List (List Nat) → List Nat → List Nat → List (List Nat)
  | [], _, [] => []
  | [], ids, _::_ => if valid p ids then [ids] else []
  | _::_, _, [] => []
  | r::rs, ids, m::ms =>
    if r.any (fun i => ids.contains i) then replay p rs ids (m::ms)
    else r.flatMap fun i => replay p rs (i::ids) ((m::ms).filter (fun mask => mask.testBit i))

private theorem replay_eq (p : Problem) (rs : List (List Nat)) (ids masks : List Nat)
    (all : Covers p rs ids masks) : replay p rs ids masks = (selections rs ids).filter (valid p) := by
  have empty {rows selected} (none : Covers p rows selected []) :
      (selections rows selected).filter (valid p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro out hm good
    obtain ⟨_,impossible,_⟩ := none out hm good
    contradiction
  induction rs generalizing ids masks with
  | nil =>
    cases masks with
    | nil => exact (empty all).symm
    | cons m ms =>
      cases hv : valid p ids <;> simp [replay,selections,List.filter,hv]
  | cons r rs ih =>
    cases masks with
    | nil => exact (empty all).symm
    | cons m ms =>
      by_cases hit : r.any (fun i => ids.contains i) = true
      · simp only [replay,selections,if_pos hit]
        apply ih
        simpa only [Covers,selections,if_pos hit] using all
      · simp only [replay,selections,if_neg hit,List.filter_flatMap]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i hi
        apply ih
        intro out ho good
        have mem : out ∈ selections (r::rs) ids := by
          rw [selections,if_neg hit]
          exact List.mem_flatMap.mpr ⟨i,hi,ho⟩
        obtain ⟨mask,hm,chosen⟩ := all out mem good
        refine ⟨mask,List.mem_filter.mpr ⟨hm,?_⟩,chosen⟩
        exact chosen i (PositiveSearch.contains_prefix ho i (by simp))

theorem ordered (p : Problem) (clean : PositiveSearch.clean p = true)
    (entries : List Entry) (anchors : Nat)
    (checked : entries.all (allowed p anchors) = true)
    (known : ∀ z ∈ maps p, z ∈ entries.map (fun a => signature p a.word)) :
    replay p p.rows [] (entries.map Entry.mask) = fullSolutions p := by
  apply replay_eq
  intro out sel hv
  have ho : out ∈ fullSolutions p := List.mem_filter.mpr ⟨sel,hv⟩
  cases he : assembled p out with
  | none => simp [valid,he] at hv
  | some e =>
    have hm : signature p e ∈ maps p := List.mem_map.mpr
      ⟨e,List.mem_filterMap.mpr ⟨out,ho,he⟩,rfl⟩
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (known _ hm)
    refine ⟨a.mask,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
    intro i hi
    have bi := (of_assembly p out e he).bounds i hi
    have test := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) i (List.mem_range.mpr bi)
    cases bit : a.mask.testBit i
    · simp only [bit,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at test
      obtain ⟨⟨small,act⟩,ne⟩ := test
      have val : p.options[i]? = some (side p i) := by simp [side,bi]
      have lane := PositiveSearch.installed_lane clean he hi small val act
      have lanes := List.map_eq_map_iff.mp eq _ (List.mem_range.mpr small)
      exact False.elim (ne (lane.symm.trans lanes.symm))
    · rfl

#print axioms ordered
end Census.EndpointImageSearch
