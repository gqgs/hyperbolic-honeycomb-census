import trivial_search_forest_shape
import trivial_search_tree
import TrivialMaskTables

/-! A leaf-count-indexed quantitative tree for actual selector rows. Every nontrivial
hypothesis is a signed clause on chart options. No checker or candidate count is assumed. -/
namespace Census.TrivialForest
open TrivialMask TrivialRectangle BitRup.Sparse

structure Schema (p : Problem) (K : Nat) where
  row : Fin K → List Nat
  real : ∀ j, row j ∈ p.rows
  covers : ∀ r ∈ p.rows, ∃ j, row j=r
  nonempty : ∀ j, 0 < (row j).length


def selected (c : Nat) : List Nat → List Nat
  | [] => []
  | i::ds => if c%2=1 then i::selected (c/2) ds else selected (c/2) ds

theorem selected_subset (c : Nat) (D : List Nat) : selected c D ⊆ D := by
  induction D generalizing c with
  | nil => simp [selected]
  | cons i D ih =>
    intro j h
    simp only [selected] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | mem
      · simp
      · exact List.mem_cons_of_mem _ (ih _ mem)
    · exact List.mem_cons_of_mem _ (ih _ h)

structure Fact where
  id : Nat
  support : List Nat
  chart : Nat
  positive : Bool

def Fact.row (f : Fact) := f.support.map (2*·) ++ [2*f.chart + f.positive.toNat]
def Fact.Valid (p : Problem) (f : Fact) :=
  ∀ ids ∈ fullSolutions p, Satisfies (mask ids).testBit f.row

theorem Fact.conclusion {p f} (h : Fact.Valid p f) {ids} (sol : ids ∈ fullSolutions p)
    (ante : f.support ⊆ ids) : (mask ids).testBit f.chart = f.positive := by
  obtain ⟨lit,mem,ok⟩ := h ids sol
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    have on : (mask ids).testBit j = true := by simpa using ante hj
    have md : (2*j)%2=0 := by omega
    have dv : (2*j)/2=j := by omega
    simp [BitRup.Lit,md,dv,on] at ok
  · have eq := List.mem_singleton.mp m
    cases hp : f.positive
    · simpa [BitRup.Lit,eq,hp,Nat.mul_comm] using ok
    · have md : (2*f.chart+1)%2=1 := by omega
      have dv : (2*f.chart+1)/2=f.chart := by omega
      simpa [BitRup.Lit,eq,hp,md,dv] using ok

abbrev Data := Nat → Nat → Nat

/-- Six low bits choose an entry of a root row. The next 20 hold the one-based
global clause ID. Remaining bits specify negative premises in the current path. -/
def fact (w : Nat) (D : List Nat) (i : Nat) (pos : Bool) : Fact :=
  ⟨w/64%1048576-1, selected (w/67108864) D, i, pos⟩

def pick {p K} (s : Schema p K) (d : Data) (node : Nat) (j : Fin K) : Nat :=
  (s.row j).get ⟨d node j.val % 64 % (s.row j).length, Nat.mod_lt _ (s.nonempty j)⟩

def negFact (d : Data) (node : Nat) (orig D : List Nat) (i : Nat) :=
  fact (d node (orig.idxOf i)) D i false

mutual
def used {p K n} (s : Schema p K) (d : Data) (D : List Nat) : Shape K n → Fact → Prop
  | .leaf id, f => ∃ j, pick s d id j ∉ D ∧ f = fact (d id j.val) D (pick s d id j) true
  | .split id rk kids, f => arcUsed s d id (s.row rk) D (s.row rk) kids f
def arcUsed {p K n} (s : Schema p K) (d : Data) (id : Nat) (orig D r : List Nat) :
    Arcs K n → Fact → Prop
  | .nil, f => ∃ i∈r, f=negFact d id orig D i
  | .next k t tail, f => (∃ i∈r.take k, f=negFact d id orig D i) ∨
    match r.drop k with
    | [] => False
    | i::rs => used s d (i::D) t f ∨ arcUsed s d id orig D rs tail f
end

private theorem path_in {p : Problem} {D ids : List Nat} (hs : Subproblem p (mask D) ids) :
    D ⊆ ids := by
  intro i hi
  have h := (below_iff _ _).mp hs.2 i (by simpa using hi)
  simpa using h

private theorem leaf_bound {p K} (g : Good p) (s : Schema p K) (d : Data) (D : List Nat)
    (id : Nat) (H : ∀ f, used s d D (.leaf id) f → f.Valid p) : count p (mask D) ≤ 1 := by
  let choices := List.ofFn (pick s d id)
  apply cover_bound g _ [mask choices]
  intro ids hs
  apply List.mem_singleton.mpr
  apply exact_of_meets g _ hs.1
  · apply (below_iff _ _).mpr
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show i ∈ choices by simpa using hi)
    by_cases mem : pick s d id j ∈ D
    · simpa using path_in hs mem
    · exact Fact.conclusion (H _ ⟨j,mem,rfl⟩) hs.1
        (List.Subset.trans (selected_subset _ _) (path_in hs))
  · intro r hr
    obtain ⟨j,rfl⟩ := s.covers r hr
    exact ⟨pick s d id j,List.get_mem _ _,by simpa [choices] using
      (List.mem_ofFn.mpr ⟨j,rfl⟩ : pick s d id j ∈ List.ofFn (pick s d id))⟩

private theorem negative_zero {p : Problem} {D : List Nat} {i : Nat} {w : Nat}
    (valid : (fact w D i false).Valid p) : count p (2^i ||| mask D) = 0 := by
  apply zero_of
  intro ids hs
  have hs' : Subproblem p (mask (i::D)) ids := hs
  have path := path_in hs'
  have off := Fact.conclusion valid hs.1 (fun _ h =>
    path (List.mem_cons_of_mem _ ((selected_subset _ _) h)))
  have on : (mask ids).testBit i = true := by simpa using path (by simp : i∈i::D)
  change (mask ids).testBit i = false at off
  simp_all

private theorem zero_sum {p : Problem} {m : Nat} (r : List Nat)
    (h : ∀i ∈ r, count p (2^i ||| m)=0) : upperSum p m r=0 := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    change count p (2^i ||| m) + upperSum p m r=0
    rw [h i (by simp),ih (fun j hj => h j (by simp [hj]))]

private theorem sum_append {p : Problem} {m : Nat} (r t : List Nat) :
    upperSum p m (r++t)=upperSum p m r+upperSum p m t := by
  simp [upperSum,List.sum_append_nat]

mutual
theorem tree_bound {p K n} (g : Good p) (s : Schema p K) (d : Data) (D : List Nat)
    (t : Shape K n) : (∀ f, used s d D t f → f.Valid p) → count p (mask D) ≤ n :=
  match t with
  | .leaf id => fun H => leaf_bound g s d D id H
  | .split id rk kids => fun H =>
     Nat.le_trans (Nat.le_of_eq (split_count p g _ _ (s.real rk)))
      (arcs_bound g s d id (s.row rk) D (s.row rk) kids (fun f hf => H f hf))
termination_by structural t
theorem arcs_bound {p K n} (g : Good p) (s : Schema p K) (d : Data) (id : Nat)
    (orig D r : List Nat) (t : Arcs K n) :
    (∀ f, arcUsed s d id orig D r t f → f.Valid p) → upperSum p (mask D) r ≤ n :=
  match t with
  | .nil => fun H =>
    Nat.le_of_eq (zero_sum r (fun i hi => negative_zero (H _ ⟨i,hi,rfl⟩)))
  | @Arcs.next _ a b k child tail => fun H => by
    have prefix_zero : upperSum p (mask D) (r.take k)=0 :=
      zero_sum _ (fun i hi => negative_zero (H _ (Or.inl ⟨i,hi,rfl⟩)))
    have decom : upperSum p (mask D) r = upperSum p (mask D) (r.drop k) := by
      calc
        _ = upperSum p (mask D) (r.take k ++ r.drop k) := congrArg _ (List.take_append_drop k r).symm
        _ = _ := by rw [sum_append,prefix_zero,Nat.zero_add]
    rw [decom]
    cases eq : r.drop k with
    | nil => exact Nat.zero_le _
    | cons i rs =>
      apply addUpper (a:=a) (b:=b)
      · exact tree_bound g s d (i::D) child (fun f hf =>
          H f (Or.inr (by simpa [eq] using (Or.inl hf : used s d (i::D) child f ∨ _))))
      · exact arcs_bound g s d id orig D rs tail (fun f hf =>
          H f (Or.inr (by simpa [eq] using (Or.inr hf : _ ∨ arcUsed s d id orig D rs tail f))))
termination_by structural t
end

theorem root_bound {p K n} (g : Good p) (s : Schema p K) (d : Data) (t : Shape K n)
    (H : ∀ f, used s d [] t f → f.Valid p) : (fullSolutions p).length ≤ n := by
  have h := tree_bound g s d [] t H
  simpa [TrivialMask.mask,PositiveSearch.optionMask,TrivialMask.root] using h

#print axioms root_bound
end Census.TrivialForest
