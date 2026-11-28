import ArchiveEdgeCheck
namespace Census.ArchiveEdge
structure Span (p : Problem) (F : Frame) (pool : List (List Nat))
    (xs : List Entry) (lo hi n : Nat) : Prop where
  checked : xs.all (accepts p F pool)=true
  ordered : (xs.map Entry.key).Pairwise (· < ·)
  bound : ∀ x∈xs, lo≤x.key ∧ x.key≤hi
  size : xs.length=n

theorem span_block {p F pool xs lo hi n}
    (a : xs.all (accepts p F pool)=true) (o : Archive.increasing (xs.map Entry.key)=true)
    (b : xs.all (fun x => decide (lo≤x.key ∧ x.key≤hi))=true) (z : xs.length=n) :
    Span p F pool xs lo hi n :=
  ⟨a,Archive.increasing_chain _ o,fun x h => of_decide_eq_true (List.all_eq_true.mp b x h),z⟩

theorem Span.join {p F pool xs ys lo lhi rlo hi n m}
    (a : Span p F pool xs lo lhi n) (b : Span p F pool ys rlo hi m)
    (gap : lhi<rlo) (ll : lo≤rlo) (rr : lhi≤hi) : Span p F pool (xs++ys) lo hi (n+m) := by
  constructor
  · simp [a.checked,b.checked]
  · rw [List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨a.ordered,b.ordered,?_⟩
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact Nat.lt_of_le_of_lt (a.bound x hx).2 (Nat.lt_of_lt_of_le gap (b.bound y hy).1)
  · intro x h
    exact (List.mem_append.mp h).elim
      (fun hx => ⟨(a.bound x hx).1,Nat.le_trans (a.bound x hx).2 rr⟩)
      (fun hx => ⟨Nat.le_trans ll (b.bound x hx).1,(b.bound x hx).2⟩)
  · simp [a.size,b.size]
end Census.ArchiveEdge
