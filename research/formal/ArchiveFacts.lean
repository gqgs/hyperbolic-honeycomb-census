import ArchiveCore
namespace Census.Archive

structure Facts (edges : List Nat) (bad : Nat) (xs : List Nat) (lo hi n k : Nat) : Prop where
  ordered : xs.Pairwise (· < ·)
  bounds : ∀ a ∈ xs, lo ≤ a ∧ a ≤ hi
  covered : ∀ a ∈ xs, complete edges a = true
  size : xs.length = n
  parity : chiralCount bad xs = k

theorem blockFacts {edges bad xs lo hi n k}
    (s : increasing xs = true)
    (b : xs.all (fun a => decide (lo ≤ a ∧ a ≤ hi)) = true)
    (e : xs.all (complete edges) = true)
    (z : xs.length = n) (c : chiralCount bad xs = k) :
    Facts edges bad xs lo hi n k :=
  ⟨increasing_chain _ s,fun a ha => of_decide_eq_true ((List.all_eq_true.mp b) a ha),
   List.all_eq_true.mp e,z,c⟩

theorem Facts.join {edges bad as bs l m n r na nb ka kb}
    (a : Facts edges bad as l m na ka) (b : Facts edges bad bs n r nb kb)
    (lt : m < n) (ll : l ≤ n) (rr : m ≤ r) :
    Facts edges bad (as ++ bs) l r (na+nb) (ka+kb) := by
  constructor
  · exact List.pairwise_append.mpr ⟨a.ordered,b.ordered,fun x hx y hy =>
      Nat.lt_of_le_of_lt (a.bounds _ hx).2 (Nat.lt_of_lt_of_le lt (b.bounds _ hy).1)⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ⟨(a.bounds _ h).1,Nat.le_trans (a.bounds _ h).2 rr⟩
    · exact ⟨Nat.le_trans ll (b.bounds _ h).1,(b.bounds _ h).2⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (a.covered x) (b.covered x)
  · simp [a.size,b.size]
  · change (as ++ bs).countP _ = ka+kb
    rw [List.countP_append]
    change chiralCount bad as + chiralCount bad bs = ka + kb
    rw [a.parity,b.parity]

#print axioms Facts.join
end Census.Archive
