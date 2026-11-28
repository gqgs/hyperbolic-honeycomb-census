import FiberComplement
import BitRupAbsolute

namespace Census.MixedPropagation
open TrivialMask BitRup FiberComplement

/-- A short conditional propagation can discard false literals when passing to
the next cut. The final short propagation may instead point at an earlier
satisfied clause, whose falsity produces a conflict. -/
def advance (row : Nat → Nat) (lim dead : Nat) : List Nat → Nat → Bool
  | [], target => below target dead
  | h::hs, target =>
    let r := h / 2048
    let u := h % 2048
    decide (r<lim) && below (row r) (dead ||| 2^u) &&
      advance row lim (dead ||| 2^(flip u)) hs target

theorem advance_sound (a : Nat → Bool) (row : Nat → Nat) (lim : Nat)
    (prior : ∀ r<lim,Sat a (row r)) (dead : Nat) (no : ¬Sat a dead)
    (hs : List Nat) (target : Nat) (ok : advance row lim dead hs target=true) : ¬Sat a target := by
  induction hs generalizing dead with
  | nil =>
    intro h
    obtain ⟨k,inside,lit⟩ := h
    exact no ⟨k,(below_iff target dead).mp ok k inside,lit⟩
  | cons u rest ih =>
    obtain ⟨left,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨bound,subset⟩ := Bool.and_eq_true_iff.mp left
    apply ih _ (add_dead no (prior _ (of_decide_eq_true bound)) ?_) tail
    simpa only [Nat.or_comm] using subset

structure Chunk where
  owner : Nat
  before : Nat
  units : List Nat
  finish : Nat

def valid (row : Nat → Nat) (atChunk : Nat → Chunk) (size j : Nat) :=
  let c := atChunk j
  if c.finish=0 then
    decide (j+1<size ∧ (atChunk (j+1)).owner = c.owner) &&
      advance row c.owner c.before c.units (atChunk (j+1)).before
  else
    decide (c.finish-1<c.owner) && advance row c.owner c.before c.units (row (c.finish-1))

def entry (row : Nat → Nat) (atChunk : Nat → Chunk) (size i j : Nat) :=
  decide (j<size ∧ (atChunk j).owner=i ∧ (atChunk j).before=row i)

theorem learned (a : Nat → Bool) (row : Nat → Nat) (atChunk : Nat → Chunk) (size i j : Nat)
    (prior : ∀ r<i,Sat a (row r)) (start : entry row atChunk size i j=true)
    (ok : ∀ k<size,valid row atChunk size k=true) : Sat a (row i) := by
  obtain ⟨lt,owner,eq⟩ := of_decide_eq_true start
  have stop (n : Nat) : ∀ k, size-k=n → k<size → (atChunk k).owner=i →
      ¬Sat a (atChunk k).before → False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hn hk own absent
      have good := ok k hk
      by_cases finish : (atChunk k).finish=0
      · simp only [valid,if_pos finish] at good
        obtain ⟨limits,test⟩ := Bool.and_eq_true_iff.mp good
        obtain ⟨small,same⟩ := of_decide_eq_true limits
        apply ih (size-(k+1)) (by omega) (k+1) rfl small (same.trans own)
        apply advance_sound a row _ (own.symm ▸ prior) _ absent _ _ test
      · simp only [valid,if_neg finish] at good
        obtain ⟨small,test⟩ := Bool.and_eq_true_iff.mp good
        have bad := advance_sound a row _ (own.symm ▸ prior) _ absent _ _ test
        exact bad (prior _ (by simpa only [own] using of_decide_eq_true small))
  exact Classical.byContradiction (fun no => stop _ j rfl lt owner (eq ▸ no))

#print axioms learned
end Census.MixedPropagation
