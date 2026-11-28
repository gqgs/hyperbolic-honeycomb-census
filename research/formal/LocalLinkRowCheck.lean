import LocalLinkRowData

namespace Census.LocalLinkTables
def location (c : Case) (x : Flag) (i : Rank) : Links.V := (vertices c)[corners c x i]!
def faceCorner (f : Links.Face) (k : Rank) : Nat := if k=0 then f.i else if k=1 then f.j else f.k
def swap01 (i : Rank) : Rank := if i=0 then 1 else if i=1 then 0 else 2
def swap12 (i : Rank) : Rank := if i=0 then 0 else if i=1 then 2 else 1
def rawGram (t : Fin 7) (i j : Rank) : Int :=
  let row := (#[(54,54,63),(54,54,72),(54,63,54),(54,72,54),(63,54,54),(72,54,54),(72,72,72)] : Array Links.V)[t.val]!
  if i=j then 81 else if i.val+j.val=1 then row.1 else if i.val+j.val=2 then row.2.1 else row.2.2
def RowLaw (c : Case) (x : Flag) :=
  faceNum c x < (faces c).length ∧
  (∀ i : Rank, corners c x i = faceCorner ((faces c)[faceNum c x]!) (facePerm c x i)) ∧
  (∀ k : Rank, ∃ i : Rank, facePerm c x i = k) ∧
  (∀ i j : Rank, i ≠ j → location c x i ≠ location c x j) ∧
  (∀ i : Rank, corners c (step c 0 x) i = corners c x (swap01 i)) ∧
  (∀ i : Rank, corners c (step c 1 x) i = corners c x (swap12 i)) ∧
  corners c (step c 2 x) 0 = corners c x 0 ∧ corners c (step c 2 x) 1 = corners c x 1 ∧
  location c (step c 2 x) 2 ≠ location c x 2 ∧
  (∀ i j : Rank, Links.dot (location c x i) (location c x j) = rawGram (tag c x) i j)
instance (c : Case) (x : Flag) : Decidable (RowLaw c x) := by unfold RowLaw; infer_instance

def rowTest (c : Case) (x : Nat) := decide (RowLaw c (Fin.ofNat 336 x))

def block (f : Nat → Bool) (s n : Nat) := (List.range' s n).all f
theorem block_join {f s a b} (left : block f s a=true) (right : block f (s+a) b=true) :
    block f s (a+b)=true := by
  simpa only [block, ←List.range'_append_1,List.all_append,Bool.and_eq_true] using And.intro left right
theorem block_at {f s n} (h : block f s n=true) (x : Nat) (lo : s≤x) (hi : x<s+n) : f x=true := by
  apply List.all_eq_true.mp h x
  exact List.mem_range'_1.mpr ⟨lo,hi⟩
end Census.LocalLinkTables
