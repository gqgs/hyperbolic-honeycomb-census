import TrivialMaskLeaf
import ArchiveCore

/-! A rooted local observation uses only ranks one, two and three. At a
chosen root each probe crosses rank zero exactly once. The sorted minimum
over the locally indistinguishable roots is an unrooted invariant. -/
namespace Census.ArchiveEdge
abbrev LocalWord := List (Fin 3)
def posStep (p : Problem) (r : Fin 3) (x : Nat) : Nat :=
  slot (match r.val with | 0 => p.s₁ | 1 => p.s₂ | _ => p.s₃) x
def reach (p : Problem) (x : Nat) (w : LocalWord) : Nat :=
  w.foldl (fun u r => posStep p r u) x
def pack (base : Nat) (xs : List Nat) := xs.foldl (fun h x => base*h+x) 0
def observe (p : Problem) (tests : List LocalWord) (x : Nat) :=
  pack 8 (tests.map fun w => slot p.tags (reach p x w) % 7)

structure Frame where
  tests : List LocalWord
  keys : List Nat
  labels : Nat
  roots : List Nat
  paths : List LocalWord
  starts : List (List Nat)

def Frame.valid (F : Frame) (p : Problem) : Prop :=
  (∀ x < p.n, slot F.labels x = F.keys.idxOf (observe p F.tests x)) ∧
  F.roots = (List.range p.n).filter (fun x => slot F.labels x == slot F.labels 0) ∧
  F.starts = F.roots.map (fun x => F.paths.map (reach p x))

def edgeScore (labels e : Nat) (sites : List Nat) :=
  pack 128 (sites.map fun x => slot labels (slot e x))

def decoded (p : Problem) (m : Nat) : Nat :=
  ((TrivialMask.trace m p.rows []).bind (assembled p)).getD 0

structure Entry where
  pos : Nat
  mask : Nat
  word : Nat
  key : Nat
deriving Inhabited

def accepts (p : Problem) (F : Frame) (pool : List (List Nat)) (X : Entry) : Bool :=
  let scores := F.starts.map (edgeScore F.labels X.word)
  ((pool[X.pos/40]?.bind fun block => block[X.pos%40]?) == some X.mask) && (decoded p X.mask == X.word) &&
    scores.contains X.key && scores.all (fun k => decide (X.key ≤ k))

theorem accept_sound {p F pool X} (ok : accepts p F pool X = true) :
    X.mask ∈ pool.flatten ∧ X.key ∈ F.starts.map (edgeScore F.labels (decoded p X.mask)) ∧
    ∀ k ∈ F.starts.map (edgeScore F.labels (decoded p X.mask)), X.key ≤ k := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,List.all_eq_true,
    decide_eq_true_eq] at ok
  rw [ok.1.1.2]
  refine ⟨?_,ok.1.2,ok.2⟩
  obtain ⟨b,get,hit⟩ := Option.bind_eq_some_iff.mp ok.1.1.1
  exact List.mem_flatten.mpr ⟨b,List.mem_of_getElem? get,List.mem_of_getElem? hit⟩
end Census.ArchiveEdge
