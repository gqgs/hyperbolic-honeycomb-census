import Std
namespace Census.ArchiveAnchorArithmetic

def modulus : Nat := 18446744073709551616
def limb (w i : Nat) := (w >>> (64*i)) % modulus
def atField (word k i j : Nat) := (word >>> (11*(i*k+j))) % 2048
def next (word k i j : Nat) := atField word k i j % 8
def horner (b seed : Nat) (xs : List Nat) := xs.foldl (fun h v => (h*b+v)%modulus) seed
def first (word k i : Nat) :=
  horner 65599 0 ((List.range k).map (fun j => atField word k i j / 8))
def step (word k b : Nat) (prev : Nat → Nat) (i : Nat) :=
  horner b (prev i) ((List.range k).map (fun j => prev (next word k i j)))
def fourth (word k : Nat) :=
  step word k 1099511628211 (step word k 16777619 (step word k 1000003 (first word k)))

structure Row where
  fields : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  key : Nat
deriving Inhabited

def valid (d k : Nat) (r : Row) : Bool :=
  ((List.range d).all fun i =>
    (List.range k).all (fun j => decide (next r.fields k i j < d)) &&
    (limb r.h1 i == first r.fields k i) &&
    (limb r.h2 i == step r.fields k 1000003 (limb r.h1) i) &&
    (limb r.h3 i == step r.fields k 16777619 (limb r.h2) i) &&
    (limb r.h4 i == step r.fields k 1099511628211 (limb r.h3) i) &&
    decide (r.key ≤ limb r.h4 i)) &&
  (List.range d).any (fun i => limb r.h4 i == r.key)

private theorem step_congr {word k b d i} {f g : Nat → Nat}
    (hi : i<d) (h : ∀ n<d, f n=g n) (inside : ∀ j<k, next word k i j < d) :
    step word k b f i=step word k b g i := by
  unfold step
  rw [h _ hi]
  apply congrArg (horner _ _)
  apply List.map_congr_left
  intro j jmem
  exact h _ (inside _ (List.mem_range.mp jmem))

/-- The supplied four packed arrays are hints. The reported key is the
least of the mathematical fourth iterates on all allowed roots. -/
theorem minimum_sound {d k r} (ok : valid d k r = true) :
    (∃ i<d, fourth r.fields k i=r.key) ∧ ∀ i<d, r.key ≤ fourth r.fields k i := by
  obtain ⟨every,any⟩ := Bool.and_eq_true_iff.mp ok
  have each (i) (hi : i<d) := List.all_eq_true.mp every i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at each
  have one (i) (h : i<d) := (each i h).1.1.1.1.2
  have two (i) (h : i<d) := ((each i h).1.1.1.2).trans
    (step_congr h one (each i h).1.1.1.1.1)
  have three (i) (h : i<d) := ((each i h).1.1.2).trans
    (step_congr h two (each i h).1.1.1.1.1)
  have four (i) (h : i<d) : limb r.h4 i=fourth r.fields k i := ((each i h).1.2).trans
    (step_congr h three (each i h).1.1.1.1.1)
  obtain ⟨i,hi,eq⟩ := List.any_eq_true.mp any
  exact ⟨⟨i,List.mem_range.mp hi,(four i (List.mem_range.mp hi)).symm.trans (beq_iff_eq.mp eq)⟩,
    fun i h => (four i h) ▸ (each i h).2⟩

#print axioms minimum_sound
end Census.ArchiveAnchorArithmetic
