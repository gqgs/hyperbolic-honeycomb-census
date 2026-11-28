import TrivialMaskTables
import P14RootZero

namespace Census.P14DirectSlices
open TrivialMask
attribute [local irreducible] count fullSolutions

def first : List Nat := [1,2,3]
def second : List Nat := [408,409,410,411,412,413]
def seed (i j : Nat) : Nat := 2^j ||| 2^i
def cell (i j : Nat) := count p1_4 (seed i j)

def proposed : Nat → Nat → Nat
  | 1,409 => 292 | 1,410 => 1128 | 1,411 => 16096 | 1,412 => 292 | 1,413 => 3348
  | 2,410 => 4016 | 2,411 => 496 | 2,413 => 16
  | 3,409 => 4 | 3,410 => 376 | 3,411 => 2724 | 3,412 => 4 | 3,413 => 368
  | _,_ => 0

theorem split_child (i : Nat) : count p1_4 (2^i) = (second.map (cell i)).sum :=
  split_count p1_4 good_p1_4 (2^i) second
    (List.mem_of_getElem? (show p1_4.rows[29]?=some second from by decide +kernel))

def chart (i : Nat) := count p1_4 (2^i)

private theorem assemble (g : Nat → Nat → Nat) (n a b c : Nat)
    (h : n=a+b+c) (ha : a=(second.map (g 1)).sum)
    (hb : b=(second.map (g 2)).sum) (hc : c=(second.map (g 3)).sum) :
    n=(first.map (fun i => (second.map (g i)).sum)).sum := by
  simp only [first,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [←ha,←hb,←hc]
  omega

theorem original : (fullSolutions p1_4).length =
    (first.map (fun i => (second.map (cell i)).sum)).sum :=
  assemble cell ((fullSolutions p1_4).length) (count p1_4 2) (count p1_4 4) (count p1_4 8)
    P14RootZero.root_decomposition (split_child 1) (split_child 2) (split_child 3)

private theorem sum_mono (xs : List Nat) (f g : Nat → Nat) (h : ∀ x∈xs, f x≤g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Each obligation is an original selector count with only two compulsory-row
choices. Together their 18 upper bounds certify the unrestricted upper. -/
theorem upper_of_children (h : ∀ i∈first, ∀ j∈second, cell i j≤proposed i j) :
    (fullSolutions p1_4).length ≤ 29160 := by
  apply Nat.le_trans (Nat.le_of_eq original)
  calc _ ≤ (first.map (fun i => (second.map (proposed i)).sum)).sum :=
         sum_mono first _ _ (fun i hi => sum_mono second _ _ (h i hi))
       _ = 29160 := by decide +kernel

#print axioms original
#print axioms upper_of_children
end Census.P14DirectSlices
