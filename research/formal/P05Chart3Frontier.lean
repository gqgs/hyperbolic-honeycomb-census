import P05Chart3Bounds
namespace Census.P05Chart3.Frontier
open TrivialMask TrivialPositive TrivialPositiveP05N28354
attribute [local irreducible] fullSolutions
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

def first : List Nat := [24, 25, 70, 71, 112, 113, 148, 149, 182, 183, 214, 215, 244, 245, 272, 273, 298, 299, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345]
def second : List Nat := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373]
private theorem first_is_row : first∈p0_5.rows :=
  List.mem_of_getElem? (show p0_5.rows[12]?=some first from by decide +kernel)
private theorem second_is_row : second∈p0_5.rows :=
  List.mem_of_getElem? (show p0_5.rows[15]?=some second from by decide +kernel)

def children (s : List Nat) (i : Nat) := if i=323 then second.map (fun j => j::i::s) else [i::s]
def leaves (s : List Nat) := first.flatMap (children s)

private theorem partition {row : List Nat} (s : List Nat) (hr : row∈p0_5.rows) :
    N s=(row.map (fun i => N (i::s))).sum := split_count p0_5 good_p0_5 (mask s) row hr

private theorem sum_append (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
  induction u with
  | nil => simp
  | cons a r ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem splitAny (V : List Nat → Nat) (s : List Nat)
    (a : V s = (first.map (fun i => V (i::s))).sum)
    (b : ∀ i, V (i::s)=(second.map (fun j => V (j::i::s))).sum) : V s=((leaves s).map V).sum := by
  have one (i : Nat) : V (i::s)=((children s i).map V).sum := by
    by_cases eq : i=323
    · simpa only [children,eq,if_true,List.map_map,Function.comp_def] using b i
    · simp only [children,eq,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  have parts (xs : List Nat) : (xs.map (fun i => V (i::s))).sum=((xs.flatMap (children s)).map V).sum := by
    induction xs with
    | nil => rfl
    | cons i t ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,sum_append,←ih,←one]
  exact a.trans (parts first)

theorem split (s : List Nat) : N s=((leaves s).map N).sum :=
  splitAny N s (partition s first_is_row) (fun i => partition (i::s) second_is_row)

def lowerCount (s : List Nat) := packedCount 15 28354 (laneWord columns 28354 s)
theorem lower (s : List Nat) (bounds : s.all (fun i => decide (i<p0_5.options.size))=true) :
    lowerCount s ≤ N s := packed_branch_lower (p:=p0_5) 15 s
      (fun i h => of_decide_eq_true (List.all_eq_true.mp bounds i h)) sortedRows accepted

private theorem sum_tight {α : Type} (f g : α→Nat) (xs : List α)
    (lower : ∀ t∈xs,g t≤f t) : (xs.map f).sum≤(xs.map g).sum ↔ ∀t∈xs,f t≤g t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have lo := lower x (by simp)
    have tail : ∀ t∈xs, g t≤f t := fun t ht => lower t (List.mem_cons_of_mem _ ht)
    have leS (ts : List α) (ok : ∀ t∈ts,g t≤f t) : (ts.map g).sum≤(ts.map f).sum := by
      induction ts with
      | nil => exact Nat.le_refl _
      | cons u us huv => exact Nat.add_le_add (ok u (by simp)) (huv (fun t ht => ok t (List.mem_cons_of_mem _ ht)))
    have ts := leS xs tail
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,←ih tail]; omega

theorem refine {s : List Nat} {k : Nat} (total : ((leaves s).map lowerCount).sum=k)
    (bounded : (leaves s).all (fun t => t.all (fun i => decide (i<p0_5.options.size)))=true) :
    N s ≤ k ↔ ∀t∈leaves s, N t ≤ lowerCount t := by
  rw [←total,split]
  exact sum_tight _ _ _ (fun t ht => lower t (List.all_eq_true.mp bounded t ht))

#print axioms split
end Census.P05Chart3.Frontier
