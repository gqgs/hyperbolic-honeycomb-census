import EndpointLanguageFold
import Mathlib.Data.Finset.Prod

/-! Rooted flag languages can be compared by synchronous exploration of
finite state pairs. The search stabilizes after at most the product of
the two state counts, including for different-sized marking covers. -/
namespace Census.EndpointLanguage
open RegisterGauge UniversalCell EndpointRegister
variable {p p' : Problem} {e e' : Nat} (a : Accepted p e) (b : Accepted p' e')
private abbrev Pairs (p p' : Problem) := Fin p.n × Fin p'.n
private def move (r : Fin 4) (z : Pairs p p') : Pairs p p' := (a.rank r z.1,b.rank r z.2)
def expand (s : Finset (Pairs p p')) := s ∪ (Finset.univ : Finset (Fin 4)).biUnion
  (fun r => s.image (move a b r))

def ball (z : Pairs p p') : Nat → Finset (Pairs p p')
  | 0 => {z}
  | k+1 => expand a b (ball z k)

private theorem before (s : Finset (Pairs p p')) : s ⊆ expand a b s := Finset.subset_union_left

private theorem step_mem {s : Finset (Pairs p p')} {z} (h : z∈s) (r : Fin 4) :
    move a b r z∈expand a b s :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,h,rfl⟩⟩)

private theorem root_mem (z : Pairs p p') (k : Nat) : z∈ball a b z k := by
  induction k with
  | zero => exact Finset.mem_singleton_self z
  | succ k ih => exact before a b _ ih

/-- The union of a nonempty initial state and its successive images
cannot increase strictly more often than the finite state count. -/
theorem stable (z : Pairs p p') :
    expand a b (ball a b z (p.n*p'.n))=ball a b z (p.n*p'.n) := by
  have dichotomy (n : Nat) : expand a b (ball a b z n)=ball a b z n ∨ n+1≤(ball a b z n).card := by
    induction n with
    | zero => exact Or.inr (by simp [ball])
    | succ n ih =>
      rcases ih with done|size
      · exact Or.inl (by simp only [ball,done])
      · by_cases eq : expand a b (ball a b z n)=ball a b z n
        · exact Or.inl (by simp only [ball,eq])
        · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨before a b _,Ne.symm eq⟩)
          right
          change n+1+1≤(expand a b (ball a b z n)).card
          omega
  obtain eq|big := dichotomy (p.n*p'.n)
  · exact eq
  · have top := Finset.card_le_univ (ball a b z (p.n*p'.n))
    simp only [Pairs,Fintype.card_prod,Fintype.card_fin] at top
    omega

private theorem visible (z : Pairs p p') (k : Nat) {v} (h : v∈ball a b z k) :
    ∃ w : List (Fin 4), v = (run a.rank z.1 w,run b.rank z.2 w) ∧ w.length≤k := by
  induction k generalizing v with
  | zero =>
    have eq := Finset.mem_singleton.mp h
    exact ⟨[],eq,by simp⟩
  | succ k ih =>
    rcases Finset.mem_union.mp h with old|fresh
    · obtain ⟨w,eq,le⟩ := ih old
      exact ⟨w,eq,by omega⟩
    · obtain ⟨r,_,im⟩ := Finset.mem_biUnion.mp fresh
      obtain ⟨u,mem,rfl⟩ := Finset.mem_image.mp im
      obtain ⟨w,rfl,le⟩ := ih mem
      exact ⟨w++[r],by rw [append,append]; rfl,by simp; omega⟩

/-- The finite test is sound and complete for all words, for every pair
of original table states. It does not compare hashes of codes. -/
theorem same_iff_ball (i : Fin p.n) (j : Fin p'.n) :
    Same a b i j ↔
    ∀ z∈ball a b (i,j) (p.n*p'.n), stateType z.1=stateType z.2 := by
  constructor
  · intro h z mem
    obtain ⟨w,rfl,_⟩ := visible a b _ _ mem
    exact h w
  · intro h
    let s := ball a b (i,j) (p.n*p'.n)
    apply (same_iff_matrix a b i j).mpr
    refine ⟨fun x y => decide ((x,y)∈s),decide_eq_true (root_mem a b _ _),?_⟩
    intro x y mem
    have inside : (x,y)∈s := of_decide_eq_true mem
    refine ⟨h _ inside,fun r => decide_eq_true ?_⟩
    change move a b r (x,y)∈ball a b (i,j) (p.n*p'.n)
    rw [←stable a b (i,j)]
    exact step_mem a b inside r

theorem distinguishing_word {i : Fin p.n} {j : Fin p'.n} (unequal : ¬Same a b i j) :
    ∃ w : List (Fin 4), w.length≤p.n*p'.n ∧
      stateType (run a.rank i w) ≠ stateType (run b.rank j w) := by
  classical
  have fail : ¬ ∀ z∈ball a b (i,j) (p.n*p'.n), stateType z.1=stateType z.2 := fun h => unequal ((same_iff_ball a b i j).mpr h)
  push_neg at fail
  obtain ⟨z,mem,off⟩ := fail
  obtain ⟨w,rfl,len⟩ := visible a b _ _ mem
  exact ⟨w,len,off⟩

#print axioms same_iff_ball
#print axioms distinguishing_word
end Census.EndpointLanguage
