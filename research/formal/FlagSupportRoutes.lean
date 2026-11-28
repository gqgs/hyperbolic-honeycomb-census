import ProjectiveHull
/-! Taking the difference of two strictly supporting covectors separates
their labelled rays. Joining two reversible walks to a common anchor gives
a gallery in both directions. Both arguments apply to arbitrary finite
tables and use no geometric assumptions about those tables. -/
namespace Census.FlagSupportRoutes
open Projective

def value (l p : Z4) : Int := ∑ k, l k * p k
def difference (l t : Z4) : Z4 := fun k => l k-t k

theorem value_difference (l t p : Z4) :
    value (difference l t) p = value l p-value t p := by
  simp [value,difference,sub_mul,Finset.sum_sub_distrib]

variable {I : Type*} {V : Fin 4 → Type*}
theorem on {vid : I → (r : Fin 4) → V r} {p : (r : Fin 4) → V r → Z4} {score : I → Z4}
    {peak : (r : Fin 4) → V r → Int}
    (self : ∀ i r, value (score i) (p r (vid i r)) = peak r (vid i r))
    (i j : I) (r : Fin 4) (h : vid i r=vid j r) :
    p r (vid i r) = p r (vid j r) ∧ value (difference (score i) (score j)) (p r (vid i r)) = 0 := by
  refine ⟨congrArg (p r) h,?_⟩
  rw [value_difference,self,h,self,sub_self]

theorem off {vid : I → (r : Fin 4) → V r} {p : (r : Fin 4) → V r → Z4} {score : I → Z4}
    {peak : (r : Fin 4) → V r → Int}
    (self : ∀ i r, value (score i) (p r (vid i r)) = peak r (vid i r))
    (strict : ∀ i r v, vid i r ≠ v → value (score i) (p r v) < peak r v)
    (i j : I) (r : Fin 4) (h : vid i r ≠ vid j r) :
    0<value (difference (score i) (score j)) (p r (vid i r)) ∧
    value (difference (score i) (score j)) (p r (vid j r))<0 := by
  rw [value_difference,value_difference,self,self]
  exact ⟨sub_pos.mpr (strict j r _ h.symm),sub_neg.mpr (strict i r _ h)⟩

theorem backtrack {R : Type*} (step : I → R → I) (back : ∀ i r, step (step i r) r=i)
    (w : List R) (i : I) : w.reverse.foldl step (w.foldl step i)=i := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih => simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,back]

theorem join {R : Type*} (step : I → R → I) (back : ∀ i r, step (step i r) r=i)
    {u v : List R} {i j : I} (meet : u.foldl step i=v.foldl step j) :
    (u++v.reverse).foldl step i=j := by rw [List.foldl_append,meet,backtrack step back]

theorem mapWalk {R K : Type*} {step : I → R → I} {target : K → R → K} (embed : I → K)
    (stepEq : ∀ i r, embed (step i r) = target (embed i) r) (w : List R) (i : I) :
    w.foldl target (embed i) = embed (w.foldl step i) := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih => simp only [List.foldl_cons,← stepEq,ih]

#print axioms off
#print axioms join
end Census.FlagSupportRoutes
