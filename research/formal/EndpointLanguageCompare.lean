import EndpointLanguageFinite
import EndpointLanguageRebase

namespace Census.EndpointLanguage
open Geometry UniversalCell RegisterGauge UniversalSite EndpointRegister
variable {p p' : Problem} {e e' : Nat} (a : Accepted p e) (b : Accepted p' e')

/-- Starting at one prescribed source flag suffices even for unrooted
comparison. The other marking may have a different number of states. -/
theorem fixed_root (hp : p∈suppliedTables) (q : Fin p.n) :
    (∃ i j, Same a b i j) ↔ ∃ j, Same a b q j := by
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨w,_,reach⟩ := connected hp a i q
    refine ⟨run b.rank j w,?_⟩
    intro v
    have agree := h (w++v)
    rw [append,append,reach] at agree
    exact agree
  · rintro ⟨j,h⟩
    exact ⟨q,j,h⟩

/-- Finite product-state closure with a Boolean tag test. -/
def sameRoot (i : Fin p.n) (j : Fin p'.n) : Bool :=
  decide (∀ x : Fin p.n, ∀ y : Fin p'.n, (x,y)∈ball a b (i,j) (p.n*p'.n) → stateType x=stateType y)

def compareRoots (q : Fin p.n) : Bool :=
  (List.ofFn (fun j : Fin p'.n => sameRoot a b q j)).any id

theorem sameRoot_iff (i : Fin p.n) (j : Fin p'.n) :
    sameRoot a b i j=true ↔ Same a b i j := by
  rw [same_iff_ball]
  simp only [sameRoot,decide_eq_true_eq]
  exact ⟨fun h ⟨x,y⟩ => h x y,fun h x y => h (x,y)⟩

theorem compareRoots_iff (hp : p∈suppliedTables) (q : Fin p.n) :
    compareRoots a b q=true ↔ ∃ i j, Same a b i j := by
  rw [fixed_root a b hp q]
  simp [compareRoots,List.any_eq_true,sameRoot_iff]

#print axioms compareRoots_iff
end Census.EndpointLanguage
