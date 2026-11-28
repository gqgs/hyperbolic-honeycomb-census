import EndpointRootedQuotient
import SelectedAmbientOrientation
import TrivialMask

/-! An alternating coloring descends through equality of whole rooted languages
exactly when it descends at one root. The positive ranks are connected. -/
namespace Census.ArchiveOrientation
open Geometry Geometry.Recovery.Machine EndpointRegister EndpointLanguage RegisterGauge UniversalCell UniversalSite
variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e)

private theorem equal_after (c : Fin p.n → Bool) (flip : Alternates a.rank c)
    (w : List (Fin 4)) (x y : Fin p.n) :
    c (run a.rank x w)=c (run a.rank y w) ↔ c x=c y := by
  induction w generalizing x y with
  | nil => rfl
  | cons r w ih => exact (ih (a.rank r x) (a.rank r y)).trans (by simp [flip r])

include hp in
theorem descent_at (c : Fin p.n → Bool) (flip : Alternates a.rank c) (root : Fin p.n)
    (atRoot : ∀ z, Same a a root z → c root=c z) :
    ∀ x y, Same a a x y → c x=c y := by
  intro x y h
  obtain ⟨w,_,hx⟩ := connected hp a x root
  apply (equal_after a c flip w x y).mp
  have eq : Same a a (run a.rank x w) (run a.rank y w) :=
    fun v => by simpa only [append] using h (w++v)
  rw [hx] at eq ⊢
  exact atRoot _ eq

abbrev Preserves {p : Problem} (hp : p∈suppliedTables) {ids : List Nat}
    (good : ids∈fullSolutions p) (q : Fin p.n) : Prop :=
  ∀ g : Motion, maps g (tiling hp good q).val (tiling hp good q).val → preservesOrientation g

theorem named_iff {ids} (good : ids∈fullSolutions p) (q : Fin p.n) :
    Preserves hp good q ↔ ∃ c, Alternates (endpoint hp good).rank c ∧
      ∀ x y, Same (endpoint hp good) (endpoint hp good) x y → c x=c y := by
  unfold Preserves
  rw [← Geometry.Orientation.selected_bipartite_iff hp good q]
  exact bipartite_iff_named hp (endpoint hp good) (global hp good q).1 (global hp good q).2.2

def rawStep (p : Problem) (e : Nat) (r : Fin 4) (x : Nat) := slot (word p e r) x

theorem val_run (x : Fin p.n) (w : List (Fin 4)) :
    (run a.rank x w).val=run (rawStep p e) x.val w := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih => exact ih (a.rank r x)

def Fixed (p : Problem) (c : Nat) := (List.range p.n).all fun i =>
  ([1,2,3] : List (Fin 4)).all fun r => c.testBit (rawStep p 0 r i) != c.testBit i

theorem fixed_flip {c} (h : Fixed p c=true) (r : Fin 4) (pos : r≠0) (x : Fin p.n) :
    c.testBit (a.rank r x).val = !(c.testBit x.val) := by
  have fixed := List.all_eq_true.mp (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
  have mem : r ∈ ([1,2,3] : List (Fin 4)) := by fin_cases r <;> simp_all
  have neq := bne_iff_ne.mp (fixed r mem)
  have val : (a.rank r x).val=rawStep p 0 r x.val := by fin_cases r <;> first | rfl | contradiction
  rw [val]
  revert neq
  cases c.testBit (rawStep p 0 r x.val) <;> cases c.testBit x.val <;> decide

include hp in
theorem relative {c d : Fin p.n → Bool}
    (cf : ∀ r : Fin 4, r≠0 → ∀ x, c (a.rank r x) = !(c x))
    (df : ∀ r : Fin 4, r≠0 → ∀ x, d (a.rank r x) = !(d x))
    (x y : Fin p.n) : (c x=c y) ↔ (d x=d y) := by
  obtain ⟨w,pos,last⟩ := connected hp a x y
  have same (z : Fin p.n) (v : List (Fin 4)) (nz : 0∉v) :
      c (run a.rank z v) = d (run a.rank z v) ↔ c z=d z := by
    induction v generalizing z with
    | nil => rfl
    | cons r v ih =>
      have h : r≠0 := fun e => nz (e ▸ List.mem_cons_self)
      exact (ih (a.rank r z) (fun hh => nz (List.mem_cons_of_mem _ hh))).trans
        (by rw [cf r h,df r h]; simp)
  have comp := same x w pos
  rw [last] at comp
  revert comp
  cases c x <;> cases c y <;> cases d x <;> cases d y <;> decide

def tag (p : Problem) (x : Nat) := slot p.tags x % 7

def observations (p : Problem) (ws : List (List (Fin 4))) (x : Nat) :=
  ws.map fun w => tag p (run (rawStep p 0) x w)

theorem val_local (v : Fin p.n) (w : List (Fin 4)) (nz : 0∉w) :
    (run a.rank v w).val=run (rawStep p 0) v.val w := by
  induction w generalizing v with
  | nil => rfl
  | cons r w ih =>
    have h : r≠0 := fun e => nz (e ▸ List.mem_cons_self)
    have eq : (a.rank r v).val=rawStep p 0 r v.val := by fin_cases r <;> first | rfl | contradiction
    exact (ih (a.rank r v) (fun hh => nz (List.mem_cons_of_mem _ hh))).trans (by rw [eq]; rfl)

theorem same_static {x y : Fin p.n} (same : Same a a x y) {ws : List (List (Fin 4))}
    (pos : ∀ w∈ws, (0:Fin 4)∉w) :
    observations p ws x.val = observations p ws y.val := by
  apply List.map_congr_left
  intro w mem
  have v := congrArg Fin.val (same w)
  change tag p (run a.rank x w).val = tag p (run a.rank y w).val at v
  simpa only [val_local a _ w (pos w mem)] using v

#print axioms descent_at
#print axioms named_iff
end Census.ArchiveOrientation
