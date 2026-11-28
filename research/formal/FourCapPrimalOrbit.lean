import FaceReality

/-! Exact homogeneous-coordinate orbit certificates for projective model cells.
The state space is a finite graph. Every allowed generator preserves it, and a
strictly descending parent tree proves that each state is reached from the root. -/
namespace Census.PrimalOrbit
open Geometry SiteFan SiteSolids Projective Set

/-- A future-pointing integer representative of an actual Klein point. -/
def Represents (p : Point) (q : Z4) : Prop :=
  0 < q 3 ∧ ∀ j, hom p.val j = (q j : ℝ) / q 3

theorem represents_flat {p : Point} {q : Z4} :
    Represents p q ↔ 0 < q 3 ∧ flat p = keyPoint q := by
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,Prod.ext (h 0) (Prod.ext (h 1) (h 2))⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht,?_⟩
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun z : XYZ => z.2.1) h
    have hz := congrArg (fun z : XYZ => z.2.2) h
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
    · change 1 = (q 3 : ℝ) / q 3
      rw [div_self (by exact_mod_cast ht.ne')]

theorem represents_unique {p r : Point} {q : Z4} (hp : Represents p q) (hr : Represents r q) :
    p = r := flat_inj ((represents_flat.mp hp).2.trans (represents_flat.mp hr).2.symm)

theorem represents_act {A : M4} {m : Int} (valid : Sim A m) {p : Point} {q r : Z4}
    (hq : Represents p q) (hr : samePlace (imv A q) r) : Represents (act valid p) r := by
  have image (i : Fin 4) : mv A (hom p.val) i = (imv A q i : ℝ) / q 3 := by
    unfold mv imv
    simp_rw [hq.2,div_eq_mul_inv,← mul_assoc]
    push_cast
    rw [Finset.sum_mul]
  have qt : (q 3 : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have st : (imv A q 3 : ℝ) ≠ 0 := by
    have pos := time_pos valid p
    rw [image] at pos
    exact (ne_of_gt ((div_pos_iff_of_pos_right (by exact_mod_cast hq.1)).mp pos))
  refine ⟨hr.1,?_⟩
  intro i
  rw [act_hom]
  simp only [image,div_div_div_cancel_right₀ qt]
  rw [div_eq_div_iff st (by exact_mod_cast hr.1.ne')]
  exact_mod_cast hr.2 i

def word {ι α : Type*} (g : ι → α → α) : List ι → α → α
  | [] => id
  | i :: w => fun x => g i (word g w x)

def orbit {ι α : Type*} (g : ι → α → α) (J : List ι) (x : α) : Set α :=
  {y | ∃ w : List ι, (∀ i ∈ w, i ∈ J) ∧ word g w x = y}

structure Diagram (ι : Type*) where
  n : Nat
  vertex : Fin n → Z4
  root : Fin n
  next : Fin n → ι → Fin n
  depth : Fin n → Nat
  parent : Fin n → Fin n
  via : Fin n → ι

/-- Closed transitions prove the upper inclusion. A certified parent tree proves the lower. -/
theorem orbit_eq_vertices {ι : Type*} (g : ι → Point → Point) (J : List ι)
    (D : Diagram ι) (x : Point) (start : Represents x (D.vertex D.root))
    (move : ∀ j i, i ∈ J → ∀ p, Represents p (D.vertex j) → Represents (g i p) (D.vertex (D.next j i)))
    (tree : ∀ j, j ≠ D.root → D.via j ∈ J ∧
      D.next (D.parent j) (D.via j) = j ∧ D.depth (D.parent j) < D.depth j) :
    orbit g J x = {p | ∃ j, Represents p (D.vertex j)} := by
  have confined (w : List ι) (hw : ∀ i ∈ w, i ∈ J) : ∃ j, Represents (word g w x) (D.vertex j) := by
    induction w with
    | nil => exact ⟨_,start⟩
    | cons i w ih =>
      obtain ⟨j,hj⟩ := ih (fun k hk => hw k (List.mem_cons_of_mem _ hk))
      exact ⟨_,move j i (hw i (by simp)) _ hj⟩
  have reachable (j : Fin D.n) : ∃ p ∈ orbit g J x, Represents p (D.vertex j) := by
    induction j using (measure D.depth).wf.induction with
    | h j ih =>
      by_cases h : j = D.root
      · subst j; exact ⟨x,⟨[],by simp,rfl⟩,start⟩
      · obtain ⟨hv,hn,hd⟩ := tree j h
        obtain ⟨p,⟨w,hw,hw'⟩,hp⟩ := ih _ hd
        refine ⟨g (D.via j) p,⟨D.via j :: w,?_,?_⟩,by simpa only [hn] using move (D.parent j) _ hv p hp⟩
        · simpa using And.intro hv hw
        · change g _ (word g w x) = _
          rw [hw']
  ext p; constructor
  · rintro ⟨w,hw,rfl⟩; exact confined w hw
  · rintro ⟨j,hj⟩
    obtain ⟨q,hq,rep⟩ := reachable j
    rwa [represents_unique rep hj] at hq

/-- Interpret a certified inclusion of transformed homogeneous vertices on actual point sets. -/
theorem map_representatives {ι κ : Type*} (g : Point → Point) (src : ι → Z4) (dst : κ → Z4)
    (h : ∀ i, ∃ j, ∀ p, Represents p (src i) → Represents (g p) (dst j)) :
    g '' {p | ∃ i, Represents p (src i)} ⊆ {p | ∃ j, Represents p (dst j)} := by
  rintro _ ⟨p,⟨i,hi⟩,rfl⟩
  obtain ⟨j,hj⟩ := h i
  exact ⟨j,hj p hi⟩

#print axioms orbit_eq_vertices
end Census.PrimalOrbit
