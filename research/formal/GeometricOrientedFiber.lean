import GeometricOrientationCharacter
import GeometricMirrorAction
import EndpointRootedQuotient
import Mathlib.SetTheory.Cardinal.Finite

namespace Census.Geometry.Orientation
open EndpointRegister
open scoped Classical

theorem mirror_negative : ¬preservesOrientation mirror := by
  intro good
  have h := ((preserving_iff_original _).mpr good reference).mpr reference_pos
  rw [mirror_volume] at h
  linarith only [reference_pos,h]

theorem mirror_character : character mirror = -1 :=
  (dichotomy mirror).resolve_left (fun h => mirror_negative ((proper_iff _).mpr h))

def HasImproper (X : Tiling) := ∃ g : Motion, maps g X.val X.val ∧ ¬preservesOrientation g

theorem mirror_equivalent_iff (X : Tiling) : oriented.r X (mirrorTiling X) ↔ HasImproper X := by
  rw [proper_congruence_iff mirror (mirror_maps X)]
  simp only [mirror_negative,false_or,HasImproper]

theorem full_class_cases {X Y : Tiling} (same : ambient.r X Y) :
    oriented.r X Y ∨ oriented.r (mirrorTiling X) Y := by
  obtain ⟨g,m⟩ := same
  by_cases h : preservesOrientation g
  · exact Or.inl ⟨g,m,h⟩
  · right
    refine ⟨mirror.inv.then g,maps_then (maps_inv (mirror_maps X)) m,(proper_iff _).mpr ?_⟩
    have neg := (dichotomy g).resolve_left (fun e => h ((proper_iff _).mpr e))
    rw [character_then,character_inv,mirror_character,neg]; norm_num

def forgetOrientation : Quotient oriented → Classes :=
  Quotient.lift (Quotient.mk ambient) (by
    rintro X Y ⟨g,m,_⟩
    exact Quotient.sound ⟨g,m⟩)

abbrev Fiber (X : Tiling) := {y : Quotient oriented // forgetOrientation y = Quotient.mk ambient X}
def original (X : Tiling) : Fiber X := ⟨Quotient.mk oriented X,rfl⟩
def reflected (X : Tiling) : Fiber X := ⟨Quotient.mk oriented (mirrorTiling X),
  Quotient.sound ⟨mirror.inv,maps_inv (mirror_maps X)⟩⟩

theorem equal_mirror_iff (X : Tiling) : original X=reflected X ↔ HasImproper X := by
  constructor
  · intro h
    exact (mirror_equivalent_iff X).mp (Quotient.exact (congrArg Subtype.val h))
  · intro h
    exact Subtype.ext (Quotient.sound ((mirror_equivalent_iff X).mpr h))

theorem fiber_cases (X : Tiling) (y : Fiber X) : y=original X ∨ y=reflected X := by
  obtain ⟨Y,hy⟩ := Quotient.exists_rep y.val
  have raw : ambient.r Y X := Quotient.exact ((congrArg forgetOrientation hy).trans y.property)
  rcases full_class_cases (ambient.symm raw) with yes|yes
  · exact Or.inl (Subtype.ext (hy.symm.trans (Quotient.sound (oriented.symm yes))))
  · exact Or.inr (Subtype.ext (hy.symm.trans (Quotient.sound (oriented.symm yes))))

theorem fiber_card (X : Tiling) :
    Nat.card (Fiber X) = if HasImproper X then 1 else 2 := by
  classical
  by_cases h : HasImproper X
  · rw [if_pos h,Nat.card_eq_one_iff_unique]
    have eq := (equal_mirror_iff X).mpr h
    have all (y : Fiber X) : y=original X := by
      rcases fiber_cases X y with e|e
      · exact e
      · exact e.trans eq.symm
    exact ⟨⟨fun u v => (all u).trans (all v).symm⟩,⟨original X⟩⟩
  · rw [if_neg h]
    have ne : original X ≠ reflected X := fun e => h ((equal_mirror_iff X).mp e)
    let f : Bool → Fiber X := fun b => if b then reflected X else original X
    have inj : Function.Injective f := by
      intro u v eq
      cases u <;> cases v <;> simp_all [f,Ne.symm ne]
    have sur : Function.Surjective f := by
      intro y
      rcases fiber_cases X y with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    simpa using Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩).symm

def NamedBipartition {p : Problem} {e : Nat} (a : Accepted p e) :=
  ∃ color : Fin p.n → Bool, Recovery.Machine.Alternates a.rank color ∧
      ∀ i j, EndpointLanguage.Same a a i j → color i = color j

/-- One or two actual orientation-preserving ambient classes, as determined by
the rooted-language minimization of the original endpoint. -/
theorem selected_fiber_card {p : Problem} (hp : p∈suppliedTables) {ids : List Nat}
    (good : ids∈fullSolutions p) (q : Fin p.n) :
    Nat.card (Fiber (EndpointLanguage.tiling hp good q)) =
      if NamedBipartition (EndpointLanguage.endpoint hp good) then 2 else 1 := by
  let X := EndpointLanguage.tiling hp good q
  have eq : Recovery.Machine.Bipartite X ↔ NamedBipartition (EndpointLanguage.endpoint hp good) :=
    EndpointLanguage.bipartite_iff_named hp _ (EndpointLanguage.global hp good q).1 (EndpointLanguage.global hp good q).2.2
  have imp : HasImproper X ↔ ¬ NamedBipartition (EndpointLanguage.endpoint hp good) := by
    rw [←eq,selected_bipartite_iff]
    unfold HasImproper
    push_neg
    rfl
  change Nat.card (Fiber X) = _
  rw [fiber_card]
  by_cases h : NamedBipartition (EndpointLanguage.endpoint hp good)
  · rw [if_pos h,if_neg (fun e => imp.mp e h)]
  · rw [if_neg h,if_pos (imp.mpr h)]

#print axioms fiber_card
#print axioms selected_fiber_card
end Census.Geometry.Orientation
