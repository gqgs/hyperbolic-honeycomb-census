import ArchiveNamedRealizations
import ArchiveAnchorStatic

/-! Convert the literal archived records to actual developed models; then
derive distinctness from static table semantics and verified packet rows.
The statement is uniform in the number of records and permits arbitrary
folds and orientation-reversing isometries. -/
namespace Census.ArchiveAmbient
open Geometry EndpointRegister RegisterGauge RegisterMarks UniversalCell UniversalSite
open ArchiveAnchorArithmetic ArchiveAnchorStatic ArchiveColor TrivialMask

structure Model (r : Reading) where
  p : Problem
  identified : ArchiveNamedRealizations.tableFor r.tag = some p
  hp : p∈suppliedTables
  ids : List Nat
  original : ids∈fullSolutions p
  bits : mask ids = r.mask
  e : Nat
  assembly : assembled p ids=some e
  a : Accepted p e
  base : Fin p.n
  dev : Develops hp a base
  elig : Eligible (family hp a base)

theorem model_exists {r : Reading} (listed : r.name ∈ Archive.records) : Nonempty (Model r) := by
  obtain ⟨p,identified,hp,ids,member,bits,e,asm,a,⟨q,hq⟩,all⟩ :=
    ArchiveNamedRealizations.each _ listed
  exact ⟨⟨p,identified,hp,ids,member,bits,e,asm,a,q,(all q).1,hq⟩⟩

noncomputable def chosen {xs : List Reading} (names : xs.map Reading.name=Archive.records)
    (i : Fin xs.length) : Model (xs.get i) :=
  Classical.choice (model_exists (names ▸ List.mem_map_of_mem (xs.get_mem i)))

section
variable {I : Type*} {read : I → Reading} (S : ∀ i, Model (read i))
abbrev systems := fun i => (S i).a
abbrev tiling (i : I) : Tiling := ⟨_,(S i).elig⟩

variable (L : Nat → Layout) (D : Lexicon) (plan : Nat → Setup) (width link : Nat → Nat)

def Typed (i : I) : Prop :=
  (∃ F, Checked (S i).p D (plan ((read i).tag/16)) (L (read i).tag) F) ∧
  (L (read i).tag).probes=width ((read i).tag/16) ∧
  ∀ q, link (D.color (S i).p q)=(read i).tag/16

variable (typed : ∀ i, Typed S L D plan width link i)
  (checks : ∀ i, ArchiveAnchorArithmetic.valid (L (read i).tag).roots (L (read i).tag).probes (read i).row = true ∧
    permitted (L (read i).tag) (read i)=true)

include typed checks in
theorem least (i : I) :
    let c := (read i).tag / 16
    let t := fun n x => D.color (S n).p x
    IsLeast (anchorValues t (ArchiveAnchorBridge.observedFourth (systems S) t
      (plan c).fullProbe (plan c).returnWord (width c)) (plan c).anchor i) (read i).row.key := by
  obtain ⟨⟨F,localData⟩,wk,_⟩ := typed i
  have coord := coordinates (systems S) i localData (S i).assembly (S i).bits (checks i).2
  have result := ArchiveAnchorBridge.minimum coord (checks i).1
  simpa only [wk] using result

include typed checks in
theorem code_eq_of_ambient {i j : I} (cong : ambient.r (tiling S i) (tiling S j)) :
    (read i).code=(read j).code := by
  let t := fun n x => D.color (S n).p x
  have th : compatible (systems S) t := D.compatible _
  have ranges := ranges_eq (systems S) (fun i => (S i).hp) (fun i => (S i).base)
    (fun i => (S i).dev) (fun i => (S i).elig) th cong
  have mem : t i (S i).base ∈ Set.range (t j) := ranges ▸ ⟨_,rfl⟩
  obtain ⟨v,eq⟩ := mem
  have ce : (read i).tag/16=(read j).tag/16 :=
    ((typed i).2.2 (S i).base).symm.trans ((congrArg link eq).symm.trans ((typed j).2.2 v))
  have hi := least S L D plan width link typed checks i
  have hj := least S L D plan width link typed checks j
  dsimp only at hi hj
  rw [ce] at hi
  have form := ArchiveAnchorBridge.compatible_fourth (systems S) t
    (plan ((read j).tag/16)).fullProbe (plan ((read j).tag/16)).returnWord (width ((read j).tag/16)) th
  have sameKey := anchorMinima_eq (systems S) (fun n => (S n).hp) (fun n => (S n).base)
    (fun n => (S n).dev) (fun n => (S n).elig) th form hi hj cong
  unfold Reading.code
  rw [ce,sameKey]

end

#print axioms model_exists
#print axioms code_eq_of_ambient
end Census.ArchiveAmbient
