import ArchiveNamedRealizations
import EndpointLanguageFold
import EndpointLanguageRebase
import TrivialMaskUnordered
import Batteries.Data.List.Perm

/-! A pointwise projection preserving all four ordered flag transitions gives
an actual ambient isometry of the developed coarse families at arbitrary bases. -/
namespace Census.ArchiveCoverage
open Geometry EndpointRegister EndpointLanguage UniversalCell UniversalSite RegisterGauge TrivialMask

structure Static (p q : Problem) (h : Nat) : Prop where
  bound : ∀ x : Fin p.n, slot h x.val < q.n
  kind : ∀ x : Fin p.n, slot p.tags x.val % 7 = slot q.tags (slot h x.val) % 7
  one : ∀ x : Fin p.n, slot h (slot p.s₁ x.val) = slot q.s₁ (slot h x.val)
  two : ∀ x : Fin p.n, slot h (slot p.s₂ x.val) = slot q.s₂ (slot h x.val)
  three : ∀ x : Fin p.n, slot h (slot p.s₃ x.val) = slot q.s₃ (slot h x.val)

abbrev EqZero (p : Problem) (h e f : Nat) :=
  ∀ x : Fin p.n, slot h (slot e x.val) = slot f (slot h x.val)

theorem maps_of_projection {p q : Problem} {e f h : Nat}
    (hp : p∈suppliedTables) (a : Accepted p e) (hq : q∈suppliedTables) (b : Accepted q f)
    (positive : Static p q h) (zero : EqZero p h e f) (u : Fin p.n) (v : Fin q.n) :
    ∃ g : Motion, maps g (family hp a u) (family hq b v) := by
  let F : Fin p.n → Fin q.n := fun i => ⟨slot h i.val,positive.bound i⟩
  apply unrooted hp a hq b u v
  refine ⟨u,F u,same_of_projection a b F (fun i => Fin.ext (positive.kind i)) ?_ u⟩
  intro i r
  apply Fin.ext
  fin_cases r
  · exact zero i
  · exact positive.one i
  · exact positive.two i
  · exact positive.three i

/-- Compares every presentation of the two masks, including arbitrary base flags. -/
def Equivalent (p : Problem) (s : Nat) (q : Problem) (t : Nat) : Prop :=
  ∀ (hp : p∈suppliedTables) (hq : q∈suppliedTables) (is js : List Nat) (e f : Nat)
    (a : Accepted p e) (b : Accepted q f), is∈fullSolutions p → js∈fullSolutions q →
    mask is=s → mask js=t → assembled p is=some e → assembled q js=some f →
    ∀ (u : Fin p.n) (v : Fin q.n), ∃ g : Motion, maps g (family hp a u) (family hq b v)

def Covered (p : Problem) (s : Nat) : Prop :=
  ∃ (r : Nat × Nat) (q : Problem), r∈Archive.records ∧
    ArchiveNamedRealizations.tableFor r.1 = some q ∧ Equivalent p s q r.2

theorem same_assembly {p : Problem} {xs out : List Nat} {e f : Nat} (nd : xs.Nodup)
    (sol : out∈fullSolutions p) (bits : mask xs=mask out)
    (first : assembled p xs=some e) (other : assembled p out=some f) : e=f := by
  have nd' := EndpointPartition.selection_nodup p.rows [] out (by simp) (List.mem_filter.mp sol).1
  have perm : xs.Perm out := (List.perm_ext_iff_of_nodup nd nd').mpr fun j => by
    have seen := congrArg (fun m : Nat => m.testBit j) bits
    simpa using seen
  exact Option.some.inj (first.symm.trans ((assembled_perm (p:=p) perm).trans other))

theorem of_words {p q : Problem} {h e f : Nat} (s t : List Nat) (positive : Static p q h)
    (sourceDistinct : s.Nodup) (destDistinct : t.Nodup)
    (source : assembled p s=some e) (dest : assembled q t=some f) (zero : EqZero p h e f) :
    Equivalent p (mask s) q (mask t) := by
  intro hp hq i j es et a b hs ht bs bt sa ta u v
  obtain rfl := same_assembly sourceDistinct hs bs.symm source sa
  obtain rfl := same_assembly destDistinct ht bt.symm dest ta
  exact maps_of_projection hp a hq b positive zero u v

#print axioms maps_of_projection
#print axioms of_words
end Census.ArchiveCoverage
