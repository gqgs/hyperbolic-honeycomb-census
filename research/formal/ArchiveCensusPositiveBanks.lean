import ArchiveRemainingCensus
import MarkedPositiveTotal
import Batteries.Data.List.Perm

namespace Census.ArchiveAmbient.Certified
open Geometry EndpointClassification EndpointRegister TrivialMask TrivialPositive ArchiveCoverage
set_option maxRecDepth 100000
set_option exponentiation.threshold 35000

/-- The entire positive bank at the stated width has verified archive assignments. -/
def BankCovered (p : Problem) (c : Columns) (n : Nat) : Prop :=
  ∀ j < n, Covered p (mask (ids p c j))

private theorem bank_of_upper {p : Problem} {c : Columns} {n : Nat}
    (sorted : ascending c p.options.size = 2^(n-1)-1)
    (positive : ∀ j < n, ∃ out ∈ fullSolutions p, (ids p c j).Perm out)
    (bound : (fullSolutions p).length ≤ n) (covered : BankCovered p c n)
    {m : Nat} (raw : m ∈ rawMasks p) : Covered p m := by
  have sub := List.subperm_of_subset (listed_nodup sorted) (fun {_} hm => listed_positive positive _ hm)
  have perm := sub.perm_of_length_le (by simpa only [listed,rawMasks,List.length_map,List.length_range] using bound)
  obtain ⟨j,hj,hm⟩ := List.mem_map.mp (perm.mem_iff.mpr raw)
  rw [row_mask] at hm
  exact hm ▸ covered j (List.mem_range.mp hj)

/-- Completeness of the two original raw lists and coverage of their actual
positive columns suffice for both unrestricted geometric cardinalities. -/
theorem counts_of_bounds_and_banks
    (a : (fullSolutions p0_5).length ≤ 28354) (b : (fullSolutions p1_4).length ≤ 29160)
    (ca : BankCovered p0_5 TrivialPositiveP05N28354.columns 28354)
    (cb : BankCovered p1_4 TrivialPositiveP14N29160.columns 29160) :
    CensusClaim ∧ OrientedCensusClaim := by
  have all : CoversTwo := by
    intro r hard
    let s := r.atZero
    have raw : mask s.ids ∈ rawMasks s.table := List.mem_map.mpr ⟨s.ids,s.member,rfl⟩
    apply ArchiveCoverage.in_named_range ArchiveAnchorArithmetic.Packet.original model
      s.supplied s.accepted s.member s.assembly s.base s.global.2
    rcases hard with ha|hb
    · change s.table = p0_5 at ha
      rw [ha] at raw ⊢
      exact bank_of_upper (p:=p0_5) (c:=TrivialPositiveP05N28354.columns) (n:=28354)
        TrivialPositiveP05N28354.sortedRows TrivialPositiveP05N28354.accepted a ca raw
    · change s.table = p1_4 at hb
      rw [hb] at raw ⊢
      exact bank_of_upper (p:=p1_4) (c:=TrivialPositiveP14N29160.columns) (n:=29160)
        TrivialPositiveP14N29160.sortedRows TrivialPositiveP14N29160.accepted b cb raw
  exact ⟨full_iff_two.mpr all,proper_iff_two.mpr all⟩

/-- A single exact original marked cardinality suffices in place of two upper
bounds. Extra raw selectors realizing old classes could also satisfy CoversTwo. -/
theorem counts_of_marked_total (total : markedTotal = 89868)
    (ca : BankCovered p0_5 TrivialPositiveP05N28354.columns 28354)
    (cb : BankCovered p1_4 TrivialPositiveP14N29160.columns 29160) :
    CensusClaim ∧ OrientedCensusClaim :=
  let bounds := markedTotal_exact_iff.mp total
  counts_of_bounds_and_banks bounds.1 bounds.2.1 ca cb

#print axioms counts_of_bounds_and_banks
#print axioms counts_of_marked_total
end Census.ArchiveAmbient.Certified
