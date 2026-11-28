import ArchiveCoverage
import EndpointTransportWide
import TrivialPositive
import ArchiveProjectionRouting

namespace Census.ArchiveProjection.Routing
open ArchiveCoverage TrivialPositive TrivialMask EndpointTransport EndpointPartition Geometry
open EndpointRegister UniversalCell UniversalSite RegisterGauge

def CoveredRegion (p : Problem) (c : Columns) (region : Nat) :=
  ∀ j, region.testBit j=true → Covered p (mask (ids p c j))

theorem joined {p c a b} (left : CoveredRegion p c a) (right : CoveredRegion p c b) :
    CoveredRegion p c (a ||| b) := by
  intro j h
  have lor : (a.testBit j || b.testBit j)=true := by simpa using h
  exact (Bool.or_eq_true_iff.mp lor).elim (left j) (right j)

/-- Every actual selector in a routed row is carried by an involutive chart
permutation to a selector of the predecessor row. Composition of the two
ambient isometries preserves arbitrary unrooted source and target bases. -/
theorem advance {p : Problem} {cols : Columns} {before after : Nat} {c : Code} {w : Nat}
    (comp : WideCompatible p p c w) (fixed : Static p p c.states)
    (invol : ∀ i<p.options.size, c.optionAt w (c.optionAt w i)=i)
    (clean : PositiveSearch.clean p=true) (layout : Layout p)
    (rows : ∀ j, after.testBit j=true → ∃ k, before.testBit k=true ∧
      ∀ i<p.options.size, (cols (c.optionAt w i)).testBit j=(cols i).testBit k)
    (old : CoveredRegion p cols before) : CoveredRegion p cols after := by
  intro j hit
  obtain ⟨k,hk,read⟩ := rows j hit
  obtain ⟨r,q,reg,tab,equiv⟩ := old k hk
  refine ⟨r,q,reg,tab,?_⟩
  intro hp hq is js e f a b hs ht es et si tj u v
  obtain ⟨out,ho,perm,g,ag,conj⟩ := comp.push_marks hs si clean clean layout
  have oldMem (i : Nat) : i∈is ↔ i<p.options.size ∧ (cols i).testBit j=true := by
    have h := congrArg (fun s : Nat => s.testBit i) es
    simpa [ids,chosen,col] using (Bool.eq_iff_iff.mp h)
  have eq : mask out=mask (ids p cols k) := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [bit_mask,decide_eq_true_eq,ids,List.mem_filter,List.mem_range,chosen,col]
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
      obtain ⟨bound,bit⟩ := (oldMem x).mp hx
      have bnd := (comp.charts x bound).valid
      have h := read (c.optionAt w x) bnd
      rw [invol _ bound] at h
      exact ⟨bnd,h ▸ bit⟩
    · rintro ⟨lt,bit⟩
      have m := (oldMem (c.optionAt w i)).mpr ⟨(comp.charts i lt).valid,(read i lt).trans bit⟩
      exact perm.mem_iff.mp (List.mem_map.mpr ⟨c.optionAt w i,m,invol i lt⟩)
  obtain ⟨ag',base,act,_⟩ := eligible_of_solution hp ho
  obtain rfl := Option.some.inj (ag.symm.trans base)
  obtain ⟨t,first⟩ := maps_of_projection hp a hp act fixed (fun x => (conj x.val x.isLt).symm) u u
  obtain ⟨z,last⟩ := equiv hp hq out js _ f act b ho ht eq et base tj u v
  exact ⟨t.then z,maps_then first last⟩

#print axioms advance
end Census.ArchiveProjection.Routing
