import ArchiveProjectionIdentity
import ArchiveCoverage
import TrivialMaskBounds

namespace Census.ArchiveProjection.Identity
open TrivialPositive TrivialMask ArchiveCoverage EndpointPartition

/-- Inclusion of a complete named mask in an assembled positive source
forces equality, because genuine original exact covers form an antichain. -/
theorem equivalent {p : Problem} (good : Good p) {c : Columns} {j m : Nat}
    (inc : ∀ i, m.testBit i=true → (c i).testBit j=true) :
    Equivalent p (mask (ids p c j)) p m := by
  intro hp hq is js e f a b hs ht es et si tj u v
  have sub : below (mask js) (mask is)=true := (below_iff _ _).mpr (by
    intro i bit
    have mem : i∈js := by simpa using bit
    have bound := (of_assembly p js f tj).bounds i mem
    have picked := inc i (et ▸ bit)
    rw [es]
    simpa [ids,chosen,col,picked,bound])
  have eq := antichain good (List.mem_map_of_mem (f:=mask) ht) (List.mem_map_of_mem (f:=mask) hs) sub
  have nd := selection_nodup p.rows [] is (by simp) (List.mem_filter.mp hs).1
  obtain rfl := same_assembly nd ht eq.symm si tj
  exact EndpointLanguage.bases hp a v u

#print axioms equivalent
end Census.ArchiveProjection.Identity
