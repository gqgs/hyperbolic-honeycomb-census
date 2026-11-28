import ArchiveAnchorLedger
namespace Census.ArchiveAnchorArithmetic

theorem supports_field {L : Layout} {x : Reading} (ok : permitted L x=true)
    {u j : Nat} (hu : u<L.roots) (hj : j<L.probes) :
    x.mask &&& L.support (u*L.probes+j) (atField x.row.fields L.probes u j) ≠ 0 := by
  have h := Nat.mul_le_mul_right L.probes (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  have b : u*L.probes+j<L.roots*L.probes := by omega
  exact bne_iff_ne.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr b))

theorem checked_record {L idx xs} (ok : chain L idx 0 xs=true) (i : Fin xs.length) :
    let x := xs.get i
    valid (L x.tag).roots (L x.tag).probes x.row=true ∧ permitted (L x.tag) x=true ∧
      inverse idx x.code=i.val := by
  have h := chain_at ok i.val i.isLt
  simp only [rowValid,Bool.and_eq_true,beq_iff_eq,Nat.zero_add] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem key_lt {d k r} (ok : valid d k r=true) : r.key < modulus := by
  obtain ⟨_,any⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨j,_,h⟩ := List.any_eq_true.mp any
  rw [←beq_iff_eq.mp h]
  exact Nat.mod_lt _ (by decide)

#print axioms supports_field
#print axioms checked_record
end Census.ArchiveAnchorArithmetic
