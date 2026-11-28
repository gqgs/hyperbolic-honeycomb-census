import SelectedAmbientOrientation

namespace Census.Geometry.Orientation

private noncomputable def ex : Point := ⟨⟨1/10,0,0⟩,by norm_num [V.dot]⟩
private noncomputable def ey : Point := ⟨⟨0,1/10,0⟩,by norm_num [V.dot]⟩
private noncomputable def ez : Point := ⟨⟨0,0,1/10⟩,by norm_num [V.dot]⟩
noncomputable def reference : Quad := ![origin,ey,ex,ez]
theorem reference_pos : 0 < volume reference := by
  rw [reference,volume_affine]
  norm_num [det3,difference,origin,ex,ey,ez]

private theorem ref_pos : 0 < normVolume reference := (normVolume_pos _).mpr reference_pos
noncomputable def character (g : Motion) : ℝ := normVolume (g.toEquiv ∘ reference) / normVolume reference

theorem dichotomy (g : Motion) : character g=1 ∨ character g= -1 := by
  rcases mul_self_eq_mul_self_iff.mp (product_motion g reference reference) with h|h
  · left; rw [character,h,div_self ref_pos.ne']
  · right; rw [character,h,neg_div,div_self ref_pos.ne']

theorem character_action (g : Motion) (p : Quad) :
    normVolume (g.toEquiv ∘ p) = character g * normVolume p := by
  have h := product_motion g reference p
  rcases mul_self_eq_mul_self_iff.mp (product_motion g reference reference) with e|e
  · rw [e] at h
    rw [character,e,div_self ref_pos.ne',one_mul]
    exact mul_left_cancel₀ ref_pos.ne' h
  · rw [e,neg_mul] at h
    rw [character,e,neg_div,div_self ref_pos.ne',neg_one_mul]
    apply mul_left_cancel₀ ref_pos.ne'
    rw [mul_neg]
    linarith only [h]

theorem character_then (g h : Motion) : character (g.then h)=character h*character g := by
  apply mul_right_cancel₀ ref_pos.ne'
  rw [←character_action,mul_assoc,←character_action,←character_action]
  rfl

theorem character_inv (g : Motion) : character g.inv=character g := by
  have eq := character_action g.inv (g.toEquiv ∘ reference)
  have id : g.inv.toEquiv ∘ (g.toEquiv ∘ reference) = reference := by funext i; exact g.toEquiv.symm_apply_apply _
  rw [id,character_action g] at eq
  rcases dichotomy g with e|e <;> rw [e] at eq ⊢
  · rw [one_mul] at eq
    apply mul_right_cancel₀ ref_pos.ne'
    simpa only [one_mul] using eq.symm
  · rw [neg_one_mul,mul_neg] at eq
    apply mul_right_cancel₀ ref_pos.ne'
    rw [neg_one_mul]
    linarith only [eq]

theorem proper_iff (g : Motion) : preservesOrientation g ↔ character g=1 := by
  rw [←preserving_iff_original,preserving_iff g reference reference_pos,←normVolume_pos,character_action]
  rcases dichotomy g with hg|hg <;> rw [hg]
  · simp [ref_pos]
  · norm_num [not_lt.mpr ref_pos.le]

/-- For a given full congruence, a proper congruence of the same tilings exists
exactly when it is already proper or the source admits an improper symmetry. -/
theorem proper_congruence_iff {X Y : Tiling} (g : Motion) (m : maps g X.val Y.val) :
    oriented.r X Y ↔ preservesOrientation g ∨ ∃ s : Motion, maps s X.val X.val ∧ ¬preservesOrientation s := by
  by_cases good : preservesOrientation g
  · exact ⟨fun _ => Or.inl good,fun _ => ⟨g,m,good⟩⟩
  have neg : character g= -1 := (dichotomy g).resolve_left (fun v => good ((proper_iff _).mpr v))
  constructor
  · rintro ⟨h,hm,hpos⟩
    right
    refine ⟨h.then g.inv,maps_then hm (maps_inv m),?_⟩
    rw [proper_iff,character_then,character_inv,neg,(proper_iff _).mp hpos]
    norm_num
  · rintro (v|⟨s,sm,sneg⟩)
    · exact False.elim (good v)
    · refine ⟨s.then g,maps_then sm m,(proper_iff _).mpr ?_⟩
      have u := (dichotomy s).resolve_left (fun v => sneg ((proper_iff _).mpr v))
      rw [character_then,neg,u]; norm_num

#print axioms character_action
#print axioms proper_congruence_iff
end Census.Geometry.Orientation
