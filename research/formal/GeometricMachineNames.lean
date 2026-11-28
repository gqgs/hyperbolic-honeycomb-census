import GeometricMachineRows

namespace Census.Geometry.Recovery.Machine
open Set Edge

private theorem model_point_eq {k : Kind} {g : Motion} {a : Z3} (ha : a∈sites k)
    {p : Point} (eq : (g.toEquiv.symm p).val=coord k a) :
    g.toEquiv (placedSite k a ha)=p :=
  (congrArg g.toEquiv (show placedSite k a ha = g.toEquiv.symm p from Subtype.ext eq.symm)).trans (g.toEquiv.apply_symm_apply p)

structure Names {X : Family} (k : Kind) (g : Motion) (f : Flag X) (w : Row) : Prop where
  kind : f.kind=k
  copy : modelCopy f.cell k g
  good : valid k w
  base : (g.toEquiv.symm f.x).val=coord k w.root
  tips : ∀ i : Fin 3, (g.toEquiv.symm (f.neighbor i)).val=coord k (ray w i)

theorem has_name {X : Family} {f : Flag X} {k : Kind} {g : Motion} (fk : f.kind=k) (copy : modelCopy f.cell k g) :
    ∃ w, Names k g f w := by
  have origin := Edge.rep copy (fk ▸ flag_corner f)
  obtain ⟨x,hx,atx⟩ := origin
  have each (i : Fin 3) := Edge.rep copy (fk ▸ edge_corner f i)
  obtain ⟨p,hp,atp⟩ := each 0
  obtain ⟨q,hq,atq⟩ := each 1
  obtain ⟨r,hr,atr⟩ := each 2
  let w := Row.mk x p q r
  have goodSites (i : Fin 3) : ray w i∈sites k := by fin_cases i <;> assumption
  have hits (i : Fin 3) : g.toEquiv (placedSite k (ray w i) (goodSites i))=f.neighbor i := by fin_cases i <;> assumption
  refine ⟨w,⟨fk,copy,⟨hx,?_,?_⟩,congrArg Subtype.val ((g.toEquiv.apply_eq_iff_eq_symm_apply.mp atx).symm),?_⟩⟩
  · intro i
    refine List.mem_filter.mpr ⟨goodSites i,(edge_iff_distance k hx (goodSites i)).mpr ?_⟩
    rw [←g.metric,atx,hits]; exact f.edges i
  · intro i j eq
    apply f.separate
    rw [←hits i,←hits j]; exact congrArg g.toEquiv (Subtype.ext (congrArg (coord k) eq))
  · intro i; exact congrArg Subtype.val ((g.toEquiv.apply_eq_iff_eq_symm_apply.mp (hits i)).symm)

theorem Names.unique_row {X : Family} {k g} {f : Flag X} {b w : Row} (h : Names k g f b) (p : Names k g f w) : b=w := by
  have x := coord_inj k (h.base.symm.trans p.base)
  have n (i : Fin 3) := coord_inj k ((h.tips i).symm.trans (p.tips i))
  have a : b.first = w.first := n 0
  have c : b.second=w.second := n 1
  have d : b.third=w.third := n 2
  cases b; cases w; congr

theorem Names.unique_flag {X : Family} {k g} {f h : Flag X} {w : Row}
    (first : Names k g f w) (second : Names k g h w) : f=h := by
  have kind := first.kind.trans second.kind.symm
  have cell := first.copy.trans second.copy.symm
  have origin := g.toEquiv.symm.injective (Subtype.ext (first.base.trans second.base.symm))
  have n : f.neighbor=h.neighbor := funext (fun i => g.toEquiv.symm.injective (Subtype.ext ((first.tips i).trans (second.tips i).symm)))
  cases f; cases h; congr

theorem Names.metric {X : Family} {k g} {f : Flag X} {w : Row}
    (h : Names k g f w) (i j : Fin 3) : 81 * coshSq (f.neighbor i) (f.neighbor j) = (code k w i j : ℝ) := by
  have atN (t : Fin 3) := model_point_eq (List.mem_filter.mp (h.good.2.1 t)).1 (h.tips t)
  rw [← atN i,← atN j,g.metric,Edge.square]
  simp [code]

private theorem continuation {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w)
    (i : Fin 3) (ne : i≠0) :
    (g.toEquiv.symm ((Edge.next f).neighbor i)).val =
      coord k (result k w.root w.first (ray w i)) := by
  let y := ray w i
  let d := result k w.root w.first y
  have ah := h.good.1
  have bh := h.good.2.1 0
  have ch := h.good.2.1 i
  have bne : w.first ≠ y := fun e => ne (h.good.2.2 0 i e).symm
  have tests := of_decide_eq_true (checked ah bh ch bne)
  have atD : d ∈ around k w.first := tests.1
  have atd := List.mem_filter.mp atD
  have x := model_point_eq ah h.base
  have b := model_point_eq (List.mem_filter.mp bh).1 (h.tips 0)
  have c := model_point_eq (List.mem_filter.mp ch).1 (h.tips i)
  let P := g.toEquiv (placedSite k d atd.1)
  have good : Pick f.kind f.cell f.x (f.neighbor 0) (f.neighbor i) P := by
    refine ⟨h.kind ▸ ⟨g,h.copy,_,⟨d,atd.1,rfl⟩,rfl⟩,?_,?_,?_⟩
    · rw [←b,g.metric]; exact (edge_iff_distance k (List.mem_filter.mp bh).1 atd.1).mp atd.2
    · intro eq
      have deq := g.toEquiv.injective (eq.trans x.symm)
      exact tests.2.1 (coord_inj k (congrArg Subtype.val deq))
    · rw [←x,←b,←c]
      exact (transport g ..).mpr ((physicalTest ah (List.mem_filter.mp bh).1 (List.mem_filter.mp ch).1 atd.1).mp tests.2.2.1)
  have sole := unique_pick (flag_corner f) (edge_corner f 0) (edge_corner f i) (f.edges 0) (f.edges i)
    (fun eq => ne (f.separate eq).symm)
  have e := sole.unique ((Edge.across f).choice i ne) good
  rw [e]; exact congrArg Subtype.val (g.toEquiv.symm_apply_apply _)

theorem Names.zero {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) :
    Names k g (Edge.next f) (flip0 k w) := by
  have t := Edge.across f
  refine ⟨t.kind.trans h.kind,t.cell ▸ h.copy,inner_valid h.good 0,?_,?_⟩
  · rw [t.root]; exact h.tips 0
  · intro i; fin_cases i
    · change (g.toEquiv.symm ((Edge.next f).neighbor 0)).val=coord k w.root
      rw [t.head]; exact h.base
    · exact continuation h 1 (by decide)
    · exact continuation h 2 (by decide)

theorem Names.one {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) :
    Names k g (reorder (Equiv.swap 0 1) f) (flip1 w) := by
  refine ⟨h.kind,h.copy,inner_valid h.good 1,h.base,?_⟩
  intro i; fin_cases i
  · exact h.tips 1
  · exact h.tips 0
  · exact h.tips 2

theorem Names.two {X : Family} {k g} {f : Flag X} {w : Row} (h : Names k g f w) :
    Names k g (reorder (Equiv.swap 1 2) f) (flip2 w) := by
  refine ⟨h.kind,h.copy,inner_valid h.good 2,h.base,?_⟩
  intro i; fin_cases i
  · exact h.tips 0
  · exact h.tips 2
  · exact h.tips 1

#print axioms Names.zero
end Census.Geometry.Recovery.Machine
