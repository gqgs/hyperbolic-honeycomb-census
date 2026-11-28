import WaterRegister
namespace Census.Waterman
open Geometry Set SiteSolids Projective

noncomputable def mid (p q : Point) : Point := ⟨⟨(p.val.x+q.val.x)/2,
  (p.val.y+q.val.y)/2,(p.val.z+q.val.z)/2⟩,by
    have a := p.property; have b := q.property
    unfold V.dot at a b ⊢
    nlinarith only [a,b,sq_nonneg (p.val.x-q.val.x),sq_nonneg (p.val.y-q.val.y),sq_nonneg (p.val.z-q.val.z)]⟩

theorem midLin (l : R4) (p q : Point) : linear l (hom (mid p q).val) =
    (linear l (hom p.val)+linear l (hom q.val))/2 := by simp [affineLinear,mid,V.dot]; ring
theorem midDot (n : V) (p q : Point) : n.dot (mid p q).val = (n.dot p.val+n.dot q.val)/2 := by
  simp [mid,V.dot]; ring
theorem midClosed {A : Cell} (ha : A ∈ family) {p q : Point} (hp : p ∈ A) (hq : q ∈ A) : mid p q ∈ A := by
  obtain ⟨us,f,rfl⟩ := ha
  rw [orbitDelaunay] at hp hq ⊢
  intro l bound; rw [midLin]; linarith only [hp l bound,hq l bound]

theorem midAvoid {A B : Cell} (ha : A ∈ family) (hb : B ∈ family) (ne : A ≠ B)
    (touch : (A ∩ B).Nonempty) {p q : Point} (hp : p ∈ A) (hq : q ∈ A) (out : p ∉ B ∨ q ∉ B) :
    mid p q ∉ B := by
  obtain ⟨⟨_,_,n,b,upper,eq⟩,_⟩ := (familyFaces A B ha hb ne).resolve_left touch.ne_empty
  intro bad
  have meet : mid p q ∈ A ∩ B := ⟨midClosed ha hp hq,bad⟩
  rw [eq] at meet
  have e := meet.2; rw [midDot] at e
  have p' : p ∈ A ∩ B := eq ▸ ⟨hp,by linarith only [e,upper p hp,upper q hq]⟩
  have q' : q ∈ A ∩ B := eq ▸ ⟨hq,by linarith only [e,upper p hp,upper q hq]⟩
  exact out.elim (fun h => h p'.2) (fun h => h q'.2)

noncomputable abbrev baseCell (f : Fin 56) := cell (motion physical) setup4.kind f
theorem baseMem (f : Fin 56) : baseCell f ∈ family := ⟨[],f,by simp [orbitCell,word,Frame.id,Motion.id]⟩
theorem originMem (f : Fin 56) : origin ∈ baseCell f := by
  change origin ∈ cell _ _ _; rw [cellHull]; exact fun l b => b _ (seed_zero physical f)

theorem inward (x : Point) : mid origin x ∈ region root := by
  apply (rootWindow _).mpr; intro u
  have eq : dot (castT u.val) (flat (mid origin x)) = dot (castT u.val) (flat x)/2 := by
    simp [mid,origin,flat,xyz,dot]; ring
  rw [eq]
  have cs := cauchy (castT u.val) (flat x)
  rw [normDir] at cs
  have sp : 7*dot (flat x) (flat x) < 1 := x.property
  by_contra! e
  have le : 2 ≤ dot (castT u.val) (flat x) := by linarith
  nlinarith only [cs,sp,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) le]

/-- A finite full star is exhaustive among all orbit cells through the root:
average strict witnesses inside a putative additional cell and move inward. -/
theorem rootCells (A : Cell) (ha : A ∈ family) (hr : origin ∈ A) : ∃ f, A = baseCell f := by
  by_contra! distinct
  have avoid (fs : List (Fin 56)) : ∃ p ∈ A, ∀ f ∈ fs, p ∉ baseCell f := by
    induction fs with
    | nil => exact ⟨origin,hr,by simp⟩
    | cons f fs ih =>
      have touch : (A ∩ baseCell f).Nonempty := ⟨origin,hr,originMem f⟩
      have fc := ((familyFaces _ _ ha (baseMem f) (distinct f)).resolve_left touch.ne_empty).1
      have outside : ∃ q ∈ A, q ∉ baseCell f := by
        by_contra! none
        exact fc.2.1 (inter_eq_left.mpr none)
      obtain ⟨q,hq,notin⟩ := outside
      obtain ⟨p,hp,old⟩ := ih
      refine ⟨mid p q,midClosed ha hp hq,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with e|eg
      · subst g; exact midAvoid ha (baseMem f) (distinct f) touch hp hq (.inr notin)
      · exact midAvoid ha (baseMem g) (distinct g) ⟨origin,hr,originMem g⟩ hp hq (.inl (old g eg))
  obtain ⟨p,hp,all⟩ := avoid (List.finRange 56)
  obtain ⟨f,hf⟩ := coversRoot _ (inward p)
  exact midAvoid ha (baseMem f) (distinct f) ⟨origin,hr,originMem f⟩ hr hp
    (.inr (all f (List.mem_finRange f))) hf

#print axioms rootCells
end Census.Waterman
