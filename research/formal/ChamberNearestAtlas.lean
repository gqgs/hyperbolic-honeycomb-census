import ChamberDevelopment
import ChamberNearest
import ChamberNearestKlein

/-! Distance ties for a developed reflection atlas. Finite search windows
and uniqueness of the chamber representative follow from development. -/
namespace Census.ChamberDevelopment.Atlas
open Set Geometry ChamberNearest

variable {G I : Type*} [Group G] (A : Atlas G)

/-- Every center in the fundamental chamber has precisely the indicated
parabolic orbit as its minimizing sites, including centers on lower-dimensional
strata. The wall functions and inequalities are those of the supplied geometric
reflections. -/
theorem nearestOrbit (seed : A.body) [PreconnectedSpace A.body] (cp : IsCompact A.body)
    (data : A.LocalData) (joins : A.ConnectedLabels) (D : Data Point I)
    (bodyEq : A.body = D.chamber) (scoreEq : D.score = coshSq)
    (gens : ∀ i, ∃ g, A.action g = D.reflect i)
    (o : Point) (interior : ∀ i, 0 < D.gap i o) {c : Point} (hc : c ∈ A.body) :
    let S := range (fun g => A.action g seed.val)
    {y ∈ S | ∀ z ∈ S, coshSq c y ≤ coshSq c z} = D.atOrbit c seed.val := by
  let v := fun g => A.action g seed.val
  have hs : seed.val ∈ range v := ⟨1,by simp [v]⟩
  have stable : ∀ i y, y ∈ range v → D.reflect i y ∈ range v := by
    rintro i _ ⟨g,rfl⟩
    obtain ⟨r,er⟩ := gens i
    exact ⟨r*g,by simp [v,← er]⟩
  have unique : ∀ y ∈ range v, y ∈ D.chamber → y=seed.val := by
    rintro _ ⟨g,rfl⟩ h
    let t : A.body := ⟨v g,bodyEq.symm ▸ h⟩
    have he : A.action g seed.val = A.action 1 t.val := by simp [t,v]
    exact congrArg Subtype.val ((A.fundamental seed cp data joins).mp he).1.symm
  have proper (R : ℝ) : {y ∈ range v | D.score o y ≤ R}.Finite := by
    rw [scoreEq]
    apply ChamberNearest.Klein.properMarked (fun g => A.action g '' A.body) v
    · intro g
      exact ⟨seed.val,seed.property,rfl⟩
    · exact A.locallyFinite seed cp data joins
  simpa only [scoreEq] using D.nearestSet (range v) seed.val o hs stable unique interior proper
    (bodyEq ▸ hc : c ∈ D.chamber)

/-- Equivariance for orbit sites at arbitrary centers; this transports
the chamber certificate independently of the word chosen to reach a center. -/
theorem imageNearest (seed : Point) (g : G) (c : Point) :
    let S := range (fun h => A.action h seed)
    let N := fun (p : Point) => {y ∈ S | ∀ z ∈ S, coshSq p y ≤ coshSq p z}
    A.action g '' N c = N (A.action g c) := by
  let S := range (fun h => A.action h seed)
  have maps (h : G) (y : Point) (hy : y ∈ S) : A.action h y ∈ S := by
    obtain ⟨k,rfl⟩ := hy
    exact ⟨h*k,by simp⟩
  ext y
  constructor
  · rintro ⟨x,⟨hx,best⟩,rfl⟩
    refine ⟨maps g x hx,?_⟩
    intro z hz
    have b := best (A.action g⁻¹ z) (maps g⁻¹ z hz)
    rw [A.metric g]
    have e : coshSq c (A.action g⁻¹ z) = coshSq (A.action g c) z := by
      simpa using (A.metric g c (A.action g⁻¹ z)).symm
    exact b.trans e.le
  · rintro ⟨hy,best⟩
    refine ⟨A.action g⁻¹ y,⟨maps g⁻¹ y hy,?_⟩,by simp⟩
    intro z hz
    have b := best (A.action g z) (maps g z hz)
    rw [A.metric g] at b
    have e : coshSq c (A.action g⁻¹ y) = coshSq (A.action g c) y := by
      simpa using (A.metric g c (A.action g⁻¹ y)).symm
    exact e.le.trans b

#print axioms imageNearest
#print axioms nearestOrbit
end Census.ChamberDevelopment.Atlas
