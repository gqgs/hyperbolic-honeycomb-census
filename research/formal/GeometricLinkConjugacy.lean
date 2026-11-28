import GeometricLinkQuotient

/-! Dependence of the recovered subgroup on a naming of the physical site flags. -/
namespace Census.Geometry.Recovery.RootLink
open Machine
variable {X : Tiling} {o : Point} {L : Type*} {G : Graph L}

def rename (a b : Mark X o G) : Equiv.Perm L := a.e.symm.trans b.e

@[simp] theorem rename_apply (a b : Mark X o G) (u : AtSite X.val o) :
    rename a b (a.e u)=b.e u := by simp [rename]

theorem rename_mem (a b : Mark X o G) : rename a b ∈ Aut G := by
  constructor
  · intro r x
    obtain ⟨u,rfl⟩ := a.e.surjective x
    rw [←a.steps,rename_apply,rename_apply,b.steps]
  · intro x
    obtain ⟨u,rfl⟩ := a.e.surjective x
    rw [rename_apply,b.tags,a.tags]

@[simp] theorem label_rename (a b : Mark X o G) (x : L) :
    label b (rename a b x)=label a x := by
  obtain ⟨u,rfl⟩ := a.e.surjective x
  rw [rename_apply,label_e,label_e]

theorem ambient_conjugate (a b : Mark X o G) (s : Equiv.Perm L) :
    s∈ambient a ↔ (rename a b)*s*(rename a b)⁻¹∈ambient b := by
  let p := rename a b
  have hp : p∈Aut G := rename_mem a b
  constructor
  · intro h
    refine ⟨(Aut G).mul_mem ((Aut G).mul_mem hp h.1) ((Aut G).inv_mem hp),?_⟩
    intro x
    obtain ⟨y,rfl⟩ := p.surjective x
    change label b (p (s (p.symm (p y))))=label b (p y)
    rw [p.symm_apply_apply,label_rename,label_rename,h.2]
  · intro h
    have back : s=p⁻¹*(p*s*p⁻¹)*p := by group
    refine ⟨back ▸ (Aut G).mul_mem ((Aut G).mul_mem ((Aut G).inv_mem hp) h.1) hp,?_⟩
    intro x
    have e := h.2 (p x)
    change label b (p (s (p.symm (p x))))=label b (p x) at e
    rwa [p.symm_apply_apply,label_rename,label_rename] at e

#print axioms ambient_conjugate
end Census.Geometry.Recovery.RootLink
