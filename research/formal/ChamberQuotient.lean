import KleinDevelopment
namespace Census.ChamberDevelopment
open Set Topology Geometry
variable {G : Type*} [Group G]

/-- One closed chamber with a group of developed motions. At a boundary point
the subgroup records the permitted changes of chamber label. -/
structure Atlas (G : Type*) [Group G] where
  body : Set Point
  action : G →* Equiv.Perm Point
  metric : ∀ g x y, coshSq (action g x) (action g y) = coshSq x y
  residue : body → Subgroup G
  fixes : ∀ p : body, ∀ h ∈ residue p, action h p.val = p.val

namespace Atlas
variable (A : Atlas G)
abbrev Piece := (_ : G) × A.body
def relation : Setoid A.Piece where
  r p q := p.2 = q.2 ∧ p.1⁻¹*q.1 ∈ A.residue p.2
  iseqv := by
    constructor
    · intro a; exact ⟨rfl,by simp⟩
    · rintro ⟨a,p⟩ ⟨b,q⟩ ⟨e,h⟩
      change p=q at e; subst q
      exact ⟨rfl,by simpa using (A.residue p).inv_mem h⟩
    · rintro ⟨a,p⟩ ⟨b,q⟩ ⟨c,r⟩ ⟨e,h⟩ ⟨e',k⟩
      change p=q at e; change q=r at e'; subst q; subst r
      exact ⟨rfl,by simpa [mul_assoc] using (A.residue p).mul_mem h k⟩
abbrev Space := Quotient A.relation
def includeAt (g : G) (x : A.body) : A.Space := Quotient.mk _ ⟨g,x⟩
theorem same {g h : G} {p q : A.body} :
    A.includeAt g p = A.includeAt h q ↔ p=q ∧ g⁻¹*h ∈ A.residue p := Quotient.eq

def motion (g : G) : Motion := ⟨A.action g,A.metric g⟩
noncomputable def homeo (g : G) : Point ≃ₜ Point :=
  ⟨A.action g,(A.motion g).continuous,(A.motion g).inv.continuous⟩

def develop : A.Space → Point := Quotient.lift (fun a : A.Piece => A.action a.1 a.2.val) (by
  rintro ⟨g,p⟩ ⟨h,q⟩ ⟨eq,r⟩
  change p=q at eq; subst q
  have fixed := A.fixes p (g⁻¹*h) r
  have push := congrArg (A.action g) fixed
  simpa [map_mul] using push.symm)
@[simp] theorem develop_include (g : G) (p : A.body) : A.develop (A.includeAt g p) = A.action g p.val := rfl

def fold : A.Space → A.body := Quotient.lift (fun p : A.Piece => p.2) (fun _ _ h => h.1)
@[simp] theorem fold_include (g : G) (p : A.body) : A.fold (A.includeAt g p)=p := rfl
theorem continuousInclude (g : G) : Continuous (A.includeAt g) := continuous_quotient_mk'.comp continuous_sigmaMk
theorem continuousFold : Continuous A.fold :=
  (continuous_sigma (fun _ => continuous_id)).quotient_lift _
theorem continuousDevelop : Continuous A.develop :=
  (continuous_sigma (fun g => (A.motion g).continuous.comp continuous_subtype_val)).quotient_lift _

def translate (g : G) : A.Space → A.Space := Quotient.lift (fun a : A.Piece => A.includeAt (g*a.1) a.2) (by
  intro a b h; exact A.same.mpr ⟨h.1,by simpa [mul_assoc] using h.2⟩)
@[simp] theorem translate_include (g h : G) (p : A.body) : A.translate g (A.includeAt h p) = A.includeAt (g*h) p := rfl
theorem continuousTranslate (g : G) : Continuous (A.translate g) :=
  (continuous_sigma (fun h => A.continuousInclude (g*h))).quotient_lift _
noncomputable def reindex (g : G) : A.Space ≃ₜ A.Space where
  toFun := A.translate g
  invFun := A.translate g⁻¹
  left_inv z := by induction z using Quotient.inductionOn with | _ a => rcases a with ⟨h,p⟩; exact congrArg (fun k => A.includeAt k p) (inv_mul_cancel_left g h)
  right_inv z := by induction z using Quotient.inductionOn with | _ a => rcases a with ⟨h,p⟩; exact congrArg (fun k => A.includeAt k p) (mul_inv_cancel_left g h)
  continuous_toFun := A.continuousTranslate _
  continuous_invFun := A.continuousTranslate _
theorem equivariant (g : G) (z : A.Space) : A.develop (A.reindex g z) = A.action g (A.develop z) := by
  induction z using Quotient.inductionOn with | _ a =>
    rcases a with ⟨h,p⟩; exact congrArg (fun k : Equiv.Perm Point => k p.val) (map_mul A.action g h)

def tube (g : G) (H : Subgroup G) (U : Set A.body) : Set A.Space :=
  {z | ∃ h ∈ H, ∃ p ∈ U, A.includeAt (g*h) p = z}

theorem inTube {g h : G} {H : Subgroup G} {U : Set A.body} (down : ∀ p ∈ U, A.residue p ≤ H) (q : A.body) :
    A.includeAt h q ∈ A.tube g H U ↔ q ∈ U ∧ g⁻¹*h ∈ H := by
  constructor
  · rintro ⟨k,hk,p,hp,e⟩
    obtain ⟨rfl,rel⟩ := A.same.mp e
    refine ⟨hp,?_⟩
    have m := H.mul_mem hk (down _ hp rel)
    simpa [mul_assoc] using m
  · rintro ⟨hq,hh⟩; exact ⟨g⁻¹*h,hh,q,hq,by simp⟩

theorem openTube {g : G} {H : Subgroup G} {U : Set A.body} (op : IsOpen U) (down : ∀ p ∈ U, A.residue p ≤ H) :
    IsOpen (A.tube g H U) := by
  apply isOpen_coinduced.mpr; apply isOpen_sigma_iff.mpr; intro h
  by_cases mem : g⁻¹*h ∈ H
  · convert op using 1
    ext p; exact (A.inTube down p).trans (and_iff_left mem)
  · convert isOpen_empty using 1
    ext p; exact (A.inTube down p).trans (by simp [mem])

/-- Finite wall incidence provides such neighborhoods: strict inequalities
stay strict on an open chamber neighborhood. -/
def Downward := ∀ p : A.body, ∃ U : Set A.body, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, A.residue q ≤ A.residue p

theorem hausdorff (down : A.Downward) : T2Space A.Space := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      rcases a with ⟨g,p⟩; rcases b with ⟨h,q⟩
      intro ne
      change A.includeAt g p ≠ A.includeAt h q at ne
      by_cases eq : p=q
      · subst q
        obtain ⟨U,op,mem,small⟩ := down p
        have ng : g⁻¹*h ∉ A.residue p := fun r => ne (A.same.mpr ⟨rfl,r⟩)
        refine ⟨A.tube g _ U,A.tube h _ U,A.openTube op small,A.openTube op small,
          (A.inTube small p).mpr ⟨mem,by simp⟩,(A.inTube small p).mpr ⟨mem,by simp⟩,?_⟩
        apply Set.disjoint_left.mpr
        intro z
        induction z using Quotient.inductionOn with | _ z =>
          rcases z with ⟨j,r⟩; intro xa xb
          have ga := ((A.inTube small r).mp xa).2
          have hb := ((A.inTube small r).mp xb).2
          apply ng; simpa [mul_assoc] using (A.residue p).mul_mem ga ((A.residue p).inv_mem hb)
      · obtain ⟨U,V,ou,ov,hu,hv,dis⟩ := t2_separation eq
        exact ⟨A.fold ⁻¹' U,A.fold ⁻¹' V,ou.preimage A.continuousFold,ov.preimage A.continuousFold,hu,hv,dis.preimage _⟩

#print axioms hausdorff
end Atlas
end Census.ChamberDevelopment
