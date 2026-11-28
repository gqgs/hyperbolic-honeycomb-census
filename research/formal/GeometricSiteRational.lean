import GeometricSiteRootFrame
import GeometricRoundEdgeCount

/-! Every actual link has a *single* radius-three coordinate frame in which
all of its vertices are rational and a tetrahedral face is the reference
face of the external enumerator. -/
namespace Census.Geometry.Recovery.SiteSphere
open Machine Set
variable {X : Tiling} {o : Point}
def RationalPoint (v : Triple) : Prop := ∃ x y z : ℚ, v=((x:ℝ),(y:ℝ),(z:ℝ))

private theorem future (F : Triple →ₗ[ℝ] Triple) (orth : ∀ x y, dot (F x) (F y)=dot x y)
    (f : Geometry.Flag X.val) (one : RationalPoint (F (xyz3 f 0))) (two : RationalPoint (F (xyz3 f 1))) :
    RationalPoint (F (xyz3 f 2)) := by
  let a := F (xyz3 f 0)
  let b := F (xyz3 f 1)
  let c := F (xyz3 f 2)
  let g := gval (flagType f) 0 1
  let h := gval (flagType f) 0 2
  let k := gval (flagType f) 1 2
  have gs : dot a b=(g:ℝ) := (orth _ _).trans (xyz_dot _ _ _)
  have hs : dot a c=(h:ℝ) := (orth _ _).trans (xyz_dot _ _ _)
  have ks : dot b c=(k:ℝ) := (orth _ _).trans (xyz_dot _ _ _)
  have aa : dot a a=9 := (orth _ _).trans (xyz_norm _ _)
  have bb : dot b b=9 := (orth _ _).trans (xyz_norm _ _)
  have gram (u v w : Triple) : (triple u v w)^2 = dot u u*dot v v*dot w w+2*dot u v*dot u w*dot v w-
      dot u u*dot v w^2-dot v v*dot u w^2-dot w w*dot u v^2 := by simp [triple,cross,dot]; ring
  have square : (triple a b c)^2=(triple (xyz3 f 0) (xyz3 f 1) (xyz3 f 2))^2 := by
    rw [gram,gram]; simp only [a,b,c,orth]
  have vol := (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ((sq_abs _).trans (square.trans (sq_abs _).symm))
  rw [third_det] at vol
  obtain ⟨s,sv⟩ : ∃ s : Int, triple a b c=(s:ℝ) := by
    by_cases sign : 0≤triple a b c
    · exact ⟨_,(abs_of_nonneg sign).symm.trans vol⟩
    · exact ⟨-detSize f.kind,by push_cast; rw [abs_of_neg (lt_of_not_ge sign)] at vol; linarith only [vol]⟩
  have decomp (u v w : Triple) : (dot u u*dot v v-dot u v^2) • w =
      (dot v v*dot u w-dot u v*dot v w) • u+(dot u u*dot v w-dot u v*dot u w) • v+triple u v w • cross u v := by
    ext <;> simp [triple,cross,dot] <;> ring
  have eq := decomp a b c
  rw [gs,hs,ks,aa,bb,sv] at eq
  have denom : ∀ t : Fin 7, 0 < 81 - (gval t 0 1)^2 := by decide +kernel
  have nz : (81:ℝ)-(g:ℝ)^2≠0 := by exact_mod_cast (denom (flagType f)).ne'
  norm_num1 at eq
  have coord : c=(81-(g:ℝ)^2)⁻¹ • ((9*h-g*k:ℝ) • a+(9*k-g*h:ℝ) • b+(s:ℝ) • cross a b) := by
    rw [←eq,inv_smul_smul₀ nz]
  obtain ⟨a₀,a₁,a₂,ra⟩ := one
  obtain ⟨b₀,b₁,b₂,rb⟩ := two
  change a=((a₀:ℝ),(a₁:ℝ),(a₂:ℝ)) at ra
  change b=((b₀:ℝ),(b₁:ℝ),(b₂:ℝ)) at rb
  let U : ℚ := (81-(g:ℚ)^2)⁻¹
  let V : ℚ := 9*(h:ℚ)-g*k
  let W : ℚ := 9*(k:ℚ)-g*h
  refine ⟨U*(V*a₀+W*b₀+s*(a₁*b₂-a₂*b₁)),U*(V*a₁+W*b₁+s*(a₂*b₀-a₀*b₂)),
    U*(V*a₂+W*b₂+s*(a₀*b₁-a₁*b₀)),?_⟩
  change c=_
  rw [coord,ra,rb]
  ext <;> simp [cross,U,V,W]

theorem all_rational (root : AtSite X.val o) (ht : root.val.kind=.tetra)
    (u : AtSite X.val o) (i : Fin 3) : RationalPoint (registerFrame root.val (xyz3 u.val i)) := by
  let F := registerFrame root.val
  let Good (u : AtSite X.val o) := ∀ i, RationalPoint (F (xyz3 u.val i))
  have start : Good root := by
    intro j
    rw [show F=registerFrame root.val from rfl,register_at_root root.val ht]
    fin_cases j
    · exact ⟨1,2,2,by norm_num [canonical]⟩
    · exact ⟨2,1,2,by norm_num [canonical]⟩
    · exact ⟨2,2,1,by norm_num [canonical]⟩
  have forward (r : Fin 3) (v : AtSite X.val o) (good : Good v) : Good (siteMove r v) := by
    fin_cases r
    · exact fun j => good (Equiv.swap 0 1 j)
    · exact fun j => good (Equiv.swap 1 2 j)
    · let w := FacetRank.next v.val
      have p := FacetRank.step v.val
      have move (j : Fin 3) (hold : w.neighbor j=v.val.neighbor j) : xyz3 w j=xyz3 v.val j := by
        change direction w.x (w.neighbor j)=direction v.val.x (v.val.neighbor j)
        rw [p.root,hold]
      have a : RationalPoint (F (xyz3 w 0)) := (move 0 p.first) ▸ good 0
      have b : RationalPoint (F (xyz3 w 1)) := (move 1 p.second) ▸ good 1
      intro j
      change RationalPoint (F (xyz3 w j))
      fin_cases j
      · exact a
      · exact b
      · exact future F (register_metric root.val ht) w a b
  have invol (r : Fin 3) (v : AtSite X.val o) : siteMove r (siteMove r v)=v := by
    apply Subtype.ext
    fin_cases r
    · exact move_involutive (X:=X) 1 v.val
    · exact move_involutive (X:=X) 2 v.val
    · exact FacetRank.involution v.val
  have path {v w : AtSite X.val o} (p : SitePath v w) : Good v ↔ Good w := by
    induction p with
    | rel v w edge => obtain ⟨r,rfl⟩ := edge; exact ⟨forward r _,fun h => invol r v ▸ forward r _ h⟩
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  exact (path (physical_flags_at_site_connected root u)).mp start i

/-- Inventory supplies a tetrahedral anchor in any real link, and a single
orthogonal chart works for the entire connected site. -/
theorem rational_frame (ho : site X.val o) : ∃ root : AtSite X.val o, root.val.kind=.tetra ∧
    (∀ j, registerFrame root.val (xyz3 root.val j)=canonical j) ∧
    ∀ (u : AtSite X.val o) (j : Fin 3), RationalPoint (registerFrame root.val (xyz3 u.val j)) := by
  let cell := (X.property.incidence o ho .tetra).some.symm ⟨0,by decide⟩
  let root := atNode (X:=X) (o:=o) ⟨.tetra,cell⟩ (three cell.property.2).some
  exact ⟨root,rfl,register_at_root root.val rfl,all_rational root rfl⟩

#print axioms all_rational
#print axioms rational_frame
end Census.Geometry.Recovery.SiteSphere
