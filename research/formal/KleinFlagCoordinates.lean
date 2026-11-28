import KleinFlagSimplex
namespace Census.KleinFlagSimplex.Data
open Projective Geometry Set
variable (F : Data)

/-- Exact sign evaluation at a future homogeneous coordinate tuple. -/
theorem side_represents (r : Fin 4) (p : Point) (q : Z4)
    (rep : ∀ k, hom p.val k = (q k:ℝ)/q 3) :
    F.side r p = (imv F.adj q r:ℝ)/(q 3:ℝ) := by
  rw [F.side_as_linear,funext rep,linear_scale]
  simp [linear,imv]

theorem side_zero_of_dot (r : Fin 4) (p : Point) (q : Z4)
    (rep : ∀ k, hom p.val k = (q k:ℝ)/q 3) (zero : imv F.adj q r = 0) :
    F.side r p = 0 := by simp [F.side_represents r p q rep,zero]

theorem image_body (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (matchPoints : ∀ j, (P.motion v).toEquiv (F.point h j) = T.point t j) :
    (P.motion v).toEquiv '' F.body = T.body := by
  rw [F.body_hull h,T.body_hull t]
  simpa only [image_univ] using F.image_face_hull h t v univ (fun j _ => matchPoints j)

theorem images_of_columns (h : F.Valid) {T : Data} (t : T.Valid) {P : Placement} (v : P.Valid)
    (columns : ∀ j k : Fin 4, imv P.forward (F.corners j) k * T.corners j 3 =
      T.corners j k * imv P.forward (F.corners j) 3) :
    (P.motion v).toEquiv '' F.body = T.body ∧
    ∀ r, (P.motion v).toEquiv '' F.panel r = T.panel r := by
  have pts j := F.map_point h t v j j (columns j)
  exact ⟨F.image_body h t v pts,fun r => F.image_panel h t v r (fun j _ => pts j)⟩

#print axioms side_represents
#print axioms images_of_columns
end Census.KleinFlagSimplex.Data
