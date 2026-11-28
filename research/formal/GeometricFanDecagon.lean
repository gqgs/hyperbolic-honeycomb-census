import GeometricSiteFanCounts

/-! A rational ten-direction stencil detects every open positive sector of
slope at least 3/4. All gaps of the stencil are strictly smaller. Aligning
one stencil ray to a sector wall leaves at most nine interior witnesses. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
abbrev P2 := ℝ × ℝ
def det2 (u v : P2) : ℝ := u.1*v.2-u.2*v.1
def dot2 (u v : P2) : ℝ := u.1*v.1+u.2*v.2
def grid (i : Fin 10) : P2 := match i.val with
  | 0 => (100,0) | 1 => (81,59) | 2 => (31,95) | 3 => (-31,95) | 4 => (-81,59)
  | 5 => (-100,0) | 6 => (-81,-59) | 7 => (-31,-95) | 8 => (31,-95) | _ => (81,-59)

theorem grid_next (u : P2) (ne : u≠0) : ∃ j : Fin 10,
    0<det2 u (grid j) ∧ 4*det2 u (grid j)<3*dot2 u (grid j) := by
  rcases u with ⟨x,y⟩
  by_cases zero : y=0
  · subst y
    have h : x≠0 := fun h => ne (Prod.ext h rfl)
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨6,by norm_num [grid,det2,dot2]; constructor <;> linarith⟩
    · exact ⟨1,by norm_num [grid,det2,dot2]; constructor <;> linarith⟩
  rcases lt_or_gt_of_ne zero with down|up
  · by_cases h6 : 0<((-59:ℝ)*x-(-81:ℝ)*y)
    · refine ⟨6,?_⟩
      norm_num [grid,det2,dot2] at *
      constructor <;> linarith
    · by_cases h7 : 0<((-95:ℝ)*x-(-31:ℝ)*y)
      · refine ⟨7,?_⟩
        norm_num [grid,det2,dot2] at *
        constructor <;> linarith
      · by_cases h8 : 0<((-95:ℝ)*x-(31:ℝ)*y)
        · refine ⟨8,?_⟩
          norm_num [grid,det2,dot2] at *
          constructor <;> linarith
        · by_cases h9 : 0<((-59:ℝ)*x-(81:ℝ)*y)
          · refine ⟨9,?_⟩
            norm_num [grid,det2,dot2] at *
            constructor <;> linarith
          · refine ⟨0,?_⟩
            norm_num [grid,det2,dot2] at *
            constructor <;> linarith
  · by_cases h1 : 0<((59:ℝ)*x-(81:ℝ)*y)
    · refine ⟨1,?_⟩
      norm_num [grid,det2,dot2] at *
      constructor <;> linarith
    · by_cases h2 : 0<((95:ℝ)*x-(31:ℝ)*y)
      · refine ⟨2,?_⟩
        norm_num [grid,det2,dot2] at *
        constructor <;> linarith
      · by_cases h3 : 0<((95:ℝ)*x-(-31:ℝ)*y)
        · refine ⟨3,?_⟩
          norm_num [grid,det2,dot2] at *
          constructor <;> linarith
        · by_cases h4 : 0<((59:ℝ)*x-(-81:ℝ)*y)
          · refine ⟨4,?_⟩
            norm_num [grid,det2,dot2] at *
            constructor <;> linarith
          · refine ⟨5,?_⟩
            norm_num [grid,det2,dot2] at *
            constructor <;> linarith

theorem grid_hits (a b : P2) (acute : 0<dot2 a b) (wide : 3*dot2 a b≤4*det2 a b) :
    ∃ j : Fin 10, 0<det2 a (grid j) ∧ 0<det2 (grid j) b := by
  have ne : a≠0 := fun z => by simpa [z,dot2] using acute
  obtain ⟨j,left,gap⟩ := grid_next a ne
  let d := grid j
  have dp : 0<dot2 a d := by dsimp [d]; linarith
  have id : (dot2 a a)*det2 d b=dot2 a d*det2 a b-det2 a d*dot2 a b := by simp [dot2,det2]; ring
  have p := mul_lt_mul_of_pos_right gap acute
  have q := mul_le_mul_of_nonneg_left wide dp.le
  have good : 0<dot2 a a*det2 d b := by rw [id]; dsimp [d] at *; linarith only [p,q]
  have sq : 0≤dot2 a a := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact ⟨j,left,pos_of_mul_pos_right good sq⟩

#print axioms grid_hits
end Census.Geometry.Recovery.SiteSphere.VertexFan
