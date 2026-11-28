import OneCapCoarseAssembly

namespace Census.OneCap.Coarse
open Geometry Projective Set FlagVertexStars FlagStarArithmetic OneCap.ResidueGeo
variable {e : Fin 2} {a : Fin 4} {J : Type*} (T : Packet e a J)

private theorem common_point (i j : J) (r : Fin 4) (hr : T.common i j r) :
    (T.flag i).point (ResidueGeo.valid _) r = (T.flag j).point (ResidueGeo.valid _) r := by
  have m := ((T.marks i j).on r hr).1
  have eq (k : Fin 4) :
      hom ((T.flag i).point (ResidueGeo.valid _) r).val k = hom ((T.flag j).point (ResidueGeo.valid _) r).val k := by
    simp only [KleinFlagSimplex.Data.point_hom]
    exact (div_eq_div_iff (by exact_mod_cast ((ResidueGeo.valid (T.embed i)).future r).ne')
      (by exact_mod_cast ((ResidueGeo.valid (T.embed j)).future r).ne')).mpr (by exact_mod_cast m k)
  exact flat_inj (Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2)))

/-- Pair marks recover the exact closed intersection, including shared
edges and isolated vertices, as the hull of the common ranked vertices. -/
theorem flag_intersection (i j : J) :
    (T.flag i).body ∩ (T.flag j).body =
      hull ((T.flag i).point (ResidueGeo.valid _) '' {r | T.common i j r}) := by
  ext x
  constructor
  · rintro ⟨hl,hr⟩
    rw [(T.flag i).face_hull (ResidueGeo.valid _)]
    exact ⟨hl,fun r off => (((T.marks i j).panel (ResidueGeo.valid _) (ResidueGeo.valid _) r off).forces hl hr).2⟩
  · intro hx
    have left := ((T.flag i).face_hull (ResidueGeo.valid _) {r | T.common i j r}) ▸ hx
    refine ⟨left.1,?_⟩
    rw [(T.flag j).body_hull (ResidueGeo.valid _)]
    intro l bound
    exact hx l (by
      rintro _ ⟨r,hr,rfl⟩
      rw [common_point T i j r hr]
      exact bound _ (mem_range_self r))

/-- Distinct labels always have distinct closed flag bodies. Equality
would force the vertex opposite the first crossed panel onto that panel. -/
theorem flags_injective : Function.Injective (fun i : J => (T.flag i).body) := by
  intro i j same
  change (T.flag i).body = (T.flag j).body at same
  by_contra ne
  cases word : T.word i j with
  | nil =>
    have finishes := T.component.ends i j
    change FlagVertexStars.walk T.next i (T.word i j) = j at finishes
    rw [word] at finishes
    exact ne finishes
  | cons r w =>
    have used : r ∈ T.word i j := word ▸ List.mem_cons_self
    let p := (T.flag i).point (ResidueGeo.valid _) r
    have hl : p ∈ (T.flag i).body := (T.flag i).point_mem (ResidueGeo.valid _) r
    have hr : p ∈ (T.flag j).body := same ▸ hl
    have panel := (T.component.forced i j r used).forces hl hr
    exact ((T.flag i).point_on_panel (ResidueGeo.valid _) r r).mp panel rfl

#print axioms flag_intersection
#print axioms flags_injective
end Census.OneCap.Coarse
