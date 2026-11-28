import FlagStarPairMarks
import FlagStarComponent
import OneCapResidueGeo
import OneCapResidueAtlas

/-! Replay an arbitrary finite component of either one-cap endpoint. The
input is a finite row index, a row embedding into the certified rank table,
a tangent fan and a pair table of primitive integer columns. This interface
permits sharding by component without changing the geometric theorem. -/
namespace Census.OneCap.ResidueGeo
open Projective Geometry FlagVertexStars FlagStarArithmetic VertexConeCover KleinFlagSimplex
open EndpointContinuation FlagDevelopment.Models Set

variable {e : Fin 2} {a : Fin 4} {J : Type*}

structure Packet (e : Fin 2) (a : Fin 4) (J : Type*) where
  embed : J → ResidueData.Row e a
  injective : Function.Injective embed
  start : J
  next : J → Fin 4 → J
  edge : ∀ i r, embed (next i r) = ResidueData.nextRow (embed i) r
  coordinate : J → Fin 4 → Z4
  factor : J → Fin 4 → Int
  positive : ∀ i r, 0<factor i r
  columns : ∀ i r k, (placed (embed i)).corners r k = factor i r * coordinate i r k
  sep : J → J → Z4
  common : J → J → Fin 4 → Prop
  tip : ∀ i j, common i j a
  on : ∀ i j r, common i j r → coordinate i r = coordinate j r ∧
    (∑ k, sep i j k * coordinate i r k) = 0
  off : ∀ i j r, ¬common i j r → 0 < (∑ k, sep i j k * coordinate i r k) ∧
    (∑ k, sep i j k * coordinate j r k) < 0
  word : J → J → List (Fin 4)
  path : ∀ i j, (word i j).foldl ResidueData.nextRow (embed i) = embed j
  allowed : ∀ i j, ∀ r ∈ word i j, ¬common i j r
  cones : CoverTest (fun i => placed (embed i)) a

namespace Packet
variable (T : Packet e a J)
abbrev flag (i : J) := placed (T.embed i)

theorem evaluation (i : J) (l : Z4) (r : Fin 4) :
    atCorner (T.flag i) l r = T.factor i r * ∑ k, l k*T.coordinate i r k := by
  simp only [atCorner,flag,T.columns,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def marks (i j : J) : PairMarks (T.flag i) (T.flag j) a where
  row := T.sep i j
  shared := T.common i j
  tip := T.tip i j
  on r hr := by
    obtain ⟨same,on⟩ := T.on i j r hr
    refine ⟨?_,?_,?_⟩
    · intro k
      simp only [flag,T.columns,same]
      ring
    · rw [T.evaluation,on,mul_zero]
    · rw [T.evaluation,← same,on,mul_zero]
  off r hr := by
    have h := T.off i j r hr
    simp only [T.evaluation]
    exact ⟨mul_pos (T.positive i r) h.1,mul_neg_of_pos_of_neg (T.positive j r) h.2⟩

theorem apex_eq (i j : J) : (T.flag i).point (valid _) a = (T.flag j).point (valid _) a := by
  have m := ((T.marks i j).on a (T.tip i j)).1
  have eq (r : Fin 4) :
      hom ((T.flag i).point (valid _) a).val r = hom ((T.flag j).point (valid _) a).val r := by
    simp only [KleinFlagSimplex.Data.point_hom]
    have hi := (valid (T.embed i)).future a
    have hj := (valid (T.embed j)).future a
    exact (div_eq_div_iff (by exact_mod_cast hi.ne') (by exact_mod_cast hj.ne')).mpr (by exact_mod_cast m r)
  exact flat_inj (Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2)))

theorem embeddedWalk (i : J) (w : List (Fin 4)) :
    T.embed (FlagVertexStars.walk T.next i w) = w.foldl ResidueData.nextRow (T.embed i) := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih => simpa only [FlagVertexStars.walk,List.foldl_cons,T.edge] using ih (T.next i r)

noncomputable def component : Component (models e) a J where
  state i := ResidueData.state (T.embed i)
  frame i := (rankAtlas e a).frame (T.embed i)
  next := T.next
  states i r h := by rw [T.edge]; exact (rankAtlas e a).target _ _ h
  frames i r h := by rw [T.edge]; exact (rankAtlas e a).product _ _ h
  simplex := T.flag
  body i := body _
  side i := side _
  apex := (T.flag T.start).point (valid _) a
  apexZero i r := by
    rw [← T.apex_eq i T.start,KleinFlagSimplex.Data.side_point,if_neg r.property,zero_div]
  cover := T.cones
  clip i j := (T.marks i j).clip (valid _) (valid _)
  path := T.word
  allowed i j r hr eq := T.allowed i j r hr (eq ▸ T.tip i j)
  ends i j := T.injective ((T.embeddedWalk i _).trans (T.path i j))
  forced i j r hr := (T.marks i j).panel (valid _) (valid _) r (T.allowed i j r hr)
end Packet
#print axioms Packet.component
end Census.OneCap.ResidueGeo
