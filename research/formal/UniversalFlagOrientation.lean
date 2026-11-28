import UniversalFlagSignData
import GeometricAmbientOrientation
import EndpointGeometricCongruence

/-! Orientation of the physical site and its ordered three metric neighbors.
The 32 rank transitions compare two quadruples in *one* source frame;
the common ambient frame preserves their normalized determinant product. -/
namespace Census.UniversalSite.FlagSign
open Geometry Geometry.Orientation Geometry.Recovery RegisterGauge RegisterMarks
open UniversalCell EndpointRegister EndpointContinuation FlagDevelopment.Models
open Machine

variable {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) {q : Fin p.n}

theorem placed (u : (system hp a).Lift q) :
    flagQuad (physicalFlag hp a u)=u.val.2.val ∘ localQuad (stateType u.val.1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem neighbor_product (u : (system hp a).Lift q) (r : Fin 4) :
    normVolume (flagQuad (physicalFlag hp a u)) *
    normVolume (flagQuad (physicalFlag hp a ((system hp a).rank q r u))) < 0 := by
  let k := key a r u.val.1
  let g : Motion := ⟨u.val.2.val,u.val.2.property⟩
  obtain ⟨src,_,dst⟩ := allowed hp a r u.val.1
  change source k=stateType u.val.1 at src
  change target k=stateType (a.rank r u.val.1) at dst
  rw [placed,placed]
  change normVolume (g.toEquiv ∘ localQuad (stateType u.val.1)) *
    normVolume (g.toEquiv ∘ (isometry k).val ∘ localQuad (stateType (a.rank r u.val.1))) < 0
  rw [←src,←dst,product_motion]
  exact local_product k

theorem alternates {q : Fin p.n} (dev : Develops hp a q) (elig : Eligible (family hp a q)) :
    Alternates (move (X:=⟨family hp a q,elig⟩)) flagColor := by
  let X : Tiling := ⟨family hp a q,elig⟩
  intro r f
  obtain ⟨u,rfl⟩ := physicalFlag_surjective hp a f
  have eq := EndpointLanguage.intrinsic_moves hp a dev elig u r
  have mov (f : Geometry.Flag X.val) : move (X:=X) r f=EndpointLanguage.physicalRank X r f := by
    fin_cases r <;> rfl
  rw [mov,←eq]
  let f := physicalFlag hp a u
  let h := physicalFlag hp a ((system hp a).rank q r u)
  have opp : normVolume (flagQuad f) * normVolume (flagQuad h) < 0 := neighbor_product hp a u r
  rcases mul_neg_iff.mp opp with ⟨fpos,hneg⟩|⟨fneg,hpos⟩
  · have hf := (normVolume_pos _).mp fpos
    have hh := mt (normVolume_pos _).mpr (not_lt.mpr hneg.le)
    change decide (0<volume (flagQuad h))= !decide (0<volume (flagQuad f))
    simp [hf,hh]
  · have hf := mt (normVolume_pos _).mpr (not_lt.mpr fneg.le)
    have hh := (normVolume_pos _).mp hpos
    change decide (0<volume (flagQuad h))= !decide (0<volume (flagQuad f))
    simp [hf,hh]

#print axioms neighbor_product
#print axioms alternates
end Census.UniversalSite.FlagSign
