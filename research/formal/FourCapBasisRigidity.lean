import FourCapPrimalEdges
import ChamberNearestKlein

/-! Rigidity of ambient motions fixing the Klein origin. All such motions
preserve the coordinate dot product throughout the open ball. The three
positive coordinate-axis neighbors therefore determine the motion globally. -/
namespace Census.FourCap
open Geometry FourCapPrimal

theorem dot_fixed_origin (g : Motion) (ho : g.toEquiv origin = origin) (p q : Point) :
    (g.toEquiv p).val.dot (g.toEquiv q).val = p.val.dot q.val := by
  have norm (x : Point) : (g.toEquiv x).val.dot (g.toEquiv x).val = x.val.dot x.val := by
    have h := g.metric origin x
    rw [ho] at h
    have formula (t : Point) : coshSq origin t = (1-7*t.val.dot t.val)⁻¹ := by
      simp [coshSq,origin,V.dot]
    rw [formula,formula,inv_inj] at h
    linarith
  have h := g.metric p q
  unfold coshSq at h
  rw [norm p,norm q] at h
  have den := mul_pos (sub_pos.mpr p.property) (sub_pos.mpr q.property)
  have sq := (div_left_inj' den.ne').mp h
  have a := ChamberNearest.Klein.mixedPositive (g.toEquiv p) (g.toEquiv q)
  have b := ChamberNearest.Klein.mixedPositive p q
  have e := (sq_eq_sq₀ a.le b.le).mp sq
  linarith

theorem neighbor_gram (g : Motion) (ho : g.toEquiv origin = origin)
    {a b d e : Fin 30} (ha : g.toEquiv (neighbor a) = neighbor d)
    (hb : g.toEquiv (neighbor b) = neighbor e) :
    Links.dot (linkRay d) (linkRay e) = Links.dot (linkRay a) (linkRay b) := by
  have h := dot_fixed_origin g ho (neighbor a) (neighbor b)
  rw [ha,hb] at h
  have scale (i j : Fin 30) : 576*(neighbor i).val.dot (neighbor j).val =
      (Links.dot (linkRay i) (linkRay j):ℝ) := by
    simp [neighbor,edgeV,V.dot,Links.dot]
    ring
  exact_mod_cast (scale d e).symm.trans ((congrArg (fun x : ℝ => 576*x) h).trans (scale a b))

private theorem basis_coord (p : Point) :
    (neighbor 0).val.dot p.val = 3/8*p.val.x ∧
    (neighbor 13).val.dot p.val = 3/8*p.val.y ∧
    (neighbor 14).val.dot p.val = 3/8*p.val.z := by
  have h0 : linkRay 0 = (-9,0,0) := by decide +kernel
  have h1 : linkRay 13 = (0,-9,0) := by decide +kernel
  have h2 : linkRay 14 = (0,0,-9) := by decide +kernel
  norm_num [neighbor,edgeV,V.dot,h0,h1,h2]

theorem basis_rigid (g h : Motion) (go : g.toEquiv origin = origin) (ho : h.toEquiv origin = origin)
    (hx : g.toEquiv (neighbor 0) = h.toEquiv (neighbor 0))
    (hy : g.toEquiv (neighbor 13) = h.toEquiv (neighbor 13))
    (hz : g.toEquiv (neighbor 14) = h.toEquiv (neighbor 14)) : g.toEquiv = h.toEquiv := by
  let m := g.then h.inv
  have fix (a : Point) (e : g.toEquiv a = h.toEquiv a) : m.toEquiv a = a :=
    h.toEquiv.symm_apply_eq.mpr e
  have mo := fix origin (go.trans ho.symm)
  have axis (a : Fin 30) (e : g.toEquiv (neighbor a) = h.toEquiv (neighbor a)) (p : Point) :
      (neighbor a).val.dot (m.toEquiv p).val = (neighbor a).val.dot p.val := by
    have b := dot_fixed_origin m mo (neighbor a) p
    rw [fix _ e] at b
    exact b
  apply Equiv.ext
  intro p
  have x := axis 0 hx p
  have y := axis 13 hy p
  have z := axis 14 hz p
  rw [(basis_coord _).1,(basis_coord _).1] at x
  rw [(basis_coord _).2.1,(basis_coord _).2.1] at y
  rw [(basis_coord _).2.2,(basis_coord _).2.2] at z
  have fixed : m.toEquiv p = p := by
    apply flat_inj
    exact Prod.ext (by change (m.toEquiv p).val.x = p.val.x; linarith only [x])
      (Prod.ext (by change (m.toEquiv p).val.y = p.val.y; linarith only [y])
        (by change (m.toEquiv p).val.z = p.val.z; linarith only [z]))
  exact h.toEquiv.symm_apply_eq.mp fixed

#print axioms dot_fixed_origin
#print axioms basis_rigid
end Census.FourCap
