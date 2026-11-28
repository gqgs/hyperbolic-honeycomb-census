import GeometricVertexFanOrbit

/-! Intrinsic identification of the five Gaussian shapes by the three
radius-three dot products, including both orders of the other two sides. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine
variable {X : Tiling} {o y : Point}

abbrev Key := Int × Int × Int
def key (g h k : Int) : Key := (min g h,max g h,k)
def keys (j : Fin 5) : Key := ![(8,8,8),(6,8,6),(6,7,6),(6,6,8),(6,6,7)] j
def keyOf (t : Fin 7) : Key := key (gval t 0 1) (gval t 0 2) (gval t 1 2)
def labelOf (t : Fin 7) : Fin 5 :=
  if keyOf t=keys 0 then 0 else if keyOf t=keys 1 then 1 else if keyOf t=keys 2 then 2 else
  if keyOf t=keys 3 then 3 else 4

theorem key_label (t : Fin 7) : keys (labelOf t)=keyOf t := by revert t; decide +kernel
theorem keys_inj : Function.Injective keys := by unfold Function.Injective; decide +kernel

private theorem recognize (k : Kind) : ∀ (t : Fin 7) (j : Fin 5), threeTypes k t=true →
    (9*gval t 1 2-gval t 0 1*gval t 0 2)*wedgeIm j=3*detSize k*wedgeRe j → j=labelOf t := by
  cases k <;> decide +kernel

theorem shape_metric (r u : Mark (X:=X) (o:=o) (y:=y)) : shape r u=labelOf (flagType u.val.val) := by
  let f := u.val.val
  let t := flagType f
  let j := shape r u
  obtain ⟨m,_,real,imag⟩ := (native_step r u).choose_spec
  change dot2 (ray r u 1) (ray r u 2)=m*wedgeRe j at real
  change det2 (ray r u 1) (ray r u 2)=m*wedgeIm j at imag
  have c := chart_forms (column u 0) (column r 1) (column u 1) (column u 2) (xyz_norm f 0) (xyz_norm _ _)
  rw [ray_column,ray_column,←common_tip r u,c.1] at real
  rw [ray_column,ray_column,←common_tip r u,c.2] at imag
  let D := 81-dot (column u 0) (column r 1)^2
  have dp : 0<D := by change 0<81-dot (column u 0) _^2; rw [common_tip r u]; exact referenceD r
  have ori : signed f=(detSize f.kind:ℝ) := ((abs_of_pos u.property.2).symm).trans (third_det f)
  change D*(9*dot (xyz3 f 1) (xyz3 f 2)-dot (xyz3 f 0) (xyz3 f 1)*dot (xyz3 f 0) (xyz3 f 2))=_ at real
  change D*(3*signed f)=_ at imag
  rw [xyz_dot,xyz_dot,xyz_dot] at real
  rw [ori] at imag
  have eq : D*((9*(gval t 1 2:ℝ)-gval t 0 1*gval t 0 2)*wedgeIm j-3*(detSize f.kind:ℝ)*wedgeRe j)=0 := by
    dsimp only [t]
    linear_combination (wedgeIm j:ℝ)*real-(wedgeRe j:ℝ)*imag
  exact recognize f.kind t j (triangle_metric f) (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left dp.ne'))

theorem label_swap {Y : Family} (f : Geometry.Flag Y) : labelOf (flagType (swapSides f))=labelOf (flagType f) := by
  apply keys_inj
  rw [key_label,key_label]
  have get (i j : Fin 3) : gval (flagType (swapSides f)) i j =
      gval (flagType f) (Equiv.swap (1:Fin 3) 2 i) (Equiv.swap 1 2 j) := by
    have e : dot (xyz3 (swapSides f) i) (xyz3 (swapSides f) j)=
        dot (xyz3 f (Equiv.swap 1 2 i)) (xyz3 f (Equiv.swap 1 2 j)) := rfl
    rw [xyz_dot,xyz_dot] at e; exact_mod_cast e
  have comm (t : Fin 7) : gval t 2 1=gval t 1 2 := by revert t; decide +kernel
  unfold keyOf
  rw [get,get,get]
  norm_num [Equiv.swap_apply_def,Fin.ext_iff]
  simp [key,min_comm,max_comm,comm]

/-- An orthogonal placement of the physical radius-three directions reads
exactly these integer keys in ordinary Cartesian coordinates. -/
theorem placed_key {Y : Family} (f : Geometry.Flag Y) (F : Triple→Triple)
    (orth : ∀ a b, dot (F a) (F b)=dot a b) :
    let a := F (xyz3 f 0); let b := F (xyz3 f 1); let c := F (xyz3 f 2)
    let g := dot a b; let h := dot a c
    let K := keys (labelOf (flagType f))
    (min g h,max g h,dot b c)=((K.1:ℝ),(K.2.1:ℝ),(K.2.2:ℝ)) := by
  simp only [orth,xyz_dot,key_label,keyOf,key,Int.cast_min,Int.cast_max]

#print axioms shape_metric
#print axioms placed_key
end Census.Geometry.Recovery.SiteSphere.VertexFan
