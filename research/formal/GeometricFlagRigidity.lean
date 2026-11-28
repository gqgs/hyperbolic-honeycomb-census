import GeometricFlagRecovery
import ChamberNearestKlein

/-! An ordered physical flag determines an ambient motion. Its four
model corners have a common squared radius and are affinely independent.
Both assertions hold in all three prototypes, at every choice of root. -/
namespace Census.Geometry.Recovery

private def diff (a b : Z3) : Z3 := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
private def det (u v w : Z3) : Int :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
  u.2.1*(v.1*w.2.2-v.2.2*w.1) + u.2.2*(v.1*w.2.1-v.2.1*w.1)
private def neighbors (k : Kind) (a : Z3) := (sites k).filter (edge k a)
private def vertex (k : Kind) (a : Z3) (i : Fin 3) := (neighbors k a)[i.val]?.getD a
private def ray (k : Kind) (a : Z3) (i : Fin 3) := diff (vertex k a i) a

private theorem raw (k : Kind) : (sites k).all (fun a =>
    decide (det (ray k a 0) (ray k a 1) (ray k a 2) ≠ 0 ∧
      ∀ i : Fin 3, vertex k a i ∈ neighbors k a)) = true := by cases k <;> decide +kernel
private theorem tripod (k : Kind) {a : Z3} (ha : a ∈ sites k) :
    det (ray k a 0) (ray k a 1) (ray k a 2) ≠ 0 ∧
    ∀ i : Fin 3, vertex k a i ∈ neighbors k a :=
  of_decide_eq_true (List.all_eq_true.mp (raw k) a ha)

private def pair (b : Z3) (p : V) := (b.1:ℝ)*p.x + (b.2.1:ℝ)*p.y + (b.2.2:ℝ)*p.z
private theorem separates {u v w : Z3} (nz : det u v w ≠ 0) {p : V}
    (a : pair u p=0) (b : pair v p=0) (c : pair w p=0) : p=⟨0,0,0⟩ := by
  have n : (det u v w:ℝ) ≠ 0 := by exact_mod_cast nz
  have x : (det u v w:ℝ)*p.x = 0 := by
    push_cast [det]
    simp only [pair] at a b c
    linear_combination (v.2.1*w.2.2-v.2.2*w.2.1)*a +
      (w.2.1*u.2.2-w.2.2*u.2.1)*b + (u.2.1*v.2.2-u.2.2*v.2.1)*c
  have y : (det u v w:ℝ)*p.y = 0 := by
    push_cast [det]
    simp only [pair] at a b c
    linear_combination (v.2.2*w.1-v.1*w.2.2)*a +
      (w.2.2*u.1-w.1*u.2.2)*b + (u.2.2*v.1-u.1*v.2.2)*c
  have z : (det u v w:ℝ)*p.z = 0 := by
    push_cast [det]
    simp only [pair] at a b c
    linear_combination (v.1*w.2.1-v.2.1*w.1)*a +
      (w.1*u.2.1-w.2.1*u.1)*b + (u.1*v.2.1-u.2.1*v.1)*c
  cases p
  congr
  · exact (mul_eq_zero.mp x).resolve_left n
  · exact (mul_eq_zero.mp y).resolve_left n
  · exact (mul_eq_zero.mp z).resolve_left n

private theorem from_dots (k : Kind) {a : Z3} (ha : a ∈ sites k) (p : V)
    (h : ∀ b ∈ neighbors k a, p.dot (coord k b)=p.dot (coord k a)) : p=⟨0,0,0⟩ := by
  have ray_zero (i : Fin 3) : pair (ray k a i) p=0 := by
    have eq := h (vertex k a i) ((tripod k ha).2 i)
    unfold V.dot coord at eq
    field_simp [(denomPositive k).ne'] at eq
    push_cast [ray,pair,diff]
    linear_combination eq
  exact separates (tripod k ha).1 (ray_zero 0) (ray_zero 1) (ray_zero 2)

private theorem norm_seed (k : Kind) {b : Z3} (hb : b ∈ sites k) :
    (placedSite k b hb).val.dot (placedSite k b hb).val = rad k :=
  (seedBounds k ⟨b,hb,rfl⟩).1

private theorem equal_distance {k : Kind} {a b : Z3} (ha : a ∈ sites k) (hb : b ∈ sites k)
    (x : Point) (h : coshSq x (placedSite k b hb) = coshSq x (placedSite k a ha)) :
    x.val.dot (coord k b) = x.val.dot (coord k a) := by
  unfold coshSq at h
  rw [norm_seed k hb,norm_seed k ha] at h
  have pos := sub_pos.mpr (placedSite k a ha).property
  rw [norm_seed k ha] at pos
  have sq := (div_left_inj' (mul_pos (sub_pos.mpr x.property) pos).ne').mp h
  have eq := (sq_eq_sq₀ (ChamberNearest.Klein.mixedPositive x (placedSite k b hb)).le
    (ChamberNearest.Klein.mixedPositive x (placedSite k a ha)).le).mp sq
  change 1-7*x.val.dot (coord k b)=1-7*x.val.dot (coord k a) at eq
  linarith only [eq]

private theorem norm_fixed {g : Motion} (h : g.toEquiv origin=origin) (p : Point) :
    (g.toEquiv p).val.dot (g.toEquiv p).val = p.val.dot p.val := by
  have e := g.metric origin p
  rw [h] at e
  have form (q : Point) : coshSq origin q = (1-7*q.val.dot q.val)⁻¹ := by
    simp [coshSq,origin,V.dot]
  rw [form,form,inv_inj] at e
  linarith only [e]

/-- Fixing the model root corner and each of its three metric neighbors
pointwise fixes the entire ambient Klein ball. -/
theorem model_rigid (k : Kind) {a : Z3} (ha : a ∈ sites k) (g : Motion)
    (fixA : g.toEquiv (placedSite k a ha)=placedSite k a ha)
    (fixN : ∀ b (hb : b∈neighbors k a),
      g.toEquiv (placedSite k b (List.mem_filter.mp hb).1) = placedSite k b (List.mem_filter.mp hb).1) :
    g.toEquiv = Equiv.refl Point := by
  have centers (b : Z3) (hb : b ∈ sites k) :
      coshSq origin (placedSite k b hb) = (1-7*rad k)⁻¹ := by
    unfold coshSq
    rw [norm_seed k hb]
    simp [origin,V.dot]
  have fo : g.toEquiv origin = origin := by
    apply Subtype.ext
    apply from_dots k ha
    intro b hb
    have eq₁ := g.metric origin (placedSite k b (List.mem_filter.mp hb).1)
    have eq₂ := g.metric origin (placedSite k a ha)
    rw [fixN b hb,centers] at eq₁
    rw [fixA,centers] at eq₂
    exact equal_distance ha (List.mem_filter.mp hb).1 _ (eq₁.trans eq₂.symm)
  apply Equiv.ext
  intro p
  have matchDot (b : Z3) (hb : b ∈ sites k)
      (fix : g.toEquiv (placedSite k b hb)=placedSite k b hb) :
      (g.toEquiv p).val.dot (coord k b)=p.val.dot (coord k b) := by
    have e := g.metric p (placedSite k b hb)
    rw [fix] at e
    unfold coshSq at e
    rw [norm_fixed fo] at e
    have sq := (div_left_inj' (mul_pos (sub_pos.mpr p.property)
      (sub_pos.mpr (placedSite k b hb).property)).ne').mp e
    have t := (sq_eq_sq₀ (ChamberNearest.Klein.mixedPositive (g.toEquiv p) _).le
      (ChamberNearest.Klein.mixedPositive p _).le).mp sq
    change 1-7*(g.toEquiv p).val.dot (coord k b) = 1-7*p.val.dot (coord k b) at t
    linarith only [t]
  let d := difference (g.toEquiv p).val p.val
  have zero (b : Z3) (h : (g.toEquiv p).val.dot (coord k b)=p.val.dot (coord k b)) :
      d.dot (coord k b) = 0 := by
    simp only [V.dot] at h
    dsimp [d,difference,V.dot]
    linear_combination h
  have eq := from_dots k ha d (fun b hb =>
    (zero b (matchDot b _ (fixN b hb))).trans (zero a (matchDot a ha fixA)).symm)
  have x := congrArg V.x eq
  have y := congrArg V.y eq
  have z := congrArg V.z eq
  apply Subtype.ext
  cases h₁ : (g.toEquiv p).val with | mk u v w =>
    cases h₂ : p.val with | mk l m n =>
      simp only [d,difference,h₁,h₂,sub_eq_zero] at x y z
      change V.mk u v w = p.val
      rw [h₂,x,y,z]

/-- Any physical flag has trivial pointwise stabilizer in the entire
ambient motion group, including orientation-reversing motions. -/
theorem four_point_rigid {X : Family} (f : Flag X) (g : Motion) (fixed : g.toEquiv f.x=f.x)
    (tips : ∀ i, g.toEquiv (f.neighbor i)=f.neighbor i) :
    g.toEquiv = Equiv.refl Point := by
  obtain ⟨s,copy,⟨y,⟨a,ha,hy⟩,yx⟩,others⟩ := f.cornerFrame
  have ey : y=placedSite f.kind a ha := Subtype.ext hy
  subst y
  have cx : corner f.kind f.cell f.x := ⟨s,copy,_,⟨a,ha,rfl⟩,yx⟩
  let N := Neighbors f.kind f.cell f.x
  let nbr (i : Fin 3) : N := ⟨f.neighbor i,⟨s,copy,others i⟩,f.edges i⟩
  have inj : Function.Injective nbr := fun _ _ eq => f.separate (congrArg Subtype.val eq)
  let e := (three cx).some
  have sur := (Finite.injective_iff_surjective).mp (e.symm.injective.comp inj)
  let m := (s.then g).then s.inv
  have fixes (z : Point) (hz : g.toEquiv (s.toEquiv z) = s.toEquiv z) : m.toEquiv z=z := by
    change s.toEquiv.symm (g.toEquiv (s.toEquiv z)) = z
    simp [hz]
  have mfix := model_rigid f.kind ha m (fixes _ (by rw [yx]; exact fixed)) (by
    intro b hb
    let z := placedSite f.kind b (List.mem_filter.mp hb).1
    apply fixes
    have cz : corner f.kind f.cell (s.toEquiv z) := ⟨s,copy,z,⟨b,(List.mem_filter.mp hb).1,rfl⟩,rfl⟩
    have dist : coshSq f.x (s.toEquiv z)=64 := by
      rw [← yx,s.metric]
      exact (edge_iff_distance _ ha (List.mem_filter.mp hb).1).mp (List.mem_filter.mp hb).2
    let v : N := ⟨_,cz,dist⟩
    obtain ⟨i,hi⟩ := sur (e.symm v)
    have p := congrArg Subtype.val (e.symm.injective hi)
    change f.neighbor i = s.toEquiv z at p
    rw [← p]
    exact tips i)
  apply Equiv.ext
  intro p
  have eq := congrArg (fun t : Point ≃ Point => t (s.toEquiv.symm p)) mfix
  change s.toEquiv.symm (g.toEquiv (s.toEquiv (s.toEquiv.symm p)))=s.toEquiv.symm p at eq
  simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_eq] using eq

theorem flag_rigid {X : Family} (f : Flag X) (g : Motion) (h : Matches g f f) :
    g.toEquiv=Equiv.refl Point :=
  four_point_rigid f g h.2.2.1 h.2.2.2

/-- The root and its three ordered neighbors determine the motion even when
no equality between the two cell images has yet been proved. -/
theorem four_point_unique {X : Family} (f : Flag X) {g s : Motion}
    (root : g.toEquiv f.x=s.toEquiv f.x)
    (tips : ∀ i, g.toEquiv (f.neighbor i)=s.toEquiv (f.neighbor i)) : g=s := by
  let m := g.then s.inv
  have back (p : Point) (eq : g.toEquiv p=s.toEquiv p) : m.toEquiv p=p :=
    s.toEquiv.symm_apply_eq.mpr eq
  have fixed := four_point_rigid f m (back _ root) (fun i => back _ (tips i))
  have eq : g.toEquiv = s.toEquiv := by
    apply Equiv.ext
    intro p
    exact s.toEquiv.symm_apply_eq.mp (congrArg (fun t : Point ≃ Point => t p) fixed)
  cases g; cases s; congr

theorem motion_unique {X : Family} {f h : Flag X} {g s : Motion}
    (u : Matches g f h) (v : Matches s f h) : g=s := by
  exact four_point_unique f (u.2.2.1.trans v.2.2.1.symm)
    (fun i => (u.2.2.2 i).trans (v.2.2.2 i).symm)

#print axioms four_point_rigid
#print axioms four_point_unique
#print axioms flag_rigid
#print axioms motion_unique

#print axioms model_rigid
end Census.Geometry.Recovery
