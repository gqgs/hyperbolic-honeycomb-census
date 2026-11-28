import RegisterPhysicalPredicates
import RegisterMarkGeometry

/-! Sound interpretation of the finite frame, vertex, support and route
tests. All physical placements are obtained from checked integer matrices.
The resulting graph is definitionally indexed by the state-marking graph. -/
namespace Census.RegisterPhysical
open RegisterMarks RegisterGauge Projective OneCap.ResidueData FlagTemplateGeometry KleinFlagSimplex
set_option maxRecDepth 50000

private theorem gram_eq (A : M4) (i j) : gram4 A i j = gram A i j := by
  simp only [gram4,fourSum,gram,Fin.sum_univ_four,rawWeight,weight]
private theorem mul_eq (A B : M4) (i j) : mul4 A B i j = prod A B i j := by
  simp only [mul4,fourSum,prod,Fin.sum_univ_four]

def place (g : Graph) (d : Packet) (i : g.Row) : Placement :=
  let A := mat d i
  let f := gram4 A 3 3
  ⟨A,back A,f,49*f,7*f⟩

variable (g : Graph) (d : Packet) (all : ∀ i, ok g d i = true)
include all
private theorem checks (i : g.Row) : frameOK (mat d i)=true ∧ rowOK g d i=true ∧
    geoOK g d i=true ∧ pathOK g d i=true := by
  simpa only [ok,Bool.and_eq_true,and_assoc] using all i

theorem place_valid (i : g.Row) : (place g d i).Valid := by
  have h := (checks g d all i).1
  simp only [frameOK,Bool.and_eq_true,testSim,decide_eq_true_eq,gram_eq,mul_eq] at h
  obtain ⟨⟨⟨fp,ff,fg⟩,ip,ifut,ig⟩,np,l,r⟩ := h
  simp only [place,gram_eq]
  exact ⟨⟨fp,fg,ff⟩,⟨ip,ig,ifut⟩,np,l,r⟩

private theorem rows (i : g.Row) : 
  id d i g.omitted = id d (0 : g.Row) g.omitted ∧
  (∀ r, step g d i r = g.next i r) ∧
  (∀ r, r ≠ g.omitted →
    let j := step g d i r
    step g d j r = i ∧ (∀ t, id d i t = id d j t ↔ t ≠ r) ∧ 0 < scale d i r ∧
      ∀ s t, mul4 (mat d i) (RegisterGauge.matrixAt (RegisterGauge.index (tag g i) r (tag g j))) s t =
        scale d i r * mat d j s t) ∧
  ∀ r, 0 < factor d i r ∧ ∀ h, fourSum (fun k => mat d i h k *
    OneCap.Bulk.inputCorner (RegisterGauge.representative (tag g i)) r k) =
      factor d i r * point d r (id d i r) h :=
  of_decide_eq_true (checks g d all i).2.1
private theorem support (i : g.Row) : ∀ r (v : Pid d r),
  if id d i r = v then OneCap.Bulk.eval4 (score d i) (point d r v) = height d r v
  else OneCap.Bulk.eval4 (score d i) (point d r v) < height d r v :=
  of_decide_eq_true (checks g d all i).2.2.1
private theorem routes (i : g.Row) : ∀ m : Fin 16, OneCap.Bulk.has m g.omitted = true →
  (route d i m).foldl (step g d) i = anchor g d (faceKey d i m) ∧
  ∀ r ∈ route d i m, OneCap.Bulk.has m r = false :=
  of_decide_eq_true (checks g d all i).2.2.2

omit all in
private theorem corners : ∀ (t : Fin 7) (r h : Fin 4),
    OneCap.Bulk.inputCorner (representative t) r h = (proto t).corners r h := by decide +kernel
omit all in
private theorem value4 (l p : Z4) : FlagSupportRoutes.value l p = OneCap.Bulk.eval4 l p := by
  simp only [FlagSupportRoutes.value,OneCap.Bulk.eval4,fourSum,Fin.sum_univ_four]

private def number {n : Fin 4 → Nat} (v : (r : Fin 4) → Option (Fin (n r))) :=
  OneCap.Bulk.pack4Nat (fun r => (v r).elim 0 (fun i => i.val+1))
omit all in
private theorem key_eq (i : g.Row) (m : Mask) :
    number (FlagTemplateGeometry.key (id d) i m) = faceKey d i (OneCap.Bulk.bitsOf m) := by
  apply congrArg OneCap.Bulk.pack4Nat
  funext r
  cases e : m r <;> simp [FlagTemplateGeometry.key,e,OneCap.Bulk.bitsOf_apply]

def evidence : Evidence (fun i : g.Row => (proto (tag g i)).push (place g d i)) g.omitted (step g d) where
  n r := fetch d.fan.lasts r.val+1
  id := id d
  coordinate := point d
  factor := factor d
  positive i r := ((rows g d all i).2.2.2 r).1
  columns i r h := by
    have ok := ((rows g d all i).2.2.2 r).2 h
    simp only [corners] at ok
    simpa only [Data.push,place,imv,Fin.sum_univ_four,fourSum] using ok
  weight := score d
  height := height d
  self i r := by simpa only [value4,if_pos rfl] using support g d all i r (id d i r)
  strict i r v ne := by simpa only [value4,if_neg ne] using support g d all i r v
  tip i j := (rows g d all i).1.trans (rows g d all j).1.symm
  stays i r h t ne := (((rows g d all i).2.2.1 r h).2.1 t).mpr ne
  changes i r h := fun same => ((((rows g d all i).2.2.1 r h).2.1 r).mp same) rfl
  back i r h := ((rows g d all i).2.2.1 r h).1
  route i m := route d i (OneCap.Bulk.bitsOf m)
  anchor k := anchor g d (number k)
  avoids i m ha r hr := by
    have test := (routes g d all i (OneCap.Bulk.bitsOf m) (by simpa only [OneCap.Bulk.bitsOf_apply] using ha)).2 r hr
    simpa only [OneCap.Bulk.bitsOf_apply] using test
  ends i m ha := by
    rw [key_eq]
    exact (routes g d all i (OneCap.Bulk.bitsOf m) (by simpa only [OneCap.Bulk.bitsOf_apply] using ha)).1

def geometry : RegisterMarks.GeometryOf g where
  entry := {
    tag := tag g
    place := place g d
    valid := place_valid g d all
    step := step g d
    scale := scale d
    positive := fun i r h => ((rows g d all i).2.2.1 r h).2.2.1
    multiply := fun i r h s t => (mul_eq _ _ s t).symm.trans (((rows g d all i).2.2.1 r h).2.2.2 s t)
    evidence := evidence g d all
  }
  tags _ := rfl
  steps i := (rows g d all i).2.1

#print axioms geometry
end Census.RegisterPhysical
