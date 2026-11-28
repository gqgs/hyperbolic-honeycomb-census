import RealizationTransferChambers

namespace Census.RealizationTransfer
open Geometry Projective Set SiteSolids

def CarriesFaces (g : Motion) : Prop :=
  ∀ A B, face A B → face (g.toEquiv '' A) (g.toEquiv '' B)

/-- Transport an exposed supporting hyperplane by pulling its homogeneous
covector back through the inverse matrix. Its denominator is positive on the ball. -/
theorem projective_faces {g : Motion} {M m} (s : Sim M m)
    (back : ∀ x, g.toEquiv.symm x = act s x) : CarriesFaces g := by
  intro A B
  rintro ⟨hne,hproper,n,b,support,eq⟩
  let l : R4 := four n.x n.y n.z (-b)
  let u := pull M l
  let n' : V := ⟨u 0,u 1,u 2⟩
  have val (x : Point) : linear l (hom x.val) = n.dot x.val - b := by
    simp [l,linear,hom,four,V.dot,Fin.sum_univ_four,sub_eq_add_neg]
  have coeff (y : Point) :
      (n.dot (g.toEquiv.symm y).val - b) =
        (n'.dot y.val + u 3) / mv M (hom y.val) 3 := by
    rw [← val,back,linear_act,affineLinear]
  have same (x : Point) : n.dot x.val - b =
      (n'.dot (g.toEquiv x).val + u 3) / mv M (hom (g.toEquiv x).val) 3 := by
    simpa using coeff (g.toEquiv x)
  refine ⟨hne.image _,fun e => hproper (g.toEquiv.injective.image_injective e),n',-u 3,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have h := sub_nonpos.mpr (support x hx)
    rw [same] at h
    have := (div_le_iff₀ (time_pos s (g.toEquiv x))).mp h
    linarith
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [eq] at hx
      have z := same x
      rw [hx.2,sub_self] at z
      have z' := (div_eq_zero_iff.mp z.symm).resolve_right (ne_of_gt (time_pos s _))
      exact ⟨⟨_,hx.1,rfl⟩,by linarith⟩
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      refine ⟨x,eq ▸ ⟨hx,?_⟩,rfl⟩
      have z := same x
      rw [hz,neg_add_cancel,zero_div] at z
      linarith

theorem face_id : CarriesFaces Motion.id := by
  intro A B h
  simpa [Motion.id] using h

theorem face_comp {g h : Motion} (a : CarriesFaces g) (b : CarriesFaces h) :
    CarriesFaces (g.then h) := by
  intro A B f
  simpa [Motion.then,image_image] using b _ _ (a _ _ f)

inductive Generated {J : Type*} (gen : J → Motion) : Motion → Prop
  | one : Generated gen Motion.id
  | letter (j) : Generated gen (gen j)
  | comp {g h} : Generated gen g → Generated gen h → Generated gen (g.then h)
  | inv {g} : Generated gen g → Generated gen g.inv

def generated {J : Type*} (gen : J → Motion) : Frames where
  member := Generated gen
  one := .one
  comp := .comp
  inv := .inv

theorem generated_faces {J : Type*} {gen : J → Motion}
    (letters : ∀ j, CarriesFaces (gen j) ∧ CarriesFaces (gen j).inv)
    {g} (word : Generated gen g) : CarriesFaces g ∧ CarriesFaces g.inv := by
  induction word with
  | one => exact ⟨face_id,face_id⟩
  | letter j => exact letters j
  | comp _ _ a b => exact ⟨face_comp a.1 b.1,face_comp b.2 a.2⟩
  | inv _ a => exact ⟨a.2,a.1⟩

noncomputable def matrixFrames {J : Type*} {P : J → Placement} (p : ∀ j, (P j).Valid) :=
  generated (fun j => (P j).motion (p j))

theorem matrix_transport {J : Type*} {P : J → Placement} (p : ∀ j, (P j).Valid)
    {g} (w : (matrixFrames p).member g) : CarriesFaces g := by
  apply (generated_faces (gen:=fun j => (P j).motion (p j)) _ w).1
  intro j
  exact ⟨projective_faces (p j).backwardSim (fun _ => rfl),
    projective_faces (p j).forwardSim (fun _ => rfl)⟩

/-- Sufficient data for a vertex-transitive H³ tiling. Geometric overlap faces
are derived from the finite root face table and the projective generator matrices. -/
theorem certified {I J D E : Type*} [Fintype I] [TopologicalSpace E]
    {F : Setup I} {v : F.Valid} {P : J → Placement} (p : ∀ j, (P j).Valid)
    {dev : E ≃ₜ Point} (C : Chambers (matrixFrames p) v dev D)
    (fan : F.fan.Certificate) (words : SeedWords (matrixFrames p) v)
    (counts : ∀ k, Fintype.card {i // F.kind i = k} = inventory k)
    (owners : ∀ d, dev.symm origin ∈ C.patch d → ∃ i, C.owner d = base v i)
    (shared : C.SharedVertex) (T : FaceTable I)
    (coords : ∀ i, T.coords F i = true) (faceChecks : ∀ i j, T.agrees F.fan i j = true) :
    Eligible (orbit (matrixFrames p) v) :=
  C.realizes fan words counts owners shared (completeFace T coords faceChecks v fan)
    (fun _ hg => matrix_transport p hg)

#print axioms projective_faces
#print axioms certified
end Census.RealizationTransfer
