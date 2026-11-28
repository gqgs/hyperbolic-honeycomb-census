import GeometricVertexFanIncidence

/-! The transverse sectors *actually* cover at every material link vertex.
The conclusion is obtained by a finite neighborhood argument in the
three-dimensional fan and requires no assigned cyclic list. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Set Machine Filter Topology
variable {X : Tiling} {o : Point}

def sector (s : Node X o) (j : Fin 3) : Set Triple := {v | ∀ k, k≠j → 0≤(basis s).coord k v}
def strictSector (s : Node X o) (j : Fin 3) : Set Triple := {v | ∀ k, k≠j → 0<(basis s).coord k v}

private theorem cone_closed (s : Node X o) : IsClosed (closedCone s) := by
  change IsClosed {v | ∀ k, 0≤(basis s).coord k v}
  simp only [setOf_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const ((basis s).coord k).continuous_of_finiteDimensional

private theorem every_cone (s : Node X o) (d : Triple) : ∃ t : Node X o, d∈closedCone t := by
  by_cases z : d=0
  · exact ⟨s,fun i => by simp [z]⟩
  let h := (Real.sqrt (form o d d))⁻¹
  have pos : 0<h := inv_pos.mpr (Real.sqrt_pos.mpr (positive o z))
  let v : Sphere o := ⟨h • d,normalized o z⟩
  obtain ⟨t,tv⟩ := patch_covers (X:=X) (show site X.val o from ⟨s.2.val,s.2.property.1,s.1,s.2.property.2⟩) v
  have ins := (cone_iff t v.val).mpr tv
  refine ⟨t,fun k => ?_⟩
  have eq : (basis t).coord k (h • d)=h*((basis t).coord k d) := map_smul _ h d
  exact nonneg_of_mul_nonneg_right (eq ▸ ins k) pos

private theorem positive_near {S : Set ℝ} (h : S∈𝓝 (0:ℝ)) : ∃ t∈S, 0<t := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)]; linarith),by linarith⟩

/-- Around a chosen genuine edge direction, any test direction belongs to a
sector from an actual incident cell. Both sides are invariant under addition
of multiples of that vertex direction. -/
theorem sector_cover (s : Node X o) (i : Fin 3) (v : Triple) :
    ∃ (t : Node X o) (j : Fin 3), basis t j=basis s i ∧ v∈sector t j := by
  let A := basis s i
  let ho : site X.val o := ⟨s.2.val,s.2.property.1,s.1,s.2.property.2⟩
  letI : Finite (Node X o) := (Nat.card_pos_iff.mp (by rw [node_count X ho]; decide : 0<Nat.card (Node X o))).2
  let outside : Set Triple := ⋃ t : {n : Node X o // A∉closedCone n}, closedCone t.val
  have closed : IsClosed outside := isClosed_iUnion_of_finite (fun t => cone_closed t.val)
  have absent : A∉outside := by
    rintro h; obtain ⟨t,m⟩ := mem_iUnion.mp h; exact t.property m
  have ct : Continuous (fun z : ℝ => A+z • v) := by fun_prop
  have nb : (fun z : ℝ => A+z • v) ⁻¹' outsideᶜ ∈ 𝓝 (0:ℝ) :=
    ct.continuousAt (by simpa using closed.isOpen_compl.mem_nhds absent)
  obtain ⟨z,off,pos⟩ := positive_near nb
  obtain ⟨t,atT⟩ := every_cone s (A+z • v)
  have has : A∈closedCone t := by
    by_contra no
    exact off (mem_iUnion.mpr ⟨⟨t,no⟩,atT⟩)
  obtain ⟨j,atA⟩ := (actual_incidence s t i).mp has
  refine ⟨t,j,atA,fun k kj => ?_⟩
  have near := atT k
  change 0≤(basis t).coord k (A+z • v) at near
  change basis t j=A at atA
  rw [map_add,map_smul,←atA] at near
  have zero : (basis t).coord k (basis t j)=0 := by
    change (basis t).repr (basis t j) k=0
    rw [Module.Basis.repr_self_apply,if_neg (Ne.symm kj)]
  rw [zero,zero_add] at near
  exact nonneg_of_mul_nonneg_right near pos

private theorem inside_patch (s : Node X o) {v : Sphere o} (strict : ∀k, 0<(basis s).coord k v.val) :
    v∈interior (patch s) := by
  let U : Set (Sphere o) := ⋂ k, {d : Sphere o | 0<(basis s).coord k d.val}
  have op : IsOpen U := isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const
    (((basis s).coord k).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have sub : U⊆patch s := fun d hd => (cone_iff s d.val).mp
    (fun k => (show 0<(basis s).coord k d.val from mem_iInter.mp hd k).le)
  exact (interior_maximal sub op) (mem_iInter.mpr strict)

theorem sector_disjoint {s t : Node X o} {i j : Fin 3} (ne : s≠t) (atA : basis t j=basis s i) :
    Disjoint (strictSector s i) (strictSector t j) := by
  refine Set.disjoint_left.mpr ?_
  intro v hs ht
  let R := 1+|(basis s).coord i v|+|(basis t).coord j v|
  let A := basis s i
  let d := v+R • A
  have advance (a : Node X o) (b : Fin 3) (eq : basis a b=A) (h : v∈strictSector a b)
      (bound : -((basis a).coord b v)<R) (k : Fin 3) : 0<(basis a).coord k d := by
    change 0<(basis a).coord k (v+R • A)
    rw [map_add,map_smul,←eq]
    change 0<(basis a).coord k v+R*((basis a).repr (basis a b) k)
    rw [Module.Basis.repr_self_apply]
    by_cases e : b=k
    · rw [e,if_pos rfl,mul_one]; subst k; linarith
    · rw [if_neg e,mul_zero,add_zero]; exact h k (Ne.symm e)
  have bounds (a b : ℝ) : -a<1+|a|+|b| ∧ -b<1+|a|+|b| := by constructor <;> linarith [neg_le_abs a,neg_le_abs b,abs_nonneg a,abs_nonneg b]
  have left := advance s i rfl hs (bounds _ _).1
  have right := advance t j atA ht (bounds _ _).2
  have nz : d ≠ 0 := fun e => (by simpa [e] using left 0 : False)
  let c := (Real.sqrt (form o d d))⁻¹
  have cp : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr (positive o nz))
  let u : Sphere o := ⟨c • d,normalized o nz⟩
  have hit (s : Node X o) (h : ∀ k, 0<(basis s).coord k d) : u ∈ interior (patch s) :=
    inside_patch s (fun k => by change 0<(basis s).coord k (c • d); rw [map_smul]; exact mul_pos cp (h k))
  exact Set.disjoint_left.mp (interiors_disjoint ne) (hit s left) (hit t right)

#print axioms sector_cover
#print axioms sector_disjoint
end Census.Geometry.Recovery.SiteSphere.VertexFan
