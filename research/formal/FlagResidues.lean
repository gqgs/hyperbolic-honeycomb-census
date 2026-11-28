import FlagWindowTransport
/-! For ranked simplices, the set of containing facets is constant across
a gallery at a fixed point. Four finite vertex residues suffice to bound
all same-point words for a tetrahedron. -/
namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

/-- This is the incidence property of a matched facet of two ranked
simplices: on that facet the remaining side tests agree pointwise. -/
def PreservesStrata (q : Q) := ∀ (u : A.Lift q) r z, z ∈ M.side r u → ∀ t,
  z ∈ M.side t (A.rank q r u) ↔ z ∈ M.side t u

theorem trace_iff (strata : M.PreservesStrata q) (u : A.Lift q) (w : List R) {z : Point} (hz : z ∈ M.body u) :
    z ∈ M.trace u w ↔ ∀ r ∈ w, z ∈ M.side r u := by
  induction w generalizing u with
  | nil => simp [trace,hz]
  | cons r w ih =>
    constructor
    · rintro ⟨side,rest⟩ t ht
      rcases List.mem_cons.mp ht with eq|mem
      · exact eq ▸ side
      · have next : z ∈ M.body (A.rank q r u) := M.sideInside r _ (by rwa [M.sideMatched])
        exact (strata u r z side t).mp ((ih _ next).mp rest t mem)
    · intro all
      have side := all r List.mem_cons_self
      have next : z ∈ M.body (A.rank q r u) := M.sideInside r _ (by rwa [M.sideMatched])
      exact ⟨side,(ih _ next).mpr (fun t ht => (strata u r z side t).mpr (all t (List.mem_cons_of_mem _ ht)))⟩

theorem lastSide (strata : M.PreservesStrata q) (u : A.Lift q) (w : List R) {z : Point} (hit : z ∈ M.trace u w) (t : R) :
    z ∈ M.side t (finish u w) ↔ z ∈ M.side t u := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih => exact (ih _ hit.2).trans (strata u r z hit.1 t)

def restricted (u : A.Lift q) (J : Set R) : Set (A.Lift q) := {v | ∃ w : List R, (∀ r ∈ w, r ∈ J) ∧ finish u w=v}

theorem finish_append (u : A.Lift q) (a b : List R) : finish u (a++b) = finish (finish u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons r w ih => exact ih _

/-- Only the vertex residues (all ranks except one) are required finite.
For every smaller allowed set choose one allowed word per reachable flag.
There are finitely many such sets. -/
noncomputable def vertexWindow [Finite R] (strata : M.PreservesStrata q) (u : A.Lift q)
    (noCommon : ∀ z ∈ M.body u, ∃ k, z ∉ M.side k u)
    (vertexFinite : ∀ k : R, (restricted u {r | r≠k}).Finite) : M.Window u := by
  classical
  let J := {j : Set R // ∃ k, k ∉ j}
  have sub (j : J) : (restricted u j.val).Finite := by
    obtain ⟨k,hk⟩ := j.property
    apply (vertexFinite k).subset
    rintro v ⟨w,ok,e⟩
    exact ⟨w,fun r hr eq => hk (eq ▸ ok _ hr),e⟩
  let word (j : J) (v : ↥(restricted u j.val)) := v.property.choose
  let pool : Set (List R) := ⋃ j : J, range (word j)
  have fp : pool.Finite := by
    apply Set.finite_iUnion
    intro j; letI := (sub j).fintype; exact Set.finite_range _
  refine ⟨insert [] fp.toFinset,Finset.mem_insert_self _ _,?_⟩
  intro w _ r z hit next
  have hz := (M.traceSound u w hit).1
  let j : J := ⟨{t | z ∈ M.side t u},noCommon z hz⟩
  have ok : ∀ t ∈ w++[r], t ∈ j.val := by
    intro t ht
    rcases List.mem_append.mp ht with old|last
    · exact (M.trace_iff strata u w hz).mp hit _ old
    · have e : t=r := List.mem_singleton.mp last
      exact e ▸ (M.lastSide strata u w hit r).mp next
  let v : ↥(restricted u j.val) := ⟨A.rank q r (finish u w),w++[r],ok,finish_append u w [r]⟩
  have spec := v.property.choose_spec
  have used : word j v ∈ pool := mem_iUnion.mpr ⟨j,v,rfl⟩
  exact ⟨word j v,Finset.mem_insert_of_mem (fp.mem_toFinset.mpr used),spec.2,(M.trace_iff strata u _ hz).mpr spec.1⟩

#print axioms trace_iff
#print axioms vertexWindow
end Census.FlagDevelopment.Models
