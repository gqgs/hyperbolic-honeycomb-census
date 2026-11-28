import FlagResidues
import FlagRepresentatives
namespace Census.FlagDevelopment.Models
open Set Geometry EndpointContinuation
variable {Q R G : Type*} [Group G] {A : System Q R G} (M : FlagDevelopment.Models A) {q : Q}

/-- Equalities of the shared ranked subfaces in the *finite* prototype
coordinate systems. The rank-step frames then transport them everywhere. -/
def RidgeMatch := ∀ r t p, M.act (A.shift r p) '' (M.facet r (A.next r p) ∩ M.facet t (A.next r p)) =
    M.facet r p ∩ M.facet t p

theorem preserves_of_ridges (ridge : M.RidgeMatch) : M.PreservesStrata q := by
  intro u r z side t
  have next : z ∈ M.side r (A.rank q r u) := by rwa [M.sideMatched]
  have eq : M.side r (A.rank q r u) ∩ M.side t (A.rank q r u) = M.side r u ∩ M.side t u := by
    change M.act (u.val.2*A.shift r u.val.1) '' _ ∩ M.act (u.val.2*A.shift r u.val.1) '' _ =
      M.act u.val.2 '' _ ∩ M.act u.val.2 '' _
    rw [← image_inter (M.act _).injective,← image_inter (M.act _).injective,← ridge r t u.val.1,map_mul,image_image]
    rfl
  exact ⟨fun h => (show z ∈ M.side r u ∩ M.side t u from eq ▸ ⟨next,h⟩).2,
    fun h => (show z ∈ M.side r (A.rank q r u) ∩ M.side t (A.rank q r u) from eq.symm ▸ ⟨side,h⟩).2⟩

theorem noCommonSide (empty : ∀ p, ∀ z ∈ M.proto p, ∃ r, z ∉ M.facet r p)
    (u : A.Lift q) (z : Point) (hit : z ∈ M.body u) : ∃ k, z ∉ M.side k u := by
  obtain ⟨x,hx,rfl⟩ := hit
  obtain ⟨r,hr⟩ := empty _ x hx
  exact ⟨r,fun h => hr ((M.act u.val.2).injective.mem_set_image.mp h)⟩

/-- An upper bound for the residue at vertex rank k of a flag. Rows are
actual reached state/frame pairs. Extra rows are allowed. -/
structure RankTable (u : A.Lift q) (k : R) where
  labels : Finset (A.Lift q)
  root : u ∈ labels
  closed : ∀ v ∈ labels, ∀ r ≠ k, A.rank q r v ∈ labels

theorem RankTable.finiteResidue {u : A.Lift q} {k : R} (T : RankTable u k) :
    (restricted u {r | r≠k}).Finite := by
  apply T.labels.finite_toSet.subset
  have inside (w : List R) (good : ∀ r ∈ w, r≠k) (v : A.Lift q) (hv : v ∈ T.labels) : finish v w ∈ T.labels := by
    induction w generalizing v with
    | nil => exact hv
    | cons r w ih => exact ih (fun s hs => good s (List.mem_cons_of_mem _ hs)) _ (T.closed _ hv r (good _ List.mem_cons_self))
  rintro v ⟨w,ok,rfl⟩
  exact inside w ok u T.root

theorem transversal [Finite Q] (q : Q) : ∃ K : Set (A.Lift q), K.Finite ∧
    ∀ u : A.Lift q, ∃ k ∈ K, k.val.1=u.val.1 := by
  obtain ⟨K,hK,rep⟩ := A.finiteRepresentatives q
  refine ⟨K,hK,fun u => ?_⟩
  obtain ⟨k,hk,h,rfl⟩ := rep u
  exact ⟨k,hk,rfl⟩

noncomputable def panelWindows [Finite R] (ridge : M.RidgeMatch)
    (empty : ∀ p, ∀ z ∈ M.proto p, ∃ r, z ∉ M.facet r p)
    (K : Set (A.Lift q)) (tables : ∀ u ∈ K, ∀ k : R, RankTable u k)
    (u : A.Lift q) (hu : u ∈ K) : M.Window u :=
  M.vertexWindow (M.preserves_of_ridges ridge) u (M.noCommonSide empty u)
    (fun k => (tables u hu k).finiteResidue)

/-- For four ranks, this requests four finite label tables per representative,
plus local geometric checks on the representative flags. The table rows
refer to full ordered placements, not just abstract state numbers. -/
theorem developmentOfRankTables [Finite Q] [Finite R] (ridge : M.RidgeMatch)
    (empty : ∀ p, ∀ z ∈ M.proto p, ∃ r, z ∉ M.facet r p)
    (K : Set (A.Lift q)) (reps : ∀ u : A.Lift q, ∃ k ∈ K, k.val.1=u.val.1)
    (tables : ∀ u ∈ K, ∀ k : R, RankTable u k)
    (stars : ∀ k ∈ K, (M.panels (M.extendWindows K reps (M.panelWindows ridge empty K tables))).AtLabel k)
    (x : M.body (A.base q)) :
    let P := M.panels (M.extendWindows K reps (M.panelWindows ridge empty K tables))
    ∃ e : P.Space ≃ₜ Point, (∀ z, e z=P.develop z) ∧ LocallyFinite P.body ∧ (∀ z, ∃ i, z ∈ P.body i) :=
  M.representativeDevelopment K reps (M.panelWindows ridge empty K tables) stars x

#print axioms preserves_of_ridges
#print axioms RankTable.finiteResidue
#print axioms developmentOfRankTables
end Census.FlagDevelopment.Models
