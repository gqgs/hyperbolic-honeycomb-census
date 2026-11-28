import GeometricLocalFanDictionary

/-! A full-size set of actually occupied coordinate triangles is already
the full physical link. This final finite cardinality argument uses the
56 material owners and the injectivity of the unordered triangle rows. -/
namespace Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
open Machine Set Census.LocalFanTrace
variable {d : Data} {nFaces : Nat} {point : Nat→Triple} {F : Triple→Triple} {X : Tiling} {o : Point}

abbrev TargetRows (n mask : Nat) := {i : Nat // i<n ∧ mask.testBit i=true}
def targetList (n mask : Nat) := (List.range n).filter mask.testBit

def enumerateRows (n mask : Nat) : Fin (targetList n mask).length ≃ TargetRows n mask :=
  (List.Nodup.getEquiv (targetList n mask) (List.Nodup.filter _ List.nodup_range)).trans
    (Equiv.subtypeEquivProp (by funext i; apply propext; simp [targetList]))

noncomputable def rowFlag {mask : Nat}
    (live : ∀ i,i<nFaces → mask.testBit i=true → Hit d point F X o i)
    (i : TargetRows nFaces mask) : AtSite X.val o := (live i.val i.property.1 i.property.2).choose

theorem row_coords {mask : Nat} (live : ∀ i,i<nFaces → mask.testBit i=true → Hit d point F X o i)
    (i : TargetRows nFaces mask) (j : Fin 3) : F (xyz3 (rowFlag live i).val j)=coords d point i.val j :=
  (live i.val i.property.1 i.property.2).choose_spec j

theorem target_owner_bijective (D : Dictionary d nFaces point) (ho : site X.val o) (mask : Nat)
    (live : ∀ i,i<nFaces → mask.testBit i=true → Hit d point F X o i)
    (size : (targetList nFaces mask).length=56) :
    Function.Bijective (fun i : TargetRows nFaces mask => node (rowFlag live i)) := by
  let R := TargetRows nFaces mask
  let e : Fin 56 ≃ R := (finCongr size.symm).trans (enumerateRows nFaces mask)
  letI : Finite R := Finite.of_equiv _ e
  letI : Finite (Node X o) := Nat.finite_of_card_ne_zero (by rw [node_count X ho]; decide)
  let b : Node X o ≃ Fin 56 := Finite.equivFinOfCardEq (node_count X ho)
  have inject : Function.Injective (fun i : R => node (rowFlag live i)) := by
    intro i j eq
    exact Subtype.ext (common_node D i.property.1 j.property.1 (rowFlag live i) (rowFlag live j)
      (row_coords live i) (row_coords live j) eq)
  exact ⟨inject, (Finite.injective_iff_surjective_of_equiv (e.symm.trans b.symm)).mp inject⟩

theorem vertexSet_eq_of_node (f g : AtSite X.val o) (eq : node f=node g) :
    vertexSet F f.val=vertexSet F g.val := by
  let loc (t : Node X o) (k : Fin 3) := F ((3:ℝ) • roundMap o (basis t k))
  have h (u : AtSite X.val o) : vertexSet F u.val=Set.range (loc (node u)) := by
    have rep (j : Fin 3) : F (xyz3 u.val j)=loc (node u) (orderedIndex u j) := by
      unfold loc; rw [←ordered_basis,edgeBasis_apply]
      exact congrArg F (congrArg (fun t : Point => (3:ℝ) • roundMap t (edgePoint u.val j).val) u.property)
    change Set.range (fun j => F (xyz3 u.val j))=_
    rw [funext rep]
    exact (orderedIndex u).surjective.range_comp (loc (node u))
  exact (h f).trans ((congrArg (fun t => Set.range (loc t)) eq).trans (h g).symm)

theorem target_rows_eq (D : Dictionary d nFaces point) (ho : site X.val o) (mask : Nat)
    (live : ∀ i,i<nFaces → mask.testBit i=true → Hit d point F X o i)
    (size : (targetList nFaces mask).length=56) :
    Set.range (fun f : AtSite X.val o => vertexSet F f.val)=
      Set.range (fun i : TargetRows nFaces mask => Set.range (coords d point i.val)) := by
  have matchRows (i : TargetRows nFaces mask) : vertexSet F (rowFlag live i).val=Set.range (coords d point i.val) :=
    congrArg Set.range (funext (row_coords live i))
  ext C
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨i,hi⟩ := (target_owner_bijective D ho mask live size).2 (node f)
    exact ⟨i,(matchRows i).symm.trans (vertexSet_eq_of_node _ f hi)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨rowFlag live i,matchRows i⟩

#print axioms target_owner_bijective
#print axioms target_rows_eq
end Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
