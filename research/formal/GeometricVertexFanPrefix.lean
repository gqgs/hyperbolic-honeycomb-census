import GeometricVertexFanPartial

namespace Census.Geometry.Recovery.SiteSphere.VertexFan
open Machine Set
variable {X : Tiling} {o y : Point}

def vertexSet {Y : Family} (F : Triple→Triple) (f : Geometry.Flag Y) : Set Triple :=
  Set.range (fun i => F (xyz3 f i))

theorem orient_vertexSet (F : Triple→Triple) (u : AtTip X o y) :
    vertexSet F (orient u).val.val=vertexSet F u.val.val := by
  unfold orient
  split
  · rfl
  · change Set.range ((fun i => F (xyz3 u.val.val i)) ∘ Equiv.swap (1:Fin 3) 2)=_
    exact (Equiv.swap (1:Fin 3) 2).surjective.range_comp _

private theorem cast_key {a b : Key}
    (h : ((a.1:ℝ),(a.2.1:ℝ),(a.2.2:ℝ))=((b.1:ℝ),(b.2.1:ℝ),(b.2.2:ℝ))) : a=b := by
  have p : (a.1:ℝ)=b.1 := congrArg Prod.fst h
  have q : (a.2.1:ℝ)=b.2.1 := congrArg (fun v : Triple => v.2.1) h
  have r : (a.2.2:ℝ)=b.2.2 := congrArg (fun v : Triple => v.2.2) h
  exact Prod.ext (by exact_mod_cast p) (Prod.ext (by exact_mod_cast q) (by exact_mod_cast r))

/-- Search-facing version. Face identity is the unordered set of its three
placed sphere vectors. The input key compares the two dot products at the
named vertex without choosing their order. -/
theorem coordinate_prefix (F : Triple→Triple) (orth : ∀ a b, dot (F a) (F b)=dot a b)
    (p : List (AtTip X o y)) (distinct : (p.map fun u => vertexSet F u.val.val).Nodup)
    (readout : AtTip X o y → Fin 5)
    (agree : ∀ u∈p, let a := F (xyz3 u.val.val 0); let b := F (xyz3 u.val.val 1); let c := F (xyz3 u.val.val 2)
      let k := keys (readout u)
      (min (dot a b) (dot a c),max (dot a b) (dot a c),dot b c)=((k.1:ℝ),(k.2.1:ℝ),(k.2.2:ℝ))) :
    permitted (p.map readout)=true := by
  have read (u : AtTip X o y) (hp : u∈p) : readout u=measured u := by
    let a := keys (readout u); let b := keys (measured u)
    have e := (agree u hp).symm.trans (placed_key u.val.val F orth)
    change ((a.1:ℝ),(a.2.1:ℝ),(a.2.2:ℝ))=((b.1:ℝ),(b.2.1:ℝ),(b.2.2:ℝ)) at e
    exact @keys_inj (readout u) (measured u) (@cast_key a b e)
  rw [List.map_congr_left read]
  cases p with
  | nil => change permitted []=true; decide +kernel
  | cons a t =>
    let p := a::t
    let r := orient a
    have hp : (p.map orient).Nodup := by
      apply List.Nodup.of_map (fun u : OrientedAt X o y => vertexSet F u.val.val)
      simpa only [List.map_map,Function.comp_def,orient_vertexSet] using distinct
    have ho : site X.val o := ⟨a.val.val.cell,a.val.val.memberX,a.val.val.kind,
      Eq.mp (congrArg (corner a.val.val.kind a.val.val.cell) a.val.property) (Edge.flag_corner a.val.val)⟩
    have h := oriented_partial ho r (p.map orient) hp
    simpa only [List.map_map,Function.comp_def,orient_measured] using h

#print axioms coordinate_prefix
end Census.Geometry.Recovery.SiteSphere.VertexFan
