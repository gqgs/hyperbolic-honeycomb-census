import GeometricVertexFanPrefix
import LocalFanTrace

namespace Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
open Machine Set Census.LocalFanTrace
abbrev tip (f : Face) (s : Fin 3) : Nat := ![f.a,f.b,f.c] s
abbrev tag (f : Face) (s : Fin 3) : Nat := ![f.u,f.v,f.w] s
def stockCode (j : Nat) : Nat := if j=0 then 0 else if j=1 ∨ j=3 then 1 else 2
def kindCode : Kind → Nat | .tetra => 0 | .truncatedTetra => 1 | .truncatedOcta => 2
def coords (d : Data) (point : Nat→Triple) (i : Nat) (s : Fin 3) := point (tip (d.face i) s)
def keyReal (j : Fin 5) : Triple := let k := keys j; ((k.1:ℝ),(k.2.1:ℝ),(k.2.2:ℝ))
def readKey (z : Fin 3→Triple) (s : Fin 3) : Triple :=
  let t := Equiv.swap 0 s
  let a := z (t 0); let b := z (t 1); let c := z (t 2)
  (min (dot a b) (dot a c),max (dot a b) (dot a c),dot b c)
structure Dictionary (d : Data) (nFaces : Nat) (point : Nat→Triple) : Prop where
  distinct : ∀ i, i<nFaces → ∀ j, j<nFaces → Set.range (coords d point i)=Set.range (coords d point j) → i=j
  separate : ∀ i, i<nFaces → Function.Injective (tip (d.face i))
  shape : ∀ i, i<nFaces → (d.face i).shape=stockCode (tag (d.face i) 0)
  gram : ∀ i, i<nFaces → ∀ s, ∃ j : Fin 5, tag (d.face i) s=j.val ∧ readKey (coords d point i) s=keyReal j

def Hit (d : Data) (point : Nat→Triple) (F : Triple→Triple) (X : Tiling) (o : Point) (i : Nat) : Prop :=
  ∃ f : AtSite X.val o, ∀ s, F (xyz3 f.val s)=coords d point i s

noncomputable def turnFlag {X : Tiling} {o : Point} (f : AtSite X.val o) (s : Fin 3) : AtSite X.val o :=
  ⟨reorder (Equiv.swap 0 s) f.val,f.property⟩

theorem keyReal_inj : Function.Injective keyReal := by
  intro i j h
  apply keys_inj
  have g {a b : Key} (eq : ((a.1:ℝ),(a.2.1:ℝ),(a.2.2:ℝ))=((b.1:ℝ),(b.2.1:ℝ),(b.2.2:ℝ))) : a=b := by
    have x : (a.1:ℝ)=b.1 := congrArg Prod.fst eq
    have y : (a.2.1:ℝ)=b.2.1 := congrArg (fun t : Triple=>t.2.1) eq
    have z : (a.2.2:ℝ)=b.2.2 := congrArg (fun t : Triple=>t.2.2) eq
    exact Prod.ext (by exact_mod_cast x) (Prod.ext (by exact_mod_cast y) (by exact_mod_cast z))
  exact g h

variable {d : Data} {nFaces : Nat} {point : Nat→Triple} {F : Triple→Triple} {X : Tiling} {o : Point}
theorem read_tag (D : Dictionary d nFaces point) (orth : ∀ a b,dot (F a) (F b)=dot a b)
    {i : Nat} (hi : i<nFaces) (f : AtSite X.val o) (place : ∀ s,F (xyz3 f.val s)=coords d point i s)
    (s : Fin 3) : tag (d.face i) s=(labelOf (flagType (turnFlag f s).val)).val := by
  obtain ⟨j,h,e⟩ := D.gram i hi s
  have q := placed_key (turnFlag f s).val F orth
  change readKey (fun t => F (xyz3 f.val t)) s=keyReal (labelOf (flagType (turnFlag f s).val)) at q
  rw [funext place,e] at q
  exact h.trans (congrArg Fin.val (@keyReal_inj j (labelOf (flagType (turnFlag f s).val)) q))

theorem physical_shape (D : Dictionary d nFaces point) (orth : ∀ a b,dot (F a) (F b)=dot a b)
    {i : Nat} (hi : i<nFaces) (f : AtSite X.val o) (place : ∀ s,F (xyz3 f.val s)=coords d point i s) :
    (d.face i).shape=kindCode f.val.kind := by
  rw [D.shape i hi,read_tag D orth hi f place 0]
  have eq : (turnFlag f 0).val=f.val := by change reorder (Equiv.swap 0 0) _=_; rw [Equiv.swap_self]; rfl
  rw [eq]
  have check (k : Kind) : ∀ t, threeTypes k t=true → stockCode (labelOf t).val=kindCode k := by cases k <;> decide +kernel
  exact check _ _ (triangle_metric f.val)

theorem common_node {i j : Nat} (D : Dictionary d nFaces point) (hi : i<nFaces) (hj : j<nFaces)
    (f g : AtSite X.val o) (fp : ∀ s,F (xyz3 f.val s)=coords d point i s)
    (gp : ∀ s,F (xyz3 g.val s)=coords d point j s) (eq : node f=node g) : i=j := by
  let place (s : Node X o) (k : Fin 3) := F ((3:ℝ) • roundMap o (basis s k))
  have norm (v : AtSite X.val o) : vertexSet F v.val=Set.range (place (node v)) := by
    have cols (k : Fin 3) : F (xyz3 v.val k)=place (node v) (orderedIndex v k) := by
      dsimp only [place]
      rw [←ordered_basis,edgeBasis_apply]
      exact congrArg F (congrArg (fun t : Point => (3:ℝ) • roundMap t (edgePoint v.val k).val) v.property)
    change Set.range (fun k => F (xyz3 v.val k))=_
    rw [funext cols]
    exact (orderedIndex v).surjective.range_comp (place (node v))
  apply D.distinct i hi j hj
  calc Set.range (coords d point i)=vertexSet F f.val := congrArg Set.range (funext fp).symm
       _=vertexSet F g.val := (norm f).trans ((congrArg (fun s => Set.range (place s)) eq).trans (norm g).symm)
       _=Set.range (coords d point j) := congrArg Set.range (funext gp)

#print axioms read_tag
#print axioms physical_shape
#print axioms common_node
end Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
