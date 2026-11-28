import WaterFlagOrbits
import GeometricMachineTypes
import GeometricFlagRigidity

namespace Census.Geometry.Recovery.MarkedCell
open Set Machine Waterman
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def kindOf (t : Fin 7) : Kind := ![Kind.truncatedOcta,.truncatedTetra,.truncatedOcta,
  .truncatedTetra,.truncatedOcta,.truncatedTetra,.tetra] t

def canonical (t : Fin 7) : Row :=
  ![⟨(-2,-1,0),(-1,-2,0),(-2,0,-1),(-2,0,1)⟩,
    ⟨(3,1,1),(3,-1,-1),(1,3,1),(1,1,3)⟩,
    ⟨(-2,-1,0),(-2,0,-1),(-1,-2,0),(-2,0,1)⟩,
    ⟨(3,1,1),(1,3,1),(3,-1,-1),(1,1,3)⟩,
    ⟨(-2,-1,0),(-2,0,-1),(-2,0,1),(-1,-2,0)⟩,
    ⟨(3,1,1),(1,3,1),(1,1,3),(3,-1,-1)⟩,
    ⟨(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)⟩] t

def actRow (w : List AxisMove) (r : Row) : Row :=
  ⟨axisWord w r.root,axisWord w r.first,axisWord w r.second,axisWord w r.third⟩
def stable (k : Kind) (w : List AxisMove) : Bool :=
  (sites k).all (fun z => (sites k).contains (axisWord w z))
def choices (k : Kind) := octWords.filter (fun w => stable k w && stable k w.reverse)
private theorem integer_cases (k : Kind) : (rows k).all (fun r =>
    let t := Machine.tag k r
    decide (kindOf t=k) && (choices k).any (fun w => decide (actRow w r=canonical t)))=true := by
  cases k <;> decide +kernel

private theorem normalizes {k r} (v : Machine.valid k r) :
    kindOf (Machine.tag k r)=k ∧ ∃ w, (stable k w=true ∧ stable k w.reverse=true) ∧ actRow w r=canonical (Machine.tag k r) := by
  obtain ⟨hk,yes⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (integer_cases k) r (mem_rows.mpr v))
  obtain ⟨w,good,hit⟩ := List.any_eq_true.mp yes
  exact ⟨of_decide_eq_true hk,w,Bool.and_eq_true_iff.mp (List.mem_filter.mp good).2, of_decide_eq_true hit⟩

private def axisV (a : AxisMove) (x : V) : V := vec (a.act (xyz x))
private def wordV : List AxisMove → V → V
  | [],x => x
  | a::w,x => axisV a (wordV w x)

private theorem dot_axis (a : AxisMove) (x y : V) : (axisV a x).dot (axisV a y)=x.dot y :=
  dotAct a (xyz x) (xyz y)
private theorem dot_word (w : List AxisMove) (x y : V) : (wordV w x).dot (wordV w y)=x.dot y := by
  induction w with
  | nil => rfl
  | cons a w ih => exact (dot_axis _ _ _).trans ih

private theorem twiceV (a : AxisMove) (x : V) : axisV a (axisV a x)=x := by
  cases a <;> cases x <;> simp [axisV,AxisMove.act,xyz,vec]
private theorem appendV (u v : List AxisMove) (x : V) : wordV (u++v) x=wordV u (wordV v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (axisV a) ih
private theorem cancelV (w : List AxisMove) (x : V) : wordV w (wordV w.reverse x)=x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simpa only [List.reverse_cons,appendV,wordV,ih] using twiceV a x

private theorem atPoint (w : List AxisMove) (x : Point) : ((wordMotion w).toEquiv x).val=wordV w x.val := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (axisV a) ih
private theorem atCoord (w : List AxisMove) (k : Kind) (a : Z3) : wordV w (coord k a)=coord k (axisWord w a) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [wordV,axisWord,ih]
    cases b <;> simp [axisV,coord,vec,xyz,AxisMove.act] <;> ring

private theorem seed_image {k w} (cert : stable k w=true) {x : Point} (h : seed k x) :
    seed k ((wordMotion w).toEquiv x) := by
  obtain ⟨a,mem,atx⟩ := h
  exact ⟨axisWord w a,List.contains_iff_mem.mp (List.all_eq_true.mp cert _ mem),
    (atPoint w x).trans ((congrArg (wordV w) atx).trans (atCoord _ _ _))⟩

private theorem solid_forward {k w} (cert : stable k w=true) {x : Point} (h : x ∈ solid k) :
    (wordMotion w).toEquiv x∈solid k := by
  intro n b bound
  obtain ⟨normal,rfl⟩ : ∃ t, wordV w t=n := ⟨wordV w.reverse n,cancelV _ _⟩
  rw [atPoint,dot_word]
  apply h normal b
  intro y hy
  have v := bound _ (seed_image cert hy)
  rwa [atPoint,dot_word] at v

private theorem solid_image {k w} (cert : stable k w=true ∧ stable k w.reverse=true) :
    (wordMotion w).toEquiv '' solid k=solid k := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact solid_forward cert.1 hy
  · intro hx
    refine ⟨(wordMotion w.reverse).toEquiv x,solid_forward cert.2 hx,Subtype.ext ?_⟩
    rw [atPoint,atPoint,cancelV]

theorem naming {X : Family} (f : Flag X) :
    ∃ g, Names (kindOf (flagType f)) g f (canonical (flagType f)) := by
  obtain ⟨g,copy,_,_⟩ := f.cornerFrame
  obtain ⟨r,old⟩ := has_name (f:=f) rfl copy
  rw [old.tag_eq]
  obtain ⟨kind,w,st,hit⟩ := normalizes old.good
  let U := wordMotion w
  refine ⟨U.inv.then g,kind.symm,?_,?_,?_,?_⟩
  · rw [kind,old.copy]
    have inv : U.toEquiv.symm '' solid f.kind = solid f.kind := by
      calc
        U.toEquiv.symm '' solid f.kind = U.toEquiv.symm '' (U.toEquiv '' solid f.kind) :=
          congrArg (fun S => U.toEquiv.symm '' S) (solid_image st).symm
        _ = solid f.kind := Equiv.symm_image_image ..
    change g.toEquiv '' solid f.kind = (g.toEquiv ∘ U.toEquiv.symm) '' solid f.kind
    exact (congrArg (fun S => g.toEquiv '' S) inv.symm).trans (Set.image_image ..)
  · exact (show ∀ t, Machine.valid (kindOf t) (canonical t) from by decide +kernel) _
  · change (U.toEquiv (g.toEquiv.symm f.x)).val=_
    rw [kind,←hit,atPoint,old.base,atCoord]; rfl
  · intro i
    change (U.toEquiv (g.toEquiv.symm (f.neighbor i))).val=_
    rw [kind,←hit,atPoint,old.tips,atCoord]
    fin_cases i <;> rfl

#print axioms naming

/-- Two arbitrary placed flags, possibly belonging to different geometric
families. This asks about one cell and four points. -/
structure Match {X Y : Family} (g : Motion) (f : Flag X) (h : Flag Y) : Prop where
  kind : f.kind=h.kind
  cell : g.toEquiv '' f.cell=h.cell
  root : g.toEquiv f.x=h.x
  tips : ∀ i, g.toEquiv (f.neighbor i)=h.neighbor i

private theorem pair_motion {X Y : Family} {f : Flag X} {h : Flag Y} {k r} {a b : Motion}
    (u : Names k a f r) (v : Names k b h r) : Match (a.inv.then b) f h := by
  refine ⟨u.kind.trans v.kind.symm,?_,?_,?_⟩
  · rw [u.copy,v.copy,Set.image_image]
    apply congrArg (fun t : Point→Point => t '' solid k)
    funext x
    exact congrArg b.toEquiv (a.toEquiv.symm_apply_apply x)
  · exact b.toEquiv.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext (u.base.trans v.base.symm))
  · intro i
    exact b.toEquiv.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext ((u.tips i).trans (v.tips i).symm))

theorem matching {X Y : Family} (f : Flag X) (h : Flag Y) :
    flagType f=flagType h ↔ ∃! g, Match g f h := by
  constructor
  · intro same
    obtain ⟨a,u⟩ := naming f
    obtain ⟨b,v⟩ := naming h
    rw [←same] at v
    have m := pair_motion u v
    exact ⟨_,m,fun s z => four_point_unique f (z.root.trans m.root.symm)
      (fun i => (z.tips i).trans (m.tips i).symm)⟩
  · rintro ⟨g,m,_⟩
    exact type_invariant m.tips

/-- Four equal ordered physical points determine the entire placed cell. -/
theorem cell_of_tips {X Y : Family} {f : Flag X} {h : Flag Y}
    (x : f.x=h.x) (n : ∀ i, f.neighbor i=h.neighbor i) : f.cell=h.cell := by
  have t := type_invariant (g:=Motion.id) (f:=f) (h:=h) n
  obtain ⟨g,m,_⟩ := (matching f h).mp t
  have e : g=Motion.id := four_point_unique f (m.root.trans x.symm)
    (fun i => (m.tips i).trans (n i).symm)
  subst g
  simpa [Motion.id] using m.cell

#print axioms matching
#print axioms cell_of_tips

end Census.Geometry.Recovery.MarkedCell
