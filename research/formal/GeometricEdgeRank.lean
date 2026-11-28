import GeometricEdgeChoice

namespace Census.Geometry.Recovery.Edge
variable {X Y : Family}

private theorem cosh_symm (a b : Point) : coshSq a b=coshSq b a := by simp only [coshSq,V.dot]; ring

theorem flag_corner (f : Flag X) : corner f.kind f.cell f.x := by
  obtain ⟨g,h,x,_⟩ := f.cornerFrame
  exact ⟨g,h,x⟩
theorem edge_corner (f : Flag X) (i : Fin 3) : corner f.kind f.cell (f.neighbor i) := by
  obtain ⟨g,h,_,n⟩ := f.cornerFrame
  exact ⟨g,h,n i⟩

/-- The first position selects the edge. The other two positions specify
the two ways of continuing around its incident faces in this solid. -/
structure Across (f h : Flag X) : Prop where
  kind : h.kind=f.kind
  cell : h.cell=f.cell
  root : h.x=f.neighbor 0
  head : h.neighbor 0=f.x
  turn : ∀ i : Fin 3, i≠0 → Turn f.x (f.neighbor 0) (f.neighbor i) (h.neighbor i)

theorem Across.symm {f h : Flag X} (a : Across f h) : Across h f where
  kind := a.kind.symm
  cell := a.cell.symm
  root := a.head.symm
  head := a.root.symm
  turn i hi := by rw [a.root,a.head]; exact reverse (a.turn i hi)

theorem Across.choice {f h : Flag X} (a : Across f h) (i : Fin 3) (ne : i≠0) :
    Pick f.kind f.cell f.x (f.neighbor 0) (f.neighbor i) (h.neighbor i) := by
  refine ⟨?_,?_,?_,a.turn i ne⟩
  · rw [← a.cell,← a.kind]
    exact edge_corner h i
  · rw [← a.root]
    exact h.edges i
  · rw [← a.head]
    exact fun e => ne (h.separate e)

private theorem sole (f : Flag X) {i : Fin 3} (ne : i≠0) :
    ∃! d, Pick f.kind f.cell f.x (f.neighbor 0) (f.neighbor i) d :=
  unique_pick (flag_corner f) (edge_corner f 0) (edge_corner f i) (f.edges 0) (f.edges i)
    (fun e => ne (f.separate e).symm)

private theorem make (f : Flag X) : ∃ h, Across f h := by
  obtain ⟨d,hd,_⟩ := sole f (i:=1) (by decide)
  obtain ⟨e,he,_⟩ := sole f (i:=2) (by decide)
  have non : d≠e := by
    rintro rfl
    have back := unique_pick (edge_corner f 0) (flag_corner f) hd.1
      (by rw [cosh_symm]; exact f.edges 0) hd.2.1 hd.2.2.1.symm
    have get (i : Fin 3) (ne : i≠0) (h : Turn f.x (f.neighbor 0) (f.neighbor i) d) :
        Pick f.kind f.cell (f.neighbor 0) f.x d (f.neighbor i) :=
      ⟨edge_corner f i,f.edges i,fun t => ne (f.separate t),reverse h⟩
    have eq := back.unique (get 1 (by decide) hd.2.2.2) (get 2 (by decide) he.2.2.2)
    exact (by decide : (1:Fin 3)≠2) (f.separate eq)
  let n : Fin 3 → Point := Fin.cases f.x (Fin.cases d (fun _ => e))
  have corners (i : Fin 3) : corner f.kind f.cell (n i) := by
    fin_cases i
    · exact flag_corner f
    · exact hd.1
    · exact he.1
  have inj : Function.Injective n := by
    intro i j equal
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hd.2.2.1 equal.symm)
    · exact False.elim (he.2.2.1 equal.symm)
    · exact False.elim (hd.2.2.1 equal)
    · rfl
    · exact False.elim (non equal)
    · exact False.elim (he.2.2.1 equal)
    · exact False.elim (non equal.symm)
    · rfl
  let h : Flag X := {
    kind := f.kind
    cell := f.cell
    x := f.neighbor 0
    neighbor := n
    memberX := f.memberX
    separate := inj
    edges := by
      intro i
      fin_cases i
      · change coshSq (f.neighbor 0) f.x=64
        rw [cosh_symm]; exact f.edges 0
      · exact hd.2.1
      · exact he.2.1
    cornerFrame := by
      obtain ⟨g,c,_,t⟩ := f.cornerFrame
      exact ⟨g,c,t 0,fun i => ((intrinsicCorners c _ _).mp (corners i)).2⟩ }
  refine ⟨h,⟨rfl,rfl,rfl,rfl,?_⟩⟩
  intro i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · exact hd.2.2.2
  · exact he.2.2.2

private theorem flag_ext {f h : Flag X} (k : f.kind=h.kind) (c : f.cell=h.cell) (x : f.x=h.x)
    (n : f.neighbor=h.neighbor) : f=h := by cases f; cases h; congr

theorem determinism {f h j : Flag X} (a : Across f h) (b : Across f j) : h=j := by
  apply flag_ext (a.kind.trans b.kind.symm) (a.cell.trans b.cell.symm) (a.root.trans b.root.symm)
  funext i
  by_cases ne : i=0
  · subst i; exact a.head.trans b.head.symm
  · exact (sole f ne).unique (a.choice i ne) (b.choice i ne)

noncomputable def next (f : Flag X) : Flag X := (make f).choose
theorem across (f : Flag X) : Across f (next f) := (make f).choose_spec

theorem involution (f : Flag X) : next (next f) = f :=
  determinism (across (next f)) (across f).symm

theorem equivariant (g : Motion) (m : maps g X Y) (f : Flag X) :
    next (mapsFlag g m f) = mapsFlag g m (next f) := by
  apply determinism (across _)
  have a := across f
  exact ⟨a.kind,congrArg (g.toEquiv '' ·) a.cell,congrArg g.toEquiv a.root,congrArg g.toEquiv a.head,
    fun i hi => (transport g ..).mpr (a.turn i hi)⟩

private theorem transported_matches {g : Motion} {f h : Flag X} (m : maps g X X) (eq : Matches g f h) :
    mapsFlag g m f=h := flag_ext eq.1 eq.2.1 eq.2.2.1 (funext eq.2.2.2)

theorem respects {f h : Flag X} (rel : (flagOrbits X).r f h) : (flagOrbits X).r (next f) (next h) := by
  obtain ⟨g,m,eq⟩ := rel
  have out := (equivariant g m f).symm.trans (congrArg next (transported_matches m eq))
  have hk := congrArg Flag.kind out
  have hc := congrArg Flag.cell out
  have hx := congrArg Flag.x out
  have hn (i : Fin 3) := congrArg (fun s : Flag X => s.neighbor i) out
  exact ⟨g,m,hk,hc,hx,hn⟩

noncomputable def rankZero : Equiv.Perm (Quotient (flagOrbits X)) where
  toFun := Quotient.map next (fun _ _ r => respects r)
  invFun := Quotient.map next (fun _ _ r => respects r)
  left_inv x := by induction x using Quotient.inductionOn with | _ f => exact congrArg _ (involution f)
  right_inv x := by induction x using Quotient.inductionOn with | _ f => exact congrArg _ (involution f)

#print axioms equivariant
#print axioms rankZero
end Census.Geometry.Recovery.Edge
