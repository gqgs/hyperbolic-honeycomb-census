import GeometricPhysicalChartWords
import GeometricEndpointFan
import GeometricVertexFanOrbit

/-! Physical flags about a single directed edge form one two-rank component.
Following a fixed word for each row recovers a whole chart from one image. -/
namespace Census.Geometry.Recovery.PhysicalChart
open Machine EdgeFan SiteSphere.VertexFan
variable {X : Tiling} {o y z : Point} {L : Type*} {G : RootLink.Graph L}

def walk (G : RootLink.Graph L) := run (fun r => G.step r.succ)

def rooted (f : Fiber X o y) : AtSite X.val o := ⟨f.val,f.property.1⟩

def row (m : RootLink.Mark X o G) (f : Fiber X o y) : L := m.e (rooted f)

theorem row_inj (m : RootLink.Mark X o G) : Function.Injective (row (y:=y) m) :=
  fun _ _ h => Subtype.ext (congrArg (fun t : AtSite X.val o => t.val) (m.e.injective h))

private theorem step_root (r : Fin 2) (f : Fiber X o y) :
    rooted (fanStep r f)=siteMove r.succ (rooted f) := by fin_cases r <;> rfl

theorem row_walk (m : RootLink.Mark X o G) (f : Fiber X o y) (w : List (Fin 2)) :
    row m (run fanStep f w)=walk G (row m f) w := by
  induction w generalizing f with
  | nil => rfl
  | cons r w ih =>
    change row m (run fanStep (fanStep r f) w)=walk G (G.step r.succ (row m f)) w
    rw [ih]
    exact congrArg (fun a => walk G a w) ((congrArg m.e (step_root r f)).trans (m.steps _ _))

theorem chart_walk (C : Chart X o y z) (f : Fiber X o y) (w : List (Fin 2)) :
    C.flags (run fanStep f w)=run fanStep (C.flags f) w := by
  induction w generalizing f with
  | nil => rfl
  | cons r w ih =>
    change C.flags (run fanStep (fanStep r f) w)=run fanStep (fanStep r (C.flags f)) w
    rw [ih,C.moves]

private def forget (u : OrientedAt X o y) : Fiber X o y := ⟨u.val.val,u.val.property,u.property.1⟩

private theorem swap_twice (f : Fiber X o y) : fanStep 0 (fanStep 0 f)=f := by
  apply Subtype.ext
  change reorder _ (reorder _ f.val)=f.val
  rw [reorder_comp,show (Equiv.swap (1:Fin 3) 2).trans (Equiv.swap 1 2)=Equiv.refl _ from
    Equiv.ext (fun i => Equiv.swap_apply_self ..)]
  rfl

private theorem face_positive (f : Fiber X o y) :
    ∃ (u : OrientedAt X o y) (w : List (Fin 2)),
      run fanStep f w=forget u ∧ run fanStep (forget u) w=f := by
  by_cases h : 0<signed f.val
  · exact ⟨⟨rooted f,f.property.2,h⟩,[],rfl,rfl⟩
  · let g := fanStep 0 f
    have pos : 0<signed g.val := by
      change 0<signed (swapSides f.val)
      rw [swap_sign]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (signed_ne _))
    exact ⟨⟨rooted g,g.property.2,pos⟩,[0],rfl,swap_twice f⟩

private theorem rotate (ho : site X.val o) (f : OrientedAt X o y) (n : Nat) :
    ∃ w, run fanStep (forget f) w=forget ((orientedPerm ho)^[n] f) := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w++[0,1],?_⟩
    rw [run_append,hw,Function.iterate_succ_apply']
    rfl

/-- The oriented gallery makes one full turn at the material edge.
Swapping the two trailing directions reaches either orientation. -/
theorem fiber_reachable (a b : Fiber X o y) : ∃ w, run fanStep a w=b := by
  let ho : site X.val o := a.property.1 ▸ a.val.isSite
  obtain ⟨u,p,hp,_⟩ := face_positive a
  obtain ⟨v,q,_,hq⟩ := face_positive b
  obtain ⟨n,hn⟩ := orbit_complete ho u v
  obtain ⟨w,hw⟩ := rotate ho u n.val
  exact ⟨(p++w)++q,by rw [run_append,run_append,hp,hw,hn,hq]⟩

def head (m : RootLink.Mark X o G) (a : L) : Point := (m.e.symm a).val.neighbor 0

theorem head_row (m : RootLink.Mark X o G) (f : Fiber X o y) : head m (row m f)=y := by
  simpa [head,row,rooted] using f.property.2

def fromRow (m : RootLink.Mark X o G) (a : L) : Fiber X o (head m a) :=
  ⟨(m.e.symm a).val,(m.e.symm a).property,rfl⟩

@[simp] theorem row_fromRow (m : RootLink.Mark X o G) (a : L) : row m (fromRow m a)=a :=
  m.e.apply_symm_apply a

theorem sameHead_iff_reachable (m : RootLink.Mark X o G) (a b : L) :
    head m a=head m b ↔ ∃ w, walk G a w=b := by
  constructor
  · intro h
    let f : Fiber X o (head m a) := ⟨(m.e.symm b).val,(m.e.symm b).property,h.symm⟩
    obtain ⟨w,hw⟩ := fiber_reachable (fromRow m a) f
    exact ⟨w,by rw [←row_fromRow m a,←row_walk,hw]; exact m.e.apply_symm_apply b⟩
  · rintro ⟨w,rfl⟩
    have h := head_row m (run fanStep (fromRow m a) w)
    rw [row_walk,row_fromRow] at h
    exact h.symm

/-- The chosen source paths are finite data. Their endpoint equations suffice
to recover the image under the actual chart on every flag of the fiber. -/
theorem reconstruct (m : RootLink.Mark X o G) (C : Chart X o y z) (f g : Fiber X o y)
    (w : List (Fin 2)) (path : walk G (row m f) w=row m g) :
    row m (C.flags g)=walk G (row m (C.flags f)) w := by
  have reach : run fanStep f w=g := row_inj m ((row_walk m f w).trans path)
  rw [←reach,chart_walk,row_walk]

theorem chart_tag (m : RootLink.Mark X o G) (C : Chart X o y z) (f : Fiber X o y) :
    G.tag (row m (C.flags f))=G.tag (row m f) :=
  (m.tags (rooted (C.flags f))).trans ((C.tags f).trans (m.tags (rooted f)).symm)

theorem chart_endpoint (m : RootLink.Mark X o G) (C : Chart X o y z) (f : Fiber X o y) :
    RootLink.label m (row m (C.flags f))=rank X 0 (RootLink.label m (row m f)) := by
  change project (X:=X) (m.e.symm (m.e (rooted (C.flags f)))).val =
    rank X 0 (project (m.e.symm (m.e (rooted f))).val)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact C.endpoint f


theorem trace_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Fin 2 → A → A) (t : Fin 2 → B → B) (k : A → Fin 7) (l : B → Fin 7)
    (f : A → B) (inj : Function.Injective f) (moves : ∀ r x, f (s r x)=t r (f x))
    (tags : ∀ x, l (f x)=k x) (a : A) (n : Nat) (b : Bool) (x : A) :
    trace t l (f a) n b (f x)=trace s k a n b x := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih =>
    simp only [trace,tags,inj.eq_iff,←moves,ih]

def signature [DecidableEq L] (G : RootLink.Graph L) (a : L) :=
  trace (fun r => G.step r.succ) G.tag a 19 false a

theorem chart_signature [DecidableEq L] (m : RootLink.Mark X o G) (C : Chart X o y z)
    (f : Fiber X o y) : signature G (row m (C.flags f))=signature G (row m f) := by
  classical
  have align {v : Point} (a : Fiber X o v) :
      signature G (row m a)=trace fanStep (fun u : Fiber X o v => flagType u.val) a 19 false a :=
    trace_map _ _ _ _ _ (row_inj m)
      (fun r u => (congrArg m.e (step_root r u)).trans (m.steps _ _))
      (fun u => m.tags (rooted u)) a 19 false a
  rw [align,align]
  exact trace_map _ _ _ _ C.flags C.flags.injective C.moves C.tags f 19 false f

#print axioms chart_signature

#print axioms fiber_reachable
#print axioms sameHead_iff_reachable
#print axioms reconstruct
end Census.Geometry.Recovery.PhysicalChart
