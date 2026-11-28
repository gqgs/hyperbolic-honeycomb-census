import GeometricLinkQuotient

/-! A recognition criterion for a marking in terms of rooted rank words:
only returns to the chosen flag, metric types reached, and reachability
in the proposed link are inputs. No state identification is an input. -/
namespace Census.Geometry.Recovery.RootLink
open Machine
variable {X : Tiling} {o : Point} {L : Type*} {G : Graph L}

def walk {A : Type*} (s : Fin 3 → A → A) (u : A) (w : List (Fin 3)) : A :=
  w.foldl (fun v r => s r v) u

theorem walk_append {A : Type*} (s : Fin 3→A→A) (u) (a b : List (Fin 3)) :
    walk s u (a++b)=walk s (walk s u a) b := List.foldl_append

private theorem undo {A : Type*} (s : Fin 3→A→A) (iv : ∀ r, Function.Involutive (s r))
    (w : List (Fin 3)) (u : A) : walk s (walk s u w) w.reverse=u := by
  induction w generalizing u with
  | nil => rfl
  | cons r w ih =>
    rw [List.reverse_cons,walk_append]
    change s r (walk s (walk s (s r u) w) w.reverse)=u
    rw [ih,iv]

private theorem endpoints {A : Type*} (s : Fin 3→A→A) (iv : ∀ r, Function.Involutive (s r))
    (u : A) (v w : List (Fin 3)) :
    walk s u v=walk s u w ↔ walk s u (v++w.reverse)=u := by
  rw [walk_append]
  constructor
  · intro h; rw [h,undo s iv]
  · intro h
    have z := congrArg (fun t => walk s t w) h
    change walk s (walk s (walk s u v) w.reverse) w=walk s u w at z
    exact (by simpa using undo s iv w.reverse (walk s u v) : _=walk s u v).symm.trans z

private theorem site_iv (r : Fin 3) : Function.Involutive (siteMove (X:=X) (o:=o) r) := by
  intro u; apply Subtype.ext
  rw [siteMove_val,siteMove_val,move_involutive r.succ]

theorem site_reachable (a b : AtSite X.val o) :
    ∃ w, walk (siteMove (X:=X)) a w=b := by
  let R (u v : AtSite X.val o) := ∃ w, walk (siteMove (X:=X)) u w=v
  have join {i j k : AtSite X.val o} (h : R i j) (g : R j k) : R i k := by
    obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := g
    exact ⟨u++v,walk_append ..⟩
  have pair {u v : AtSite X.val o} (h : SitePath u v) : R u v ∧ R v u := by
    induction h with
    | rel i j h =>
      obtain ⟨r,rfl⟩ := h
      exact ⟨⟨[r],rfl⟩,⟨[r],site_iv r i⟩⟩
    | refl i => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact ⟨join h.1 k.1,join k.2 h.2⟩
  exact (pair (physical_flags_at_site_connected a b)).1

/-- Returns and endpoint types compare the physical and candidate walks.
Every proposed flag must be accessible from the declared candidate root. -/
structure Language (G : Graph L) (u : AtSite X.val o) (x : L) : Prop where
  involutive : ∀ r, Function.Involutive (G.step r)
  reaches : ∀ y, ∃ w, walk G.step x w=y
  returns : ∀ w, walk (siteMove (X:=X)) u w=u ↔ walk G.step x w=x
  types : ∀ w, G.tag (walk G.step x w)=flagType (walk (siteMove (X:=X)) u w).val

noncomputable def recognize {u : AtSite X.val o} {x : L} (s : Language G u x) :
    Mark X o G := by
  let name (v : AtSite X.val o) := (site_reachable u v).choose
  have named (v : AtSite X.val o) : walk siteMove u (name v)=v := (site_reachable u v).choose_spec
  have eq (v w : List (Fin 3)) : walk siteMove u v=walk siteMove u w ↔
      walk G.step x v=walk G.step x w :=
    (endpoints _ site_iv u v w).trans ((s.returns _).trans (endpoints _ s.involutive x v w).symm)
  let f (v : AtSite X.val o) := walk G.step x (name v)
  have hits (w : List (Fin 3)) : f (walk siteMove u w)=walk G.step x w :=
    (eq _ _).mp (named _)
  have bij : Function.Bijective f := by
    constructor
    · intro a b g
      exact (named a).symm.trans (((eq _ _).mpr g).trans (named b))
    · intro y; obtain ⟨w,rfl⟩ := s.reaches y
      exact ⟨_,hits w⟩
  refine ⟨Equiv.ofBijective f bij,?_,?_⟩
  · intro r v
    change f (siteMove r v)=G.step r (f v)
    have h := hits (name v++[r])
    rw [walk_append,walk_append,named] at h
    exact h
  · intro v
    exact (s.types (name v)).trans (congrArg (fun t : AtSite X.val o => flagType t.val) (named v))

/-- A finite row check suffices for recognition. One may generate the tested
physical flags by following a word from the chosen actual root for each row.
No distinctness or coverage of those chosen representatives is assumed. -/
noncomputable def ofRows (count : Nat.card L=336) (root : L)
    (row : L → AtSite X.val o)
    (moves : ∀ i r, row (G.step r i)=siteMove r (row i))
    (tags : ∀ i, G.tag i=flagType (row i).val) : Mark X o G := by
  have mapword (i : L) (w : List (Fin 3)) :
      row (walk G.step i w)=walk siteMove (row i) w := by
    induction w generalizing i with
    | nil => rfl
    | cons r w ih =>
      change row (walk G.step (G.step r i) w)=walk siteMove (siteMove r (row i)) w
      rw [ih,moves]
  have onto : Function.Surjective row := by
    intro u
    obtain ⟨w,h⟩ := site_reachable (row root) u
    exact ⟨walk G.step root w,(mapword _ _).trans h⟩
  have pos : 0 < Nat.card L := by omega
  letI : Finite L := (Nat.card_pos_iff.mp pos).2
  have ho : site X.val o := (row root).property ▸ (row root).val.isSite
  let b := Equiv.ofBijective row ((Nat.bijective_iff_surjective_and_card row).mpr
    ⟨onto,count.trans (card_root_flags X ho).symm⟩)
  refine ⟨b.symm,?_,?_⟩
  · intro r u
    apply b.injective
    rw [b.apply_symm_apply]
    change siteMove r u=row (G.step r (b.symm u))
    rw [moves]
    exact congrArg (siteMove r) (b.apply_symm_apply u).symm
  · intro u
    exact (tags _).trans (congrArg (fun t : AtSite X.val o => flagType t.val) (b.apply_symm_apply u))

#print axioms ofRows
#print axioms site_reachable
#print axioms recognize
end Census.Geometry.Recovery.RootLink
