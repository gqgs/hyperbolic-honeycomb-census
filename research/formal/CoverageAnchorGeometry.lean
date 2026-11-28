import CoverageColumnsGeometry

/-! Rank zero commutes with ranks two and three in every accepted system.
A projected rank-zero equality therefore propagates throughout each such orbit. -/
namespace Census.ArchiveCoverage
open EndpointRegister TrivialMask PositiveSearch EndpointPartition TrivialPositive

def edgeRank (b : Bool) : Fin 4 := if b then 3 else 2
def walk23 (p : Problem) (x : Nat) (w : List Bool) :=
  w.foldl (fun u b => slot (if b then p.s₃ else p.s₂) u) x

def AnchorCover (p : Problem) (roots : List Nat) :=
  ∀ x<p.n, ∃ w : List Bool, walk23 p x w ∈ roots

def AnchorLanes (p q : Problem) (h s t : Nat) (roots : List Nat) : Prop :=
  ∀ x : Fin p.n, x.val∈roots → ∀ k, t.testBit k=true → active q (slot h x.val) k=true →
    ∃ i, s.testBit i=true ∧ laneMatch p q h x.val i k=true

private theorem anchor_zero {p q : Problem} {h s t e f : Nat} {is js : List Nat} {roots}
    (fixed : Static p q h) (cp : clean p=true) (cq : clean q=true)
    (sa : assembled p is=some e) (ta : assembled q js=some f)
    (bs : mask is=s) (bt : mask js=t) (ok : AnchorLanes p q h s t roots)
    (x : Fin p.n) (root : x.val∈roots) : slot h (slot e x.val)=slot f (slot h x.val) := by
  have ct := (of_assembly q js f ta).count (slot h x.val)
  obtain ⟨k,hk,act⟩ := List.countP_pos_iff.mp
    (show 0<js.countP (active q (slot h x.val)) by rw [ct]; simp [fixed.bound x])
  obtain ⟨i,hi,both⟩ := ok x root k (by simpa [←bt] using hk) act
  have mem : i∈is := by simpa [←bs] using hi
  cases si : p.options[i]? with
  | none => simp [laneMatch,si] at both
  | some u =>
    cases tk : q.options[k]? with
    | none => simp [laneMatch,si,tk] at both
    | some v =>
      have pair : u.domain.testBit x.val=true ∧ slot h (slot u.value x.val)=slot v.value (slot h x.val) := by
        simpa [laneMatch,si,tk] using both
      have dom : v.domain.testBit (slot h x.val)=true := by simpa [active,tk] using act
      rw [installed_lane cp sa mem x.isLt si pair.1,installed_lane cq ta hk (fixed.bound x) tk dom]
      exact pair.2

private theorem along {p q : Problem} {h e f roots} (a : Accepted p e) (b : Accepted q f)
    (fixed : Static p q h) (anchors : AnchorCover p roots)
    (atRoot : ∀ x : Fin p.n, x.val∈roots → slot h (slot e x.val)=slot f (slot h x.val)) : EqZero p h e f := by
  let F (x : Fin p.n) : Fin q.n := ⟨slot h x.val,fixed.bound x⟩
  let equal (x : Fin p.n) := F (a.rank 0 x)=b.rank 0 (F x)
  have fixedRank (d : Bool) (x : Fin p.n) :
      F (a.rank (edgeRank d) x)=b.rank (edgeRank d) (F x) := by
    cases d with
    | false => exact Fin.ext (fixed.two x)
    | true => exact Fin.ext (fixed.three x)
  have commutes {P E} (u : Accepted P E) (d : Bool) :
      Function.Commute (u.rank 0) (u.rank (edgeRank d)) := by
    cases d with
    | false => exact u.commute02
    | true => exact u.commute03
  have pull (d : Bool) (x : Fin p.n) : equal (a.rank (edgeRank d) x) → equal x := by
    unfold equal
    rw [commutes a d x,fixedRank,fixedRank,commutes b d]
    exact fun he => (b.rank_back (edgeRank d)).injective he
  have liftWord (x : Fin p.n) (w : List Bool)
      (mem : walk23 p x.val w∈roots) : equal x := by
    induction w generalizing x with
    | nil => exact Fin.ext (atRoot x mem)
    | cons d w ih =>
      apply pull d
      apply ih
      cases d <;> exact mem
  intro x
  obtain ⟨w,mem⟩ := anchors x.val x.isLt
  exact congrArg Fin.val (liftWord x w mem)

theorem equivalent_of_anchor_lanes {p q : Problem} {h s t roots} (fixed : Static p q h)
    (cp : clean p=true) (cq : clean q=true) (anchors : AnchorCover p roots)
    (ok : AnchorLanes p q h s t roots) : Equivalent p s q t := by
  intro hp hq i j e f a b _ _ bs bt sa ta u v
  exact maps_of_projection hp a hq b fixed
    (along a b fixed anchors (anchor_zero fixed cp cq sa ta bs bt ok)) u v

theorem equivalentAnchorBucket {p q c h bucket targets data roots}
    (fixed : Static p q h) (cp : clean p=true) (cq : clean q=true) (anchors : AnchorCover p roots)
    (checks : ∀ x∈roots, CoverageColumns.test p q c h bucket targets data x=true) (j : Nat)
    (hit : bucket.testBit j=true) : Equivalent p (mask (ids p c j)) q (mask targets) :=
  equivalent_of_anchor_lanes fixed cp cq anchors (fun _ root _ member act =>
    CoverageColumns.witness (checks _ root) hit member act)

#print axioms equivalent_of_anchor_lanes
end Census.ArchiveCoverage
