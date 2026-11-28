import ArchiveAnchorBridge
import ArchiveAnchorLedgerFacts
import ArchiveEdgeLane

/-! Semantic interpretation of an endpoint-independent local transition dictionary. -/
namespace Census.ArchiveAnchorStatic
open Geometry EndpointRegister EndpointLanguage UniversalCell UniversalSite RegisterGauge RegisterMarks
open ArchiveEdge ArchiveAnchorArithmetic ArchiveColor TrivialMask

structure Lexicon where
  tests : List LocalWord
  decode : Nat → Nat

def Lexicon.color (D : Lexicon) (p : Problem) (x : Fin p.n) := D.decode (observe p D.tests x.val)

theorem Lexicon.compatible (D : Lexicon) {I : Type*} {p : I → Problem} {e : I → Nat}
    (a : ∀ i, Accepted (p i) (e i)) : compatible a (fun i x => D.color (p i) x) := by
  intro i j x y h
  apply congrArg D.decode
  apply congrArg (pack 8)
  apply List.map_congr_left
  intro w _
  have z := congrArg Fin.val (h (w.map Raw.liftRank))
  change slot (p i).tags (run (a i).rank x (w.map Raw.liftRank)).val % 7 =
    slot (p j).tags (run (a j).rank y (w.map Raw.liftRank)).val % 7 at z
  simpa only [Raw.walk_val] using z

structure Setup where
  anchor : Nat
  probe : Nat → LocalWord
  back : Nat → LocalWord

def Setup.fullProbe (C : Setup) (j : Nat) : List (Fin 4) := (C.probe j).map Raw.liftRank ++ [0]
def Setup.returnWord (C : Setup) (v : Nat) : List (Fin 4) := (C.back v).map Raw.liftRank

structure Frame where
  label : Nat → Nat
  root : Nat → Nat
  site : Nat → Nat
  post : Nat → Nat

def BoxSound (p : Problem) (x : Nat) (post box : Nat → Nat) : Prop :=
  ∀ v i, (box v).testBit i = true → possible p x post v i = true

theorem boxOne {p x post} (v b : Nat) (ids : List Nat)
    (bits : mask ids = b) (all : ids.all (possible p x post v) = true) :
    BoxSound p x post (fun t => if t == v then b else 0) := by
  intro t i h
  by_cases hv : t=v
  · subst t
    have hb : (mask ids).testBit i = true := by simpa [bits] using h
    exact List.all_eq_true.mp all i (by simpa using hb)
  · simp [hv] at h

theorem boxSplit {p x post f g} (k : Nat) (lo : BoxSound p x post f)
    (hi : BoxSound p x post g) : BoxSound p x post (fun t => if t < k then f t else g t) := by
  intro t i hit
  by_cases h : t < k
  · exact lo t i (by simpa [h] using hit)
  · exact hi t i (by simpa [h] using hit)

structure Checked (p : Problem) (D : Lexicon) (C : Setup) (L : Layout) (F : Frame) : Prop where
  nonempty : 0 < p.n
  clean : PositiveSearch.clean p = true
  labels : ∀ x : Fin p.n, D.color p x = F.label x.val
  roots : ∀ x : Fin p.n, F.label x.val=C.anchor ↔ ∃ u : Fin L.roots, F.root u.val=x.val
  root_bound : ∀ u : Fin L.roots, F.root u.val<p.n
  starts : ∀ (u : Fin L.roots) (j : Fin L.probes),
    reach p (F.root u.val) (C.probe j.val)=F.site (u.val*L.probes+j.val)
  destinations : ∀ x : Fin p.n, F.post x.val / 8 = F.label x.val ∧
    F.post x.val % 8 < L.roots ∧ reach p x.val (C.back (F.label x.val)) = F.root (F.post x.val % 8)
  box : ∀ (u : Fin L.roots) (j : Fin L.probes),
    BoxSound p (F.site (u.val*L.probes+j.val)) F.post (L.support (u.val*L.probes+j.val))

private theorem boxHit {p ids e m x v b} {post : Nat → Nat} (h : BoxSound p x post b)
    (clean : PositiveSearch.clean p=true) (asm : assembled p ids=some e) (bits : mask ids=m)
    (hx : x<p.n) (hit : m &&& b v ≠ 0) : post (slot e x)=v := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hit
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  have ok := h v i hi.2
  have inIds : i∈ids := by simpa [←bits] using hi.1
  cases get : p.options[i]? with
  | none => simp [possible,get] at ok
  | some u =>
    have use : u.domain.testBit x = true ∧ post (slot u.value x)=v := by simpa [possible,get] using ok
    rw [PositiveSearch.installed_lane clean asm inIds hx get use.1,use.2]

variable {I : Type*} {p : I → Problem} {e : I → Nat} (a : ∀ i, Accepted (p i) (e i))
    (i : I) {D : Lexicon} {C : Setup} {L : Layout} {F : Frame}
    (ok : Checked (p i) D C L F) {ids : List Nat} {r : Reading}
    (asm : assembled (p i) ids=some (e i)) (bits : mask ids=r.mask) (allow : permitted L r=true)

private def rootFin (u : Nat) : Fin (p i).n :=
  if h : u < L.roots then ⟨F.root u,ok.root_bound ⟨u,h⟩⟩ else ⟨0,ok.nonempty⟩

private theorem root_val {u : Nat} (h : u<L.roots) : (rootFin i ok u).val=F.root u := by
  simp [rootFin,h]

include asm bits allow in
private theorem read (u : Fin L.roots) (j : Fin L.probes) :
    let y := run (a i).rank (rootFin i ok u.val) (C.fullProbe j.val)
    F.post y.val=atField r.row.fields L.probes u.val j.val := by
  let q := run (a i).rank (rootFin i ok u.val) ((C.probe j.val).map Raw.liftRank)
  have atSite : q.val = F.site (u.val*L.probes+j.val) := by
    change (run (a i).rank (rootFin i ok u.val) ((C.probe j.val).map Raw.liftRank)).val = _
    rw [Raw.walk_val,root_val i ok u.isLt,ok.starts u j]
  have actual := boxHit (ok.box u j) ok.clean asm bits
    (atSite ▸ q.isLt) (supports_field allow u.isLt j.isLt)
  change F.post (run (a i).rank (rootFin i ok u.val) (((C.probe j.val).map Raw.liftRank) ++ [0])).val = _
  rw [UniversalCell.append]
  change F.post (slot (e i) q.val) = _
  rwa [atSite]

def coordinates : ArchiveAnchorBridge.Coordinates a (fun n x => D.color (p n) x)
    C.fullProbe C.returnWord L.probes i C.anchor L.roots r.row where
  root := rootFin i ok
  roots x := by
    rw [ok.labels x,ok.roots x]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨u.val,u.isLt,Fin.ext ((root_val i ok u.isLt).trans h)⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨⟨u,hu⟩,(root_val i ok hu).symm.trans (congrArg Fin.val h)⟩
  observation u hu j hj := by
    let y := run (a i).rank (rootFin i ok u) (C.fullProbe j)
    change D.color (p i) y = _
    rw [ok.labels y,←(ok.destinations y).1]
    exact congrArg (· / 8) (read a i ok asm bits allow ⟨u,hu⟩ ⟨j,hj⟩)
  returns u hu j hj := by
    let y := run (a i).rank (rootFin i ok u) (C.fullProbe j)
    have rd : F.post y.val = atField r.row.fields L.probes u j :=
      read a i ok asm bits allow ⟨u,hu⟩ ⟨j,hj⟩
    apply Fin.ext
    change (run (a i).rank y ((C.back (D.color (p i) y)).map Raw.liftRank)).val = _
    rw [Raw.walk_val,ok.labels y,(ok.destinations y).2.2,←show F.post y.val%8 =
      ArchiveAnchorArithmetic.next r.row.fields L.probes u j from congrArg (·%8) rd]
    exact (root_val i ok (ok.destinations y).2.1).symm

#print axioms Lexicon.compatible
#print axioms coordinates
end Census.ArchiveAnchorStatic
