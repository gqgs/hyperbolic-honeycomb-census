import ArchiveAnchorArithmetic
namespace Census.ArchiveAnchorArithmetic

structure Layout where
  roots : Nat
  probes : Nat
  support : Nat → Nat → Nat
deriving Inhabited

structure Reading where
  tag : Nat
  mask : Nat
  row : Row
deriving Inhabited

def Reading.name (x : Reading) := (x.tag,x.mask)
def Reading.code (x : Reading) := (x.tag / 16)*modulus+x.row.key

def permitted (L : Layout) (x : Reading) :=
  (List.range (L.roots*L.probes)).all fun j =>
    let v := (x.row.fields >>> (11*j)) % 2048
    let m := L.support j v
    x.mask &&& m != 0

structure Index where
  offsets : Nat → Nat
  widths : Nat → Nat
  positions : Nat → Nat

def unpack (pages : Nat → Nat) (width i : Nat) : Nat :=
  (pages (i/32) >>> (width*(i%32))) % 2^width

/-- Values at keys outside the supplied census have no significance.
Checking the inverse value for every named index establishes injectivity. -/
def inverse (idx : Index) (key : Nat) : Nat :=
  let b := key%1024
  let j := unpack idx.offsets 18 b + (key/1024)%(unpack idx.widths 12 b)
  unpack idx.positions 14 j

def rowValid (L : Nat → Layout) (idx : Index) (number : Nat) (x : Reading) :=
  let data := L x.tag
  valid data.roots data.probes x.row && permitted data x && (inverse idx x.code == number)

def chain (L : Nat → Layout) (idx : Index) : Nat → List Reading → Bool
  | _, [] => true
  | n,x::xs => rowValid L idx n x && chain L idx (n+1) xs

theorem chain_join {L idx n xs ys} (l : chain L idx n xs = true)
    (r : chain L idx (n+xs.length) ys = true) : chain L idx n (xs++ys)=true := by
  induction xs generalizing n with
  | nil => simpa using r
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp l
    apply Bool.and_eq_true_iff.mpr
    exact ⟨head,ih tail (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using r)⟩

theorem chain_at {L idx n xs} (ok : chain L idx n xs=true) (i : Nat) (hi : i<xs.length) :
    rowValid L idx (n+i) xs[i]=true := by
  induction xs generalizing n i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => simpa using h
    | succ j => simpa only [List.getElem_cons_succ,Nat.add_succ,Nat.succ_add] using
        (ih t j (by simpa using hi))

theorem code_injective {L idx xs} (ok : chain L idx 0 xs=true) :
    Function.Injective (fun i : Fin xs.length => (xs.get i).code) := by
  intro i j h
  have atIndex (b : Fin xs.length) : inverse idx (xs.get b).code=b.val := by
    have g := chain_at ok b.val b.isLt
    simpa only [rowValid,Bool.and_eq_true,beq_iff_eq,Nat.zero_add,List.get_eq_getElem] using
      (Bool.and_eq_true_iff.mp g).2
  exact Fin.ext (((atIndex i).symm.trans (congrArg (inverse idx) h)).trans (atIndex j))

#print axioms code_injective
end Census.ArchiveAnchorArithmetic
