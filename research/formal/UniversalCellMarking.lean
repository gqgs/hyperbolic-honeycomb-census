import UniversalCellData

/-! Unconditional rank-three markings for the actual three full cell
templates. Root selection depends only on the initial state's metric
type. Every row transition, including non-tree seams, is proved. -/
namespace Census.UniversalCell
open RegisterMarks RegisterGauge EndpointRegister
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private def choose (s : Fin 7) : Fin 17 :=
  (#[14,16,14,16,14,16,15] : Array (Fin 17))[s.val]!
private def root (s : Fin 7) : (library (choose s)).Row :=
  Fin.ofNat _ ((#[8,0,3,2,0,7,0] : Array Nat)[s.val]!)
private def data (s : Fin 7) : Packed :=
  if choose s=14 then data14 else if choose s=15 then data15 else data16

private theorem pass : (s : Fin 7) → passes (library (choose s)) (data s)=true
  | ⟨0,_⟩ => pass14
  | ⟨1,_⟩ => pass16
  | ⟨2,_⟩ => pass14
  | ⟨3,_⟩ => pass16
  | ⟨4,_⟩ => pass14
  | ⟨5,_⟩ => pass16
  | ⟨6,_⟩ => pass15
  | ⟨n+7,hn⟩ => False.elim (by omega)

private theorem root_exact (s : Fin 7) :
    (library (choose s)).omitted=3 ∧ tag (library (choose s)) (root s)=s := by decide +revert +kernel

def marking {p : Problem} {e : Nat} (hp : p∈suppliedTables) (a : Accepted p e) (x : Fin p.n) :
    Located a library 3 x :=
  locate hp a (choose (stateType x)) (pass _) (root_exact _).1 (root _) x (root_exact _).2.symm

#print axioms marking
end Census.UniversalCell
