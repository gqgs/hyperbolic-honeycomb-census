import OneCapStraightData
import OneCapPhysicalMetric
namespace Census.OneCap.Straight
open Projective Geometry Physical SiteSolids
set_option maxRecDepth 120000
set_option maxHeartbeats 0

abbrev Dir := Fin 30
def vec (d : Dir) := Links.vs0[d.val]!
def col (d : Dir) : Z4 := four (vec d).1 (vec d).2.1 (vec d).2.2 24
def orig : Z4 := four 0 0 0 1
def path (d : Dir) := dirPaths[d.val]!
def row (e : Fin 2) (d : Dir) : ResidueData.Row e 0 := (path d).foldl ResidueData.nextRow (RootData.start e)
def st (e : Fin 2) (d : Dir) := ResidueData.state (row e d)
def mat (e : Fin 2) (d : Dir) := ResidueData.frameMat (ResidueData.frame (row e d))
def nativeDir (d : Dir) : Dir := nativeDirs[d.val]!
def backDir (e : Fin 2) (d : Dir) : Dir := backDirs[30*e.val+d.val]!
def straightAt (d : Dir) := decide (∃ t : Dir, ip4 (col d) (col t)^2 = 16129*81)

theorem lengths (d : Dir) : ip4 (col d) (col d) = 9 ∧ Links.dot (vec d) (vec d) = 81 := by
  decide +revert +kernel

theorem origin_hit (d : Dir) : ∃ (f : Fin 56) (i : Fin 3), setup0.fan.ray f i = vec d := by
  decide +revert +kernel

def seedTest (f : Fin 56) : Bool := (RootData.sitesOf f).all fun z =>
  let v := RootData.column f z
  decide (v 3 ^ 2 = 64 * ip4 v v → ∃ d : Dir, samePlace v (col d))
theorem seed_checked (f : Fin 56) : seedTest f = true := by fin_cases f <;> decide +kernel

theorem edgeCode (e : Fin 2) (d : Dir) :
    0 ∉ path d ∧
    samePlace (imv (shiftMat e (st e d) 0) orig) (col (nativeDir d)) ∧
    samePlace (imv (mat e d) (col (nativeDir d))) (col d) ∧
    samePlace (imv (shiftMat e (st e d) 0) (col (backDir e d))) orig ∧
    samePlace (imv (mat e d) orig) orig := by
  fin_cases e <;> decide +revert +kernel

theorem straight_is_antipode (d : Dir) :
    straightAt d = true ↔ ∃ t : Dir, vec t = -(vec d) := by decide +revert +kernel

theorem incidence_counts :
    (List.finRange 30).countP (fun d => straightAt d != straightAt (backDir 0 d)) = 0 ∧
    (List.finRange 30).countP (fun d => straightAt d != straightAt (backDir 1 d)) = 6 := by decide +kernel

theorem matches_zero (d : Dir) : straightAt d = straightAt (backDir 0 d) := by decide +revert +kernel
theorem mismatch_one : straightAt (1:Dir) ≠ straightAt (backDir 1 1) := by decide +kernel

#print axioms edgeCode
#print axioms incidence_counts
end Census.OneCap.Straight
