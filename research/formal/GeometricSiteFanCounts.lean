import GeometricSiteContinuation

/-! Arithmetic closure of the five actual wedge rotations. In the length
range 1..9, positive-real return alone forces the five multiplicity patterns. -/
namespace Census.Geometry.Recovery.SiteSphere.Wedge
abbrev G := Int × Int
def mul (u v : G) : G := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def step (j : Fin 5) : G := (wedgeRe j,wedgeIm j)
def power (x : G) : Nat → G | 0 => (1,0) | n+1 => mul x (power x n)
def product : List (Fin 5) → G | [] => (1,0) | k::t => mul (step k) (product t)
def counted (a b c d e : Nat) : G := mul (power (step 0) a) (mul (power (step 1) b)
  (mul (power (step 2) c) (mul (power (step 3) d) (power (step 4) e))))
def pattern (a b c d e : Nat) : Bool :=
  [(1,2,2,0,0),(1,2,0,1,2),(0,0,4,2,0),(0,0,2,3,2),(0,0,0,4,4)].contains (a,b,c,d,e)
def closed (z : G) : Bool := decide (0<z.1 ∧ z.2=0)

private theorem assoc (x y z : G) : mul (mul x y) z=mul x (mul y z) := by ext <;> simp [mul] <;> ring
private theorem comm (x y : G) : mul x y=mul y x := by ext <;> simp [mul] <;> ring
private instance : Std.Associative mul := ⟨assoc⟩
private instance : Std.Commutative mul := ⟨comm⟩

theorem by_counts (w : List (Fin 5)) : product w = counted (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4) := by
  induction w with
  | nil => decide
  | cons j t ih =>
    rw [product,ih]
    fin_cases j <;> simp [counted,power,Fin.ext_iff] <;> ac_rfl

private theorem counts_sum (w : List (Fin 5)) : w.count 0+w.count 1+w.count 2+w.count 3+w.count 4=w.length := by
  induction w with
  | nil => rfl
  | cons j t h => fin_cases j <;> simp [Fin.ext_iff] <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan (a : Fin 10) : ∀ b : Fin (10-a.val), ∀ c : Fin (10-a.val-b.val),
    ∀ d : Fin (10-a.val-b.val-c.val), ∀ e : Fin (10-a.val-b.val-c.val-d.val),
    a.val+b.val+c.val+d.val+e.val≠0 → closed (counted a b c d e)=true → pattern a b c d e=true := by
  fin_cases a <;> decide +kernel

theorem five_fans (w : List (Fin 5)) (low : 0<w.length) (high : w.length<10)
    (returning : closed (product w)=true) :
    pattern (w.count 0) (w.count 1) (w.count 2) (w.count 3) (w.count 4)=true := by
  have n := counts_sum w
  rw [by_counts] at returning
  have classify (a b c d e : Nat) (lo : 0<a+b+c+d+e) (hi : a+b+c+d+e<10) :
      closed (counted a b c d e)=true → pattern a b c d e=true :=
    scan ⟨a,by omega⟩ ⟨b,by change b<10-a; omega⟩ ⟨c,by change c<10-a-b; omega⟩
      ⟨d,by change d<10-a-b-c; omega⟩ ⟨e,by change e<10-a-b-c-d; omega⟩ (by change a+b+c+d+e≠0; omega)
  exact classify _ _ _ _ _ (by omega) (by omega) returning

theorem at_most_one_tetra (w : List (Fin 5)) (non : 0<w.length) (size : w.length<10)
    (returns : closed (product w)=true) : w.count 0≤1 := by
  have hit := five_fans w non size returns
  simp [pattern] at hit
  rcases hit with h|h|h|h|h <;> omega

/-- The actual corner is acute and its squared cosine is at most 16/25.
This uses the tangent vectors of the geometric triangle directly. -/
theorem actual_bound {Y : Family} (f : Geometry.Flag Y) :
    let a := xyz3 f 0; let b := projectTangent a (xyz3 f 1); let c := projectTangent a (xyz3 f 2)
    let u := dot b c; let v := |triple a b c|/3
    0<u ∧ 0<v ∧ 25*u^2≤16*(u^2+v^2) := by
  dsimp only
  obtain ⟨j,m,mp,rr,ii⟩ := wedge_rotation f
  rw [rr,ii]
  have data : ∀ j : Fin 5, 0<wedgeRe j ∧ 0<wedgeIm j ∧ 25*(wedgeRe j)^2≤16*((wedgeRe j)^2+(wedgeIm j)^2) := by decide +kernel
  obtain ⟨rp,ip,bound⟩ := data j
  refine ⟨mul_pos mp (by exact_mod_cast rp),mul_pos mp (by exact_mod_cast ip),?_⟩
  have b : (25:ℝ)*(wedgeRe j:ℝ)^2≤16*((wedgeRe j:ℝ)^2+(wedgeIm j:ℝ)^2) := by exact_mod_cast bound
  nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg m)]

/-- Once the five words have been attached to all physical vertex fans,
the corner incidence equations already imply the Euler vertex total. -/
theorem aggregate (A B C D E : Nat) (tetra : A+B=24) (octBase : 2*A+4*C+2*D=48)
    (truncApex : B+2*C+3*D+4*E=24) :
    A+B+C+D+E=30 ∧ B=2*C+D ∧ C+D+E=6 := by omega

def aggregatePairs := (List.finRange 7).flatMap (fun c =>
  ((List.finRange 7).filter fun d => c.val+d.val≤6).map (fun d => (c,d)))

theorem aggregate_count : aggregatePairs.length=28 := by decide +kernel
theorem aggregate_pair_iff (c d : Fin 7) : (c,d)∈aggregatePairs ↔ c.val+d.val≤6 := by
  simp [aggregatePairs]

#print axioms actual_bound
#print axioms aggregate
#print axioms five_fans
#print axioms at_most_one_tetra
end Census.Geometry.Recovery.SiteSphere.Wedge
