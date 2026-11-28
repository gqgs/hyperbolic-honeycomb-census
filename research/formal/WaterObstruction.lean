import WaterFlagOrbits
namespace Census.Waterman
open Geometry

/-- A common ambient motion placing every prescribed neighboring site of a
link in the arithmetic set. The image of its center is unrestricted. -/
def EmbedsRays (v : Array Links.V) := ∃ g : Motion, ∀ i : Fin v.size, ∃ s : Site,
  flat (g.toEquiv.symm (located s)) = (1/24:ℝ) • castT (v[i.val]!)

theorem linkDistance {p q : Point} {a b : T Int}
    (ha : dot a a=81) (hb : dot b b=81)
    (pa : flat p = (1/24:ℝ) • castT a) (pb : flat q = (1/24:ℝ) • castT b) :
    coshSq p q = ((576-7*((dot a b : Int):ℝ))/9)^2 := by
  have scale (v w : T ℝ) : dot ((1/24:ℝ) • v) ((1/24:ℝ) • w) = dot v w/576 := by
    change (_ * _) * (_ * _) + (_ * _) * (_ * _) + (_ * _) * (_ * _) = _
    unfold dot; ring
  change (1-7*dot (flat p) (flat q))^2/((1-7*dot (flat p) (flat p))*(1-7*dot (flat q) (flat q))) = _
  rw [pa,pb,scale,scale,scale,cast_dot,cast_dot,cast_dot,ha,hb]
  push_cast; ring

theorem obstructRays (v : Array Links.V) (i j : Fin v.size)
    (hi : dot v[i.val]! v[i.val]! = 81) (hj : dot v[j.val]! v[j.val]! = 81)
    (non : (576-7*dot v[i.val]! v[j.val]!) % 9 ≠ 0) : ¬ EmbedsRays v := by
  rintro ⟨g,into⟩
  obtain ⟨s,hs⟩ := into i
  obtain ⟨t,ht⟩ := into j
  have pairEq := linkDistance hi hj hs ht
  change coshSq (g.inv.toEquiv (located s)) (g.inv.toEquiv (located t)) = _ at pairEq
  rw [g.inv.metric,distanceSites] at pairEq
  let n := pair s.val t.val
  let k := 576-7*dot v[i.val]! v[j.val]!
  have cross : ((9*n : Int):ℝ)^2 = (k:ℝ)^2 := by
    dsimp [n,k]; push_cast; linarith only [pairEq]
  have z : (9*n)^2 = k^2 := by exact_mod_cast cross
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with pos|neg <;> change k%9 ≠ 0 at non <;> omega

/-- The other five labelled local models each contain a pair whose hyperbolic
distance cosine has a nontrivial denominator. -/
theorem otherLinksExcluded : ¬ EmbedsRays Links.vs0 ∧ ¬ EmbedsRays Links.vs1 ∧
    ¬ EmbedsRays Links.vs2 ∧ ¬ EmbedsRays Links.vs3 ∧ ¬ EmbedsRays Links.vs5 := by
  exact ⟨obstructRays _ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide),
    obstructRays _ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide),
    obstructRays _ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide),
    obstructRays _ ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide),
    obstructRays _ ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide)⟩
/- The first active and first inactive mirrors of the separate four-cap
chamber, in the rational coordinates used in four_cap_chamber.py. -/
namespace FourCap
def normalQ : T ℚ := (7/3,4/3,4/3)
def passive (p : H ℚ) : H ℚ := ((p.1.1,-p.1.2.2,-p.1.2.1),p.2)
def advance (p : H ℚ) := passive (flip normalQ p)
def orbit : Nat → H ℚ
  | 0 => ((0,0,0),1)
  | n+1 => advance (orbit n)
def m₀ (p : H ℚ) := dot normalQ p.1 - p.2
def m₃ (p : H ℚ) := -p.1.2.1-p.1.2.2
theorem metric (p q : H ℚ) : pair (advance p) (advance q) = pair p q := by
  have inv (v w : H ℚ) : pair (passive v) (passive w) = pair v w := by simp [passive,pair,dot]; ring
  exact (inv _ _).trans (flip_pair _ (by norm_num [normalQ,dot]) _ _)
theorem unit (n : Nat) : pair (orbit n) (orbit n) = 1 := by
  induction n with | zero => norm_num [orbit,pair,dot] | succ n ih => exact (metric _ _).trans ih

theorem recurrence (p : H ℚ) : m₀ (advance p) = (55*m₀ p+24*m₃ p)/9 ∧
    m₃ (advance p) = (-24*m₀ p-9*m₃ p)/9 := by
  constructor <;> simp [m₀,m₃,advance,passive,flip,normalQ,dot] <;> ring

def numerators : Nat → Int × Int
  | 0 => (-1,0)
  | n+1 => let v := numerators n; (55*v.1+24*v.2,-24*v.1-9*v.2)

theorem fourCapPowers (n : Nat) : m₀ (orbit n) = ((numerators n).1:ℚ)/9^n ∧
    m₃ (orbit n) = ((numerators n).2:ℚ)/9^n ∧ (numerators n).1 % 3 = 2 := by
  induction n with
  | zero => norm_num [orbit,numerators,m₀,m₃,dot,normalQ]
  | succ n ih =>
    obtain ⟨a,b,m⟩ := ih
    obtain ⟨c,d⟩ := recurrence (orbit n)
    simp only [orbit,numerators,pow_succ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat,Int.reduceNeg] at *
    rw [c,d,a,b]
    refine ⟨by ring,by ring,by omega⟩

#print axioms fourCapPowers
end FourCap
#print axioms otherLinksExcluded
end Census.Waterman
