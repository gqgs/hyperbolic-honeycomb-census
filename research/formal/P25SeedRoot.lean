import P25SeedWords


namespace Census.P25SeedSym
open TrivialMask
set_option maxRecDepth 100000
set_option maxHeartbeats 150000
set_option Elab.async false

private theorem incl (d ids : List Nat) : below (mask d) (mask ids)=true ↔ d ⊆ ids := by
  rw [below_iff]
  simp only [bit_mask,decide_eq_true_eq]
  rfl

private theorem singleton_mask (i : Nat) : mask [i]=2^i := by
  simp [mask,PositiveSearch.optionMask]

private theorem stop {d : List Nat} (h : count p2_5 (mask d)=0) {ids : List Nat}
    (valid : ids ∈ fullSolutions p2_5) : ¬d⊆ids := by
  intro sub
  have pos : 0 < (fullSolutions p2_5).countP (fun ys=>below (mask d) (mask ys)) := List.countP_pos_iff.mpr ⟨ids,valid,(incl d ids).mpr sub⟩
  change 0 < count p2_5 (mask d) at pos
  omega

private theorem exclusive {d : List Nat} (hd : d ∈ p2_5.rows)
    {a b : Nat} (ha : a ∈ d) (hb : b ∈ d) {ids : List Nat}
    (valid : ids∈fullSolutions p2_5) (aa : a ∈ ids) (bb : b ∈ ids) : a=b := by
  obtain ⟨j,hj⟩ := one_hit good_p2_5 valid hd
  have x : a∈d.filter (mask ids).testBit := List.mem_filter.mpr ⟨ha,by simpa using aa⟩
  have y : b∈d.filter (mask ids).testBit := List.mem_filter.mpr ⟨hb,by simpa using bb⟩
  rw [hj] at x y
  exact (List.mem_singleton.mp x).trans (List.mem_singleton.mp y).symm

private theorem r14 : [258,259,260,261,262,263] ∈ p2_5.rows :=
  List.mem_of_getElem? (show p2_5.rows[14]?=some [258,259,260,261,262,263] from by decide +kernel)
private theorem r16 : [260,261,268,269,270,271] ∈ p2_5.rows :=
  List.mem_of_getElem? (show p2_5.rows[16]?=some [260,261,268,269,270,271] from by decide +kernel)
private theorem r29 : [262,263,270,271,364,365] ∈ p2_5.rows :=
  List.mem_of_getElem? (show p2_5.rows[29]?=some [262,263,270,271,364,365] from by decide +kernel)



theorem zero268 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [268])=0 :=
  Nat.le_zero.mp (zero258 ▸ replace [true] [268] [258] (by decide +kernel))

theorem zero364 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [364])=0 :=
  Nat.le_zero.mp (zero258 ▸ replace [false,true] [364] [258] (by decide +kernel))

/-- Row 29 has one remaining option if rows 14 and 16 are occupied by any
members of their indicated triples. The other residual candidate is globally absent. -/
theorem pin365 (zero258 : count p2_5 (mask [258])=0) {ids : List Nat} (v : ids∈fullSolutions p2_5)
    {a b : Nat} (ha : a∈[259,260,261]) (hb : b∈[260,261,269])
    (aa : a∈ids) (bb : b∈ids) : 365∈ids := by
  obtain ⟨c,hc⟩ := one_hit good_p2_5 v r29
  have present : c ∈ [262,263,270,271,364,365].filter (mask ids).testBit := by rw [hc]; simp
  obtain ⟨whereC,atC⟩ := List.mem_filter.mp present
  have cc : c∈ids := by simpa using atC
  have ra : a ∈ [258,259,260,261,262,263] := by simp at ha ⊢; omega
  have rb : b ∈ [260,261,268,269,270,271] := by simp at hb ⊢; omega
  have n14 (hc : c∈[262,263]) : False := by
    have rc : c ∈ [258,259,260,261,262,263] := by simp at hc ⊢; omega
    have equ := exclusive r14 ra rc v aa cc
    simp at ha hc
    omega
  have n16 (hc : c∈[270,271]) : False := by
    have rc : c ∈ [260,261,268,269,270,271] := by simp at hc ⊢; omega
    have equ := exclusive r16 rb rc v bb cc
    simp at hb hc
    omega
  have n364 (eq : c=364) : False := stop (zero364 zero258) v (by simpa [eq] using cc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at whereC
  rcases whereC with h|h|h|h|h|h
  · exact False.elim (n14 (by simp [h]))
  · exact False.elim (n14 (by simp [h]))
  · exact False.elim (n16 (by simp [h]))
  · exact False.elim (n16 (by simp [h]))
  · exact False.elim (n364 h)
  · exact h ▸ cc

private theorem pinned (d : List Nat)
    (pin : ∀ids∈fullSolutions p2_5, d⊆ids → 365∈ids) :
    count p2_5 (mask d)=count p2_5 (mask (365::d)) := by
  apply List.countP_congr
  intro ids hs
  rw [incl,incl,List.cons_subset]
  exact ⟨fun h=>⟨pin ids hs h,h⟩,And.right⟩

private theorem singleton260 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [260])=count p2_5 (mask [365,260]) :=
  pinned [260] fun ids v sub => pin365 zero258 v (a:=260) (b:=260) (by decide) (by decide)
    (sub (by simp)) (sub (by simp))
private theorem singleton261 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [261])=count p2_5 (mask [365,261]) :=
  pinned [261] fun ids v sub => pin365 zero258 v (a:=261) (b:=261) (by decide) (by decide)
    (sub (by simp)) (sub (by simp))
theorem central (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [269,259])=count p2_5 (mask [365,269,259]) :=
  pinned [269,259] fun ids v sub => pin365 zero258 v (a:=259) (b:=269) (by decide) (by decide)
    (sub (by simp)) (sub (by simp))

private theorem orbit (w z : List Bool) (d e : List Nat)
    (forward : mask (move w d)=mask e) (back : mask (move z e)=mask d) :
    count p2_5 (mask d)=count p2_5 (mask e) :=
  Nat.le_antisymm (replace w d e forward) (replace z e d back)

theorem transfer260 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [260]) = count p2_5 (mask [270,259]) :=
  (singleton260 zero258).trans (orbit [false,true] [true,false] _ _ (by decide +kernel) (by decide +kernel))
theorem transfer261 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [261]) = count p2_5 (mask [271,259]) :=
  (singleton261 zero258).trans (orbit [false,true] [true,false] _ _ (by decide +kernel) (by decide +kernel))

private theorem rw263 : count p2_5 (mask [263])=count p2_5 (mask [260]) :=
  orbit [false] [false] _ _ (by decide +kernel) (by decide +kernel)
private theorem rw262 : count p2_5 (mask [262])=count p2_5 (mask [261]) :=
  orbit [false] [false] _ _ (by decide +kernel) (by decide +kernel)

private theorem dead {d : List Nat}
    (missing : ∀ids∈fullSolutions p2_5, ¬d ⊆ ids) : count p2_5 (mask d)=0 := by
  apply List.countP_eq_zero.mpr
  exact fun ids v yes => missing ids v ((incl _ _).mp yes)

private theorem dead260 : count p2_5 (mask [260,259])=0 :=
  dead fun ids v h => (by omega : (260:Nat)≠259) (exclusive r14 (a:=260) (b:=259) (by decide) (by decide)
    v (h (by simp)) (h (by simp)))
private theorem dead261 : count p2_5 (mask [261,259])=0 :=
  dead fun ids v h => (by omega : (261:Nat)≠259) (exclusive r14 (a:=261) (b:=259) (by decide) (by decide)
    v (h (by simp)) (h (by simp)))
private theorem dead268 (zero258 : count p2_5 (mask [258])=0) : count p2_5 (mask [268,259])=0 :=
  dead fun ids v h => stop (zero268 zero258) v (fun i mem => h (by obtain rfl := List.mem_singleton.mp mem; simp))

private theorem row6 {p : Problem} (g : Good p) (d : List Nat) (a b c e f j : Nat)
    (row : [a,b,c,e,f,j] ∈ p.rows) :
    count p (mask d) = count p (mask (a::d)) + (count p (mask (b::d)) +
      (count p (mask (c::d)) + (count p (mask (e::d)) +
      (count p (mask (f::d)) + (count p (mask (j::d)) + 0))))) := by
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] using
    split_count p g (mask d) _ row

private theorem weighted {n a b c b' c' x z1 z2 z3 y k l m : Nat}
    (head : n=x+(a+(b+(c+(c'+(b'+0))))))
    (inner : a=z1+(z2+(z3+(y+(k+(l+0))))))
    (x0 : x=0) (z10 : z1=0) (z20 : z2=0) (z30 : z3=0)
    (s1 : b'=b) (s2 : c'=c) (t1 : b=k) (t2 : c=l) (center : y=m) :
    n=m+3*k+3*l := by omega

/-- Two row partitions conserve every original marked selector. The two peripheral
subbranches inside sheet 259 occur with multiplicity three after symmetry transport. -/
theorem raw_three_inside (zero258 : count p2_5 (mask [258])=0) :
    (fullSolutions p2_5).length = count p2_5 (mask [365,269,259]) +
      3*count p2_5 (mask [270,259]) + 3*count p2_5 (mask [271,259]) := by
  calc
    _ = count p2_5 (mask []) := (root _).symm
    _ = _ := weighted (row6 good_p2_5 [] _ _ _ _ _ _ r14)
      (row6 good_p2_5 [259] _ _ _ _ _ _ r16) zero258 dead260 dead261 (dead268 zero258)
      rw263 rw262 (transfer260 zero258) (transfer261 zero258) (central zero258)

#print axioms raw_three_inside
end Census.P25SeedSym
