import EndpointPartition

/-! Bit-sliced positive certificates for the original endpoint selections. Each
bit position is a distinct candidate record. One graph node is one flag;
an edge records a partial chart and its rank-0/rank-1 successor. -/
namespace Census.TrivialPositive
open EndpointPartition PositiveSearch
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Edge := Nat × Nat
abbrev Graph := Nat → List Edge
abbrev Columns := Nat → Nat

def owners (p : Problem) (x : Nat) :=
  (List.range p.options.size).filter (active p x)

def edges (g : Graph) (x : Nat) := g x
def col (c : Columns) (i : Nat) := c i
def chosen (c : Columns) (j i : Nat) := (col c i).testBit j
def ids (p : Problem) (c : Columns) (j : Nat) :=
  (List.range p.options.size).filter (chosen c j)

def edgeOK (p : Problem) (x : Nat) (u : Edge) : Bool :=
  match p.options[u.1]? with
  | none => false
  | some a =>
    let y := slot a.value x
    let b := slot p.s₂ x
    let d := slot p.s₃ x
    decide (x < p.n ∧ y < p.n ∧ b < p.n ∧ d < p.n ∧ u.2 < p.n) &&
    (a.domain.testBit x && a.domain.testBit y && a.domain.testBit b && a.domain.testBit d) &&
    (slot a.value y == x && slot p.tags x == slot p.tags y &&
     slot a.value b == slot p.s₂ y && slot a.value d == slot p.s₃ y &&
     slot p.s₁ y == u.2)

def graphRow (p : Problem) (g : Graph) (x : Nat) :=
  (edges g x).map Prod.fst == owners p x && (edges g x).all (edgeOK p x)

private theorem fromEdge {p : Problem} {x : Nat} {u : Edge} {out : List Nat} {e : Nat}
    (hc : clean p = true) (assembledOk : assembled p out = some e) (mem : u.1 ∈ out)
    (good : edgeOK p x u = true) :
    let y := slot e x
    y < p.n ∧ slot e y = x ∧ slot p.tags x = slot p.tags y ∧
      slot e (slot p.s₂ x) = slot p.s₂ y ∧ slot e (slot p.s₃ x) = slot p.s₃ y ∧
      step p e x = u.2 ∧ u.2 < p.n := by
  cases ha : p.options[u.1]? with
  | none => simp [edgeOK,ha] at good
  | some a =>
    simp only [edgeOK,ha,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
    obtain ⟨⟨⟨hx,hy,hb,hd,hu⟩,⟨⟨⟨dx,dy⟩,db⟩,dd⟩⟩,⟨⟨⟨⟨back,tag⟩,two⟩,three⟩,one⟩⟩ := good
    have ex := installed_lane hc assembledOk mem hx ha dx
    simp only [ex,step]
    exact ⟨hy,(installed_lane hc assembledOk mem hy ha dy).trans back,tag,
      (installed_lane hc assembledOk mem hb ha db).trans two,
      (installed_lane hc assembledOk mem hd ha dd).trans three,by simpa [ex] using one,hu⟩

/-- Trace every compatible branch, dropping a branch as soon as its set
of participating records is empty. -/
def polygon (g : Graph) (c : Columns) (home : Nat) : Nat → Nat → Nat → Bool
  | 0, x, live => live == 0 || x == home
  | n+1, x, live => live == 0 || (edges g x).all (fun u =>
      polygon g c home n u.2 (live &&& col c u.1))

private theorem polygon_sound {g : Graph} {c : Columns} {home j : Nat} {p : Problem} {e : Nat}
    (witness : ∀ x < p.n, ∃ u ∈ edges g x, chosen c j u.1 = true ∧
      step p e x = u.2 ∧ u.2 < p.n)
    (n x live : Nat) (hx : x < p.n) (hl : live.testBit j = true)
    (ok : polygon g c home n x live = true) : walk p e n x = home := by
  induction n generalizing x live with
  | zero =>
    have nz : live ≠ 0 := by intro h; simp [h] at hl
    simpa [polygon,nz,walk] using ok
  | succ n ih =>
    have nz : live ≠ 0 := by intro h; simp [h] at hl
    obtain ⟨u,hu,bit,stepEq,bound⟩ := witness x hx
    have pass := List.all_eq_true.mp (by simpa [polygon,nz] using ok :
      (edges g x).all (fun v => polygon g c home n v.2 (live &&& col c v.1)) = true) u hu
    rw [walk,stepEq]
    exact ih u.2 (live &&& col c u.1) bound (by simpa [chosen,hl] using bit) pass

/-- The bitwise union gives records with at least one owner; 'many'
gives records with two or more owners. -/
def occupancy (c : Columns) : List Nat → Nat × Nat
  | [] => (0,0)
  | i::is =>
    let tail := occupancy c is
    (col c i ||| tail.1, (col c i &&& tail.1) ||| tail.2)

private theorem occupancy_bits (c : Columns) (j : Nat) (l : List Nat) :
    ((occupancy c l).1.testBit j = true ↔ 0 < l.countP (chosen c j)) ∧
    ((occupancy c l).2.testBit j = true ↔ 1 < l.countP (chosen c j)) := by
  induction l with
  | nil => simp [occupancy]
  | cons i l ih =>
    simp only [occupancy,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      List.countP_cons,ih.1,ih.2]
    cases hh : chosen c j i <;> simp [chosen] at hh <;> simp [hh] <;> intro h <;> apply List.countP_pos_iff.mp <;> omega

def coverRow (c : Columns) (g : Graph) (allBits x : Nat) :=
  occupancy c ((edges g x).map Prod.fst) == (allBits,0)

private theorem owner_count {p : Problem} {g : Graph} {c : Columns} {x j allBits : Nat}
    (hg : graphRow p g x = true) (hc : coverRow c g allBits x = true)
    (inBatch : allBits.testBit j = true) :
    (owners p x).countP (chosen c j) = 1 := by
  have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hg).1
  have eq := beq_iff_eq.mp hc
  rw [he] at eq
  have facts := occupancy_bits c j (owners p x)
  rw [eq] at facts
  simp [inBatch] at facts
  obtain ⟨h₁,h₂⟩ := facts
  have pos := List.countP_pos_iff.mpr h₁
  omega

private theorem count_filtered (l : List Nat) (a b : Nat → Bool) :
    (l.filter a).countP b = (l.filter b).countP a := by
  simp only [List.countP_eq_length_filter,List.filter_filter]
  congr 2
  funext x
  exact Bool.and_comm _ _

def domainsOK (p : Problem) := p.options.all fun a => decide (a.domain < 2^p.n)

private theorem part {p : Problem} {g : Graph} {c : Columns} {j allBits : Nat}
    (hd : domainsOK p = true) (hg : ∀ x < p.n, graphRow p g x = true)
    (hc : ∀ x < p.n, coverRow c g allBits x = true) (inBatch : allBits.testBit j = true) :
    Partition p (ids p c j) := by
  refine ⟨fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1,?_⟩
  intro x
  by_cases hx : x < p.n
  · rw [ids,count_filtered]
    simpa [hx,owners] using owner_count (hg x hx) (hc x hx) inBatch
  · simp only [hx,decide_false,Bool.toNat_false,List.countP_eq_zero]
    intro i hi
    have bound := List.mem_range.mp (List.mem_filter.mp hi).1
    have dim := of_decide_eq_true (Array.all_eq_true.mp hd i bound)
    simp only [active,Array.getElem?_eq_getElem bound,Option.getD_some]
    have pow : 2^p.n ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)
    simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le dim pow)]

def Tracks (p : Problem) (g : Graph) (c : Columns) (j e : Nat) : Prop :=
  ∀ x < p.n, ∃ u ∈ edges g x, chosen c j u.1 = true ∧ step p e x = u.2 ∧ u.2 < p.n

/-- A whole bit-column certificate gives an actual element of the original
ordered fullSolutions list for each live row, up to ordering of selected charts. -/
theorem fullSolutionBy {p : Problem} {g : Graph} {c : Columns} {j allBits : Nat}
    (layout : Layout p) (cleanOk : clean p = true) (domains : domainsOK p = true)
    (graph : ∀ x < p.n, graphRow p g x = true)
    (cover : ∀ x < p.n, coverRow c g allBits x = true)
    (close : ∀ e, Tracks p g c j e → ∀ x < p.n, walk p e (slot p.orders x) x = x)
    (inBatch : allBits.testBit j = true) :
    ∃ out ∈ fullSolutions p, (ids p c j).Perm out := by
  have partition := part domains graph cover inBatch
  obtain ⟨out,selected,perm⟩ := normalize layout _ partition (List.nodup_range.filter _)
  obtain ⟨e,ae⟩ := assembly_of p out (partition.perm perm)
  have localFacts (x : Nat) (hx : x < p.n) :
      ∃ u ∈ edges g x, chosen c j u.1 = true ∧
      (slot e x < p.n ∧ slot e (slot e x) = x ∧ slot p.tags x = slot p.tags (slot e x) ∧
       slot e (slot p.s₂ x) = slot p.s₂ (slot e x) ∧ slot e (slot p.s₃ x) = slot p.s₃ (slot e x) ∧
       step p e x = u.2 ∧ u.2 < p.n) := by
    obtain ⟨hm,ha⟩ := Bool.and_eq_true_iff.mp (graph x hx)
    have eq := beq_iff_eq.mp hm
    have one := owner_count (graph x hx) (cover x hx) inBatch
    have len : ((owners p x).filter (chosen c j)).length = 1 := by
      rw [← List.countP_eq_length_filter,one]
    obtain ⟨i,only⟩ := List.length_eq_one_iff.mp len
    have mem : i ∈ (owners p x).filter (chosen c j) := by simp [only]
    obtain ⟨io,ib⟩ := List.mem_filter.mp mem
    have ibound := (List.mem_filter.mp io).1
    rw [← eq] at io
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp io
    subst i
    exact ⟨u,hu,ib,fromEdge cleanOk ae (perm.mem_iff.mp (List.mem_filter.mpr ⟨ibound,ib⟩))
      (List.all_eq_true.mp ha u hu)⟩
  have walkWitness (x : Nat) (hx : x < p.n) : ∃ u ∈ edges g x,
      chosen c j u.1 = true ∧ step p e x = u.2 ∧ u.2 < p.n := by
    obtain ⟨u,hu,b,_,_,_,_,_,z,t⟩ := localFacts x hx
    exact Exists.intro u (And.intro hu (And.intro b (And.intro z t)))
  refine ⟨out,List.mem_filter.mpr ⟨selected,?_⟩,perm⟩
  simp only [valid,ae,validEnd,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq]
  intro x hx
  obtain ⟨_,_,_,b,k,t,h₂,h₃,_,_⟩ := localFacts x hx
  exact ⟨⟨⟨⟨⟨b,k⟩,t⟩,h₂⟩,h₃⟩,close e walkWitness x hx⟩

/-- A whole bit-column certificate gives an actual element of the original
ordered fullSolutions list for each live row, up to ordering of selected charts. -/
theorem fullSolution {p : Problem} {g : Graph} {c : Columns} {j allBits : Nat}
    (layout : Layout p) (cleanOk : clean p = true) (domains : domainsOK p = true)
    (graph : ∀ x < p.n, graphRow p g x = true)
    (cover : ∀ x < p.n, coverRow c g allBits x = true)
    (polygons : ∀ x < p.n, polygon g c x (slot p.orders x) x allBits = true)
    (inBatch : allBits.testBit j = true) :
    ∃ out ∈ fullSolutions p, (ids p c j).Perm out := by
  apply fullSolutionBy layout cleanOk domains graph cover _ inBatch
  intro e witness x hx
  exact polygon_sound witness _ _ _ hx inBatch (polygons x hx)


def sections (f : Nat → Bool) (start len : Nat) := (List.range' start len).all f

theorem sections_join {f : Nat → Bool} {start a b : Nat}
    (ha : sections f start a = true) (hb : sections f (start+a) b = true) :
    sections f start (a+b) = true := by
  unfold sections at *
  rw [← List.range'_append_1,List.all_append,ha,hb]
  rfl

theorem sections_all {f : Nat → Bool} {n : Nat} (h : sections f 0 n = true) :
    ∀ x < n, f x = true := fun x hx =>
  List.all_eq_true.mp h x (List.mem_range'.mpr ⟨x,hx,by simp⟩)

def cleanOption (p : Problem) (i : Nat) :=
  let a := p.options[i]?.getD default
  (List.range p.n).all fun x => a.domain.testBit x || slot a.value x == 0

theorem clean_sections {p : Problem} (h : sections (cleanOption p) 0 p.options.size = true) :
    clean p = true := Array.all_eq_true.mpr fun i hi => by
  simpa [cleanOption,Array.getElem?_eq_getElem hi] using sections_all h i hi

#print axioms fullSolution
end Census.TrivialPositive
