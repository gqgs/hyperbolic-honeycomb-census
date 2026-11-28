import GeometricPhysicalChartRelation

namespace Census.Geometry.Recovery.PhysicalChart.Options
open Census.LocalLinkTables Census.EndpointPartition
open Census.Geometry.Recovery.PhysicalChart.Raw

def width (c : Case) (a : Fin 30) :=
  (if a.val+1 < 30 then (root c (Fin.ofNat 30 (a.val+1))).val else 336) - (root c a).val

def entry (c : Case) (a : Fin 30) (j : Nat) : Flag := Fin.ofNat 336 ((root c a).val+j)

def sourceRows (c : Case) (a : Fin 30) :=
  (List.range (width c a)).map (entry c a)

def VertexLaw (c : Case) (a : Fin 30) := ∀ j : Fin (width c a), axis c (entry c a j.val)=a
def OffsetLaw (c : Case) (x : Flag) :=
  let a := axis c x
  let j := x.val-(root c a).val
  j < width c a ∧ entry c a j=x

theorem entries {c : Case} (V : ∀ a, VertexLaw c a) (F : ∀ x, OffsetLaw c x) (a : Fin 30) (x : Flag) :
    x∈sourceRows c a ↔ axis c x=a := by
  simp only [sourceRows,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,b,rfl⟩
    exact V a ⟨j,b⟩
  · rintro rfl
    exact ⟨_,(F x).1,(F x).2⟩

def projection (c : Case) (q : Flag → Nat) (a : Fin 30) (image : Flag) :=
  (sourceRows c a).flatMap fun t =>
    let u := q t; let v := q (potential c image t)
    [(u,v),(v,u)]

theorem projected {c : Case} (V : ∀ a, VertexLaw c a) (F : ∀ x, OffsetLaw c x)
    (q : Flag → Nat) (a : Fin 30) (image : Flag) (x y : Nat) :
    (x,y) ∈ projection c q a image ↔ named c q a image x y := by
  simp only [projection,List.mem_flatMap,entries V F,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,named,eq_comm]
  constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h.imp id And.symm⟩

def domain : List (Nat × Nat) → Nat
  | [] => 0
  | (u,_)::ps => (1 <<< u) ||| domain ps

theorem domain_mem (ps : List (Nat × Nat)) (x : Nat) :
    (domain ps).testBit x=true ↔ ∃ y, (x,y) ∈ ps := by
  induction ps with
  | nil => simp [domain]
  | cons h ps ih =>
    rcases h with ⟨u,v⟩
    simp only [domain,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (rfl|⟨y,hy⟩)
      · exact ⟨v,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨y,Or.inr hy⟩
    · rintro ⟨y,⟨rfl,rfl⟩|hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y,hy⟩

def positive (p : Problem) (i : Nat) (ps : List (Nat × Nat)) : Bool :=
  match p.options[i]? with
  | none => false
  | some s => (s.domain==domain ps) && ps.all (fun v => slot s.value v.1 == v.2)

def negative (ps : List (Nat × Nat)) (i j : Nat) : Bool :=
  match ps[i]?,ps[j]? with
  | some u,some v => (u.1==v.1) && !(u.2==v.2)
  | _,_ => false

theorem positive_sound (p : Problem) (i : Nat) (ps : List (Nat × Nat)) (ok : positive p i ps=true) :
    Represents p i (fun x y => (x,y)∈ps) := by
  cases e : p.options[i]? with
  | none => simp [positive,e] at ok
  | some s =>
    have facts : s.domain=domain ps ∧ ∀ z∈ps, slot s.value z.1=z.2 := by
      simpa [positive,e] using ok
    refine ⟨(Array.getElem?_eq_some_iff.mp e).1,?_⟩
    intro x y
    simp only [active,e,Option.getD_some,facts.1,domain_mem]
    constructor
    · intro h
      exact ⟨⟨y,h⟩,facts.2 (x,y) h⟩
    · rintro ⟨⟨z,hz⟩,hy⟩
      have same : z=y := (facts.2 (x,z) hz).symm.trans hy
      exact same ▸ hz

theorem negative_sound (ps : List (Nat × Nat)) (i j : Nat) (ok : negative ps i j=true) :
    Collision (fun x y => (x,y)∈ps) := by
  cases h : ps[i]? with
  | none => simp [negative,h] at ok
  | some u =>
    cases k : ps[j]? with
    | none => simp [negative,h,k] at ok
    | some v =>
      have f : u.1=v.1 ∧ u.2≠v.2 := by simpa [negative,h,k] using ok
      exact ⟨u.1,u.2,v.2,List.mem_of_getElem? h, f.1 ▸ List.mem_of_getElem? k,f.2⟩

def check (p : Problem) (ps : List (Nat × Nat)) (ticket : Nat) :=
  if ticket%2=0 then positive p (ticket/2) ps else negative ps (ticket/2/64) (ticket/2%64)

theorem check_sound {p : Problem} {ps : List (Nat × Nat)} {t : Nat} (ok : check p ps t=true) :
    Collision (fun x y => (x,y)∈ps) ∨ ∃ i, Represents p i (fun x y => (x,y)∈ps) := by
  unfold check at ok
  split at ok
  · exact Or.inr ⟨_,positive_sound p _ ps ok⟩
  · exact Or.inl (negative_sound ps _ _ ok)

def verify (c : Case) (p : Problem) (q : Flag → Nat) (tickets : Fin 30 → Nat)
    (a : Fin 30) (v : Nat) : Bool :=
  let image := Fin.ofNat 336 v
  !allowed c a image || check p (projection c q a image) ((tickets a >>> (13*v))%8192)

theorem verified {c : Case} (V : ∀ a, VertexLaw c a) (F : ∀ x, OffsetLaw c x)
    (p : Problem) (q : Flag → Nat) (t : Fin 30 → Nat) (a : Fin 30) (image : Flag)
    (all : block (verify c p q t a) 0 336=true) (ok : allowed c a image=true) :
    Collision (named c q a image) ∨ ∃ i, Represents p i (named c q a image) := by
  have h := block_at all image.val (Nat.zero_le _) image.isLt
  simp only [verify,Fin.ofNat_val_eq_self,ok,Bool.not_true,Bool.false_or] at h
  have rel : (fun x y => (x,y) ∈ projection c q a image)=named c q a image := by
    funext x y
    exact propext (projected V F q a image x y)
  exact rel ▸ check_sound h

end Census.Geometry.Recovery.PhysicalChart.Options
