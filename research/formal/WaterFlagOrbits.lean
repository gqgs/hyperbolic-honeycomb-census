import WaterAxes
import RootOrbits
namespace Census.Waterman
open Geometry SiteSolids Set
open AxisMove

def axisWord : List AxisMove → T Int → T Int
  | [],v => v
  | m::ms,v => m.act (axisWord ms v)
noncomputable def wordMotion : List AxisMove → Motion
  | [] => Motion.id
  | m::ms => (wordMotion ms).then (axisMotion m)
theorem wordPreserves (w : List AxisMove) : maps (wordMotion w) family family := by
  induction w with | nil => exact maps_id _ | cons m _ h => exact maps_then h (axisSymmetry m)
theorem fixedOrigin (w : List AxisMove) : (wordMotion w).toEquiv origin = origin := by
  induction w with
  | nil => rfl
  | cons m w h =>
    change axisPoint m ((wordMotion w).toEquiv origin) = _; rw [h]
    apply flat_inj; cases m <;> simp [axisPoint,AxisMove.act,origin,vec,flat,xyz]

/-- All coordinate permutations composed with independent coordinate signs.
A passing witness is a word in three verified global symmetries. -/
def octWords : List (List AxisMove) :=
  (List.range 8).flatMap fun n =>
    let signs : List AxisMove := (if n.testBit 0 then [signX] else []) ++
      (if n.testBit 1 then [swapXY,signX,swapXY] else []) ++
      (if n.testBit 2 then [swapYZ,swapXY,signX,swapXY,swapYZ] else [])
    ([[],[swapXY],[swapYZ],[swapXY,swapYZ],[swapYZ,swapXY],[swapXY,swapYZ,swapXY]] : List (List AxisMove)).map
      (fun p => p++signs)

structure RootFlag where
  f : Fin 56
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i≠j
  jk : j≠k
  ik : i≠k

def RootFlag.index (a : RootFlag) := SiteFan.triple a.i a.j a.k
def RootFlag.pt (a : RootFlag) (v : Fin 3) := ray a.f (a.index v)
def RootFlag.mark (a : RootFlag) := tag (a.pt 0) (a.pt 1) (a.pt 2)
def RootFlag.dir (a : RootFlag) (v : Fin 3) : Dir :=
  ⟨sideDir a.f (a.index v),((of_decide_eq_true (subdivisionTest a.f)) _).1⟩

def representatives : Array (T (T Int)) :=
  let a : T Int := (-9,0,0); let b : T Int := (-6,-6,-3); let c : T Int := (-6,-6,3)
  let d : T Int := (-6,-3,-6); let e : T Int := (-3,-6,-6)
  #[(a,b,c),(a,b,d),(b,a,c),(b,a,d),(b,c,a),(b,d,a),(b,d,e)]
def markedTest (f : Fin 56) := decide (∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
  let a := ray f i; let b := ray f j; let c := ray f k
  octWords.any (fun w => (axisWord w a,axisWord w b,axisWord w c) == representatives[tag a b c]!) = true)
theorem markedRows (f : Fin 56) : markedTest f = true := by fin_cases f <;> decide +kernel

theorem representative (a : RootFlag) : ∃ w, ∀ i, axisWord w (a.pt i) =
    let r := representatives[a.mark]!; SiteFan.triple r.1 r.2.1 r.2.2 i := by
  obtain ⟨w,_,e⟩ := List.any_eq_true.mp (of_decide_eq_true (markedRows a.f) a.i a.j a.k a.ij a.jk a.ik)
  have h := of_decide_eq_true (show decide ((axisWord w (a.pt 0),axisWord w (a.pt 1),axisWord w (a.pt 2)) =
      representatives[a.mark]!) = true by simpa using e)
  refine ⟨w,?_⟩
  intro i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun p => p.2.1) h
  · exact congrArg (fun p => p.2.2) h

noncomputable def neighbor (u : Dir) := located (step u root)
noncomputable def RootFlag.neighbor (a : RootFlag) (i : Fin 3) := Waterman.neighbor (a.dir i)
theorem vertexTime (u : Dir) : (step u root).val = (u.val,8) := by
  simp [step,root,flip,dot]
theorem axisNeighbor (m : AxisMove) (u : Dir) : axisPoint m (neighbor u)=neighbor (axisDir m u) := by
  unfold neighbor; rw [axisLocated]; congr 1; apply Subtype.ext
  change (m.act (step u root).val.1,(step u root).val.2) = _
  rw [vertexTime,vertexTime]; rfl

def wordDir : List AxisMove → Dir → Dir
  | [],u => u
  | m::ms,u => axisDir m (wordDir ms u)
theorem wordNeighbor (w : List AxisMove) (u : Dir) :
    (wordMotion w).toEquiv (neighbor u)=neighbor (wordDir w u) := by
  induction w with
  | nil => rfl
  | cons m w h => change axisPoint m ((wordMotion w).toEquiv (neighbor u)) = _; rw [h,axisNeighbor]; rfl
theorem actTimes (w : List AxisMove) (u : Dir) : axisWord w (timesT u.val 3)=timesT (wordDir w u).val 3 := by
  induction w with
  | nil => rfl
  | cons m w h => change m.act (axisWord w _) = _; rw [h]; cases m <;> simp [AxisMove.act,wordDir,axisDir,timesT]

def CongruentFlags (a b : RootFlag) := ∃ g : Motion, maps g family family ∧ g.toEquiv origin=origin ∧
  ∀ i, g.toEquiv (a.neighbor i)=b.neighbor i

theorem sameMark {a b : RootFlag} (hm : a.mark=b.mark) : CongruentFlags a b := by
  obtain ⟨w,hw⟩ := representative a
  obtain ⟨v,hv⟩ := representative b
  have equ (i) : axisWord w (a.pt i)=axisWord v (b.pt i) := (hw i).trans (by rw [hm]; exact (hv i).symm)
  have dirs (i) : wordDir w (a.dir i) = wordDir v (b.dir i) := by
    have e := equ i
    have base (z : RootFlag) : z.pt i = timesT (z.dir i).val 3 :=
      ((of_decide_eq_true (subdivisionTest z.f)) (z.index i)).2.1
    rw [base,base,actTimes,actTimes] at e
    apply Subtype.ext
    simp [timesT] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  refine ⟨(wordMotion w).then (wordMotion v).inv,maps_then (wordPreserves w) (maps_inv (wordPreserves v)),?_,?_⟩
  · change (wordMotion v).toEquiv.symm ((wordMotion w).toEquiv origin)=origin
    rw [fixedOrigin]; exact (wordMotion v).toEquiv.symm_apply_eq.mpr (fixedOrigin v).symm
  · intro i; change (wordMotion v).toEquiv.symm ((wordMotion w).toEquiv _) = _
    apply (wordMotion v).toEquiv.symm_apply_eq.mpr
    exact (wordNeighbor w (a.dir i)).trans ((congrArg neighbor (dirs i)).trans (wordNeighbor v (b.dir i)).symm)

theorem distanceSites (s t : Site) : coshSq (located s) (located t) = ((pair s.val t.val : Int) : ℝ)^2 := by
  rw [distanceToSite]; unfold cost; rw [liftLocated]
  have id : castH t.val = scaled (castH t.val) 1 := by simp [scaled]
  conv_lhs => lhs; lhs; rhs; rw [id]
  rw [scaled_pair,scaled_pair,cast_pair,cast_pair,s.property.1]; push_cast
  have ht : (s.val.2 : ℝ) ≠ 0 := by exact_mod_cast s.property.2.1.ne'
  field_simp [ht]

theorem gramDetermined (a b c d : Dir) (eq : coshSq (neighbor a) (neighbor b) = coshSq (neighbor c) (neighbor d)) :
    dot a.val b.val = dot c.val d.val := by
  unfold neighbor at eq
  rw [distanceSites,distanceSites,vertexTime,vertexTime,vertexTime,vertexTime] at eq
  have bound (x y : Dir) : dot x.val y.val ≤ 9 := by
    have h := x.property; have k := y.property
    unfold dot at h k ⊢
    nlinarith [sq_nonneg (x.val.1-y.val.1),sq_nonneg (x.val.2.1-y.val.2.1),sq_nonneg (x.val.2.2-y.val.2.2)]
  have e : (64-7*dot a.val b.val)^2 = (64-7*dot c.val d.val)^2 := by exact_mod_cast eq
  nlinarith only [e,bound a b,bound c d,
    sq_eq_sq_iff_eq_or_eq_neg.mp e]

theorem markNecessary {a b : RootFlag} (h : CongruentFlags a b) : a.mark=b.mark := by
  obtain ⟨g,_,_,image⟩ := h
  have gram (i j) : dot (a.dir i).val (a.dir j).val = dot (b.dir i).val (b.dir j).val :=
    gramDetermined _ _ _ _ (by
      change coshSq (a.neighbor i) (a.neighbor j) = coshSq (b.neighbor i) (b.neighbor j)
      rw [← g.metric, image,image])
  have scaledGram (z : RootFlag) (i j) : dot (z.pt i) (z.pt j) = 9*dot (z.dir i).val (z.dir j).val := by
    have base (s) : z.pt s = timesT (z.dir s).val 3 := ((of_decide_eq_true (subdivisionTest z.f)) _).2.1
    rw [base,base]; simp [timesT,dot]; ring
  simp only [RootFlag.mark,tag,scaledGram,gram]

theorem flagCongruence (a b : RootFlag) : CongruentFlags a b ↔ a.mark=b.mark := ⟨markNecessary,sameMark⟩

def cornerTest (f : Fin 56) := decide (
  (∀ z ∈ (waterRow f).vertices, z.2 = 8 → ∃ i : Fin 3, z.1=sideDir f i) ∧
  (∀ i j : Fin 3, sideDir f i=sideDir f j → i=j) ∧
  ∀ g : Fin 56, (∀ i : Fin 3, ∃ j : Fin 3, sideDir f i=sideDir g j) → f=g)
set_option maxHeartbeats 0 in
theorem cornerTable (f : Fin 56) : cornerTest f = true := by fin_cases f <;> decide +kernel

def nearDir (f : Fin 56) (i : Fin 3) : Dir := ⟨sideDir f i,((of_decide_eq_true (subdivisionTest f)) i).1⟩
theorem neighborInj : Function.Injective neighbor := by
  intro u v eq
  have c := congrArg flat eq
  change (( (step u root).val.1.1:ℝ)/(step u root).val.2, ((step u root).val.1.2.1:ℝ)/(step u root).val.2,
    ((step u root).val.1.2.2:ℝ)/(step u root).val.2) = (((step v root).val.1.1:ℝ)/(step v root).val.2,
    ((step v root).val.1.2.1:ℝ)/(step v root).val.2,((step v root).val.1.2.2:ℝ)/(step v root).val.2) at c
  rw [vertexTime,vertexTime] at c
  norm_num at c
  have peel (a b : Int) (h : (a:ℝ)/8 = b/8) : a=b := by exact_mod_cast (show (a:ℝ) = b by linarith)
  exact Subtype.ext (Prod.ext (peel _ _ c.1) (Prod.ext (peel _ _ c.2.1) (peel _ _ c.2.2)))
theorem baseSeed (f : Fin 56) (i : Fin 3) : neighbor (nearDir f i) ∈ placedSeeds physical f := by
  rw [placed_eq_nearest]
  refine ⟨_,((waterRow f).nearest (waterValid f) (step (nearDir f i) root)).mpr ?_,rfl⟩
  rw [vertexTime]; exact ((of_decide_eq_true (subdivisionTest f)) i).2.2.1

theorem baseEdge {f : Fin 56} {x : Point} (hx : x ∈ placedSeeds physical f) (d : coshSq origin x = 64) :
    ∃ i : Fin 3, x = neighbor (nearDir f i) := by
  rw [placed_eq_nearest] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  rw [← locatedRoot,distanceSites] at d
  have val : (s.val.2:ℝ)^2=64 := by simpa [pair,root,dot] using d
  have se : s.val.2^2=64 := by exact_mod_cast val
  have pos := s.property.2.1
  have time : s.val.2=8 := by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp (show s.val.2^2=8^2 by norm_num; exact se)]
  obtain ⟨i,e⟩ := (of_decide_eq_true (cornerTable f)).1 s.val (((waterRow f).nearest (waterValid f) s).mp hs) time
  exact ⟨i,congrArg located (Subtype.ext ((Prod.ext e time).trans (vertexTime (nearDir f i)).symm))⟩

theorem distinctIndices (a : RootFlag) : Function.Injective a.index := by
  intro i j h; have ij := a.ij; have jk := a.jk; have ik := a.ik
  fin_cases i <;> fin_cases j <;> simp_all [RootFlag.index,SiteFan.triple,eq_comm]
theorem ontoIndices (a : RootFlag) : Function.Surjective a.index := Finite.surjective_of_injective (distinctIndices a)

noncomputable def RootFlag.physicalFlag (a : RootFlag) : Geometry.Flag family where
  kind := setup4.kind a.f
  cell := baseCell a.f
  x := origin
  neighbor := a.neighbor
  memberX := baseMem a.f
  separate i j eq := distinctIndices a ((of_decide_eq_true (cornerTable a.f)).2.1 _ _
    (congrArg Subtype.val (neighborInj eq)))
  cornerFrame := ⟨motion physical a.f,rfl,seed_zero physical a.f,fun i => baseSeed a.f (a.index i)⟩
  edges i := by rw [← locatedRoot]; exact swapDistance (a.dir i)

theorem eqFlag {F : Family} {a b : Geometry.Flag F} (k : a.kind=b.kind) (c : a.cell=b.cell) (o : a.x=b.x)
    (n : ∀ i, a.neighbor i=b.neighbor i) : a=b := by cases a; cases b; congr; exact funext n

theorem physicalFlagsAtRoot (b : Geometry.Flag family) (atRoot' : b.x=origin) : ∃ a : RootFlag, a.physicalFlag=b := by
  obtain ⟨g,cop,center,ng⟩ := b.cornerFrame
  have co : corner b.kind b.cell origin := atRoot' ▸ ⟨g,cop,center⟩
  obtain ⟨f,cellEq⟩ := rootCells b.cell b.memberX (cornerInside co)
  rw [cellEq] at co
  have kind := (baseCorner _ _).mp co
  have image (t) : ∃ i, b.neighbor t = neighbor (nearDir f i) := by
    have h : corner b.kind b.cell (b.neighbor t) := ⟨g,cop,ng t⟩
    rw [cellEq] at h
    have found := (intrinsicCorners (show modelCopy (baseCell f) (setup4.kind f) (motion physical f) from rfl) _ _).mp h
    exact baseEdge found.2 (atRoot' ▸ b.edges t)
  choose v hv using image
  have inj : Function.Injective v := by
    intro i j he; apply b.separate; rw [hv i,hv j,he]
  let a : RootFlag := ⟨f,v 0,v 1,v 2,(fun e => (by decide : (0:Fin 3) ≠ 1) (inj e)),
    (fun e => (by decide : (1:Fin 3) ≠ 2) (inj e)),(fun e => (by decide : (0:Fin 3) ≠ 2) (inj e))⟩
  refine ⟨a,eqFlag kind cellEq.symm atRoot'.symm ?_⟩
  intro i; fin_cases i <;> exact (hv _).symm

theorem sameNeighbors {a b : RootFlag} (hn : ∀ i, a.neighbor i=b.neighbor i) :
    a.physicalFlag=b.physicalFlag := by
  have ui (i) : sideDir a.f (a.index i) = sideDir b.f (b.index i) := congrArg Subtype.val (neighborInj (hn i))
  have fe : a.f=b.f := (of_decide_eq_true (cornerTable a.f)).2.2 b.f (by
    intro i; obtain ⟨t,rfl⟩ := ontoIndices a i; exact ⟨b.index t,ui t⟩)
  exact eqFlag (congrArg setup4.kind fe) (congrArg baseCell fe) rfl hn

theorem physicalMarks (a b : RootFlag) :
    (flagOrbits family).r a.physicalFlag b.physicalFlag ↔ a.mark=b.mark := by
  constructor
  · rintro ⟨g,pres,_,_,fixed,n⟩; exact markNecessary ⟨g,pres,fixed,n⟩
  · intro eq; obtain ⟨g,pres,fixed,n⟩ := sameMark eq
    let moved := a.physicalFlag.transport g pres
    obtain ⟨z,hz⟩ := physicalFlagsAtRoot moved fixed
    have same := sameNeighbors (a:=z) (b:=b) (by
      intro i; change z.physicalFlag.neighbor i = _
      rw [hz]; exact n i)
    have e := hz.symm.trans same
    have hk : moved.kind=b.physicalFlag.kind := congrArg Geometry.Flag.kind e
    have hc : moved.cell=b.physicalFlag.cell := congrArg Geometry.Flag.cell e
    exact ⟨g,pres,hk,hc,fixed,n⟩

theorem allMarks (t : Fin 7) : ∃ a : RootFlag, a.mark=t.val := by
  have h (v : Fin 7) : ∃ (f : Fin 56) (i j k : Fin 3), i≠j ∧ j≠k ∧ i≠k ∧
      tag (ray f i) (ray f j) (ray f k)=v.val := by fin_cases v <;> decide +kernel
  obtain ⟨f,i,j,k,ij,jk,ik,tag'⟩ := h t
  exact ⟨⟨f,i,j,k,ij,jk,ik⟩,tag'⟩

/-- The seven records index the global orbits of the paper's physical flags,
with the relation quantifying over the full ambient symmetry group. -/
noncomputable def geometricFlagIndex : Quotient (flagOrbits family) ≃ Fin 7 := by
  let rep (i : Fin 7) := (allMarks i).choose
  have tagRep (i : Fin 7) : (rep i).mark=i.val := (allMarks i).choose_spec
  let encode (i : Fin 7) := Quotient.mk (flagOrbits family) (rep i).physicalFlag
  apply (Equiv.ofBijective encode ?_).symm
  constructor
  · intro i j eq
    have h := (physicalMarks (rep i) (rep j)).mp (@Quotient.exact _ (flagOrbits family) _ _ eq)
    exact Fin.ext ((tagRep i).symm.trans (h.trans (tagRep j)))
  · intro q
    induction q using Quotient.inductionOn with
    | _ b =>
      have rootSite : site family origin := ⟨_,baseMem 0,_,(baseCorner _ 0).mpr rfl⟩
      obtain ⟨g,pres,atO⟩ := watermanEligible.vertexTransitive b.x b.isSite origin rootSite
      obtain ⟨a,ha⟩ := physicalFlagsAtRoot (b.transport g pres) atO
      have bound : a.mark<7 := (of_decide_eq_true (flagTables a.f) a.i a.j a.k a.ij a.jk a.ik).1
      let i : Fin 7 := ⟨a.mark,bound⟩
      refine ⟨i,Quotient.sound ((flagOrbits family).trans ((physicalMarks _ _).mpr (tagRep i)) ?_)⟩
      rw [ha]
      exact (flagOrbits family).symm ⟨g,pres,rfl,rfl,rfl,fun _ => rfl⟩

theorem physicalState (a : RootFlag) :
    (geometricFlagIndex (Quotient.mk (flagOrbits family) a.physicalFlag)).val = a.mark := by
  have bound : a.mark<7 := (of_decide_eq_true (flagTables a.f) a.i a.j a.k a.ij a.jk a.ik).1
  let i : Fin 7 := ⟨a.mark,bound⟩
  have eq : geometricFlagIndex.symm i = Quotient.mk (flagOrbits family) a.physicalFlag := by
    change Quotient.mk (flagOrbits family) (allMarks i).choose.physicalFlag = _
    exact Quotient.sound ((physicalMarks _ _).mpr (allMarks i).choose_spec)
  rw [← eq,geometricFlagIndex.apply_symm_apply]

#print axioms physicalState
#print axioms geometricFlagIndex

#print axioms physicalFlagsAtRoot
#print axioms physicalMarks

#print axioms markedRows
#print axioms flagCongruence
end Census.Waterman
