import LocalLinkSymData
import LocalLinkRowCheck

namespace Census.LocalLinkTables

def runWord (c : Case) : Nat → Nat → Flag → Flag
  | 0,_,x => x
  | n+1,w,x => if w=0 then x else runWord c n (w/4) (step c (Fin.ofNat 3 (w%4-1)) x)

def Ready (c : Case) (u : Flag) : Prop :=
  runWord c 32 (reachWord c u) 0 = u ∧
  ((probes c).all (fun w => tag c (runWord c 32 w 0) == tag c (runWord c 32 w u)) = true →
    rootIndex c u < order c ∧ action c (rootIndex c u) 0 = u)
instance (c : Case) (u : Flag) : Decidable (Ready c u) := by unfold Ready; infer_instance
def rooted (c : Case) (x : Nat) := decide (Ready c (Fin.ofNat 336 x))

def Laws (c : Case) (i : Nat) (x : Flag) : Prop :=
  action c (inverseIndex c i) (action c i x)=x ∧
  action c i (action c (inverseIndex c i) x)=x ∧
  tag c (action c i x)=tag c x ∧ ∀ r : Rank, action c i (step c r x)=step c r (action c i x)
instance (c : Case) (i : Nat) (x : Flag) : Decidable (Laws c i x) := by unfold Laws; infer_instance
def acts (c : Case) (i x : Nat) := decide (Laws c i (Fin.ofNat 336 x))

def Preserves (c : Case) (f : Flag → Flag) := ∀ r x, f (step c r x)=step c r (f x)

theorem commute_run {c f} (hf : Preserves c f) (n w : Nat) (x : Flag) :
    f (runWord c n w x)=runWord c n w (f x) := by
  induction n generalizing w x with
  | zero => rfl
  | succ n ih =>
    by_cases h : w=0
    · simp [runWord,h]
    · simp only [runWord,h,if_false,ih]
      rw [hf _ _]

theorem from_root {c} (root : ∀ x, Ready c x) {f g} (hf : Preserves c f) (hg : Preserves c g)
    (same : f 0=g 0) : f=g := by
  funext x
  calc f x = f (runWord c 32 (reachWord c x) 0) := congrArg f (root x).1.symm
       _ = runWord c 32 (reachWord c x) (g 0) := (commute_run hf _ _ _).trans (congrArg _ same)
       _ = g x := (commute_run hg _ _ _).symm.trans (congrArg g (root x).1)

theorem choose_root {c} (root : ∀ x, Ready c x) {f} (hf : Preserves c f)
    (types : ∀ x, tag c (f x)=tag c x) :
    rootIndex c (f 0)<order c ∧ action c (rootIndex c (f 0)) 0=f 0 := by
  apply (root (f 0)).2
  apply List.all_eq_true.mpr
  intro w _
  rw [←commute_run hf]
  exact beq_iff_eq.mpr (types _).symm

def Products (c : Case) (i : Nat) : Prop :=
  rootIndex c (action c i 0)=i ∧ inverseIndex c i < order c ∧
  ∀ j : Fin (order c), productIndex c i j.val < order c ∧
    action c (productIndex c i j.val) 0 = action c i (action c j.val 0)
instance (c : Case) (i : Nat) : Decidable (Products c i) := by unfold Products; infer_instance

end Census.LocalLinkTables
