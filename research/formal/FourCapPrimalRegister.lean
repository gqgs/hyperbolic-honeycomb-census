import FourCapPrimalFlagChecks
namespace Census.FourCapPrimal
open Geometry PrimalOrbit SiteSolids Set
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

theorem orderedSlots (f : Fin 56) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ a : RootFlag, faceOf a=f ∧ slotOf a 0=i ∧ slotOf a 1=j ∧ slotOf a 2=k := by
  have perms : ∀ i j k : Fin 3, i≠j → i≠k → j≠k → ∃ b : Fin 6,
    (slotPerms[b.val]!)[0]! = i ∧ (slotPerms[b.val]!)[1]! = j ∧ (slotPerms[b.val]!)[2]! = k := by decide +kernel
  obtain ⟨b,hi,hj,hk⟩ := perms i j k ij ik jk
  let a : RootFlag := ⟨6*f.val+b.val,by omega⟩
  have eq : a.val%6=b.val := by change (6*f.val+b.val)%6=b.val; omega
  refine ⟨a,Fin.ext (by change (6*f.val+b.val)/6=f.val; omega),?_,?_,?_⟩ <;>
    simp only [slotOf,eq] <;> assumption

def treeNode (a : RootFlag) := a = leader (mark a) ∨
  (flagStep (viaFlag a) (parentFlag a) = a ∧ depthFlag (parentFlag a) < depthFlag a)
instance (a : RootFlag) : Decidable (treeNode a) := inferInstanceAs (Decidable (_ ∨ _))

private theorem flagTreeCert : ∀ a, treeNode a := by
  have blocks : ∀ b : Fin 21, block (fun a => decide (treeNode a)) b = true := by
    intro b; fin_cases b <;> decide +kernel
  exact fun a => of_decide_eq_true (full blocks a)

private theorem reaches (a : RootFlag) : ∃ w : List (Fin 3), word flagStep w (leader (mark a)) = a := by
  induction a using (measure depthFlag).wf.induction with
  | h a ih =>
    rcases flagTreeCert a with eq | ⟨back,lt⟩
    · exact ⟨[],eq.symm⟩
    · obtain ⟨w,hw⟩ := ih _ lt
      have same := (of_decide_eq_true (imageCert (parentFlag a)) (viaFlag a)).1
      rw [back] at same
      refine ⟨viaFlag a :: w,?_⟩
      change flagStep (viaFlag a) (word flagStep w (leader (mark a))) = a
      rw [same,hw,back]

private theorem word_append {ι β : Type*} (g : ι → β → β) (l w : List ι) (x : β) :
    word g (l++w) x = word g l (word g w x) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (g i) ih

private theorem reverseWord (w : List (Fin 3)) (a : RootFlag) :
    word flagStep w.reverse (word flagStep w a) = a := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,word_append]
    change word flagStep w.reverse (flagStep i (flagStep i (word flagStep w a))) = a
    rw [(of_decide_eq_true (imageCert (word flagStep w a)) i).2.1,ih]

/-- Equality of labels is exactly the orbit relation for actual passive generators. -/
theorem label_iff (a b : RootFlag) : mark a = mark b ↔
    ∃ w : List (Fin 3), word flagStep w a = b := by
  constructor
  · intro same
    obtain ⟨u,hu⟩ := reaches a
    obtain ⟨v,hv⟩ := reaches b
    refine ⟨v++u.reverse,?_⟩
    rw [word_append,← hu,reverseWord,same,hv]
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => rfl
    | cons i w ih => exact ih.trans (of_decide_eq_true (imageCert _) i).1.symm

/-- Every marked combinatorial passive move is an actual isometry of the three
ordered edge sites, and sends the complete solid to the indicated solid. -/
theorem geometricMove (i : Fin 3) (a : RootFlag) :
    (∀ k, action (passive i) (neighbor (rayOf a k)) = neighbor (rayOf (flagStep i a) k)) ∧
    action (passive i) '' actualCell (faceOf a) = actualCell (faceOf (flagStep i a)) := by
  obtain ⟨_,_,face,edge⟩ := of_decide_eq_true (imageCert a) i
  refine ⟨fun k => ?_,?_⟩
  · rw [edge,passive_neighbor]
  · rw [face,passive_cells]

theorem identityRegistered : ∃ e, assembled p5_0 [0,1,2] = some e ∧
    validEnd p5_0 e = true ∧ ∀ t : Fin 14, slot e t.val=t.val := by
  exact ⟨2163896700273889570662388454549619200,by decide +kernel⟩

#print axioms label_iff
#print axioms rankCert
#print axioms geometricMove
#print axioms identityRegistered
end Census.FourCapPrimal
