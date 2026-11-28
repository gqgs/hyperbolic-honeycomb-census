import ArchiveOrientation
import ArchiveOrientationInput

namespace Census.ArchiveOrientation
open Geometry Geometry.Recovery.Machine EndpointRegister EndpointLanguage RegisterGauge UniversalCell
open TrivialMask PositiveSearch EndpointPartition ArchiveOrientationInput
variable {p : Problem} (hp : p∈suppliedTables) {ids : List Nat} (good : ids∈fullSolutions p)
variable {h : Header}

private theorem get_static (st : staticOK p h=true) :
    Fixed p h.colors=true ∧ localCandidates p h=true ∧
    (∀ w∈h.tests, (0:Fin 4)∉w) ∧
    (∀ i<p.options.size, badWitness p h i=true) := by
  simp only [staticOK,Bool.and_eq_true] at st
  refine ⟨st.1.1.1,st.1.1.2,?_,fun i hi => List.all_eq_true.mp st.2 i (List.mem_range.mpr hi)⟩
  intro w hm
  simpa using List.all_eq_true.mp st.1.2 w hm

theorem rejecting (st : staticOK p h=true) (cleaned : clean p=true) (q : Fin p.n)
    (bad : h.bad &&& mask ids ≠ 0) : ¬Preserves hp good q := by
  let a := endpoint hp good
  obtain ⟨i,bi⟩ := Nat.exists_testBit_of_ne_zero bad
  rw [Nat.testBit_and,Bool.and_eq_true,bit_mask,decide_eq_true_eq] at bi
  have asm := assembly hp good
  have hi := (of_assembly _ _ _ asm).bounds i bi.2
  have checked := (get_static st).2.2.2 i hi
  cases ha : p.options[i]? with
  | none => simp [badWitness,bi.1,ha] at checked
  | some opt =>
    let x := slot h.witness i
    obtain ⟨⟨bound,domain⟩,eq⟩ : (x<p.n ∧ opt.domain.testBit x=true) ∧
        h.colors.testBit (slot opt.value x)=h.colors.testBit x := by
      simpa [badWitness,bi.1,ha,x] using checked
    have actual := installed_lane cleaned asm bi.2 bound ha domain
    intro property
    obtain ⟨c,allFlip,_⟩ := (named_iff hp good q).mp property
    let z : Fin p.n := ⟨x,bound⟩
    let C (u : Fin p.n) := h.colors.testBit u.val
    have equal : C (a.rank 0 z)=C z := by
      change h.colors.testBit (slot (packed hp good) x)=h.colors.testBit x
      rw [actual,eq]
    have same := (relative hp a (fun r _ => allFlip r)
      (c:=c) (d:=C) (fixed_flip a (get_static st).1) (a.rank 0 z) z).mpr equal
    have changeSign := allFlip 0 z
    change c (a.rank 0 z)=!(c z) at changeSign
    rw [same] at changeSign
    cases he : c z <;> simp [he] at changeSign

private theorem distinguishes {e x xs ws} (ok : clashes p e xs ws=true) (hx : x∈xs) :
    ∃ w, obs p e x w≠obs p e 0 w := by
  induction xs generalizing ws with
  | nil => contradiction
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w t =>
      obtain ⟨diff,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp hx with rfl|rest
      · exact ⟨w,bne_iff_ne.mp diff⟩
      · exact ih tail rest

private theorem same_endpoint {entry : Entry} {e : Nat}
    (nodup : entry.options.Nodup) (assembledEntry : assembled p entry.options=some e)
    (eq : mask ids=mask entry.options) : packed hp good=e := by
  have original := selection_nodup p.rows [] _ (by simp) (List.mem_filter.mp good).1
  have perm : ids.Perm entry.options :=
    (List.perm_ext_iff_of_nodup original nodup).mpr fun i => by
      have bit := congrArg (fun m : Nat => m.testBit i) eq
      simpa only [bit_mask,decide_eq_decide] using bit
  have asm := assembly hp good
  rw [assembled_perm (p:=p) perm,assembledEntry] at asm
  exact (Option.some.inj asm).symm

theorem accepting (st : staticOK p h=true) (entry : Entry) (ok : entryOK p h entry=true)
    (eq : mask ids=mask entry.options) (q : Fin p.n) : Preserves hp good q := by
  let a := endpoint hp good
  let c (u : Fin p.n) := h.colors.testBit u.val
  cases asm : assembled p entry.options with
  | none => simp [entryOK,asm] at ok
  | some e =>
    obtain ⟨⟨nd,rank0⟩,different⟩ := (by simpa only [entryOK,asm,Option.any_some,Bool.and_eq_true,
      decide_eq_true_eq] using ok : (entry.options.Nodup ∧ _) ∧ _)
    have he := same_endpoint hp good nd asm eq
    have flip : Alternates a.rank c := by
      intro r z
      by_cases zero : r=0
      · subst r
        have raw := bne_iff_ne.mp (List.all_eq_true.mp rank0 z.val (List.mem_range.mpr z.isLt))
        change h.colors.testBit (slot (packed hp good) z.val)=!(h.colors.testBit z.val)
        rw [he]
        revert raw
        cases h.colors.testBit (slot e z.val) <;> cases h.colors.testBit z.val <;> decide
      · exact fixed_flip a (get_static st).1 r zero z
    let root : Fin p.n := ⟨0,Nat.zero_lt_of_lt q.isLt⟩
    apply (named_iff hp good q).mpr
    refine ⟨c,flip,descent_at hp a c flip root ?_⟩
    intro z same
    have cand := List.all_eq_true.mp (get_static st).2.1 z.val (List.mem_range.mpr z.isLt)
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.contains_iff_mem] at cand
    rcases cand with (sameColor|localWord)|left
    · exact sameColor.symm
    · obtain ⟨w,mem,diff⟩ := localWord
      have matchWord := congrArg Fin.val (same w)
      change tag p (run a.rank root w).val=tag p (run a.rank z w).val at matchWord
      rw [val_local a _ _ ((get_static st).2.2.1 _ mem),
          val_local a _ _ ((get_static st).2.2.1 _ mem)] at matchWord
      exact False.elim ((bne_iff_ne.mp diff) matchWord.symm)
    · obtain ⟨w,diff⟩ := distinguishes different left
      have matchWord := congrArg Fin.val (same w)
      change tag p (run a.rank root w).val=tag p (run a.rank z w).val at matchWord
      rw [val_run a, val_run a,he] at matchWord
      exact False.elim (diff matchWord.symm)

private theorem fold_not (w : Word) (b : Bool) :
    w.foldl (fun s _ => !s) (!b) = !(w.foldl (fun s _ => !s) b) := by
  induction w generalizing b with
  | nil => rfl
  | cons r v ih => exact ih (!b)

theorem odd_rejects (w : Word) (checked : oddWord p w=true) (q : Fin p.n) :
    ¬Preserves hp good q := by
  intro property
  let a := endpoint hp good
  obtain ⟨c,flip,_⟩ := (named_iff hp good q).mp property
  obtain ⟨⟨pos,closed⟩,odd⟩ := (by simpa [oddWord] using checked :
    (0∉w ∧ reach p 0 0 w=0) ∧ w.foldl (fun s _ => !s) false=true)
  let root : Fin p.n := ⟨0,Nat.zero_lt_of_lt q.isLt⟩
  have returns : run a.rank root w=root := Fin.ext ((val_local a root w pos).trans closed)
  have parity (z : Fin p.n) (v : Word) : c (run a.rank z v)=v.foldl (fun s _ => !s) (c z) := by
    induction v generalizing z with
    | nil => rfl
    | cons r v ih => exact (ih (a.rank r z)).trans (by rw [flip]; rfl)
  have eq := parity root w
  rw [returns] at eq
  cases val : c root
  · simp [val,odd] at eq
  · have other := fold_not w false
    have negative : w.foldl (fun s _ => !s) true=false := by simpa [odd] using other
    simp [val,negative] at eq

#print axioms accepting
#print axioms rejecting
#print axioms odd_rejects
end Census.ArchiveOrientation
