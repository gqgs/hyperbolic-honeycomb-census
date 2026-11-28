import LocalLinkGraph
import LocalLinkSymLaws

namespace Census.LocalLinkTables
open Geometry.Recovery.RootLink

def symmetry (c : Case) (i : Fin (order c)) : Equiv.Perm Flag where
  toFun := action c i.val
  invFun := action c (inverseIndex c i.val)
  left_inv := fun x => (valid c i x).1
  right_inv := fun x => (valid c i x).2.1

theorem symmetry_apply (c : Case) (i : Fin (order c)) (x : Flag) : symmetry c i x=action c i.val x := rfl

theorem symmetry_mem (c : Case) (i : Fin (order c)) : symmetry c i∈Aut (graph c) :=
  ⟨fun r x => (valid c i x).2.2.2 r,fun x => (valid c i x).2.2.1⟩

theorem root_ext {c : Case} {a b : Equiv.Perm Flag} (ha : a∈Aut (graph c)) (hb : b∈Aut (graph c))
    (same : a 0=b 0) : a=b :=
  Equiv.ext fun x => congrFun (from_root (ready c) ha.1 hb.1 same) x

theorem symmetry_injective (c : Case) : Function.Injective (symmetry c) := by
  intro i j h
  apply Fin.ext
  calc i.val = rootIndex c (symmetry c i 0) := (prod c i).1.symm
       _ = rootIndex c (symmetry c j 0) := congrArg (fun a : Equiv.Perm Flag => rootIndex c (a 0)) h
       _ = j.val := (prod c j).1

theorem automorphism_list (c : Case) (a : Equiv.Perm Flag) :
    a∈Aut (graph c) ↔ ∃! i : Fin (order c), symmetry c i = a := by
  constructor
  · intro ha
    obtain ⟨small,hit⟩ := choose_root (ready c) ha.1 ha.2
    let i : Fin (order c) := ⟨rootIndex c (a 0),small⟩
    have eq : symmetry c i = a := root_ext (symmetry_mem c i) ha hit
    exact ⟨i,eq,fun j e => symmetry_injective c (e.trans eq.symm)⟩
  · rintro ⟨i,eq,_⟩
    exact eq ▸ symmetry_mem c i

noncomputable def automorphisms (c : Case) : Fin (order c) ≃ Aut (graph c) :=
  Equiv.ofBijective (fun i => ⟨symmetry c i,symmetry_mem c i⟩) ⟨
    fun _ _ h => symmetry_injective c (congrArg Subtype.val h),
    fun a => by obtain ⟨i,e,_⟩ := (automorphism_list c a.val).mp a.property; exact ⟨i,Subtype.ext e⟩⟩

theorem automorphism_count (c : Case) : Nat.card (Aut (graph c))=order c := by
  rw [←Nat.card_congr (automorphisms c),Nat.card_fin]

def identityId (c : Case) : Fin (order c) := ⟨0,(id_root c).1⟩
def invId (c : Case) (i : Fin (order c)) : Fin (order c) := ⟨_,(prod c i).2.1⟩
def mulId (c : Case) (i j : Fin (order c)) : Fin (order c) := ⟨_,((prod c i).2.2 j).1⟩

theorem symmetry_one (c : Case) : symmetry c (identityId c)=1 :=
  root_ext (symmetry_mem _ _) (Aut (graph c)).one_mem (id_root c).2
theorem symmetry_inv (c : Case) (i : Fin (order c)) : symmetry c (invId c i)=(symmetry c i)⁻¹ :=
  Equiv.ext (fun _ => rfl)
theorem symmetry_mul (c : Case) (i j : Fin (order c)) :
    symmetry c (mulId c i j)=symmetry c i*symmetry c j :=
  root_ext (symmetry_mem _ _) ((Aut (graph c)).mul_mem (symmetry_mem _ _) (symmetry_mem _ _))
    ((prod c i).2.2 j).2

#print axioms automorphism_list
#print axioms automorphism_count
end Census.LocalLinkTables
