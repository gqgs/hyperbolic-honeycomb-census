import GeometricLocalFanDictionary

namespace Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
open Census.LocalFanTrace
def touches (f : Face) (v : Nat) : Bool := decide (v=f.a ∨ v=f.b ∨ v=f.c)
def slot (f : Face) (v : Nat) : Fin 3 := if v=f.a then 0 else if v=f.b then 1 else 2

theorem tip_slot (f : Face) (v : Nat) (t : touches f v=true) : tip f (slot f v)=v := by
  by_cases a : v=f.a <;> by_cases b : v=f.b <;> simp_all [touches,tip,slot]

theorem corner_slot (f : Face) (sep : Function.Injective (tip f)) (v j : Nat) :
    f.corner v j=(touches f v && (tag f (slot f v)==j)) := by
  have ab : f.a≠f.b := fun h => (by decide : (0:Fin 3)≠1) (@sep 0 1 h)
  have ac : f.a≠f.c := fun h => (by decide : (0:Fin 3)≠2) (@sep 0 2 h)
  have bc : f.b≠f.c := fun h => (by decide : (1:Fin 3)≠2) (@sep 1 2 h)
  apply Bool.eq_iff_iff.mpr
  simp only [Face.corner,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,touches,decide_eq_true_eq]
  by_cases a : v=f.a <;> by_cases b : v=f.b <;> by_cases c : v=f.c <;>
    simp_all [tag,slot] <;> omega

theorem raw_counts (d : Data) (v j : Nat) (xs : List Nat)
    (sep : ∀ i∈xs, Function.Injective (tip (d.face i))) :
    (((xs.filter (fun i => touches (d.face i) v)).map (fun i => tag (d.face i) (slot (d.face i) v))).count j)=
    (group d v j xs).length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    have step := ih (fun i hi => sep i (by simp [hi]))
    have c := corner_slot (d.face a) (sep a (by simp)) v j
    by_cases live : touches (d.face a) v=true <;> by_cases same : tag (d.face a) (slot (d.face a) v)=j <;>
      simp_all [group,List.filter_cons]

theorem fits_of_bound {d : Data} {v : Nat} {xs : List Nat}
    (b : Fin 5) (h : ∀ j : Fin 5, (group d v j.val xs).length≤capacity b j) : fits d v xs=true := by
  have table : ∀ b : Fin 5, capacities[b.val]!∈capacities ∧ ∀ j : Fin 5, (capacities[b.val]!)[j.val]! = capacity b j := by decide +kernel
  apply List.any_eq_true.mpr
  refine ⟨capacities[b.val]!, (table b).1,List.all_eq_true.mpr ?_⟩
  intro j mem
  let t : Fin 5 := ⟨j,List.mem_range.mp mem⟩
  exact decide_eq_true ((table b).2 t ▸ h t)

#print axioms raw_counts
#print axioms fits_of_bound
end Census.Geometry.Recovery.SiteSphere.VertexFan.Trace
