import UniversalSiteLevels

/-! Any point where two distinct developed coarse cells meet belongs to
a common entire exposed face. Choose an incident flag in each cell and
take the largest rank of a common flag corner. -/
namespace Census.UniversalSite
open Set Geometry RegisterGauge RegisterMarks EndpointRegister EndpointContinuation
open FlagDevelopment.Models Projective
variable {p : Problem} {e : Nat} (hp : p ∈ suppliedTables) (a : Accepted p e) {q : Fin p.n}

private theorem shared_level (D : Develops hp a q) (i j : (system hp a).Lift q)
    (ne : owner hp a i ≠ owner hp a j) {x : Point}
    (hit : x ∈ (models hp a).body i ∩ (models hp a).body j) :
    ∃ r, r ≠ 3 ∧ level hp a i r = level hp a j r ∧ x ∈ level hp a i r := by
  classical
  let T := ranked hp a
  let F : Finset (Fin 4) := Finset.univ.filter (fun r => T.corner i r = T.corner j r)
  rw [D.faceToFace i j] at hit
  have toFin (r : Fin 4) (h : T.corner i r = T.corner j r) : r ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have non : F.Nonempty := by
    by_contra empty
    have bad := hit (four 0 0 0 1) (by
      rintro _ ⟨r,hr,rfl⟩
      exact (empty ⟨r,toFin r hr⟩).elim)
    norm_num [affineLinear,four,V.dot,show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide] at bad
  let r := F.max' non
  have present : r ∈ F := Finset.max'_mem F non
  have eq : T.corner i r = T.corner j r := (Finset.mem_filter.mp present).2
  have same := corner_level hp a D r eq
  have nt : r ≠ 3 := by
    rintro z
    exact ne (by simpa only [z,top_level] using same)
  refine ⟨r,nt,same,?_⟩
  rw [level_as_hull]
  intro l bound
  apply hit l
  rintro _ ⟨t,ht,rfl⟩
  have inside := lower_corner hp a i t r (Finset.le_max' F t (toFin t ht))
  rw [level_as_hull] at inside
  exact inside l bound

theorem intersection_face (D : Develops hp a q) (u v : (system hp a).Lift q)
    (ne : owner hp a u ≠ owner hp a v) {x : Point}
    (both : x ∈ owner hp a u ∩ owner hp a v) :
    ∃ (i : (system hp a).Lift q) (r : Fin 4), x ∈ (models hp a).body i ∧ x ∈ level hp a i r ∧
      face (owner hp a u) (level hp a i r) ∧ face (owner hp a v) (level hp a i r) := by
  obtain ⟨w,aw,hi⟩ := assemble_owner hp a u both.1
  obtain ⟨z,az,hj⟩ := assemble_owner hp a v both.2
  let i := finish u w
  let j := finish v z
  have fu : owner hp a i = owner hp a u := hold_word hp a u w aw
  have fv : owner hp a j = owner hp a v := hold_word hp a v z az
  have different : owner hp a i ≠ owner hp a j := fun h => ne (fu.symm.trans (h.trans fv))
  obtain ⟨r,nr,same,cell⟩ := shared_level hp a D i j different ⟨hi,hj⟩
  refine ⟨i,r,hi,cell,?_,?_⟩
  · rw [← fu]
    exact level_face hp a i r nr
  · rw [← fv,same]
    exact level_face hp a j r nr

#print axioms intersection_face
end Census.UniversalSite
