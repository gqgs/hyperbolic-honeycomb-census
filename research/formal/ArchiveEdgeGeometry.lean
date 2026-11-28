import ArchiveEdgeCheck
import EndpointGeometricCongruence
import EndpointLanguageFold

namespace Census.ArchiveEdge
open Geometry EndpointRegister EndpointLanguage RegisterGauge RegisterMarks UniversalCell UniversalSite
namespace Raw
def liftRank (r : Fin 3) : Fin 4 := ⟨r.val+1,by omega⟩
theorem pos_val {p : Problem} {e : Nat} (a : Accepted p e) (x : Fin p.n) (r : Fin 3) :
    (a.rank (liftRank r) x).val = posStep p r x.val := by fin_cases r <;> rfl
theorem walk_val {p : Problem} {e : Nat} (a : Accepted p e) (x : Fin p.n) (w : LocalWord) :
    (run a.rank x (w.map liftRank)).val = reach p x.val w := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    change (run a.rank (a.rank (liftRank r) x) (w.map liftRank)).val = reach p (posStep p r x.val) w
    rw [ih,pos_val]
theorem stepSame {p : Problem} {e f} {a : Accepted p e} {b : Accepted p f} {x y}
    (h : Same a b x y) (w : List (Fin 4)) : Same a b (run a.rank x w) (run b.rank y w) := by
  intro v
  simpa only [append] using h (w++v)

theorem local_eq {p : Problem} {e f} {a : Accepted p e} {b : Accepted p f} {x y}
    {F : Frame} (valid : F.valid p) (h : Same a b x y) : slot F.labels x.val = slot F.labels y.val := by
  have eq : observe p F.tests x.val = observe p F.tests y.val := by
    apply congrArg (pack 8)
    apply List.map_congr_left
    intro w _
    have z := congrArg Fin.val (h (w.map liftRank))
    change slot p.tags (run a.rank x (w.map liftRank)).val % 7 =
      slot p.tags (run b.rank y (w.map liftRank)).val % 7 at z
    simpa only [walk_val] using z
  rw [valid.1 _ x.isLt,valid.1 _ y.isLt,eq]

theorem score_eq {p : Problem} {e f} {a : Accepted p e} {b : Accepted p f} {x y}
    {F : Frame} (valid : F.valid p) (h : Same a b x y) :
    edgeScore F.labels e (F.paths.map (reach p x.val)) =
      edgeScore F.labels f (F.paths.map (reach p y.val)) := by
  apply congrArg (pack 128)
  simp only [List.map_map]
  apply List.map_congr_left
  intro w _
  have neighborhood := stepSame (stepSame h (w.map liftRank)) [0]
  have eq := local_eq valid neighborhood
  change slot F.labels (slot e (run a.rank x (w.map liftRank)).val) =
    slot F.labels (slot f (run b.rank y (w.map liftRank)).val) at eq
  simpa only [walk_val,Function.comp_apply] using eq

end Raw

structure Sample (p : Problem) (F : Frame) where
  e : Nat
  key : Nat
  base : Fin p.n
  hp : p ∈ suppliedTables
  a : Accepted p e
  global : Develops hp a base ∧ Eligible (family hp a base)
  attained : key ∈ F.starts.map (edgeScore F.labels e)
  lower : ∀ k ∈ F.starts.map (edgeScore F.labels e), key ≤ k

def Sample.tiling {p F} (s : Sample p F) : Tiling := ⟨_,s.global.2⟩

theorem key_le_of_congruence {p F} (valid : F.valid p) (s t : Sample p F)
    (cong : ambient.r s.tiling t.tiling) : t.key ≤ s.key := by
  have compared := (ambient_iff_compare s.hp _ t.hp _
    s.global.1 s.global.2 t.global.1 t.global.2).mp cong
  have rooted := (compareRoots_iff s.a t.a s.hp s.base).mp compared
  obtain ⟨sites,ms,hkey⟩ := List.mem_map.mp s.attained
  rw [valid.2.2] at ms
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ms
  rw [valid.2.1] at hi
  have split := List.mem_filter.mp hi
  let q : Fin p.n := ⟨i,List.mem_range.mp split.1⟩
  obtain ⟨v,hv⟩ := (fixed_root s.a t.a s.hp q).mp rooted
  have ve : slot F.labels v.val = slot F.labels 0 :=
    (Raw.local_eq valid hv).symm.trans (beq_iff_eq.mp split.2)
  have vm : v.val ∈ F.roots := valid.2.1 ▸ List.mem_filter.mpr
    ⟨List.mem_range.mpr v.isLt,beq_iff_eq.mpr ve⟩
  have iv := Raw.score_eq valid hv
  change edgeScore F.labels s.e (F.paths.map (reach p i)) = _ at iv
  rw [← hkey,iv]
  apply t.lower
  exact List.mem_map_of_mem (valid.2.2 ▸ List.mem_map_of_mem vm)

theorem congruent_keys {p F} (valid : F.valid p) (s t : Sample p F)
    (cong : ambient.r s.tiling t.tiling) : s.key=t.key :=
  Nat.le_antisymm (key_le_of_congruence valid t s (ambient.symm cong)) (key_le_of_congruence valid s t cong)

theorem decode_trace {p : Problem} (good : TrivialMask.Good p) {m : Nat}
    (seen : m ∈ (fullSolutions p).map TrivialMask.mask) :
    ∃ ids ∈ fullSolutions p, TrivialMask.mask ids=m ∧ assembled p ids=some (decoded p m) := by
  have value := ((TrivialMask.mem_masks_iff p good m).mp seen).2
  cases tr : TrivialMask.trace m p.rows [] with
  | none => simp [TrivialMask.leaf,tr] at value
  | some ids =>
    have facts : TrivialMask.mask ids=m ∧ valid p ids=true := by
      by_cases eq : TrivialMask.mask ids=m <;> cases v : valid p ids <;> simp_all [TrivialMask.leaf]
    have mem := List.mem_filter.mpr ⟨trace_selects _ _ _ tr,facts.2⟩
    cases ass : assembled p ids with
    | none => simp [valid,ass] at facts
    | some e => exact ⟨ids,mem,facts.1,by simp [decoded,tr,ass]⟩

theorem actual {p : Problem} (hp : p∈suppliedTables) (good : TrivialMask.Good p) {m : Nat}
    (seen : m ∈ (fullSolutions p).map TrivialMask.mask) (base : Fin p.n) :
    ∃ a : Accepted p (decoded p m), Develops hp a base ∧ Eligible (family hp a base) := by
  obtain ⟨ids,mem,_,ass⟩ := decode_trace good seen
  obtain ⟨e,h,a,f⟩ := eligible_of_solution hp mem
  cases Option.some.inj (h.symm.trans ass)
  exact ⟨a,(f base).1,(f base).2.2⟩

noncomputable def sample {p F pool X} (hp : p∈suppliedTables) (good : TrivialMask.Good p)
    (seen : ∀ m ∈ (pool : List (List Nat)).flatten, m ∈ (fullSolutions p).map TrivialMask.mask)
    (ok : accepts p F pool X=true) (base : Fin p.n) : Sample p F :=
  let checks := accept_sound ok
  let ex := actual hp good (seen _ checks.1) base
  ⟨_,X.key,base,hp,ex.choose,ex.choose_spec,checks.2.1,checks.2.2⟩

#print axioms congruent_keys
#print axioms actual
end Census.ArchiveEdge
