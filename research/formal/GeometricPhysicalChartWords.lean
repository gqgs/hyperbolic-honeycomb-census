import Std

namespace Census.Geometry.Recovery.PhysicalChart
def run {A : Type _} (step : Fin 2 → A → A) (a : A) : List (Fin 2) → A
  | [] => a
  | r::w => run step (step r a) w

theorem run_append {A : Type _} (s : Fin 2 → A → A) (a : A) (v w : List (Fin 2)) :
    run s a (v++w)=run s (run s a v) w := by
  induction v generalizing a with
  | nil => rfl
  | cons r v ih => exact ih _

/-- Record the seven-valued tag and equality to the initial flag at each
position of an alternating walk. The return marker also detects a shorter
fan whose repeated tags could otherwise look identical. -/
def trace {A : Type _} [DecidableEq A] (step : Fin 2 → A → A) (tag : A → Fin 7)
    (base : A) : Nat → Bool → A → Nat
  | 0,_,_ => 0
  | n+1,b,x => (tag x).val + (if base=x then 8 else 0) +
      16*trace step tag base n (!b) (step (if b then 1 else 0) x)

end Census.Geometry.Recovery.PhysicalChart
