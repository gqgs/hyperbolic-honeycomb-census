import OneCapStraightAmbient

namespace Census.OneCap.Straight
open Geometry Coarse

/-- A canonical identity frame occurs over each state. Consequently every
actual absolute frame is itself a symmetry of the same geometric family. -/
theorem reached_maps {e : Fin 2} (u : (system e).Lift 0) :
    maps ((models e).motion u.val.2) (family e 0) (family e 0) := by
  obtain ⟨v,hs,hf⟩ := root_gauge e u.val.1
  obtain ⟨g,eq⟩ := ((system e).same_state_iff 0 v u).mp hs
  have fr := congrArg (fun z : (system e).Lift 0 => z.val.2) eq
  change g.val * v.val.2 = u.val.2 at fr
  rw [hf,mul_one] at fr
  exact fr ▸ return_maps g

/-- The relative motion for any one of the 448 individual registered
moves is an actual symmetry; there is no assumption of overall periodicity. -/
theorem shift_maps (e : Fin 2) (p : Fin 56) (r : Fin 4) :
    maps ((models e).motion ((system e).shift r p)) (family e 0) (family e 0) := by
  obtain ⟨v,hs,hf⟩ := root_gauge e p
  have m := reached_maps ((system e).rank 0 r v)
  change maps ((models e).motion (v.val.2 * (system e).shift r v.val.1)) _ _ at m
  simpa only [hs,hf,one_mul] using m

#print axioms reached_maps
#print axioms shift_maps
end Census.OneCap.Straight
