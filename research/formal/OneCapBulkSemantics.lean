import OneCapBulkChecks
import OneCapBulkLogic

/-! Instantiate the support and gallery interpretation with the kernel
checks on the stored component tables. These declarations have no certificate
hypothesis. -/
namespace Census.OneCap.Bulk
def geometryFacts (b : ComponentId) : GeometryFacts b :=
  ⟨scoreSelf b,scoreStrict b,tipSame b,route_allowed b,route_end b,next_back b,next_edge b⟩

theorem pairOn (b : ComponentId) (i j : Row b) (r : Fin 4) (h : common b i j r) :
    coordinate b i r = coordinate b j r ∧ (∑ k, sep b i j k * coordinate b i r k) = 0 :=
  (geometryFacts b).pairOn i j r h
theorem pairOff (b : ComponentId) (i j : Row b) (r : Fin 4) (h : ¬ common b i j r) :
    0 < (∑ k, sep b i j k * coordinate b i r k) ∧ (∑ k, sep b i j k * coordinate b j r k) < 0 :=
  (geometryFacts b).pairOff i j r h
theorem pairTip (b : ComponentId) (i j : Row b) : common b i j (omitted b) := (geometryFacts b).pairTip i j
theorem pairPath (b : ComponentId) (i j : Row b) :
    (word b i j).foldl ResidueData.nextRow (embed b i)=embed b j := (geometryFacts b).pairPath i j
theorem pairAllowed (b : ComponentId) (i j : Row b) (r : Fin 4) (hr : r ∈ word b i j) :
    ¬common b i j r := (geometryFacts b).pairAllowed i j r hr

#print axioms pairOff
#print axioms pairPath
end Census.OneCap.Bulk
