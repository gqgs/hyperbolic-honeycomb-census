import SiteFan
namespace Census.SiteFan
private def unpack (rows : Array Nat) (i j width : Nat) :=
  (rows[i]! >>> (width*j)) % 2^width

/-- Facet and normal data come directly from the existing integer link models.
The three extra arrays suggest neighboring facets and routes for the verifier. -/
def fromLink (pts : Array Links.V) (fs : Array Links.Face) (across next depth : Array Nat) :
    Data (Fin 56) where
  ray i k := let f := fs[i.val]!; pts[triple f.i f.j f.k k]!
  normal i := fs[i.val]!.normal
  height i := fs[i.val]!.height
  across i k := ⟨unpack across i k 6 % 56, Nat.mod_lt _ (by decide)⟩
  next i j := ⟨unpack next i j 2 % 3, Nat.mod_lt _ (by decide)⟩
  depth i j := unpack depth i j 5
end Census.SiteFan
