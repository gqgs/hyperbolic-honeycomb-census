"""Join the checked 16-page scalar, 80-page typed and one-page local-mask runs."""
import argparse
from pathlib import Path
from bit_rup_shared import LEAN
from p25_original_check import compile_one

ROOT='''import P25TermsP0095Result
import P25LocalP0096Step
import BitRupTermTransfer

namespace Census.P25Mixed
open BitRup BitRup.Terms P25SharedRup
theorem through96 (a : Nat → Bool)
    (initial : ∀ i < base, Sparse.Satisfies a (P25UpperChunks.original i)) :
    ∀ i < 154288, Sparse.Satisfies a (table P0096.code i) := by
  apply P25LocalMask.P0096.bound
  have p := convertPrior a P0096.code P0095.code 153264
      (fun _ h₁ h₂ => P0096.earlier h₁ h₂) (P25Terms.P0095.consequence a initial)
  exact fun i hi => (curry_iff _ _).mp (p i hi)
#print axioms through96
end Census.P25Mixed
'''

MARKED='''import P25MixedPrefix
import P25SharedBankAlignment
import P25UpperOriginal

namespace Census.P25Mixed
open BitRup P25SharedRup
theorem selectors (ids : List Nat) (sol : ids ∈ fullSolutions p2_5) :
    ∀ i < 154288, Sparse.Satisfies (TrivialMask.mask ids).testBit (Bank.row i) := by
  intro i hi
  rw [Bank.row_P0096 i hi]
  exact through96 _ (P25UpperChunks.original_valid ids sol) i hi
#print axioms selectors
end Census.P25Mixed
'''

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--deps",type=Path,action="append",required=True)
    p.add_argument("--marked",action="store_true")
    p.add_argument("--lean",type=Path,default=LEAN)
    a=p.parse_args(); out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    dirs=[out,*(d.resolve() for d in a.deps)]
    for name,src in [("P25MixedPrefix",ROOT)]+([("P25MixedSelectors",MARKED)] if a.marked else []):
        (out/(name+".lean")).write_text(src)
        compile_one(out,name,a.lean.resolve(),dirs,True)
