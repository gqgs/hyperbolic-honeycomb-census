"""Compile the private chamber checkpoint, following its explicit theorem roots."""

from pathlib import Path
import subprocess
import sys


def build_extensions(root: Path, compile_module):
    for generator in GENERATORS:
        subprocess.run([sys.executable, "-B", str(root / generator), "--check"],
                       cwd=root, check=True)
    done = set()

    def visit(name):
        if name in done:
            return
        source = root / (name + ".lean")
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                dependency = line.removeprefix("import ").strip()
                if dependency in MODULES:
                    visit(dependency)
        compile_module(name)
        done.add(name)

    for name in sorted(MODULES):
        visit(name)


GENERATORS = [
    "opposite_balance.py",
    "four_cap_residue.py",
    "four_cap_primal.py",
    "four_cap_primal_flags.py",
    "four_cap_flag_cover.py",
    "four_cap_primal_endpoints.py",
]

MODULES = set("""
ChamberDevelopment ChamberNearest ChamberNearestAtlas ChamberNearestFourCap
ChamberNearestKlein ChamberNearestSystem ChamberNearestWords ChamberProper
ChamberQuotient DelaunayIntersection DelaunaySpans EndpointContinuation
EndpointRegister FlagAssembly FlagDevelopment FlagRankTables FlagRepresentatives
FlagResidues FlagWindowTransport FlagWindows FourCapBasisRigidity FourCapBasisTest
FourCapChamber FourCapChamberBisector FourCapChamberCover FourCapChamberVertices
FourCapDevelopment FourCapFullStabilizer FourCapInequivalence FourCapNearest
FourCapNearestCells FourCapNeighborKeys FourCapNeighbors FourCapPairObstruction
FourCapPrimal FourCapPrimalChecks FourCapPrimalCoverage FourCapPrimalData
FourCapPrimalEdges FourCapPrimalEndData FourCapPrimalEndpoint
FourCapPrimalFlagChecks FourCapPrimalFlagChecks0 FourCapPrimalFlagChecks1
FourCapPrimalFlagChecks2 FourCapPrimalFlagChecks3 FourCapPrimalFlagChecks4
FourCapPrimalFlagChecks5 FourCapPrimalFlagChecks6 FourCapPrimalFlagDefs
FourCapPrimalFlagOrbits FourCapPrimalFlags FourCapPrimalOrbit FourCapPrimalRegister
FourCapPrimalSignature FourCapPrimalWeights FourCapSpans FourCapTiling MirrorAtlas
OppositeBalance OppositeLarge OppositeMiddle OppositeSmall OppositeTables
OppositeTrivial OppositeWeights PanelDevelopment PanelQuotient PanelSymmetry
RealizationTransfer RealizationTransferChambers RealizationTransferProjective
ResidueFan ResidueFanCorners ResidueFanFourCap ResidueFanMatrix ResidueFanOrders
ResidueFanTables
""".split())
