"""Reproduce the endpoint certificates and compile their local Lean import closure."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

# The two initial endpoint generators and the two small search tables are tracked.
TRACKED_CHECKS = [
    ("one_cap_frames.py", "--check"),
    ("selector_cnf.py", "--check"),
    ("one_cap_physical.py", "--check"),
    ("three_cap_positive.py", "--check", "--problem", "p0_1"),
    ("three_cap_positive.py", "--check", "--problem", "p2_1"),
]

# Each output is either an importable literal table or a small proof shard.
# The exact content of every reconstructed file is pinned by endpoint_generated.sha256.
GENERATORS = [
    ("one_cap_physical_moves.py",),
    ("register_gauges.py",),
    ("register_gauge_words.py",),
    ("one_cap_residue_tables.py",),
    ("one_cap_residue_sample.py",),
    ("flag_cone_programs.py", "--emit-sample"),
    ("one_cap_bulk.py",),
    ("one_cap_bulk_packets.py",),
    ("one_cap_bulk_proofs.py",),
    ("one_cap_bulk_cones.py",),
    ("one_cap_root_star.py",),
    ("one_cap_straight.py",),
    ("register_template_marks.py",),
    ("positive_batches.py", "p1_1"),
    ("positive_batches.py", "p0_2"),
    ("positive_batches.py", "p2_2"),
    ("positive_batches.py", "p2_3"),
    ("positive_batches.py", "p2_4"),
    ("positive_batches.py", "p1_2"),
    ("positive_batches.py", "p1_3"),
    ("endpoint_transport.py", "0", "3"),
    ("endpoint_transport.py", "0", "4"),
    ("endpoint_transport.py", "2", "3"),
    ("endpoint_transport.py", "2", "4"),
    ("register_physical_entries.py", "--all"),
    ("register_quotient_maps.py",),
    ("trivial_search_indices.py",),
    ("TrivialMaskPrefix.py",),
    ("opposite_balance.py",),
    ("register_static_marks.py",),
    ("universal_face_data.py",),
    ("universal_cell_packets.py",),
    ("universal_inventory_data.py",),
    ("endpoint_language_example.py",),
    ("endpoint_language_ten.py",),
    ("trivial_search_packet.py", "."),
    ("TrivialMaskPrefixCompact.py", "--data-only"),
    ("trivial_search_group_proof.py",),
    ("trivial_search_rectangle12.py",),
    ("trivial_search_tree_sample.py",),
    ("trivial_search_flat.py",),
]

ROOTS = """
trivial_search_flat_sample trivial_search_tree_sample trivial_search_rectangle12 trivial_search_group0
trivial_search_branch_p25 trivial_search_option314
GeometricOrientedFiber GeometricLinkLanguage GeometricLinkConjugacy EndpointClassification MarkedTotal EndpointLanguageTen EndpointGeometricCongruence UniversalInventoryRealization EndpointLanguageOneCap GeometricFacetCrossing
UniversalSolidDevelopment UniversalCoarseFaces RegisterUniversalDevelopment
RegisterUniversalMarks UniversalCellPeeling UniversalSiteTransitivity GeometricEdgeRank
TrivialMaskPrefix trivial_search_slice_p25 trivial_search_p0_5 trivial_search_p1_4
TrivialMaskExamples TrivialMaskBounds TrivialPositive SelectorCNFFixture trivial_search_rules
FlagTemplateMarking OneCapPhysicalMetric OneCapPhysicalAcross
RegisterGaugeRelations OneCapResiduePatch OneCapPacketDevelopment
ThreeCapPositive OneCapPositive Proper1H1 Proper0H2 Proper2H2
OneCapInequivalence OneCapBulkDevelopment OneCapCoarseFlags OneCapCoarseSample
OneCapBulkCones RegisterGaugeFaces RegisterMarkGeometry RegisterMarkCovers
RegisterPhysicalCheckpoint GeometricFlagStabilizer RegisterQuotientDevelopment RegisterQuotientDictionary RegisterMarkedFaces Proper2H3 Proper2H4 Proper1H2 Proper1H3
Conjugate0H3Ordered Conjugate0H4Ordered Conjugate2H3Ordered Conjugate2H4Ordered
""".split()


def prepare_endpoint(root: Path):
    for command in TRACKED_CHECKS + GENERATORS:
        subprocess.run([sys.executable, "-B", *command], cwd=root, check=True)
    for line in (root / "endpoint_generated.sha256").read_text().splitlines():
        expected, filename = line.split(maxsplit=1)
        if sha256((root / filename).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Endpoint certificate differs from the manifest: {filename}")


def build_endpoint(root: Path, compile_module, compiled=()):
    """External modules come only from the pinned Lean and mathlib package environment."""
    prepare_endpoint(root)
    finished = set(compiled)

    def visit(name):
        if name in finished:
            return
        path = (root / Path(*name.split("."))).with_suffix(".lean")
        for line in path.read_text().splitlines():
            if not line.startswith("import "):
                continue
            for dep in line.split()[1:]:
                source = (root / Path(*dep.split("."))).with_suffix(".lean")
                if source.is_file():
                    visit(dep)
                elif dep.split(".")[0] not in {"Init", "Std", "Lean", "Mathlib", "Batteries"}:
                    raise FileNotFoundError(source)
        compile_module(name)
        finished.add(name)

    for name in ROOTS:
        visit(name)
