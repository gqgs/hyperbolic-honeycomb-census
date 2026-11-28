"""Join private, already kernel-checked archive and physical proof packages in Lean 4.24.0."""
import argparse
from pathlib import Path
import re
import shutil

from coverage_columns_release import compile_modules
from p25_sparse_final import BASE

HERE = Path(__file__).resolve().parent
ROOTS = {
    "settled": ("OriginalResidualCoverage", {"settled_range", "all_iff_two"}),
    "geometric": ("ArchiveGeometricConverse", {"unrestricted_iff_raw", "original_proper_onto",
                                              "finite_proper", "lower_cardinalities"}),
    "combined": ("ArchiveRemainingCensus", {"full_iff_two", "proper_iff_two", "two_iff_compare"}),
    "banks": ("ArchiveCensusPositiveBanks", {"counts_of_bounds_and_banks", "counts_of_marked_total"}),
    "upper": ("ArchiveCensusTwoBounds", {"positive_banks", "total_iff_two_upper", "counts_of_two_upper",
                                        "counts_of_raw_upper", "extra_raw_of_failed_count"}),
    "p14nine": ("P14NineBounds", {"lower", "upper_iff_nine"}),
    "p05joint": ("P05Chart2Joint", {"unrestricted"}),
    "fibers": ("ArchiveCensusElevenBounds", {"raw_total_iff_eleven", "counts_of_eleven"}),
    "p05centralPop": ("P05CentralPop", {"centralPop", "sidePop"}),
    "p05centralLower": ("P05CentralLower", {"central_lower", "side_lower"}),
    "p05central": ("P05CentralBounds", {"original_iff"}),
    "discharge": ("ArchiveCensusFiberDischarge", {"discharge_fibers"}),
    "matrix": ("P14SettledMatrix", {"resolved"}),
    "p14exact": ("P14OriginalCount", {"exact_count"}),
    "p05two": ("P05TwoSeeds", {"original_iff"}),
    "p05one": ("P05OneRemaining", {"original_iff"}),
    "markedTwo": ("OriginalMarkedTwoSeeds", {"total_iff_two_seeds"}),
    "lastOne": ("P05OriginalCount", {"exact_count", "first_row"}),
    "marked": ("OriginalMarkedCensus", {"exact_total"}),
    "unrestricted": ("FixedMetricCensus", {"fixed_metric_census"}),
    "central": ("ArchiveCensusCentral", {"raw_iff", "counts"}),
    "progress": ("ArchiveCensusCertifiedFibers", {"raw_iff_remaining", "counts_of_remaining"}),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--stage", choices=[*ROOTS, "all"], default="all")
    p.add_argument("--dependency", type=Path, action="append", default=[],
                   help="checked source or archive object directory, in search order")
    p.add_argument("--lean", default="lean")
    p.add_argument("--rss-kib", type=int, default=6000000)
    a = p.parse_args()
    out = a.work.resolve()
    if out == HERE or HERE.is_relative_to(out) or a.rss_kib <= 0:
        p.error("choose a dedicated output directory and a positive RSS limit")
    lean = shutil.which(a.lean)
    if not lean:
        p.error("missing Lean 4.24.0 executable")
    out.mkdir(parents=True, exist_ok=True)
    # Prefer the canonical, split p1_3 modules over older local build layouts.
    defaults = [".one-release", ".physical-align", ".proper-release", ".physical-chart",
                ".local-link/olean", ".local-quotient", ".forced-physical", ".fan-local",
                ".p25-sparse-join", ".marked-aggregate", ".projection-proper", ".projection-orbits",
                ".projection-switches", ".projection-identity", ".projection-columns",
                ".branch-intersections/olean", *BASE, ".archive-orientation/build", ".proper-archive"]
    dirs = [*a.dependency, *(HERE / d for d in dict.fromkeys(defaults)),
            *HERE.glob(".lake/packages/*/.lake/build/lib/lean")]
    fiber_dirs = [
        ".p05-central-join", ".p05-chart1/fresh", ".p05-chart1/fresh/exclusion", ".p05-c3-rup", ".p05-chart3",
        ".p14-fiber-complement", ".fibers-2413", ".fibers-3410", ".fibers-2411", ".grouped-upper",
        ".direct-upper-leaves/three409", ".direct-upper-leaves/two-409",
        ".direct-upper-leaves/frontier-1-409", ".direct-upper-leaves/zero408full",
        ".direct-upper-leaves/zero408cert", ".direct-upper-leaves/zero2x409",
        ".direct-upper-leaves/zero408", ".direct-upper-leaves", ".p14-direct/checked",
        ".p14-root-fresh", ".upper-original-14", ".dead-options", ".p05-chart2",
        ".p05-chart2/full-left", ".p05-chart2/full-right", ".p05-chart2/release",
        ".p05-upper/charts", ".p05-upper", ".finite-new",
    ]
    for stage in (ROOTS if a.stage == "all" else [a.stage]):
        name, required = ROOTS[stage]
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
        search = [*dirs, *(HERE / d for d in fiber_dirs)] if stage in {"p14nine", "p05joint", "p05centralPop", "p05centralLower", "p05central", "fibers", "discharge", "matrix", "central", "p14exact", "p05two", "markedTwo", "p05one", "lastOne", "marked", "unrestricted", "progress"} else dirs
        compile_modules(out, [name], Path(lean).resolve(), search, a.rss_kib, a.rss_kib, False)
        log = (out / (name + ".log")).read_text()
        found = set()
        for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
            unexpected = {x.strip() for x in axioms.split(",")} - ALLOWED
            if unexpected:
                raise RuntimeError(f"{decl}: unexpected axioms {unexpected}")
            found.add(decl.rsplit(".", 1)[-1])
        if required - found or "declaration uses 'sorry'" in log:
            raise RuntimeError(f"incomplete theorem report for {name}: {required - found}")


if __name__ == "__main__":
    main()
