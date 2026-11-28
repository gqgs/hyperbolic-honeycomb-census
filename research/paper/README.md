# Reproducibility package

[All 10,242 representatives](witnesses.txt.xz) · [Per-problem proof transcript](../census_audit_verification.txt)

The theorem fixes curvature −1, common edge length arcosh(8), three specified compact solids, incidence counts (8, 24, 24), locally finite face-to-face coverage of all hyperbolic three-space, and geometric vertex transitivity. Lean proves exactly 10,242 classes under all ambient isometries and 10,612 under orientation-preserving isometries for this entire family. The manuscript also supplies an independently checked external enumeration. The human author remains accountable for the manuscript and any submission. Historical priority remains open. [Unrestricted Lean theorem, axiom report and replay](../formal/fixed_metric_census.md)

Lean proves that every eligible tiling is congruent to a development from the original 35 tables and that its link is uniquely recognized. The opposite-cap link is impossible in this family. The catalogued unrotated Waterman link and the alternating four-cap link each force a unique global extension, with respectively 7 and 14 orbits of physical flags. Four-cap origin stabilizer order 24 and the full six-mirror group also have independent checks. [Geometric converse](../formal/original_geometric_converse.md) · [Four-cap construction](../formal/four_cap_development.md) · [Waterman construction](../formal/waterman_development.md)


The contribution disclosure appears in the article.

The two explicit full-stabilizer one-cap tilings also have an independent proof of ambient inequivalence. At every vertex they have respectively zero and six incident edges whose straight continuation occurs at exactly one end. [Exact one-cap invariant](../formal/one_cap_development.md)

The Lean theorem `UniversalSite.eligible_of_solution` realizes every solution selected from any of the 35 original marked tables as an eligible tiling, with exact distinct-cell counts at every site. Its proof constructs the global development and the coarse cells. It uses only the standard Lean axioms. For every pair of selected endpoints, their realized tilings are ambient-congruent exactly when a finite flag-language comparison succeeds. This includes orientation-reversing motions. A certified six-to-one fold exhibits two different markings with exactly the same geometric cells. A checked finite invariant separates all 10,242 realized archive entries as actual full ambient classes. Every one of the 10,242 entries of the original tagged archive has a checked realization with its specified table and exact mask. Exactly 370 named classes admit only orientation-preserving symmetries, giving 10,612 proper classes above the named full classes. Lean proves that each unrestricted census equality is equivalent to coverage by those named full classes. Lean has verified the complete original marking counts on all 35 tables. Every one of the 89,868 raw positions has a named geometric assignment. The original one-, adjacent-two- and three-cap trivial-stabilizer tables contribute 28,354, 29,160 and 31,912 positions, respectively. [Complete original count](../formal/OriginalMarkedCensus.lean) · [Last one-cap certificate](../formal/p05_c3_terminal.md) · [Orientation proof](../formal/oriented_classes.md) · [Arbitrary recovery](../formal/original_geometric_converse.md) · [Archive realization](../formal/archive_realization.md) · [Formal equivalence](../formal/universal_development.md) · [Finite bounds](../formal/trivial_stabilizers.md)

## Reproduce

From the parent research directory, with Python 3.12 and a C++17 compiler:

~~~sh
python paper/reproduce.py quick
~~~

This checks the exact solid geometry, repeats the spherical search, expands every archived option list, validates each involution and polygon period, and minimizes all 10,242 marked representatives. It verifies every class-file digest and orientation count. The quick run uses only the Python standard library. It checks the supplied list; a completeness test additionally rules out omitted solutions.

~~~sh
python -m pip install 'python-sat==1.9.dev25'
curl -fsSL https://raw.githubusercontent.com/marijnheule/drat-trim/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c -o /tmp/census-drat-trim.c
cc -O2 /tmp/census-drat-trim.c -o /tmp/census-drat-trim
python paper/reproduce.py full --checker /tmp/census-drat-trim
~~~

Full mode repeats the quick run, generates all 89,868 marked solutions across 35 searches with CaDiCaL, compares complete minimized tables with the archive, tests every record and the complement with MiniSat, and verifies each Glucose refutation using DRAT-trim. Runs use newly allocated output directories. To retain DIMACS and proof files for any search, follow [the full audit reproduction instructions](../census_adversarial_audit.md) with `audit_drat.py --keep`. To check the other search and its normalizer quotient, use the optional original-witness comparison in the same document. The SHA-256 of the decompressed witness archive is `2b045a757e33ba747338136fc6e757aeedee83e9b1544bf6ca5ac7ab47226592`. The article source is distributed separately as the main arXiv submission.

## Questions for a specialist

1. Does the spherical search discard only impossible partial links? Check the altitude bound, cyclic return test and injectivity of the completed surface before reading the list of six cap patterns.
2. Does projecting a self-paired fan to a stabilizer orbit preserve all lifts relevant to a neighboring star? Pay particular attention to an improper symmetry fixing an edge.
3. In the abstract gluing by (state, placement), does each component fixing a rank comprise exactly one geometric star? The edge-midpoint and face-center arguments and completeness before covering are the essential checks.
4. Does matching ordered metric observations along every rank word force a single ambient isometry of the unmarked developments? Check both directions, the free physical flag action and equivalence allowing reflections.
5. Do the two solver encodings have the stated quantifiers over whole-edge options and their auxiliaries? The DRAT check applies to those encodings. Compare their quantifiers with those of the original Lean selectors and the unrestricted geometric theorem.
6. Has this same metric family been treated under a different diagram, Delaney symbol or catalogue name? Comparison should use the exact link and global equivalence, since chamber presentations can differ.

## Source provenance

On 27 November 2026 the original catalogue bytes were retrieved directly. The printed incidence entry gives the three multiplicities, edge valences and the linked Waterman vertex figure. The methods page attributes a general construction to M. Jacquet and describes community discussion. These statements do not identify the first discoverer of every realization.

| Catalogue source | Interpretation | Retrieved HTML SHA-256 |
|---|---|---|
| [Incidence entry](https://bendwavy.org/klitzing/incmats/2nTut+nToe+2nTet.htm) | The unrotated honeycomb | `f85a940c86a558df43554f2e15acef5d895807d0178793b4bc6520fb35e7f6c1` |
| [Vertex figure](https://bendwavy.org/klitzing/incmats/do3ox4oq_zh.htm) | Waterman lattice centers and radius | `483117a775ff400ef7ced6ba23b29a3a690a9e7312fbc08ebed463d0a770001f` |
| [Coxeter domains](https://bendwavy.org/klitzing/dimensions/coxeter.htm) | Non-simplicial diagrams, vertex-figure construction and attribution | `6fec69f0eaace2d7b54b15b52bd3ba0ec4305b1c250eb40ee705b3c726a7525e` |
| [Gyrated comparison](https://bendwavy.org/klitzing/incmats/nOct+nSirco+4nCube-gyro.htm) | Different palette | `ec0d836fefb3fdeec152de4831b3eee81800313f92f641e7ae1b2e60ef41b618` |

The bibliography distinguishes Dress and Delgado-Friedrichs on equivariant tilings, Tegula's two-dimensional census, Martelli's Coxeter/Wythoff survey and DeBlois's Delaunay theorem. Searches used names and aliases of the catalogue entry, the cell types, vertex-figure-first constructions, non-Wythoffian uniform honeycombs and Delaney-symbol enumerations. No additional source located in this bounded search establishes the same fixed-family enumeration. Historical priority and a comprehensive non-simplicial comparison remain unresolved.
