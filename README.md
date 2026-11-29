# A fixed-metric census of vertex-transitive hyperbolic honeycombs

**Guilherme Souza · 28 November 2026**

AI research collaborators: **Solace and Astra**.

[Read the paper (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Exact Lean theorem](research/formal/FixedMetricCensus.lean) · [Reproduction guide](research/paper/README.md) · [Proof ledger](research/formal/fixed_metric_census.md)

![Six spherical vertex links](paper/six-links.png)

The classification concerns locally finite, face-to-face, vertex-transitive tilings of curvature −1 hyperbolic three-space by the three specified uniform solids: tetrahedra, truncated tetrahedra and truncated octahedra, with common edge length arcosh(8) and respective vertex incidences 8, 24 and 24.

The theorem establishes **10,242** classes up to all ambient isometries and **10,612** up to orientation-preserving isometries. Exactly 370 full classes split into two orientation-preserving classes. The geometric realization and converse, finite counts, and quotient cardinalities are all formalized in Lean.

| Vertex link | Classes | Chiral classes |
|---|---:|---:|
| Waterman | 1 | 0 |
| One cap | 3,053 | 104 |
| Two sharing one axis | 3,744 | 144 |
| Two opposite | 0 | 0 |
| Three caps | 3,443 | 122 |
| Four alternating caps | 1 | 0 |
| **Total** | **10,242** | **370** |

![Poincaré projection of an adjacent-two-cap witness](paper/adjacent-poincare.png)

## Reproduction

The complete research source and proof certificates are in [research/](research/). The [compressed witness list](research/paper/witnesses.txt.xz) contains one representative per full class. From the repository root:

```sh
cd research
sha256sum -c SHA256SUMS
python3 paper/reproduce.py quick
```

For the independent full enumeration and external proof checker, see the [reproduction guide](research/paper/README.md). The complete Lean replay, including pinned Lean 4.24.0 and mathlib versions, build stages and terminal axiom report, is described in the [proof ledger](research/formal/fixed_metric_census.md). The PDF's ancillary archive is also available in the [source package](paper/Honeycomb-Census-arXiv-source.zip).

This is a research preprint, not a peer-reviewed journal article. Historical priority and independent specialist review remain open. The paper acknowledges the substantial contributions of AI assistants Solace and Astra.

## License

Original software, including the Lean proofs and reproduction scripts, is licensed under [Apache-2.0](LICENSE-APACHE-2.0). Original research content, including the paper, figures, documentation and compiled census data, is licensed under [CC BY 4.0](LICENSE-CC-BY-4.0). See [LICENSE](LICENSE) for the full scope and third-party exclusions.

## Citation

Souza, Guilherme. *A fixed-metric census of vertex-transitive hyperbolic honeycombs.* Research preprint, 2026. [Version v1.0.1](https://github.com/gqgs/hyperbolic-honeycomb-census/tree/v1.0.1).
