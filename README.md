# Two-bin hardness for unit-fraction bin packing

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007)

Every item has size 1/d, each bin has capacity one, and the items are listed individually. Even with total size exactly two, deciding whether two bins suffice is strongly NP-complete. In the reduction three bins always suffice. The known additive-one algorithm then makes 3/2 the sharp deterministic absolute approximation ratio unless P = NP. The asymptotic ratio is one.

Bar-Noy, Ladner and Tamir ask about the offline unit-capacity case in [§6(2) of their 2007 paper](https://doi.org/10.1145/1273340.1273344).

[Manuscript PDF](paper/Denktas%20-%20Two-bin%20hardness%20for%20unit-fraction%20bin%20packing.pdf) · [LaTeX source](paper/unit-fraction-bin-packing.tex) · [Citation](CITATION.cff)

Preprint DOI: [10.5281/zenodo.25348894](https://doi.org/10.5281/zenodo.25348894).

## Reproduce

Use Lean 4.36.0 and Python 3. The project pins the matching Mathlib revision in `lake-manifest.json`. From the repository root with Elan installed, run

    lake exe cache get
    ./scripts/check.sh

This builds the Lean project, checks the declarations in `Audit.lean` against the standard axiom set, and runs the exact-arithmetic examples. The replay demonstrates the reduction without writing its potentially large item lists to disk. To compile the manuscript, run `pdflatex unit-fraction-bin-packing.tex` twice from `paper/`.

## What is in Lean

| Entry point | Verified statement |
| --- | --- |
| `prime_supply_square`, `choose_primes` | Sufficient ordinary primes within an explicit quadratic range. |
| `bounded_multiplier`, `make_bundle` | Bounded CRT multipliers avoiding all source primes; positive individual multiplicities. |
| `Bundle.lift`, `exactOne_iff_source` | Every feasible packing decodes to a source subset, including packings that split bundles. |
| `fitsTwo_iff_source`, `standard_denominators`, `three_class_packing` | Individually indexed unit-fraction items of total size two, denominators at least two, exact two-bin equivalence, and a universal three-bin witness for the constructed family. |
| `sparse_matrix_to_two_bins` | Constructs the full family from balanced sparse matrices and proves explicit numerical bounds for both tag denominators and coarse multiplicities. |
| `solution_from_sign_rows` | Connects the matrix and physical packing theorems to sign equations with bounded incidences, through paired columns and a connected equality path. |
| `strict_ratio_separates_two_three`, `additive_one_ratio` | Integer objective gap and ratio calculations. |

The manuscript derives the bounded sign equations from One-in-Three SAT and proves the polynomial running-time and NP membership claims using Schaefer’s source theorem. The 3/2 approximation argument combines the two-versus-three gap with the cited Any Fit Decreasing guarantee. Lean checks the arithmetic reduction and the numerical ratio inequalities. [AUDIT.txt](AUDIT.txt) records the verification run.

## License

[Creative Commons Attribution 4.0 International](LICENSE).
