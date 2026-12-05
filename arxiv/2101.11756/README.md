# A Note on Tight Projective 2-Designs

Lean 4 formalization of **Joseph W. Iverson, Emily J. King, and Dustin G. Mixon**, *A note on tight projective 2-designs*, `arXiv:2101.11756v1` (2021), inside `namespace Papers.arxiv_2101_11756`.

## Formalization Notes

Source: Joseph W. Iverson, Emily J. King, and Dustin G. Mixon, *A note on tight projective 2-designs*, `arXiv:2101.11756v1` (`main.tex`).

### 1. Projective Distinctness in Proposition 2 (``, `main.tex` lines 85–100)

- **Source statement**: In Section 1 (`main.tex`, lines 85–90), a family $X = \{x_k\}_{k \in [n]}$ in the unit sphere $S(\mathbb{C}^d)$ is called *equiangular* if
  $$|\{|\langle x_k, x_\ell \rangle|^2 : k, \ell \in [n],\, k \neq \ell\}| = 1,$$
  and Proposition 2(b) (``, lines 97–99, cited as a special case of Proposition 1.1 of Bannai and Hoggar, *Proc. Japan Acad. Ser. A* 61 (1985), 78–82) states that if $X$ is equiangular, then $n \le d^2$, with equality precisely when $X$ is a projective $2$-design.
- **Discrepancy on unit-vector tuples**: Proposition 1.1 of Bannai–Hoggar (1985) is formulated for subsets of complex projective space $\mathbb{P}(\mathbb{C}^d)$, where distinct elements represent distinct projective lines and therefore satisfy $|\langle x_k, x_\ell \rangle|^2 < 1$. When lifted directly to tuples or subsets of unit vectors in $S(\mathbb{C}^d)$ without excluding collinear phase multiples ($|\langle x_k, x_\ell \rangle|^2 = 1$), any $n > d^2$ pairwise distinct unit scalar multiples of a single unit vector — for example, $x_k = (e^{2\pi i k / 5}, 0) \in S(\mathbb{C}^2)$ for $k \in \{0, 1, 2, 3, 4\}$, where $d = 2$ and $n = 5 > 4 = d^2$ — have off-diagonal squared-overlap set $\{1\}$ of cardinality $1$ while exceeding $d^2$. (By contrast, in Section 3, Gerzon's bound `` at `main.tex` line 450 explicitly includes the non-collinearity hypothesis $a^2 \neq b$.)
- **Counterexample & formalized resolution**:
  - `Papers.arxiv_2101_11756.counterexample_collinear_unit_vectors_gt_d_sq` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) exhibits five pairwise distinct unit vectors in $S(\mathbb{C}^2)$ whose off-diagonal squared-overlap set has cardinality $1$ while $5 > 2^2$.
  - `Papers.arxiv_2101_11756.prop_d_sq_threshold_projective` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) proves Proposition 2 directly for finite nonempty subsets of `Projectivization ℂ (CSpace d)`.
  - `Papers.arxiv_2101_11756.prop_d_sq_threshold` (`Papers/arxiv_2101_11756/ComplexChoiThreshold.lean`) proves Proposition 2 for unit-vector families in $S(\mathbb{C}^d)$ using `IsComplexEquiangularVectors` (requiring distinct projective lines $|\langle x_k, x_\ell \rangle|^2 = c < 1$ for $k \neq \ell$, linked to the angle-set cardinality condition by `isComplexEquiangularVectors_iff_ncard_angleSet_eq_one`).

## Source & Attribution

- **Title**: *A note on tight projective 2-designs*
- **Author(s)**: Joseph W. Iverson, Emily J. King, Dustin G. Mixon
- **Copyright**: Copyright © 2021 Joseph W. Iverson, Emily J. King, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11756 (`arXiv:2101.11756v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open-conjecture hypotheses**:
  - In Section 2, the equivalence between $\mathrm{ebr}(\mathfrak{Z}_d) = d^2$ and Zauner's conjecture in dimension $d$ (`ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`) is stated against the canonical predicate `Projectivization.ZaunerConjectureFor` without assuming the conjecture.
  - In Section 3.2, the remark (`main.tex`, line 922) that infinitely many dimensions satisfy the arithmetic hypotheses of the Singer–Gabor $(2, 1, 2d)$-ETF construction is formalized conditionally with an explicit `(hLPW : Nat.LenstraPomeranceWagstaffConjecture)` hypothesis (`infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`).
- **Cited background remarks not stated as paper theorems**: In Section 4 (`main.tex`, line 1180), the authors briefly mention in passing that Cohn–Kumar–Minton (2016) established a $15$-point tight projective $2$-design in $\mathbb{HP}^2$ ($d = 3$) via a computer-assisted Newton–Kantorovich argument; our formalization proves the general correspondence (`thm_cousin_object` and `cor_tight_quat_two_design_fusion_frame` for all $d$) together with the paper's explicit $d = 2$ regular simplex realization of $6$ subspaces of dimension $3$ in $\mathbb{R}^{10}$ (`quatSimplexTwo_equiIsoclinic_tightFusionFrame`).

## Module Map & Main Results

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_11756/ComplexDefs.lean` | Sections 1–2 | `homComplexSubspace`, `symProjComplex`, `IsComplexProjectiveTDesign`, `IsWeightedComplexProjectiveTDesign`, `IsComplexEquiangularVectors`, `IsTightComplexProjectiveTwoDesign`, `IsEntanglementBreakingDecomp`, `ebr`, `choiMatrix` (bridged to `CStarMatrix.choiMatrix`), `transposeOp`, `depolarizingZ` |
| `Papers/arxiv_2101_11756/ComplexSphereDesign.lean` | Section 1 | `integral_complexSphere_homMonomial`, `finrank_symTensorSubspace`, `prop_proj2design` (``), `isWeightedComplexProjectiveTDesign_iff_potential`, `IsComplexProjectiveTDesign.of_succ` |
| `Papers/arxiv_2101_11756/ComplexChoiThreshold.lean` | Sections 1–2 | `weightedTwoDesign_bound_and_tight` (Scott's $d^2$ bound), `prop_d_sq_threshold` & `prop_d_sq_threshold_projective` (``), `tightTwoDesign_symSquare_etf`, `lem_ebr_of_T_comp` (``), `lem_decomp_vs_choi` (``), `lem_choi_of_T_comp_depolarizingZ` (``) |
| `Papers/arxiv_2101_11756/ComplexEbrTheorem.lean` | Section 2 | `weightedTwoDesign_of_flat_fourth_moment`, `weightedTwoDesign_of_sidon_pairing`, `isEntanglementBreaking_depolarizingZ`, `thm_weighted2design_to_ebr` & `sInf_weightedTwoDesign_eq_ebr` (``) |
| `Papers/arxiv_2101_11756/ComplexEbrDesigns.lean` | Section 2 | `cor_ebrZ_upper_bounds` (`(a)`–`(d)`), `prop_ebrZ` (``), `ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`, `cor_weighted2design_caratheodory` ($\binom{d+1}{2}^2$ Carathéodory bound) |
| `Papers/arxiv_2101_11756/FiniteFieldFrames.lean` | Section 3 | `ffInner`, `IsFFNondegenerate`, `ffOrthProj`, `IsFFTightFrame`, `IsFFNTF`, `IsFFETF`, `prop_vanishing_frame_bound_redundancy`, `prop_parameter_relations`, `prop_gerzon` (``) |
| `Papers/arxiv_2101_11756/FiniteFieldDesigns.lean` | Section 3.1 | `lem_symmetric_tensors_nondegenerate`, `IsFFProjectiveTwoDesign`, `lem_decomposition_of_A`, `thm_finite_field_bound` (``), `lem_ebr_esque_move_ff` & `lem_ebr_esque_move_complex` (``), `thm_characterization_of_tight_designs` (``) |
| `Papers/arxiv_2101_11756/FiniteFieldSinger.lean` | Section 3.2 | `tight_design_of_ternary_zero_etf`, `thm_gerzon_eq_finite_field` & `thm_gerzon_eq_galoisField` (``), `cor_singer_gabor_projective_two_design_of_three_lt`, `infinite_gerzon_eq_triples_of_lenstraPomeranceWagstaff`, witnesses for $d \in \{13, 57, 73\}$ |
| `Papers/arxiv_2101_11756/QuaternionicHilbert.lean` | Section 4 | `lem_quatMatrix_realHilbert`, `lem_quat_re_trace_mul_comm`, `IsDivAlgProjectiveTwoDesign`, `IsQuatProjectiveTwoDesign`, `IsQuatProjectiveTwoDesign.card_ge`, `IsEquiIsoclinic`, `IsTightFusionFrame` |
| `Papers/arxiv_2101_11756/QuaternionicFusion.lean` | Section 4 | `lem_quat_hermitian_ortho_antiHermitian`, `quatAntiHermitianSubspace_eq_orthogonal`, `finrank_quatHermitianSubspace`, `finrank_quatAntiHermitianSubspace`, `quatPureSubspace`, `thm_cousin_object` (``), `cor_tight_quat_two_design_fusion_frame`, `quatSimplexTwo_equiIsoclinic_tightFusionFrame` |
