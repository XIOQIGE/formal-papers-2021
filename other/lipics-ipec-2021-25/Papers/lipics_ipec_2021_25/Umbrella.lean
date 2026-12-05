module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_ipec_2021_25.OBDD
public import Papers.lipics_ipec_2021_25.Width
public import Papers.lipics_ipec_2021_25.Bounds
public import Papers.lipics_ipec_2021_25.Separations
public import Papers.lipics_ipec_2021_25.RectGrid
public import Papers.lipics_ipec_2021_25.Tightness

/-!
# Classification of OBDD Size for Monotone 2-CNFs

This module is the umbrella entry point for the Lean 4 formalization of Igor Razgon,
*Classification of OBDD Size for Monotone 2-CNFs* (LIPIcs IPEC 2021,
DOI `10.4230/LIPIcs.IPEC.2021.25`).

## Structure of the formalization

* `Papers.«lipics-ipec-2021-25».OBDD`: Ordered Binary Decision Diagrams built over
  `Cslib.BranchingPrograms.BranchingProgram`, Wegener's characterization via satisfiable residual
  Boolean functions (Definition 2 and Proposition 3), and the essential-variable lower bound.
* `Papers.«lipics-ipec-2021-25».Width`: monotone 2-CNFs `φ(G)` (linked to `Cslib.Logic.PL.CNF`),
  independent-set traces `TRACES_G(U)` (Definition 4), the bijection `|BF_φ(U)| = |TRACES_G(U)|`
  (Lemma 6), induced `(U, V \ U)`-matchings (Definition 7), upper and cut subgraphs
  (Definitions 8 and 23), and the width parameters `lsimw(G) ≤ lu(G) ≤ lmimw(G)`
  (Definitions 9 and 23).
* `Papers.«lipics-ipec-2021-25».Bounds`: individual-trace reduction (Claims 12–13), the trace
  upper bound `|TRACES_G(U)| ≤ |V|^(r + 1)` (Theorem 11), and the quasipolynomial OBDD bounds
  `2^lu(G) ≤ obddSize (φ(G)) ≤ |V|^(4 * lu(G))` (Theorem 14).
* `Papers.«lipics-ipec-2021-25».Separations`: separation of `lu(G)` from `lmimw(G)` via `H_r`
  (Theorem 24) and from `lsimw(G)` via `X_r` (Definition 25, Lemmas 26–27, Claims 28–29,
  Theorem 30).
* `Papers.«lipics-ipec-2021-25».RectGrid`: rectangular and square grid families `G_{p, c}`,
  `G_{2r, 2r}` proving tightness of the `2^lu(G)` lower bound and the fixed-`r` linear growth
  counterexample.
* `Papers.«lipics-ipec-2021-25».Tightness`: `p, q, r`-grids of skewed graphs (Definitions 15–18),
  horizontal-subgraph trace lower bounds (Lemma 19), the `n^(r/2)` OBDD lower bound (Lemma 20),
  `r ≤ lu(G) ≤ r + 2` (Lemma 21), and tightness of both bounds (Theorem 22).
-/

public section

namespace Papers.lipics_ipec_2021_25

/-- Concrete non-vacuity witness on `C_4` (Examples 1 & 5, `cliquePathGrid 2`):
`lu(C_4) = 1` and `2 ≤ obddSize (φ(C_4)) ≤ 4^4`. -/
theorem example_c4_witness :
    luMimWidth (cliquePathGrid 2) = 1 ∧
    2 ≤ obddSize (monotoneTwoCNFFn (cliquePathGrid 2)) ∧
    obddSize (monotoneTwoCNFFn (cliquePathGrid 2)) ≤ 4 ^ 4 := by
  have hlu := luMimWidth_cliquePathGrid_eq_one 2 (by omega)
  have hbounds := obddSize_bounds_of_luMimWidth (cliquePathGrid 2)
  rw [hlu] at hbounds
  refine ⟨hlu, by simpa using hbounds.1, ?_⟩
  simpa [Fintype.card_prod] using hbounds.2

end Papers.lipics_ipec_2021_25
