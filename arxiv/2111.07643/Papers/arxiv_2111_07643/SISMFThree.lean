module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.SISSquareLattice

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIS Third-Order Mean-Field Model (MF3) on Triangle-Free Networks and Square Lattices

Formalization of Appendix `\ref{sec:MF3}` (`article2col.tex`, lines 2493–2635) of Bert Wuyts and
Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated
procedure"* (`arXiv:2111.07643`), covering:

1. **Triangle-free order-3 block hierarchy (`sisTFOrder3Hierarchy`)**: truncating all triangle
   motifs (`[K₃]`, `[paw]`, `[diamond]`, `[K₄]`) on `G.CliqueFree 3` graphs yields the `8`-row
   unclosed system with dimensions `(1, 2, 5, 11)` (`hasDerivAt_sisTFOrder3Hierarchy`).
2. **All 7 conservation laws (lines 2520–2528)**: deterministic (`motifCount`) and expected
   (`expectedMotifCount`) conservation equations for `[I]+[S]=N`, `[IS]+[SS]=κ[S]`,
   `[II]+[IS]=κ[I]`, `[SSI]+[SSS]=(κ-1)[SS]`, `[SII]+[SIS]=(κ-1)[IS]`, `[ISI]+[SSI]=(κ-1)[IS]`,
   and `[III]+[SII]=(κ-1)[II]` on `κ`-regular triangle-free graphs.
3. **Elimination (`sisTFMF3Elimination`, `\eqref{eq:sqlatopen}`, lines 2531–2616)**: eliminating
   `[II]`, `[SIS]`, `[SSI]`, `[SII]` leaves `[I], [IS], [ISI], [III]`; specializing to `κ = 4`
   yields `\eqref{eq:sqlatopen}`, and dividing by exact `torusGrid L` (`5 ≤ L`) subgraph counts
   `L², 4L², 12L², 24L², 8L², 28L²` recovers the exact normalized ODE with coefficients
   `4, -6, 14/3, 4/3, -2, 2`.
4. **All 5 MF3 closures (`\eqref{eq:sis:clos:SSSItre}`, lines 2617–2634)**: `2`-chordality of `P₄`,
   exact `d = 2` Markov + spatial-homogeneity factorization on `P₄` (`ISSI`, `IISI`), `d = 1`
   factorization on `K_{1,3}` (`ISIItre`), vanishing `consistencyExponent` for non-maximal
   2-cliques on `C₄` (`SSIIsqo`, `SIIIsqo`), normalized conservation laws (`sis_expNormCons_*`),
   closed MF3 vector field `sisMF3ClosedRHS` (with trivial fixed point `0`), and the closed
   normalized MF3 ODE on `torusGrid L`.

## Main declarations

* `Papers.arxiv_2111_07643.sisTFOrder3Dim`, `sisTFOrder3Motifs`, `sisTFOrder4Motifs`,
  `sisTFOrder3Hierarchy`, `hasDerivAt_sisTFOrder3Hierarchy`
* `Papers.arxiv_2111_07643.sis_cons_node`, `sis_cons_edge_S`, `sis_cons_edge_I`,
  `sis_cons_triple_SS`, `sis_cons_triple_IS_SII`, `sis_cons_triple_IS_ISI`, `sis_cons_triple_II`
* `Papers.arxiv_2111_07643.sisTFMF3Elimination`, `sisTFMF3_eliminated_ode`,
  `sisTFMF3_squareLattice_unnorm_ode`, `sisTFMF3_squareLattice_norm_ode`
* `Papers.arxiv_2111_07643.isDistChordal_two_pathGraph_four`,
  `path4_consistencyExponent_eq_zero`, `path4_normMotif_closure`,
  `sisMF3_ISSI_closure_of_markov`, `sisMF3_IISI_closure_of_markov`,
  `sisMF3_ISIItre_closure_of_markov`, `sis_expNormCons_node`, `sis_expNormCons_edge_S`,
  `sis_expNormCons_edge_I`, `sis_expNormCons_triple_SSI`, `sis_expNormCons_triple_SII`,
  `cycle4_adHoc_consistencyExponent_eq_zero`, `sisMF3Closures`, `sisMF3ClosedRHS`,
  `sisMF3ClosedRHS_zero`, `sisMF3Closures_iid_half`, `sisMF3_squareLattice_closed_ode`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Appendix `\ref{sec:MF3}` (lines 2493–2635): all declarations in this module.

## Formalization Notes

None in Appendix `\ref{sec:MF3}`.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Matrix ProbabilityTheory SimpleGraph

/-! ### 1. Triangle-Free Order-3 Block Hierarchy (Lines 2494–2515) -/

section TriangleFreeHierarchy

/-- Block dimensions `(1, 2, 5, 11)` for the triangle-free SIS hierarchy (`\ref{sec:MF3}`). -/
def sisTFOrder3Dim : Fin 4 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 11

theorem sisTFOrder3Dim_def : sisTFOrder3Dim = ![1, 2, 5, 11] := by
  ext i; fin_cases i <;> rfl

/-- The `5` triangle-free dynamically active order-3 SIS motifs
`([SIS], [SSI], [SII], [ISI], [III])`. -/
def sisTFOrder3Motifs : Fin 5 → Motif 3 2
  | 0 => chainThreeMotif 0 1 0
  | 1 => chainThreeMotif 0 0 1
  | 2 => chainThreeMotif 0 1 1
  | 3 => chainThreeMotif 1 0 1
  | 4 => chainThreeMotif 1 1 1

theorem sisTFOrder3Motifs_def : sisTFOrder3Motifs =
    ![chainThreeMotif 0 1 0, chainThreeMotif 0 0 1, chainThreeMotif 0 1 1,
      chainThreeMotif 1 0 1, chainThreeMotif 1 1 1] := by
  ext i <;> fin_cases i <;> rfl

/-- Index selection into `sisOrder4Motifs` (`Fin 28`) extracting the `11` triangle-free order-4
motifs (`line 2502`). -/
def sisTFOrder4Idx : Fin 11 → Fin 28 := ![0, 1, 2, 5, 6, 9, 10, 11, 15, 16, 19]

theorem sisTFOrder4Idx_def :
    sisTFOrder4Idx = ![0, 1, 2, 5, 6, 9, 10, 11, 15, 16, 19] := rfl

/-- The `11` triangle-free order-4 SIS motifs indexing the columns of `\ref{sec:MF3}` (`line 2502`):
`SSSI, SSSItre, SSSIsqo, SISI, SISIsqo, ISSI, SSIItre, SSIIsqo, IISI, SIIIsqo, ISIItre`. -/
def sisTFOrder4Motifs : Fin 11 → Motif 4 2
  | 0  => path4Motif 0 0 0 1
  | 1  => starThreeMotif 0 0 0 1
  | 2  => cycle4Motif 0 0 0 1
  | 3  => path4Motif 0 1 0 1
  | 4  => cycle4Motif 0 1 0 1
  | 5  => path4Motif 1 0 0 1
  | 6  => starThreeMotif 0 0 1 1
  | 7  => cycle4Motif 0 0 1 1
  | 8  => path4Motif 1 0 1 1
  | 9  => cycle4Motif 0 1 1 1
  | 10 => starThreeMotif 1 0 1 1

theorem sisTFOrder4Motifs_def : sisTFOrder4Motifs =
    ![path4Motif 0 0 0 1, starThreeMotif 0 0 0 1, cycle4Motif 0 0 0 1,
      path4Motif 0 1 0 1, cycle4Motif 0 1 0 1, path4Motif 1 0 0 1,
      starThreeMotif 0 0 1 1, cycle4Motif 0 0 1 1, path4Motif 1 0 1 1,
      cycle4Motif 0 1 1 1, starThreeMotif 1 0 1 1] := by
  ext i <;> fin_cases i <;> rfl

/-- `sisTFOrder4Motifs j` agrees with `sisOrder4Motifs (sisTFOrder4Idx j)` for all `j : Fin 11`.
-/
theorem sisTFOrder4Motifs_eq_sisOrder4Motifs (j : Fin 11) :
    sisTFOrder4Motifs j = sisOrder4Motifs (sisTFOrder4Idx j) := by
  fin_cases j <;> rfl

/-- Order-3–to–order-4 coupling matrix (`5 × 11`, lines 2507–2511) on triangle-free networks. -/
def sisTFOrder3Q34 (β : ℝ) : Matrix (Fin 5) (Fin 11) ℝ :=
  ![![0,  β, 0, -2*β, -2*β,    0,  0,    0,    0,    0,  0],
    ![β,  0, β,    0,    0,   -β, -β,   -β,    0,    0,  0],
    ![0,  0, 0,    β,    β,    0,  β,    0,   -β,   -β,  0],
    ![0,  0, 0,    0,    0,  2*β,  0,  2*β,    0,    0, -β],
    ![0,  0, 0,    0,    0,    0,  0,    0,  2*β,  2*β,  β]]

theorem sisTFOrder3Q34_def (β : ℝ) : sisTFOrder3Q34 β =
    ![![0,  β, 0, -2*β, -2*β,    0,  0,    0,    0,    0,  0],
      ![β,  0, β,    0,    0,   -β, -β,   -β,    0,    0,  0],
      ![0,  0, 0,    β,    β,    0,  β,    0,   -β,   -β,  0],
      ![0,  0, 0,    0,    0,  2*β,  0,  2*β,    0,    0, -β],
      ![0,  0, 0,    0,    0,    0,  0,    0,  2*β,  2*β,  β]] := rfl

/-- Triangle-free order-3 SIS `BlockHierarchy 3` (`lines 2502–2513`). -/
def sisTFOrder3Hierarchy (β γ : ℝ) : BlockHierarchy 3 where
  dim := sisTFOrder3Dim
  Qdiag
    | 0 => ![![-γ]]
    | 1 => ![![-β - γ, γ], ![2 * β, -2 * γ]]
    | 2 => ![![-2*β - γ, 0, 2*γ, 0, 0],
             ![0, -β - γ, γ, γ, 0],
             ![β, β, -β - 2*γ, 0, γ],
             ![0, 0, 0, -2*β - 2*γ, γ],
             ![0, 0, 2*β, 2*β, -3*γ]]
  Qupper
    | 0 => ![![β, 0]]
    | 1 => ![![0, β, 0, -β, 0], ![0, 0, 0, 2 * β, 0]]
    | 2 => sisTFOrder3Q34 β

theorem sisTFOrder3Hierarchy_Qdiag_0 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qdiag 0 = ![![-γ]] := rfl
theorem sisTFOrder3Hierarchy_Qdiag_1 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qdiag 1 = ![![-β - γ, γ], ![2 * β, -2 * γ]] := rfl
theorem sisTFOrder3Hierarchy_Qdiag_2 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qdiag 2 =
      ![![-2*β - γ, 0, 2*γ, 0, 0],
        ![0, -β - γ, γ, γ, 0],
        ![β, β, -β - 2*γ, 0, γ],
        ![0, 0, 0, -2*β - 2*γ, γ],
        ![0, 0, 2*β, 2*β, -3*γ]] := rfl
theorem sisTFOrder3Hierarchy_Qupper_0 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qupper 0 = ![![β, 0]] := rfl
theorem sisTFOrder3Hierarchy_Qupper_1 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qupper 1 = ![![0, β, 0, -β, 0], ![0, 0, 0, 2 * β, 0]] := rfl
theorem sisTFOrder3Hierarchy_Qupper_2 (β γ : ℝ) :
    (sisTFOrder3Hierarchy β γ).Qupper 2 = sisTFOrder3Q34 β := rfl

/-- Dependent block vector of expected triangle-free SIS motif counts up to order 4. -/
noncomputable def sisTFOrder3BlockVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : ∀ m : Fin 4, Fin (sisTFOrder3Dim m) → ℝ
  | 0 => fun _ ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1)
  | 1 => ![expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
           expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)]
  | 2 => fun i ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisTFOrder3Motifs i)
  | 3 => fun j ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisTFOrder4Motifs j)

theorem sisTFOrder3BlockVec_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3BlockVec G β γ P₀ t 0 =
      fun _ ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) := rfl
theorem sisTFOrder3BlockVec_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3BlockVec G β γ P₀ t 1 =
      ![expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)] := rfl
theorem sisTFOrder3BlockVec_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3BlockVec G β γ P₀ t 2 =
      fun i ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisTFOrder3Motifs i) := rfl
theorem sisTFOrder3BlockVec_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3BlockVec G β γ P₀ t 3 =
      fun j ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisTFOrder4Motifs j) := rfl

section TriangleZeroHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)

private lemma exp_tri_zero (htf : G.CliqueFree 3) (a b c : Fin 2) :
    expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif a b c) = 0 :=
  expectedMotifCount_eq_zero_of_hasTriangle G htf _ P₀ t _
    (by simpa [triangleMotif_a] using triangle_hasTriangle)

private lemma exp_paw_zero (htf : G.CliqueFree 3) (a b c d : Fin 2) :
    expectedMotifCount G (sisRates β γ) P₀ t (pawMotif a b c d) = 0 :=
  expectedMotifCount_eq_zero_of_hasTriangle G htf _ P₀ t _
    (by simpa [pawMotif_a] using pawGraph_hasTriangle)

private lemma exp_diamond_zero (htf : G.CliqueFree 3) (a b c d : Fin 2) :
    expectedMotifCount G (sisRates β γ) P₀ t (diamondMotif a b c d) = 0 :=
  expectedMotifCount_eq_zero_of_hasTriangle G htf _ P₀ t _
    (by simpa [diamondMotif_a] using clockwiseDiamondGraph_hasTriangle)

private lemma exp_complete4_zero (htf : G.CliqueFree 3) (a b c d : Fin 2) :
    expectedMotifCount G (sisRates β γ) P₀ t (complete4Motif a b c d) = 0 :=
  expectedMotifCount_eq_zero_of_hasTriangle G htf _ P₀ t _
    (by simpa [complete4Motif_a] using complete4_hasTriangle)

end TriangleZeroHelpers

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    (∑ j : Fin 11, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  ring

private lemma sisTFOrder3_q0_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 1) :
    ((sisTFOrder3Hierarchy β γ).Qdiag 0 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 0 +
        (sisTFOrder3Hierarchy β γ).Qupper 0 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 1) i =
      (∑ j : Fin 1, (sisTFOrder3Hierarchy β γ).Qdiag 0 i j *
        sisTFOrder3BlockVec G β γ P₀ t₀ 0 j) +
      ∑ k : Fin 2, (sisTFOrder3Hierarchy β γ).Qupper 0 i k *
        sisTFOrder3BlockVec G β γ P₀ t₀ 1 k := rfl

private lemma sisTFOrder3_q1_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 2) :
    ((sisTFOrder3Hierarchy β γ).Qdiag 1 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 1 +
        (sisTFOrder3Hierarchy β γ).Qupper 1 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 2) i =
      (∑ j : Fin 2, (sisTFOrder3Hierarchy β γ).Qdiag 1 i j *
        sisTFOrder3BlockVec G β γ P₀ t₀ 1 j) +
      ∑ k : Fin 5, (sisTFOrder3Hierarchy β γ).Qupper 1 i k *
        sisTFOrder3BlockVec G β γ P₀ t₀ 2 k := rfl

private lemma sisTFOrder3_q2_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 5) :
    ((sisTFOrder3Hierarchy β γ).Qdiag 2 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 2 +
        (sisTFOrder3Hierarchy β γ).Qupper 2 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 3) i =
      (∑ j : Fin 5, (sisTFOrder3Hierarchy β γ).Qdiag 2 i j *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (sisTFOrder3Motifs j)) +
      ∑ k : Fin 11, sisTFOrder3Q34 β i k *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (sisTFOrder4Motifs k) := rfl

private lemma sisTFOrder3_block0_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 1) :
    HasDerivAt (fun t ↦ sisTFOrder3BlockVec G β γ P₀ t 0 i)
      (((sisTFOrder3Hierarchy β γ).Qdiag 0 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 0 +
        (sisTFOrder3Hierarchy β γ).Qupper 0 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 1) i) t₀ := by
  fin_cases i
  refine (hasDerivAt_sis_I G β γ P₀ t₀).congr_deriv ?_
  dsimp only
  rw [sisTFOrder3_q0_row, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [sisTFOrder3Hierarchy, sisTFOrder3BlockVec]

private lemma sisTFOrder3_block1_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) (i : Fin 2) :
    HasDerivAt (fun t ↦ sisTFOrder3BlockVec G β γ P₀ t 1 i)
      (((sisTFOrder3Hierarchy β γ).Qdiag 1 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 1 +
        (sisTFOrder3Hierarchy β γ).Qupper 1 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 2) i) t₀ := by
  fin_cases i <;>
    [refine (hasDerivAt_sis_IS G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_II G β γ P₀ t₀).congr_deriv ?_] <;>
    (dsimp only; rw [sisTFOrder3_q1_row, Fin.sum_univ_two, Fin.sum_univ_five];
     simp [sisTFOrder3Hierarchy, sisTFOrder3BlockVec, sisTFOrder3Motifs,
       exp_tri_zero G β γ P₀ t₀ htf];
     ring)

private lemma sisTFOrder3_block2_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) (i : Fin 5) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisTFOrder3Motifs i))
      (((sisTFOrder3Hierarchy β γ).Qdiag 2 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 2 +
        (sisTFOrder3Hierarchy β γ).Qupper 2 *ᵥ sisTFOrder3BlockVec G β γ P₀ t₀ 3) i) t₀ := by
  fin_cases i <;>
    [refine (hasDerivAt_sis_SIS G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SSI G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SII G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_ISI G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_III G β γ P₀ t₀).congr_deriv ?_] <;>
    (dsimp only; rw [sisTFOrder3_q2_row, Fin.sum_univ_five, sum_fin11];
     simp [sisTFOrder3Hierarchy, sisTFOrder3Q34, sisTFOrder3Motifs, sisTFOrder4Motifs,
       exp_paw_zero G β γ P₀ t₀ htf, exp_diamond_zero G β γ P₀ t₀ htf];
     ring)

/-- **Verification of the triangle-free order-3 hierarchy ODE (lines 2494–2515)**:
on any triangle-free graph `G.CliqueFree 3`, the exact master-equation ODEs up to order 3 satisfy
`hasDerivAt_blockHierarchy (sisTFOrder3Hierarchy β γ)`. -/
theorem hasDerivAt_sisTFOrder3Hierarchy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    let h := sisTFOrder3Hierarchy β γ
    let v := sisTFOrder3BlockVec G β γ P₀
    ∀ p : Σ m : Fin 3, Fin (h.dim m.castSucc),
      HasDerivAt (fun t ↦ v t p.1.castSucc p.2)
        ((h.fullMatrix *ᵥ Sum.elim (fun q ↦ v t₀ q.1.castSucc q.2) (v t₀ (Fin.last 3))) p) t₀ := by
  dsimp only
  refine hasDerivAt_blockHierarchy _ _ t₀ fun m i ↦ ?_
  fin_cases m
  · exact sisTFOrder3_block0_deriv G β γ P₀ t₀ i
  · exact sisTFOrder3_block1_deriv G htf β γ P₀ t₀ i
  · exact sisTFOrder3_block2_deriv G htf β γ P₀ t₀ i

end TriangleFreeHierarchy

/-! ### 2. All Seven Conservation Relations on Regular Triangle-Free Graphs (Lines 2520–2528) -/

section SevenConservationLaws

section Deterministic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (X : V → Fin 2)

/-- **Conservation law 1 (`line 2521`)**: `[I] + [S] = |V|`. -/
theorem sis_cons_node :
    motifCount G X (nodeMotif 1) + motifCount G X (nodeMotif 0) = Fintype.card V := by
  have hs := sum_motifCount_eq_unlabeledCount G X (⊤ : SimpleGraph (Fin 1))
  rw [unlabeledCount_complete_one] at hs
  let eq1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl⟩
  rw [← eq1.sum_comp, Fin.sum_univ_two] at hs
  have e0 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 0⟩ : Motif 1 2) = nodeMotif 0 := by
    ext p q <;> [rfl; exact Subsingleton.elim p 0 ▸ rfl]
  have e1 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 1⟩ : Motif 1 2) = nodeMotif 1 := by
    ext p q <;> [rfl; exact Subsingleton.elim p 0 ▸ rfl]
  rw [e0, e1] at hs; omega

variable [DecidableRel G.Adj]

/-- **Conservation law 2 (`line 2522`)**: `[IS] + [SS] = κ [S]` on `κ`-regular graphs. -/
theorem sis_cons_edge_S (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    motifCount G X (edgeMotif 1 0) + motifCount G X (edgeMotif 0 0) =
      κ * motifCount G X (nodeMotif 0) := by
  classical
  have hs := (sum_motifCount_edge_stub_regular G X κ hreg (edgeMotif 0 0) rfl 0).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (edgeMotif (0 : Fin 2) 0).replaceLabel 0 0 = edgeMotif 0 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (edgeMotif (0 : Fin 2) 0).replaceLabel 0 1 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d0 : (edgeMotif (0 : Fin 2) 0).deleteNode 0 = nodeMotif 0 := by
    ext p q <;> [simp [Subsingleton.elim p q]; exact Subsingleton.elim p 0 ▸ rfl]
  rw [r0, r1, d0] at hs; omega

/-- **Conservation law 3 (`line 2523`)**: `[II] + [IS] = κ [I]` on `κ`-regular graphs. -/
theorem sis_cons_edge_I (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    motifCount G X (edgeMotif 1 1) + motifCount G X (edgeMotif 1 0) =
      κ * motifCount G X (nodeMotif 1) := by
  classical
  have hs := (sum_motifCount_edge_stub_regular G X κ hreg (edgeMotif 1 0) rfl 1).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (edgeMotif (1 : Fin 2) 0).replaceLabel 1 0 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (edgeMotif (1 : Fin 2) 0).replaceLabel 1 1 = edgeMotif 1 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d1 : (edgeMotif (1 : Fin 2) 0).deleteNode 1 = nodeMotif 1 := by
    ext p q <;> [simp [Subsingleton.elim p q]; exact Subsingleton.elim p 0 ▸ rfl]
  rw [r0, r1, d1] at hs; omega

/-- **Conservation law 4 (`line 2524`)**: `[SSI] + [SSS] = (κ - 1) [SS]`. -/
theorem sis_cons_triple_SS (κ : ℕ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    motifCount G X (chainThreeMotif 0 0 1) + motifCount G X (chainThreeMotif 0 0 0) =
      (κ - 1) * motifCount G X (edgeMotif 0 0) := by
  classical
  have hs := (sum_motifCount_path3_stub_regular_triangleFree G X κ hreg htf
    (chainThreeMotif 0 0 0) rfl).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (chainThreeMotif (0 : Fin 2) 0 0).replaceLabel 2 0 = chainThreeMotif 0 0 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (chainThreeMotif (0 : Fin 2) 0 0).replaceLabel 2 1 = chainThreeMotif 0 0 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d2 : (chainThreeMotif (0 : Fin 2) 0 0).deleteNode 2 = edgeMotif 0 0 := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, chainThreeMotif_a, edgeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> rfl
  rw [r0, r1, d2] at hs; omega

/-- **Conservation law 5 (`line 2525`)**: `[SII] + [SIS] = (κ - 1) [IS]`. -/
theorem sis_cons_triple_IS_SII (κ : ℕ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    motifCount G X (chainThreeMotif 0 1 1) + motifCount G X (chainThreeMotif 0 1 0) =
      (κ - 1) * motifCount G X (edgeMotif 1 0) := by
  classical
  have hs := (sum_motifCount_path3_stub_regular_triangleFree G X κ hreg htf
    (chainThreeMotif 0 1 0) rfl).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (chainThreeMotif (0 : Fin 2) 1 0).replaceLabel 2 0 = chainThreeMotif 0 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (chainThreeMotif (0 : Fin 2) 1 0).replaceLabel 2 1 = chainThreeMotif 0 1 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d2 : (chainThreeMotif (0 : Fin 2) 1 0).deleteNode 2 = edgeMotif 0 1 := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, chainThreeMotif_a, edgeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> rfl
  rw [r0, r1, d2, motifCount_congr G X (edgeMotif_swap_iso 0 1)] at hs; omega

/-- **Conservation law 6 (`line 2526`)**: `[ISI] + [SSI] = (κ - 1) [IS]`. -/
theorem sis_cons_triple_IS_ISI (κ : ℕ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    motifCount G X (chainThreeMotif 1 0 1) + motifCount G X (chainThreeMotif 0 0 1) =
      (κ - 1) * motifCount G X (edgeMotif 1 0) := by
  classical
  have hs := (sum_motifCount_path3_stub_regular_triangleFree G X κ hreg htf
    (chainThreeMotif 1 0 0) rfl).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (chainThreeMotif (1 : Fin 2) 0 0).replaceLabel 2 0 = chainThreeMotif 1 0 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (chainThreeMotif (1 : Fin 2) 0 0).replaceLabel 2 1 = chainThreeMotif 1 0 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d2 : (chainThreeMotif (1 : Fin 2) 0 0).deleteNode 2 = edgeMotif 1 0 := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, chainThreeMotif_a, edgeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> rfl
  rw [r0, r1, d2, motifCount_congr G X (chainThreeMotif_rev_iso 1 0 0)] at hs; omega

/-- **Conservation law 7 (`line 2527`)**: `[III] + [SII] = (κ - 1) [II]`. -/
theorem sis_cons_triple_II (κ : ℕ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    motifCount G X (chainThreeMotif 1 1 1) + motifCount G X (chainThreeMotif 0 1 1) =
      (κ - 1) * motifCount G X (edgeMotif 1 1) := by
  classical
  have hs := (sum_motifCount_path3_stub_regular_triangleFree G X κ hreg htf
    (chainThreeMotif 1 1 0) rfl).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (chainThreeMotif (1 : Fin 2) 1 0).replaceLabel 2 0 = chainThreeMotif 1 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (chainThreeMotif (1 : Fin 2) 1 0).replaceLabel 2 1 = chainThreeMotif 1 1 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d2 : (chainThreeMotif (1 : Fin 2) 1 0).deleteNode 2 = edgeMotif 1 1 := by
    ext p q
    · simp only [Motif.deleteNode_a, SimpleGraph.comap_adj, chainThreeMotif_a, edgeMotif_a,
        SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> rfl
  rw [r0, r1, d2, motifCount_congr G X (chainThreeMotif_rev_iso 1 1 0)] at hs; omega

end Deterministic

section Expected

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)

private lemma expected_linear_comb2 {m₁ m₂ m₃ : ℕ}
    (M₁ : Motif m₁ 2) (M₂ : Motif m₂ 2) (M₃ : Motif m₃ 2) (c : ℝ)
    (h : ∀ X : V → Fin 2, (motifCount G X M₁ : ℝ) + (motifCount G X M₂ : ℝ) =
      c * (motifCount G X M₃ : ℝ)) :
    expectedMotifCount G (sisRates β γ) P₀ t M₁ +
        expectedMotifCount G (sisRates β γ) P₀ t M₂ =
      c * expectedMotifCount G (sisRates β γ) P₀ t M₃ := by
  simp_rw [expectedMotifCount_def, expectedObs_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have := h X; rw [← add_mul, this]; ring

/-- Expected conservation law 1 (`line 2521`): `⟨[I]⟩ + ⟨[S]⟩ = |V|`. -/
theorem sis_expCons_node (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hP₀ : IsProbDist P₀) (ht : 0 ≤ t) :
    expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) =
      (Fintype.card V : ℝ) := by
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht
  simp_rw [expectedMotifCount_def, expectedObs_def, ← Finset.sum_add_distrib]
  have hs : (∑ X : V → Fin 2,
      ((motifCount G X (nodeMotif 1) : ℝ) * probDistAt G (sisRates β γ) P₀ t X +
        (motifCount G X (nodeMotif 0) : ℝ) * probDistAt G (sisRates β γ) P₀ t X)) =
      ∑ X : V → Fin 2, (Fintype.card V : ℝ) * probDistAt G (sisRates β γ) P₀ t X := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hn : (motifCount G X (nodeMotif 1) : ℝ) + (motifCount G X (nodeMotif 0) : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast sis_cons_node G X
    rw [← add_mul, hn]
  rw [hs, ← Finset.mul_sum, hP.sum_eq_one, mul_one]

/-- Expected conservation law 2 (`line 2522`): `⟨[IS]⟩ + ⟨[SS]⟩ = κ ⟨[S]⟩`. -/
theorem sis_expCons_edge_S (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) +
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) =
      (κ : ℝ) * expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) :=
  expected_linear_comb2 G β γ P₀ t (edgeMotif 1 0) (edgeMotif 0 0) (nodeMotif 0) κ
    fun X ↦ by exact_mod_cast sis_cons_edge_S G X κ hreg

/-- Expected conservation law 3 (`line 2523`): `⟨[II]⟩ + ⟨[IS]⟩ = κ ⟨[I]⟩`. -/
theorem sis_expCons_edge_I (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) =
      (κ : ℝ) * expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) :=
  expected_linear_comb2 G β γ P₀ t (edgeMotif 1 1) (edgeMotif 1 0) (nodeMotif 1) κ
    fun X ↦ by exact_mod_cast sis_cons_edge_I G X κ hreg

/-- Expected conservation law 4 (`line 2524`): `⟨[SSI]⟩ + ⟨[SSS]⟩ = (κ - 1) ⟨[SS]⟩`. -/
theorem sis_expCons_triple_SS (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ)
    (htf : G.CliqueFree 3) :
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 0) =
      ((κ : ℝ) - 1) * expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) :=
  expected_linear_comb2 G β γ P₀ t (chainThreeMotif 0 0 1) (chainThreeMotif 0 0 0) (edgeMotif 0 0)
    ((κ : ℝ) - 1) fun X ↦ by
      have h : ((motifCount G X (chainThreeMotif 0 0 1) +
          motifCount G X (chainThreeMotif 0 0 0) : ℕ) : ℝ) =
          (((κ - 1) * motifCount G X (edgeMotif 0 0) : ℕ) : ℝ) := by
        exact_mod_cast sis_cons_triple_SS G X κ hreg htf
      push_cast [hκ] at h; exact h

/-- Expected conservation law 5 (`line 2525`): `⟨[SII]⟩ + ⟨[SIS]⟩ = (κ - 1) ⟨[IS]⟩`. -/
theorem sis_expCons_triple_IS_SII (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ)
    (htf : G.CliqueFree 3) :
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 0) =
      ((κ : ℝ) - 1) * expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) :=
  expected_linear_comb2 G β γ P₀ t (chainThreeMotif 0 1 1) (chainThreeMotif 0 1 0) (edgeMotif 1 0)
    ((κ : ℝ) - 1) fun X ↦ by
      have h : ((motifCount G X (chainThreeMotif 0 1 1) +
          motifCount G X (chainThreeMotif 0 1 0) : ℕ) : ℝ) =
          (((κ - 1) * motifCount G X (edgeMotif 1 0) : ℕ) : ℝ) := by
        exact_mod_cast sis_cons_triple_IS_SII G X κ hreg htf
      push_cast [hκ] at h; exact h

/-- Expected conservation law 6 (`line 2526`): `⟨[ISI]⟩ + ⟨[SSI]⟩ = (κ - 1) ⟨[IS]⟩`. -/
theorem sis_expCons_triple_IS_ISI (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ)
    (htf : G.CliqueFree 3) :
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1) =
      ((κ : ℝ) - 1) * expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) :=
  expected_linear_comb2 G β γ P₀ t (chainThreeMotif 1 0 1) (chainThreeMotif 0 0 1) (edgeMotif 1 0)
    ((κ : ℝ) - 1) fun X ↦ by
      have h : ((motifCount G X (chainThreeMotif 1 0 1) +
          motifCount G X (chainThreeMotif 0 0 1) : ℕ) : ℝ) =
          (((κ - 1) * motifCount G X (edgeMotif 1 0) : ℕ) : ℝ) := by
        exact_mod_cast sis_cons_triple_IS_ISI G X κ hreg htf
      push_cast [hκ] at h; exact h

/-- Expected conservation law 7 (`line 2527`): `⟨[III]⟩ + ⟨[SII]⟩ = (κ - 1) ⟨[II]⟩`. -/
theorem sis_expCons_triple_II (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ)
    (htf : G.CliqueFree 3) :
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1) +
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1) =
      ((κ : ℝ) - 1) * expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1) :=
  expected_linear_comb2 G β γ P₀ t (chainThreeMotif 1 1 1) (chainThreeMotif 0 1 1) (edgeMotif 1 1)
    ((κ : ℝ) - 1) fun X ↦ by
      have h : ((motifCount G X (chainThreeMotif 1 1 1) +
          motifCount G X (chainThreeMotif 0 1 1) : ℕ) : ℝ) =
          (((κ - 1) * motifCount G X (edgeMotif 1 1) : ℕ) : ℝ) := by
        exact_mod_cast sis_cons_triple_II G X κ hreg htf
      push_cast [hκ] at h; exact h

end Expected

end SevenConservationLaws

/-! ### 3. Conservation Elimination, `\eqref{eq:sqlatopen}`, and Normalized Square-Lattice ODE -/

section EliminationAndSquareLatticeODE

/-- Elimination map `x = E *ᵥ x̃` (`lines 2534–2575`) retaining `![0, 1, 6, 7]`
(`[I], [IS], [ISI], [III]`) and eliminating `[II], [SIS], [SSI], [SII]`. -/
def sisTFMF3Elimination (κ : ℝ) : EliminationMap (Fin 8) (Fin 4) where
  keep := ⟨![0, 1, 6, 7], fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩
  E := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
    | 2, 0 => κ | 2, 1 => -1 | 2, 2 => 0 | 2, 3 => 0
    | 3, 0 => -κ * (κ - 1) | 3, 1 => 2 * (κ - 1) | 3, 2 => 0 | 3, 3 => 1
    | 4, 0 => 0 | 4, 1 => κ - 1 | 4, 2 => -1 | 4, 3 => 0
    | 5, 0 => κ * (κ - 1) | 5, 1 => 1 - κ | 5, 2 => 0 | 5, 3 => -1
    | 6, 0 => 0 | 6, 1 => 0 | 6, 2 => 1 | 6, 3 => 0
    | 7, 0 => 0 | 7, 1 => 0 | 7, 2 => 0 | 7, 3 => 1
  c := 0
  E_keep_self j := by fin_cases j <;> rfl
  E_keep_ne j j' h := by fin_cases j <;> fin_cases j' <;> first | exact (h rfl).elim | rfl
  c_keep _ := rfl

theorem sisTFMF3Elimination_E (κ : ℝ) : (sisTFMF3Elimination κ).E =
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![κ, -1, 0, 0],
      ![-κ * (κ - 1), 2 * (κ - 1), 0, 1],
      ![0, κ - 1, -1, 0],
      ![κ * (κ - 1), 1 - κ, 0, -1],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sisTFMF3Elimination_c (κ : ℝ) : (sisTFMF3Elimination κ).c = 0 := rfl

theorem sisTFMF3Elimination_keep (κ : ℝ) (j : Fin 4) :
    (sisTFMF3Elimination κ).keep j = ![0, 1, 6, 7] j := by
  fin_cases j <;> rfl

/-- Full `8`-vector of expected SIS moments `([I], [IS], [II], [SIS], [SSI], [SII], [ISI], [III])`
(`line 2536`). -/
noncomputable def sisTFOrder3Vec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : Fin 8 → ℝ :=
  ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 0),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)]

theorem sisTFOrder3Vec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3Vec G β γ P₀ t =
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)] := rfl

/-- Reduced `4`-vector `x̃ = ([I], [IS], [ISI], [III])` (`line 2541`). -/
noncomputable def sisTFMF3RedVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : Fin 4 → ℝ :=
  ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
    expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)]

theorem sisTFMF3RedVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFMF3RedVec G β γ P₀ t =
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
        expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)] := rfl

/-- Retained `5`-vector `x̃₄ = ([ISSI], [SSIIsqo], [IISI], [SIIIsqo], [ISIItre])` (`line 2546`). -/
noncomputable def sisTFMF3Order4Vec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : Fin 5 → ℝ :=
  ![expectedMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 0 1),
    expectedMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 0 1 1),
    expectedMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 1 1),
    expectedMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 1 1 1),
    expectedMotifCount G (sisRates β γ) P₀ t (starThreeMotif 1 0 1 1)]

theorem sisTFMF3Order4Vec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFMF3Order4Vec G β γ P₀ t =
      ![expectedMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 0 1),
        expectedMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 0 1 1),
        expectedMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 1 1),
        expectedMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 1 1 1),
        expectedMotifCount G (sisRates β γ) P₀ t (starThreeMotif 1 0 1 1)] := rfl

/-- Exact reconstruction `sisTFOrder3Vec = (sisTFMF3Elimination κ).apply sisTFMF3RedVec` from the
conservation relations on any `κ`-regular triangle-free graph (`1 ≤ κ`). -/
theorem sisTFMF3_conservation_elim {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ) (hκ : 1 ≤ κ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3)
    (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFOrder3Vec G β γ P₀ t =
      (sisTFMF3Elimination (κ : ℝ)).apply (sisTFMF3RedVec G β γ P₀ t) := by
  have c3 := eq_sub_of_add_eq (sis_expCons_edge_I G β γ P₀ t κ hreg)
  have c5 := eq_sub_of_add_eq' (sis_expCons_triple_IS_SII G β γ P₀ t κ hκ hreg htf)
  have c6 := eq_sub_of_add_eq' (sis_expCons_triple_IS_ISI G β γ P₀ t κ hκ hreg htf)
  have c7 := eq_sub_of_add_eq' (sis_expCons_triple_II G β γ P₀ t κ hκ hreg htf)
  ext i
  rw [EliminationMap.apply_def, Pi.add_apply, sisTFMF3Elimination_c, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  match i with
  | 0 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination]
  | 1 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination]
  | 2 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination, c3]; ring
  | 3 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination, c5, c7, c3]; ring
  | 4 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination, c6]; ring
  | 5 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination, c7, c3]; ring
  | 6 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination]
  | 7 => simp [sisTFOrder3Vec, sisTFMF3RedVec, sisTFMF3Elimination]

/-- Full `8 × 8` matrix `\tilde Q_{1..3,1..3}` (`lines 2552–2563`). -/
def sisTFTildeQ (β γ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ![![     -γ,       β,     0,      0,     0,      0,       0,   0],
    ![      0, -β - γ,      γ,      0,     β,      0,      -β,   0],
    ![      0,   2 * β, -2*γ,      0,     0,      0,   2 * β,   0],
    ![      0,       0,     0, -2*β-γ,     0,  2 * γ,       0,   0],
    ![      0,       0,     0,      0, -β-γ,      γ,       γ,   0],
    ![      0,       0,     0,      β,     β, -β-2*γ,       0,   γ],
    ![      0,       0,     0,      0,     0,      0, -2*β-2*γ,  γ],
    ![      0,       0,     0,      0,     0,  2 * β,   2 * β, -3*γ]]

/-- Reduced `8 × 5` upper coupling matrix feeding `[ISSI], [SSIIsqo], [IISI], [SIIIsqo], [ISIItre]`
whose rows `6, 7` equal `\tilde Q_{34}` (`lines 2576–2580`). -/
def sisTFTildeQNext (β : ℝ) : Matrix (Fin 8) (Fin 5) ℝ :=
  ![![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![-β, -β, 0, 0, 0],
    ![0, 0, -β, -β, 0],
    ![2 * β, 2 * β, 0, 0, -β],
    ![0, 0, 2 * β, 2 * β, β]]

/-- Retained `2 × 5` submatrix `\tilde Q_{34}` (`lines 2576–2580`). -/
def sisTFTildeQ34 (β : ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  ![![2 * β, 2 * β, 0, 0, -β], ![0, 0, 2 * β, 2 * β, β]]

theorem sisTFTildeQ34_def (β : ℝ) : sisTFTildeQ34 β =
    ![![2 * β, 2 * β, 0, 0, -β], ![0, 0, 2 * β, 2 * β, β]] := rfl

/-- General-`κ` eliminated unclosed MF3 ODE obtained via conservation elimination
(`lines 2531–2586`). -/
theorem sisTFMF3_eliminated_ode (β γ κ : ℝ) (x : ℝ → Fin 8 → ℝ) (xTilde : ℝ → Fin 4 → ℝ)
    (x4 : Fin 5 → ℝ) (t₀ : ℝ)
    (hsub : ∀ t, x t = (sisTFMF3Elimination κ).apply (xTilde t))
    (hderiv : ∀ j : Fin 4, HasDerivAt (fun t ↦ x t ((sisTFMF3Elimination κ).keep j))
      ((sisTFTildeQ β γ *ᵥ x t₀ + sisTFTildeQNext β *ᵥ x4) ((sisTFMF3Elimination κ).keep j))
        t₀) :
    (HasDerivAt (fun t ↦ xTilde t 0) (-γ * xTilde t₀ 0 + β * xTilde t₀ 1) t₀) ∧
    (HasDerivAt (fun t ↦ xTilde t 1)
      (γ * κ * xTilde t₀ 0 + (β * (κ - 2) - 2 * γ) * xTilde t₀ 1 - 2 * β * xTilde t₀ 2) t₀) ∧
    (HasDerivAt (fun t ↦ xTilde t 2)
      ((-2 * β - 2 * γ) * xTilde t₀ 2 + γ * xTilde t₀ 3 +
        2 * β * x4 0 + 2 * β * x4 1 - β * x4 4) t₀) ∧
    (HasDerivAt (fun t ↦ xTilde t 3)
      (2 * β * κ * (κ - 1) * xTilde t₀ 0 - 2 * β * (κ - 1) * xTilde t₀ 1 + 2 * β * xTilde t₀ 2 +
        (-3 * γ - 2 * β) * xTilde t₀ 3 + 2 * β * x4 2 + 2 * β * x4 3 + β * x4 4) t₀) := by
  have hr : ∀ j : Fin 4, HasDerivAt (fun t ↦ xTilde t j)
      ((sisTFTildeQ β γ *ᵥ ((sisTFMF3Elimination κ).E *ᵥ xTilde t₀) +
        sisTFTildeQNext β *ᵥ x4) ((sisTFMF3Elimination κ).keep j)) t₀ := fun j ↦ by
    have hfun : (fun t ↦ x t ((sisTFMF3Elimination κ).keep j)) = (fun t ↦ xTilde t j) := by
      ext t; rw [hsub t, (sisTFMF3Elimination κ).apply_keep]
    have hd := hderiv j
    rw [hfun, hsub t₀, EliminationMap.apply_def, sisTFMF3Elimination_c, add_zero] at hd
    exact hd
  refine ⟨(hr 0).congr_deriv ?_, (hr 1).congr_deriv ?_, (hr 2).congr_deriv ?_,
    (hr 3).congr_deriv ?_⟩
  · change (sisTFTildeQ β γ *ᵥ ((sisTFMF3Elimination κ).E *ᵥ xTilde t₀)) 0 +
      (sisTFTildeQNext β *ᵥ x4) 0 = _
    simp [sisTFTildeQ, sisTFTildeQNext, sisTFMF3Elimination, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_four]
  · change (sisTFTildeQ β γ *ᵥ ((sisTFMF3Elimination κ).E *ᵥ xTilde t₀)) 1 +
      (sisTFTildeQNext β *ᵥ x4) 1 = _
    simp [sisTFTildeQ, sisTFTildeQNext, sisTFMF3Elimination, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_four]; ring
  · change (sisTFTildeQ β γ *ᵥ ((sisTFMF3Elimination κ).E *ᵥ xTilde t₀)) 6 +
      (sisTFTildeQNext β *ᵥ x4) 6 = _
    simp [sisTFTildeQ, sisTFTildeQNext, sisTFMF3Elimination, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_four]; ring
  · change (sisTFTildeQ β γ *ᵥ ((sisTFMF3Elimination κ).E *ᵥ xTilde t₀)) 7 +
      (sisTFTildeQNext β *ᵥ x4) 7 = _
    simp [sisTFTildeQ, sisTFTildeQNext, sisTFMF3Elimination, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight, Fin.sum_univ_five, Fin.sum_univ_four]; ring

/-- **Unnormalized square-lattice unclosed MF3 ODE (`\eqref{eq:sqlatopen}`, lines 2588–2601)**
on any `4`-regular triangle-free graph (in particular `torusGrid L` for `4 ≤ L`). -/
theorem sisTFMF3_squareLattice_unnorm_ode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (htf : G.CliqueFree 3) (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    let x := sisTFMF3RedVec G β γ P₀
    let x4 := sisTFMF3Order4Vec G β γ P₀ t₀
    (HasDerivAt (fun t ↦ x t 0) (-γ * x t₀ 0 + β * x t₀ 1) t₀) ∧
    (HasDerivAt (fun t ↦ x t 1)
      (4 * γ * x t₀ 0 + (2 * β - 2 * γ) * x t₀ 1 - 2 * β * x t₀ 2) t₀) ∧
    (HasDerivAt (fun t ↦ x t 2)
      ((-2 * β - 2 * γ) * x t₀ 2 + γ * x t₀ 3 +
        2 * β * x4 0 + 2 * β * x4 1 - β * x4 4) t₀) ∧
    (HasDerivAt (fun t ↦ x t 3)
      (24 * β * x t₀ 0 - 6 * β * x t₀ 1 + 2 * β * x t₀ 2 +
        (-3 * γ - 2 * β) * x t₀ 3 + 2 * β * x4 2 + 2 * β * x4 3 + β * x4 4) t₀) := by
  have hsub : ∀ t, sisTFOrder3Vec G β γ P₀ t =
      (sisTFMF3Elimination (4 : ℝ)).apply (sisTFMF3RedVec G β γ P₀ t) :=
    fun t ↦ sisTFMF3_conservation_elim G 4 (by omega) hreg htf β γ P₀ t
  have hder : ∀ j : Fin 4,
      HasDerivAt (fun t ↦ sisTFOrder3Vec G β γ P₀ t ((sisTFMF3Elimination (4 : ℝ)).keep j))
        ((sisTFTildeQ β γ *ᵥ sisTFOrder3Vec G β γ P₀ t₀ +
          sisTFTildeQNext β *ᵥ sisTFMF3Order4Vec G β γ P₀ t₀)
          ((sisTFMF3Elimination (4 : ℝ)).keep j)) t₀ := by
    intro j
    match j with
    | 0 =>
      refine (hasDerivAt_sis_I G β γ P₀ t₀).congr_deriv ?_
      change _ = (sisTFTildeQ β γ *ᵥ sisTFOrder3Vec G β γ P₀ t₀) 0 +
        (sisTFTildeQNext β *ᵥ sisTFMF3Order4Vec G β γ P₀ t₀) 0
      simp [sisTFTildeQ, sisTFTildeQNext, sisTFOrder3Vec, sisTFMF3Order4Vec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_eight, Fin.sum_univ_five]
    | 1 =>
      refine (hasDerivAt_sis_IS G β γ P₀ t₀).congr_deriv ?_
      change _ = (sisTFTildeQ β γ *ᵥ sisTFOrder3Vec G β γ P₀ t₀) 1 +
        (sisTFTildeQNext β *ᵥ sisTFMF3Order4Vec G β γ P₀ t₀) 1
      simp [sisTFTildeQ, sisTFTildeQNext, sisTFOrder3Vec, sisTFMF3Order4Vec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_eight, Fin.sum_univ_five, exp_tri_zero G β γ P₀ t₀ htf]
      ring
    | 2 =>
      refine (hasDerivAt_sis_ISI G β γ P₀ t₀).congr_deriv ?_
      change _ = (sisTFTildeQ β γ *ᵥ sisTFOrder3Vec G β γ P₀ t₀) 6 +
        (sisTFTildeQNext β *ᵥ sisTFMF3Order4Vec G β γ P₀ t₀) 6
      simp [sisTFTildeQ, sisTFTildeQNext, sisTFOrder3Vec, sisTFMF3Order4Vec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_eight, Fin.sum_univ_five,
        exp_paw_zero G β γ P₀ t₀ htf, exp_diamond_zero G β γ P₀ t₀ htf]
      ring
    | 3 =>
      refine (hasDerivAt_sis_III G β γ P₀ t₀).congr_deriv ?_
      change _ = (sisTFTildeQ β γ *ᵥ sisTFOrder3Vec G β γ P₀ t₀) 7 +
        (sisTFTildeQNext β *ᵥ sisTFMF3Order4Vec G β γ P₀ t₀) 7
      simp [sisTFTildeQ, sisTFTildeQNext, sisTFOrder3Vec, sisTFMF3Order4Vec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_eight, Fin.sum_univ_five,
        exp_paw_zero G β γ P₀ t₀ htf, exp_diamond_zero G β γ P₀ t₀ htf]
      ring
  have helim := sisTFMF3_eliminated_ode β γ 4 (sisTFOrder3Vec G β γ P₀)
    (sisTFMF3RedVec G β γ P₀) (sisTFMF3Order4Vec G β γ P₀ t₀) t₀ hsub hder
  refine ⟨helim.1, helim.2.1.congr_deriv ?_, helim.2.2.1, helim.2.2.2.congr_deriv ?_⟩ <;> ring

/-- Normalized reduced `4`-vector `(⟦I⟧, ⟦IS⟧, ⟦ISI⟧, ⟦III⟧)`. -/
noncomputable def sisTFMF3NormVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : Fin 4 → ℝ :=
  ![expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
    expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)]

theorem sisTFMF3NormVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFMF3NormVec G β γ P₀ t =
      ![expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1)] := rfl

/-- Normalized retained order-4 `5`-vector
`(⟦ISSI⟧, ⟦SSIIsqo⟧, ⟦IISI⟧, ⟦SIIIsqo⟧, ⟦ISIItre⟧)`. -/
noncomputable def sisTFMF3NormOrder4Vec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : Fin 5 → ℝ :=
  ![expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 0 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 0 1 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 1 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 1 1 1),
    expectedNormMotifCount G (sisRates β γ) P₀ t (starThreeMotif 1 0 1 1)]

theorem sisTFMF3NormOrder4Vec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ) :
    sisTFMF3NormOrder4Vec G β γ P₀ t =
      ![expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 0 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 0 1 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 1 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (cycle4Motif 0 1 1 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (starThreeMotif 1 0 1 1)] := rfl

/-- Unclosed normalized square-lattice MF3 vector field (`lines 2609–2612`). -/
noncomputable def sisTFMF3NormOpenRHS (β γ : ℝ) (y : Fin 4 → ℝ) (y4 : Fin 5 → ℝ) : Fin 4 → ℝ
  | 0 => -γ * y 0 + 4 * β * y 1
  | 1 => γ * y 0 + (2 * β - 2 * γ) * y 1 - 6 * β * y 2
  | 2 => (-2 * β - 2 * γ) * y 2 + γ * y 3 +
      (14 / 3 : ℝ) * β * y4 0 + (4 / 3 : ℝ) * β * y4 1 - 2 * β * y4 4
  | 3 => 2 * β * y 0 - 2 * β * y 1 + 2 * β * y 2 + (-3 * γ - 2 * β) * y 3 +
      (14 / 3 : ℝ) * β * y4 2 + (4 / 3 : ℝ) * β * y4 3 + 2 * β * y4 4

theorem sisTFMF3NormOpenRHS_0 (β γ : ℝ) (y : Fin 4 → ℝ) (y4 : Fin 5 → ℝ) :
    sisTFMF3NormOpenRHS β γ y y4 0 = -γ * y 0 + 4 * β * y 1 := rfl
theorem sisTFMF3NormOpenRHS_1 (β γ : ℝ) (y : Fin 4 → ℝ) (y4 : Fin 5 → ℝ) :
    sisTFMF3NormOpenRHS β γ y y4 1 = γ * y 0 + (2 * β - 2 * γ) * y 1 - 6 * β * y 2 := rfl
theorem sisTFMF3NormOpenRHS_2 (β γ : ℝ) (y : Fin 4 → ℝ) (y4 : Fin 5 → ℝ) :
    sisTFMF3NormOpenRHS β γ y y4 2 = (-2 * β - 2 * γ) * y 2 + γ * y 3 +
      (14 / 3 : ℝ) * β * y4 0 + (4 / 3 : ℝ) * β * y4 1 - 2 * β * y4 4 := rfl
theorem sisTFMF3NormOpenRHS_3 (β γ : ℝ) (y : Fin 4 → ℝ) (y4 : Fin 5 → ℝ) :
    sisTFMF3NormOpenRHS β γ y y4 3 = 2 * β * y 0 - 2 * β * y 1 + 2 * β * y 2 +
      (-3 * γ - 2 * β) * y 3 + (14 / 3 : ℝ) * β * y4 2 + (4 / 3 : ℝ) * β * y4 3 +
      2 * β * y4 4 := rfl

/-- **Exact normalized unclosed MF3 ODE on `torusGrid L` (`5 ≤ L`, lines 2602–2616)**:
dividing the eliminated ODE `\eqref{eq:sqlatopen}` by `[K₁] = L²`, `[K₂] = 4 L²`, `[P₃] = 12 L²`,
`[K₁,₃] = 24 L²`, `[C₄] = 8 L²`, `[P₄] = 28 L²` yields the fractions `14/3`, `4/3`, `-2`, `2`.
-/
theorem sisTFMF3_squareLattice_norm_ode {L : ℕ} (hL : 5 ≤ L)
    (β γ : ℝ) (P₀ : (Fin L × Fin L → Fin 2) → ℝ) (t₀ : ℝ) :
    let y := sisTFMF3NormVec (torusGrid L) β γ P₀
    let y4 := sisTFMF3NormOrder4Vec (torusGrid L) β γ P₀ t₀
    ∀ j : Fin 4, HasDerivAt (fun t ↦ y t j) (sisTFMF3NormOpenRHS β γ (y t₀) y4 j) t₀ := by
  intro y y4 j
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK1 : (unlabeledCount (torusGrid L) (⊤ : SimpleGraph (Fin 1)) : ℝ) = (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_complete_one L
  have hK2 : (unlabeledCount (torusGrid L) (⊤ : SimpleGraph (Fin 2)) : ℝ) = 4 * (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_complete_two (by omega)
  have hP3 : (unlabeledCount (torusGrid L) (SimpleGraph.pathGraph 3) : ℝ) =
      12 * (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_path3 (by omega)
  have hSt : (unlabeledCount (torusGrid L) starThreeGraph : ℝ) = 24 * (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_starThree (by omega)
  have hC4 : (unlabeledCount (torusGrid L) (SimpleGraph.cycleGraph 4) : ℝ) =
      8 * (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_cycle4 hL
  have hP4 : (unlabeledCount (torusGrid L) (SimpleGraph.pathGraph 4) : ℝ) =
      28 * (L : ℝ) ^ 2 := by
    exact_mod_cast torusGrid_unlabeledCount_path4 hL
  have hu := sisTFMF3_squareLattice_unnorm_ode (torusGrid L)
    (torusGrid_isRegularOfDegree_four (by omega)) (torusGrid_cliqueFree_three (by omega))
    β γ P₀ t₀
  have heq0 : (fun t ↦ y t 0) = fun t ↦
      sisTFMF3RedVec (torusGrid L) β γ P₀ t 0 / (L : ℝ) ^ 2 := by
    ext t
    simp [y, sisTFMF3NormVec_def, sisTFMF3RedVec_def, expectedNormMotifCount_eq_div, hK1]
  have heq1 : (fun t ↦ y t 1) = fun t ↦
      sisTFMF3RedVec (torusGrid L) β γ P₀ t 1 / (4 * (L : ℝ) ^ 2) := by
    ext t
    simp [y, sisTFMF3NormVec_def, sisTFMF3RedVec_def, expectedNormMotifCount_eq_div, hK2]
  have heq2 : (fun t ↦ y t 2) = fun t ↦
      sisTFMF3RedVec (torusGrid L) β γ P₀ t 2 / (12 * (L : ℝ) ^ 2) := by
    ext t
    simp [y, sisTFMF3NormVec_def, sisTFMF3RedVec_def, expectedNormMotifCount_eq_div, hP3]
  have heq3 : (fun t ↦ y t 3) = fun t ↦
      sisTFMF3RedVec (torusGrid L) β γ P₀ t 3 / (12 * (L : ℝ) ^ 2) := by
    ext t
    simp [y, sisTFMF3NormVec_def, sisTFMF3RedVec_def, expectedNormMotifCount_eq_div, hP3]
  match j with
  | 0 =>
    rw [heq0]
    refine (hu.1.div_const ((L : ℝ) ^ 2)).congr_deriv ?_
    simp [y, sisTFMF3NormOpenRHS_0, sisTFMF3NormVec_def, sisTFMF3RedVec_def,
      expectedNormMotifCount_eq_div, hK1, hK2]
    field_simp [hL0]
  | 1 =>
    rw [heq1]
    refine (hu.2.1.div_const (4 * (L : ℝ) ^ 2)).congr_deriv ?_
    simp [y, sisTFMF3NormOpenRHS_1, sisTFMF3NormVec_def, sisTFMF3RedVec_def,
      expectedNormMotifCount_eq_div, hK1, hK2, hP3]
    field_simp [hL0]; ring
  | 2 =>
    rw [heq2]
    refine (hu.2.2.1.div_const (12 * (L : ℝ) ^ 2)).congr_deriv ?_
    simp [y, y4, sisTFMF3NormOpenRHS_2, sisTFMF3NormVec_def, sisTFMF3RedVec_def,
      sisTFMF3NormOrder4Vec_def, sisTFMF3Order4Vec_def, expectedNormMotifCount_eq_div,
      hP3, hP4, hC4, hSt]
    field_simp [hL0]; ring
  | 3 =>
    rw [heq3]
    refine (hu.2.2.2.div_const (12 * (L : ℝ) ^ 2)).congr_deriv ?_
    simp [y, y4, sisTFMF3NormOpenRHS_3, sisTFMF3NormVec_def, sisTFMF3RedVec_def,
      sisTFMF3NormOrder4Vec_def, sisTFMF3Order4Vec_def, expectedNormMotifCount_eq_div,
      hK1, hK2, hP3, hP4, hC4, hSt]
    field_simp [hL0]; ring

end EliminationAndSquareLatticeODE

/-! ### 4. MF3 Closures (`\eqref{eq:sis:clos:SSSItre}`) and Closed Square-Lattice ODE -/

section MF3ClosuresAndClosedODE

private lemma not_pathGraph4_graphPower_two_0_3 :
    ¬ ((SimpleGraph.pathGraph 4).graphPower 2).Adj 0 3 := by
  rw [SimpleGraph.graphPower_adj]; rintro ⟨-, hed⟩
  have hle : ∀ {u v : Fin 4} (p : (SimpleGraph.pathGraph 4).Walk u v),
      u = 0 → v = 3 → ¬ p.length ≤ 2 := by
    intro u v p hu hv hlen
    subst hu hv
    cases p with
    | @cons _ w _ hadj q =>
      cases q with
      | nil => rw [SimpleGraph.pathGraph_adj] at hadj; simp at hadj
      | @cons _ z _ hadj₂ r =>
        cases r with
        | nil =>
          rw [SimpleGraph.pathGraph_adj] at hadj hadj₂
          fin_cases w <;> simp_all
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  obtain ⟨p, hp⟩ :=
    SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
  have hplen : p.length ≤ 2 := by exact_mod_cast (hp ▸ hed)
  exact hle p rfl rfl hplen

private lemma pathGraph4_graphPower_two :
    (SimpleGraph.pathGraph 4).graphPower 2 = SimpleGraph.diamondGraph := by
  have h1 {a b : Fin 4} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
      ((SimpleGraph.pathGraph 4).graphPower 2).Adj a b :=
    SimpleGraph.graphPower_adj.mpr ⟨(SimpleGraph.pathGraph_adj.mpr h).ne,
      (SimpleGraph.edist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr h)).le.trans
        (by norm_num)⟩
  have h2 {a b : Fin 4} (m : Fin 4) (hab : a ≠ b) (h₁ : a.1 + 1 = m.1 ∨ m.1 + 1 = a.1)
      (h₂ : m.1 + 1 = b.1 ∨ b.1 + 1 = m.1) :
      ((SimpleGraph.pathGraph 4).graphPower 2).Adj a b :=
    SimpleGraph.graphPower_adj.mpr ⟨hab, SimpleGraph.edist_le
      (.cons (SimpleGraph.pathGraph_adj.mpr h₁) (.cons (SimpleGraph.pathGraph_adj.mpr h₂) .nil))⟩
  ext u v; fin_cases u <;> fin_cases v <;>
    first
    | exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
    | exact iff_of_true (h1 (by decide)) (by decide)
    | exact iff_of_true (h2 1 (by decide) (by decide) (by decide)) (by decide)
    | exact iff_of_true (h2 2 (by decide) (by decide) (by decide)) (by decide)
    | exact iff_of_false not_pathGraph4_graphPower_two_0_3 (by decide)
    | exact iff_of_false (mt SimpleGraph.Adj.symm not_pathGraph4_graphPower_two_0_3) (by decide)

/-- `SimpleGraph.pathGraph 4` is `2`-chordal because `(pathGraph 4).graphPower 2 = diamondGraph`.
-/
theorem isDistChordal_two_pathGraph_four : (SimpleGraph.pathGraph 4).IsDistChordal 2 := by
  rw [SimpleGraph.isDistChordal_iff, pathGraph4_graphPower_two]
  exact SimpleGraph.isChordal_diamondGraph

/-- Consistency exponent vanishes for the `d = 2` chordal decomposition of `pathGraph 4`
(`J = ![{0, 1, 2}, {1, 2, 3}]`, `L = ![{1, 2}]`). -/
theorem path4_consistencyExponent_eq_zero :
    let J : Fin 2 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}]
    let L : Fin 1 → Finset (Fin 4) := ![{1, 2}]
    consistencyExponent J L = 0 := by
  funext p
  rw [consistencyExponent_def, Fin.sum_univ_one, Fin.sum_univ_two]
  fin_cases p <;> decide

private lemma gm_cyl_mf3 {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    {H : SimpleGraph W} {p : (W → Fin k) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov H (configCondIndep hp)) {A B C : Set W}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : H.Separates A B C)
    (x : W → Fin k) :
    cylinderMarginal p (A ∪ B ∪ C) x * cylinderMarginal p C x =
      cylinderMarginal p (A ∪ C) x * cylinderMarginal p (B ∪ C) x :=
  (configCondIndep_iff_cylinderMarginal_of_disjoint hp hAB).mp (hGM hAB hAC hBC hsep) x

private def pair12Emb4 : Fin 2 ↪ Fin 4 :=
  ⟨![1, 2], fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩

private def triple012Emb4 : Fin 3 ↪ Fin 4 :=
  ⟨![0, 1, 2], fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩

private def triple123Emb4 : Fin 3 ↪ Fin 4 :=
  ⟨![1, 2, 3], fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩

private lemma expectedNormMotifCount_eq_exp_sum {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ)
    (t : ℝ) (M : Motif m n) :
    expectedNormMotifCount G r P₀ t M =
      ∑ X : V → Fin n, probDistAt G r P₀ t X * normMotifCount G X M := by
  rw [expectedNormMotifCount_def, expectedObs_def]
  exact Finset.sum_congr rfl fun X _ ↦ mul_comm _ _

private lemma expectedNormMotifCount_congr_same {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ)
    (t : ℝ) {M N : Motif m n} (e : M ≃ₘ N) (ha : M.a = N.a) :
    expectedNormMotifCount G r P₀ t M = expectedNormMotifCount G r P₀ t N := by
  rw [expectedNormMotifCount_eq_div, expectedNormMotifCount_eq_div,
    expectedMotifCount_congr G r P₀ t e, ha]

/-- **Distance-`2` Markov closure on `P₄` (`\eqref{eq:dec:mot:chord}`)**: under spatial homogeneity
up to order `4` and `d = 2` global Markov factorization on `pathGraph 4` occurrences,
`⟨[[bc]]⟩ * ⟨[[abcd^{P₄}]]⟩ = ⟨[[abc]]⟩ * ⟨[[bcd]]⟩`. -/
theorem path4_normMotif_closure {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hHom : IsSpatiallyHomogeneous G P 4) (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph 4))
    (hGM : ∀ ι : Fin 4 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 4) ι →
      IsGlobalMarkov ((SimpleGraph.pathGraph 4).graphPower 2)
        (configCondIndep (isProbDist_motifMarginalLaw hP ι)))
    (a b c d : Fin n) :
    let exp := fun {m : ℕ} (M : Motif m n) ↦ ∑ X : V → Fin n, P X * normMotifCount G X M
    (exp (edgeMotif b c) * exp (path4Motif a b c d) =
        exp (chainThreeMotif a b c) * exp (chainThreeMotif b c d)) ∧
      (exp (edgeMotif b c) ≠ 0 → exp (path4Motif a b c d) =
        exp (chainThreeMotif a b c) * exp (chainThreeMotif b c d) / exp (edgeMotif b c)) := by
  classical
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  have hsep : ((SimpleGraph.pathGraph 4).graphPower 2).Separates {0} {3} {1, 2} := by
    rw [SimpleGraph.separates_iff]
    rintro u rfl v rfl p
    cases p with
    | @cons _ w _ hadj q =>
      have hw : w = 1 ∨ w = 2 := by
        fin_cases w
        · exact absurd hadj (SimpleGraph.irrefl _)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hadj not_pathGraph4_graphPower_two_0_3
      exact ⟨w, List.mem_cons_of_mem _ q.start_mem_support, hw⟩
  have hfac := gm_cyl_mf3 (isProbDist_motifMarginalLaw hP ι₀) (hGM ι₀ hι₀)
    (by simp) (by simp) (by simp) hsep (path4Motif a b c d).x
  have hr12 : Set.range pair12Emb4 = ({1, 2} : Set (Fin 4)) := by
    ext q; constructor
    · rintro ⟨p, rfl⟩; fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]
    · intro hq; rcases hq with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hr012 : Set.range triple012Emb4 = ({0, 1, 2} : Set (Fin 4)) := by
    ext q; constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · intro hq; rcases hq with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hr123 : Set.range triple123Emb4 = ({1, 2, 3} : Set (Fin 4)) := by
    ext q; constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · intro hq; rcases hq with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hN12 : (path4Motif a b c d).restrict pair12Emb4 = edgeMotif b c := by
    apply Motif.ext
    · ext p q
      change (SimpleGraph.pathGraph 4).Adj (pair12Emb4 p) (pair12Emb4 q) ↔
        (⊤ : SimpleGraph (Fin 2)).Adj p q
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.top_adj]
      fin_cases p <;> fin_cases q <;> decide
    · ext p; fin_cases p <;> rfl
  have hN012 : (path4Motif a b c d).restrict triple012Emb4 = chainThreeMotif a b c := by
    apply Motif.ext
    · ext p q
      change (SimpleGraph.pathGraph 4).Adj (triple012Emb4 p) (triple012Emb4 q) ↔
        (SimpleGraph.pathGraph 3).Adj p q
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · ext p; fin_cases p <;> rfl
  have hN123 : (path4Motif a b c d).restrict triple123Emb4 = chainThreeMotif b c d := by
    apply Motif.ext
    · ext p q
      change (SimpleGraph.pathGraph 4).Adj (triple123Emb4 p) (triple123Emb4 q) ↔
        (SimpleGraph.pathGraph 3).Adj p q
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
      fin_cases p <;> fin_cases q <;> decide
    · ext p; fin_cases p <;> rfl
  have hp12 : cylinderMarginal (motifMarginalLaw P ι₀) ({1, 2} : Set (Fin 4))
      (path4Motif a b c d).x = ∑ X : V → Fin n, P X * normMotifCount G X (edgeMotif b c) := by
    rw [← hr12, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hN12]
    exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom (by omega)
      (hN12 ▸ unlabeledCount_restrict_pos G hocc _) (hN12 ▸ graphOccursAt_restrict G hι₀ _)
  have hp012 : cylinderMarginal (motifMarginalLaw P ι₀) ({0, 1, 2} : Set (Fin 4))
      (path4Motif a b c d).x =
      ∑ X : V → Fin n, P X * normMotifCount G X (chainThreeMotif a b c) := by
    rw [← hr012, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hN012]
    exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom (by omega)
      (hN012 ▸ unlabeledCount_restrict_pos G hocc _) (hN012 ▸ graphOccursAt_restrict G hι₀ _)
  have hp123 : cylinderMarginal (motifMarginalLaw P ι₀) ({1, 2, 3} : Set (Fin 4))
      (path4Motif a b c d).x =
      ∑ X : V → Fin n, P X * normMotifCount G X (chainThreeMotif b c d) := by
    rw [← hr123, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hN123]
    exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom (by omega)
      (hN123 ▸ unlabeledCount_restrict_pos G hocc _) (hN123 ▸ graphOccursAt_restrict G hι₀ _)
  rw [show ({0} : Set (Fin 4)) ∪ {3} ∪ {1, 2} = Set.univ from by ext q; fin_cases q <;> simp,
    show ({0} : Set (Fin 4)) ∪ {1, 2} = {0, 1, 2} from by ext q; fin_cases q <;> simp,
    show ({3} : Set (Fin 4)) ∪ {1, 2} = {1, 2, 3} from by ext q; fin_cases q <;> simp,
    cylinderMarginal_univ, motifMarginalLaw_motif_x,
    motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀,
    hp12, hp012, hp123] at hfac
  exact ⟨(mul_comm _ _).trans hfac, fun hbc ↦ eq_div_of_mul_eq hbc hfac⟩

/-- **MF3 closure for `ISSI`** (`\eqref{eq:sis:clos:SSSItre}`, line 2624):
`⟨[[ISSI]]⟩ = ⟨[[SSI]]⟩^2 / ⟨[[SS]]⟩`. -/
theorem sisMF3_ISSI_closure_of_markov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t)
    (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph 4))
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t) 4)
    (hGM : ∀ ι : Fin 4 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 4) ι →
      IsGlobalMarkov ((SimpleGraph.pathGraph 4).graphPower 2)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) ι)))
    (hSS : expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) ≠ 0) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 0 1) =
      (expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1)) ^ 2 /
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) := by
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht
  have hcl := (path4_normMotif_closure G hP hHom hocc hGM 1 0 0 1).2
  simp_rw [← expectedNormMotifCount_eq_exp_sum] at hcl
  rw [hcl hSS, expectedNormMotifCount_congr_same G (sisRates β γ) P₀ t
    (chainThreeMotif_rev_iso 1 0 0) rfl]
  ring

/-- **MF3 closure for `IISI`** (`\eqref{eq:sis:clos:SSSItre}`, line 2625):
`⟨[[IISI]]⟩ = ⟨[[SII]]⟩ ⟨[[ISI]]⟩ / ⟨[[IS]]⟩`. -/
theorem sisMF3_IISI_closure_of_markov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t)
    (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph 4))
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t) 4)
    (hGM : ∀ ι : Fin 4 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 4) ι →
      IsGlobalMarkov ((SimpleGraph.pathGraph 4).graphPower 2)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) ι)))
    (hIS : expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) ≠ 0) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (path4Motif 1 0 1 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1) *
        expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1) /
          expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) := by
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht
  have h01 : expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) :=
    expectedNormMotifCount_congr_same G (sisRates β γ) P₀ t (edgeMotif_swap_iso 0 1) rfl
  have hcl := (path4_normMotif_closure G hP hHom hocc hGM 1 0 1 1).2
  simp_rw [← expectedNormMotifCount_eq_exp_sum] at hcl
  rw [hcl (h01 ▸ hIS), h01, mul_comm]

/-- **MF3 closure for `ISIItre`** (`\eqref{eq:sis:clos:SSSItre}`, line 2626):
under `d = 1` global Markov factorization on `starThreeGraph` and spatial homogeneity up to
order `4`, `⟨[[ISIItre]]⟩ = ⟨[[IS]]⟩^3 / ⟨[[S]]⟩^2`. -/
theorem sisMF3_ISIItre_closure_of_markov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t)
    (hocc : 0 < unlabeledCount G starThreeGraph)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t) 4)
    (hGM : ∀ ι : Fin 4 ↪ V, graphOccursAt G starThreeGraph ι →
      IsGlobalMarkov starThreeGraph
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) ι)))
    (hS : expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) ≠ 0) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (starThreeMotif 1 0 1 1) =
      (expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0)) ^ 3 /
        (expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0)) ^ 2 := by
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht
  have hcl := (starThree_normMotif_closure G hP hHom hocc hGM 1 0 1 1).2
  have h01 : expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) :=
    expectedNormMotifCount_congr_same G (sisRates β γ) P₀ t (edgeMotif_swap_iso 0 1) rfl
  simp_rw [← expectedNormMotifCount_eq_exp_sum] at hcl
  rw [hcl hS, h01]
  ring

private lemma unlabeledCount_complete_two_regular_real {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = (κ : ℝ) * (Fintype.card V : ℝ) := by
  rw [unlabeledCount_complete_two_eq_sum_degree,
    show (∑ v : V, G.degree v) = κ * Fintype.card V from by
      simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]]
  push_cast; rfl

private lemma unlabeledCount_path3_regular_triangleFree_real {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ) (hκ : 1 ≤ κ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) =
      (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have h := path3_eq_regular_triangleFree G κ hreg htf
  have h' : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) =
      ((κ * (κ - 1) * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [hκ] at h'; exact h'

/-- Normalized conservation 1 (`line 2521`): `⟨[[S]]⟩ = 1 - ⟨[[I]]⟩`. -/
theorem sis_expNormCons_node {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) =
      1 - expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc := sis_expCons_node G β γ P₀ t hβ hγ hP₀ ht
  simp only [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
  field_simp [hN]; linarith

/-- Normalized conservation 2 (`line 2522`): `⟨[[SS]]⟩ = 1 - ⟨[[I]]⟩ - ⟨[[IS]]⟩`. -/
theorem sis_expNormCons_edge_S {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t)
    (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) =
      1 - expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) -
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK2 := unlabeledCount_complete_two_regular_real G κ hreg
  have hS := sis_expCons_node G β γ P₀ t hβ hγ hP₀ ht
  have hc := sis_expCons_edge_S G β γ P₀ t κ hreg
  simp only [expectedNormMotifCount_eq_div, edgeMotif_a, nodeMotif_a, unlabeledCount_complete_one,
    hK2]
  field_simp [hκ0, hN]; nlinarith

/-- Normalized conservation 3 (`line 2523`): `⟨[[II]]⟩ = ⟨[[I]]⟩ - ⟨[[IS]]⟩`. -/
theorem sis_expNormCons_edge_I {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    (κ : ℕ) (hκ : 1 ≤ κ) (hreg : G.IsRegularOfDegree κ) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) -
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK2 := unlabeledCount_complete_two_regular_real G κ hreg
  have hc := sis_expCons_edge_I G β γ P₀ t κ hreg
  simp only [expectedNormMotifCount_eq_div, edgeMotif_a, nodeMotif_a, unlabeledCount_complete_one,
    hK2]
  field_simp [hκ0, hN]; linarith

/-- Normalized conservation 6 (`line 2526`): `⟨[[SSI]]⟩ = ⟨[[IS]]⟩ - ⟨[[ISI]]⟩`. -/
theorem sis_expNormCons_triple_SSI {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    (κ : ℕ) (hκ : 2 ≤ κ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) -
        expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ1 : (κ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : κ ≠ 1))
  have hK2 := unlabeledCount_complete_two_regular_real G κ hreg
  have hP3 := unlabeledCount_path3_regular_triangleFree_real G κ (by omega) hreg htf
  have hc := sis_expCons_triple_IS_ISI G β γ P₀ t κ (by omega) hreg htf
  simp only [expectedNormMotifCount_eq_div, chainThreeMotif_a, edgeMotif_a, hP3, hK2]
  field_simp [hκ0, hκ1, hN]; linarith

/-- Normalized conservation 7 (`line 2527`): `⟨[[SII]]⟩ = ⟨[[I]]⟩ - ⟨[[III]]⟩ - ⟨[[IS]]⟩`. -/
theorem sis_expNormCons_triple_SII {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    (κ : ℕ) (hκ : 2 ≤ κ) (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) -
        expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1) -
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hκ1 : (κ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : κ ≠ 1))
  have hK2 := unlabeledCount_complete_two_regular_real G κ hreg
  have hP3 := unlabeledCount_path3_regular_triangleFree_real G κ (by omega) hreg htf
  have hII := sis_expCons_edge_I G β γ P₀ t κ hreg
  have hc := sis_expCons_triple_II G β γ P₀ t κ (by omega) hreg htf
  simp only [expectedNormMotifCount_eq_div, chainThreeMotif_a, edgeMotif_a, nodeMotif_a,
    unlabeledCount_complete_one, hP3, hK2]
  field_simp [hκ0, hκ1, hN]; nlinarith

/-- **Ad-hoc non-maximal `2`-clique consistency on `C₄`**
(`line 2617`, `\eqref{eq:dec:mot:nchord}`): for the four `3`-paths
`J = ![{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}]` and four edges
`L = ![{0, 1}, {1, 2}, {2, 3}, {3, 0}]`, `consistencyExponent J L = 0`, matching MF1 products. -/
theorem cycle4_adHoc_consistencyExponent_eq_zero :
    let J : Fin 4 → Finset (Fin 4) := ![{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}]
    let L : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {3, 0}]
    (consistencyExponent J L = 0) ∧
      ∀ (u : Fin 4 → ℝ), (∀ p, u p ≠ 0) →
        ((u 0 * u 1 * u 2) * (u 1 * u 2 * u 3) * (u 2 * u 3 * u 0) * (u 3 * u 0 * u 1)) /
          ((u 0 * u 1) * (u 1 * u 2) * (u 2 * u 3) * (u 3 * u 0)) = u 0 * u 1 * u 2 * u 3 := by
  refine ⟨funext fun p ↦ ?_, fun u hu ↦ ?_⟩
  · rw [consistencyExponent_def, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases p <;> decide
  · field_simp [hu 0, hu 1, hu 2, hu 3]

/-- All `5` normalized order-4 MF3 closures (`\eqref{eq:sis:clos:SSSItre}`, lines 2623–2629)
expressed in terms of `y = (⟦I⟧, ⟦IS⟧, ⟦ISI⟧, ⟦III⟧)`. -/
noncomputable def sisMF3Closures (y : Fin 4 → ℝ) : Fin 5 → ℝ
  | 0 => (y 1 - y 2) ^ 2 / (1 - y 0 - y 1)
  | 1 => (y 0 - y 3 - y 1) ^ 2 * (y 1 - y 2) ^ 2 /
      ((1 - y 0 - y 1) * (y 0 - y 1) * y 1 ^ 2)
  | 2 => (y 0 - y 3 - y 1) * y 2 / y 1
  | 3 => y 3 * (y 0 - y 3 - y 1) ^ 2 * y 2 / ((y 0 - y 1) ^ 2 * y 1 ^ 2)
  | 4 => y 1 ^ 3 / (1 - y 0) ^ 2

theorem sisMF3Closures_0 (y : Fin 4 → ℝ) :
    sisMF3Closures y 0 = (y 1 - y 2) ^ 2 / (1 - y 0 - y 1) := rfl
theorem sisMF3Closures_1 (y : Fin 4 → ℝ) :
    sisMF3Closures y 1 = (y 0 - y 3 - y 1) ^ 2 * (y 1 - y 2) ^ 2 /
      ((1 - y 0 - y 1) * (y 0 - y 1) * y 1 ^ 2) := rfl
theorem sisMF3Closures_2 (y : Fin 4 → ℝ) :
    sisMF3Closures y 2 = (y 0 - y 3 - y 1) * y 2 / y 1 := rfl
theorem sisMF3Closures_3 (y : Fin 4 → ℝ) :
    sisMF3Closures y 3 = y 3 * (y 0 - y 3 - y 1) ^ 2 * y 2 / ((y 0 - y 1) ^ 2 * y 1 ^ 2) := rfl
theorem sisMF3Closures_4 (y : Fin 4 → ℝ) :
    sisMF3Closures y 4 = y 1 ^ 3 / (1 - y 0) ^ 2 := rfl

/-- Closed normalized MF3 vector field on the square lattice (`lines 2609–2629`). -/
noncomputable def sisMF3ClosedRHS (β γ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  sisTFMF3NormOpenRHS β γ y (sisMF3Closures y)

theorem sisMF3ClosedRHS_def (β γ : ℝ) (y : Fin 4 → ℝ) :
    sisMF3ClosedRHS β γ y = sisTFMF3NormOpenRHS β γ y (sisMF3Closures y) := rfl

/-- Disease-free equilibrium `0` is a fixed point of `sisMF3ClosedRHS β γ`. -/
theorem sisMF3ClosedRHS_zero (β γ : ℝ) : sisMF3ClosedRHS β γ 0 = 0 := by
  ext j; fin_cases j <;> simp [sisMF3ClosedRHS_def, sisTFMF3NormOpenRHS, sisMF3Closures]

/-- Interior Bernoulli-`1/2` consistency witness `![1/2, 1/4, 1/8, 1/8]`: all `5` denominators in
`sisMF3Closures` are strictly positive and every order-4 closure evaluates to `1/16`. -/
theorem sisMF3Closures_iid_half :
    let y : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
    (1 - y 0 ≠ 0) ∧ (1 - y 0 - y 1 ≠ 0) ∧ (y 0 - y 1 ≠ 0) ∧ (y 1 ≠ 0) ∧
      (∀ i : Fin 5, sisMF3Closures y i = 1 / 16) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> simp [sisMF3Closures] <;> norm_num

/-- **Closed normalized MF3 ODE on `torusGrid L` (`5 ≤ L`, lines 2617–2634)**:
under spatial homogeneity up to order `4`, `d = 2` global Markov factorization on `pathGraph 4`
(`ISSI`, `IISI`), `d = 1` global Markov factorization on `starThreeGraph` (`ISIItre`),
nonvanishing lower-order denominators `⟦S⟧`, `⟦SS⟧`, `⟦IS⟧`, and the two ad-hoc non-maximal
`2`-clique `C₄` cycle closures (`SSIIsqo`, `SIIIsqo`), `y = (⟦I⟧, ⟦IS⟧, ⟦ISI⟧, ⟦III⟧)` satisfies
`HasDerivAt (fun t ↦ y t j) (sisMF3ClosedRHS β γ (y t₀) j) t₀`. -/
theorem sisMF3_squareLattice_closed_ode {L : ℕ} (hL : 5 ≤ L)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (Fin L × Fin L → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hHom : IsSpatiallyHomogeneous (torusGrid L) (probDistAt (torusGrid L) (sisRates β γ) P₀ t₀) 4)
    (hGM_P4 : ∀ ι : Fin 4 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) (SimpleGraph.pathGraph 4) ι →
        IsGlobalMarkov ((SimpleGraph.pathGraph 4).graphPower 2)
          (configCondIndep (isProbDist_motifMarginalLaw
            (isProbDist_probDistAt (torusGrid L) (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hGM_K13 : ∀ ι : Fin 4 ↪ Fin L × Fin L,
      graphOccursAt (torusGrid L) starThreeGraph ι →
        IsGlobalMarkov starThreeGraph
          (configCondIndep (isProbDist_motifMarginalLaw
            (isProbDist_probDistAt (torusGrid L) (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hS_ne : expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0)
    (hSS_ne : expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 0 0) ≠ 0)
    (hIS_ne : expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 1 0) ≠ 0)
    (hC4_0 : expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (cycle4Motif 0 0 1 1) =
      (expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1)) ^ 2 *
        (expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1)) ^ 2 /
        ((expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 1 0)) ^ 2 *
          expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 0 0) *
          expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 1 1)))
    (hC4_1 : expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (cycle4Motif 0 1 1 1) =
      (expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1)) ^ 2 *
        expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (chainThreeMotif 1 1 1) *
        expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) /
        ((expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 1 0)) ^ 2 *
          (expectedNormMotifCount (torusGrid L) (sisRates β γ) P₀ t₀ (edgeMotif 1 1)) ^ 2)) :
    let y := sisTFMF3NormVec (torusGrid L) β γ P₀
    ∀ j : Fin 4, HasDerivAt (fun t ↦ y t j) (sisMF3ClosedRHS β γ (y t₀) j) t₀ := by
  have : Nonempty (Fin L × Fin L) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hreg : (torusGrid L).IsRegularOfDegree 4 := torusGrid_isRegularOfDegree_four (by omega)
  have htf : (torusGrid L).CliqueFree 3 := torusGrid_cliqueFree_three (by omega)
  have hoccP4 : 0 < unlabeledCount (torusGrid L) (SimpleGraph.pathGraph 4) := by
    rw [torusGrid_unlabeledCount_path4 hL]; positivity
  have hoccK13 : 0 < unlabeledCount (torusGrid L) starThreeGraph := by
    rw [torusGrid_unlabeledCount_starThree (by omega)]; positivity
  have hcS := sis_expNormCons_node (torusGrid L) hβ hγ hP₀ ht₀
  have hcSS := sis_expNormCons_edge_S (torusGrid L) hβ hγ hP₀ ht₀ 4 (by omega) hreg
  have hcII := sis_expNormCons_edge_I (torusGrid L) β γ P₀ t₀ 4 (by omega) hreg
  have hcSSI := sis_expNormCons_triple_SSI (torusGrid L) β γ P₀ t₀ 4 (by omega) hreg htf
  have hcSII := sis_expNormCons_triple_SII (torusGrid L) β γ P₀ t₀ 4 (by omega) hreg htf
  have hISSI := sisMF3_ISSI_closure_of_markov (torusGrid L) hβ hγ hP₀ ht₀ hoccP4 hHom hGM_P4 hSS_ne
  have hIISI := sisMF3_IISI_closure_of_markov (torusGrid L) hβ hγ hP₀ ht₀ hoccP4 hHom hGM_P4 hIS_ne
  have hISIItre := sisMF3_ISIItre_closure_of_markov (torusGrid L) hβ hγ hP₀ ht₀
    hoccK13 hHom hGM_K13 hS_ne
  have hy4 : sisTFMF3NormOrder4Vec (torusGrid L) β γ P₀ t₀ =
      sisMF3Closures (sisTFMF3NormVec (torusGrid L) β γ P₀ t₀) := by
    ext i
    match i with
    | 0 =>
      rw [sisMF3Closures_0]
      change expectedNormMotifCount _ _ _ _ (path4Motif 1 0 0 1) = _
      rw [hISSI, hcSSI, hcSS]; rfl
    | 1 =>
      rw [sisMF3Closures_1]
      change expectedNormMotifCount _ _ _ _ (cycle4Motif 0 0 1 1) = _
      rw [hC4_0, hcSII, hcSSI, hcSS, hcII]
      refine congrArg₂ (· / ·) rfl ?_
      dsimp only [sisTFMF3NormVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]; ring
    | 2 =>
      rw [sisMF3Closures_2]
      change expectedNormMotifCount _ _ _ _ (path4Motif 1 0 1 1) = _
      rw [hIISI, hcSII]; rfl
    | 3 =>
      rw [sisMF3Closures_3]
      change expectedNormMotifCount _ _ _ _ (cycle4Motif 0 1 1 1) = _
      rw [hC4_1, hcSII, hcII]
      refine congrArg₂ (· / ·) ?_ ?_ <;>
        (dsimp only [sisTFMF3NormVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]; ring)
    | 4 =>
      rw [sisMF3Closures_4]
      change expectedNormMotifCount _ _ _ _ (starThreeMotif 1 0 1 1) = _
      rw [hISIItre, hcS]; rfl
  intro y j
  simpa only [y, sisMF3ClosedRHS_def, ← hy4] using sisTFMF3_squareLattice_norm_ode hL β γ P₀ t₀ j

end MF3ClosuresAndClosedODE

end Papers.arxiv_2111_07643
