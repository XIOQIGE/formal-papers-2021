module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar T K, Chithra A V (Chithra A),
   "Normalized Laplacian spectra of central vertex join and central edge join of graphs",
   arXiv:2105.05368 (v1), https://arxiv.org/abs/2105.05368. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Papers.arxiv_2105_05368.GraphOperations
public import Papers.arxiv_2105_05368.MatrixCoronal

import Mathlib.Tactic.ComputeDegree

/-!
# Normalized Laplacian Spectrum of the Central Vertex Join of Regular Graphs

This module formalizes under standard Lean axioms the normalized Laplacian characteristic
polynomial and complete normalized Laplacian eigenvalue multiset of the central vertex join
$G_1 \dot{\vee} G_2$ of two regular finite simple graphs, together with the explicit spectra of
the benchmark families $K_{p,p} \dot{\vee} K_2$ ($p \ge 2$) and $K_{3,3} \dot{\vee} K_2$.

## Main declarations

- **Auxiliary spectral factors (`Papers.arxiv_2105_05368`)**:
  `centralVertexJoinCubic`, `centralVertexJoinCubic_def`, `eval_centralVertexJoinCubic`,
  `monic_centralVertexJoinCubic`, `natDegree_centralVertexJoinCubic`,
  `centralVertexJoinReducedQuad`, `centralVertexJoinReducedQuad_def`,
  `eval_centralVertexJoinReducedQuad`, `monic_centralVertexJoinReducedQuad`,
  `natDegree_centralVertexJoinReducedQuad`, `centralVertexJoinCubic_eq_X_mul`,
  `eval_zero_centralVertexJoinCubic`, `roots_centralVertexJoinCubic`,
  `centralVertexJoinQuad`, `centralVertexJoinQuad_def`, `eval_centralVertexJoinQuad`,
  `monic_centralVertexJoinQuad`, `natDegree_centralVertexJoinQuad`, `centralVertexJoinQuad_eq`.
- **Characteristic polynomial of $G_1 \dot{\vee} G_2$ (`Papers.arxiv_2105_05368`)**:
  `charpoly_normLapMatrix_centralVertexJoin_mul_pow`,
  `charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors`,
  `charpoly_normLapMatrix_centralVertexJoin`,
  `charpoly_normLapMatrix_centralVertexJoin_of_two_le`,
  `charpoly_normLapMatrix_centralVertexJoin_eq_factors`.
- **Normalized Laplacian spectrum of $G_1 \dot{\vee} G_2$ (`Papers.arxiv_2105_05368`)**:
  `splits_centralVertexJoinCubic`, `card_roots_centralVertexJoinCubic`,
  `splits_centralVertexJoinReducedQuad`, `card_roots_centralVertexJoinReducedQuad`,
  `splits_centralVertexJoinQuad`, `card_roots_centralVertexJoinQuad`,
  `pos_of_mem_roots_centralVertexJoinReducedQuad`, `pos_of_mem_roots_centralVertexJoinQuad`,
  `roots_charpoly_normLapMatrix_centralVertexJoin`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_of_two_le`.
- **Examples $K_{p,p} \dot{\vee} K_2$ and $K_{3,3} \dot{\vee} K_2$ (`Papers.arxiv_2105_05368`)**:
  `charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph`,
  `card_roots_centralVertexJoin_kpp_k2_quad_one`, `card_roots_centralVertexJoin_kpp_k2_quad_two`,
  `card_roots_centralVertexJoin_kpp_k2_quad_three`,
  `charpoly_normLapMatrix_centralVertexJoin_k33_k2`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_k33_k2`,
  `card_roots_centralVertexJoin_k33_k2_quad_one`, `card_roots_centralVertexJoin_k33_k2_quad_two`,
  `card_roots_centralVertexJoin_k33_k2_quad_three`.

## Source correspondence

Corresponds to Section 4, Part 1 (lines 215–349) of Jahfar T K and Chithra A V,
*"Normalized Laplacian spectra of central vertex join and central edge join of graphs"*
(`arXiv:2105.05368v1`, `normalisedcentralfinal.tex`):
- **Section 4, Theorem 4.1 (lines 217–332)**:
  `charpoly_normLapMatrix_centralVertexJoin_mul_pow`, `charpoly_normLapMatrix_centralVertexJoin`,
  `charpoly_normLapMatrix_centralVertexJoin_of_two_le`,
  `charpoly_normLapMatrix_centralVertexJoin_eq_factors` (stating the scalar linear factors
  $(x - n_1 / (r_2 + n_1)) - (r_2 / (r_2 + n_1)) \tilde{\mu}_i(G_2)$ cleanly as in Corollary 4.2
  line 339, omitting the harmless typographic $I_{n_2}$ symbol inside the scalar product on
  line 220).
- **Section 4, Corollary 4.2 (lines 334–343)**:
  `centralVertexJoinCubic`, `centralVertexJoinQuad`, `splits_centralVertexJoinCubic`,
  `card_roots_centralVertexJoinCubic`, `splits_centralVertexJoinQuad`,
  `card_roots_centralVertexJoinQuad`, `roots_charpoly_normLapMatrix_centralVertexJoin`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_of_two_le`.
- **Section 4, Example 4.1 (lines 345–348)**:
  `charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph`,
  `charpoly_normLapMatrix_centralVertexJoin_k33_k2`,
  `roots_charpoly_normLapMatrix_centralVertexJoin_k33_k2`.

-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Papers.arxiv_2105_05368

/-! ### 1. Auxiliary Cubic and Quadratic Factors for the Central Vertex Join -/

section Factors

/-- The monic cubic polynomial factor governing the three main-eigenvalue normalized Laplacian
roots of a central vertex join $G_1 \dot{\vee} G_2$ with parameters $(n_1, n_2, r_1, r_2)$. -/
noncomputable def centralVertexJoinCubic (n₁ n₂ r₁ r₂ : ℕ) : ℝ[X] :=
  (X - C ((n₁ : ℝ) / ((r₂ : ℝ) + n₁))) *
      ((X - 1) ^ 2 - C ((r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1)) -
        C ((1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) * (X - 1)) -
    (C ((n₁ : ℝ) * n₂) * (X - 1) -
        C (n₁ : ℝ) * (X - 1) * (C (n₁ : ℝ) * X + C (r₂ : ℝ) * X - C (n₁ : ℝ))) *
      C ((((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))⁻¹)

/-- Definitional expansion of `centralVertexJoinCubic`. -/
theorem centralVertexJoinCubic_def (n₁ n₂ r₁ r₂ : ℕ) :
    centralVertexJoinCubic n₁ n₂ r₁ r₂ =
      (X - C ((n₁ : ℝ) / ((r₂ : ℝ) + n₁))) *
          ((X - 1) ^ 2 - C ((r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1)) -
            C ((1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) * (X - 1)) -
        (C ((n₁ : ℝ) * n₂) * (X - 1) -
            C (n₁ : ℝ) * (X - 1) * (C (n₁ : ℝ) * X + C (r₂ : ℝ) * X - C (n₁ : ℝ))) *
          C ((((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))⁻¹) := rfl

/-- Pointwise evaluation of `centralVertexJoinCubic` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_centralVertexJoinCubic (n₁ n₂ r₁ r₂ : ℕ) (x : ℝ) :
    (centralVertexJoinCubic n₁ n₂ r₁ r₂).eval x =
      (x - (n₁ : ℝ) / ((r₂ : ℝ) + n₁)) *
          ((x - 1) ^ 2 - (r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1) -
            (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) * (x - 1)) -
        ((n₁ : ℝ) * n₂ * (x - 1) -
            (n₁ : ℝ) * (x - 1) * ((n₁ : ℝ) * x + (r₂ : ℝ) * x - n₁)) /
          (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂)) := by
  simp [centralVertexJoinCubic_def, div_eq_mul_inv]

private lemma centralVertexJoinCubic_expand_uncond (n₁ n₂ r₁ r₂ : ℕ) :
    centralVertexJoinCubic n₁ n₂ r₁ r₂ =
      X ^ 3 +
        C (-(2 + (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) + (n₁ : ℝ) / ((r₂ : ℝ) + n₁)) +
          (n₁ : ℝ) * ((n₁ : ℝ) + r₂) * ((((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))⁻¹)) * X ^ 2 +
        C (1 - (r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1) + (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) +
          ((n₁ : ℝ) / ((r₂ : ℝ) + n₁)) * (2 + (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) -
          ((n₁ : ℝ) * n₂ + (n₁ : ℝ) * (2 * (n₁ : ℝ) + r₂)) *
            ((((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))⁻¹)) * X +
        C (-((n₁ : ℝ) / ((r₂ : ℝ) + n₁)) *
            (1 - (r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1) + (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) +
          ((n₁ : ℝ) * n₂ + (n₁ : ℝ) ^ 2) *
            ((((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))⁻¹)) := by
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralVertexJoinCubic, eval_add, eval_pow, eval_mul, eval_X, eval_C,
    div_eq_mul_inv]; ring

/-- `centralVertexJoinCubic n₁ n₂ r₁ r₂` is monic for all parameters `n₁, n₂, r₁, r₂`. -/
theorem monic_centralVertexJoinCubic (n₁ n₂ r₁ r₂ : ℕ) :
    (centralVertexJoinCubic n₁ n₂ r₁ r₂).Monic := by
  rw [centralVertexJoinCubic_expand_uncond]; monicity!

/-- `centralVertexJoinCubic n₁ n₂ r₁ r₂` has degree `3` for all parameters `n₁, n₂, r₁, r₂`. -/
@[simp, grind =]
theorem natDegree_centralVertexJoinCubic (n₁ n₂ r₁ r₂ : ℕ) :
    (centralVertexJoinCubic n₁ n₂ r₁ r₂).natDegree = 3 := by
  rw [centralVertexJoinCubic_expand_uncond]; compute_degree!

/-- The monic reduced quadratic factor obtained after factoring out the trivial root `X` from
`centralVertexJoinCubic n₁ n₂ r₁ r₂` when `1 ≤ n₁` and `1 ≤ n₂`. -/
noncomputable def centralVertexJoinReducedQuad (n₁ n₂ r₁ r₂ : ℕ) : ℝ[X] :=
  X ^ 2 -
    C ((2 * (n₁ : ℝ) ^ 2 + 3 * n₁ * n₂ + n₁ * r₁ + n₁ * r₂ - 2 * n₁ +
          2 * n₂ * r₂ + r₁ * r₂ - r₂) /
        (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))) * X +
    C (((n₁ : ℝ) ^ 2 + 2 * n₁ * n₂ + n₁ * r₁ - n₁ + n₂ * r₂) /
        (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂)))

/-- Definitional expansion of `centralVertexJoinReducedQuad`. -/
theorem centralVertexJoinReducedQuad_def (n₁ n₂ r₁ r₂ : ℕ) :
    centralVertexJoinReducedQuad n₁ n₂ r₁ r₂ =
      X ^ 2 -
        C ((2 * (n₁ : ℝ) ^ 2 + 3 * n₁ * n₂ + n₁ * r₁ + n₁ * r₂ - 2 * n₁ +
              2 * n₂ * r₂ + r₁ * r₂ - r₂) /
            (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))) * X +
        C (((n₁ : ℝ) ^ 2 + 2 * n₁ * n₂ + n₁ * r₁ - n₁ + n₂ * r₂) /
            (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂))) := rfl

/-- Pointwise evaluation of `centralVertexJoinReducedQuad` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_centralVertexJoinReducedQuad (n₁ n₂ r₁ r₂ : ℕ) (x : ℝ) :
    (centralVertexJoinReducedQuad n₁ n₂ r₁ r₂).eval x =
      x ^ 2 -
        (2 * (n₁ : ℝ) ^ 2 + 3 * n₁ * n₂ + n₁ * r₁ + n₁ * r₂ - 2 * n₁ +
            2 * n₂ * r₂ + r₁ * r₂ - r₂) /
          (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂)) * x +
        ((n₁ : ℝ) ^ 2 + 2 * n₁ * n₂ + n₁ * r₁ - n₁ + n₂ * r₂) /
          (((n₁ : ℝ) + n₂ - 1) * ((n₁ : ℝ) + r₂)) := by
  simp [centralVertexJoinReducedQuad_def]

/-- `centralVertexJoinReducedQuad n₁ n₂ r₁ r₂` is monic. -/
theorem monic_centralVertexJoinReducedQuad (n₁ n₂ r₁ r₂ : ℕ) :
    (centralVertexJoinReducedQuad n₁ n₂ r₁ r₂).Monic := by
  rw [centralVertexJoinReducedQuad_def]; monicity!

/-- `centralVertexJoinReducedQuad n₁ n₂ r₁ r₂` has degree `2`. -/
@[simp, grind =]
theorem natDegree_centralVertexJoinReducedQuad (n₁ n₂ r₁ r₂ : ℕ) :
    (centralVertexJoinReducedQuad n₁ n₂ r₁ r₂).natDegree = 2 := by
  rw [centralVertexJoinReducedQuad_def]; compute_degree!

/-- Whenever `1 ≤ n₁` and `1 ≤ n₂`, `centralVertexJoinCubic` factors as
`X * centralVertexJoinReducedQuad`. -/
theorem centralVertexJoinCubic_eq_X_mul {n₁ n₂ : ℕ} (r₁ r₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    centralVertexJoinCubic n₁ n₂ r₁ r₂ = X * centralVertexJoinReducedQuad n₁ n₂ r₁ r₂ := by
  have hn₁' : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₂' : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
  have hr₂' : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have hd₁ : (n₁ : ℝ) + n₂ - 1 ≠ 0 := by linarith
  have hd₃ : (n₁ : ℝ) + r₂ ≠ 0 := by linarith
  have hd₃' : (r₂ : ℝ) + n₁ ≠ 0 := by linarith
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  rw [eval_centralVertexJoinCubic, eval_mul, eval_X, eval_centralVertexJoinReducedQuad]
  field_simp [hd₁, hd₃, hd₃']; ring

/-- Whenever `1 ≤ n₁` and `1 ≤ n₂`, `0` is a root of `centralVertexJoinCubic n₁ n₂ r₁ r₂`. -/
@[grind =]
theorem eval_zero_centralVertexJoinCubic {n₁ n₂ : ℕ} (r₁ r₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (centralVertexJoinCubic n₁ n₂ r₁ r₂).eval 0 = 0 := by
  rw [centralVertexJoinCubic_eq_X_mul r₁ r₂ hn₁ hn₂, eval_mul, eval_X, zero_mul]

/-- Whenever `1 ≤ n₁` and `1 ≤ n₂`, the root multiset of `centralVertexJoinCubic` decomposes into
`{0}` plus the root multiset of `centralVertexJoinReducedQuad`. -/
theorem roots_centralVertexJoinCubic {n₁ n₂ : ℕ} (r₁ r₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (centralVertexJoinCubic n₁ n₂ r₁ r₂).roots =
      {0} + (centralVertexJoinReducedQuad n₁ n₂ r₁ r₂).roots := by
  rw [centralVertexJoinCubic_eq_X_mul r₁ r₂ hn₁ hn₂,
    roots_mul (mul_ne_zero X_ne_zero (monic_centralVertexJoinReducedQuad n₁ n₂ r₁ r₂).ne_zero),
    roots_X]

/-- The monic quadratic polynomial factor associated with a non-trivial normalized Laplacian
eigenvalue $\mu = \tilde{\mu}_i(G_1)$ in the central vertex join $G_1 \dot{\vee} G_2$. -/
noncomputable def centralVertexJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) : ℝ[X] :=
  (X - 1) ^ 2 - C ((r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1)) -
    C ((1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) * (X - 1) +
    C ((r₁ : ℝ) * μ / (2 * ((n₁ : ℝ) + n₂ - 1))) +
    C ((r₁ : ℝ) * μ / ((n₁ : ℝ) + n₂ - 1)) * (X - 1)

/-- Definitional expansion of `centralVertexJoinQuad`. -/
theorem centralVertexJoinQuad_def (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    centralVertexJoinQuad n₁ n₂ r₁ μ =
      (X - 1) ^ 2 - C ((r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1)) -
        C ((1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1)) * (X - 1) +
        C ((r₁ : ℝ) * μ / (2 * ((n₁ : ℝ) + n₂ - 1))) +
        C ((r₁ : ℝ) * μ / ((n₁ : ℝ) + n₂ - 1)) * (X - 1) := rfl

/-- Pointwise evaluation of `centralVertexJoinQuad` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_centralVertexJoinQuad (n₁ n₂ r₁ : ℕ) (μ x : ℝ) :
    (centralVertexJoinQuad n₁ n₂ r₁ μ).eval x =
      (x - 1) ^ 2 - (r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1) -
        (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) * (x - 1) +
        (r₁ : ℝ) * μ / (2 * ((n₁ : ℝ) + n₂ - 1)) +
        (r₁ : ℝ) * μ / ((n₁ : ℝ) + n₂ - 1) * (x - 1) := by
  simp [centralVertexJoinQuad_def]

private lemma centralVertexJoinQuad_expand_uncond (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    centralVertexJoinQuad n₁ n₂ r₁ μ =
      X ^ 2 +
        C (-2 - (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) +
          (r₁ : ℝ) * μ / ((n₁ : ℝ) + n₂ - 1)) * X +
        C (1 - (r₁ : ℝ) / ((n₁ : ℝ) + n₂ - 1) + (1 + (r₁ : ℝ)) / ((n₁ : ℝ) + n₂ - 1) +
          (r₁ : ℝ) * μ / (2 * ((n₁ : ℝ) + n₂ - 1)) -
          (r₁ : ℝ) * μ / ((n₁ : ℝ) + n₂ - 1)) := by
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralVertexJoinQuad, eval_add, eval_pow, eval_mul, eval_X, eval_C]; ring

/-- `centralVertexJoinQuad n₁ n₂ r₁ μ` is monic for all `n₁, n₂, r₁` and `μ`. -/
theorem monic_centralVertexJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    (centralVertexJoinQuad n₁ n₂ r₁ μ).Monic := by
  rw [centralVertexJoinQuad_expand_uncond]; monicity!

/-- `centralVertexJoinQuad n₁ n₂ r₁ μ` has degree `2` for all `n₁, n₂, r₁` and `μ`. -/
@[simp, grind =]
theorem natDegree_centralVertexJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    (centralVertexJoinQuad n₁ n₂ r₁ μ).natDegree = 2 := by
  rw [centralVertexJoinQuad_expand_uncond]; compute_degree!

/-- Standard $X^2 - s X + p$ expansion of `centralVertexJoinQuad` whenever `2 ≤ n₁ + n₂`. -/
theorem centralVertexJoinQuad_eq {n₁ n₂ : ℕ} (r₁ : ℕ) (μ : ℝ) (hn : 2 ≤ n₁ + n₂) :
    centralVertexJoinQuad n₁ n₂ r₁ μ =
      X ^ 2 -
        C ((2 * (n₁ : ℝ) + 2 * n₂ + r₁ - 1 - (r₁ : ℝ) * μ) / ((n₁ : ℝ) + n₂ - 1)) * X +
        C ((2 * (n₁ : ℝ) + 2 * n₂ - (r₁ : ℝ) * μ) / (2 * ((n₁ : ℝ) + n₂ - 1))) := by
  have hd₁ : (n₁ : ℝ) + n₂ - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n₁ : ℝ) + n₂ := by exact_mod_cast hn
    linarith
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  rw [eval_centralVertexJoinQuad]
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  field_simp [hd₁]; ring

end Factors

/-! ### 2. Normalized Laplacian Characteristic Polynomial of $G_1 \dot{\vee} G_2$ -/

section Charpoly

private lemma fromRows_zero_mul_mul_fromCols_zero {α β γ : Type*} [Fintype γ]
    (A₁ : Matrix α γ ℝ) (B : Matrix γ γ ℝ) (A₂ : Matrix γ α ℝ) :
    Matrix.fromRows A₁ (0 : Matrix β γ ℝ) * B * Matrix.fromCols A₂ (0 : Matrix γ β ℝ) =
      Matrix.fromBlocks (A₁ * B * A₂) 0 0 0 := by
  ext (_ | _) (_ | _) <;> simp [Matrix.mul_apply]

private lemma isUnit_smul_one_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    (hc : c ≠ 0) : IsUnit (c • (1 : Matrix m m ℝ)) := by
  have hdet : (c • (1 : Matrix m m ℝ)).det = c ^ Fintype.card m := by simp
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact (pow_ne_zero _ hc).isUnit)

private lemma inv_smul_one_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    (hc : c ≠ 0) : (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) :=
  Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])

private lemma card_verts_le_card_edgeFinset_of_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    Fintype.card V ≤ G.edgeFinset.card := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree hG
  have hle : Fintype.card V * 2 ≤ Fintype.card V * r := Nat.mul_le_mul_left _ hr
  omega

/-- Cleared-power normalized Laplacian characteristic polynomial identity for the central vertex
join $G_1 \dot{\vee} G_2$ of any $r_1$-regular graph $G_1$ and $r_2$-regular graph $G_2$ on
nonempty finite vertex sets, holding unconditionally for all $r_1, r_2 \ge 0$. -/
theorem charpoly_normLapMatrix_centralVertexJoin_mul_pow
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (X - 1) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ G₁.edgeFinset.card *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁) * normLapEigenvalues G₂ i))) *
        ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) *
            ((X - 1) ^ 2 -
              C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
              C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1)) -
          (C ((Fintype.card V₁ : ℝ) * Fintype.card V₂) * (X - 1) -
              C (Fintype.card V₁ : ℝ) * (X - 1) *
                (C (Fintype.card V₁ : ℝ) * X + C (r₂ : ℝ) * X - C (Fintype.card V₁ : ℝ))) *
            C ((((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1) *
              ((Fintype.card V₁ : ℝ) + r₂))⁻¹)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          ((X - 1) ^ 2 -
            C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
            C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              (2 * ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1))) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1))) := by
  have hV₁ : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  have hV₂ : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  have hV₁₂ : 2 ≤ Fintype.card V₁ + Fintype.card V₂ := by omega
  let n₁ : ℝ := (Fintype.card V₁ : ℝ)
  let n₂ : ℝ := (Fintype.card V₂ : ℝ)
  let d₁ : ℝ := n₁ + n₂ - 1
  let d₃ : ℝ := n₁ + (r₂ : ℝ)
  have hn₁_ge : (1 : ℝ) ≤ n₁ := Nat.one_le_cast.mpr hV₁
  have hn₂_ge : (1 : ℝ) ≤ n₂ := Nat.one_le_cast.mpr hV₂
  have hr₂_nn : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₃_pos : 0 < d₃ := by dsimp [d₃]; linarith
  have hd₃_comm : (r₂ : ℝ) + n₁ = d₃ := by dsimp [d₃]; ring
  refine eq_of_forall_gt_eval_eq 3 fun x hx ↦ ?_
  have hx1_pos : 0 < x - 1 := by linarith
  let a₂ : ℝ := x - n₁ / ((r₂ : ℝ) + n₁)
  let b₂ : ℝ := -((r₂ : ℝ) / ((r₂ : ℝ) + n₁))
  let U : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ :=
    Matrix.fromBlocks ((x - 1) • 1 + d₁⁻¹ • G₁ᶜ.adjMatrix ℝ)
      ((Real.sqrt (2 * d₁))⁻¹ • edgeIncMatrix G₁)
      ((Real.sqrt (2 * d₁))⁻¹ • (edgeIncMatrix G₁)ᵀ) ((x - 1) • 1)
  let B₁₂ : Matrix V₁ V₂ ℝ := (Real.sqrt (d₁ * d₃))⁻¹ • Matrix.of fun _ _ ↦ 1
  let B₂₁ : Matrix V₂ V₁ ℝ := (Real.sqrt (d₁ * d₃))⁻¹ • Matrix.of fun _ _ ↦ 1
  let D₂ : Matrix V₂ V₂ ℝ := a₂ • 1 + b₂ • G₂.normLapMatrix
  have hcharmat :
      Matrix.scalar ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) x - (centralVertexJoin G₁ G₂).normLapMatrix =
        Matrix.fromBlocks U (Matrix.fromRows B₁₂ 0) (Matrix.fromCols B₂₁ 0) D₂ := by
    rw [normLapMatrix_centralVertexJoin G₁ hG₂ hV₁ hV₁₂,
      adjMatrix_eq_smul_one_sub_normLapMatrix hG₂]
    ext ((u₁ | e₁) | u₂) ((v₁ | f₁) | v₂)
    · by_cases huv : u₁ = v₁ <;> simp [U, d₁, n₁, n₂, huv, sub_eq_add_neg]
    · simp [U, d₁, n₁, n₂]
    · simp [B₁₂, d₁, d₃, n₁, n₂]
    · simp [U, d₁, n₁, n₂]
    · by_cases hef : e₁ = f₁ <;> simp [U, hef]
    · simp
    · simp [B₂₁, d₁, d₃, n₁, n₂]
    · simp
    · by_cases huv : u₂ = v₂
      · subst huv
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          D₂, Matrix.add_apply, a₂, b₂]
        change x - (1 - d₃⁻¹ * ((r₂ : ℝ) * 1 - (r₂ : ℝ) * G₂.normLapMatrix u₂ u₂)) =
          (x - n₁ / ((r₂ : ℝ) + n₁)) * 1 +
            -((r₂ : ℝ) / ((r₂ : ℝ) + n₁)) * G₂.normLapMatrix u₂ u₂
        field_simp [hd₃_pos.ne', hd₃_comm]; ring
      · have hne_inr : (Sum.inr u₂ : (V₁ ⊕ G₁.edgeSet) ⊕ V₂) ≠ Sum.inr v₂ :=
          Sum.inr_injective.ne huv
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne_inr,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne huv, Matrix.smul_apply, smul_eq_mul,
          D₂, Matrix.add_apply, a₂, b₂, mul_zero, zero_sub, zero_add]
        change -(-(d₃⁻¹ * -((r₂ : ℝ) * G₂.normLapMatrix u₂ v₂))) =
          -((r₂ : ℝ) / ((r₂ : ℝ) + n₁)) * G₂.normLapMatrix u₂ v₂
        field_simp [hd₃_pos.ne', hd₃_comm]; ring
  have hdetD₂ : D₂.det =
      a₂ * ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
        (a₂ + b₂ * normLapEigenvalues G₂ i) := by
    have hD₂_eq : D₂ = a₂ • 1 + b₂ • G₂.normLapMatrix + (0 : ℝ) • allOnesMatrix V₂ := by simp [D₂]
    rw [hD₂_eq, det_smul_one_add_smul_normLapMatrix_add_smul_allOnes hG₂ a₂ b₂ 0]; simp
  have ha₂_pos : 0 < a₂ := by
    have hle : n₁ / ((r₂ : ℝ) + n₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    dsimp [a₂]; linarith
  have hD₂_unit : IsUnit D₂ := by
    have hpos : 0 < D₂.det := by
      rw [hdetD₂]
      refine mul_pos ha₂_pos (Finset.prod_pos fun i _ ↦ ?_)
      have hμ_le : normLapEigenvalues G₂ i ≤ 2 := normLapEigenvalues_le_two G₂ i
      have hsum_le : (n₁ + (r₂ : ℝ) * normLapEigenvalues G₂ i) / ((r₂ : ℝ) + n₁) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hrew : a₂ + b₂ * normLapEigenvalues G₂ i =
          x - (n₁ + (r₂ : ℝ) * normLapEigenvalues G₂ i) / ((r₂ : ℝ) + n₁) := by
        dsimp [a₂, b₂]; ring
      linarith
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hpos.ne'.isUnit
  have hcorD₂ : allOnesVec V₂ ⬝ᵥ (D₂⁻¹ *ᵥ allOnesVec V₂) = n₂ / a₂ := by
    let M₂ : Matrix V₂ V₂ ℝ :=
      (n₁ / ((r₂ : ℝ) + n₁)) • 1 + ((r₂ : ℝ) / ((r₂ : ℝ) + n₁)) • G₂.normLapMatrix
    have hD₂_sub : x • (1 : Matrix V₂ V₂ ℝ) - M₂ = D₂ := by
      ext u₂ v₂
      simp only [D₂, M₂, a₂, b₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrow : M₂ *ᵥ allOnesVec V₂ = (n₁ / ((r₂ : ℝ) + n₁)) • allOnesVec V₂ := by
      dsimp [M₂]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        normLapMatrix_mulVec_allOnesVec_of_isRegularOfDegree hG₂, smul_zero, add_zero]
    have hmc := matrixCoronal_of_mulVec_allOnesVec hrow (hD₂_sub.symm ▸ hD₂_unit)
    rw [matrixCoronal_def, hD₂_sub] at hmc; exact hmc
  have hB_prod : B₁₂ * D₂⁻¹ * B₂₁ = ((d₁ * d₃)⁻¹ * (n₂ / a₂)) • allOnesMatrix V₁ := by
    change ((Real.sqrt (d₁ * d₃))⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) * D₂⁻¹ *
        ((Real.sqrt (d₁ * d₃))⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, onesBlock_mul_mul_onesBlock, hcorD₂, smul_smul]
    congr 1; rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt (mul_pos hd₁_pos hd₃_pos).le]
  let S₁₁ : Matrix V₁ V₁ ℝ :=
    (x - 1) • 1 + d₁⁻¹ • G₁ᶜ.adjMatrix ℝ - ((d₁ * d₃)⁻¹ * (n₂ / a₂)) • allOnesMatrix V₁
  have hschur₁ : U - Matrix.fromRows B₁₂ 0 * D₂⁻¹ * Matrix.fromCols B₂₁ 0 =
      Matrix.fromBlocks S₁₁ ((Real.sqrt (2 * d₁))⁻¹ • edgeIncMatrix G₁)
        ((Real.sqrt (2 * d₁))⁻¹ • (edgeIncMatrix G₁)ᵀ) ((x - 1) • 1) := by
    rw [fromRows_zero_mul_mul_fromCols_zero, hB_prod]; ext (_ | _) (_ | _) <;> simp [U, S₁₁]
  have hE_unit : IsUnit ((x - 1) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) :=
    isUnit_smul_one_of_ne_zero hx1_pos.ne'
  have hE_inv : ((x - 1) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ))⁻¹ = (x - 1)⁻¹ • 1 :=
    inv_smul_one_of_ne_zero hx1_pos.ne'
  have hE_det : ((x - 1) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)).det =
      (x - 1) ^ G₁.edgeFinset.card := by simp [G₁.card_edgeSet]
  have hinc_prod :
      ((Real.sqrt (2 * d₁))⁻¹ • edgeIncMatrix G₁) *
          ((x - 1)⁻¹ • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) *
          ((Real.sqrt (2 * d₁))⁻¹ • (edgeIncMatrix G₁)ᵀ) =
        ((2 * d₁)⁻¹ * (x - 1)⁻¹) • (edgeIncMatrix G₁ * (edgeIncMatrix G₁)ᵀ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1; rw [← mul_assoc, mul_right_comm, ← mul_inv_rev, Real.mul_self_sqrt (by positivity)]
  set a₁ : ℝ := (x - 1) ^ 2 - (r₁ : ℝ) / d₁ - (1 + (r₁ : ℝ)) / d₁ * (x - 1)
  set b₁ : ℝ := (r₁ : ℝ) / (2 * d₁) + (r₁ : ℝ) / d₁ * (x - 1)
  set c₁ : ℝ := (x - 1) / d₁ - (x - 1) * n₂ / (d₁ * d₃ * a₂)
  have hS₂_smul :
      (x - 1) • (S₁₁ - ((2 * d₁)⁻¹ * (x - 1)⁻¹) • (edgeIncMatrix G₁ * (edgeIncMatrix G₁)ᵀ)) =
        a₁ • 1 + b₁ • G₁.normLapMatrix + c₁ • allOnesMatrix V₁ := by
    dsimp [S₁₁]
    rw [compl_adjMatrix_of_isRegularOfDegree hG₁,
      edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree hG₁]
    ext u₁ v₁
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply,
      Matrix.of_apply, smul_eq_mul, a₁, b₁, c₁]
    field_simp [hd₁_pos.ne', hd₃_pos.ne', hx1_pos.ne', ha₂_pos.ne']; ring
  have hLHS :
      ((X - 1) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly).eval x =
        (x - 1) ^ G₁.edgeFinset.card * D₂.det *
          ((a₁ + c₁ * n₁) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
              (a₁ + b₁ * normLapEigenvalues G₁ i)) := by
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_one, Matrix.eval_charpoly, hcharmat,
      det_fromBlocks_of_isUnit_right _ _ _ hD₂_unit, hschur₁,
      det_fromBlocks_of_isUnit_right _ _ _ hE_unit, hE_det, hE_inv, hinc_prod]
    have hmul_pow :
        (x - 1) ^ Fintype.card V₁ *
            (D₂.det * ((x - 1) ^ G₁.edgeFinset.card *
              (S₁₁ - ((2 * d₁)⁻¹ * (x - 1)⁻¹) • (edgeIncMatrix G₁ * (edgeIncMatrix G₁)ᵀ)).det)) =
          (x - 1) ^ G₁.edgeFinset.card * D₂.det *
            ((x - 1) ^ Fintype.card V₁ *
              (S₁₁ - ((2 * d₁)⁻¹ * (x - 1)⁻¹) • (edgeIncMatrix G₁ * (edgeIncMatrix G₁)ᵀ)).det) := by
      ring
    rw [hmul_pow, ← Matrix.det_smul, hS₂_smul,
      det_smul_one_add_smul_normLapMatrix_add_smul_allOnes hG₁ a₁ b₁ c₁]
  rw [hLHS, hdetD₂]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C, eval_prod]
  have hprod₂ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (a₂ + b₂ * normLapEigenvalues G₂ i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (x - n₁ / ((r₂ : ℝ) + n₁) - (r₂ : ℝ) / ((r₂ : ℝ) + n₁) * normLapEigenvalues G₂ i) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp [a₂, b₂]; ring
  have hprod₁ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (a₁ + b₁ * normLapEigenvalues G₁ i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          ((x - 1) ^ 2 - (r₁ : ℝ) / d₁ - (1 + (r₁ : ℝ)) / d₁ * (x - 1) +
            (r₁ : ℝ) * normLapEigenvalues G₁ i / (2 * d₁) +
            (r₁ : ℝ) * normLapEigenvalues G₁ i / d₁ * (x - 1)) :=
    Finset.prod_congr rfl fun i _ ↦ by dsimp [a₁, b₁]; ring
  have hcub :
      a₂ * (a₁ + c₁ * n₁) =
        a₂ * a₁ - (n₁ * n₂ * (x - 1) - n₁ * (x - 1) * (n₁ * x + (r₂ : ℝ) * x - n₁)) *
          (d₁ * d₃)⁻¹ := by
    have hc₁_def : c₁ = (x - 1) / d₁ - (x - 1) * n₂ / (d₁ * d₃ * a₂) := rfl
    rw [hc₁_def]
    have h1 : a₂ * (a₁ + ((x - 1) / d₁ - (x - 1) * n₂ / (d₁ * d₃ * a₂)) * n₁) =
        a₂ * a₁ + (a₂ * d₃ * n₁ * (x - 1) - n₁ * n₂ * (x - 1)) / (d₁ * d₃) := by
      field_simp [hd₁_pos.ne', hd₃_pos.ne', ha₂_pos.ne']
    have h2 : a₂ * d₃ = n₁ * x + (r₂ : ℝ) * x - n₁ := by
      dsimp [a₂, d₃]; field_simp [hd₃_pos.ne', hd₃_comm]; ring
    rw [h1, h2, div_eq_mul_inv]; ring
  rw [hprod₂, hprod₁]
  calc (x - 1) ^ G₁.edgeFinset.card *
        (a₂ * ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (x - n₁ / ((r₂ : ℝ) + n₁) - (r₂ : ℝ) / ((r₂ : ℝ) + n₁) * normLapEigenvalues G₂ i)) *
        ((a₁ + c₁ * n₁) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            ((x - 1) ^ 2 - (r₁ : ℝ) / d₁ - (1 + (r₁ : ℝ)) / d₁ * (x - 1) +
              (r₁ : ℝ) * normLapEigenvalues G₁ i / (2 * d₁) +
              (r₁ : ℝ) * normLapEigenvalues G₁ i / d₁ * (x - 1)))
      = (x - 1) ^ G₁.edgeFinset.card *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
            (x - n₁ / ((r₂ : ℝ) + n₁) - (r₂ : ℝ) / ((r₂ : ℝ) + n₁) * normLapEigenvalues G₂ i)) *
          (a₂ * (a₁ + c₁ * n₁)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            ((x - 1) ^ 2 - (r₁ : ℝ) / d₁ - (1 + (r₁ : ℝ)) / d₁ * (x - 1) +
              (r₁ : ℝ) * normLapEigenvalues G₁ i / (2 * d₁) +
              (r₁ : ℝ) * normLapEigenvalues G₁ i / d₁ * (x - 1))) := by ring
    _ = _ := by rw [hcub]

/-- Factored form of `charpoly_normLapMatrix_centralVertexJoin_mul_pow` in terms of
`centralVertexJoinCubic` and `centralVertexJoinQuad`. -/
theorem charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (X - 1) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ G₁.edgeFinset.card *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + Fintype.card V₁)))) *
        centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)) := by
  rw [charpoly_normLapMatrix_centralVertexJoin_mul_pow hG₁ hG₂, centralVertexJoinCubic_def]
  congr 3; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_sub, ← C_add]; congr 2; ring

/-- Normalized Laplacian characteristic polynomial of the central vertex join $G_1 \dot{\vee} G_2$
of an $r_1$-regular graph $G_1$ and an $r_2$-regular graph $G_2$ on nonempty finite vertex sets
when $|V_1| \le |E(G_1)|$. -/
theorem charpoly_normLapMatrix_centralVertexJoin
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcard : Fintype.card V₁ ≤ G₁.edgeFinset.card) :
    (centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁) * normLapEigenvalues G₂ i))) *
        ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) *
            ((X - 1) ^ 2 -
              C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
              C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1)) -
          (C ((Fintype.card V₁ : ℝ) * Fintype.card V₂) * (X - 1) -
              C (Fintype.card V₁ : ℝ) * (X - 1) *
                (C (Fintype.card V₁ : ℝ) * X + C (r₂ : ℝ) * X - C (Fintype.card V₁ : ℝ))) *
            C ((((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1) *
              ((Fintype.card V₁ : ℝ) + r₂))⁻¹)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          ((X - 1) ^ 2 -
            C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
            C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              (2 * ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1))) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1))) := by
  have hmul := charpoly_normLapMatrix_centralVertexJoin_mul_pow hG₁ hG₂
  have hpow : (X - 1 : ℝ[X]) ^ G₁.edgeFinset.card =
      (X - 1) ^ Fintype.card V₁ * (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  have hne : (X - 1 : ℝ[X]) ^ Fintype.card V₁ ≠ 0 :=
    ((by simpa using monic_X_sub_C (1 : ℝ) : (X - 1 : ℝ[X]).Monic).pow _).ne_zero
  rw [hpow] at hmul
  exact mul_left_cancel₀ hne (by linear_combination hmul)

/-- Specialization of `charpoly_normLapMatrix_centralVertexJoin` when `2 ≤ r₁`. -/
theorem charpoly_normLapMatrix_centralVertexJoin_of_two_le
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) (hr₁ : 2 ≤ r₁) :
    (centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁) * normLapEigenvalues G₂ i))) *
        ((X - C ((Fintype.card V₁ : ℝ) / ((r₂ : ℝ) + Fintype.card V₁))) *
            ((X - 1) ^ 2 -
              C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
              C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1)) -
          (C ((Fintype.card V₁ : ℝ) * Fintype.card V₂) * (X - 1) -
              C (Fintype.card V₁ : ℝ) * (X - 1) *
                (C (Fintype.card V₁ : ℝ) * X + C (r₂ : ℝ) * X - C (Fintype.card V₁ : ℝ))) *
            C ((((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1) *
              ((Fintype.card V₁ : ℝ) + r₂))⁻¹)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          ((X - 1) ^ 2 -
            C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) -
            C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              (2 * ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1))) +
            C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) * (X - 1))) :=
  charpoly_normLapMatrix_centralVertexJoin hG₁ hG₂ (card_verts_le_card_edgeFinset_of_two_le hG₁ hr₁)

/-- Factored form of `charpoly_normLapMatrix_centralVertexJoin` in terms of
`centralVertexJoinCubic` and `centralVertexJoinQuad`. -/
theorem charpoly_normLapMatrix_centralVertexJoin_eq_factors
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcard : Fintype.card V₁ ≤ G₁.edgeFinset.card) :
    (centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + Fintype.card V₁)))) *
        centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)) := by
  rw [charpoly_normLapMatrix_centralVertexJoin hG₁ hG₂ hcard, centralVertexJoinCubic_def]
  congr 3; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_sub, ← C_add]; congr 2; ring

end Charpoly

/-! ### 3. Complete Normalized Laplacian Spectrum of $G_1 \dot{\vee} G_2$ -/

section Spectrum

private lemma splits_charpoly_normLapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : H.normLapMatrix.charpoly.Splits := by
  rw [splits_iff_card_roots, roots_charpoly_normLapMatrix, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin, Matrix.charpoly_natDegree_eq_dim]

private lemma splits_mul_pow_charpoly_centralVertexJoin
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    ((X - 1 : ℝ[X]) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly).Splits :=
  ((Splits.of_natDegree_le_one_of_monic (by compute_degree!) (by monicity!)).pow _).mul
    (splits_charpoly_normLapMatrix (centralVertexJoin G₁ G₂))

private lemma ne_zero_mul_pow_charpoly_centralVertexJoin
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (X - 1 : ℝ[X]) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly ≠ 0 :=
  (((by monicity! : (X - 1 : ℝ[X]).Monic).pow _).mul (Matrix.charpoly_monic _)).ne_zero

private lemma nonneg_of_mem_roots_mul_pow_charpoly_centralVertexJoin
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {x : ℝ} (hx : x ∈ ((X - 1 : ℝ[X]) ^ Fintype.card V₁ *
      (centralVertexJoin G₁ G₂).normLapMatrix.charpoly).roots) : 0 ≤ x := by
  rw [roots_mul (ne_zero_mul_pow_charpoly_centralVertexJoin G₁ G₂), Multiset.mem_add] at hx
  rcases hx with hx1 | hx2
  · rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_pow, roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.mem_replicate] at hx1
    linarith [hx1.2]
  · rw [roots_charpoly_normLapMatrix, Multiset.mem_map] at hx2
    obtain ⟨j, -, rfl⟩ := hx2
    exact normLapEigenvalues_nonneg _ j

/-- For any nonempty regular graphs `G₁` and `G₂`, `centralVertexJoinCubic` splits completely into
linear factors over `ℝ`. -/
theorem splits_centralVertexJoinCubic
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).Splits := by
  classical
  refine Splits.of_dvd (splits_mul_pow_charpoly_centralVertexJoin G₁ G₂)
    (ne_zero_mul_pow_charpoly_centralVertexJoin G₁ G₂) ?_
  rw [charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors hG₁ hG₂]
  exact ⟨(X - 1) ^ G₁.edgeFinset.card *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
        (X - C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
          ((r₂ : ℝ) + Fintype.card V₁)))) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
        centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)),
    by ring⟩

/-- `centralVertexJoinCubic` has `3` real roots counted with multiplicity whenever `G₁` and `G₂`
are nonempty regular graphs. -/
theorem card_roots_centralVertexJoinCubic
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).roots.card = 3 := by
  rw [← (splits_centralVertexJoinCubic hG₁ hG₂).natDegree_eq_card_roots,
    natDegree_centralVertexJoinCubic]

/-- `centralVertexJoinReducedQuad` splits completely over `ℝ` whenever `G₁` and `G₂` are nonempty
regular graphs. -/
theorem splits_centralVertexJoinReducedQuad
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).Splits := by
  refine Splits.of_dvd (splits_centralVertexJoinCubic hG₁ hG₂)
    (monic_centralVertexJoinCubic _ _ _ _).ne_zero ?_
  rw [centralVertexJoinCubic_eq_X_mul r₁ r₂ Fintype.card_pos Fintype.card_pos]
  exact ⟨X, mul_comm _ _⟩

/-- `centralVertexJoinReducedQuad` has `2` real roots counted with multiplicity whenever `G₁` and
`G₂` are nonempty regular graphs. -/
theorem card_roots_centralVertexJoinReducedQuad
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).roots.card = 2 := by
  rw [← (splits_centralVertexJoinReducedQuad hG₁ hG₂).natDegree_eq_card_roots,
    natDegree_centralVertexJoinReducedQuad]

/-- For every non-trivial index `i` (`i.val ≠ 0`), `centralVertexJoinQuad` at
`normLapEigenvalues G₁ i` splits completely over `ℝ`. -/
theorem splits_centralVertexJoinQuad
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) :
    (centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).Splits := by
  classical
  have himem : i ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₁) ↦ j.val ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hdvd_prod := Finset.dvd_prod_of_mem
    (fun j ↦ centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ j))
    himem
  refine Splits.of_dvd (splits_mul_pow_charpoly_centralVertexJoin G₁ G₂)
    (ne_zero_mul_pow_charpoly_centralVertexJoin G₁ G₂) (hdvd_prod.trans ?_)
  rw [charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors hG₁ hG₂]
  exact dvd_mul_left _ _

/-- For every non-trivial index `i` (`i.val ≠ 0`), `centralVertexJoinQuad` at
`normLapEigenvalues G₁ i` has `2` real roots counted with multiplicity. -/
theorem card_roots_centralVertexJoinQuad
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) :
    (centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).roots.card = 2 := by
  rw [← (splits_centralVertexJoinQuad hG₁ hG₂ hi).natDegree_eq_card_roots,
    natDegree_centralVertexJoinQuad]

/-- Every root of `centralVertexJoinReducedQuad` on nonempty regular graphs is strictly positive.
-/
theorem pos_of_mem_roots_centralVertexJoinReducedQuad
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) {x : ℝ}
    (hx : x ∈ (centralVertexJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).roots) :
    0 < x := by
  classical
  have hdvd :
      centralVertexJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ ∣
        (X - 1 : ℝ[X]) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly := by
    rw [charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors hG₁ hG₂,
      centralVertexJoinCubic_eq_X_mul r₁ r₂ Fintype.card_pos Fintype.card_pos]
    exact ⟨(X - 1) ^ G₁.edgeFinset.card *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + Fintype.card V₁)))) * X *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)),
      by ring⟩
  have hx_big := Multiset.mem_of_le
    (Polynomial.roots.le_of_dvd (ne_zero_mul_pow_charpoly_centralVertexJoin G₁ G₂) hdvd) hx
  refine lt_of_le_of_ne
    (nonneg_of_mem_roots_mul_pow_charpoly_centralVertexJoin G₁ G₂ hx_big) fun h0 ↦ ?_
  have hev := (mem_roots (monic_centralVertexJoinReducedQuad _ _ _ _).ne_zero).mp hx
  rw [IsRoot.def, ← h0, eval_centralVertexJoinReducedQuad] at hev
  have hn₁ : (1 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast (Fintype.card_pos (α := V₁))
  have hn₂ : (1 : ℝ) ≤ Fintype.card V₂ := by exact_mod_cast (Fintype.card_pos (α := V₂))
  have hr₁ : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁
  have hr₂ : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have hpos : (0 : ℝ) <
      ((Fintype.card V₁ : ℝ) ^ 2 + 2 * Fintype.card V₁ * Fintype.card V₂ +
          Fintype.card V₁ * r₁ - Fintype.card V₁ + Fintype.card V₂ * r₂) /
        (((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1) * ((Fintype.card V₁ : ℝ) + r₂)) :=
    div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))
  linarith

/-- Every root of `centralVertexJoinQuad` at `normLapEigenvalues G₁ i` (`i.val ≠ 0`) on nonempty
regular graphs is strictly positive. -/
theorem pos_of_mem_roots_centralVertexJoinQuad
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) {x : ℝ}
    (hx : x ∈ (centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).roots) : 0 < x := by
  classical
  have himem : i ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₁) ↦ j.val ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hdvd :
      centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i) ∣
        (X - 1 : ℝ[X]) ^ Fintype.card V₁ * (centralVertexJoin G₁ G₂).normLapMatrix.charpoly := by
    refine (Finset.dvd_prod_of_mem
      (fun j ↦ centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
        (normLapEigenvalues G₁ j)) himem).trans ?_
    rw [charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors hG₁ hG₂]
    exact dvd_mul_left _ _
  have hx_big := Multiset.mem_of_le
    (Polynomial.roots.le_of_dvd (ne_zero_mul_pow_charpoly_centralVertexJoin G₁ G₂) hdvd) hx
  refine lt_of_le_of_ne
    (nonneg_of_mem_roots_mul_pow_charpoly_centralVertexJoin G₁ G₂ hx_big) fun h0 ↦ ?_
  have hev := (mem_roots (monic_centralVertexJoinQuad _ _ _ _).ne_zero).mp hx
  have hV₁₂ : 2 ≤ Fintype.card V₁ + Fintype.card V₂ := by
    have := Fintype.card_pos (α := V₁); have := Fintype.card_pos (α := V₂); omega
  rw [centralVertexJoinQuad_eq r₁ _ hV₁₂, IsRoot.def, ← h0] at hev
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add] at hev
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  have hr₁_lt : (r₁ : ℝ) < Fintype.card V₁ := by
    exact_mod_cast (hG₁.degree_eq v₀ ▸ G₁.degree_lt_card_verts v₀)
  have hμ_le : normLapEigenvalues G₁ i ≤ 2 := normLapEigenvalues_le_two G₁ i
  have hr₁_nn : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁
  have hn₂ : (1 : ℝ) ≤ Fintype.card V₂ := by exact_mod_cast (Fintype.card_pos (α := V₂))
  have hpos : (0 : ℝ) <
      (2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
          (r₁ : ℝ) * normLapEigenvalues G₁ i) /
        (2 * ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) :=
    div_pos (by nlinarith) (by linarith)
  linarith

private lemma roots_prod_X_sub_C_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (X - C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : (∏ i ∈ s, (X - C (f i))) ≠ 0 :=
      (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
    rw [Finset.prod_insert ha, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hne), roots_X_sub_C,
      ih, Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons,
      Multiset.singleton_add]

private lemma roots_prod_finset_of_monic {ι : Type*} (s : Finset ι) (P : ι → ℝ[X])
    (hP : ∀ i ∈ s, (P i).Monic) : (∏ i ∈ s, P i).roots = ∑ i ∈ s, (P i).roots := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : P a ≠ 0 := (hP a (Finset.mem_insert_self a s)).ne_zero
    have hs_ne : (∏ i ∈ s, P i) ≠ 0 :=
      (monic_prod_of_monic _ _ fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)).ne_zero
    rw [Finset.prod_insert ha, roots_mul (mul_ne_zero ha_ne hs_ne),
      ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Complete normalized Laplacian eigenvalue multiset of the central vertex join
$G_1 \dot{\vee} G_2$ when `G₁` is `r₁`-regular, `G₂` is `r₂`-regular, both vertex sets are
nonempty, and `Fintype.card V₁ ≤ G₁.edgeFinset.card`. -/
theorem roots_charpoly_normLapMatrix_centralVertexJoin
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcard : Fintype.card V₁ ≤ G₁.edgeFinset.card) :
    (centralVertexJoin G₁ G₂).normLapMatrix.charpoly.roots =
      Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁) (1 : ℝ) +
        (Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0)).val.map
          (fun i ↦ ((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + Fintype.card V₁)) +
        (centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).roots +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)).roots := by
  let P₁ : ℝ[X] := (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁)
  let P₂ : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
    (X - C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
      ((r₂ : ℝ) + Fintype.card V₁)))
  let P₃ : ℝ[X] := centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
  let P₄ : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
    centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)
  have hm₁ : P₁.Monic := (by simpa using monic_X_sub_C (1 : ℝ) : (X - 1 : ℝ[X]).Monic).pow _
  have hm₂ : P₂.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hm₃ : P₃.Monic := monic_centralVertexJoinCubic _ _ _ _
  have hm₄ : P₄.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_centralVertexJoinQuad _ _ _ _
  rw [charpoly_normLapMatrix_centralVertexJoin_eq_factors hG₁ hG₂ hcard]
  change (P₁ * P₂ * P₃ * P₄).roots = _
  rw [roots_mul ((hm₁.mul hm₂ |>.mul hm₃).mul hm₄).ne_zero,
    roots_mul ((hm₁.mul hm₂).mul hm₃).ne_zero, roots_mul (hm₁.mul hm₂).ne_zero]
  have hr₁ : P₁.roots = Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁) (1 : ℝ) := by
    dsimp [P₁]
    rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  rw [hr₁, roots_prod_X_sub_C_finset,
    roots_prod_finset_of_monic _ _ fun _ _ ↦ monic_centralVertexJoinQuad _ _ _ _]

/-- Specialization of `roots_charpoly_normLapMatrix_centralVertexJoin` when `2 ≤ r₁`. -/
theorem roots_charpoly_normLapMatrix_centralVertexJoin_of_two_le
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) (hr₁ : 2 ≤ r₁) :
    (centralVertexJoin G₁ G₂).normLapMatrix.charpoly.roots =
      Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁) (1 : ℝ) +
        (Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0)).val.map
          (fun i ↦ ((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + Fintype.card V₁)) +
        (centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂).roots +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)).roots :=
  roots_charpoly_normLapMatrix_centralVertexJoin hG₁ hG₂
    (card_verts_le_card_edgeFinset_of_two_le hG₁ hr₁)

end Spectrum

/-! ### 4. Benchmark Spectra of $K_{p,p} \dot{\vee} K_2$ and $K_{3,3} \dot{\vee} K_2$ -/

section Examples

private lemma isRegularOfDegree_k2 : (SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro i; fin_cases i <;> decide

private lemma filter_card_fin_two_ne_zero :
    Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0) = {⟨1, by decide⟩} := by
  decide

private lemma normLapEigenvalues_k2_one :
    normLapEigenvalues (SimpleGraph.completeGraph (Fin 2))
      (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))) = 2 := by
  let K₂ := SimpleGraph.completeGraph (Fin 2)
  have hsum := sum_normLapEigenvalues_eq_trace K₂
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  have htr : K₂.normLapMatrix.trace = 2 := by
    rw [K₂.trace_normLapMatrix, Fin.sum_univ_two]
    have hd0 : K₂.degree 0 = 1 := isRegularOfDegree_k2 0
    have hd1 : K₂.degree 1 = 1 := isRegularOfDegree_k2 1
    simp [hd0, hd1]; norm_num
  have hz : normLapEigenvalues K₂ ⟨0, by decide⟩ = 0 := normLapEigenvalues_zero K₂ (by decide)
  rw [huniv, Finset.sum_pair (by decide), htr, hz, zero_add] at hsum
  exact hsum

private lemma isRegularOfDegree_kpp (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  rintro (u | u)
  · rw [← (completeBipartiteGraph (Fin p) (Fin p)).card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    have hset : ({w : Fin p ⊕ Fin p |
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inl u) w} :
        Finset (Fin p ⊕ Fin p)) = Finset.univ.map Function.Embedding.inr := by ext (_ | _) <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [← (completeBipartiteGraph (Fin p) (Fin p)).card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    have hset : ({w : Fin p ⊕ Fin p |
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inr u) w} :
        Finset (Fin p ⊕ Fin p)) = Finset.univ.map Function.Embedding.inl := by ext (_ | _) <;> simp
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_verts_kpp (p : ℕ) : Fintype.card (Fin p ⊕ Fin p) = 2 * p := by
  rw [Fintype.card_sum, Fintype.card_fin]; omega

private lemma card_edgeFinset_kpp (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card = p ^ 2 := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree (isRegularOfDegree_kpp p)
  rw [card_verts_kpp] at h2; nlinarith

private lemma charpoly_adjMatrix_kpp_real {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly =
      (X - C (p : ℝ)) * X ^ (2 * p - 2) * (X - C (-(p : ℝ))) := by
  let G := completeBipartiteGraph (Fin p) (Fin p)
  have hmap : ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1
    ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, SimpleGraph.charpoly_adjMatrix_completeBipartiteGraph_int hp hp,
    show p + p - 2 = 2 * p - 2 by omega]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    eq_intCast]
  push_cast
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← C_eq_natCast, C_neg]; ring

private lemma multiset_nonzero_normLapEigenvalues_kpp {p : ℕ} (hp : 1 ≤ p) :
    (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) =
      Multiset.replicate (2 * p - 2) (1 : ℝ) + {(2 : ℝ)} := by
  let G := completeBipartiteGraph (Fin p) (Fin p)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_pos : 0 < Fintype.card (Fin p ⊕ Fin p) := by rw [card_verts_kpp]; omega
  let i₀ : Fin (Fintype.card (Fin p ⊕ Fin p)) := ⟨0, hcard_pos⟩
  have hfilt : Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0) = Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, i₀,
      Fin.ext_iff, and_true]
  have hall_lhs :
      (Finset.univ : Finset (Fin (Fintype.card (Fin p ⊕ Fin p)))).val.map (normLapEigenvalues G) =
        (0 : ℝ) ::ₘ
          (Finset.univ.filter
            (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
            (normLapEigenvalues G) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀)]
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem (Finset.notMem_erase i₀ _),
      Multiset.map_cons, normLapEigenvalues_zero G hcard_pos, hfilt]
  have hadj_roots :
      (G.adjMatrix ℝ).charpoly.roots =
        {(p : ℝ)} + Multiset.replicate (2 * p - 2) (0 : ℝ) + {-(p : ℝ)} := by
    rw [charpoly_adjMatrix_kpp_real hp]
    have h1 : (X - C (p : ℝ)) * X ^ (2 * p - 2) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ X_ne_zero)
    rw [roots_mul (mul_ne_zero h1 (X_sub_C_ne_zero _)),
      roots_mul h1, roots_X_sub_C, roots_pow, roots_X, roots_X_sub_C, Multiset.nsmul_singleton]
  have hall_rhs :
      (Finset.univ : Finset (Fin (Fintype.card (Fin p ⊕ Fin p)))).val.map (normLapEigenvalues G) =
        (0 : ℝ) ::ₘ (Multiset.replicate (2 * p - 2) (1 : ℝ) + {(2 : ℝ)}) := by
    have hfun : normLapEigenvalues G = (fun x : ℝ ↦ 1 - x / (p : ℝ)) ∘ G.adjEigenvalues :=
      funext fun i ↦ normLapEigenvalues_of_isRegularOfDegree (isRegularOfDegree_kpp p) hp i
    rw [hfun, ← Multiset.map_map, ← G.roots_charpoly_adjMatrix_real, hadj_roots]
    simp [hp_ne, div_self, sub_neg_eq_add, one_add_one_eq_two, Multiset.singleton_add]
  exact (Multiset.cons_inj_right _).mp (hall_lhs.symm.trans hall_rhs)

private lemma centralVertexJoinReducedQuad_kpp_k2 (p : ℕ) :
    centralVertexJoinReducedQuad (2 * p) 2 p 1 =
      C ((4 * (p : ℝ) ^ 2 + 4 * p + 1)⁻¹) *
        (C (4 * (p : ℝ) ^ 2 + 4 * p + 1) * X ^ 2 -
          C (10 * (p : ℝ) ^ 2 + 11 * p + 3) * X + C (6 * (p : ℝ) ^ 2 + 6 * p + 2)) := by
  have hd : 4 * (p : ℝ) ^ 2 + 4 * p + 1 ≠ 0 := by
    rw [show 4 * (p : ℝ) ^ 2 + 4 * p + 1 = (2 * (p : ℝ) + 1) ^ 2 by ring]; positivity
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  rw [eval_centralVertexJoinReducedQuad]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  rw [show ((2 * (p : ℝ) + 2 - 1) * (2 * (p : ℝ) + 1)) = 4 * (p : ℝ) ^ 2 + 4 * p + 1 by ring]
  field_simp [hd]; ring

private lemma centralVertexJoinQuad_kpp_k2_two (p : ℕ) :
    centralVertexJoinQuad (2 * p) 2 p 2 =
      C ((4 * (p : ℝ) + 2)⁻¹) *
        (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X + C (2 * (p : ℝ) + 4)) := by
  have hd : 4 * (p : ℝ) + 2 ≠ 0 := by positivity
  have hd2 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  rw [eval_centralVertexJoinQuad]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 * (p : ℝ) + 2 - 1) = 2 * (p : ℝ) + 1 by ring]
  field_simp [hd, hd2]; ring

private lemma centralVertexJoinQuad_kpp_k2_one (p : ℕ) :
    centralVertexJoinQuad (2 * p) 2 p 1 =
      C ((4 * (p : ℝ) + 2)⁻¹) *
        (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X + C (3 * (p : ℝ) + 4)) := by
  have hd : 4 * (p : ℝ) + 2 ≠ 0 := by positivity
  have hd2 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  rw [eval_centralVertexJoinQuad]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 * (p : ℝ) + 2 - 1) = 2 * (p : ℝ) + 1 by ring]
  field_simp [hd, hd2]; ring

/-- Normalized Laplacian characteristic polynomial of $K_{p,p} \dot{\vee} K_2$ for $p \ge 2$. -/
theorem charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph
    {p : ℕ} (hp : 2 ≤ p) :
    (centralVertexJoin
        (completeBipartiteGraph (Fin p) (Fin p))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly =
      (X - 1) ^ (p ^ 2 - 2 * p) *
        (X - C ((2 * (p : ℝ) + 2) / (2 * p + 1))) *
        (X * (C ((4 * (p : ℝ) ^ 2 + 4 * p + 1)⁻¹) *
          (C (4 * (p : ℝ) ^ 2 + 4 * p + 1) * X ^ 2 -
            C (10 * (p : ℝ) ^ 2 + 11 * p + 3) * X + C (6 * (p : ℝ) ^ 2 + 6 * p + 2)))) *
        ((C ((4 * (p : ℝ) + 2)⁻¹) *
            (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X + C (2 * (p : ℝ) + 4))) *
          (C ((4 * (p : ℝ) + 2)⁻¹) *
            (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X + C (3 * (p : ℝ) + 4))) ^
              (2 * p - 2)) := by
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hcard := card_verts_le_card_edgeFinset_of_two_le (isRegularOfDegree_kpp p) hp
  rw [charpoly_normLapMatrix_centralVertexJoin_eq_factors (isRegularOfDegree_kpp p)
      isRegularOfDegree_k2 hcard]
  have hprod₂ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0),
          (X - C (((Fintype.card (Fin p ⊕ Fin p) : ℝ) +
              (1 : ℕ) * normLapEigenvalues (SimpleGraph.completeGraph (Fin 2)) i) /
            ((1 : ℕ) + Fintype.card (Fin p ⊕ Fin p))))) =
        X - C ((2 * (p : ℝ) + 2) / (2 * p + 1)) := by
    rw [filter_card_fin_two_ne_zero, Finset.prod_singleton, normLapEigenvalues_k2_one,
      card_verts_kpp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    congr 2; ring
  have hprod₁ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
          centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
            (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)) =
        (C ((4 * (p : ℝ) + 2)⁻¹) *
            (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X + C (2 * (p : ℝ) + 4))) *
          (C ((4 * (p : ℝ) + 2)⁻¹) *
            (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X + C (3 * (p : ℝ) + 4))) ^
              (2 * p - 2) := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i ↦ centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
        (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)) =
        centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p ∘
          normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) from rfl,
      ← Multiset.map_map, multiset_nonzero_normLapEigenvalues_kpp (by omega),
      card_verts_kpp, Fintype.card_fin, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_singleton,
      Multiset.prod_singleton, centralVertexJoinQuad_kpp_k2_one,
      centralVertexJoinQuad_kpp_k2_two, mul_comm]
  rw [hprod₂, hprod₁, card_edgeFinset_kpp, card_verts_kpp, Fintype.card_fin,
    centralVertexJoinCubic_eq_X_mul p 1 (by omega) (by decide),
    centralVertexJoinReducedQuad_kpp_k2]

/-- The quadratic $(4 p^2 + 4 p + 1) X^2 - (10 p^2 + 11 p + 3) X + (6 p^2 + 6 p + 2)$ appearing in
the spectrum of $K_{p,p} \dot{\vee} K_2$ has `2` real roots counted with multiplicity for all
$p \ge 1$. -/
theorem card_roots_centralVertexJoin_kpp_k2_quad_one {p : ℕ} (hp : 1 ≤ p) :
    (C (4 * (p : ℝ) ^ 2 + 4 * p + 1) * X ^ 2 -
        C (10 * (p : ℝ) ^ 2 + 11 * p + 3) * X +
        C (6 * (p : ℝ) ^ 2 + 6 * p + 2)).roots.card = 2 := by
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hc : (4 * (p : ℝ) ^ 2 + 4 * p + 1)⁻¹ ≠ 0 := by
    rw [show 4 * (p : ℝ) ^ 2 + 4 * p + 1 = (2 * (p : ℝ) + 1) ^ 2 by ring]; positivity
  have hcard := card_roots_centralVertexJoinReducedQuad (isRegularOfDegree_kpp p)
    isRegularOfDegree_k2
  rw [card_verts_kpp, Fintype.card_fin, centralVertexJoinReducedQuad_kpp_k2,
    roots_C_mul _ hc] at hcard
  exact hcard

/-- The quadratic $(4 p + 2) X^2 - (6 p + 6) X + (2 p + 4)$ appearing in the spectrum of
$K_{p,p} \dot{\vee} K_2$ has `2` real roots counted with multiplicity for all $p \ge 1$. -/
theorem card_roots_centralVertexJoin_kpp_k2_quad_two {p : ℕ} (hp : 1 ≤ p) :
    (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X +
        C (2 * (p : ℝ) + 4)).roots.card = 2 := by
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hmem : (2 : ℝ) ∈
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) := by
    rw [multiset_nonzero_normLapEigenvalues_kpp hp]; simp
  obtain ⟨i, hi_mem, hi_eq⟩ := Multiset.mem_map.mp hmem
  have hi : i.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hi_mem)).2
  have hcard := card_roots_centralVertexJoinQuad (isRegularOfDegree_kpp p) isRegularOfDegree_k2 hi
  have hc : (4 * (p : ℝ) + 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [hi_eq, card_verts_kpp, Fintype.card_fin, centralVertexJoinQuad_kpp_k2_two,
    roots_C_mul _ hc] at hcard
  exact hcard

/-- The quadratic $(4 p + 2) X^2 - (8 p + 6) X + (3 p + 4)$ appearing in the spectrum of
$K_{p,p} \dot{\vee} K_2$ has `2` real roots counted with multiplicity for all $p \ge 2$. -/
theorem card_roots_centralVertexJoin_kpp_k2_quad_three {p : ℕ} (hp : 2 ≤ p) :
    (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X +
        C (3 * (p : ℝ) + 4)).roots.card = 2 := by
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hmem : (1 : ℝ) ∈
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) := by
    rw [multiset_nonzero_normLapEigenvalues_kpp (by omega)]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  obtain ⟨i, hi_mem, hi_eq⟩ := Multiset.mem_map.mp hmem
  have hi : i.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hi_mem)).2
  have hcard := card_roots_centralVertexJoinQuad (isRegularOfDegree_kpp p) isRegularOfDegree_k2 hi
  have hc : (4 * (p : ℝ) + 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [hi_eq, card_verts_kpp, Fintype.card_fin, centralVertexJoinQuad_kpp_k2_one,
    roots_C_mul _ hc] at hcard
  exact hcard

/-- Complete normalized Laplacian eigenvalue multiset of $K_{p,p} \dot{\vee} K_2$ for $p \ge 2$:
`0`, `(2 p + 2) / (2 p + 1)`, `1` with multiplicity `p ^ 2 - 2 p`, the `2` roots of
`(4 p ^ 2 + 4 p + 1) X ^ 2 - (10 p ^ 2 + 11 p + 3) X + (6 p ^ 2 + 6 p + 2)`, the `2` roots of
`(4 p + 2) X ^ 2 - (6 p + 6) X + (2 p + 4)`, and `(2 p - 2)` copies of the `2` roots of
`(4 p + 2) X ^ 2 - (8 p + 6) X + (3 p + 4)`. -/
theorem roots_charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph
    {p : ℕ} (hp : 2 ≤ p) :
    (centralVertexJoin
        (completeBipartiteGraph (Fin p) (Fin p))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {((2 * (p : ℝ) + 2) / (2 * p + 1))} +
        Multiset.replicate (p ^ 2 - 2 * p) (1 : ℝ) +
        (C (4 * (p : ℝ) ^ 2 + 4 * p + 1) * X ^ 2 -
          C (10 * (p : ℝ) ^ 2 + 11 * p + 3) * X +
          C (6 * (p : ℝ) ^ 2 + 6 * p + 2)).roots +
        (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X +
          C (2 * (p : ℝ) + 4)).roots +
        (2 * p - 2) •
          (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X +
            C (3 * (p : ℝ) + 4)).roots := by
  let _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  rw [roots_charpoly_normLapMatrix_centralVertexJoin_of_two_le (isRegularOfDegree_kpp p)
      isRegularOfDegree_k2 hp]
  have hmap₂ :
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0)).val.map
          (fun i ↦ ((Fintype.card (Fin p ⊕ Fin p) : ℝ) +
              (1 : ℕ) * normLapEigenvalues (SimpleGraph.completeGraph (Fin 2)) i) /
            ((1 : ℕ) + Fintype.card (Fin p ⊕ Fin p))) =
        {((2 * (p : ℝ) + 2) / (2 * p + 1))} := by
    rw [filter_card_fin_two_ne_zero, Finset.singleton_val, Multiset.map_singleton,
      normLapEigenvalues_k2_one, card_verts_kpp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    congr 1; ring
  have hc_red : (4 * (p : ℝ) ^ 2 + 4 * p + 1)⁻¹ ≠ 0 := by
    rw [show 4 * (p : ℝ) ^ 2 + 4 * p + 1 = (2 * (p : ℝ) + 1) ^ 2 by ring]; positivity
  have hc_q : (4 * (p : ℝ) + 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hcub :
      (centralVertexJoinCubic (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p 1).roots =
        {(0 : ℝ)} +
          (C (4 * (p : ℝ) ^ 2 + 4 * p + 1) * X ^ 2 -
            C (10 * (p : ℝ) ^ 2 + 11 * p + 3) * X +
            C (6 * (p : ℝ) ^ 2 + 6 * p + 2)).roots := by
    rw [card_verts_kpp, Fintype.card_fin, roots_centralVertexJoinCubic p 1 (by omega) (by decide),
      centralVertexJoinReducedQuad_kpp_k2, roots_C_mul _ hc_red]
  have hsum₁ :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
          (centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
            (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)).roots) =
        (C (4 * (p : ℝ) + 2) * X ^ 2 - C (6 * (p : ℝ) + 6) * X +
            C (2 * (p : ℝ) + 4)).roots +
          (2 * p - 2) •
            (C (4 * (p : ℝ) + 2) * X ^ 2 - C (8 * (p : ℝ) + 6) * X +
              C (3 * (p : ℝ) + 4)).roots := by
    rw [Finset.sum_eq_multiset_sum,
      show (fun i ↦
          (centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
            (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)).roots) =
        (fun μ ↦
          (centralVertexJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p μ).roots) ∘
          normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) from rfl,
      ← Multiset.map_map, multiset_nonzero_normLapEigenvalues_kpp (by omega),
      card_verts_kpp, Fintype.card_fin, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.sum_replicate, Multiset.map_singleton,
      Multiset.sum_singleton, centralVertexJoinQuad_kpp_k2_one,
      centralVertexJoinQuad_kpp_k2_two, roots_C_mul _ hc_q, roots_C_mul _ hc_q, add_comm]
  rw [hmap₂, hcub, hsum₁, card_edgeFinset_kpp, card_verts_kpp]; abel

/-- Normalized Laplacian characteristic polynomial of $K_{3,3} \dot{\vee} K_2$. -/
theorem charpoly_normLapMatrix_centralVertexJoin_k33_k2 :
    (centralVertexJoin
        (completeBipartiteGraph (Fin 3) (Fin 3))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly =
      (X - 1) ^ 3 * (X - C (8 / 7 : ℝ)) *
        (X * (C ((49 : ℝ)⁻¹) * (49 * X ^ 2 - 126 * X + 74))) *
        ((C ((14 : ℝ)⁻¹) * (14 * X ^ 2 - 24 * X + 10)) *
          (C ((14 : ℝ)⁻¹) * (14 * X ^ 2 - 30 * X + 13)) ^ 4) := by
  have h :=
    charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph
      (p := 3) (by decide)
  norm_num at h ⊢; exact h

/-- First quadratic factor $49 X^2 - 126 X + 74$ of $K_{3,3} \dot{\vee} K_2$ has `2` real roots
counted with multiplicity. -/
theorem card_roots_centralVertexJoin_k33_k2_quad_one :
    (49 * X ^ 2 - 126 * X + 74 : ℝ[X]).roots.card = 2 := by
  have h := card_roots_centralVertexJoin_kpp_k2_quad_one (p := 3) (by decide)
  norm_num at h ⊢; exact h

/-- Second quadratic factor $14 X^2 - 24 X + 10$ of $K_{3,3} \dot{\vee} K_2$ has `2` real roots
counted with multiplicity. -/
theorem card_roots_centralVertexJoin_k33_k2_quad_two :
    (14 * X ^ 2 - 24 * X + 10 : ℝ[X]).roots.card = 2 := by
  have h := card_roots_centralVertexJoin_kpp_k2_quad_two (p := 3) (by decide)
  norm_num at h ⊢; exact h

/-- Third quadratic factor $14 X^2 - 30 X + 13$ of $K_{3,3} \dot{\vee} K_2$ has `2` real roots
counted with multiplicity. -/
theorem card_roots_centralVertexJoin_k33_k2_quad_three :
    (14 * X ^ 2 - 30 * X + 13 : ℝ[X]).roots.card = 2 := by
  have h := card_roots_centralVertexJoin_kpp_k2_quad_three (p := 3) (by decide)
  norm_num at h ⊢; exact h

/-- Complete normalized Laplacian eigenvalue multiset of $K_{3,3} \dot{\vee} K_2$:
`0`, `8 / 7`, `1` with multiplicity `3`, the `2` roots of `49 X ^ 2 - 126 X + 74`, the `2` roots of
`14 X ^ 2 - 24 X + 10`, and `4` copies of the `2` roots of `14 X ^ 2 - 30 X + 13`. -/
theorem roots_charpoly_normLapMatrix_centralVertexJoin_k33_k2 :
    (centralVertexJoin
        (completeBipartiteGraph (Fin 3) (Fin 3))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {(8 / 7 : ℝ)} + Multiset.replicate 3 (1 : ℝ) +
        (49 * X ^ 2 - 126 * X + 74 : ℝ[X]).roots +
        (14 * X ^ 2 - 24 * X + 10 : ℝ[X]).roots +
        4 • (14 * X ^ 2 - 30 * X + 13 : ℝ[X]).roots := by
  have h :=
    roots_charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph
      (p := 3) (by decide)
  norm_num at h ⊢; exact h

end Examples

end Papers.arxiv_2105_05368
