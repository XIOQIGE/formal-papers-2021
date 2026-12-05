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

/-!
# Normalized Laplacian Spectrum of the Central Edge Join of Regular Graphs

This module formalizes under standard Lean axioms the normalized Laplacian characteristic
polynomial and complete normalized Laplacian eigenvalue multiset of the central edge join
$G_1 \veebar G_2$ (`centralEdgeJoin G₁ G₂`) of two regular finite simple graphs, together with
the closed-form benchmark family $K_{p,p} \veebar K_2$ and its specialization $K_{3,3} \veebar K_2$.

## Main declarations

- **Auxiliary polynomials (`Papers.arxiv_2105_05368`)**: `centralEdgeJoinQuad`,
  `centralEdgeJoinQuartic`, `centralEdgeJoinReducedQuad`, `centralEdgeJoinCubic`,
  `eval_one_centralEdgeJoinQuartic`, `eval_zero_centralEdgeJoinQuartic`,
  `centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad`,
  `centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic`.
- **Characteristic polynomial (`Papers.arxiv_2105_05368`)**:
  `charpoly_normLapMatrix_centralEdgeJoin_mul_pow`,
  `charpoly_normLapMatrix_centralEdgeJoin`,
  `charpoly_normLapMatrix_centralEdgeJoin_of_le`.
- **Normalized Laplacian spectrum (`Papers.arxiv_2105_05368`)**:
  `splits_centralEdgeJoinQuartic`, `card_roots_centralEdgeJoinQuartic`,
  `splits_centralEdgeJoinCubic`, `card_roots_centralEdgeJoinCubic`,
  `splits_centralEdgeJoinReducedQuad`, `card_roots_centralEdgeJoinReducedQuad`,
  `splits_centralEdgeJoinQuad`, `card_roots_centralEdgeJoinQuad`,
  `roots_centralEdgeJoinCubic_eq`, `roots_centralEdgeJoinQuartic_eq`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_of_le`.
- **Benchmark examples $K_{p,p} \veebar K_2$ and $K_{3,3} \veebar K_2$
  (`Papers.arxiv_2105_05368`)**: `centralEdgeJoinBipartiteCubic`,
  `centralEdgeJoinBipartiteQuadTwo`, `centralEdgeJoinBipartiteQuadOne`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo_of_two_le`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo`.

## Source correspondence

Corresponds to Section 4 (second part, lines 350–493) of `arXiv:2105.05368v1`
(`normalisedcentralfinal.tex`):
- **Section 4, Theorem 4.3 (lines 351–479)**: `centralEdgeJoinQuad`, `centralEdgeJoinQuartic`,
  `centralEdgeJoinCubic`, `charpoly_normLapMatrix_centralEdgeJoin_mul_pow`,
  `charpoly_normLapMatrix_centralEdgeJoin`, `charpoly_normLapMatrix_centralEdgeJoin_of_le`.
- **Section 4, Corollary 4.4 (lines 481–489)**: `splits_centralEdgeJoinQuartic`,
  `card_roots_centralEdgeJoinQuartic`, `splits_centralEdgeJoinQuad`,
  `card_roots_centralEdgeJoinQuad`, `roots_charpoly_normLapMatrix_centralEdgeJoin`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_of_le`.
- **Section 4, Example 4.2 (lines 490–493)**: `centralEdgeJoinBipartiteCubic`,
  `centralEdgeJoinBipartiteQuadTwo`, `centralEdgeJoinBipartiteQuadOne`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo_of_two_le`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo`,
  `charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo`,
  `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo`.

-/

@[expose] public section

open Finset Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2105_05368

/-! ### 1. Auxiliary Polynomials for the Central Edge Join Spectrum -/

section AuxPolynomials

private lemma monic_X_sq_add_C_mul_X_add_C (b c : ℝ) :
    (X ^ 2 + C b * X + C c : ℝ[X]).Monic := by
  have h1 : (X ^ 2 + (C b * X + C c) : ℝ[X]).Monic := monic_X_pow_add <|
    (degree_add_le _ _).trans_lt <| max_lt_iff.mpr
      ⟨(degree_C_mul_X_le b).trans_lt (by decide), degree_C_le.trans_lt (by decide)⟩
  simpa only [add_assoc] using h1

private lemma natDegree_X_sq_add_C_mul_X_add_C (b c : ℝ) :
    (X ^ 2 + C b * X + C c : ℝ[X]).natDegree = 2 := by
  have h1 : (X ^ 2 + (C b * X + C c) : ℝ[X]).natDegree = 2 := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      exact (degree_add_le _ _).trans_lt <| max_lt_iff.mpr
        ⟨(degree_C_mul_X_le b).trans_lt (by decide), degree_C_le.trans_lt (by decide)⟩
  simpa only [add_assoc] using h1

/-- Monic quadratic factor
$(X - 1)^2 + \frac{-1 - r_1 + r_1 \mu}{n_1 - 1}(X - 1) -
  \frac{2 r_1 - r_1 \mu}{(n_1 - 1)(n_2 + 2)}$
associated to a normalized Laplacian eigenvalue $\mu$ of an $r_1$-regular graph $G_1$ in the
normalized Laplacian characteristic polynomial of `centralEdgeJoin G₁ G₂`. -/
noncomputable def centralEdgeJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) : ℝ[X] :=
  (X - 1) ^ 2 + C ((-1 - (r₁ : ℝ) + r₁ * μ) / ((n₁ : ℝ) - 1)) * (X - 1) -
    C ((2 * (r₁ : ℝ) - r₁ * μ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)))

/-- Definitional expansion of `centralEdgeJoinQuad`. -/
theorem centralEdgeJoinQuad_def (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    centralEdgeJoinQuad n₁ n₂ r₁ μ =
      (X - 1) ^ 2 + C ((-1 - (r₁ : ℝ) + r₁ * μ) / ((n₁ : ℝ) - 1)) * (X - 1) -
        C ((2 * (r₁ : ℝ) - r₁ * μ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2))) := rfl

@[simp, grind =]
theorem eval_centralEdgeJoinQuad (n₁ n₂ r₁ : ℕ) (μ x : ℝ) :
    (centralEdgeJoinQuad n₁ n₂ r₁ μ).eval x =
      (x - 1) ^ 2 + ((-1 - (r₁ : ℝ) + r₁ * μ) / ((n₁ : ℝ) - 1)) * (x - 1) -
        (2 * (r₁ : ℝ) - r₁ * μ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) := by
  simp [centralEdgeJoinQuad_def]

/-- Standard-basis expansion of `centralEdgeJoinQuad` in powers of `X`. -/
theorem centralEdgeJoinQuad_eq_X_sq_add (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    centralEdgeJoinQuad n₁ n₂ r₁ μ =
      X ^ 2 + C (((-1 - (r₁ : ℝ) + r₁ * μ) / ((n₁ : ℝ) - 1)) - 2) * X +
        C (1 - ((-1 - (r₁ : ℝ) + r₁ * μ) / ((n₁ : ℝ) - 1)) -
          (2 * (r₁ : ℝ) - r₁ * μ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2))) := by
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuad, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

theorem monic_centralEdgeJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    (centralEdgeJoinQuad n₁ n₂ r₁ μ).Monic := by
  rw [centralEdgeJoinQuad_eq_X_sq_add]; exact monic_X_sq_add_C_mul_X_add_C _ _

@[simp]
theorem natDegree_centralEdgeJoinQuad (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    (centralEdgeJoinQuad n₁ n₂ r₁ μ).natDegree = 2 := by
  rw [centralEdgeJoinQuad_eq_X_sq_add]; exact natDegree_X_sq_add_C_mul_X_add_C _ _

theorem centralEdgeJoinQuad_ne_zero (n₁ n₂ r₁ : ℕ) (μ : ℝ) :
    centralEdgeJoinQuad n₁ n₂ r₁ μ ≠ 0 :=
  (monic_centralEdgeJoinQuad n₁ n₂ r₁ μ).ne_zero

/-- Monic quartic polynomial
$\left((X - 1)^2 + \frac{n_1 - 1 - r_1}{n_1 - 1}(X - 1) - \frac{2 r_1}{(n_1 - 1)(n_2 + 2)}\right)
 \left(\left(X - \frac{m_1}{r_2 + m_1}\right)(X - 1) - \frac{n_2 m_1}{(n_2 + 2)(r_2 + m_1)}\right)
 - \frac{n_2 r_1^2 n_1}{(n_1 - 1)(n_2 + 2)^2 (r_2 + m_1)}$
governing the trivial-eigenspace block in the normalized Laplacian characteristic polynomial of
`centralEdgeJoin G₁ G₂`. -/
noncomputable def centralEdgeJoinQuartic (n₁ n₂ r₁ r₂ m₁ : ℕ) : ℝ[X] :=
  ((X - 1) ^ 2 + C (((n₁ : ℝ) - 1 - r₁) / ((n₁ : ℝ) - 1)) * (X - 1) -
      C (2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)))) *
    ((X - C ((m₁ : ℝ) / ((r₂ : ℝ) + m₁))) * (X - 1) -
      C ((n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))) -
    C ((n₂ : ℝ) * (r₁ : ℝ) ^ 2 * n₁ /
      (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2) ^ 2 * ((r₂ : ℝ) + m₁)))

/-- Definitional expansion of `centralEdgeJoinQuartic`. -/
theorem centralEdgeJoinQuartic_def (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁ =
      ((X - 1) ^ 2 + C (((n₁ : ℝ) - 1 - r₁) / ((n₁ : ℝ) - 1)) * (X - 1) -
          C (2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)))) *
        ((X - C ((m₁ : ℝ) / ((r₂ : ℝ) + m₁))) * (X - 1) -
          C ((n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))) -
        C ((n₂ : ℝ) * (r₁ : ℝ) ^ 2 * n₁ /
          (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2) ^ 2 * ((r₂ : ℝ) + m₁))) := rfl

@[simp, grind =]
theorem eval_centralEdgeJoinQuartic (n₁ n₂ r₁ r₂ m₁ : ℕ) (x : ℝ) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).eval x =
      (((x - 1) ^ 2 + (((n₁ : ℝ) - 1 - r₁) / ((n₁ : ℝ) - 1)) * (x - 1) -
          2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2))) *
        ((x - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (x - 1) -
          (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))) -
        (n₂ : ℝ) * (r₁ : ℝ) ^ 2 * n₁ /
          (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2) ^ 2 * ((r₂ : ℝ) + m₁)) := by
  simp [centralEdgeJoinQuartic_def]

private lemma centralEdgeJoinQuartic_exists_quad_form (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    ∃ b₁ c₁ b₂ c₂ c₀ : ℝ, centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁ =
      (X ^ 2 + C b₁ * X + C c₁) * (X ^ 2 + C b₂ * X + C c₂) - C c₀ := by
  let a₁ : ℝ := ((n₁ : ℝ) - 1 - r₁) / ((n₁ : ℝ) - 1)
  let d₁ : ℝ := 2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2))
  let a₂ : ℝ := (m₁ : ℝ) / ((r₂ : ℝ) + m₁)
  let d₂ : ℝ := (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁))
  let c₀ : ℝ := (n₂ : ℝ) * (r₁ : ℝ) ^ 2 * n₁ /
    (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2) ^ 2 * ((r₂ : ℝ) + m₁))
  refine ⟨a₁ - 2, 1 - a₁ - d₁, -1 - a₂, a₂ - d₂, c₀, eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_⟩
  simp only [eval_centralEdgeJoinQuartic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  dsimp [a₁, d₁, a₂, d₂, c₀]; ring

theorem monic_centralEdgeJoinQuartic (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).Monic := by
  obtain ⟨b₁, c₁, b₂, c₂, c₀, hq⟩ := centralEdgeJoinQuartic_exists_quad_form n₁ n₂ r₁ r₂ m₁
  have hm := (monic_X_sq_add_C_mul_X_add_C b₁ c₁).mul (monic_X_sq_add_C_mul_X_add_C b₂ c₂)
  have hdeg : ((X ^ 2 + C b₁ * X + C c₁) * (X ^ 2 + C b₂ * X + C c₂)).natDegree = 4 := by
    rw [(monic_X_sq_add_C_mul_X_add_C b₁ c₁).natDegree_mul (monic_X_sq_add_C_mul_X_add_C b₂ c₂),
      natDegree_X_sq_add_C_mul_X_add_C, natDegree_X_sq_add_C_mul_X_add_C]
  rw [hq]
  refine hm.sub_of_left (degree_C_le.trans_lt ?_)
  rw [degree_eq_natDegree hm.ne_zero, hdeg]; decide

@[simp]
theorem natDegree_centralEdgeJoinQuartic (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).natDegree = 4 := by
  obtain ⟨b₁, c₁, b₂, c₂, c₀, hq⟩ := centralEdgeJoinQuartic_exists_quad_form n₁ n₂ r₁ r₂ m₁
  rw [hq, sub_eq_add_neg, ← C_neg, natDegree_add_C,
    (monic_X_sq_add_C_mul_X_add_C b₁ c₁).natDegree_mul (monic_X_sq_add_C_mul_X_add_C b₂ c₂),
    natDegree_X_sq_add_C_mul_X_add_C, natDegree_X_sq_add_C_mul_X_add_C]

theorem centralEdgeJoinQuartic_ne_zero (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁ ≠ 0 :=
  (monic_centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).ne_zero

/-- Whenever $2 m_1 = n_1 r_1$, $1$ is a root of `centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁`. -/
theorem eval_one_centralEdgeJoinQuartic {n₁ n₂ r₁ r₂ m₁ : ℕ} (h2m₁ : 2 * m₁ = n₁ * r₁) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).eval 1 = 0 := by
  have hm : 2 * (m₁ : ℝ) = (n₁ : ℝ) * r₁ := by exact_mod_cast h2m₁
  rw [eval_centralEdgeJoinQuartic]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_sub, neg_mul_neg]
  rw [div_mul_div_comm,
    show (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) * (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)) =
      ((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2) ^ 2 * ((r₂ : ℝ) + m₁) by ring,
    show 2 * (r₁ : ℝ) * ((n₂ : ℝ) * m₁) = (n₂ : ℝ) * (r₁ : ℝ) ^ 2 * n₁ by
      linear_combination (n₂ : ℝ) * (r₁ : ℝ) * hm,
    sub_self]

/-- Whenever $n_1 \ge 2$, $r_2 + m_1 > 0$, and $2 m_1 = n_1 r_1$, $0$ is a root of
`centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁`. -/
theorem eval_zero_centralEdgeJoinQuartic {n₁ n₂ r₁ r₂ m₁ : ℕ}
    (hn₁ : 2 ≤ n₁) (hmr : 0 < r₂ + m₁) (h2m₁ : 2 * m₁ = n₁ * r₁) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).eval 0 = 0 := by
  have hn₁_ne : (n₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hn₂_ne : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  have hmr_ne : (r₂ : ℝ) + m₁ ≠ 0 := (by exact_mod_cast hmr : (0 : ℝ) < (r₂ : ℝ) + m₁).ne'
  have hm : 2 * (m₁ : ℝ) = (n₁ : ℝ) * r₁ := by exact_mod_cast h2m₁
  rw [eval_centralEdgeJoinQuartic]; field_simp [hn₁_ne, hn₂_ne, hmr_ne]
  linear_combination (n₂ : ℝ) * (r₁ : ℝ) * hm

/-- Monic quadratic factor remaining after dividing `centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁` by
$X (X - 1)$ when $2 m_1 = n_1 r_1$. -/
noncomputable def centralEdgeJoinReducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) : ℝ[X] :=
  (X - 1) ^ 2 + C (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (X - 1) +
    C ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
      2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
      (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))

/-- Definitional expansion of `centralEdgeJoinReducedQuad`. -/
theorem centralEdgeJoinReducedQuad_def (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁ =
      (X - 1) ^ 2 + C (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (X - 1) +
        C ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
          2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
          (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁))) := rfl

@[simp, grind =]
theorem eval_centralEdgeJoinReducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) (x : ℝ) :
    (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).eval x =
      (x - 1) ^ 2 + (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (x - 1) +
        ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
          2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
          (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁))) := by
  simp [centralEdgeJoinReducedQuad_def]

private lemma monic_and_natDegree_reducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).Monic ∧
      (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).natDegree = 2 := by
  let a : ℝ := 1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)
  let c : ℝ := (r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
    2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
    (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁))
  have heq : centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁ =
      X ^ 2 + C (a - 2) * X + C (1 - a + c) := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
    simp only [eval_centralEdgeJoinReducedQuad, a, c, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [heq]
  exact ⟨monic_X_sq_add_C_mul_X_add_C _ _, natDegree_X_sq_add_C_mul_X_add_C _ _⟩

theorem monic_centralEdgeJoinReducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).Monic :=
  (monic_and_natDegree_reducedQuad n₁ n₂ r₁ r₂ m₁).1

@[simp]
theorem natDegree_centralEdgeJoinReducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).natDegree = 2 :=
  (monic_and_natDegree_reducedQuad n₁ n₂ r₁ r₂ m₁).2

theorem centralEdgeJoinReducedQuad_ne_zero (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁ ≠ 0 :=
  (monic_centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).ne_zero

/-- Monic cubic polynomial obtained by factoring $(X - 1)$ out of
`centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁` when $2 m_1 = n_1 r_1$. -/
noncomputable def centralEdgeJoinCubic (n₁ n₂ r₁ r₂ m₁ : ℕ) : ℝ[X] :=
  X * ((X - 1) ^ 2 +
    C (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (X - 1) +
    C ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
      2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
      (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁))))

/-- Definitional expansion of `centralEdgeJoinCubic`. -/
theorem centralEdgeJoinCubic_def (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁ =
      X * ((X - 1) ^ 2 +
        C (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (X - 1) +
        C ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
          2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
          (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))) := rfl

/-- Factorization of `centralEdgeJoinCubic` into `X * centralEdgeJoinReducedQuad`. -/
theorem centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁ = X * centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁ := rfl

@[simp, grind =]
theorem eval_centralEdgeJoinCubic (n₁ n₂ r₁ r₂ m₁ : ℕ) (x : ℝ) :
    (centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁).eval x =
      x * ((x - 1) ^ 2 +
        (1 - (r₁ : ℝ) / ((n₁ : ℝ) - 1) - (m₁ : ℝ) / ((r₂ : ℝ) + m₁)) * (x - 1) +
        ((r₁ : ℝ) * m₁ / (((n₁ : ℝ) - 1) * ((r₂ : ℝ) + m₁)) -
          2 * (r₁ : ℝ) / (((n₁ : ℝ) - 1) * ((n₂ : ℝ) + 2)) -
          (n₂ : ℝ) * m₁ / (((n₂ : ℝ) + 2) * ((r₂ : ℝ) + m₁)))) := by
  simp [centralEdgeJoinCubic_def]

theorem monic_centralEdgeJoinCubic (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁).Monic :=
  monic_X.mul (monic_centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁)

@[simp]
theorem natDegree_centralEdgeJoinCubic (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁).natDegree = 3 := by
  rw [centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad,
    monic_X.natDegree_mul (monic_centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁),
    natDegree_X, natDegree_centralEdgeJoinReducedQuad]

theorem centralEdgeJoinCubic_ne_zero (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁ ≠ 0 :=
  (monic_centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁).ne_zero

/-- Under the handshaking identity $2 m_1 = n_1 r_1$ (with $n_1 \ge 2$ and $r_2 + m_1 > 0$),
`centralEdgeJoinQuartic` factors as $(X - 1)$ times `centralEdgeJoinCubic`. -/
theorem centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic {n₁ n₂ r₁ r₂ m₁ : ℕ}
    (hn₁ : 2 ≤ n₁) (hmr : 0 < r₂ + m₁) (h2m₁ : 2 * m₁ = n₁ * r₁) :
    centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁ =
      (X - 1) * centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁ := by
  have hn₁_ne : (n₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hn₂_ne : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  have hmr_ne : (r₂ : ℝ) + m₁ ≠ 0 := (by exact_mod_cast hmr : (0 : ℝ) < (r₂ : ℝ) + m₁).ne'
  have hm : 2 * (m₁ : ℝ) = (n₁ : ℝ) * r₁ := by exact_mod_cast h2m₁
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuartic, eval_mul, eval_sub, eval_X, eval_one,
    eval_centralEdgeJoinCubic]
  field_simp [hn₁_ne, hn₂_ne, hmr_ne]
  linear_combination (n₂ : ℝ) * (r₁ : ℝ) * hm

end AuxPolynomials

/-! ### 2. Normalized Laplacian Characteristic Polynomial of $G_1 \veebar G_2$ -/

section CharpolyCentralEdgeJoin

private lemma fromRows_zero_mul_mul_fromCols_zero {V₁ E₁ V₂ : Type*} [Fintype V₂]
    (B : Matrix E₁ V₂ ℝ) (M : Matrix V₂ V₂ ℝ) (C : Matrix V₂ E₁ ℝ) :
    Matrix.fromRows (0 : Matrix V₁ V₂ ℝ) B * M *
        Matrix.fromCols (0 : Matrix V₂ V₁ ℝ) C =
      Matrix.fromBlocks 0 0 0 (B * M * C) := by
  ext (_ | _) (_ | _) <;> simp [Matrix.mul_apply]

private lemma card_filter_val_ne_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0)).card = n - 1 := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0) = Finset.univ.erase ⟨0, hn⟩ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
  rw [heq, card_erase_of_mem (mem_univ _), card_fin]

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  {r₁ r₂ : ℕ}

/-- Cleared-power formula for the normalized Laplacian characteristic polynomial of
`centralEdgeJoin G₁ G₂` when $G_1$ is $r_1$-regular, $G_2$ is $r_2$-regular, $|V_1| \ge 2$,
$V_2$ is nonempty, and $r_2 + |E(G_1)| > 0$ (including when $|E(G_1)| = 0$ or
$|E(G_1)| \le |V_1|$). -/
theorem charpoly_normLapMatrix_centralEdgeJoin_mul_pow
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (X - 1) ^ (Fintype.card V₁ + 1) * (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ G₁.edgeFinset.card *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)) *
        centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
          G₁.edgeFinset.card := by
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  have hcard₁_pos : 0 < Fintype.card V₁ := Fintype.card_pos
  have hn₁_ge_raw : (2 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast hV₁
  have hmr_pos_raw : (0 : ℝ) < (r₂ : ℝ) + G₁.edgeFinset.card := by exact_mod_cast hmr
  let n₁ : ℝ := Fintype.card V₁
  let n₂ : ℝ := Fintype.card V₂
  let m₁ : ℝ := G₁.edgeFinset.card
  have hn₁_ge : 2 ≤ n₁ := hn₁_ge_raw
  have hn₁_pos : 0 < n₁ - 1 := by linarith
  have hn₂_nn : 0 ≤ n₂ := Nat.cast_nonneg _
  have hn₂_pos : 0 < n₂ + 2 := by linarith
  have hm₁_nn : 0 ≤ m₁ := Nat.cast_nonneg _
  have hmr_pos : 0 < (r₂ : ℝ) + m₁ := hmr_pos_raw
  set B : ℝ := m₁ + n₂ + 10
  refine eq_of_forall_gt_eval_eq B fun x hx ↦ ?_
  have hx10 : 10 < x := by dsimp [B] at hx; linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx1_ne : x - 1 ≠ 0 := hx1_pos.ne'
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_one, Matrix.eval_charpoly]
  simp only [eval_mul, eval_pow, eval_prod, eval_sub, eval_X, eval_one, eval_C,
    eval_centralEdgeJoinQuad, eval_centralEdgeJoinQuartic]
  set s₁₂ : ℝ := Real.sqrt ((n₁ - 1) * (n₂ + 2))
  set s₂₃ : ℝ := Real.sqrt ((n₂ + 2) * ((r₂ : ℝ) + m₁))
  have hs₁₂_sq : s₁₂ * s₁₂ = (n₁ - 1) * (n₂ + 2) :=
    Real.mul_self_sqrt (mul_pos hn₁_pos hn₂_pos).le
  have hs₂₃_sq : s₂₃ * s₂₃ = (n₂ + 2) * ((r₂ : ℝ) + m₁) :=
    Real.mul_self_sqrt (mul_pos hn₂_pos hmr_pos).le
  set A₁₁ : Matrix V₁ V₁ ℝ := (x - 1) • 1 + (n₁ - 1)⁻¹ • G₁ᶜ.adjMatrix ℝ
  set U₁₁ : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ :=
    Matrix.fromBlocks A₁₁ (s₁₂⁻¹ • edgeIncMatrix G₁) (s₁₂⁻¹ • (edgeIncMatrix G₁)ᵀ) ((x - 1) • 1)
  set U₁₂ : Matrix (V₁ ⊕ G₁.edgeSet) V₂ ℝ := Matrix.fromRows 0 (s₂₃⁻¹ • Matrix.of fun _ _ ↦ 1)
  set U₂₁ : Matrix V₂ (V₁ ⊕ G₁.edgeSet) ℝ := Matrix.fromCols 0 (s₂₃⁻¹ • Matrix.of fun _ _ ↦ 1)
  set D₂ : Matrix V₂ V₂ ℝ :=
    (x - m₁ / ((r₂ : ℝ) + m₁)) • 1 - ((r₂ : ℝ) / ((r₂ : ℝ) + m₁)) • G₂.normLapMatrix
  have hchar_mat : Matrix.scalar ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) x -
      (centralEdgeJoin G₁ G₂).normLapMatrix = Matrix.fromBlocks U₁₁ U₁₂ U₂₁ D₂ := by
    rw [normLapMatrix_centralEdgeJoin G₁ hG₂ hV₁ hmr]
    have hD₂_eq : x • (1 : Matrix V₂ V₂ ℝ) -
        (1 - ((r₂ : ℝ) + m₁)⁻¹ • G₂.adjMatrix ℝ) = D₂ := by
      rw [adjMatrix_eq_smul_one_sub_normLapMatrix hG₂]; ext u₂ v₂
      simp only [D₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hmr_pos.ne']; ring
    ext ((u₁ | e₁) | u₂) ((v₁ | f₁) | v₂)
    · by_cases huv : u₁ = v₁ <;>
        simp [U₁₁, A₁₁, huv, Matrix.scalar_apply, sub_eq_add_neg]; ring
    · simp [U₁₁, s₁₂, n₁, n₂]
    · simp [U₁₂]
    · simp [U₁₁, s₁₂, n₁, n₂]
    · by_cases hef : e₁ = f₁ <;> simp [U₁₁, hef, Matrix.scalar_apply]
    · simp [U₁₂, s₂₃, n₂, m₁]
    · simp [U₂₁]
    · simp [U₂₁, s₂₃, n₂, m₁]
    · by_cases huv : u₂ = v₂ <;>
        simpa [huv, Matrix.scalar_apply, m₁] using congrFun (congrFun hD₂_eq u₂) v₂
  rw [hchar_mat]
  have hD₂_det : D₂.det = (x - m₁ / ((r₂ : ℝ) + m₁)) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
        (x - m₁ / ((r₂ : ℝ) + m₁) - (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i) := by
    have hform : D₂ = (x - m₁ / ((r₂ : ℝ) + m₁)) • 1 +
        (-((r₂ : ℝ) / ((r₂ : ℝ) + m₁))) • G₂.normLapMatrix + (0 : ℝ) • allOnesMatrix V₂ := by
      ext u₂ v₂; simp [D₂, sub_eq_add_neg]
    rw [hform, det_smul_one_add_smul_normLapMatrix_add_smul_allOnes hG₂]; simp [sub_eq_add_neg]
  rcases Nat.eq_zero_or_pos G₁.edgeFinset.card with hm₁_zero | hm₁_pos
  · have hr₁_zero : r₁ = 0 := by
      have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
      rw [hm₁_zero, mul_zero] at h2m
      rcases mul_eq_zero.mp h2m.symm with h0 | h0
      · omega
      · exact h0
    subst hr₁_zero
    have hempty : IsEmpty G₁.edgeSet := by
      rw [← Fintype.card_eq_zero_iff, G₁.card_edgeSet]; exact hm₁_zero
    have hU₁₂_zero : U₁₂ = 0 := by ext (_ | e) _; exacts [rfl, hempty.elim e]
    have hA₁₂_zero : (s₁₂⁻¹ • edgeIncMatrix G₁) = 0 := by ext _ e; exact hempty.elim e
    have hdet_e : ((x - 1) • 1 : Matrix G₁.edgeSet G₁.edgeSet ℝ).det = 1 := Matrix.det_isEmpty
    have hU₁₁_det : U₁₁.det = A₁₁.det := by
      dsimp [U₁₁]; rw [hA₁₂_zero, Matrix.det_fromBlocks_zero₁₂, hdet_e, mul_one]
    have hA₁₁_det : A₁₁.det = x * (x - 1 - (n₁ - 1)⁻¹) ^ (Fintype.card V₁ - 1) := by
      have hA₁₁_form : A₁₁ = (x - 1 - (n₁ - 1)⁻¹) • 1 + (0 : ℝ) • G₁.normLapMatrix +
          (n₁ - 1)⁻¹ • allOnesMatrix V₁ := by
        dsimp [A₁₁]; rw [compl_adjMatrix_of_isRegularOfDegree hG₁]; ext u₁ v₁
        simp only [Nat.cast_zero, add_zero, zero_smul, one_smul, allOnesMatrix_def,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hA₁₁_form, det_smul_one_add_smul_normLapMatrix_add_smul_allOnes hG₁]
      simp only [zero_mul, add_zero, prod_const, card_filter_val_ne_zero hcard₁_pos]
      congr 1; change x - 1 - (n₁ - 1)⁻¹ + (n₁ - 1)⁻¹ * n₁ = x; field_simp [hn₁_pos.ne']; ring
    rw [hU₁₂_zero, Matrix.det_fromBlocks_zero₁₂, hU₁₁_det, hA₁₁_det, hD₂_det]
    have hm₁_r : m₁ = 0 := by simp [m₁, hm₁_zero]
    simp only [hm₁_zero, hm₁_r, pow_zero, one_mul, zero_div, sub_zero, zero_mul,
      Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), prod_const, card_filter_val_ne_zero hcard₁_pos]
    have hbase : (x - 1) ^ 2 + (-1 + 0) / (n₁ - 1) * (x - 1) -
        2 * 0 / ((n₁ - 1) * (n₂ + 2)) = (x - 1) * (x - 1 - (n₁ - 1)⁻¹) := by
      field_simp [hn₁_pos.ne']; ring
    have hpow_split : (x - 1) ^ (Fintype.card V₁ + 1) =
        (x - 1) ^ (Fintype.card V₁ - 1) * (x - 1) ^ 2 := by
      rw [← pow_add, show Fintype.card V₁ - 1 + 2 = Fintype.card V₁ + 1 by omega]
    change (x - 1) ^ (Fintype.card V₁ + 1) * _ =
      _ * ((x - 1) ^ 2 + (-1 + 0) / (n₁ - 1) * (x - 1) -
        2 * 0 / ((n₁ - 1) * (n₂ + 2))) ^ (Fintype.card V₁ - 1) *
      (((x - 1) ^ 2 + (n₁ - 1) / (n₁ - 1) * (x - 1) - 2 * 0 / ((n₁ - 1) * (n₂ + 2))) *
        (x * (x - 1) - n₂ * 0 / ((n₂ + 2) * ((r₂ : ℝ) + 0))) -
        n₂ * 0 * n₁ / ((n₁ - 1) * (n₂ + 2) ^ 2 * ((r₂ : ℝ) + 0)))
    rw [hbase, mul_pow, hpow_split]; field_simp [hn₁_pos.ne', hmr_pos.ne']; ring
  · have : Nonempty G₁.edgeSet := Fintype.card_pos_iff.mp (G₁.card_edgeSet.symm ▸ hm₁_pos)
    set a₂ : ℝ := x - m₁ / ((r₂ : ℝ) + m₁)
    have ha₂_gt : 9 < a₂ := by
      have hle : m₁ / ((r₂ : ℝ) + m₁) ≤ 1 :=
        (div_le_one hmr_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r₂])
      dsimp [a₂]; linarith
    have ha₂_pos : 0 < a₂ := by linarith
    have hD₂_det_pos : 0 < D₂.det := by
      rw [hD₂_det]
      refine mul_pos ha₂_pos (Finset.prod_pos fun i _ ↦ ?_)
      have hr_le : (r₂ : ℝ) / ((r₂ : ℝ) + m₁) ≤ 1 := (div_le_one hmr_pos).mpr (by linarith)
      have hprod_le : (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i ≤ 2 := by
        nlinarith [normLapEigenvalues_le_two G₂ i, normLapEigenvalues_nonneg G₂ i,
          div_nonneg (Nat.cast_nonneg (α := ℝ) r₂) hmr_pos.le]
      change 0 < a₂ - (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i; linarith
    have hD₂_unit : IsUnit D₂ := (Matrix.isUnit_iff_isUnit_det _).mpr hD₂_det_pos.ne'.isUnit
    have hcor₂ : allOnesVec V₂ ⬝ᵥ (D₂⁻¹ *ᵥ allOnesVec V₂) = n₂ / a₂ := by
      simpa only [matrixCoronal_def] using
        matrixCoronal_smul_normLapMatrix_of_isRegularOfDegree hG₂
          (k := (r₂ : ℝ) / ((r₂ : ℝ) + m₁)) (x := a₂) hD₂_unit
    set β : ℝ := n₂ / (a₂ * (n₂ + 2) * ((r₂ : ℝ) + m₁))
    set E : Matrix G₁.edgeSet G₁.edgeSet ℝ := (x - 1) • 1 - β • allOnesMatrix G₁.edgeSet
    have hschur₁ : U₁₁ - U₁₂ * D₂⁻¹ * U₂₁ =
        Matrix.fromBlocks A₁₁ (s₁₂⁻¹ • edgeIncMatrix G₁) (s₁₂⁻¹ • (edgeIncMatrix G₁)ᵀ) E := by
      change Matrix.fromBlocks A₁₁ (s₁₂⁻¹ • edgeIncMatrix G₁)
          (s₁₂⁻¹ • (edgeIncMatrix G₁)ᵀ) ((x - 1) • 1) -
        Matrix.fromRows 0 (s₂₃⁻¹ • Matrix.of fun _ _ ↦ 1) * D₂⁻¹ *
          Matrix.fromCols 0 (s₂₃⁻¹ • Matrix.of fun _ _ ↦ 1) =
        Matrix.fromBlocks A₁₁ (s₁₂⁻¹ • edgeIncMatrix G₁) (s₁₂⁻¹ • (edgeIncMatrix G₁)ᵀ)
          ((x - 1) • 1 - β • allOnesMatrix G₁.edgeSet)
      rw [fromRows_zero_mul_mul_fromCols_zero, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, onesBlock_mul_mul_onesBlock, hcor₂, smul_smul, smul_smul]
      have hs₂₃_ne : s₂₃ ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hs₂₃_sq; linarith [mul_pos hn₂_pos hmr_pos]
      have hβ : s₂₃⁻¹ * s₂₃⁻¹ * (n₂ / a₂) = β := by
        dsimp [β]; field_simp [hs₂₃_ne, ha₂_pos.ne', hn₂_pos.ne', hmr_pos.ne']
        rw [sq, hs₂₃_sq]; ring
      rw [hβ]; ext (_ | _) (_ | _) <;> simp
    have hm₁β_lt : m₁ * β < 1 := by
      dsimp [β]
      rw [← mul_div_assoc, div_lt_one (mul_pos (mul_pos ha₂_pos hn₂_pos) hmr_pos)]
      have h1 : m₁ * n₂ ≤ ((r₂ : ℝ) + m₁) * (n₂ + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r₂]
      nlinarith [mul_pos hmr_pos hn₂_pos]
    have hx1_m₁β_pos : 0 < x - 1 - m₁ * β := by linarith
    have hx1_m₁β_ne : (x - 1) - (Fintype.card G₁.edgeSet : ℝ) * β ≠ 0 := by
      rw [G₁.card_edgeSet]; exact hx1_m₁β_pos.ne'
    have hE_unit : IsUnit E := isUnit_smul_one_sub_smul_allOnesMatrix hx1_ne hx1_m₁β_ne
    have hE_det : E.det = (x - 1) ^ (G₁.edgeFinset.card - 1) * (x - 1 - m₁ * β) := by
      simpa only [E, G₁.card_edgeSet] using
        det_smul_one_sub_smul_allOnesMatrix (V := G₁.edgeSet) (x - 1) β
    set γ : ℝ := β / ((x - 1) * (x - 1 - m₁ * β))
    have hE_inv : E⁻¹ = (x - 1)⁻¹ • 1 + γ • allOnesMatrix G₁.edgeSet := by
      simpa only [E, G₁.card_edgeSet, γ] using
        inv_smul_one_sub_smul_allOnesMatrix hx1_ne hx1_m₁β_ne
    set a₁ : ℝ :=
      (x - 1) - (1 + (r₁ : ℝ)) / (n₁ - 1) - 2 * (r₁ : ℝ) / ((x - 1) * (n₁ - 1) * (n₂ + 2))
    set b₁ : ℝ := (r₁ : ℝ) / (n₁ - 1) + (r₁ : ℝ) / ((x - 1) * (n₁ - 1) * (n₂ + 2))
    set c₁ : ℝ := (n₁ - 1)⁻¹ - γ * (r₁ : ℝ) ^ 2 / ((n₁ - 1) * (n₂ + 2))
    have hschur₂ : A₁₁ - (s₁₂⁻¹ • edgeIncMatrix G₁) * E⁻¹ * (s₁₂⁻¹ • (edgeIncMatrix G₁)ᵀ) =
        a₁ • 1 + b₁ • G₁.normLapMatrix + c₁ • allOnesMatrix V₁ := by
      have hs₁₂_inv_sq : s₁₂⁻¹ * s₁₂⁻¹ = ((n₁ - 1) * (n₂ + 2))⁻¹ := by
        rw [← mul_inv, hs₁₂_sq]
      rw [hE_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs₁₂_inv_sq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, allOnesMatrix_def,
        edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree hG₁,
        edgeIncMatrix_mul_allOnes_mul_transpose_of_isRegularOfDegree hG₁]
      dsimp [A₁₁]; rw [compl_adjMatrix_of_isRegularOfDegree hG₁]; ext u₁ v₁
      simp only [a₁, b₁, c₁, allOnesMatrix_def, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hn₁_pos.ne', hn₂_pos.ne', hx1_ne]; ring
    rw [det_fromBlocks_of_isUnit_right U₁₁ U₁₂ U₂₁ hD₂_unit, hschur₁,
      det_fromBlocks_of_isUnit_right _ _ _ hE_unit, hschur₂,
      det_smul_one_add_smul_normLapMatrix_add_smul_allOnes hG₁ a₁ b₁ c₁, hD₂_det, hE_det]
    have hpow_comb : (x - 1) ^ (Fintype.card V₁ + 1) * (x - 1) ^ (G₁.edgeFinset.card - 1) =
        (x - 1) ^ G₁.edgeFinset.card * (x - 1) * (x - 1) ^ (Fintype.card V₁ - 1) := by
      rw [← pow_add, ← pow_succ, ← pow_add]; congr 1; omega
    have hprod_quad : (x - 1) ^ (Fintype.card V₁ - 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (a₁ + b₁ * normLapEigenvalues G₁ i)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          ((x - 1) ^ 2 + (-1 - (r₁ : ℝ) + r₁ * normLapEigenvalues G₁ i) / (n₁ - 1) * (x - 1) -
            (2 * (r₁ : ℝ) - r₁ * normLapEigenvalues G₁ i) / ((n₁ - 1) * (n₂ + 2))) := by
      rw [← card_filter_val_ne_zero hcard₁_pos, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      dsimp [a₁, b₁]; field_simp [hn₁_pos.ne', hn₂_pos.ne', hx1_ne]; ring
    have hquartic_scalar : a₂ * (x - 1 - m₁ * β) * ((x - 1) * (a₁ + c₁ * n₁)) =
        (((x - 1) ^ 2 + (n₁ - 1 - (r₁ : ℝ)) / (n₁ - 1) * (x - 1) -
            2 * (r₁ : ℝ) / ((n₁ - 1) * (n₂ + 2))) *
          (a₂ * (x - 1) - n₂ * m₁ / ((n₂ + 2) * ((r₂ : ℝ) + m₁)))) -
          n₂ * (r₁ : ℝ) ^ 2 * n₁ / ((n₁ - 1) * (n₂ + 2) ^ 2 * ((r₂ : ℝ) + m₁)) := by
      have ha₂_step : a₂ * (x - 1 - m₁ * β) =
          a₂ * (x - 1) - n₂ * m₁ / ((n₂ + 2) * ((r₂ : ℝ) + m₁)) := by
        dsimp [β]; field_simp [ha₂_pos.ne', hn₂_pos.ne', hmr_pos.ne']
      have hc₁_step : (x - 1) * (a₁ + c₁ * n₁) =
          ((x - 1) ^ 2 + (n₁ - 1 - (r₁ : ℝ)) / (n₁ - 1) * (x - 1) -
            2 * (r₁ : ℝ) / ((n₁ - 1) * (n₂ + 2))) -
            β * (r₁ : ℝ) ^ 2 * n₁ / ((x - 1 - m₁ * β) * (n₁ - 1) * (n₂ + 2)) := by
        dsimp [a₁, c₁, γ]; field_simp [hn₁_pos.ne', hn₂_pos.ne', hx1_ne, hx1_m₁β_pos.ne']; ring
      have hcancel : a₂ * (x - 1 - m₁ * β) *
          (β * (r₁ : ℝ) ^ 2 * n₁ / ((x - 1 - m₁ * β) * (n₁ - 1) * (n₂ + 2))) =
          n₂ * (r₁ : ℝ) ^ 2 * n₁ / ((n₁ - 1) * (n₂ + 2) ^ 2 * ((r₂ : ℝ) + m₁)) := by
        have hstep1 : a₂ * (x - 1 - m₁ * β) *
            (β * (r₁ : ℝ) ^ 2 * n₁ / ((x - 1 - m₁ * β) * (n₁ - 1) * (n₂ + 2))) =
            a₂ * β * (r₁ : ℝ) ^ 2 * n₁ / ((n₁ - 1) * (n₂ + 2)) := by
          field_simp [hn₁_pos.ne', hn₂_pos.ne', hx1_m₁β_pos.ne']
        rw [hstep1]; dsimp [β]
        field_simp [ha₂_pos.ne', hn₁_pos.ne', hn₂_pos.ne', hmr_pos.ne']
      rw [hc₁_step, mul_sub, hcancel, ha₂_step]; ring
    calc (x - 1) ^ (Fintype.card V₁ + 1) *
          (a₂ * (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
              (a₂ - (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i)) *
            ((x - 1) ^ (G₁.edgeFinset.card - 1) * (x - 1 - m₁ * β) *
              ((a₁ + c₁ * n₁) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
                  (a₁ + b₁ * normLapEigenvalues G₁ i))))
        = ((x - 1) ^ (Fintype.card V₁ + 1) * (x - 1) ^ (G₁.edgeFinset.card - 1)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
              (a₂ - (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
              (a₁ + b₁ * normLapEigenvalues G₁ i)) *
            (a₂ * (x - 1 - m₁ * β) * (a₁ + c₁ * n₁)) := by ring
      _ = (x - 1) ^ G₁.edgeFinset.card *
            (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
              (a₂ - (r₂ : ℝ) / ((r₂ : ℝ) + m₁) * normLapEigenvalues G₂ i)) *
            ((x - 1) ^ (Fintype.card V₁ - 1) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
                (a₁ + b₁ * normLapEigenvalues G₁ i)) *
            (a₂ * (x - 1 - m₁ * β) * ((x - 1) * (a₁ + c₁ * n₁))) := by rw [hpow_comb]; ring
      _ = _ := by rw [hprod_quad, hquartic_scalar]

/-- Normalized Laplacian characteristic polynomial of `centralEdgeJoin G₁ G₂` for regular graphs
$G_1$ and $G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $|V_1| + 1 \le |E(G_1)|$. -/
theorem charpoly_normLapMatrix_centralEdgeJoin
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hm₁ : Fintype.card V₁ + 1 ≤ G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁ - 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)) *
        centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
          G₁.edgeFinset.card := by
  have hmul := charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ (by omega)
  have hpow : (X - 1 : ℝ[X]) ^ G₁.edgeFinset.card =
      (X - 1) ^ (Fintype.card V₁ + 1) * (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁ - 1) := by
    rw [← pow_add, show Fintype.card V₁ + 1 + (G₁.edgeFinset.card - Fintype.card V₁ - 1) =
      G₁.edgeFinset.card by omega]
  have hne : (X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))
  apply mul_left_cancel₀ hne
  rw [hmul, hpow]; ring

/-- Normalized Laplacian characteristic polynomial of `centralEdgeJoin G₁ G₂` for regular graphs
$G_1$ and $G_2$ under $|V_1| \le |E(G_1)|$ (covering $2$-regular graphs $G_1$ as well), expressed
via `centralEdgeJoinCubic`. -/
theorem charpoly_normLapMatrix_centralEdgeJoin_of_le
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hm₁ : Fintype.card V₁ ≤ G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly =
      (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          (X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
            C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i))) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)) *
        centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
          G₁.edgeFinset.card := by
  have hmr : 0 < r₂ + G₁.edgeFinset.card := by omega
  have hmul := charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ hmr
  rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hV₁ hmr
    (two_mul_card_edgeFinset_of_isRegularOfDegree hG₁)] at hmul
  have hpow : (X - 1 : ℝ[X]) ^ G₁.edgeFinset.card * (X - 1) =
      (X - 1) ^ (Fintype.card V₁ + 1) * (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁) := by
    rw [← pow_succ, ← pow_add, show Fintype.card V₁ + 1 + (G₁.edgeFinset.card - Fintype.card V₁) =
      G₁.edgeFinset.card + 1 by omega]
  have hne : (X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))
  apply mul_left_cancel₀ hne
  calc (X - 1) ^ (Fintype.card V₁ + 1) * (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly
      = ((X - 1) ^ G₁.edgeFinset.card * (X - 1)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
            (X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
              C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
              (normLapEigenvalues G₁ i)) *
          centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
            G₁.edgeFinset.card := by rw [hmul]; ring
    _ = _ := by rw [hpow]; ring

end CharpolyCentralEdgeJoin

/-! ### 3. Complete Normalized Laplacian Spectrum of $G_1 \veebar G_2$ -/

section SpectrumCentralEdgeJoin

private lemma card_roots_eq_natDegree_of_dvd {P L : ℝ[X]} (hL_ne : L ≠ 0)
    (hL_card : L.roots.card = L.natDegree) (hdvd : P ∣ L) :
    P.roots.card = P.natDegree := by
  obtain ⟨Q, rfl⟩ := hdvd
  have hP_ne := left_ne_zero_of_mul hL_ne
  have hQ_ne := right_ne_zero_of_mul hL_ne
  have hcard_add : (P * Q).roots.card = P.roots.card + Q.roots.card := by
    rw [Polynomial.roots_mul hL_ne, Multiset.card_add]
  have := Polynomial.natDegree_mul hP_ne hQ_ne
  have := Polynomial.card_roots' P
  have := Polynomial.card_roots' Q
  omega

private lemma roots_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs_ne : (∏ i ∈ s, f i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, roots_mul (mul_ne_zero ha_ne hs_ne), sum_insert ha,
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi))]

private lemma roots_X_sub_one_pow (k : ℕ) :
    ((X - 1 : ℝ[X]) ^ k).roots = Multiset.replicate k (1 : ℝ) := by
  rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]

private lemma card_roots_cleared_charpoly {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    ((X - 1) ^ (Fintype.card V₁ + 1) *
        (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly).roots.card =
      ((X - 1) ^ (Fintype.card V₁ + 1) *
        (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly).natDegree := by
  set H := centralEdgeJoin G₁ G₂
  have hpow_ne : (X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))
  have hcp_ne : H.normLapMatrix.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [roots_mul (mul_ne_zero hpow_ne hcp_ne), Multiset.card_add, roots_X_sub_one_pow,
    Multiset.card_replicate, roots_charpoly_normLapMatrix, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin, natDegree_mul hpow_ne hcp_ne,
    Matrix.charpoly_natDegree_eq_dim, show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_pow,
    natDegree_X_sub_C, mul_one]

section Splitting

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  {r₁ r₂ : ℕ}

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinQuartic` has `4` real roots counted with multiplicity. -/
theorem card_roots_centralEdgeJoinQuartic
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).roots.card = 4 := by
  classical
  set L := (X - 1) ^ (Fintype.card V₁ + 1) * (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly
  have hL_ne : L ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))) (Matrix.charpoly_monic _).ne_zero
  have hdvd : centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card ∣ L := by
    dsimp [L]; rw [charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ hmr]
    exact dvd_mul_left _ _
  rw [card_roots_eq_natDegree_of_dvd hL_ne (card_roots_cleared_charpoly G₁ G₂) hdvd,
    natDegree_centralEdgeJoinQuartic]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinQuartic` splits completely over `ℝ`. -/
theorem splits_centralEdgeJoinQuartic
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_centralEdgeJoinQuartic hG₁ hG₂ hV₁ hmr,
    natDegree_centralEdgeJoinQuartic]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinCubic` has `3` real roots counted with multiplicity. -/
theorem card_roots_centralEdgeJoinCubic
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).roots.card = 3 := by
  have hq_card : (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).roots.card =
      (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
        G₁.edgeFinset.card).natDegree := by
    rw [card_roots_centralEdgeJoinQuartic hG₁ hG₂ hV₁ hmr, natDegree_centralEdgeJoinQuartic]
  have hdvd : centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card ∣
      centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card := by
    rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hV₁ hmr
      (two_mul_card_edgeFinset_of_isRegularOfDegree hG₁)]
    exact dvd_mul_left _ _
  rw [card_roots_eq_natDegree_of_dvd (centralEdgeJoinQuartic_ne_zero _ _ _ _ _) hq_card hdvd,
    natDegree_centralEdgeJoinCubic]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinCubic` splits completely over `ℝ`. -/
theorem splits_centralEdgeJoinCubic
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_centralEdgeJoinCubic hG₁ hG₂ hV₁ hmr,
    natDegree_centralEdgeJoinCubic]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinReducedQuad` has `2` real roots counted with multiplicity. -/
theorem card_roots_centralEdgeJoinReducedQuad
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).roots.card = 2 := by
  have hc_card : (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).roots.card =
      (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
        G₁.edgeFinset.card).natDegree := by
    rw [card_roots_centralEdgeJoinCubic hG₁ hG₂ hV₁ hmr, natDegree_centralEdgeJoinCubic]
  have hdvd : centralEdgeJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card ∣
      centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card := by
    rw [centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad]; exact dvd_mul_left _ _
  rw [card_roots_eq_natDegree_of_dvd (centralEdgeJoinCubic_ne_zero _ _ _ _ _) hc_card hdvd,
    natDegree_centralEdgeJoinReducedQuad]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
`centralEdgeJoinReducedQuad` splits completely over `ℝ`. -/
theorem splits_centralEdgeJoinReducedQuad
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card) :
    (centralEdgeJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
      G₁.edgeFinset.card).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_centralEdgeJoinReducedQuad hG₁ hG₂ hV₁ hmr,
    natDegree_centralEdgeJoinReducedQuad]

/-- Root multiset decomposition of `centralEdgeJoinCubic` into `{0}` and the roots of
`centralEdgeJoinReducedQuad`. -/
theorem roots_centralEdgeJoinCubic_eq (n₁ n₂ r₁ r₂ m₁ : ℕ) :
    (centralEdgeJoinCubic n₁ n₂ r₁ r₂ m₁).roots =
      {0} + (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).roots := by
  rw [centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad,
    roots_mul (mul_ne_zero X_ne_zero (centralEdgeJoinReducedQuad_ne_zero _ _ _ _ _)), roots_X]

/-- Root multiset decomposition of `centralEdgeJoinQuartic` into `{0} + {1}` and the roots of
`centralEdgeJoinReducedQuad` under $2 m_1 = n_1 r_1$ (with $n_1 \ge 2$ and $r_2 + m_1 > 0$). -/
theorem roots_centralEdgeJoinQuartic_eq {n₁ n₂ r₁ r₂ m₁ : ℕ}
    (hn₁ : 2 ≤ n₁) (hmr : 0 < r₂ + m₁) (h2m₁ : 2 * m₁ = n₁ * r₁) :
    (centralEdgeJoinQuartic n₁ n₂ r₁ r₂ m₁).roots =
      {0} + {1} + (centralEdgeJoinReducedQuad n₁ n₂ r₁ r₂ m₁).roots := by
  rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hn₁ hmr h2m₁,
    roots_mul (mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ))
      (centralEdgeJoinCubic_ne_zero _ _ _ _ _)),
    show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_X_sub_C, roots_centralEdgeJoinCubic_eq]
  ac_rfl

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
each quadratic factor `centralEdgeJoinQuad` for `i.val ≠ 0` has `2` real roots counted with
multiplicity. -/
theorem card_roots_centralEdgeJoinQuad [DecidableEq V₁]
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) :
    (centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).roots.card = 2 := by
  classical
  set L := (X - 1) ^ (Fintype.card V₁ + 1) * (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly
  have hL_ne : L ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))) (Matrix.charpoly_monic _).ne_zero
  have hdvd_prod : centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i) ∣
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₁) ↦ j.val ≠ 0),
        centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ j) :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have hdvd : centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i) ∣ L := by
    refine hdvd_prod.trans ?_
    dsimp [L]; rw [charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ hmr]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  rw [card_roots_eq_natDegree_of_dvd hL_ne (card_roots_cleared_charpoly G₁ G₂) hdvd,
    natDegree_centralEdgeJoinQuad]

/-- On regular graphs $G_1, G_2$ with $|V_1| \ge 2$, nonempty $V_2$, and $r_2 + |E(G_1)| > 0$,
each quadratic factor `centralEdgeJoinQuad` for `i.val ≠ 0` splits completely over `ℝ`. -/
theorem splits_centralEdgeJoinQuad [DecidableEq V₁]
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hmr : 0 < r₂ + G₁.edgeFinset.card)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) :
    (centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_centralEdgeJoinQuad hG₁ hG₂ hV₁ hmr hi,
    natDegree_centralEdgeJoinQuad]

end Splitting

private lemma sum_map_singleton {α : Type*} (m : Multiset α) (f : α → ℝ) :
    (m.map fun i ↦ ({f i} : Multiset ℝ)).sum = m.map f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons]; simp

/-- Complete normalized Laplacian eigenvalue multiset of `centralEdgeJoin G₁ G₂` under
$|V_1| \le |E(G_1)|$ (including $2$-regular graphs $G_1$), expressed via `centralEdgeJoinCubic`. -/
theorem roots_charpoly_normLapMatrix_centralEdgeJoin_of_le {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hm₁ : Fintype.card V₁ ≤ G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly.roots =
      Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁) (1 : ℝ) +
        (Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0)).val.map
          (fun i ↦ ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + G₁.edgeFinset.card)) +
        (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
          G₁.edgeFinset.card).roots +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)).roots := by
  have hmr_pos : (0 : ℝ) < (r₂ : ℝ) + G₁.edgeFinset.card := by
    have : 0 < r₂ + G₁.edgeFinset.card := by omega
    exact_mod_cast this
  have hlin : ∀ i : Fin (Fintype.card V₂),
      (X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
          C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i) : ℝ[X]) =
        X - C (((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
          ((r₂ : ℝ) + G₁.edgeFinset.card)) := fun i ↦ by
    rw [sub_sub, ← C_add]; congr 2; field_simp [hmr_pos.ne']
  set P₁ : ℝ[X] := (X - 1) ^ (G₁.edgeFinset.card - Fintype.card V₁)
  set P₂ : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
    (X - C (((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
      ((r₂ : ℝ) + G₁.edgeFinset.card)))
  set P₃ : ℝ[X] := ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
    centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)
  set P₄ : ℝ[X] :=
    centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card
  have hP₁_ne : P₁ ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℝ))
  have hP₂_ne : P₂ ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  have hP₃_ne : P₃ ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ centralEdgeJoinQuad_ne_zero _ _ _ _
  have hP₄_ne : P₄ ≠ 0 := centralEdgeJoinCubic_ne_zero _ _ _ _ _
  have hP₂_roots : P₂.roots =
      (Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0)).val.map
        (fun i ↦ ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
          ((r₂ : ℝ) + G₁.edgeFinset.card)) := by
    rw [roots_finset_prod _ _ (fun _ _ ↦ X_sub_C_ne_zero _)]
    simp_rw [roots_X_sub_C]; rw [Finset.sum_eq_multiset_sum]; exact sum_map_singleton _ _
  rw [charpoly_normLapMatrix_centralEdgeJoin_of_le hG₁ hG₂ hV₁ hm₁,
    Finset.prod_congr rfl fun i _ ↦ hlin i]
  change (P₁ * P₂ * P₃ * P₄).roots = _
  rw [roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hP₁_ne hP₂_ne) hP₃_ne) hP₄_ne),
    roots_mul (mul_ne_zero (mul_ne_zero hP₁_ne hP₂_ne) hP₃_ne),
    roots_mul (mul_ne_zero hP₁_ne hP₂_ne), roots_X_sub_one_pow, hP₂_roots,
    roots_finset_prod _ _ fun _ _ ↦ centralEdgeJoinQuad_ne_zero _ _ _ _]
  ac_rfl

/-- Complete normalized Laplacian eigenvalue multiset of `centralEdgeJoin G₁ G₂` when $G_1$ is
$r_1$-regular, $G_2$ is $r_2$-regular, $|V_1| \ge 2$, $V_2$ is nonempty, and
$|V_1| + 1 \le |E(G_1)|$. -/
theorem roots_charpoly_normLapMatrix_centralEdgeJoin {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hm₁ : Fintype.card V₁ + 1 ≤ G₁.edgeFinset.card) :
    (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly.roots =
      Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁ - 1) (1 : ℝ) +
        (Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0)).val.map
          (fun i ↦ ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
            ((r₂ : ℝ) + G₁.edgeFinset.card)) +
        (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
          G₁.edgeFinset.card).roots +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ i)).roots := by
  have hrep : Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁) (1 : ℝ) =
      Multiset.replicate (G₁.edgeFinset.card - Fintype.card V₁ - 1) (1 : ℝ) + {(1 : ℝ)} := by
    conv_lhs => rw [show G₁.edgeFinset.card - Fintype.card V₁ =
      (G₁.edgeFinset.card - Fintype.card V₁ - 1) + 1 by omega]
    rw [Multiset.replicate_add, Multiset.replicate_one]
  have hquart : (centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
        G₁.edgeFinset.card).roots =
      {(1 : ℝ)} + (centralEdgeJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
        G₁.edgeFinset.card).roots := by
    rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hV₁ (by omega)
      (two_mul_card_edgeFinset_of_isRegularOfDegree hG₁),
      roots_mul (mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ))
        (centralEdgeJoinCubic_ne_zero _ _ _ _ _)),
      show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_X_sub_C]
  rw [roots_charpoly_normLapMatrix_centralEdgeJoin_of_le hG₁ hG₂ hV₁ (by omega), hrep, hquart]
  ac_rfl

end SpectrumCentralEdgeJoin

/-! ### 4. Benchmark Family $K_{p,p} \veebar K_2$ and Specialization $K_{3,3} \veebar K_2$ -/

section BenchmarkCompleteBipartite

private lemma isRegularOfDegree_completeBipartiteGraph_fin (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  rintro (u | w)
  · rw [← (completeBipartiteGraph (Fin p) (Fin p)).card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    have heq : (univ.filter fun z : Fin p ⊕ Fin p ↦
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inl u) z) =
        (univ : Finset (Fin p)).map Function.Embedding.inr := by ext (_ | _) <;> simp
    rw [heq, card_map, card_univ, Fintype.card_fin]
  · rw [← (completeBipartiteGraph (Fin p) (Fin p)).card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    have heq : (univ.filter fun z : Fin p ⊕ Fin p ↦
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inr w) z) =
        (univ : Finset (Fin p)).map Function.Embedding.inl := by ext (_ | _) <;> simp
    rw [heq, card_map, card_univ, Fintype.card_fin]

private lemma card_verts_completeBipartiteGraph_fin (p : ℕ) :
    Fintype.card (Fin p ⊕ Fin p) = 2 * p := by simp [two_mul]

private lemma card_edgeFinset_completeBipartiteGraph_fin (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card = p ^ 2 := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree
    (isRegularOfDegree_completeBipartiteGraph_fin p)
  rw [card_verts_completeBipartiteGraph_fin, mul_assoc, ← sq] at h2; omega

private lemma isRegularOfDegree_completeGraph_fin_two :
    (SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro v; fin_cases v <;> decide

private lemma filter_val_ne_zero_completeGraph_fin_two :
    (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0)) =
      {⟨1, by rw [Fintype.card_fin]; decide⟩} := by
  ext ⟨k, hk⟩
  rw [Fintype.card_fin] at hk
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega

private lemma normLapEigenvalues_completeGraph_fin_two_one :
    normLapEigenvalues (SimpleGraph.completeGraph (Fin 2))
      ⟨1, by rw [Fintype.card_fin]; decide⟩ = 2 := by
  rw [normLapEigenvalues_apply]
  have hrev : (⟨1, by rw [Fintype.card_fin]; decide⟩ : Fin (Fintype.card (Fin 2))).rev = 0 := by
    ext; simp [Fin.rev]
  rw [hrev]; exact SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two_zero

private lemma charpoly_adjMatrix_completeBipartiteGraph_real {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly =
      X ^ (2 * p - 2) * (X - C (p : ℝ)) * (X + C (p : ℝ)) := by
  have hmap : ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℤ).map
      (Int.castRingHom ℝ) = (completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ := by
    ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [← hmap, Matrix.charpoly_map,
    SimpleGraph.charpoly_adjMatrix_completeBipartiteGraph_int hp hp,
    show p + p - 2 = 2 * p - 2 by omega,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    show (Int.castRingHom ℝ) ((p * p : ℕ) : ℤ) = (p : ℝ) * (p : ℝ) by simp, C_mul]
  ring

private lemma multiset_normLapEigenvalues_completeBipartiteGraph_filter {p : ℕ} (hp : 1 ≤ p) :
    (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) =
      (2 : ℝ) ::ₘ Multiset.replicate (2 * p - 2) (1 : ℝ) := by
  set G := completeBipartiteGraph (Fin p) (Fin p)
  have hpos : 0 < p := by omega
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  have hcard_pos : 0 < Fintype.card (Fin p ⊕ Fin p) := by
    rw [card_verts_completeBipartiteGraph_fin]; omega
  have hadj_roots : (G.adjMatrix ℝ).charpoly.roots =
      (p : ℝ) ::ₘ (-(p : ℝ)) ::ₘ Multiset.replicate (2 * p - 2) (0 : ℝ) := by
    rw [charpoly_adjMatrix_completeBipartiteGraph_real hp]
    have h1 : (X ^ (2 * p - 2) : ℝ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    have h2 : (X - C (p : ℝ) : ℝ[X]) ≠ 0 := X_sub_C_ne_zero _
    have h3 : (X + C (p : ℝ) : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← C_neg]; exact X_sub_C_ne_zero _
    rw [roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3), roots_mul (mul_ne_zero h1 h2),
      roots_pow, roots_X, Multiset.nsmul_singleton, roots_X_sub_C,
      show (X + C (p : ℝ) : ℝ[X]) = X - C (-(p : ℝ)) by rw [C_neg, sub_neg_eq_add], roots_X_sub_C]
    ext a; simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]; ac_rfl
  have hfull : (Finset.univ : Finset (Fin (Fintype.card (Fin p ⊕ Fin p)))).val.map
      (normLapEigenvalues G) =
      (0 : ℝ) ::ₘ (2 : ℝ) ::ₘ Multiset.replicate (2 * p - 2) (1 : ℝ) := by
    have hfun : normLapEigenvalues G = (fun x : ℝ ↦ 1 - x / (p : ℝ)) ∘ G.adjEigenvalues := by
      funext i
      exact normLapEigenvalues_of_isRegularOfDegree
        (isRegularOfDegree_completeBipartiteGraph_fin p) hpos i
    rw [hfun, ← Multiset.map_map, ← G.roots_charpoly_adjMatrix_real, hadj_roots]
    simp [div_self hp_ne, neg_div]; ring_nf
  let i₀ : Fin (Fintype.card (Fin p ⊕ Fin p)) := ⟨0, hcard_pos⟩
  have huniv_split : (Finset.univ : Finset (Fin (Fintype.card (Fin p ⊕ Fin p)))).val =
      i₀ ::ₘ (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val := by
    have herase : Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0) = Finset.univ.erase i₀ := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, i₀, Fin.ext_iff, and_true]
    rw [herase, Finset.erase_val, Multiset.cons_erase (mem_univ i₀)]
  rw [huniv_split, Multiset.map_cons, normLapEigenvalues_zero G hcard_pos] at hfull
  exact (Multiset.cons_inj_right (0 : ℝ)).mp hfull

/-- Explicit integer-coefficient cubic polynomial
$(32 p^3 - 16 p^2 + 32 p - 16) X^3 + (-112 p^3 + 48 p^2 - 80 p + 32) X^2 +
  (120 p^3 - 40 p^2 + 56 p - 16) X + (8 p^2 - 40 p^3 - 8 p)$
governing the three remaining quartic-block eigenvalues of $K_{p,p} \veebar K_2$ after removing
the root $0$. -/
noncomputable def centralEdgeJoinBipartiteCubic (p : ℕ) : ℝ[X] :=
  C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16) * X ^ 3 +
    C (-112 * (p : ℝ) ^ 3 + 48 * (p : ℝ) ^ 2 - 80 * (p : ℝ) + 32) * X ^ 2 +
    C (120 * (p : ℝ) ^ 3 - 40 * (p : ℝ) ^ 2 + 56 * (p : ℝ) - 16) * X +
    C (8 * (p : ℝ) ^ 2 - 40 * (p : ℝ) ^ 3 - 8 * (p : ℝ))

/-- Definitional expansion of `centralEdgeJoinBipartiteCubic`. -/
theorem centralEdgeJoinBipartiteCubic_def (p : ℕ) :
    centralEdgeJoinBipartiteCubic p =
      C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16) * X ^ 3 +
        C (-112 * (p : ℝ) ^ 3 + 48 * (p : ℝ) ^ 2 - 80 * (p : ℝ) + 32) * X ^ 2 +
        C (120 * (p : ℝ) ^ 3 - 40 * (p : ℝ) ^ 2 + 56 * (p : ℝ) - 16) * X +
        C (8 * (p : ℝ) ^ 2 - 40 * (p : ℝ) ^ 3 - 8 * (p : ℝ)) := rfl

/-- Explicit quadratic polynomial $(2 p - 1) X^2 - (3 p - 1) X + p$ corresponding to the
normalized Laplacian eigenvalue $2$ of $K_{p,p}$ in $K_{p,p} \veebar K_2$. -/
noncomputable def centralEdgeJoinBipartiteQuadTwo (p : ℕ) : ℝ[X] :=
  C (2 * (p : ℝ) - 1) * X ^ 2 - C (3 * (p : ℝ) - 1) * X + C (p : ℝ)

/-- Definitional expansion of `centralEdgeJoinBipartiteQuadTwo`. -/
theorem centralEdgeJoinBipartiteQuadTwo_def (p : ℕ) :
    centralEdgeJoinBipartiteQuadTwo p =
      C (2 * (p : ℝ) - 1) * X ^ 2 - C (3 * (p : ℝ) - 1) * X + C (p : ℝ) := rfl

/-- Explicit quadratic polynomial $(8 p - 4) X^2 - (16 p - 4) X + 7 p$ corresponding to each of
the $2 p - 2$ normalized Laplacian eigenvalues $1$ of $K_{p,p}$ in $K_{p,p} \veebar K_2$. -/
noncomputable def centralEdgeJoinBipartiteQuadOne (p : ℕ) : ℝ[X] :=
  C (8 * (p : ℝ) - 4) * X ^ 2 - C (16 * (p : ℝ) - 4) * X + C (7 * (p : ℝ))

/-- Definitional expansion of `centralEdgeJoinBipartiteQuadOne`. -/
theorem centralEdgeJoinBipartiteQuadOne_def (p : ℕ) :
    centralEdgeJoinBipartiteQuadOne p =
      C (8 * (p : ℝ) - 4) * X ^ 2 - C (16 * (p : ℝ) - 4) * X + C (7 * (p : ℝ)) := rfl

/-- Scaling identity relating `centralEdgeJoinQuartic (2 * p) 2 p 1 (p ^ 2)` to
`X * centralEdgeJoinBipartiteCubic p` for $p \ge 1$. -/
theorem centralEdgeJoinQuartic_bipartite_eq {p : ℕ} (hp : 1 ≤ p) :
    centralEdgeJoinQuartic (2 * p) 2 p 1 (p ^ 2) =
      C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16)⁻¹ *
        (X * centralEdgeJoinBipartiteCubic p) := by
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlead_pos : 0 < 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 := by
    have hfac : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 =
        16 * (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by ring
    rw [hfac]; nlinarith
  have hp2_pos : (0 : ℝ) < 1 + (p : ℝ) ^ 2 := by positivity
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuartic, centralEdgeJoinBipartiteCubic_def, eval_mul, eval_add,
    eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow,
    inv_eq_one_div]
  field_simp (disch := linarith); ring

private lemma X_mul_centralEdgeJoinBipartiteCubic_eq {p : ℕ} (hp : 1 ≤ p) :
    X * centralEdgeJoinBipartiteCubic p =
      C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16) *
        ((X - 1) * centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2)) := by
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlead_ne : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 ≠ 0 := by
    have hfac : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 =
        16 * (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by ring
    rw [hfac]; exact ne_of_gt (by nlinarith)
  rw [← centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic (by omega) (by positivity)
    (by ring), centralEdgeJoinQuartic_bipartite_eq hp, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hlead_ne, C_1, one_mul]

/-- Scaling identity relating `centralEdgeJoinQuad (2 * p) 2 p 2` to
`centralEdgeJoinBipartiteQuadTwo p` for $p \ge 1$. -/
theorem centralEdgeJoinQuad_bipartite_two_eq {p : ℕ} (hp : 1 ≤ p) :
    centralEdgeJoinQuad (2 * p) 2 p 2 =
      C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p := by
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuad, centralEdgeJoinBipartiteQuadTwo_def, eval_mul, eval_add,
    eval_sub, eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat, inv_eq_one_div]
  field_simp (disch := linarith); ring

/-- Scaling identity relating `centralEdgeJoinQuad (2 * p) 2 p 1` to
`centralEdgeJoinBipartiteQuadOne p` for $p \ge 1$. -/
theorem centralEdgeJoinQuad_bipartite_one_eq {p : ℕ} (hp : 1 ≤ p) :
    centralEdgeJoinQuad (2 * p) 2 p 1 =
      C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p := by
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuad, centralEdgeJoinBipartiteQuadOne_def, eval_mul, eval_add,
    eval_sub, eval_pow, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat, inv_eq_one_div]
  field_simp (disch := linarith); ring

/-- For $p \ge 1$, $1$ is a root of `centralEdgeJoinBipartiteCubic p`. -/
theorem mem_roots_one_centralEdgeJoinBipartiteCubic {p : ℕ} (hp : 1 ≤ p) :
    (1 : ℝ) ∈ (centralEdgeJoinBipartiteCubic p).roots := by
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlead_ne : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 ≠ 0 := by
    have hfac : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 =
        16 * (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by ring
    rw [hfac]; exact ne_of_gt (by nlinarith)
  have hcub_ne : centralEdgeJoinBipartiteCubic p ≠ 0 := by
    intro h0
    have hmul := X_mul_centralEdgeJoinBipartiteCubic_eq hp
    rw [h0, mul_zero] at hmul
    exact mul_ne_zero (C_ne_zero.mpr hlead_ne)
      (mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ))
        (centralEdgeJoinCubic_ne_zero _ _ _ _ _)) hmul.symm
  rw [mem_roots hcub_ne, IsRoot.def, centralEdgeJoinBipartiteCubic_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]; ring

/-- Normalized Laplacian characteristic polynomial of $K_{p,p} \veebar K_2$ for all $p \ge 2$. -/
theorem charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo_of_two_le
    {p : ℕ} (hp : 2 ≤ p) :
    (centralEdgeJoin (completeBipartiteGraph (Fin p) (Fin p))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly =
      (X - 1) ^ (p ^ 2 - 2 * p) *
        (X - C (((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1))) *
        centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2) *
        (C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p) *
        (C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p) ^ (2 * p - 2) := by
  have hp1 : 1 ≤ p := by omega
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 + 1 := by positivity
  have hm_ge : 2 * p ≤ p ^ 2 := by nlinarith
  have hcp := charpoly_normLapMatrix_centralEdgeJoin_of_le
    (isRegularOfDegree_completeBipartiteGraph_fin p) isRegularOfDegree_completeGraph_fin_two
    (by rw [card_verts_completeBipartiteGraph_fin]; omega)
    (by rw [card_verts_completeBipartiteGraph_fin, card_edgeFinset_completeBipartiteGraph_fin]
        exact hm_ge)
  have hprod_G₂ : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0),
      (X - C (((completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card : ℝ) /
          ((1 : ℕ) + (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card)) -
        C ((1 : ℕ) / ((1 : ℕ) + (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card) *
          normLapEigenvalues (SimpleGraph.completeGraph (Fin 2)) i))) =
      X - C (((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1)) := by
    rw [filter_val_ne_zero_completeGraph_fin_two, prod_singleton,
      normLapEigenvalues_completeGraph_fin_two_one, card_edgeFinset_completeBipartiteGraph_fin,
      sub_sub, ← C_add]
    congr 2; push_cast; field_simp [hp2_pos.ne']; ring
  have hprod_G₁ : (∏ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
        centralEdgeJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
          (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)) =
      (C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p) *
        (C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p) ^ (2 * p - 2) := by
    let g := centralEdgeJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
    let f := normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))
    rw [Finset.prod_eq_multiset_prod, show (fun i ↦ g (f i)) = g ∘ f from rfl,
      ← Multiset.map_map, multiset_normLapEigenvalues_completeBipartiteGraph_filter hp1]
    dsimp [g]
    rw [card_verts_completeBipartiteGraph_fin, Fintype.card_fin]
    simp [centralEdgeJoinQuad_bipartite_two_eq hp1, centralEdgeJoinQuad_bipartite_one_eq hp1]
  rw [hprod_G₂, hprod_G₁, card_verts_completeBipartiteGraph_fin,
    card_edgeFinset_completeBipartiteGraph_fin, Fintype.card_fin] at hcp
  rw [hcp]; ring

/-- Normalized Laplacian characteristic polynomial of $K_{p,p} \veebar K_2$ for all $p \ge 3$
in terms of `centralEdgeJoinBipartiteCubic`, `centralEdgeJoinBipartiteQuadTwo`, and
`centralEdgeJoinBipartiteQuadOne`. -/
theorem charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo
    {p : ℕ} (hp : 3 ≤ p) :
    (centralEdgeJoin (completeBipartiteGraph (Fin p) (Fin p))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly =
      (X - 1) ^ (p ^ 2 - 2 * p - 1) * X *
        (X - C (((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1))) *
        (C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16)⁻¹ *
          centralEdgeJoinBipartiteCubic p) *
        (C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p) *
        (C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p) ^ (2 * p - 2) := by
  have hp1 : 1 ≤ p := by omega
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hlead_ne : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 ≠ 0 := by
    have hfac : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 =
        16 * (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by ring
    rw [hfac]; exact ne_of_gt (by nlinarith)
  have hm_ge : 2 * p + 1 ≤ p ^ 2 := by nlinarith
  have hpow : (X - 1 : ℝ[X]) ^ (p ^ 2 - 2 * p) =
      (X - 1) ^ (p ^ 2 - 2 * p - 1) * (X - 1) := by
    rw [← pow_succ, show p ^ 2 - 2 * p - 1 + 1 = p ^ 2 - 2 * p by omega]
  rw [charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo_of_two_le
      (p := p) (by omega), hpow]
  have hcub : (X - 1) * centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2) =
      X * (C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16)⁻¹ *
        centralEdgeJoinBipartiteCubic p) := by
    calc (X - 1) * centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2)
        = C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16)⁻¹ *
            (C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16) *
              ((X - 1) * centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2))) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlead_ne, C_1, one_mul]
      _ = C (32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16)⁻¹ *
            (X * centralEdgeJoinBipartiteCubic p) := by
          rw [← X_mul_centralEdgeJoinBipartiteCubic_eq hp1]
      _ = _ := by ring
  calc (X - 1) ^ (p ^ 2 - 2 * p - 1) * (X - 1) *
        (X - C (((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1))) *
        centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2) *
        (C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p) *
        (C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p) ^ (2 * p - 2)
      = (X - 1) ^ (p ^ 2 - 2 * p - 1) *
          ((X - 1) * centralEdgeJoinCubic (2 * p) 2 p 1 (p ^ 2)) *
          (X - C (((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1))) *
          (C (2 * (p : ℝ) - 1)⁻¹ * centralEdgeJoinBipartiteQuadTwo p) *
          (C (8 * (p : ℝ) - 4)⁻¹ * centralEdgeJoinBipartiteQuadOne p) ^ (2 * p - 2) := by ring
    _ = _ := by rw [hcub]; ring

/-- Complete normalized Laplacian eigenvalue multiset of $K_{p,p} \veebar K_2$ for all $p \ge 3$,
together with exact root cardinalities of the cubic and quadratic factors. -/
theorem roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo
    {p : ℕ} (hp : 3 ≤ p) :
    (centralEdgeJoin (completeBipartiteGraph (Fin p) (Fin p))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1)} +
        Multiset.replicate (p ^ 2 - 2 * p - 1) (1 : ℝ) +
        (centralEdgeJoinBipartiteCubic p).roots +
        (centralEdgeJoinBipartiteQuadTwo p).roots +
        (2 * p - 2) • (centralEdgeJoinBipartiteQuadOne p).roots ∧
      (centralEdgeJoinBipartiteCubic p).roots.card = 3 ∧
      (centralEdgeJoinBipartiteQuadTwo p).roots.card = 2 ∧
      (centralEdgeJoinBipartiteQuadOne p).roots.card = 2 := by
  have hp1 : 1 ≤ p := by omega
  have hp_r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have h2p_ne : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  have h8p_ne : 8 * (p : ℝ) - 4 ≠ 0 := by linarith
  have hlead_ne : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 ≠ 0 := by
    have hfac : 32 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 2 + 32 * (p : ℝ) - 16 =
        16 * (2 * (p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by ring
    rw [hfac]; exact ne_of_gt (by nlinarith)
  have hm_ge : 2 * p + 1 ≤ p ^ 2 := by nlinarith
  have hroots := roots_charpoly_normLapMatrix_centralEdgeJoin
    (isRegularOfDegree_completeBipartiteGraph_fin p) isRegularOfDegree_completeGraph_fin_two
    (by rw [card_verts_completeBipartiteGraph_fin]; omega)
    (by rw [card_verts_completeBipartiteGraph_fin, card_edgeFinset_completeBipartiteGraph_fin]
        exact hm_ge)
  have hmap_G₂ : (Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ i.val ≠ 0)).val.map
      (fun i ↦ (((completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card : ℝ) +
          (1 : ℕ) * normLapEigenvalues (SimpleGraph.completeGraph (Fin 2)) i) /
        ((1 : ℕ) + (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card)) =
      {((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 1)} := by
    rw [filter_val_ne_zero_completeGraph_fin_two, Finset.singleton_val, Multiset.map_singleton,
      normLapEigenvalues_completeGraph_fin_two_one, card_edgeFinset_completeBipartiteGraph_fin]
    congr 1; push_cast; ring
  have hsum_G₁ : (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
        (centralEdgeJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p
          (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p)) i)).roots) =
      (centralEdgeJoinBipartiteQuadTwo p).roots +
        (2 * p - 2) • (centralEdgeJoinBipartiteQuadOne p).roots := by
    let g := fun μ : ℝ ↦
      (centralEdgeJoinQuad (Fintype.card (Fin p ⊕ Fin p)) (Fintype.card (Fin 2)) p μ).roots
    let f := normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))
    rw [Finset.sum_eq_multiset_sum, show (fun i ↦ g (f i)) = g ∘ f from rfl,
      ← Multiset.map_map, multiset_normLapEigenvalues_completeBipartiteGraph_filter hp1]
    dsimp [g]
    rw [card_verts_completeBipartiteGraph_fin, Fintype.card_fin, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate,
      centralEdgeJoinQuad_bipartite_two_eq hp1, centralEdgeJoinQuad_bipartite_one_eq hp1,
      roots_C_mul _ (inv_ne_zero h2p_ne), roots_C_mul _ (inv_ne_zero h8p_ne)]
  have hcub_ne : centralEdgeJoinBipartiteCubic p ≠ 0 := by
    intro h0
    have hmul := X_mul_centralEdgeJoinBipartiteCubic_eq hp1
    rw [h0, mul_zero] at hmul
    exact mul_ne_zero (C_ne_zero.mpr hlead_ne)
      (mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ))
        (centralEdgeJoinCubic_ne_zero _ _ _ _ _)) hmul.symm
  have hquart_roots : (centralEdgeJoinQuartic (2 * p) 2 p 1 (p ^ 2)).roots =
      {(0 : ℝ)} + (centralEdgeJoinBipartiteCubic p).roots := by
    rw [centralEdgeJoinQuartic_bipartite_eq hp1, roots_C_mul _ (inv_ne_zero hlead_ne),
      roots_mul (mul_ne_zero X_ne_zero hcub_ne), roots_X]
  have hmr_pos : 0 < 1 + (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card := by omega
  have hV₁_ge : 2 ≤ Fintype.card (Fin p ⊕ Fin p) := by
    rw [card_verts_completeBipartiteGraph_fin]; omega
  have hquart_card : (centralEdgeJoinQuartic (2 * p) 2 p 1 (p ^ 2)).roots.card = 4 := by
    simpa only [card_verts_completeBipartiteGraph_fin,
      card_edgeFinset_completeBipartiteGraph_fin, Fintype.card_fin] using
      card_roots_centralEdgeJoinQuartic (isRegularOfDegree_completeBipartiteGraph_fin p)
        isRegularOfDegree_completeGraph_fin_two hV₁_ge hmr_pos
  have hcub_card : (centralEdgeJoinBipartiteCubic p).roots.card = 3 := by
    rw [hquart_roots, Multiset.card_add, Multiset.card_singleton] at hquart_card; omega
  have hm_ev := multiset_normLapEigenvalues_completeBipartiteGraph_filter hp1
  have hmem_two : (2 : ℝ) ∈ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
      (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) := by rw [hm_ev]; simp
  have hmem_one : (1 : ℝ) ∈ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val.map
      (normLapEigenvalues (completeBipartiteGraph (Fin p) (Fin p))) := by
    rw [hm_ev]; exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  obtain ⟨i₂, hi₂_mem, hi₂_eq⟩ := Multiset.mem_map.mp hmem_two
  obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ := Multiset.mem_map.mp hmem_one
  have hi₂_ne : i₂.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hi₂_mem)).2
  have hi₁_ne : i₁.val ≠ 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hi₁_mem)).2
  have hquad₂_card : (centralEdgeJoinBipartiteQuadTwo p).roots.card = 2 := by
    have hc := card_roots_centralEdgeJoinQuad (isRegularOfDegree_completeBipartiteGraph_fin p)
      isRegularOfDegree_completeGraph_fin_two hV₁_ge hmr_pos hi₂_ne
    rw [card_verts_completeBipartiteGraph_fin, Fintype.card_fin, hi₂_eq,
      centralEdgeJoinQuad_bipartite_two_eq hp1, roots_C_mul _ (inv_ne_zero h2p_ne)] at hc
    exact hc
  have hquad₁_card : (centralEdgeJoinBipartiteQuadOne p).roots.card = 2 := by
    have hc := card_roots_centralEdgeJoinQuad (isRegularOfDegree_completeBipartiteGraph_fin p)
      isRegularOfDegree_completeGraph_fin_two hV₁_ge hmr_pos hi₁_ne
    rw [card_verts_completeBipartiteGraph_fin, Fintype.card_fin, hi₁_eq,
      centralEdgeJoinQuad_bipartite_one_eq hp1, roots_C_mul _ (inv_ne_zero h8p_ne)] at hc
    exact hc
  rw [hmap_G₂, hsum_G₁, card_verts_completeBipartiteGraph_fin,
    card_edgeFinset_completeBipartiteGraph_fin, Fintype.card_fin, hquart_roots] at hroots
  refine ⟨?_, hcub_card, hquad₂_card, hquad₁_card⟩
  rw [hroots]; ac_rfl

/-- Normalized Laplacian characteristic polynomial of $K_{3,3} \veebar K_2$. -/
theorem charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo :
    (centralEdgeJoin (completeBipartiteGraph (Fin 3) (Fin 3))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly =
      (X - 1) ^ 2 * X * (X - C (11 / 10 : ℝ)) *
        (C (800 : ℝ)⁻¹ * (C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032)) *
        (C (5 : ℝ)⁻¹ * (C 5 * X ^ 2 - C 8 * X + C 3)) *
        (C (20 : ℝ)⁻¹ * (C 20 * X ^ 2 - C 44 * X + C 21)) ^ 4 := by
  rw [charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo (p := 3) (by decide)]
  have hc : centralEdgeJoinBipartiteCubic 3 =
      C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteCubic_def]; ring
  have hq₂ : centralEdgeJoinBipartiteQuadTwo 3 = C 5 * X ^ 2 - C 8 * X + C 3 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteQuadTwo_def]; ring
  have hq₁ : centralEdgeJoinBipartiteQuadOne 3 = C 20 * X ^ 2 - C 44 * X + C 21 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteQuadOne_def]; ring
  rw [hc, hq₂, hq₁]; norm_num

/-- Complete normalized Laplacian eigenvalue multiset of $K_{3,3} \veebar K_2$:
`0`, `11 / 10`, `1` with multiplicity `2`, the `3` roots of
`800 X^3 - 2800 X^2 + 3032 X - 1032` (one of which is `1`), the `2` roots of
`5 X^2 - 8 X + 3`, and each of the `2` roots of `20 X^2 - 44 X + 21` with multiplicity `4`. -/
theorem roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo :
    (centralEdgeJoin (completeBipartiteGraph (Fin 3) (Fin 3))
        (SimpleGraph.completeGraph (Fin 2))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {(11 / 10 : ℝ)} + Multiset.replicate 2 (1 : ℝ) +
        (C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032 : ℝ[X]).roots +
        (C 5 * X ^ 2 - C 8 * X + C 3 : ℝ[X]).roots +
        4 • (C 20 * X ^ 2 - C 44 * X + C 21 : ℝ[X]).roots ∧
      (1 : ℝ) ∈ (C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032 : ℝ[X]).roots ∧
      (C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032 : ℝ[X]).roots.card = 3 ∧
      (C 5 * X ^ 2 - C 8 * X + C 3 : ℝ[X]).roots.card = 2 ∧
      (C 20 * X ^ 2 - C 44 * X + C 21 : ℝ[X]).roots.card = 2 := by
  obtain ⟨hr, hcc, hq₂c, hq₁c⟩ :=
    roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo
      (p := 3) (by decide)
  have hc : centralEdgeJoinBipartiteCubic 3 =
      C 800 * X ^ 3 - C 2800 * X ^ 2 + C 3032 * X - C 1032 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteCubic_def]; ring
  have hq₂ : centralEdgeJoinBipartiteQuadTwo 3 = C 5 * X ^ 2 - C 8 * X + C 3 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteQuadTwo_def]; ring
  have hq₁ : centralEdgeJoinBipartiteQuadOne 3 = C 20 * X ^ 2 - C 44 * X + C 21 := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_; simp [centralEdgeJoinBipartiteQuadOne_def]; ring
  have h1mem := mem_roots_one_centralEdgeJoinBipartiteCubic (p := 3) (by decide)
  rw [hc] at hr hcc h1mem; rw [hq₂] at hr hq₂c; rw [hq₁] at hr hq₁c
  rw [show (((3 : ℕ) : ℝ) ^ 2 + 2) / (((3 : ℕ) : ℝ) ^ 2 + 1) = 11 / 10 by norm_num,
    show 3 ^ 2 - 2 * 3 - 1 = 2 by decide, show 2 * 3 - 2 = 4 by decide] at hr
  exact ⟨hr, h1mem, hcc, hq₂c, hq₁c⟩

end BenchmarkCompleteBipartite

end Papers.arxiv_2105_05368
