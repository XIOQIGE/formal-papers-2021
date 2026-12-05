module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. K. Shoyimardonov, "A discrete-time epidemic SISI model", arXiv:2111.13430 (v1),
   https://arxiv.org/abs/2111.13430 (DOI: 10.29229/uzmj.2021-2-14). Original paper copyright
   (c) 2021 S. K. Shoyimardonov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2111_13430.Model

/-!
# Simplex Fixed-Point Classification and Endemic Root Bifurcation for the SISI Model

This module formalizes Proposition 2.3 and Theorem 2.4 of S. K. Shoyimardonov, *"A discrete-time
epidemic SISI model"* (`arXiv:2111.13430v1`), together with the sharp subcritical threshold and
rational backward-bifurcation counterexample for Theorem 2.4(iii):

1. **Proposition 2.3 — complete fixed-point classification in `simplex (Fin 4)`**:
   - Universal invariance of the disease-free vertex `sisiLambda1`
     (`Papers.arxiv_2111_13430.sisiLambda1_mem_sisiSimplexFixedPts`).
   - Exact parametrization for $0 < b$ (`Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_pos`)
     identifying
     `sisiSimplexFixedPts` with `{sisiLambda1}` union all $\lambda_{17}(A)$ over positive endemic
     roots $A > 0$ of `(2.3)` when $0 < \beta_1$, together with
     `Papers.arxiv_2111_13430.sisiForce_sisiLambda17`
     and `Papers.arxiv_2111_13430.sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot`.
   - Complete boundary classification for $b = 0$
     (`Papers.arxiv_2111_13430.mem_sisiSimplexFixedPts_of_b_eq_zero`)
     and explicit set-equality theorems for every boundary row of Proposition 2.3 (lines 236–250),
     as well as the $0 < b$ specializations for $\alpha = 0$ ($\lambda_{15}$, line 251) and
     $\beta_2 = 0$ ($\lambda_{16}$, line 252).
2. **Theorem 2.4 — positive solutions of the endemic equation**:
   - Auxiliary functions $f(x) = b + \beta_1 x$ (`Papers.arxiv_2111_13430.sisiAuxF`) and $g(x)$
     (`Papers.arxiv_2111_13430.sisiAuxG`) from `(2.4)`, equivalence with `(2.3)`
     (`Papers.arxiv_2111_13430.isSisiEndemicRoot_iff_sisiAuxF_eq_sisiAuxG`), and the quadratic
     polynomial
     reduction `Papers.arxiv_2111_13430.isSisiEndemicRoot_iff_quad_eq_zero`.
   - Theorem 2.4(i) (`Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_eq`): unique
     positive root when
     $\beta_1 k_1 = b + \alpha$ and $b \beta_1 k_1 < \alpha \beta_2 k_2$.
   - Theorem 2.4(ii) (`Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_gt`): unique
     positive root when
     $b + \alpha < \beta_1 k_1$, yielding the canonical witness
     `Papers.arxiv_2111_13430.sisiUniqueEndemicRoot`
     and Proposition 2.3's interior pair $\{\lambda_1, \lambda_{17}(A^*)\}$
     (`Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_pair_sisiLambda17`,
     `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_mul_pos`).
   - Repaired Theorem 2.4(iii)
     (`Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2`) via
     the critical reinfection infectivity threshold `Papers.arxiv_2111_13430.sisiCritK2`, plus the
     rational QSO
     backward-bifurcation witness `Papers.arxiv_2111_13430.counterexample_thm24_subcritical`.

## Main declarations

- `Papers.arxiv_2111_13430.sisiLambda1_mem_sisiSimplexFixedPts`,
  `Papers.arxiv_2111_13430.sisiForce_sisiLambda17`,
  `Papers.arxiv_2111_13430.sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_pos`
- `Papers.arxiv_2111_13430.mem_sisiSimplexFixedPts_of_b_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_eq_zero_pos`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_eq_zero_alpha_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_eq_zero_beta1_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_eq_zero_beta2_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_sisiFace12_of_b_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_alpha_beta1_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_alpha_beta2_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_alpha_k1_eq_zero`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_alpha_k2_eq_zero`
- `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_alpha_eq_zero_lt`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_alpha_eq_zero_le`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_beta2_eq_zero_lt`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_beta2_eq_zero_le`
- `Papers.arxiv_2111_13430.sisiAuxF`, `Papers.arxiv_2111_13430.sisiAuxG`,
  `Papers.arxiv_2111_13430.isSisiEndemicRoot_iff_sisiAuxF_eq_sisiAuxG`,
  `Papers.arxiv_2111_13430.isSisiEndemicRoot_iff_quad_eq_zero`,
  `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_eq`,
  `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_gt`,
  `Papers.arxiv_2111_13430.sisiUniqueEndemicRoot`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_pair_sisiLambda17`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_mul_pos`
- `Papers.arxiv_2111_13430.sisiCritK2`,
  `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2`,
  `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_of_k2_eq_zero`,
  `Papers.arxiv_2111_13430.counterexample_thm24_subcritical`

## Source correspondence

Corresponds to `SISI-UzMJ.tex` (`arXiv:2111.13430v1`):
- Section 2, Proposition 2.3 (`\label{fp}`, lines 231–255):
  `Papers.arxiv_2111_13430.sisiLambda1_mem_sisiSimplexFixedPts`,
  `Papers.arxiv_2111_13430.sisiSimplexFixedPts_eq_of_b_pos`,
  `Papers.arxiv_2111_13430.mem_sisiSimplexFixedPts_of_b_eq_zero`, and all row specializations.
- Section 2, Theorem 2.4 (`\label{fpc}`, lines 259–285):
  `Papers.arxiv_2111_13430.sisiAuxF`, `Papers.arxiv_2111_13430.sisiAuxG`,
  `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_eq`,
  `Papers.arxiv_2111_13430.existsUnique_pos_sisiEndemicRoot_of_gt`,
  `Papers.arxiv_2111_13430.sisiCritK2`,
  `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2`,
  `Papers.arxiv_2111_13430.counterexample_thm24_subcritical`.

## Formalization Notes

- **Theorem 2.4(iii) and Proposition 2.3 (`\alpha b \beta_1 \beta_2 k_1 > 0` row)**:
  In the proof of Theorem 2.4(iii) (line 281), solving $f(\bar{x}) < g(\bar{x})$ yields the
  sharp threshold $k_2 > \frac{b(b + \alpha)}{\alpha \beta_2}
  \bigl(1 + \sqrt{\frac{\beta_2}{\beta_1}\bigl(1 - \frac{\beta_1 k_1}{b + \alpha}\bigr)}\bigr)^2$
  (`Papers.arxiv_2111_13430.sisiCritK2`) rather than
  $\frac{b(b + \alpha)}{\alpha \beta_2}\bigl(\frac{\beta_2}{\beta_1}
  \bigl(1 - \frac{\beta_1 k_1}{b + \alpha}\bigr) + \frac{1}{b}\bigr)^2$. Consequently, condition
  `(2.2)` does not exclude positive roots in the subcritical regime $\beta_1 k_1 < b + \alpha$:
  `Papers.arxiv_2111_13430.counterexample_thm24_subcritical` exhibits strictly positive QSO
  parameters
  $(b, \alpha, \beta_1, \beta_2, k_1, k_2) =
  (\tfrac{1}{10}, \tfrac{1}{2}, \tfrac{1}{2}, 1, \tfrac{1}{5}, \tfrac{7}{10})$ satisfying `(2.2)`
  and $\alpha b \beta_1 \beta_2 k_1 > 0$ for which `(2.3)` admits two distinct positive roots
  $A_1 = \tfrac{1}{15}$ and $A_2 = \tfrac{1}{4}$, giving three distinct simplex fixed points
  $\{\lambda_1, \lambda_{17}(\tfrac{1}{15}), \lambda_{17}(\tfrac{1}{4})\}$.
  `Papers.arxiv_2111_13430.not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2` proves the exact
  necessary and
  sufficient criterion $k_2 < \mathrm{sisiCritK2}(b, \alpha, \beta_1, \beta_2, k_1)$ for the
  absence of positive endemic roots when $\beta_1 k_1 < b + \alpha$.
-/

@[expose] public section

namespace Papers.arxiv_2111_13430

open Dynamics

/-! ### Coordinatewise Fixed-Point Characterization -/

section FixedPointAlgebra

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3⟩

private lemma isFixedPt_sisiMap_iff {b α β₁ β₂ k₁ k₂ : ℝ} {w : Fin 4 → ℝ} :
    Function.IsFixedPt (sisiMap b α β₁ β₂ k₁ k₂) w ↔
      b * (1 - w 0) = β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 ∧
        (b + α) * w 1 = β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 ∧
        (b + β₂ * sisiForce k₁ k₂ (w 1) (w 3)) * w 2 = α * w 1 ∧
        b * w 3 = β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2 := by
  rw [Function.IsFixedPt, funext_iff, forall_fin4]
  simp only [sisiMap_zero, sisiMap_one, sisiMap_two, sisiMap_three]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The disease-free vertex $\lambda_1 = (1, 0, 0, 0)$ is a simplex fixed point of `sisiMap` for
every choice of parameters $(b, \alpha, \beta_1, \beta_2, k_1, k_2)$. -/
theorem sisiLambda1_mem_sisiSimplexFixedPts (b α β₁ β₂ k₁ k₂ : ℝ) :
    sisiLambda1 ∈ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ := by
  rw [mem_sisiSimplexFixedPts_iff]
  refine ⟨sisiLambda1_mem_simplex, ?_⟩
  rw [isFixedPt_sisiMap_iff]
  simp

/-- Whenever `IsSisiEndemicRoot` holds at $A$, the force of infection evaluated at $\lambda_{17}(A)$
recovers $A$. -/
theorem sisiForce_sisiLambda17 {b α β₁ β₂ k₁ k₂ A : ℝ}
    (hroot : IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A) :
    sisiForce k₁ k₂ (sisiLambda17 b α β₁ β₂ A 1) (sisiLambda17 b α β₁ β₂ A 3) = A := by
  rw [sisiForce_def, sisiLambda17_one, sisiLambda17_three]
  have hfac :
      k₁ * (b * β₁ * A / ((b + β₁ * A) * (b + α))) +
          k₂ * (α * β₁ * β₂ * A ^ 2 / ((b + β₁ * A) * (b + β₂ * A) * (b + α))) =
        A * (b * β₁ * k₁ / ((b + β₁ * A) * (b + α)) +
          α * β₁ * β₂ * k₂ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α))) := by
    ring
  rw [hfac, ← isSisiEndemicRoot_iff.mp hroot, mul_one]

/-- Whenever $0 < b$, $0 \le \alpha$, $0 < \beta_1$, $0 \le \beta_2$, $0 < A$, and $A$ satisfies
`(2.3)` (`IsSisiEndemicRoot`), $\lambda_{17}(A)$ is a fixed point of `sisiMap` in
`simplex (Fin 4)`. -/
theorem sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot {b α β₁ β₂ k₁ k₂ A : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hA : 0 < A)
    (hroot : IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A) :
    sisiLambda17 b α β₁ β₂ A ∈ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ := by
  have hd1 : 0 < b + β₁ * A := by nlinarith
  have hd2 : 0 < b + β₂ * A := by nlinarith
  have hd3 : 0 < b + α := by linarith
  rw [mem_sisiSimplexFixedPts_iff]
  refine ⟨sisiLambda17_mem_simplex hb hα hβ₁.le hβ₂ hA.le, ?_⟩
  rw [isFixedPt_sisiMap_iff, sisiForce_sisiLambda17 hroot]
  simp only [sisiLambda17_zero, sisiLambda17_one, sisiLambda17_two, sisiLambda17_three]
  refine ⟨by field_simp [hd1.ne']; ring, by field_simp [hd1.ne', hd3.ne'],
    by field_simp [hd1.ne', hd2.ne', hd3.ne'], by field_simp [hd1.ne', hd2.ne', hd3.ne']⟩

/-- Master $0 < b$ fixed-point decomposition: for $0 < b$ and nonnegative
$(\alpha, \beta_1, \beta_2, k_1, k_2)$, every simplex fixed point of `sisiMap` is either the
disease-free vertex $\lambda_1$ or an endemic equilibrium $\lambda_{17}(A)$ associated with a
positive solution $A > 0$ of `(2.3)` with $0 < \beta_1$. -/
theorem sisiSimplexFixedPts_eq_of_b_pos {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ =
      {sisiLambda1} ∪
        { w | ∃ A : ℝ, 0 < β₁ ∧ 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ∧
            w = sisiLambda17 b α β₁ β₂ A } := by
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hw
    rw [mem_sisiSimplexFixedPts_iff] at hw
    obtain ⟨hsimp, hfp⟩ := hw
    rw [isFixedPt_sisiMap_iff] at hfp
    obtain ⟨heq0, heq1, heq2, heq3⟩ := hfp
    set A := sisiForce k₁ k₂ (w 1) (w 3) with hA_def
    have hw1_nn : 0 ≤ w 1 := nonneg_of_mem_simplex hsimp 1
    have hw3_nn : 0 ≤ w 3 := nonneg_of_mem_simplex hsimp 3
    have hA_nn : 0 ≤ A := by
      rw [hA_def, sisiForce_def]
      exact add_nonneg (mul_nonneg hk₁ hw1_nn) (mul_nonneg hk₂ hw3_nn)
    have hd1 : 0 < b + β₁ * A := by nlinarith
    have hd2 : 0 < b + β₂ * A := by nlinarith
    have hd3 : 0 < b + α := by linarith
    have hw0_eq : w 0 = b / (b + β₁ * A) := by
      rw [eq_div_iff hd1.ne']
      linarith
    have hw1_eq : w 1 = b * β₁ * A / ((b + β₁ * A) * (b + α)) := by
      rw [eq_div_iff (mul_pos hd1 hd3).ne']
      have h1 : (b + α) * w 1 * (b + β₁ * A) = β₁ * A * (w 0 * (b + β₁ * A)) := by
        linear_combination (b + β₁ * A) * heq1
      have h0 : w 0 * (b + β₁ * A) = b := by linarith
      rw [h0] at h1
      linarith
    have hw2_eq : w 2 = α * b * β₁ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α)) := by
      rw [eq_div_iff (mul_pos (mul_pos hd1 hd2) hd3).ne']
      have h2 : (b + β₂ * A) * w 2 * ((b + β₁ * A) * (b + α)) =
          α * (w 1 * ((b + β₁ * A) * (b + α))) := by
        linear_combination (b + β₁ * A) * (b + α) * heq2
      have h1' : w 1 * ((b + β₁ * A) * (b + α)) = b * β₁ * A := by
        rw [hw1_eq, div_mul_cancel₀ _ (mul_pos hd1 hd3).ne']
      rw [h1'] at h2
      linarith
    have hw3_eq : w 3 = α * β₁ * β₂ * A ^ 2 / ((b + β₁ * A) * (b + β₂ * A) * (b + α)) := by
      rw [eq_div_iff (mul_pos (mul_pos hd1 hd2) hd3).ne']
      have h3 : b * (w 3 * ((b + β₁ * A) * (b + β₂ * A) * (b + α))) =
          β₂ * A * (w 2 * ((b + β₁ * A) * (b + β₂ * A) * (b + α))) := by
        linear_combination (b + β₁ * A) * (b + β₂ * A) * (b + α) * heq3
      have h2' : w 2 * ((b + β₁ * A) * (b + β₂ * A) * (b + α)) = α * b * β₁ * A := by
        rw [hw2_eq, div_mul_cancel₀ _ (mul_pos (mul_pos hd1 hd2) hd3).ne']
      rw [h2'] at h3
      have h3' : b * (w 3 * ((b + β₁ * A) * (b + β₂ * A) * (b + α)) - α * β₁ * β₂ * A ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.mp h3' with hb0 | hsub
      · exact absurd hb0 hb.ne'
      · linarith
    rcases eq_or_lt_of_le (mul_nonneg hβ₁ hA_nn) with hβA0 | hβA_pos
    · left
      have hA2 : β₁ * A ^ 2 = 0 := by
        have : β₁ * A ^ 2 = (β₁ * A) * A := by ring
        rw [this, ← hβA0, zero_mul]
      ext i
      fin_cases i
      · simp [Fin.zero_eta, hw0_eq, ← hβA0, hb.ne']
      · have : b * β₁ * A = b * (β₁ * A) := by ring
        simp [Fin.mk_one, hw1_eq, this, ← hβA0]
      · have : α * b * β₁ * A = α * b * (β₁ * A) := by ring
        simp [Fin.reduceFinMk, hw2_eq, this, ← hβA0]
      · have : α * β₁ * β₂ * A ^ 2 = α * β₂ * (β₁ * A ^ 2) := by ring
        simp [Fin.reduceFinMk, hw3_eq, this, hA2]
    · right
      have hβ₁_pos : 0 < β₁ := pos_of_mul_pos_left hβA_pos hA_nn
      have hA_pos : 0 < A := pos_of_mul_pos_right hβA_pos hβ₁
      refine ⟨A, hβ₁_pos, hA_pos, ?_, ?_⟩
      · rw [isSisiEndemicRoot_iff]
        have hself : A = A * (b * β₁ * k₁ / ((b + β₁ * A) * (b + α)) +
            α * β₁ * β₂ * k₂ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α))) := by
          conv_lhs => rw [hA_def, sisiForce_def, hw1_eq, hw3_eq]
          ring
        exact mul_left_cancel₀ hA_pos.ne' (by linarith)
      · ext i
        fin_cases i
        · exact hw0_eq
        · exact hw1_eq
        · exact hw2_eq
        · exact hw3_eq
  · rintro (rfl | ⟨A, hβ₁_pos, hA_pos, hroot, rfl⟩)
    · exact sisiLambda1_mem_sisiSimplexFixedPts b α β₁ β₂ k₁ k₂
    · exact sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot hb hα hβ₁_pos hβ₂ hA_pos hroot

/-- Row 1 of Proposition 2.3: when $0 < b$ and `(2.3)` admits no positive root with $0 < \beta_1$,
the disease-free equilibrium $\lambda_1$ is the unique fixed point of `sisiMap` in
`simplex (Fin 4)`. -/
theorem sisiSimplexFixedPts_eq_singleton_of_not_exists_pos_root {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hno : ¬ ∃ A : ℝ, 0 < β₁ ∧ 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A) :
    sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ = {sisiLambda1} := by
  rw [sisiSimplexFixedPts_eq_of_b_pos hb hα hβ₁ hβ₂ hk₁ hk₂]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
  rintro ⟨A, hβ₁_pos, hA_pos, hroot, _⟩
  exact False.elim (hno ⟨A, hβ₁_pos, hA_pos, hroot⟩)

end FixedPointAlgebra

/-! ### Boundary Rows of Proposition 2.3 ($b = 0$ and $\alpha = 0$ / $\beta_2 = 0$) -/

section Proposition23Rows

/-- Master $b = 0$ fixed-point characterization: when $b = 0$, a simplex state `w` is a fixed point
of `sisiMap` if and only if $\beta_1 A w_0 = 0$, $\alpha w_1 = 0$, and $\beta_2 A w_2 = 0$, where
$A = k_1 w_1 + k_2 w_3$. -/
theorem mem_sisiSimplexFixedPts_of_b_eq_zero {α β₁ β₂ k₁ k₂ : ℝ} {w : Fin 4 → ℝ} :
    w ∈ sisiSimplexFixedPts 0 α β₁ β₂ k₁ k₂ ↔
      w ∈ simplex (Fin 4) ∧
        β₁ * (k₁ * w 1 + k₂ * w 3) * w 0 = 0 ∧
        α * w 1 = 0 ∧
        β₂ * (k₁ * w 1 + k₂ * w 3) * w 2 = 0 := by
  rw [mem_sisiSimplexFixedPts_iff, isFixedPt_sisiMap_iff, sisiForce_def]
  constructor
  · rintro ⟨hw, h0, h1, h2, _⟩
    exact ⟨hw, by linarith, by linarith, by linarith⟩
  · rintro ⟨hw, h0, h1, h2⟩
    exact ⟨hw, by linarith, by linarith, by linarith, by linarith⟩

private lemma pos_linear_eq_zero_iff {k₁ k₂ u v : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : k₁ * u + k₂ * v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu0 : k₁ * u = 0 := by nlinarith [mul_nonneg hk₁.le hu, mul_nonneg hk₂.le hv]
    have hv0 : k₂ * v = 0 := by nlinarith [mul_nonneg hk₁.le hu, mul_nonneg hk₂.le hv]
    exact ⟨(mul_eq_zero.mp hu0).resolve_left hk₁.ne', (mul_eq_zero.mp hv0).resolve_left hk₂.ne'⟩
  · rintro ⟨rfl, rfl⟩
    ring

private lemma eq_sisiLambda4_iff_of_mem_simplex {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) :
    w = sisiLambda4 ↔ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
      simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex hw
    have h3 : w 3 = 1 := by linarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]

/-- Rows 2 and 6 of Proposition 2.3: when $b = 0$ with $0 < \alpha, \beta_1, \beta_2, k_2$
(covering both $k_1 > 0$ and $k_1 = 0$), the simplex fixed-point set is
$\{\lambda_4\} \cup \Lambda_9$. -/
theorem sisiSimplexFixedPts_eq_of_b_eq_zero_pos {α β₁ β₂ k₂ : ℝ} (k₁ : ℝ)
    (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 α β₁ β₂ k₁ k₂ = {sisiLambda4} ∪ sisiFace9 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, Set.mem_union, Set.mem_singleton_iff,
    mem_sisiFace9_iff]
  constructor
  · rintro ⟨hw, h0, h1, h2⟩
    have hw1 : w 1 = 0 := (mul_eq_zero.mp h1).resolve_left hα.ne'
    rw [hw1, mul_zero, zero_add] at h0 h2
    rcases eq_or_ne (w 3) 0 with hw3 | hw3
    · exact Or.inr ⟨hw, hw1, hw3⟩
    · have hk2w3 : k₂ * w 3 ≠ 0 := mul_ne_zero hk₂.ne' hw3
      have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hβ₁.ne' hk2w3)
      have hw2 : w 2 = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hβ₂.ne' hk2w3)
      exact Or.inl ((eq_sisiLambda4_iff_of_mem_simplex hw).mpr ⟨hw0, hw1, hw2⟩)
  · rintro (rfl | ⟨hw, hw1, hw3⟩)
    · exact ⟨sisiLambda4_mem_simplex, by simp, by simp, by simp⟩
    · exact ⟨hw, by simp [hw1, hw3], by simp [hw1], by simp [hw1, hw3]⟩

/-- Row 3 of Proposition 2.3: when $b = \alpha = 0$ and $0 < \beta_1, \beta_2, k_1, k_2$, the
simplex fixed-point set is $\Lambda_6 \cup \Lambda_9$. -/
theorem sisiSimplexFixedPts_eq_of_b_eq_zero_alpha_eq_zero {β₁ β₂ k₁ k₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 0 β₁ β₂ k₁ k₂ = sisiFace6 ∪ sisiFace9 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, true_and, Set.mem_union,
    mem_sisiFace6_iff, mem_sisiFace9_iff]
  constructor
  · rintro ⟨hw, h0, h2⟩
    rcases eq_or_ne (k₁ * w 1 + k₂ * w 3) 0 with hA | hA
    · exact Or.inr ⟨hw, (pos_linear_eq_zero_iff hk₁ hk₂
        (nonneg_of_mem_simplex hw 1) (nonneg_of_mem_simplex hw 3)).mp hA⟩
    · exact Or.inl ⟨hw, (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hβ₁.ne' hA),
        (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hβ₂.ne' hA)⟩
  · rintro (⟨hw, hw0, hw2⟩ | ⟨hw, hw1, hw3⟩)
    · exact ⟨hw, by simp [hw0], by simp [hw2]⟩
    · exact ⟨hw, by simp [hw1, hw3], by simp [hw1, hw3]⟩

/-- Rows 4 and 13 of Proposition 2.3: when $b = \beta_1 = 0$ with $0 < \alpha, \beta_2, k_2$
(covering both $k_1 > 0$ and $k_1 = 0$), the simplex fixed-point set is
$\Lambda_8 \cup \Lambda_9$. -/
theorem sisiSimplexFixedPts_eq_of_b_eq_zero_beta1_eq_zero {α β₂ k₂ : ℝ} (k₁ : ℝ)
    (hα : 0 < α) (hβ₂ : 0 < β₂) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 α 0 β₂ k₁ k₂ = sisiFace8 ∪ sisiFace9 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, true_and, Set.mem_union,
    mem_sisiFace8_iff, mem_sisiFace9_iff]
  constructor
  · rintro ⟨hw, h1, h2⟩
    have hw1 : w 1 = 0 := (mul_eq_zero.mp h1).resolve_left hα.ne'
    rw [hw1, mul_zero, zero_add] at h2
    rcases mul_eq_zero.mp h2 with hβk | hw2
    · have hw3 : w 3 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hβk).resolve_left hβ₂.ne')).resolve_left hk₂.ne'
      exact Or.inr ⟨hw, hw1, hw3⟩
    · exact Or.inl ⟨hw, hw1, hw2⟩
  · rintro (⟨hw, hw1, hw2⟩ | ⟨hw, hw1, hw3⟩)
    · exact ⟨hw, by simp [hw1], by simp [hw2]⟩
    · exact ⟨hw, by simp [hw1], by simp [hw1, hw3]⟩

/-- Rows 5 and 15 of Proposition 2.3: when $b = \beta_2 = 0$ with $0 < \alpha, \beta_1, k_2$
(covering both $k_1 > 0$ and $k_1 = 0$), the simplex fixed-point set is
$\Lambda_5 \cup \Lambda_9$. -/
theorem sisiSimplexFixedPts_eq_of_b_eq_zero_beta2_eq_zero {α β₁ k₂ : ℝ} (k₁ : ℝ)
    (hα : 0 < α) (hβ₁ : 0 < β₁) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 α β₁ 0 k₁ k₂ = sisiFace5 ∪ sisiFace9 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, and_true, Set.mem_union,
    mem_sisiFace5_iff, mem_sisiFace9_iff]
  constructor
  · rintro ⟨hw, h0, h1⟩
    have hw1 : w 1 = 0 := (mul_eq_zero.mp h1).resolve_left hα.ne'
    rw [hw1, mul_zero, zero_add] at h0
    rcases mul_eq_zero.mp h0 with hβk | hw0
    · have hw3 : w 3 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hβk).resolve_left hβ₁.ne')).resolve_left hk₂.ne'
      exact Or.inr ⟨hw, hw1, hw3⟩
    · exact Or.inl ⟨hw, hw0, hw1⟩
  · rintro (⟨hw, hw0, hw1⟩ | ⟨hw, hw1, hw3⟩)
    · exact ⟨hw, by simp [hw0], by simp [hw1]⟩
    · exact ⟨hw, by simp [hw1, hw3], by simp [hw1]⟩

/-- Rows 7, 12, 14, and 16 of Proposition 2.3: when $b = 0$, $0 < \alpha$, and either $k_2 = 0$ or
$\beta_1 = \beta_2 = 0$, the simplex fixed-point set is $\Lambda_{12}$. -/
theorem sisiSimplexFixedPts_eq_sisiFace12_of_b_eq_zero {α β₁ β₂ k₁ k₂ : ℝ}
    (hα : 0 < α) (hdeg : k₂ = 0 ∨ (β₁ = 0 ∧ β₂ = 0)) :
    sisiSimplexFixedPts 0 α β₁ β₂ k₁ k₂ = sisiFace12 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, mem_sisiFace12_iff]
  constructor
  · rintro ⟨hw, _, h1, _⟩
    exact ⟨hw, (mul_eq_zero.mp h1).resolve_left hα.ne'⟩
  · rintro ⟨hw, hw1⟩
    rcases hdeg with rfl | ⟨rfl, rfl⟩
    · exact ⟨hw, by simp [hw1], by simp [hw1], by simp [hw1]⟩
    · exact ⟨hw, by simp, by simp [hw1], by simp⟩

/-- Row 8 of Proposition 2.3: when $b = \alpha = \beta_1 = 0$ and $0 < \beta_2, k_1, k_2$, the
simplex fixed-point set is $\Lambda_9 \cup \Lambda_{13}$. -/
theorem sisiSimplexFixedPts_eq_of_b_alpha_beta1_eq_zero {β₂ k₁ k₂ : ℝ}
    (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 0 0 β₂ k₁ k₂ = sisiFace9 ∪ sisiFace13 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, true_and, Set.mem_union,
    mem_sisiFace9_iff, mem_sisiFace13_iff]
  constructor
  · rintro ⟨hw, h2⟩
    rcases mul_eq_zero.mp h2 with hβA | hw2
    · exact Or.inl ⟨hw, (pos_linear_eq_zero_iff hk₁ hk₂
        (nonneg_of_mem_simplex hw 1) (nonneg_of_mem_simplex hw 3)).mp
        ((mul_eq_zero.mp hβA).resolve_left hβ₂.ne')⟩
    · exact Or.inr ⟨hw, hw2⟩
  · rintro (⟨hw, hw1, hw3⟩ | ⟨hw, hw2⟩)
    · exact ⟨hw, by simp [hw1, hw3]⟩
    · exact ⟨hw, by simp [hw2]⟩

/-- Row 9 of Proposition 2.3: when $b = \alpha = \beta_2 = 0$ and $0 < \beta_1, k_1, k_2$, the
simplex fixed-point set is $\Lambda_9 \cup \Lambda_{11}$. -/
theorem sisiSimplexFixedPts_eq_of_b_alpha_beta2_eq_zero {β₁ k₁ k₂ : ℝ}
    (hβ₁ : 0 < β₁) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 0 β₁ 0 k₁ k₂ = sisiFace9 ∪ sisiFace11 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, and_true, Set.mem_union,
    mem_sisiFace9_iff, mem_sisiFace11_iff]
  constructor
  · rintro ⟨hw, h0⟩
    rcases mul_eq_zero.mp h0 with hβA | hw0
    · exact Or.inl ⟨hw, (pos_linear_eq_zero_iff hk₁ hk₂
        (nonneg_of_mem_simplex hw 1) (nonneg_of_mem_simplex hw 3)).mp
        ((mul_eq_zero.mp hβA).resolve_left hβ₁.ne')⟩
    · exact Or.inr ⟨hw, hw0⟩
  · rintro (⟨hw, hw1, hw3⟩ | ⟨hw, hw0⟩)
    · exact ⟨hw, by simp [hw1, hw3]⟩
    · exact ⟨hw, by simp [hw0]⟩

/-- Row 10 of Proposition 2.3: when $b = \alpha = k_1 = 0$ and $0 < \beta_1, \beta_2, k_2$, the
simplex fixed-point set is $\Lambda_6 \cup \Lambda_{14}$. -/
theorem sisiSimplexFixedPts_eq_of_b_alpha_k1_eq_zero {β₁ β₂ k₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₂ : 0 < k₂) :
    sisiSimplexFixedPts 0 0 β₁ β₂ 0 k₂ = sisiFace6 ∪ sisiFace14 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, zero_add, true_and, Set.mem_union,
    mem_sisiFace6_iff, mem_sisiFace14_iff]
  constructor
  · rintro ⟨hw, h0, h2⟩
    rcases eq_or_ne (w 3) 0 with hw3 | hw3
    · exact Or.inr ⟨hw, hw3⟩
    · have hk2w3 : k₂ * w 3 ≠ 0 := mul_ne_zero hk₂.ne' hw3
      exact Or.inl ⟨hw, (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hβ₁.ne' hk2w3),
        (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hβ₂.ne' hk2w3)⟩
  · rintro (⟨hw, hw0, hw2⟩ | ⟨hw, hw3⟩)
    · exact ⟨hw, by simp [hw0], by simp [hw2]⟩
    · exact ⟨hw, by simp [hw3], by simp [hw3]⟩

/-- Row 11 of Proposition 2.3: when $b = \alpha = k_2 = 0$ and $0 < \beta_1, \beta_2, k_1$, the
simplex fixed-point set is $\Lambda_6 \cup \Lambda_{12}$. -/
theorem sisiSimplexFixedPts_eq_of_b_alpha_k2_eq_zero {β₁ β₂ k₁ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁) :
    sisiSimplexFixedPts 0 0 β₁ β₂ k₁ 0 = sisiFace6 ∪ sisiFace12 := by
  ext w
  simp only [mem_sisiSimplexFixedPts_of_b_eq_zero, zero_mul, add_zero, true_and, Set.mem_union,
    mem_sisiFace6_iff, mem_sisiFace12_iff]
  constructor
  · rintro ⟨hw, h0, h2⟩
    rcases eq_or_ne (w 1) 0 with hw1 | hw1
    · exact Or.inr ⟨hw, hw1⟩
    · have hk1w1 : k₁ * w 1 ≠ 0 := mul_ne_zero hk₁.ne' hw1
      exact Or.inl ⟨hw, (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hβ₁.ne' hk1w1),
        (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hβ₂.ne' hk1w1)⟩
  · rintro (⟨hw, hw0, hw2⟩ | ⟨hw, hw1⟩)
    · exact ⟨hw, by simp [hw0], by simp [hw2]⟩
    · exact ⟨hw, by simp [hw1], by simp [hw1]⟩

/-- Row 17 of Proposition 2.3 ($\beta_1 k_1 > b$): when $0 < b$, $\alpha = 0$, $b < \beta_1 k_1$,
and $0 \le \beta_1, \beta_2, k_1, k_2$, the simplex fixed-point set is
$\{\lambda_1, \lambda_{15}\}$. -/
theorem sisiSimplexFixedPts_eq_of_alpha_eq_zero_lt {b β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hbk : b < β₁ * k₁) :
    sisiSimplexFixedPts b 0 β₁ β₂ k₁ k₂ = {sisiLambda1, sisiLambda15 b β₁ k₁} := by
  have hprod_pos : 0 < β₁ * k₁ := hb.trans hbk
  have hβ₁_pos : 0 < β₁ := by
    rcases eq_or_lt_of_le hβ₁ with rfl | hp
    · simp at hprod_pos
    · exact hp
  have hk₁_pos : 0 < k₁ := pos_of_mul_pos_right hprod_pos hβ₁
  rw [sisiSimplexFixedPts_eq_of_b_pos hb le_rfl hβ₁ hβ₂ hk₁ hk₂]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨A, _, hA_pos, hroot, rfl⟩
    rw [isSisiEndemicRoot_iff] at hroot
    simp only [add_zero, zero_mul, zero_div] at hroot
    have hd1 : 0 < b + β₁ * A := by nlinarith
    have hA_eq : b + β₁ * A = β₁ * k₁ := by
      field_simp [hd1.ne', hb.ne'] at hroot
      nlinarith [hb]
    ext i
    fin_cases i
    · simp [Fin.zero_eta, hA_eq]
    · have hnum : β₁ * A = β₁ * k₁ - b := by linarith
      simp only [Fin.mk_one, sisiLambda17_one, sisiLambda15_one, add_zero]
      rw [hA_eq, show b * β₁ * A = b * (β₁ * A) by ring, hnum]
      field_simp [hb.ne', hβ₁_pos.ne', hk₁_pos.ne']
    · simp
    · simp
  · rintro rfl
    refine ⟨(β₁ * k₁ - b) / β₁, hβ₁_pos, div_pos (by linarith) hβ₁_pos, ?_, ?_⟩
    · rw [isSisiEndemicRoot_iff]
      simp only [add_zero, zero_mul, zero_div]
      field_simp [hb.ne', hβ₁_pos.ne', hk₁_pos.ne']
      ring
    · ext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sisiLambda15_zero, sisiLambda15_one,
          sisiLambda15_two, sisiLambda15_three, sisiLambda17_zero, sisiLambda17_one,
          sisiLambda17_two, sisiLambda17_three, add_zero, zero_mul, zero_div] <;>
        field_simp [hb.ne', hβ₁_pos.ne', hk₁_pos.ne'] <;>
        ring

/-- Subcritical counterpart of Row 17: when $0 < b$, $\alpha = 0$, and $\beta_1 k_1 \le b$, the
simplex fixed-point set reduces to $\{\lambda_1\}$. -/
theorem sisiSimplexFixedPts_eq_of_alpha_eq_zero_le {b β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hbk : β₁ * k₁ ≤ b) :
    sisiSimplexFixedPts b 0 β₁ β₂ k₁ k₂ = {sisiLambda1} := by
  refine sisiSimplexFixedPts_eq_singleton_of_not_exists_pos_root hb le_rfl hβ₁ hβ₂ hk₁ hk₂ ?_
  rintro ⟨A, hβ₁_pos, hA_pos, hroot⟩
  rw [isSisiEndemicRoot_iff] at hroot
  simp only [add_zero, zero_mul, zero_div] at hroot
  have hd1 : 0 < b + β₁ * A := by nlinarith
  field_simp [hd1.ne', hb.ne'] at hroot
  nlinarith [hb]

private lemma sisiLambda17_beta2_zero_eq_sisiLambda16 {b α β₁ k₁ : ℝ}
    (hb : 0 < b) (hba : 0 < b + α) (hβ₁ : 0 < β₁) (hk₁ : 0 < k₁) :
    sisiLambda17 b α β₁ 0 (b * (β₁ * k₁ - b - α) / (β₁ * (b + α))) =
      sisiLambda16 b α β₁ k₁ := by
  have hd1 : b + β₁ * (b * (β₁ * k₁ - b - α) / (β₁ * (b + α))) = b * β₁ * k₁ / (b + α) := by
    field_simp [hβ₁.ne', hba.ne']
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, sisiLambda16_zero, sisiLambda17_zero, hd1]
    field_simp [hb.ne', hβ₁.ne', hk₁.ne', hba.ne']
  · simp only [Fin.mk_one, sisiLambda16_one, sisiLambda17_one, hd1]
    field_simp [hb.ne', hβ₁.ne', hk₁.ne', hba.ne']
  · simp only [Fin.reduceFinMk, sisiLambda16_two, sisiLambda17_two, hd1, zero_mul, add_zero]
    field_simp [hb.ne', hβ₁.ne', hk₁.ne', hba.ne']
  · simp

/-- Row 18 of Proposition 2.3 ($\beta_1 k_1 > b + \alpha$): when $0 < b$, $0 \le \alpha$,
$\beta_2 = 0$, $b + \alpha < \beta_1 k_1$, and $0 \le \beta_1, k_1, k_2$, the simplex fixed-point
set is $\{\lambda_1, \lambda_{16}\}$. -/
theorem sisiSimplexFixedPts_eq_of_beta2_eq_zero_lt {b α β₁ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hbk : b + α < β₁ * k₁) :
    sisiSimplexFixedPts b α β₁ 0 k₁ k₂ = {sisiLambda1, sisiLambda16 b α β₁ k₁} := by
  have hba : 0 < b + α := by linarith
  have hprod_pos : 0 < β₁ * k₁ := hba.trans hbk
  have hβ₁_pos : 0 < β₁ := pos_of_mul_pos_left hprod_pos hk₁
  have hk₁_pos : 0 < k₁ := pos_of_mul_pos_right hprod_pos hβ₁
  rw [sisiSimplexFixedPts_eq_of_b_pos hb hα hβ₁ le_rfl hk₁ hk₂]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨A, _, hA_pos, hroot, rfl⟩
    rw [isSisiEndemicRoot_iff] at hroot
    simp only [mul_zero, zero_mul, zero_div, add_zero] at hroot
    have hd1 : 0 < b + β₁ * A := by nlinarith
    have hA_eq : (b + β₁ * A) * (b + α) = b * β₁ * k₁ := by
      field_simp [hd1.ne', hba.ne'] at hroot
      linarith
    have hA_val : A = b * (β₁ * k₁ - b - α) / (β₁ * (b + α)) := by
      rw [eq_div_iff (mul_pos hβ₁_pos hba).ne']
      linarith
    rw [hA_val]
    exact sisiLambda17_beta2_zero_eq_sisiLambda16 hb hba hβ₁_pos hk₁_pos
  · rintro rfl
    set A₀ := b * (β₁ * k₁ - b - α) / (β₁ * (b + α))
    have hA₀_pos : 0 < A₀ :=
      div_pos (mul_pos hb (by linarith)) (mul_pos hβ₁_pos hba)
    refine ⟨A₀, hβ₁_pos, hA₀_pos, ?_,
      (sisiLambda17_beta2_zero_eq_sisiLambda16 hb hba hβ₁_pos hk₁_pos).symm⟩
    rw [isSisiEndemicRoot_iff]
    simp only [mul_zero, zero_mul, zero_div, add_zero]
    have hd1 : b + β₁ * A₀ = b * β₁ * k₁ / (b + α) := by
      dsimp [A₀]
      field_simp [hβ₁_pos.ne', hba.ne']
      ring
    rw [hd1]
    field_simp [hb.ne', hβ₁_pos.ne', hk₁_pos.ne', hba.ne']

/-- Subcritical counterpart of Row 18: when $0 < b$, $0 \le \alpha$, $\beta_2 = 0$, and
$\beta_1 k_1 \le b + \alpha$, the simplex fixed-point set reduces to $\{\lambda_1\}$. -/
theorem sisiSimplexFixedPts_eq_of_beta2_eq_zero_le {b α β₁ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hbk : β₁ * k₁ ≤ b + α) :
    sisiSimplexFixedPts b α β₁ 0 k₁ k₂ = {sisiLambda1} := by
  have hba : 0 < b + α := by linarith
  refine sisiSimplexFixedPts_eq_singleton_of_not_exists_pos_root hb hα hβ₁ le_rfl hk₁ hk₂ ?_
  rintro ⟨A, hβ₁_pos, hA_pos, hroot⟩
  rw [isSisiEndemicRoot_iff] at hroot
  simp only [mul_zero, zero_mul, zero_div, add_zero] at hroot
  have hd1 : 0 < b + β₁ * A := by nlinarith
  field_simp [hd1.ne', hba.ne'] at hroot
  nlinarith [mul_pos hβ₁_pos hA_pos, mul_le_mul_of_nonneg_left hbk hb.le]

end Proposition23Rows

/-! ### Theorem 2.4: Endemic Root Bifurcation, Sharp Threshold, and Counterexample -/

section Theorem24

/-- Left-hand auxiliary linear function $f(x) = b + \beta_1 x$ from equation `(2.4)`. -/
noncomputable def sisiAuxF (b β₁ x : ℝ) : ℝ :=
  b + β₁ * x

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiAuxF`. -/
theorem sisiAuxF_def (b β₁ x : ℝ) :
    sisiAuxF b β₁ x = b + β₁ * x :=
  rfl

/-- Right-hand auxiliary rational function
$g(x) = \frac{b \beta_1 k_1}{b + \alpha} +
\frac{\alpha \beta_1 \beta_2 k_2 x}{(b + \beta_2 x)(b + \alpha)}$
from equation `(2.4)`. -/
noncomputable def sisiAuxG (b α β₁ β₂ k₁ k₂ x : ℝ) : ℝ :=
  b * β₁ * k₁ / (b + α) + α * β₁ * β₂ * k₂ * x / ((b + β₂ * x) * (b + α))

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiAuxG`. -/
theorem sisiAuxG_def (b α β₁ β₂ k₁ k₂ x : ℝ) :
    sisiAuxG b α β₁ β₂ k₁ k₂ x =
      b * β₁ * k₁ / (b + α) + α * β₁ * β₂ * k₂ * x / ((b + β₂ * x) * (b + α)) :=
  rfl

/-- For $0 < b$, $0 \le \alpha$, $0 < \beta_1$, $0 \le \beta_2$, and $0 \le x$, the endemic
fixed-point equation `(2.3)` holds at $x$ if and only if $f(x) = g(x)$. -/
theorem isSisiEndemicRoot_iff_sisiAuxF_eq_sisiAuxG {b α β₁ β₂ k₁ k₂ x : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hx : 0 ≤ x) :
    IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ x ↔
      sisiAuxF b β₁ x = sisiAuxG b α β₁ β₂ k₁ k₂ x := by
  have hd1 : 0 < b + β₁ * x := by nlinarith
  have hd2 : 0 < b + β₂ * x := by nlinarith
  have hd3 : 0 < b + α := by linarith
  rw [isSisiEndemicRoot_iff, sisiAuxF_def, sisiAuxG_def]
  constructor <;> intro h <;> field_simp [hd1.ne', hd2.ne', hd3.ne'] at h ⊢ <;> linarith

/-- Quadratic polynomial equivalence for `(2.3)`: for $0 < b$, $0 \le \alpha, \beta_1, \beta_2$,
and $0 \le A$, `IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A` holds if and only if
$c_2 A^2 + c_1 A + c_0 = 0$. -/
theorem isSisiEndemicRoot_iff_quad_eq_zero {b α β₁ β₂ k₁ k₂ A : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hA : 0 ≤ A) :
    IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ↔
      β₁ * β₂ * (b + α) * A ^ 2 +
        (b * (β₁ + β₂) * (b + α) - b * β₁ * β₂ * k₁ - α * β₁ * β₂ * k₂) * A +
        b ^ 2 * (b + α - β₁ * k₁) = 0 := by
  have hd1 : 0 < b + β₁ * A := by nlinarith
  have hd2 : 0 < b + β₂ * A := by nlinarith
  have hd3 : 0 < b + α := by linarith
  rw [isSisiEndemicRoot_iff]
  constructor <;> intro h <;> field_simp [hd1.ne', hd2.ne', hd3.ne'] at h ⊢ <;> linarith

/-- Theorem 2.4(i): when $\beta_1 k_1 = b + \alpha$ and $b \beta_1 k_1 < \alpha \beta_2 k_2$ (with
$0 < b, \alpha, \beta_1, \beta_2, k_1$), equation `(2.3)` has a unique positive solution, namely
$A = \frac{\alpha \beta_2 k_2 - b \beta_1 k_1}{\beta_1 \beta_2 k_1}$. -/
theorem existsUnique_pos_sisiEndemicRoot_of_eq {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁)
    (hcrit : β₁ * k₁ = b + α) (hgt : b * β₁ * k₁ < α * β₂ * k₂) :
    ∃! A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A := by
  have hba_nn : 0 ≤ α := hα.le
  set A₀ := (α * β₂ * k₂ - b * β₁ * k₁) / (β₁ * β₂ * k₁)
  have hden : 0 < β₁ * β₂ * k₁ := mul_pos (mul_pos hβ₁ hβ₂) hk₁
  have hA₀_pos : 0 < A₀ := div_pos (by linarith) hden
  refine ⟨A₀, ⟨hA₀_pos, ?_⟩, fun A ⟨hA_pos, hA_root⟩ ↦ ?_⟩
  · rw [isSisiEndemicRoot_iff_quad_eq_zero hb hba_nn hβ₁.le hβ₂.le hA₀_pos.le, ← hcrit]
    dsimp [A₀]
    field_simp [hβ₁.ne', hβ₂.ne', hk₁.ne']
    ring
  · rw [isSisiEndemicRoot_iff_quad_eq_zero hb hba_nn hβ₁.le hβ₂.le hA_pos.le, ← hcrit] at hA_root
    have hfac : β₁ * A * (β₁ * β₂ * k₁ * A - (α * β₂ * k₂ - b * β₁ * k₁)) = 0 := by
      linarith
    have hlin : β₁ * β₂ * k₁ * A - (α * β₂ * k₂ - b * β₁ * k₁) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hβ₁.ne' hA_pos.ne')
    dsimp [A₀]
    rw [eq_div_iff hden.ne']
    linarith

private lemma existsUnique_pos_quad_of_c0_neg {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    ∃! x : ℝ, 0 < x ∧ a * x ^ 2 + b * x + c = 0 := by
  set d := b ^ 2 - 4 * a * c
  have hd_gt : b ^ 2 < d := by
    dsimp [d]
    nlinarith
  have hd_pos : 0 < d := (sq_nonneg b).trans_lt hd_gt
  set s := √d
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hnum_pos : 0 < -b + s := by
    have h1 : (-b) ^ 2 < s ^ 2 := by simpa [hs_sq] using hd_gt
    nlinarith [hs_pos]
  have hnum_neg : -b - s < 0 := by
    have h1 : b ^ 2 < s ^ 2 := by simpa [hs_sq] using hd_gt
    nlinarith [hs_pos]
  set x₀ := (-b + s) / (2 * a)
  have hx₀_pos : 0 < x₀ := div_pos hnum_pos (by linarith)
  refine ⟨x₀, ⟨hx₀_pos, ?_⟩, fun x ⟨hx_pos, hx_eq⟩ ↦ ?_⟩
  · dsimp [x₀]
    have hcalc : a * ((-b + s) / (2 * a)) ^ 2 + b * ((-b + s) / (2 * a)) + c =
        (s ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
      field_simp [ha.ne']
      ring
    rw [hcalc, hs_sq]
    dsimp [d]
    ring
  · have hprod : (2 * a * x + b - s) * (2 * a * x + b + s) = 0 := by
      calc
        (2 * a * x + b - s) * (2 * a * x + b + s)
          = (2 * a * x + b) ^ 2 - s ^ 2 := by ring
        _ = 4 * a * (a * x ^ 2 + b * x + c) := by
          rw [hs_sq]
          dsimp [d]
          ring
        _ = 0 := by rw [hx_eq, mul_zero]
    rcases mul_eq_zero.mp hprod with hleft | hright
    · dsimp [x₀]
      rw [eq_div_iff (by linarith : 2 * a ≠ 0)]
      linarith
    · exfalso
      nlinarith [hx_pos, ha, hnum_neg]

/-- Theorem 2.4(ii): when $b + \alpha < \beta_1 k_1$ (with $0 < b, \beta_1$ and
$0 \le \alpha, \beta_2$), equation `(2.3)` has a unique positive solution for every
$k_2 \in \mathbb{R}$. -/
theorem existsUnique_pos_sisiEndemicRoot_of_gt {b α β₁ β₂ k₁ : ℝ} (k₂ : ℝ)
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    (hgt : b + α < β₁ * k₁) :
    ∃! A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A := by
  have hba : 0 < b + α := by linarith
  rcases eq_or_lt_of_le hβ₂ with rfl | hβ₂_pos
  · set A₀ := b * (β₁ * k₁ - b - α) / (β₁ * (b + α))
    have hden : 0 < β₁ * (b + α) := mul_pos hβ₁ hba
    have hA₀_pos : 0 < A₀ := div_pos (mul_pos hb (by linarith)) hden
    refine ⟨A₀, ⟨hA₀_pos, ?_⟩, fun A ⟨hA_pos, hA_root⟩ ↦ ?_⟩
    · rw [isSisiEndemicRoot_iff_quad_eq_zero hb hα hβ₁.le le_rfl hA₀_pos.le]
      dsimp [A₀]
      field_simp [hβ₁.ne', hba.ne']
      ring
    · rw [isSisiEndemicRoot_iff_quad_eq_zero hb hα hβ₁.le le_rfl hA_pos.le] at hA_root
      have hlin : b * (β₁ * (b + α) * A - b * (β₁ * k₁ - b - α)) = 0 := by linarith
      have hlin' : β₁ * (b + α) * A - b * (β₁ * k₁ - b - α) = 0 :=
        (mul_eq_zero.mp hlin).resolve_left hb.ne'
      dsimp [A₀]
      rw [eq_div_iff hden.ne']
      linarith
  · have hc2 : 0 < β₁ * β₂ * (b + α) := mul_pos (mul_pos hβ₁ hβ₂_pos) hba
    have hc0 : b ^ 2 * (b + α - β₁ * k₁) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hb) (by linarith)
    obtain ⟨A₀, ⟨hA₀_pos, hA₀_quad⟩, huniq⟩ := existsUnique_pos_quad_of_c0_neg (b :=
      b * (β₁ + β₂) * (b + α) - b * β₁ * β₂ * k₁ - α * β₁ * β₂ * k₂) hc2 hc0
    refine ⟨A₀, ⟨hA₀_pos, (isSisiEndemicRoot_iff_quad_eq_zero hb hα hβ₁.le hβ₂ hA₀_pos.le).mpr
      hA₀_quad⟩, fun A ⟨hA_pos, hA_root⟩ ↦ huniq A ⟨hA_pos,
      (isSisiEndemicRoot_iff_quad_eq_zero hb hα hβ₁.le hβ₂ hA_pos.le).mp hA_root⟩⟩

/-- Combined existence and uniqueness of a positive endemic root under Theorem 2.4(i) or (ii). -/
theorem existsUnique_pos_sisiEndemicRoot {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁)
    (hcond : b + α < β₁ * k₁ ∨ (β₁ * k₁ = b + α ∧ b * β₁ * k₁ < α * β₂ * k₂)) :
    ∃! A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A := by
  rcases hcond with hgt | ⟨hcrit, hgt⟩
  · exact existsUnique_pos_sisiEndemicRoot_of_gt k₂ hb hα.le hβ₁ hβ₂.le hgt
  · exact existsUnique_pos_sisiEndemicRoot_of_eq hb hα hβ₁ hβ₂ hk₁ hcrit hgt

/-- Canonical unique positive solution $A^* > 0$ of `(2.3)` in the regimes of Theorem 2.4(i) and
(ii). -/
noncomputable def sisiUniqueEndemicRoot {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁)
    (hcond : b + α < β₁ * k₁ ∨ (β₁ * k₁ = b + α ∧ b * β₁ * k₁ < α * β₂ * k₂)) : ℝ :=
  (existsUnique_pos_sisiEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond).choose

/-- Defining existence and uniqueness specification for
`Papers.arxiv_2111_13430.sisiUniqueEndemicRoot`. -/
theorem sisiUniqueEndemicRoot_spec {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁)
    (hcond : b + α < β₁ * k₁ ∨ (β₁ * k₁ = b + α ∧ b * β₁ * k₁ < α * β₂ * k₂)) :
    (0 < sisiUniqueEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond ∧
      IsSisiEndemicRoot b α β₁ β₂ k₁ k₂
        (sisiUniqueEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond)) ∧
      ∀ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A →
        A = sisiUniqueEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond :=
  (existsUnique_pos_sisiEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond).choose_spec

/-- Row 19 of Proposition 2.3 (in the unique-endemic-root regimes of Theorem 2.4(i)–(ii)): when
$0 < b, \alpha, \beta_1, \beta_2, k_1$, $0 \le k_2$, and either $b + \alpha < \beta_1 k_1$ or
($\beta_1 k_1 = b + \alpha$ and $b \beta_1 k_1 < \alpha \beta_2 k_2$), the simplex fixed-point set
is $\{\lambda_1, \lambda_{17}(A^*)\}$. -/
theorem sisiSimplexFixedPts_eq_pair_sisiLambda17 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂)
    (hcond : b + α < β₁ * k₁ ∨ (β₁ * k₁ = b + α ∧ b * β₁ * k₁ < α * β₂ * k₂)) :
    sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ =
      {sisiLambda1,
        sisiLambda17 b α β₁ β₂ (sisiUniqueEndemicRoot hb hα hβ₁ hβ₂ hk₁ hcond)} := by
  obtain ⟨⟨hA_pos, hA_root⟩, hA_uniq⟩ :=
    sisiUniqueEndemicRoot_spec hb hα hβ₁ hβ₂ hk₁ hcond
  rw [sisiSimplexFixedPts_eq_of_b_pos hb hα.le hβ₁.le hβ₂.le hk₁.le hk₂]
  ext w
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨A, _, hpos, hroot, rfl⟩
    rw [hA_uniq A ⟨hpos, hroot⟩]
  · rintro rfl
    exact ⟨_, hβ₁, hA_pos, hA_root, rfl⟩

/-- Row 19 of Proposition 2.3 phrased with the source product positivity hypothesis
$0 < \alpha b \beta_1 \beta_2 k_1$ on nonnegative parameters. -/
theorem sisiSimplexFixedPts_eq_of_mul_pos {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hmul : 0 < α * b * β₁ * β₂ * k₁)
    (hcond : b + α < β₁ * k₁ ∨ (β₁ * k₁ = b + α ∧ b * β₁ * k₁ < α * β₂ * k₂)) :
    ∃! A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ∧
      sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ = {sisiLambda1, sisiLambda17 b α β₁ β₂ A} := by
  have h1234 : 0 < α * b * β₁ * β₂ := pos_of_mul_pos_left hmul hk₁
  have h123 : 0 < α * b * β₁ := pos_of_mul_pos_left h1234 hβ₂
  have h12 : 0 < α * b := pos_of_mul_pos_left h123 hβ₁
  have hα_pos : 0 < α := pos_of_mul_pos_left h12 hb
  have hb_pos : 0 < b := pos_of_mul_pos_right h12 hα
  have hβ₁_pos : 0 < β₁ := pos_of_mul_pos_right h123 (mul_nonneg hα hb)
  have hβ₂_pos : 0 < β₂ := pos_of_mul_pos_right h1234 (mul_nonneg (mul_nonneg hα hb) hβ₁)
  have hk₁_pos : 0 < k₁ :=
    pos_of_mul_pos_right hmul (mul_nonneg (mul_nonneg (mul_nonneg hα hb) hβ₁) hβ₂)
  obtain ⟨⟨hA_pos, hA_root⟩, hA_uniq⟩ :=
    sisiUniqueEndemicRoot_spec hb_pos hα_pos hβ₁_pos hβ₂_pos hk₁_pos hcond
  refine ⟨sisiUniqueEndemicRoot hb_pos hα_pos hβ₁_pos hβ₂_pos hk₁_pos hcond,
    ⟨hA_pos, hA_root,
      sisiSimplexFixedPts_eq_pair_sisiLambda17 hb_pos hα_pos hβ₁_pos hβ₂_pos hk₁_pos hk₂ hcond⟩,
    fun A ⟨hpos, hroot, _⟩ ↦ hA_uniq A ⟨hpos, hroot⟩⟩

/-- Critical reinfection infectivity threshold
$k_2^* = \frac{b(b + \alpha)}{\alpha \beta_2}
\bigl(1 + \sqrt{\frac{\beta_2}{\beta_1}\bigl(1 - \frac{\beta_1 k_1}{b + \alpha}\bigr)}\bigr)^2$
governing the subcritical backward bifurcation of `(2.3)` when $\beta_1 k_1 < b + \alpha$. -/
noncomputable def sisiCritK2 (b α β₁ β₂ k₁ : ℝ) : ℝ :=
  b * (b + α) / (α * β₂) * (1 + √(β₂ / β₁ * (1 - β₁ * k₁ / (b + α)))) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiCritK2`. -/
theorem sisiCritK2_def (b α β₁ β₂ k₁ : ℝ) :
    sisiCritK2 b α β₁ β₂ k₁ =
      b * (b + α) / (α * β₂) * (1 + √(β₂ / β₁ * (1 - β₁ * k₁ / (b + α)))) ^ 2 :=
  rfl

/-- Sharp repaired Theorem 2.4(iii): in the subcritical regime $\beta_1 k_1 < b + \alpha$ (with
$0 < b, \alpha, \beta_1, \beta_2$), equation `(2.3)` has **no** positive
solution if and only if $k_2 < \mathrm{sisiCritK2}(b, \alpha, \beta_1, \beta_2, k_1)$. -/
theorem not_exists_pos_sisiEndemicRoot_iff_lt_sisiCritK2 {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 < b) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hlt : β₁ * k₁ < b + α) :
    (¬ ∃ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A) ↔
      k₂ < sisiCritK2 b α β₁ β₂ k₁ := by
  have hba : 0 < b + α := by linarith
  set rad := β₂ / β₁ * (1 - β₁ * k₁ / (b + α))
  have hrad_pos : 0 < rad := by
    dsimp [rad]
    refine mul_pos (div_pos hβ₂ hβ₁) ?_
    rw [sub_pos, div_lt_one hba]
    exact hlt
  set r := √rad
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_pos
  have hr_sq : r ^ 2 = rad := Real.sq_sqrt hrad_pos.le
  have hr_rel : β₁ * (b + α) * r ^ 2 = β₂ * (b + α - β₁ * k₁) := by
    rw [hr_sq]
    dsimp [rad]
    field_simp [hβ₁.ne', hba.ne']
  set c₂ := β₁ * β₂ * (b + α)
  set c₁ := b * (β₁ + β₂) * (b + α) - b * β₁ * β₂ * k₁ - α * β₁ * β₂ * k₂
  set c₀ := b ^ 2 * (b + α - β₁ * k₁)
  have hquad_id : ∀ A : ℝ,
      c₂ * A ^ 2 + c₁ * A + c₀ =
        β₁ / β₂ * (b + α) * (β₂ * A - b * r) ^ 2 +
          α * β₁ * β₂ * (sisiCritK2 b α β₁ β₂ k₁ - k₂) * A := fun A ↦ by
    rw [sisiCritK2_def]
    change c₂ * A ^ 2 + c₁ * A + c₀ =
      β₁ / β₂ * (b + α) * (β₂ * A - b * r) ^ 2 +
        α * β₁ * β₂ * (b * (b + α) / (α * β₂) * (1 + r) ^ 2 - k₂) * A
    dsimp [c₂, c₁, c₀]
    field_simp [hβ₂.ne', hα.ne']
    linear_combination -b * (b + β₂ * A) * hr_rel
  constructor
  · intro hno
    by_contra hk₂_ge
    push Not at hk₂_ge
    set A_min := b * r / β₂
    have hA_min_pos : 0 < A_min := div_pos (mul_pos hb hr_pos) hβ₂
    have hval_min : c₂ * A_min ^ 2 + c₁ * A_min + c₀ ≤ 0 := by
      rw [hquad_id A_min]
      have hsq0 : β₂ * A_min - b * r = 0 := by
        dsimp [A_min]
        field_simp [hβ₂.ne']
        ring
      rw [hsq0, sq, mul_zero, mul_zero, zero_add]
      have hfac1 : 0 < α * β₁ * β₂ := mul_pos (mul_pos hα hβ₁) hβ₂
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hfac1.le (sub_nonpos.mpr hk₂_ge), hA_min_pos]
    have hc2_pos : 0 < c₂ := mul_pos (mul_pos hβ₁ hβ₂) hba
    have hc0_pos : 0 < c₀ := mul_pos (sq_pos_of_pos hb) (by linarith)
    have hc1_neg : c₁ < 0 := by
      have : c₁ * A_min < 0 := by
        nlinarith [mul_pos hc2_pos (sq_pos_of_pos hA_min_pos), hc0_pos, hval_min]
      nlinarith [hA_min_pos]
    set disc := c₁ ^ 2 - 4 * c₂ * c₀
    have hdisc_nn : 0 ≤ disc := by
      have hid :
          (2 * c₂ * A_min + c₁) ^ 2 - 4 * c₂ * (c₂ * A_min ^ 2 + c₁ * A_min + c₀) = disc := by
        dsimp [disc]
        ring
      nlinarith [sq_nonneg (2 * c₂ * A_min + c₁), hc2_pos, hval_min]
    set A_root := (-c₁ + √disc) / (2 * c₂)
    have hA_root_pos : 0 < A_root :=
      div_pos (by linarith [Real.sqrt_nonneg disc]) (by linarith)
    have hA_root_eq : c₂ * A_root ^ 2 + c₁ * A_root + c₀ = 0 := by
      dsimp [A_root]
      have hcalc : c₂ * ((-c₁ + √disc) / (2 * c₂)) ^ 2 + c₁ * ((-c₁ + √disc) / (2 * c₂)) + c₀ =
          ((√disc) ^ 2 - disc) / (4 * c₂) := by
        dsimp [disc]
        field_simp [hc2_pos.ne']
        ring
      rw [hcalc, Real.sq_sqrt hdisc_nn, sub_self, zero_div]
    exact hno ⟨A_root, hA_root_pos,
      (isSisiEndemicRoot_iff_quad_eq_zero hb hα.le hβ₁.le hβ₂.le hA_root_pos.le).mpr hA_root_eq⟩
  · rintro hk₂_lt ⟨A, hA_pos, hA_root⟩
    have hquad0 : c₂ * A ^ 2 + c₁ * A + c₀ = 0 :=
      (isSisiEndemicRoot_iff_quad_eq_zero hb hα.le hβ₁.le hβ₂.le hA_pos.le).mp hA_root
    rw [hquad_id A] at hquad0
    have hterm1 : 0 ≤ β₁ / β₂ * (b + α) * (β₂ * A - b * r) ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg hβ₁.le hβ₂.le) hba.le) (sq_nonneg _)
    have hterm2 : 0 < α * β₁ * β₂ * (sisiCritK2 b α β₁ β₂ k₁ - k₂) * A :=
      mul_pos (mul_pos (mul_pos (mul_pos hα hβ₁) hβ₂) (sub_pos.mpr hk₂_lt)) hA_pos
    linarith

/-- In the subcritical regime $\beta_1 k_1 \le b + \alpha$ when $k_2 = 0$ (no reinfection
infectivity), equation `(2.3)` admits no positive root. -/
theorem not_exists_pos_sisiEndemicRoot_of_k2_eq_zero {b α β₁ β₂ k₁ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hle : β₁ * k₁ ≤ b + α) :
    ¬ ∃ A : ℝ, 0 < A ∧ IsSisiEndemicRoot b α β₁ β₂ k₁ 0 A := by
  rintro ⟨A, hA_pos, hroot⟩
  have hq := (isSisiEndemicRoot_iff_quad_eq_zero hb hα hβ₁ hβ₂ hA_pos.le).mp hroot
  have hba : 0 < b + α := by linarith
  have h1 : 0 ≤ β₁ * β₂ * (b + α) * A ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ₁ hβ₂) hba.le) (sq_nonneg A)
  have h2 : 0 ≤ b ^ 2 * (b + α - β₁ * k₁) :=
    mul_nonneg (sq_nonneg b) (by linarith)
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
  · simp only [zero_mul, mul_zero, zero_add, sub_zero] at hq
    have hpos1 : 0 < b ^ 2 * (b + α) := mul_pos (sq_pos_of_pos hb) hba
    have hnn1 : 0 ≤ b * β₂ * (b + α) * A :=
      mul_nonneg (mul_nonneg (mul_nonneg hb.le hβ₂) hba.le) hA_pos.le
    linarith
  · have h3 : 0 < (b * (β₁ + β₂) * (b + α) - b * β₁ * β₂ * k₁ - α * β₁ * β₂ * 0) * A := by
      have hcoef : b * (β₁ + β₂) * (b + α) - b * β₁ * β₂ * k₁ - α * β₁ * β₂ * 0 =
          b * β₁ * (b + α) + b * β₂ * (b + α - β₁ * k₁) := by ring
      rw [hcoef]
      refine mul_pos (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hb hβ₁_pos) hba) ?_) hA_pos
      exact mul_nonneg (mul_nonneg hb.le hβ₂) (by linarith)
    linarith

/-- Rational QSO counterexample for Theorem 2.4(iii) and Proposition 2.3's $\alpha b \beta_1 \beta_2
k_1 > 0$ row: at $(b, \alpha, \beta_1, \beta_2, k_1, k_2) =
(\tfrac{1}{10}, \tfrac{1}{2}, \tfrac{1}{2}, 1, \tfrac{1}{5}, \tfrac{7}{10})$, all six parameters
are strictly positive, `(2.2)` (`IsSisiQSOCond`) holds, and $\beta_1 k_1 < b + \alpha$, yet `(2.3)`
admits two distinct positive solutions $A_1 = \tfrac{1}{15}$ and $A_2 = \tfrac{1}{4}$, producing
three pairwise distinct fixed points in `sisiSimplexFixedPts`. -/
theorem counterexample_thm24_subcritical :
    IsSisiQSOCond (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) ∧
      0 < (1 / 2 : ℝ) * (1 / 10) * (1 / 2) * 1 * (1 / 5) ∧
      (1 / 2 : ℝ) * (1 / 5) < 1 / 10 + 1 / 2 ∧
      IsSisiEndemicRoot (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) (1 / 15) ∧
      IsSisiEndemicRoot (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) (1 / 4) ∧
      sisiLambda1 ∈ sisiSimplexFixedPts (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) ∧
      sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 15) ∈
        sisiSimplexFixedPts (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) ∧
      sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 4) ∈
        sisiSimplexFixedPts (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) ∧
      sisiLambda1 ≠ sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 15) ∧
      sisiLambda1 ≠ sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 4) ∧
      sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 15) ≠
        sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 4) := by
  have hcond : IsSisiQSOCond (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) := by
    rw [isSisiQSOCond_iff]
    norm_num
  have hr1 : IsSisiEndemicRoot (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) (1 / 15) := by
    rw [isSisiEndemicRoot_iff]
    norm_num
  have hr2 : IsSisiEndemicRoot (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) (1 / 4) := by
    rw [isSisiEndemicRoot_iff]
    norm_num
  have hfp17_1 :
      sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 15) ∈
        sisiSimplexFixedPts (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) :=
    sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr1
  have hfp17_2 :
      sisiLambda17 (1 / 10) (1 / 2) (1 / 2) 1 (1 / 4) ∈
        sisiSimplexFixedPts (1 / 10) (1 / 2) (1 / 2) 1 (1 / 5) (7 / 10) :=
    sisiLambda17_mem_sisiSimplexFixedPts_of_isSisiEndemicRoot
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr2
  refine ⟨hcond, by norm_num, by norm_num, hr1, hr2,
    sisiLambda1_mem_sisiSimplexFixedPts _ _ _ _ _ _, hfp17_1, hfp17_2, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp only [sisiLambda1_zero, sisiLambda17_zero] at h0
    norm_num at h0
  · intro h
    have h0 := congr_fun h 0
    simp only [sisiLambda1_zero, sisiLambda17_zero] at h0
    norm_num at h0
  · intro h
    have h0 := congr_fun h 0
    simp only [sisiLambda17_zero] at h0
    norm_num at h0

end Theorem24

end Papers.arxiv_2111_13430
