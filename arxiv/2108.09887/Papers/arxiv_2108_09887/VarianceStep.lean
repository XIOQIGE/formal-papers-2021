module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.QuadTraceForms

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Conditional Variance Bounds for `quadTraceFour` (Steps 1a–1b)

Formalizes Steps 1a and 1b of Section 4.2 (`lowerbound.tex`, lines 151–303) and Appendix B
(`appendix.tex`, lines 36–76) of Yi Li and David P. Woodruff, *The Product of Gaussian Matrices is
Close to Gaussian* (`arXiv:2108.09887v1`), under standard Lean axioms:

- **Step 1a (`\label{eqn:Var_G term in U}`)**: `variance_quadTraceFour_stdGaussianMatrix_le`
  (absorbing the omitted symmetric $j' = s \neq j$ case into the explicit constant $160$).
- **Step 1b (`\label{eqn:second_term_in U}`)**: `integral_quadTraceFour_stdGaussianMatrix` and
  `variance_step1b_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Step 1a: Conditional Variance Bound for `quadTraceFour` -/

section Step1a

private lemma prod_gaussian_pow_subset' {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (S : Finset ι) (hS : ∀ k ∉ S, e k = 0) :
    (∏ k : ι, ∫ t : ℝ, t ^ e k ∂(gaussianReal 0 1)) =
      ∏ k ∈ S, ∫ t : ℝ, t ^ e k ∂(gaussianReal 0 1) := by
  rw [← Finset.prod_subset (Finset.subset_univ S)]; intro k _ hkS; simp [hS k hkS]

private lemma integral_sq_g01' : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1

private lemma integral_pow_four_g01' : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := integral_sub_pow_two_mul_gaussianReal 0 1 2
  norm_num [Nat.doubleFactorial] at h; simpa using h

private lemma prod_pow_ite_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (a : ι) (m : ℕ) : ∏ k : ι, x k ^ (if k = a then m else 0) = x a ^ m := by
  simp [Finset.prod_ite_eq']

private lemma integral_six_step1a_prod {p q : ℕ} (r u u' : Fin p) (s j j' : Fin q) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G u s * G u' s * G u j * G r j * G u' j' * G r j'
        ∂(stdGaussianMatrix p q) =
      ∏ k : Fin p × Fin q, ∫ t : ℝ,
        t ^ ((if k = (u, s) then 1 else 0) + (if k = (u', s) then 1 else 0) +
          (if k = (u, j) then 1 else 0) + (if k = (r, j) then 1 else 0) +
          (if k = (u', j') then 1 else 0) + (if k = (r, j') then 1 else 0))
        ∂(gaussianReal 0 1) := by
  let c : Fin p × Fin q → ℕ := fun k ↦
    (if k = (u, s) then 1 else 0) + (if k = (u', s) then 1 else 0) +
    (if k = (u, j) then 1 else 0) + (if k = (r, j) then 1 else 0) +
    (if k = (u', j') then 1 else 0) + (if k = (r, j') then 1 else 0)
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
      G u s * G u' s * G u j * G r j * G u' j' * G r j') =
      fun G ↦ ∏ k : Fin p × Fin q, G k.1 k.2 ^ c k from funext fun G ↦ by
    simp only [c, pow_add, pow_one, Finset.prod_mul_distrib,
      prod_pow_ite_eq' (fun k : Fin p × Fin q ↦ G k.1 k.2)],
    integral_prod_entries_stdGaussianMatrix]

private lemma six_step1a_distinct {p q : ℕ} (r u u' : Fin p) {s j j' : Fin q}
    (hsj : s ≠ j) (hsj' : s ≠ j') (hjj' : j ≠ j') :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G u s * G u' s * G u j * G r j * G u' j' * G r j'
        ∂(stdGaussianMatrix p q) = if u = r ∧ u' = r then 1 else 0 := by
  rw [integral_six_step1a_prod]
  by_cases hur : u = r
  · subst hur; by_cases hu'u : u' = u
    · subst hu'u
      have h1 : (u', s) ∉ ({(u', j), (u', j')} : Finset (Fin p × Fin q)) := by
        simp [Prod.ext_iff, hsj, hsj']
      have h2 : (u', j) ≠ (u', j') := fun h ↦ hjj' (Prod.ext_iff.mp h).2
      rw [prod_gaussian_pow_subset' _ {(u', s), (u', j), (u', j')} (fun k hk ↦ by simp_all),
        Finset.prod_insert h1, Finset.prod_pair h2]
      simp [Prod.ext_iff, hsj, hsj', hjj', Ne.symm hsj, Ne.symm hsj', Ne.symm hjj',
        integral_sq_g01']
    · refine (Finset.prod_eq_zero (Finset.mem_univ (u', s)) ?_).trans (by simp [hu'u])
      simp [Prod.ext_iff, hu'u, hsj, hsj']
  · refine (Finset.prod_eq_zero (Finset.mem_univ (u, j)) ?_).trans (by simp [hur])
    simp [Prod.ext_iff, hur, Ne.symm hsj, hjj']

private lemma six_step1a_two_cols_le {p q : ℕ} (a b c d : Fin p) {s t : Fin q} (hst : s ≠ t) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G a s * G b s * G c s * G d s * G c t * G d t
        ∂(stdGaussianMatrix p q) ≤ 3 * (if c = d then 1 else 0) := by
  have heq : (∫ G : Matrix (Fin p) (Fin q) ℝ, G a s * G b s * G c s * G d s * G c t * G d t
      ∂(stdGaussianMatrix p q)) =
      ∏ k : Fin p × Fin q, ∫ x : ℝ,
        x ^ ((if k = (a, s) then 1 else 0) + (if k = (b, s) then 1 else 0) +
          (if k = (c, s) then 1 else 0) + (if k = (d, s) then 1 else 0) +
          (if k = (c, t) then 1 else 0) + (if k = (d, t) then 1 else 0))
        ∂(gaussianReal 0 1) := by
    let e : Fin p × Fin q → ℕ := fun k ↦
      (if k = (a, s) then 1 else 0) + (if k = (b, s) then 1 else 0) +
      (if k = (c, s) then 1 else 0) + (if k = (d, s) then 1 else 0) +
      (if k = (c, t) then 1 else 0) + (if k = (d, t) then 1 else 0)
    rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G a s * G b s * G c s * G d s * G c t * G d t) =
        fun G ↦ ∏ k : Fin p × Fin q, G k.1 k.2 ^ e k from funext fun G ↦ by
      simp only [e, pow_add, pow_one, Finset.prod_mul_distrib,
        prod_pow_ite_eq' (fun k : Fin p × Fin q ↦ G k.1 k.2)],
      integral_prod_entries_stdGaussianMatrix]
  rw [heq]
  by_cases hcd : c = d
  · subst hcd; simp only [↓reduceIte, mul_one]
    by_cases hac : a = c
    · subst hac; by_cases hbc : b = a
      · subst hbc
        have hst' : (b, s) ≠ (b, t) := fun h ↦ hst (Prod.ext_iff.mp h).2
        rw [prod_gaussian_pow_subset' _ {(b, s), (b, t)} (fun k hk ↦ by simp_all),
          Finset.prod_pair hst']
        simp [Prod.ext_iff, hst, Ne.symm hst, integral_pow_four_g01', integral_sq_g01']
      · refine (Finset.prod_eq_zero (Finset.mem_univ (b, s)) ?_).le.trans (by norm_num)
        simp [Prod.ext_iff, hbc, hst]
    · by_cases hab : a = b
      · subst hab
        have h1 : (a, s) ∉ ({(c, s), (c, t)} : Finset (Fin p × Fin q)) := by
          simp [Prod.ext_iff, hac, hst]
        have h2 : (c, s) ≠ (c, t) := fun h ↦ hst (Prod.ext_iff.mp h).2
        rw [prod_gaussian_pow_subset' _ {(a, s), (c, s), (c, t)} (fun k hk ↦ by simp_all),
          Finset.prod_insert h1, Finset.prod_pair h2]
        simp [Prod.ext_iff, hst, Ne.symm hst, hac, Ne.symm hac, integral_sq_g01']
      · refine (Finset.prod_eq_zero (Finset.mem_univ (a, s)) ?_).le.trans (by norm_num)
        simp [Prod.ext_iff, hab, hac, hst]
  · simp only [hcd, ↓reduceIte, mul_zero]
    refine (Finset.prod_eq_zero (Finset.mem_univ (c, t)) ?_).le
    simp [Prod.ext_iff, hcd, Ne.symm hst]

private lemma fderiv_quadTraceFour_diagonal_sq {p q : ℕ} (lam : Fin p → ℝ)
    (G : Matrix (Fin p) (Fin q) ℝ) (r : Fin p) (s : Fin q) :
    (fderiv ℝ (quadTraceFour (diagonal lam)) G (Matrix.single r s 1)) ^ 2 =
      ∑ j : Fin q, ∑ j' : Fin q, ∑ u : Fin p, ∑ u' : Fin p,
        16 * (lam r) ^ 2 * lam u * lam u' *
          (G u s * G u' s * G u j * G r j * G u' j' * G r j') := by
  have hlin : 4 * (diagonal lam * G * Gᵀ * diagonal lam * G) r s =
      ∑ j : Fin q, ∑ u : Fin p, 4 * lam r * lam u * G u s * G u j * G r j := by
    rw [show diagonal lam * G * Gᵀ * diagonal lam * G =
        (diagonal lam * G) * (Gᵀ * (diagonal lam * G)) by simp [Matrix.mul_assoc],
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [Matrix.transpose_apply, Matrix.diagonal_mul]; ring
  rw [fderiv_quadTraceFour_single (Matrix.diagonal_transpose lam) G r s, hlin, sq_sum2_eq]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring

private lemma sum_fderiv_quadTraceFour_diagonal_sq_le {p q : ℕ} {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    ∑ r : Fin p, ∑ s : Fin q,
        ∫ G, (fderiv ℝ (quadTraceFour (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) ≤
      160 * ((q : ℝ) ^ 3 * (∑ i : Fin p, (lam i) ^ 4) +
        (q : ℝ) ^ 2 * (∑ i : Fin p, (lam i) ^ 2) ^ 2 +
        (q : ℝ) ^ 2 * (∑ i : Fin p, lam i) *
          Real.sqrt (∑ i : Fin p, (lam i) ^ 2) * Real.sqrt (∑ i : Fin p, (lam i) ^ 4) +
        (q : ℝ) * (∑ i : Fin p, lam i) ^ 2 * (∑ i : Fin p, (lam i) ^ 2)) := by
  let T₁ : ℝ := ∑ i : Fin p, lam i; let T₂ : ℝ := ∑ i : Fin p, (lam i) ^ 2
  let T₃ : ℝ := ∑ i : Fin p, (lam i) ^ 3; let T₄ : ℝ := ∑ i : Fin p, (lam i) ^ 4
  have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun i _ ↦ hlam i
  have hT₂_nn : 0 ≤ T₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT₃_nn : 0 ≤ T₃ := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hlam i) 3
  have hT₄_nn : 0 ≤ T₄ := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hlam i) 4
  have hT₃_le : T₁ * T₃ ≤ T₁ * Real.sqrt T₂ * Real.sqrt T₄ := by
    calc T₁ * T₃ ≤ T₁ * (Real.sqrt T₂ * Real.sqrt T₄) :=
          mul_le_mul_of_nonneg_left (sum_cube_le_sqrt_sum_sq_mul_sqrt_sum_pow_four hlam) hT₁_nn
      _ = T₁ * Real.sqrt T₂ * Real.sqrt T₄ := by ring
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hsum_swap : ∑ r : Fin p, ∑ s : Fin q,
        ∫ G, (fderiv ℝ (quadTraceFour (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) =
      ∑ s : Fin q, ∑ j : Fin q, ∑ j' : Fin q, ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        16 * (lam r) ^ 2 * lam u * lam u' *
          ∫ G, G u s * G u' s * G u j * G r j * G u' j' * G r j'
            ∂(stdGaussianMatrix p q) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hint_r (r : Fin p) :
        ∫ G, (fderiv ℝ (quadTraceFour (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) =
        ∑ j : Fin q, ∑ j' : Fin q, ∑ u : Fin p, ∑ u' : Fin p,
          16 * (lam r) ^ 2 * lam u * lam u' *
            ∫ G, G u s * G u' s * G u j * G r j * G u' j' * G r j'
              ∂(stdGaussianMatrix p q) := by
      simp_rw [fderiv_quadTraceFour_diagonal_sq]
      rw [integral_finsetSum4_stdGaussianMatrix _ fun j j' u u' ↦
        (integrable_six_entries_stdGaussianMatrix u u' u r u' r s s j j j' j').const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ integral_const_mul _ _
    simp_rw [hint_r]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  have hcol_le (s j j' : Fin q) :
      ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
          16 * (lam r) ^ 2 * lam u * lam u' *
            ∫ G : Matrix (Fin p) (Fin q) ℝ,
              G u s * G u' s * G u j * G r j * G u' j' * G r j' ∂(stdGaussianMatrix p q) ≤
        16 * T₄ + (if s = j then 48 * T₁ * T₃ else 0) + (if s = j' then 48 * T₁ * T₃ else 0) +
          (if j = j' then 48 * T₂ ^ 2 else 0) +
          (if s = j ∧ s = j' then 16 * T₁ ^ 2 * T₂ + 64 * T₁ * T₃ + 32 * T₂ ^ 2 + 128 * T₄
            else 0) := by
    have hcoeff_nn (r u u' : Fin p) : 0 ≤ 16 * (lam r) ^ 2 * lam u * lam u' := by
      have := hlam u; have := hlam u'; positivity
    have hT13 : 0 ≤ T₁ * T₃ := mul_nonneg hT₁_nn hT₃_nn
    by_cases hsj : s = j
    · subst hsj; by_cases hsj' : s = j'
      · subst hsj'
        have heq : ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
              16 * (lam r) ^ 2 * lam u * lam u' *
                ∫ G : Matrix (Fin p) (Fin q) ℝ,
                  G u s * G u' s * G u s * G r s * G u' s * G r s ∂(stdGaussianMatrix p q) =
            16 * T₁ ^ 2 * T₂ + 64 * T₁ * T₃ + 32 * T₂ ^ 2 + 128 * T₄ := by
          rw [show (∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
              16 * (lam r) ^ 2 * lam u * lam u' *
                ∫ G : Matrix (Fin p) (Fin q) ℝ,
                  G u s * G u' s * G u s * G r s * G u' s * G r s ∂(stdGaussianMatrix p q)) =
              ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
              16 * (lam r) ^ 2 * lam u * lam u' *
                ∫ G : Matrix (Fin p) (Fin q) ℝ,
                  G r s ^ 2 * G u s ^ 2 * G u' s ^ 2 ∂(stdGaussianMatrix p q) from
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun u' _ ↦ by
                congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun G ↦ by ring),
            sum_p3_three_sq]; simp only [↓reduceIte, and_self]; dsimp [T₁, T₂, T₃, T₄]; ring
        rw [heq]; simp only [↓reduceIte, and_self]; nlinarith [sq_nonneg T₂]
      · have hle : ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
              16 * (lam r) ^ 2 * lam u * lam u' *
                ∫ G : Matrix (Fin p) (Fin q) ℝ,
                  G u s * G u' s * G u s * G r s * G u' j' * G r j' ∂(stdGaussianMatrix p q) ≤
            48 * T₁ * T₃ := by
          calc _ ≤ ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
                  16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u' = r then 1 else 0) :=
                Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u _ ↦
                  Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (by
                    rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
                        G u s * G u' s * G u s * G r s * G u' j' * G r j') =
                        fun G ↦ G u s * G u s * G u' s * G r s * G u' j' * G r j' by funext G; ring]
                    exact six_step1a_two_cols_le u u u' r hsj') (hcoeff_nn r u u')
            _ = 48 * T₁ * T₃ := by
                have hswap (r : Fin p) : ∑ u : Fin p, ∑ u' : Fin p,
                    16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u' = r then 1 else 0) =
                    48 * ∑ u : Fin p, ∑ u' : Fin p,
                    (lam r) ^ 2 * lam u * lam u' * (if r = u then 1 else 0) := by
                  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ ↦ by
                    by_cases h : r = u
                    · subst h; simp only [ite_true, mul_one]; ring
                    · simp [h, Ne.symm h]
                simp_rw [hswap, ← Finset.mul_sum, sum_p3_ru]; dsimp [T₁, T₃]; ring
        simp only [↓reduceIte, hsj', and_false]; linarith
    · by_cases hsj' : s = j'
      · subst hsj'
        have hle : ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
              16 * (lam r) ^ 2 * lam u * lam u' *
                ∫ G : Matrix (Fin p) (Fin q) ℝ,
                  G u s * G u' s * G u j * G r j * G u' s * G r s ∂(stdGaussianMatrix p q) ≤
            48 * T₁ * T₃ := by
          calc _ ≤ ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
                  16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u = r then 1 else 0) :=
                Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u _ ↦
                  Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (by
                    rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
                        G u s * G u' s * G u j * G r j * G u' s * G r s) =
                        fun G ↦ G u' s * G u' s * G u s * G r s * G u j * G r j by funext G; ring]
                    exact six_step1a_two_cols_le u' u' u r hsj) (hcoeff_nn r u u')
            _ = 48 * T₁ * T₃ := by
                have hfact (r u u' : Fin p) :
                    16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u = r then 1 else 0) =
                    48 * ((lam r) ^ 2 * lam u * lam u' * (if r = u then 1 else 0)) := by
                  by_cases h : r = u
                  · subst h; simp only [ite_true, mul_one]; ring
                  · simp [h, Ne.symm h]
                simp_rw [hfact, ← Finset.mul_sum, sum_p3_ru]; dsimp [T₁, T₃]; ring
        simp only [hsj, Ne.symm hsj, ↓reduceIte, false_and]; linarith
      · by_cases hjj' : j = j'
        · subst hjj'
          have hle : ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
                16 * (lam r) ^ 2 * lam u * lam u' *
                  ∫ G : Matrix (Fin p) (Fin q) ℝ,
                    G u s * G u' s * G u j * G r j * G u' j * G r j ∂(stdGaussianMatrix p q) ≤
              48 * T₂ ^ 2 := by
            calc _ ≤ ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
                    16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u = u' then 1 else 0) :=
                  Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun u _ ↦
                    Finset.sum_le_sum fun u' _ ↦ mul_le_mul_of_nonneg_left (by
                      rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
                          G u s * G u' s * G u j * G r j * G u' j * G r j) =
                          fun G ↦ G r j * G r j * G u j * G u' j * G u s * G u' s by
                        funext G; ring]
                      exact six_step1a_two_cols_le r r u u' (Ne.symm hsj)) (hcoeff_nn r u u')
              _ = 48 * T₂ ^ 2 := by
                  have hfact (r u u' : Fin p) :
                      16 * (lam r) ^ 2 * lam u * lam u' * (3 * if u = u' then 1 else 0) =
                      48 * ((lam r) ^ 2 * lam u * lam u' * (if u = u' then 1 else 0)) := by
                    by_cases h : u = u'
                    · simp [h]; ring
                    · simp [h]
                  simp_rw [hfact, ← Finset.mul_sum, sum_p3_uu']; rfl
          simp only [hsj, ↓reduceIte, and_self]; linarith
        · simp_rw [six_step1a_distinct _ _ _ hsj hsj' hjj']
          have hfact (r u u' : Fin p) :
              16 * (lam r) ^ 2 * lam u * lam u' * (if u = r ∧ u' = r then (1 : ℝ) else 0) =
              16 * ((lam r) ^ 2 * lam u * lam u' *
                (if r = u then 1 else 0) * (if r = u' then 1 else 0)) := by
            by_cases h1 : r = u
            · subst h1
              by_cases h2 : r = u'
              · subst h2; simp; ring
              · simp [h2, Ne.symm h2]
            · simp [h1, Ne.symm h1]
          simp_rw [hfact, ← Finset.mul_sum]
          have hsum_all (r : Fin p) : ∑ u : Fin p, ∑ u' : Fin p,
              (lam r) ^ 2 * lam u * lam u' *
                (if r = u then (1 : ℝ) else 0) * (if r = u' then 1 else 0) = (lam r) ^ 4 := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          simp_rw [hsum_all]
          simp only [hsj, hsj', hjj', ↓reduceIte, and_self, add_zero]
          exact le_rfl
  rw [hsum_swap]
  have hsum_le := (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun j' _ ↦ hcol_le s j j').trans (le_of_eq (sum_q3_comb q _ _ _ _ _))
  have hq_sq_le : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hq_cube_le : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
  have hb1 : 16 * ((q : ℝ) ^ 3 * T₄) + 128 * ((q : ℝ) * T₄) ≤ 160 * ((q : ℝ) ^ 3 * T₄) := by
    have := mul_le_mul_of_nonneg_right hq_cube_le hT₄_nn
    have : 0 ≤ (q : ℝ) ^ 3 * T₄ := by positivity
    linarith
  have hb2 : 48 * ((q : ℝ) ^ 2 * T₂ ^ 2) + 32 * ((q : ℝ) * T₂ ^ 2) ≤
      160 * ((q : ℝ) ^ 2 * T₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hq_sq_le (sq_nonneg T₂)
    have : 0 ≤ (q : ℝ) ^ 2 * T₂ ^ 2 := by positivity
    linarith
  have hb3 : (96 * (q : ℝ) ^ 2 + 64 * (q : ℝ)) * (T₁ * T₃) ≤
      (160 * (q : ℝ) ^ 2) * (T₁ * Real.sqrt T₂ * Real.sqrt T₄) :=
    (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hT₁_nn hT₃_nn)).trans
      (mul_le_mul_of_nonneg_left hT₃_le (by positivity))
  have hb4 : 16 * ((q : ℝ) * T₁ ^ 2 * T₂) ≤ 160 * ((q : ℝ) * T₁ ^ 2 * T₂) := by
    have : 0 ≤ (q : ℝ) * T₁ ^ 2 * T₂ := by positivity
    linarith
  refine hsum_le.trans ?_
  calc (q : ℝ) ^ 3 * (16 * T₄) + (q : ℝ) ^ 2 * (48 * T₁ * T₃ + 48 * T₁ * T₃ + 48 * T₂ ^ 2) +
          (q : ℝ) * (16 * T₁ ^ 2 * T₂ + 64 * T₁ * T₃ + 32 * T₂ ^ 2 + 128 * T₄)
      = (16 * ((q : ℝ) ^ 3 * T₄) + 128 * ((q : ℝ) * T₄)) +
          (48 * ((q : ℝ) ^ 2 * T₂ ^ 2) + 32 * ((q : ℝ) * T₂ ^ 2)) +
          (96 * (q : ℝ) ^ 2 + 64 * (q : ℝ)) * (T₁ * T₃) + 16 * ((q : ℝ) * T₁ ^ 2 * T₂) := by ring
    _ ≤ 160 * ((q : ℝ) ^ 3 * T₄) + 160 * ((q : ℝ) ^ 2 * T₂ ^ 2) +
          (160 * (q : ℝ) ^ 2) * (T₁ * Real.sqrt T₂ * Real.sqrt T₄) +
          160 * ((q : ℝ) * T₁ ^ 2 * T₂) :=
        add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
    _ = 160 * ((q : ℝ) ^ 3 * T₄ + (q : ℝ) ^ 2 * T₂ ^ 2 +
          (q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄ + (q : ℝ) * T₁ ^ 2 * T₂) := by ring

/-- **Step 1a conditional Gaussian variance bound (`eqn:Var_G term in U`)**:
for any symmetric positive-semidefinite matrix $M \in \mathbb{R}^{p \times p}$,
$\mathrm{Var}_{G \sim \mathcal{G}_{p, q}}(\mathrm{tr}((G^\top M G)^2))
\le 160 \left(q^3 \mathrm{tr}(M^4) + q^2 \mathrm{tr}(M^2)^2 +
q^2 \mathrm{tr}(M) \sqrt{\mathrm{tr}(M^2)} \sqrt{\mathrm{tr}(M^4)} +
q \, \mathrm{tr}(M)^2 \mathrm{tr}(M^2)\right)$. -/
theorem variance_quadTraceFour_stdGaussianMatrix_le {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Var[quadTraceFour M; stdGaussianMatrix p q] ≤
      160 * ((q : ℝ) ^ 3 * (M ^ 4).trace +
        (q : ℝ) ^ 2 * ((M ^ 2).trace) ^ 2 +
        (q : ℝ) ^ 2 * M.trace * Real.sqrt (M ^ 2).trace * Real.sqrt (M ^ 4).trace +
        (q : ℝ) * (M.trace) ^ 2 * (M ^ 2).trace) := by
  have hH : M.IsHermitian := hM.isHermitian
  let lam := hH.eigenvalues
  rw [variance_quadTraceFour_eq_diagonal hH]
  refine (variance_le_sum_integral_fderiv_sq_stdGaussianMatrix
    ((contDiff_quadTraceFour (q := q) (diagonal lam)).of_le (by simp))
    (memLp_quadTraceFour_stdGaussianMatrix (diagonal lam))
    (memLp_norm_fderiv_quadTraceFour_stdGaussianMatrix
      (Matrix.diagonal_transpose lam))).trans
    ((sum_fderiv_quadTraceFour_diagonal_sq_le hM.eigenvalues_nonneg).trans (le_of_eq ?_))
  have h1 : ∑ i : Fin p, lam i = M.trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 1).symm
  have h2 : ∑ i : Fin p, lam i ^ 2 = (M ^ 2).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2).symm
  have h4 : ∑ i : Fin p, lam i ^ 4 = (M ^ 4).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 4).symm
  rw [h1, h2, h4]

end Step1a

/-! ### 2. Step 1b: Conditional Expectation and Variance Bound for `quadTraceFour` -/

section Step1b

/-- **Step 1b conditional Gaussian expectation**:
for any symmetric matrix $M \in \mathbb{R}^{p \times p}$ ($M^\top = M$),
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}[\mathrm{tr}((G^\top M G)^2)]
= q(q + 1) \mathrm{tr}(M^2) + q \, \mathrm{tr}(M)^2$. -/
theorem integral_quadTraceFour_stdGaussianMatrix {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) :
    ∫ G, quadTraceFour M G ∂(stdGaussianMatrix p q) =
      (q : ℝ) * ((q : ℝ) + 1) * (M ^ 2).trace + (q : ℝ) * (M.trace) ^ 2 := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let lam := hH.eigenvalues
  have h1 : ∑ i : Fin p, lam i = M.trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 1).symm
  have h2 : ∑ i : Fin p, lam i ^ 2 = (M ^ 2).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2).symm
  rw [show (∫ G, quadTraceFour M G ∂(stdGaussianMatrix p q)) =
        ∫ G, quadTraceFour (diagonal lam) G ∂(stdGaussianMatrix p q) from
      integral_eigenvector_quadForm_eq hH (continuous_trace_pow 2),
    ← h1, ← h2]
  have hexp (G : Matrix (Fin p) (Fin q) ℝ) :
      quadTraceFour (diagonal lam) G =
        ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
          lam k * lam l * (G k i * G k j * G l i * G l j) := by
    rw [quadTraceFour_def, sq, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadForm_diagonal_apply, quadForm_diagonal_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum4_stdGaussianMatrix _ fun i j k l ↦
    (integrable_four_entries_stdGaussianMatrix k k l l i j i j).const_mul (lam k * lam l)]
  have hterm (i j : Fin q) (k l : Fin p) :
      ∫ G : Matrix (Fin p) (Fin q) ℝ, lam k * lam l * (G k i * G k j * G l i * G l j)
          ∂(stdGaussianMatrix p q) =
        lam k * lam l * (if i = j then 1 else 0) +
        lam k * lam l * (if k = l then 1 else 0) +
        lam k * lam l * (if k = l ∧ i = j then 1 else 0) := by
    rw [integral_const_mul, integral_four_stdGaussianMatrix]
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl; simp; ring
      · simp [hkl]
    · by_cases hkl : k = l
      · subst hkl; simp [hij, Ne.symm hij]
      · simp [hij, hkl]
  simp_rw [hterm, Finset.sum_add_distrib, sum4_eq_col, sum4_eq_row, sum4_eq_both]; ring

/-- **Step 1b outer variance bound (`eqn:second_term_in U`)**:
for any probability measure $\mu_M$ on $p \times p$ matrices such that $\mathrm{tr}(M^2)$ and
$\mathrm{tr}(M)^2$ lie in $L^2(\mu_M)$,
$\mathrm{Var}_{M \sim \mu_M}(q(q + 1)\mathrm{tr}(M^2) + q \, \mathrm{tr}(M)^2)
\le q^2 (q + 1)^2 \mathrm{Var}(\mathrm{tr}(M^2)) + q^2 \mathrm{Var}(\mathrm{tr}(M)^2) +
2 q^2 (q + 1) \sqrt{\mathrm{Var}(\mathrm{tr}(M^2)) \mathrm{Var}(\mathrm{tr}(M)^2)}$. -/
theorem variance_step1b_le {p : ℕ} (q : ℕ) (μM : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsProbabilityMeasure μM]
    (hFrob : MemLp (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace) 2 μM)
    (hTrSq : MemLp (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2) 2 μM) :
    Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦
        (q : ℝ) * ((q : ℝ) + 1) * (M ^ 2).trace + (q : ℝ) * (M.trace) ^ 2; μM] ≤
      (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 *
          Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace; μM] +
        (q : ℝ) ^ 2 * Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2; μM] +
        2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) *
          Real.sqrt (Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace; μM] *
            Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2; μM]) :=
  (variance_add_mul_le hFrob hTrSq (a := (q : ℝ) * ((q : ℝ) + 1)) (b := (q : ℝ))
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

end Step1b

end Papers.arxiv_2108_09887

end
