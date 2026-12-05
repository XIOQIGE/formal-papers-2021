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

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Conditional Variance Bounds for `quadTraceSq` and Operator-Norm Geometric Growth

Formalizes Steps 2a–2b and the geometric operator-norm growth bounds of Section 4.2
(`lowerbound.tex`, lines 305–420) and Appendix B (`appendix.tex`, lines 78–103) of Yi Li and
David P. Woodruff, *The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887v1`),
under standard Lean axioms:

- **Step 2a (`\label{eqn:first_term in V}`)**: `variance_quadTraceSq_stdGaussianMatrix_le`.
- **Step 2b (`\label{eqn:second_term in V}`)**: `integral_quadTraceSq_stdGaussianMatrix`,
  repaired `variance_step2b_le` (cross-term $4 q^3$), and `erratum_step2b_cross_term_counterexample`
  refuting the paper's $2 q^3$ typo.
- **Operator-norm geometric growth**: `integral_quadTraceFour_pow_two_le`,
  `integral_quadTraceFour_sq_le`, `integral_quadTraceSq_mul_quadTraceFour_le`, and
  `integral_trace_mul_frob_mul_sqrt_tr4_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Step 2a: Conditional Variance Bound for `quadTraceSq` -/

section Step2a

private lemma fderiv_quadTraceSq_diagonal_sq {p q : ℕ} (lam : Fin p → ℝ)
    (G : Matrix (Fin p) (Fin q) ℝ) (r : Fin p) (s : Fin q) :
    (fderiv ℝ (quadTraceSq (diagonal lam)) G (Matrix.single r s 1)) ^ 2 =
      ∑ j : Fin q, ∑ j' : Fin q, ∑ u : Fin p, ∑ u' : Fin p,
        16 * (lam r) ^ 2 * lam u * lam u' * (G r s ^ 2 * G u j ^ 2 * G u' j' ^ 2) := by
  have hlin : 4 * (Gᵀ * diagonal lam * G).trace * (diagonal lam * G) r s =
      ∑ j : Fin q, ∑ u : Fin p, 4 * lam r * lam u * G r s * G u j ^ 2 := by
    rw [Matrix.trace, show (diagonal lam * G) r s = lam r * G r s by simp,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, quadForm_diagonal_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [fderiv_quadTraceSq_single (Matrix.diagonal_transpose lam) G r s, hlin, sq_sum2_eq]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring

private lemma sum_fderiv_quadTraceSq_diagonal_sq_le {p q : ℕ} {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    ∑ r : Fin p, ∑ s : Fin q,
        ∫ G, (fderiv ℝ (quadTraceSq (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) ≤
      128 * ((q : ℝ) ^ 3 * (∑ i : Fin p, lam i) ^ 2 * (∑ i : Fin p, (lam i) ^ 2) +
        (q : ℝ) ^ 2 * (∑ i : Fin p, lam i) *
          Real.sqrt (∑ i : Fin p, (lam i) ^ 2) * Real.sqrt (∑ i : Fin p, (lam i) ^ 4) +
        (q : ℝ) ^ 2 * (∑ i : Fin p, (lam i) ^ 2) ^ 2 +
        (q : ℝ) * (∑ i : Fin p, (lam i) ^ 4)) := by
  let T₁ : ℝ := ∑ i : Fin p, lam i; let T₂ : ℝ := ∑ i : Fin p, (lam i) ^ 2
  let T₃ : ℝ := ∑ i : Fin p, (lam i) ^ 3; let T₄ : ℝ := ∑ i : Fin p, (lam i) ^ 4
  have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun i _ ↦ hlam i
  have hT₂_nn : 0 ≤ T₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT₃_le : T₁ * T₃ ≤ T₁ * Real.sqrt T₂ * Real.sqrt T₄ := by
    calc T₁ * T₃ ≤ T₁ * (Real.sqrt T₂ * Real.sqrt T₄) :=
          mul_le_mul_of_nonneg_left (sum_cube_le_sqrt_sum_sq_mul_sqrt_sum_pow_four hlam) hT₁_nn
      _ = T₁ * Real.sqrt T₂ * Real.sqrt T₄ := by ring
  have hsum_swap : ∑ r : Fin p, ∑ s : Fin q,
        ∫ G, (fderiv ℝ (quadTraceSq (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) =
      ∑ s : Fin q, ∑ j : Fin q, ∑ j' : Fin q, ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        16 * (lam r) ^ 2 * lam u * lam u' *
          ∫ G, G r s ^ 2 * G u j ^ 2 * G u' j' ^ 2 ∂(stdGaussianMatrix p q) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hint_r (r : Fin p) :
        ∫ G, (fderiv ℝ (quadTraceSq (diagonal lam)) G (Matrix.single r s 1)) ^ 2
          ∂(stdGaussianMatrix p q) =
        ∑ j : Fin q, ∑ j' : Fin q, ∑ u : Fin p, ∑ u' : Fin p,
          16 * (lam r) ^ 2 * lam u * lam u' *
            ∫ G, G r s ^ 2 * G u j ^ 2 * G u' j' ^ 2 ∂(stdGaussianMatrix p q) := by
      simp_rw [fderiv_quadTraceSq_diagonal_sq]
      rw [integral_finsetSum4_stdGaussianMatrix
        (fun j j' u u' G ↦ 16 * (lam r) ^ 2 * lam u * lam u' *
          (G r s ^ 2 * G u j ^ 2 * G u' j' ^ 2)) fun j j' u u' ↦
        ((integrable_six_entries_stdGaussianMatrix r r u u u' u' s s j j j' j').congr
          (Filter.Eventually.of_forall fun G ↦ by ring)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ integral_const_mul _ _
    simp_rw [hint_r]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
  rw [hsum_swap]; simp_rw [sum_p3_three_sq]; rw [sum_q3_comb]
  have hb1 : 16 * ((q : ℝ) ^ 3 * T₁ ^ 2 * T₂) ≤ 128 * ((q : ℝ) ^ 3 * T₁ ^ 2 * T₂) := by
    have : 0 ≤ (q : ℝ) ^ 3 * T₁ ^ 2 * T₂ := by positivity
    linarith
  have hb2 : (64 * (q : ℝ) ^ 2) * (T₁ * T₃) ≤
      128 * ((q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄) := by
    have := mul_le_mul_of_nonneg_left hT₃_le (by positivity : (0 : ℝ) ≤ 64 * (q : ℝ) ^ 2)
    have : 0 ≤ (q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄ := by positivity
    linarith [show (64 * (q : ℝ) ^ 2) * (T₁ * Real.sqrt T₂ * Real.sqrt T₄) =
      64 * ((q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄) by ring]
  have hb3 : 32 * ((q : ℝ) ^ 2 * T₂ ^ 2) ≤ 128 * ((q : ℝ) ^ 2 * T₂ ^ 2) := by
    have : 0 ≤ (q : ℝ) ^ 2 * T₂ ^ 2 := by positivity
    linarith
  calc (q : ℝ) ^ 3 * (16 * T₁ ^ 2 * T₂) +
          (q : ℝ) ^ 2 * (32 * T₁ * T₃ + 32 * T₁ * T₃ + 32 * T₂ ^ 2) + (q : ℝ) * (128 * T₄)
      = (16 * ((q : ℝ) ^ 3 * T₁ ^ 2 * T₂) + (64 * (q : ℝ) ^ 2) * (T₁ * T₃) +
          32 * ((q : ℝ) ^ 2 * T₂ ^ 2)) + 128 * ((q : ℝ) * T₄) := by ring
    _ ≤ (128 * ((q : ℝ) ^ 3 * T₁ ^ 2 * T₂) +
          128 * ((q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄) +
          128 * ((q : ℝ) ^ 2 * T₂ ^ 2)) + 128 * ((q : ℝ) * T₄) :=
        add_le_add (add_le_add (add_le_add hb1 hb2) hb3) le_rfl
    _ = 128 * ((q : ℝ) ^ 3 * T₁ ^ 2 * T₂ +
          (q : ℝ) ^ 2 * T₁ * Real.sqrt T₂ * Real.sqrt T₄ +
          (q : ℝ) ^ 2 * T₂ ^ 2 + (q : ℝ) * T₄) := by ring

/-- **Step 2a conditional Gaussian variance bound (`eqn:first_term in V`)**:
for any symmetric positive-semidefinite matrix $M \in \mathbb{R}^{p \times p}$,
$\mathrm{Var}_{G \sim \mathcal{G}_{p, q}}((\mathrm{tr}(G^\top M G))^2)
\le 128 \left(q^3 \mathrm{tr}(M)^2 \mathrm{tr}(M^2) +
q^2 \mathrm{tr}(M) \sqrt{\mathrm{tr}(M^2)} \sqrt{\mathrm{tr}(M^4)} +
q^2 \mathrm{tr}(M^2)^2 + q \, \mathrm{tr}(M^4)\right)$. -/
theorem variance_quadTraceSq_stdGaussianMatrix_le {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Var[quadTraceSq M; stdGaussianMatrix p q] ≤
      128 * ((q : ℝ) ^ 3 * (M.trace) ^ 2 * (M ^ 2).trace +
        (q : ℝ) ^ 2 * M.trace * Real.sqrt (M ^ 2).trace * Real.sqrt (M ^ 4).trace +
        (q : ℝ) ^ 2 * ((M ^ 2).trace) ^ 2 +
        (q : ℝ) * (M ^ 4).trace) := by
  have hH : M.IsHermitian := hM.isHermitian
  let lam := hH.eigenvalues
  rw [variance_quadTraceSq_eq_diagonal hH]
  refine (variance_le_sum_integral_fderiv_sq_stdGaussianMatrix
    ((contDiff_quadTraceSq (q := q) (diagonal lam)).of_le (by simp))
    (memLp_quadTraceSq_stdGaussianMatrix (diagonal lam))
    (memLp_norm_fderiv_quadTraceSq_stdGaussianMatrix
      (Matrix.diagonal_transpose lam))).trans
    ((sum_fderiv_quadTraceSq_diagonal_sq_le hM.eigenvalues_nonneg).trans (le_of_eq ?_))
  have h1 : ∑ i : Fin p, lam i = M.trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 1).symm
  have h2 : ∑ i : Fin p, lam i ^ 2 = (M ^ 2).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2).symm
  have h4 : ∑ i : Fin p, lam i ^ 4 = (M ^ 4).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 4).symm
  rw [h1, h2, h4]

end Step2a

/-! ### 2. Step 2b: Conditional Expectation, Repaired Variance Bound, and Erratum Witness -/

section Step2b

/-- **Step 2b conditional Gaussian expectation**:
for any symmetric matrix $M \in \mathbb{R}^{p \times p}$ ($M^\top = M$),
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}[(\mathrm{tr}(G^\top M G))^2]
= 2 q \, \mathrm{tr}(M^2) + q^2 \mathrm{tr}(M)^2$. -/
theorem integral_quadTraceSq_stdGaussianMatrix {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) :
    ∫ G, quadTraceSq M G ∂(stdGaussianMatrix p q) =
      2 * (q : ℝ) * (M ^ 2).trace + (q : ℝ) ^ 2 * (M.trace) ^ 2 := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let lam := hH.eigenvalues
  have h1 : ∑ i : Fin p, lam i = M.trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 1).symm
  have h2 : ∑ i : Fin p, lam i ^ 2 = (M ^ 2).trace := by
    simpa using (Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2).symm
  have hcont_tr2 : Continuous (fun A : Matrix (Fin q) (Fin q) ℝ ↦ (A.trace) ^ 2) := by
    have htr : Continuous (fun A : Matrix (Fin q) (Fin q) ℝ ↦ A.trace) := by
      simpa [pow_one] using continuous_trace_pow (q := q) 1
    exact htr.pow 2
  rw [show (∫ G, quadTraceSq M G ∂(stdGaussianMatrix p q)) =
        ∫ G, quadTraceSq (diagonal lam) G ∂(stdGaussianMatrix p q) from
      integral_eigenvector_quadForm_eq hH hcont_tr2,
    ← h1, ← h2]
  have hexp (G : Matrix (Fin p) (Fin q) ℝ) :
      quadTraceSq (diagonal lam) G =
        ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
          lam k * lam l * (G k i * G k i * G l j * G l j) := by
    rw [quadTraceSq_def, Matrix.trace]
    have htr : (∑ i : Fin q, (Gᵀ * diagonal lam * G).diag i) =
        ∑ i : Fin q, ∑ k : Fin p, lam k * G k i * G k i :=
      Finset.sum_congr rfl fun i _ ↦ quadForm_diagonal_apply lam G i i
    rw [htr, sq_sum2_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum4_stdGaussianMatrix _ fun i j k l ↦
    (integrable_four_entries_stdGaussianMatrix k k l l i i j j).const_mul (lam k * lam l)]
  have hterm (i j : Fin q) (k l : Fin p) :
      ∫ G : Matrix (Fin p) (Fin q) ℝ, lam k * lam l * (G k i * G k i * G l j * G l j)
          ∂(stdGaussianMatrix p q) =
        lam k * lam l + 2 * (lam k * lam l * (if k = l ∧ i = j then 1 else 0)) := by
    rw [integral_const_mul, integral_four_stdGaussianMatrix]
    by_cases hkl : k = l
    · subst hkl
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    · simp [hkl]
  have hsum_split : (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
      (lam k * lam l + 2 * (lam k * lam l * (if k = l ∧ i = j then (1 : ℝ) else 0)))) =
      (∑ _i : Fin q, ∑ _j : Fin q, ∑ k : Fin p, ∑ l : Fin p, lam k * lam l) +
      2 * (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
        lam k * lam l * (if k = l ∧ i = j then 1 else 0)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hterm]
  rw [hsum_split, sum4_const, sum4_eq_both]; ring

/-- **Step 2b outer variance bound (repaired `eqn:second_term in V`)**:
expanding $\mathrm{Var}(2 q \, \mathrm{tr}(M^2) + q^2 \mathrm{tr}(M)^2)$ gives cross-term
coefficient $2 \cdot (2 q) \cdot q^2 = 4 q^3$ (repairing the $2 q^3$ typo in the paper):
$\mathrm{Var}_{M \sim \mu_M}(2 q \, \mathrm{tr}(M^2) + q^2 \mathrm{tr}(M)^2)
\le 4 q^2 \mathrm{Var}(\mathrm{tr}(M^2)) + q^4 \mathrm{Var}(\mathrm{tr}(M)^2) +
4 q^3 \sqrt{\mathrm{Var}(\mathrm{tr}(M^2)) \mathrm{Var}(\mathrm{tr}(M)^2)}$. -/
theorem variance_step2b_le {p : ℕ} (q : ℕ) (μM : Measure (Matrix (Fin p) (Fin p) ℝ))
    [IsProbabilityMeasure μM]
    (hFrob : MemLp (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace) 2 μM)
    (hTrSq : MemLp (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2) 2 μM) :
    Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦
        2 * (q : ℝ) * (M ^ 2).trace + (q : ℝ) ^ 2 * (M.trace) ^ 2; μM] ≤
      4 * (q : ℝ) ^ 2 * Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace; μM] +
        (q : ℝ) ^ 4 * Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2; μM] +
        4 * (q : ℝ) ^ 3 *
          Real.sqrt (Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M ^ 2).trace; μM] *
            Var[fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.trace) ^ 2; μM]) :=
  (variance_add_mul_le hFrob hTrSq (a := 2 * (q : ℝ)) (b := (q : ℝ) ^ 2)
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-- **Erratum counterexample for Step 2b cross-term coefficient (`eqn:second_term in V`)**:
for $p = q = 1$ and $M = (2 + \varepsilon) I_1$ where $\varepsilon \in \{\pm 1\}$ is Rademacher
(`fairBoolMeasure`), $M$ is a.s. positive definite with
$\mathrm{Var}(\mathrm{tr}(M^2)) = \mathrm{Var}(\mathrm{tr}(M)^2) = 16$, yet
$\mathrm{Var}(2 q \, \mathrm{tr}(M^2) + q^2 \mathrm{tr}(M)^2) = 144 > 112
= 4 q^2 \mathrm{Var}(\mathrm{tr}(M^2)) + q^4 \mathrm{Var}(\mathrm{tr}(M)^2) +
2 q^3 \sqrt{\mathrm{Var}(\mathrm{tr}(M^2)) \mathrm{Var}(\mathrm{tr}(M)^2)}$. -/
theorem erratum_step2b_cross_term_counterexample :
    ∃ (μM : Measure (Matrix (Fin 1) (Fin 1) ℝ)),
      IsProbabilityMeasure μM ∧ (∀ᵐ M ∂μM, M.PosDef) ∧
      MemLp (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M ^ 2).trace) 2 μM ∧
      MemLp (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M.trace) ^ 2) 2 μM ∧
      4 * (1 : ℝ) ^ 2 * Var[fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M ^ 2).trace; μM] +
        (1 : ℝ) ^ 4 * Var[fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M.trace) ^ 2; μM] +
        2 * (1 : ℝ) ^ 3 *
          Real.sqrt (Var[fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M ^ 2).trace; μM] *
            Var[fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ (M.trace) ^ 2; μM]) <
      Var[fun M : Matrix (Fin 1) (Fin 1) ℝ ↦
        2 * (1 : ℝ) * (M ^ 2).trace + (1 : ℝ) ^ 2 * (M.trace) ^ 2; μM] := by
  let Mof : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun b ↦ (2 + rademacherBool b) • 1
  let μM : Measure (Matrix (Fin 1) (Fin 1) ℝ) := fairBoolMeasure.map Mof
  let f1 : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ (M ^ 2).trace
  let f2 : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun M ↦ (M.trace) ^ 2
  let f3 : Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
    fun M ↦ 2 * (1 : ℝ) * (M ^ 2).trace + (1 : ℝ) ^ 2 * (M.trace) ^ 2
  have hMof_meas : Measurable Mof :=
    ((continuous_const.add (continuous_of_discreteTopology (f := rademacherBool))).smul
      continuous_const).measurable
  have hprob : IsProbabilityMeasure μM :=
    (Measure.isProbabilityMeasure_map_iff hMof_meas.aemeasurable).mpr inferInstance
  have hf1 : Continuous f1 := continuous_trace_pow 2
  have hf2 : Continuous f2 :=
    (show Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M.trace) by
      simpa [pow_one] using continuous_trace_pow (q := 1) 1).pow 2
  have hf3 : Continuous f3 := (continuous_const.mul hf1).add (continuous_const.mul hf2)
  have htr_sq_eq (b : Bool) : f1 (Mof b) = 5 + 4 * rademacherBool b := by
    dsimp [f1, Mof]; rw [sq]
    cases b <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply,
      rademacherBool_false, rademacherBool_true] <;> norm_num
  have hsq_tr_eq (b : Bool) : f2 (Mof b) = 5 + 4 * rademacherBool b := by
    cases b <;> simp [f2, Mof, Matrix.trace, Matrix.diag,
      rademacherBool_false, rademacherBool_true] <;> norm_num
  have hmap_var (f : Matrix (Fin 1) (Fin 1) ℝ → ℝ) (hf : Continuous f) (c d : ℝ)
      (hcomp : ∀ b, f (Mof b) = c * rademacherBool b + d) : Var[f; μM] = c ^ 2 := by
    rw [variance_map hf.measurable.aemeasurable hMof_meas.aemeasurable,
      show f ∘ Mof = fun b ↦ c * rademacherBool b + d from funext hcomp,
      variance_add_const (memLp_rademacherBool.const_mul c).aestronglyMeasurable d,
      variance_const_mul, variance_rademacherBool]; ring
  have hmem_bool : MemLp (fun b : Bool ↦ 5 + 4 * rademacherBool b) 2 fairBoolMeasure :=
    MemLp.add (memLp_const (5 : ℝ)) (memLp_rademacherBool.const_mul 4)
  have hmem1 : MemLp f1 2 μM := by
    rw [memLp_map_measure_iff hf1.aestronglyMeasurable hMof_meas.aemeasurable]
    exact hmem_bool.ae_eq (Filter.Eventually.of_forall fun b ↦ (htr_sq_eq b).symm)
  have hmem2 : MemLp f2 2 μM := by
    rw [memLp_map_measure_iff hf2.aestronglyMeasurable hMof_meas.aemeasurable]
    exact hmem_bool.ae_eq (Filter.Eventually.of_forall fun b ↦ (hsq_tr_eq b).symm)
  have hvar1 : Var[f1; μM] = 16 := by
    rw [hmap_var f1 hf1 4 5 (fun b ↦ by rw [htr_sq_eq]; ring)]; norm_num
  have hvar2 : Var[f2; μM] = 16 := by
    rw [hmap_var f2 hf2 4 5 (fun b ↦ by rw [hsq_tr_eq]; ring)]; norm_num
  have hvar_tot : Var[f3; μM] = 144 := by
    rw [hmap_var f3 hf3 12 15 (fun b ↦ by
      change 2 * (1 : ℝ) * f1 (Mof b) + (1 : ℝ) ^ 2 * f2 (Mof b) = _
      rw [htr_sq_eq, hsq_tr_eq]; ring)]; norm_num
  have hposdef : ∀ᵐ M ∂μM, M.PosDef := by
    have hopen : IsOpen {M : Matrix (Fin 1) (Fin 1) ℝ | 0 < M 0 0} :=
      isOpen_lt continuous_const
        ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1)))
    have hae : ∀ᵐ M ∂μM, 0 < M 0 0 := by
      rw [ae_map_iff hMof_meas.aemeasurable hopen.measurableSet]
      refine Filter.Eventually.of_forall fun b ↦ ?_
      cases b <;> norm_num [Mof, rademacherBool_false, rademacherBool_true]
    filter_upwards [hae] with M hM0
    rw [show M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul hM0
  refine ⟨μM, hprob, hposdef, hmem1, hmem2, ?_⟩
  change 4 * (1 : ℝ) ^ 2 * Var[f1; μM] + (1 : ℝ) ^ 4 * Var[f2; μM] +
    2 * (1 : ℝ) ^ 3 * Real.sqrt (Var[f1; μM] * Var[f2; μM]) < Var[f3; μM]
  rw [hvar1, hvar2, hvar_tot, show (16 * 16 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Step2b

/-! ### 3. Operator-Norm Geometric Growth Bounds -/

section OperatorNormGrowth

private lemma trace_gram_weighted_pow_nonneg {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (G : Matrix (Fin p) (Fin q) ℝ) (k : ℕ) :
    0 ≤ ((Gᵀ * M * G) ^ k).trace := by
  have hpsd : (Gᵀ * M * G).PosSemidef := by
    simpa [Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same G
  exact (hpsd.pow k).trace_nonneg

private lemma trace_gram_weighted_pow_le {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (G : Matrix (Fin p) (Fin q) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((Gᵀ * M * G) ^ k).trace ≤ ‖G‖ ^ (2 * k) * (M ^ k).trace := by
  have hcyc : ((Gᵀ * M * G) ^ k).trace = ((M * (G * Gᴴ)) ^ k).trace := by
    rw [show Gᵀ * M * G = Gᵀ * (M * G) by simp [Matrix.mul_assoc],
      Matrix.trace_mul_pow_comm_of_ne_zero Gᵀ (M * G) (Nat.one_le_iff_ne_zero.mp hk),
      show (M * G) * Gᵀ = M * (G * Gᴴ) by simp [Matrix.mul_assoc]]
  have htr_le := (trace_mul_pow_le_min hM (Matrix.posSemidef_self_mul_conjTranspose G) hk).trans
    (min_le_right _ _)
  have hnorm_GGH : ‖G * Gᴴ‖ = ‖G‖ ^ 2 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Gᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h1
    rw [h1, sq]
  rw [hcyc]; refine htr_le.trans (le_of_eq ?_); rw [hnorm_GGH, ← pow_mul]

private lemma sqrt_trace_gram_weighted_pow_le {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (G : Matrix (Fin p) (Fin q) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt (((Gᵀ * M * G) ^ k).trace) ≤ ‖G‖ ^ k * Real.sqrt ((M ^ k).trace) := by
  have h : ((Gᵀ * M * G) ^ k).trace ≤ (‖G‖ ^ k) ^ 2 * (M ^ k).trace :=
    (trace_gram_weighted_pow_le hM G hk).trans (le_of_eq (by rw [← pow_mul]; ring))
  calc Real.sqrt (((Gᵀ * M * G) ^ k).trace)
      ≤ Real.sqrt ((‖G‖ ^ k) ^ 2 * (M ^ k).trace) := Real.sqrt_le_sqrt h
    _ = ‖G‖ ^ k * Real.sqrt ((M ^ k).trace) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (norm_nonneg G) k)]

private lemma integral_le_of_nonneg_le_opNorm_pow_eight {p q : ℕ} (hp : 1 ≤ p)
    {f : Matrix (Fin p) (Fin q) ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ G, 0 ≤ f G) {A : ℝ} (hA : 0 ≤ A) (hf_le : ∀ G, f G ≤ A * ‖G‖ ^ 8) :
    Integrable f (stdGaussianMatrix p q) ∧
      ∫ G, f G ∂(stdGaussianMatrix p q) ≤ 279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 * A := by
  have hop := integral_opNorm_pow_eight_stdGaussianMatrix_le (q := q) hp
  have hrhs_int : Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ A * ‖G‖ ^ 8)
      (stdGaussianMatrix p q) := hop.1.const_mul A
  have hf_int : Integrable f (stdGaussianMatrix p q) :=
    hrhs_int.mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun G ↦ by rw [Real.norm_of_nonneg (hf_nn G)]; exact hf_le G)
  refine ⟨hf_int, ?_⟩
  calc ∫ G, f G ∂(stdGaussianMatrix p q)
      ≤ ∫ G, A * ‖G‖ ^ 8 ∂(stdGaussianMatrix p q) := integral_mono hf_int hrhs_int hf_le
    _ = A * ∫ G, ‖G‖ ^ 8 ∂(stdGaussianMatrix p q) := integral_const_mul _ _
    _ ≤ A * (279936000 * (max (p : ℝ) (q : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hop.2 hA
    _ = 279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 * A := by ring

private lemma continuous_trace_gram_weighted_pow {p q : ℕ}
    (M : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    Continuous (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ((Gᵀ * M * G) ^ k).trace) :=
  (continuous_trace_pow k).comp
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

/-- **Operator-norm geometric growth bound for $\mathrm{tr}((G^\top M G)^4)$**:
for $p \ge 1$ and symmetric positive-semidefinite $M \in \mathbb{R}^{p \times p}$,
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}[\mathrm{tr}((G^\top M G)^4)]
\le C_{\mathrm{op}} \max(p, q)^4 \mathrm{tr}(M^4)$ with $C_{\mathrm{op}} = 279936000$. -/
theorem integral_quadTraceFour_pow_two_le {p q : ℕ} (hp : 1 ≤ p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ ((Gᵀ * M * G) ^ 4).trace)
        (stdGaussianMatrix p q) ∧
      ∫ G : Matrix (Fin p) (Fin q) ℝ, ((Gᵀ * M * G) ^ 4).trace ∂(stdGaussianMatrix p q) ≤
        279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 * (M ^ 4).trace :=
  integral_le_of_nonneg_le_opNorm_pow_eight hp (continuous_trace_gram_weighted_pow M 4)
    (fun G ↦ trace_gram_weighted_pow_nonneg hM G 4) (hM.pow 4).trace_nonneg fun G ↦
      (trace_gram_weighted_pow_le hM G (by norm_num)).trans (le_of_eq (by ring))

/-- **Operator-norm geometric growth bound for $(\mathrm{tr}((G^\top M G)^2))^2$**:
for $p \ge 1$ and symmetric positive-semidefinite $M \in \mathbb{R}^{p \times p}$,
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}[(\mathrm{tr}((G^\top M G)^2))^2]
\le C_{\mathrm{op}} \max(p, q)^4 (\mathrm{tr}(M^2))^2$ with $C_{\mathrm{op}} = 279936000$. -/
theorem integral_quadTraceFour_sq_le {p q : ℕ} (hp : 1 ≤ p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (quadTraceFour M G) ^ 2)
        (stdGaussianMatrix p q) ∧
      ∫ G : Matrix (Fin p) (Fin q) ℝ, (quadTraceFour M G) ^ 2 ∂(stdGaussianMatrix p q) ≤
        279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 * ((M ^ 2).trace) ^ 2 := by
  refine integral_le_of_nonneg_le_opNorm_pow_eight hp
    ((contDiff_quadTraceFour M).continuous.pow 2) (fun _ ↦ sq_nonneg _) (sq_nonneg _) fun G ↦ ?_
  have h2 : quadTraceFour M G ≤ ‖G‖ ^ 4 * (M ^ 2).trace := by
    simpa [quadTraceFour_def] using trace_gram_weighted_pow_le hM G (by norm_num)
  exact (pow_le_pow_left₀ (trace_gram_weighted_pow_nonneg hM G 2) h2 2).trans (le_of_eq (by ring))

/-- **Operator-norm geometric growth bound for
$\mathrm{tr}(G^\top M G)^2 \, \mathrm{tr}((G^\top M G)^2)$**:
for $p \ge 1$ and symmetric positive-semidefinite $M \in \mathbb{R}^{p \times p}$,
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}[\mathrm{tr}(G^\top M G)^2 \, \mathrm{tr}((G^\top M G)^2)]
\le C_{\mathrm{op}} \max(p, q)^4 \mathrm{tr}(M)^2 \mathrm{tr}(M^2)$. -/
theorem integral_quadTraceSq_mul_quadTraceFour_le {p q : ℕ} (hp : 1 ≤ p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ quadTraceSq M G * quadTraceFour M G)
        (stdGaussianMatrix p q) ∧
      ∫ G : Matrix (Fin p) (Fin q) ℝ, quadTraceSq M G * quadTraceFour M G
          ∂(stdGaussianMatrix p q) ≤
        279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 * (M.trace) ^ 2 * (M ^ 2).trace := by
  have h := integral_le_of_nonneg_le_opNorm_pow_eight (q := q)
    (f := fun G : Matrix (Fin p) (Fin q) ℝ ↦ quadTraceSq M G * quadTraceFour M G)
    (A := (M.trace) ^ 2 * (M ^ 2).trace) hp
    ((contDiff_quadTraceSq M).continuous.mul (contDiff_quadTraceFour M).continuous)
    (fun G ↦ mul_nonneg (sq_nonneg _) (trace_gram_weighted_pow_nonneg hM G 2))
    (mul_nonneg (sq_nonneg _) (hM.pow 2).trace_nonneg) fun G ↦ by
      have h1 : 0 ≤ (Gᵀ * M * G).trace := by simpa using trace_gram_weighted_pow_nonneg hM G 1
      have h1' : (Gᵀ * M * G).trace ≤ ‖G‖ ^ 2 * M.trace := by
        simpa using trace_gram_weighted_pow_le hM G le_rfl
      have h2' : quadTraceFour M G ≤ ‖G‖ ^ 4 * (M ^ 2).trace := by
        simpa [quadTraceFour_def] using trace_gram_weighted_pow_le hM G (by norm_num)
      exact (mul_le_mul (pow_le_pow_left₀ h1 h1' 2) h2'
        (trace_gram_weighted_pow_nonneg hM G 2) (by positivity)).trans (le_of_eq (by ring))
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

/-- **Operator-norm geometric growth bound for the mixed square-root trace term**:
for $p \ge 1$ and symmetric positive-semidefinite $M \in \mathbb{R}^{p \times p}$,
$\mathbb{E}_{G \sim \mathcal{G}_{p, q}}
[\mathrm{tr}(G^\top M G) \sqrt{\mathrm{tr}((G^\top M G)^2)} \sqrt{\mathrm{tr}((G^\top M G)^4)}]
\le C_{\mathrm{op}} \max(p, q)^4 \mathrm{tr}(M) \sqrt{\mathrm{tr}(M^2)} \sqrt{\mathrm{tr}(M^4)}$. -/
theorem integral_trace_mul_frob_mul_sqrt_tr4_le {p q : ℕ} (hp : 1 ≤ p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦
          (Gᵀ * M * G).trace * Real.sqrt (quadTraceFour M G) *
            Real.sqrt (((Gᵀ * M * G) ^ 4).trace))
        (stdGaussianMatrix p q) ∧
      ∫ G : Matrix (Fin p) (Fin q) ℝ,
          (Gᵀ * M * G).trace * Real.sqrt (quadTraceFour M G) *
            Real.sqrt (((Gᵀ * M * G) ^ 4).trace) ∂(stdGaussianMatrix p q) ≤
        279936000 * (max (p : ℝ) (q : ℝ)) ^ 4 *
          M.trace * Real.sqrt (M ^ 2).trace * Real.sqrt (M ^ 4).trace := by
  have hcont1 : Continuous (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * M * G).trace) := by
    simpa [pow_one] using continuous_trace_gram_weighted_pow (q := q) M 1
  have h := integral_le_of_nonneg_le_opNorm_pow_eight (q := q)
    (f := fun G : Matrix (Fin p) (Fin q) ℝ ↦
      (Gᵀ * M * G).trace * Real.sqrt (quadTraceFour M G) * Real.sqrt (((Gᵀ * M * G) ^ 4).trace))
    (A := M.trace * Real.sqrt (M ^ 2).trace * Real.sqrt (M ^ 4).trace) hp
    ((hcont1.mul (contDiff_quadTraceFour M).continuous.sqrt).mul
      (continuous_trace_gram_weighted_pow M 4).sqrt)
    (fun G ↦ mul_nonneg (mul_nonneg (by simpa using trace_gram_weighted_pow_nonneg hM G 1)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg hM.trace_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    fun G ↦ by
      have hM1 : 0 ≤ M.trace := hM.trace_nonneg
      have htr1 : (Gᵀ * M * G).trace ≤ ‖G‖ ^ 2 * M.trace := by
        simpa using trace_gram_weighted_pow_le hM G le_rfl
      have htr2 : Real.sqrt (quadTraceFour M G) ≤ ‖G‖ ^ 2 * Real.sqrt (M ^ 2).trace := by
        simpa [quadTraceFour_def] using sqrt_trace_gram_weighted_pow_le hM G (by norm_num)
      have htr4 : Real.sqrt (((Gᵀ * M * G) ^ 4).trace) ≤ ‖G‖ ^ 4 * Real.sqrt (M ^ 4).trace :=
        sqrt_trace_gram_weighted_pow_le hM G (by norm_num)
      exact (mul_le_mul (mul_le_mul htr1 htr2 (Real.sqrt_nonneg _) (by positivity))
        htr4 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

end OperatorNormGrowth

end Papers.arxiv_2108_09887

end
