module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2107_12593.PoBOFramework
public import Papers.arxiv_2107_12593.UncertaintyModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Photonic IC Benchmarks: Mach–Zehnder Interferometer and Microring Add–Drop Filter

This module formalizes the mathematical formulations and PoBO soundness properties for the two
photonic integrated-circuit benchmarks in Sections 5.2 and 5.3 (`numerical_result.tex`) and
Appendix B (`appendix.tex`) of He and Zhang (*PoBO*, `arXiv:2107.12593v2`):

1. **Third-order Mach–Zehnder interferometer (§5.2, Eq. (17))**:
   - Coupling coefficient law `mziCoupling g = Real.exp (-g / 260)` (`numerical_result.tex`
     §5.2), with positivity, strict antitonicity, and `[100, 300]` nm bounds;
   - Chance-constrained MZI feasibility `IsMZIChanceFeasible` (`XT ≤ -4` dB, `α ≤ 1.6` dB on
     `mziDesignBox = [100, 300]^3`) and expected bandwidth objective `mziChanceObj`;
   - Exact bridge `isMZIChanceFeasible_iff_isChanceConstrainedFeasible`, PoBO cubature soundness
     `isMZIChanceFeasible_of_isPoBOCubatureFeasible` for order-2 polynomial surrogates, order-5
     polynomial kinship, and order-10 cubature, and non-degenerate 3D witness
     `exists_mzi_pobo_surrogate_witness`.
2. **Microring add–drop filter (§5.3, `sec:Microring_case`)**:
   - Chance-constrained microring feasibility `IsRingChanceFeasible` (`RE ≥ 20` dB,
     `σ_pass ≤ 0.65` dB on `ringDesignBox = [0.3, 0.6]^4`) and expected bandwidth objective
     `ringChanceObj`;
   - Lower-bound to upper-bound sign-flip bridge
     `isRingChanceFeasible_iff_isChanceConstrainedFeasible`, PoBO cubature soundness
     `isRingChanceFeasible_of_isPoBOCubatureFeasible` for order-2 surrogates, order-5 polynomial
     kinship, and order-10 cubature, and non-degenerate 4D witness
     `exists_ring_pobo_surrogate_witness`.

## Main declarations

- `Papers.arxiv_2107_12593.mziCoupling`, `Papers.arxiv_2107_12593.mziCoupling_pos`,
  `Papers.arxiv_2107_12593.strictAnti_mziCoupling`,
  `Papers.arxiv_2107_12593.mziCoupling_mem_Icc_of_mem_Icc`.
- `Papers.arxiv_2107_12593.IsMZIChanceFeasible`, `Papers.arxiv_2107_12593.mziChanceObj`,
  `Papers.arxiv_2107_12593.isMZIChanceFeasible_iff_isChanceConstrainedFeasible`,
  `Papers.arxiv_2107_12593.isMZIChanceFeasible_of_isPoBOCubatureFeasible`,
  `Papers.arxiv_2107_12593.exists_mzi_pobo_surrogate_witness`.
- `Papers.arxiv_2107_12593.IsRingChanceFeasible`, `Papers.arxiv_2107_12593.ringChanceObj`,
  `Papers.arxiv_2107_12593.isRingChanceFeasible_iff_isChanceConstrainedFeasible`,
  `Papers.arxiv_2107_12593.isRingChanceFeasible_of_isPoBOCubatureFeasible`,
  `Papers.arxiv_2107_12593.exists_ring_pobo_surrogate_witness`.

## Source correspondence

- `numerical_result.tex`:
  - §5.2 (Eq. (17)): `mziCoupling`, `IsMZIChanceFeasible`, `mziChanceObj`,
    `isMZIChanceFeasible_iff_isChanceConstrainedFeasible`,
    `isMZIChanceFeasible_of_isPoBOCubatureFeasible`, `exists_mzi_pobo_surrogate_witness`.
  - §5.3 (Eq. (18)): `IsRingChanceFeasible`, `ringChanceObj`,
    `isRingChanceFeasible_iff_isChanceConstrainedFeasible`,
    `isRingChanceFeasible_of_isPoBOCubatureFeasible`, `exists_ring_pobo_surrogate_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2107_12593

/-! ### Benchmark 2: Third-Order Mach–Zehnder Interferometer (§5.2) -/

section MZICase

/-- Coupling coefficient `τ(g) = exp(-g / 260)` as a function of waveguide gap `g` (in nm) in
the third-order Mach–Zehnder interferometer (`numerical_result.tex` line 249). -/
noncomputable def mziCoupling (g : ℝ) : ℝ :=
  Real.exp (-g / 260)

/-- Definitional formula for `mziCoupling`. -/
theorem mziCoupling_def (g : ℝ) : mziCoupling g = Real.exp (-g / 260) := rfl

/-- `mziCoupling g` is strictly positive for every `g : ℝ`. -/
theorem mziCoupling_pos (g : ℝ) : 0 < mziCoupling g :=
  Real.exp_pos _

/-- `mziCoupling` is strictly decreasing in the waveguide gap `g`. -/
theorem strictAnti_mziCoupling : StrictAnti mziCoupling := fun _ _ hlt ↦
  Real.exp_lt_exp.mpr (by linarith)

/-- For `g ∈ [100, 300]`, `mziCoupling g` lies in `[exp(-300 / 260), exp(-100 / 260)]`. -/
theorem mziCoupling_mem_Icc_of_mem_Icc {g : ℝ} (hg : g ∈ Set.Icc (100 : ℝ) 300) :
    mziCoupling g ∈ Set.Icc (Real.exp (-300 / 260)) (Real.exp (-100 / 260)) :=
  ⟨Real.exp_le_exp.mpr (by linarith [hg.2]), Real.exp_le_exp.mpr (by linarith [hg.1])⟩

/-- Chance-constrained feasibility predicate for the third-order MZI benchmark:
`x ∈ mziDesignBox = [100, 300]^3`, `ℙ(XT(x, ξ) ≤ -4) ≥ 1 - ε`, and
`ℙ(α(x, ξ) ≤ 1.6) ≥ 1 - ε`. -/
def IsMZIChanceFeasible (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (xt alpha : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ∈ mziDesignBox ∧
    1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | xt x ξ ≤ -4} ∧
    1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | alpha x ξ ≤ 8 / 5}

/-- Definitional formula for `IsMZIChanceFeasible`. -/
theorem isMZIChanceFeasible_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (xt alpha : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsMZIChanceFeasible μ xt alpha ε x ↔
      x ∈ mziDesignBox ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | xt x ξ ≤ -4} ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | alpha x ξ ≤ 8 / 5} := Iff.rfl

/-- Characterization of `IsMZIChanceFeasible`. -/
@[simp, grind =]
theorem isMZIChanceFeasible_iff {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {xt alpha : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    IsMZIChanceFeasible μ xt alpha ε x ↔
      x ∈ mziDesignBox ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | xt x ξ ≤ -4} ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 3) | alpha x ξ ≤ 8 / 5} := Iff.rfl

/-- Expected 3-dB bandwidth objective `𝔼_ξ[BW(x, ξ)]` for the MZI benchmark. -/
noncomputable def mziChanceObj (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (bw : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  chanceConstrainedObj μ bw x

/-- Definitional formula for `mziChanceObj`. -/
theorem mziChanceObj_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (bw : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    mziChanceObj μ bw x = chanceConstrainedObj μ bw x := rfl

/-- Exact equivalence between `IsMZIChanceFeasible` and `IsChanceConstrainedFeasible` with
`y = ![xt, alpha]`, `u = ![-4, 8 / 5]`, and `ε_vec = ![ε, ε]`. -/
theorem isMZIChanceFeasible_iff_isChanceConstrainedFeasible
    (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (xt alpha : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsMZIChanceFeasible μ xt alpha ε x ↔
      IsChanceConstrainedFeasible μ mziDesignBox ![xt, alpha] ![-4, 8 / 5] ![ε, ε] x := by
  simp only [isMZIChanceFeasible_iff, isChanceConstrainedFeasible_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **PoBO cubature soundness for the MZI benchmark (§5.2)**: with 2nd-order polynomial
surrogates `xt_hat, alpha_hat` (`totalDegree ≤ 2`), an order-5 polynomial kinship function
(`IsPolyKinship 5 κ`), and an exact order-10 cubature rule (`q = 5`, `2 * q = 10 ≥ 5 * 2`) on
`mziUncertaintyMeasure`, any cubature-feasible design `x` satisfies `IsMZIChanceFeasible` on the
surrogate models. -/
theorem isMZIChanceFeasible_of_isPoBOCubatureFeasible {M : ℕ}
    {xt_hat alpha_hat : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ}
    (hxt_deg : xt_hat.totalDegree ≤ 2) (halpha_deg : alpha_hat.totalDegree ≤ 2)
    {υmin : Fin 2 → ℝ} (hυmin_neg : ∀ i : Fin 2, υmin i < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship 5 κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin 3)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature mziUncertaintyMeasure 10 nodes weights)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hυmin_lb : ∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (mziLowers k) (mziUppers k),
      υmin i ≤ yieldMetric (![xt_hat, alpha_hat] i) (![-4, 8 / 5] i) x ξ)
    (hcub : IsPoBOCubatureFeasible mziDesignBox ![xt_hat, alpha_hat] ![-4, 8 / 5] υmin κ
      nodes weights ![ε, ε] x) :
    IsMZIChanceFeasible mziUncertaintyMeasure
      (fun x' ξ ↦ surrogateEval xt_hat x' ξ)
      (fun x' ξ ↦ surrogateEval alpha_hat x' ξ) ε x := by
  have hy_deg : ∀ i : Fin 2, (![xt_hat, alpha_hat] i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · simpa using hxt_deg
    · simpa using halpha_deg
  have hcc := isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal
    halfTwoSimplex mziMeans mziCovs mziLowers mziUppers
    (fun k _ ↦ ⟨posDef_mziCov, mziLower_lt_mziUpper k⟩)
    hy_deg hυmin_neg hκ hquad (q := 5) (by norm_num) hυmin_lb hcub
  rw [isMZIChanceFeasible_iff_isChanceConstrainedFeasible, mziUncertaintyMeasure_def]
  convert hcc using 1
  ext i x' ξ
  fin_cases i <;> rfl

/-- **Non-degenerate MZI PoBO witness (§5.2)**: on `mziDesignBox = [100, 300]^3` and the correlated
3D truncated Gaussian mixture `mziUncertaintyMeasure`, there exist degree-2 polynomial surrogates
`bw_hat, xt_hat, alpha_hat`, a degree-5 polynomial kinship function, a positive exact degree-10
Tchakaloff cubature rule, and an interior design `x = (200, 150, 200)` satisfying
`IsPoBOCubatureFeasible` and `IsMZIChanceFeasible` at `ε = 1 / 20` with positive expected
bandwidth. -/
theorem exists_mzi_pobo_surrogate_witness :
    ∃ (bw_hat xt_hat alpha_hat : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (υmin : Fin 2 → ℝ)
      (κ : ℝ[X]) (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin 3)) (weights : Fin M → ℝ)
      (x : EuclideanSpace ℝ (Fin 3)),
      bw_hat.totalDegree ≤ 2 ∧ xt_hat.totalDegree ≤ 2 ∧ alpha_hat.totalDegree ≤ 2 ∧
      IsPolyKinship 5 κ ∧ (∀ i : Fin 2, υmin i < 0) ∧
      IsPolyExactCubature mziUncertaintyMeasure 10 nodes weights ∧
      IsPoBOCubatureFeasible mziDesignBox ![xt_hat, alpha_hat] ![-4, 8 / 5] υmin κ
        nodes weights ![1 / 20, 1 / 20] x ∧
      IsMZIChanceFeasible mziUncertaintyMeasure
        (fun x' ξ ↦ surrogateEval xt_hat x' ξ)
        (fun x' ξ ↦ surrogateEval alpha_hat x' ξ) (1 / 20) x ∧
      0 < mziChanceObj mziUncertaintyMeasure (fun x' ξ ↦ surrogateEval bw_hat x' ξ) x := by
  have : IsProbabilityMeasure mziUncertaintyMeasure := isProbabilityMeasure_mziUncertaintyMeasure
  let bw_hat : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    MvPolynomial.X (Sum.inl 0) + MvPolynomial.C (1 / 100) * MvPolynomial.X (Sum.inr 0) ^ 2
  let xt_hat : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    MvPolynomial.C (-6) + MvPolynomial.C (1 / 1000) * MvPolynomial.X (Sum.inr 0) ^ 2
  let alpha_hat : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
    MvPolynomial.C (1 / 5) + MvPolynomial.C (1 / 1000) * MvPolynomial.X (Sum.inr 1) ^ 2
  let υmin : Fin 2 → ℝ := fun _ ↦ -2
  let κ : ℝ[X] := (X + 1 : ℝ[X]) ^ 5
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![200, 150, 200]
  have hdeg2 : ∀ (p₀ p₂ : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) (c : ℝ),
      p₀.totalDegree ≤ 1 → p₂.totalDegree ≤ 1 →
        (p₀ + MvPolynomial.C c * p₂ ^ 2).totalDegree ≤ 2 := by
    intro p₀ p₂ c hp₀ hp₂
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hp₀.trans (by omega)) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hbw_deg : bw_hat.totalDegree ≤ 2 := hdeg2 _ _ _ (by simp) (by simp)
  have hxt_deg : xt_hat.totalDegree ≤ 2 :=
    hdeg2 _ _ _ (by rw [MvPolynomial.totalDegree_C]; omega) (by simp)
  have halpha_deg : alpha_hat.totalDegree ≤ 2 :=
    hdeg2 _ _ _ (by rw [MvPolynomial.totalDegree_C]; omega) (by simp)
  have hκ : IsPolyKinship 5 κ := isPolyKinship_X_add_one_pow (by norm_num : 1 ≤ 5)
  obtain ⟨M, nodes, weights, _, _, _, _, _, hquad⟩ :=
    exists_pos_isPolyExactCubature_truncNormalMixture halfTwoSimplex mziMeans mziCovs
      mziLowers mziUppers (fun k _ ↦ ⟨posDef_mziCov, mziLower_lt_mziUpper k⟩) 10
  have hx_mem : x ∈ mziDesignBox := by
    intro i; fin_cases i <;> simp [x] <;> norm_num
  have hbox_bound : ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (mziLowers k) (mziUppers k),
      ∀ j : Fin 3, -(12 : ℝ) ≤ ξ j ∧ ξ j ≤ 12 := by
    intro ξ hξ j
    rw [Set.mem_iUnion] at hξ
    rcases hξ with ⟨k, hk⟩
    have hj := hk j
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, mziLowers_zero, mziLower₁_apply, mziUppers_zero,
        mziUpper₁_apply, Set.mem_Icc] at hj
      exact ⟨by linarith [hj.1], hj.2⟩
    · simp only [Fin.mk_one, Fin.isValue, mziLowers_one, mziLower₂_apply, mziUppers_one,
        mziUpper₂_apply, Set.mem_Icc] at hj
      exact ⟨hj.1, by linarith [hj.2]⟩
  have hlb : ∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (mziLowers k) (mziUppers k),
      υmin i ≤ yieldMetric (![xt_hat, alpha_hat] i) (![-4, 8 / 5] i) x ξ := by
    intro i ξ _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, υmin, yieldMetric_def, Matrix.cons_val_zero, xt_hat,
        surrogateEval_add, surrogateEval_C, surrogateEval_mul, surrogateEval_pow,
        surrogateEval_X_inr]
      nlinarith [sq_nonneg (ξ 0)]
    · simp only [Fin.mk_one, Fin.isValue, υmin, yieldMetric_def, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, alpha_hat, surrogateEval_add, surrogateEval_C, surrogateEval_mul,
        surrogateEval_pow, surrogateEval_X_inr]
      nlinarith [sq_nonneg (ξ 1)]
  have hy_deg : ∀ i : Fin 2, (![xt_hat, alpha_hat] i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · simpa using hxt_deg
    · simpa using halpha_deg
  have hrisk : IsPoBORiskFeasible mziUncertaintyMeasure mziDesignBox ![xt_hat, alpha_hat]
      ![-4, 8 / 5] υmin κ ![1 / 20, 1 / 20] x := by
    refine ⟨hx_mem, fun i ↦ ?_⟩
    rw [riskIntegral_def]
    have hint_k : Integrable (fun ξ ↦
        κ.eval (scaledYieldEval (υmin i) (![xt_hat, alpha_hat] i) (![-4, 8 / 5] i) x ξ))
        mziUncertaintyMeasure := by
      have hpoly := (totalDegree_riskIntegrandPoly_le_of_isPolyKinship hκ (υmin i)
        (hy_deg i) (![-4, 8 / 5] i) x).trans (by norm_num : 5 * 2 ≤ 10)
      simpa only [eval_riskIntegrandPoly, ← mziUncertaintyMeasure_def] using hquad.integrable hpoly
    have hae0 : ∀ᵐ ξ ∂mziUncertaintyMeasure,
        κ.eval (scaledYieldEval (υmin i) (![xt_hat, alpha_hat] i) (![-4, 8 / 5] i) x ξ) ≤
          (1 / 2 : ℝ) ^ 5 := by
      filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex mziMeans
        mziCovs mziLowers mziUppers] with ξ hξ
      have hneg1 := neg_one_le_scaledYieldEval_of_le (by norm_num : υmin i < 0) (hlb i ξ hξ)
      have hsmall : scaledYieldEval (υmin i) (![xt_hat, alpha_hat] i) (![-4, 8 / 5] i) x ξ ≤
          -(1 / 2 : ℝ) := by
        rw [scaledYieldEval_def]
        fin_cases i
        · have h0 := hbox_bound ξ hξ 0
          simp only [Fin.zero_eta, Fin.isValue, υmin, Matrix.cons_val_zero, xt_hat,
            surrogateEval_add, surrogateEval_C, surrogateEval_mul, surrogateEval_pow,
            surrogateEval_X_inr]
          norm_num
          nlinarith [abs_le.mpr h0]
        · have h1 := hbox_bound ξ hξ 1
          have h1sq : ξ 1 ^ 2 ≤ 144 := by
            nlinarith [mul_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ 12 + ξ 1)
              (by linarith [h1.2] : (0 : ℝ) ≤ 12 - ξ 1)]
          simp only [Fin.mk_one, Fin.isValue, υmin, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            alpha_hat, surrogateEval_add, surrogateEval_C, surrogateEval_mul, surrogateEval_pow,
            surrogateEval_X_inr]
          norm_num
          nlinarith
      simp only [κ, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h_int_le : ∫ ξ, κ.eval (scaledYieldEval (υmin i) (![xt_hat, alpha_hat] i)
        (![-4, 8 / 5] i) x ξ) ∂mziUncertaintyMeasure ≤ (1 / 2 : ℝ) ^ 5 := by
      calc ∫ ξ, κ.eval (scaledYieldEval (υmin i) (![xt_hat, alpha_hat] i)
              (![-4, 8 / 5] i) x ξ) ∂mziUncertaintyMeasure
          ≤ ∫ _ : EuclideanSpace ℝ (Fin 3), ((1 / 2 : ℝ) ^ 5) ∂mziUncertaintyMeasure :=
            integral_mono_ae hint_k (integrable_const _) hae0
        _ = (1 / 2 : ℝ) ^ 5 := by simp
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h_int_le ⊢ <;>
      linarith [show ((1 / 2 : ℝ) ^ 5) ≤ 1 / 20 by norm_num]
  have hcub : IsPoBOCubatureFeasible mziDesignBox ![xt_hat, alpha_hat] ![-4, 8 / 5] υmin κ
      nodes weights ![1 / 20, 1 / 20] x :=
    (isPoBOCubatureFeasible_iff_isPoBORiskFeasible hy_deg hκ hquad (by norm_num : 5 * 2 ≤ 10)
      _ x).mpr hrisk
  have hmzi : IsMZIChanceFeasible mziUncertaintyMeasure
      (fun x' ξ ↦ surrogateEval xt_hat x' ξ)
      (fun x' ξ ↦ surrogateEval alpha_hat x' ξ) (1 / 20) x :=
    isMZIChanceFeasible_of_isPoBOCubatureFeasible hxt_deg halpha_deg (fun _ ↦ by norm_num) hκ
      hquad hlb hcub
  have hbw_pos :
      0 < mziChanceObj mziUncertaintyMeasure (fun x' ξ ↦ surrogateEval bw_hat x' ξ) x := by
    rw [mziChanceObj_def, chanceConstrainedObj_def]
    have hint_bw : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ surrogateEval bw_hat x ξ)
        mziUncertaintyMeasure := by
      simpa [mziUncertaintyMeasure_def] using
        integrable_surrogateEval_truncNormalMixture halfTwoSimplex mziMeans mziCovs mziLowers
          mziUppers bw_hat x
    have hae_bw : ∀ᵐ ξ ∂mziUncertaintyMeasure, (200 : ℝ) ≤ surrogateEval bw_hat x ξ := by
      filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex mziMeans
        mziCovs mziLowers mziUppers] with ξ _
      simp only [bw_hat, surrogateEval_add, surrogateEval_X_inl, surrogateEval_mul,
        surrogateEval_C, surrogateEval_pow, surrogateEval_X_inr, show x 0 = 200 from rfl]
      nlinarith [sq_nonneg (ξ 0)]
    calc (0 : ℝ) < 200 := by norm_num
      _ = ∫ _ : EuclideanSpace ℝ (Fin 3), (200 : ℝ) ∂mziUncertaintyMeasure := by simp
      _ ≤ ∫ ξ, surrogateEval bw_hat x ξ ∂mziUncertaintyMeasure :=
          integral_mono_ae (integrable_const _) hint_bw hae_bw
  exact ⟨bw_hat, xt_hat, alpha_hat, υmin, κ, M, nodes, weights, x, hbw_deg, hxt_deg, halpha_deg,
    hκ, fun _ ↦ by norm_num, hquad, hcub, hmzi, hbw_pos⟩

end MZICase

/-! ### Benchmark 3: Microring Add–Drop Filter (§5.3) -/

section MicroringCase

/-- Chance-constrained feasibility predicate for the microring add–drop filter benchmark:
`x ∈ ringDesignBox = [0.3, 0.6]^4`, `ℙ(RE(x, ξ) ≥ 20) ≥ 1 - ε`, and
`ℙ(σ_pass(x, ξ) ≤ 0.65) ≥ 1 - ε`. -/
def IsRingChanceFeasible (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    (re sigmaPass : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x ∈ ringDesignBox ∧
    1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | 20 ≤ re x ξ} ∧
    1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | sigmaPass x ξ ≤ 13 / 20}

/-- Definitional formula for `IsRingChanceFeasible`. -/
theorem isRingChanceFeasible_def (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    (re sigmaPass : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    IsRingChanceFeasible μ re sigmaPass ε x ↔
      x ∈ ringDesignBox ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | 20 ≤ re x ξ} ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | sigmaPass x ξ ≤ 13 / 20} := Iff.rfl

/-- Characterization of `IsRingChanceFeasible`. -/
@[simp, grind =]
theorem isRingChanceFeasible_iff {μ : Measure (EuclideanSpace ℝ (Fin 4))}
    {re sigmaPass : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 4)} :
    IsRingChanceFeasible μ re sigmaPass ε x ↔
      x ∈ ringDesignBox ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | 20 ≤ re x ξ} ∧
        1 - ε ≤ μ.real {ξ : EuclideanSpace ℝ (Fin 4) | sigmaPass x ξ ≤ 13 / 20} := Iff.rfl

/-- Expected 3-dB bandwidth objective `𝔼_ξ[BW(x, ξ)]` for the microring benchmark. -/
noncomputable def ringChanceObj (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    (bw : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  chanceConstrainedObj μ bw x

/-- Definitional formula for `ringChanceObj`. -/
theorem ringChanceObj_def (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    (bw : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ringChanceObj μ bw x = chanceConstrainedObj μ bw x := rfl

/-- Exact equivalence between `IsRingChanceFeasible` (with lower-bound constraint `20 ≤ RE`) and
`IsChanceConstrainedFeasible` (with upper-bound constraints `-RE ≤ -20` and `σ_pass ≤ 0.65`). -/
theorem isRingChanceFeasible_iff_isChanceConstrainedFeasible
    (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    (re sigmaPass : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    IsRingChanceFeasible μ re sigmaPass ε x ↔
      IsChanceConstrainedFeasible μ ringDesignBox
        ![fun x' ξ ↦ -re x' ξ, sigmaPass] ![-20, 13 / 20] ![ε, ε] x := by
  have hev : {ξ : EuclideanSpace ℝ (Fin 4) | 20 ≤ re x ξ} =
      {ξ : EuclideanSpace ℝ (Fin 4) | -re x ξ ≤ -20} := by
    ext ξ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  simp only [isRingChanceFeasible_iff, isChanceConstrainedFeasible_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hev]

/-- **PoBO cubature soundness for the microring add–drop filter benchmark (§5.3)**: with
2nd-order polynomial surrogates `neg_re_hat, sigma_hat` (`totalDegree ≤ 2`), an order-5 polynomial
kinship function (`IsPolyKinship 5 κ`), and an exact order-10 cubature rule (`q = 5`,
`2 * q = 10 ≥ 5 * 2`) on `ringUncertaintyMeasure`, any cubature-feasible design `x` satisfies
`IsRingChanceFeasible` on the surrogate models. -/
theorem isRingChanceFeasible_of_isPoBOCubatureFeasible {M : ℕ}
    {neg_re_hat sigma_hat : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ}
    (hre_deg : neg_re_hat.totalDegree ≤ 2) (hsigma_deg : sigma_hat.totalDegree ≤ 2)
    {υmin : Fin 2 → ℝ} (hυmin_neg : ∀ i : Fin 2, υmin i < 0)
    {κ : ℝ[X]} (hκ : IsPolyKinship 5 κ)
    {nodes : Fin M → EuclideanSpace ℝ (Fin 4)} {weights : Fin M → ℝ}
    (hquad : IsPolyExactCubature ringUncertaintyMeasure 10 nodes weights)
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hυmin_lb : ∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (ringLowers k) (ringUppers k),
      υmin i ≤ yieldMetric (![neg_re_hat, sigma_hat] i) (![-20, 13 / 20] i) x ξ)
    (hcub : IsPoBOCubatureFeasible ringDesignBox ![neg_re_hat, sigma_hat] ![-20, 13 / 20] υmin κ
      nodes weights ![ε, ε] x) :
    IsRingChanceFeasible ringUncertaintyMeasure
      (fun x' ξ ↦ -surrogateEval neg_re_hat x' ξ)
      (fun x' ξ ↦ surrogateEval sigma_hat x' ξ) ε x := by
  have hy_deg : ∀ i : Fin 2, (![neg_re_hat, sigma_hat] i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · simpa using hre_deg
    · simpa using hsigma_deg
  have hcc := isChanceConstrainedFeasible_of_isPoBOCubatureFeasible_truncNormal
    halfTwoSimplex ringMeans ringCovs ringLowers ringUppers
    (fun k _ ↦ ⟨posDef_ringCov, ringLower_lt_ringUpper k⟩)
    hy_deg hυmin_neg hκ hquad (q := 5) (by norm_num) hυmin_lb hcub
  rw [isRingChanceFeasible_iff_isChanceConstrainedFeasible, ringUncertaintyMeasure_def]
  convert hcc using 1
  ext i x' ξ
  fin_cases i <;> simp

private lemma ringBox_coord_mem_Icc {ξ : EuclideanSpace ℝ (Fin 4)}
    (hξ : ξ ∈ ⋃ k : Fin 2, euclideanBox (ringLowers k) (ringUppers k)) (j : Fin 4) :
    -(3 / 25 : ℝ) ≤ ξ j ∧ ξ j ≤ 3 / 25 := by
  rw [Set.mem_iUnion] at hξ
  rcases hξ with ⟨k, hk⟩
  have hj := hk j
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ringLowers_zero, ringLower₁_apply, ringUppers_zero,
      ringUpper₁_apply, Set.mem_Icc] at hj
    exact ⟨by linarith [hj.1], hj.2⟩
  · simp only [Fin.mk_one, Fin.isValue, ringLowers_one, ringLower₂_apply, ringUppers_one,
      ringUpper₂_apply, Set.mem_Icc] at hj
    exact ⟨hj.1, by linarith [hj.2]⟩

private noncomputable def ringBWWitness : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ :=
  MvPolynomial.C 120 * MvPolynomial.X (Sum.inl 0) +
    MvPolynomial.C 10 * MvPolynomial.X (Sum.inr 0) ^ 2

private noncomputable def ringNegREWitness : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ :=
  MvPolynomial.C (-25) + MvPolynomial.C 10 * MvPolynomial.X (Sum.inr 0) ^ 2

private noncomputable def ringSigmaWitness : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ :=
  MvPolynomial.C (1 / 5) + MvPolynomial.C 5 * MvPolynomial.X (Sum.inr 1) ^ 2

private noncomputable def ringDesignWitness : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![9 / 20, 9 / 20, 9 / 20, 9 / 20]

private lemma ring_pobo_risk_witness :
    (∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (ringLowers k) (ringUppers k),
      (![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i ≤
        yieldMetric (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
          ringDesignWitness ξ) ∧
    IsPoBORiskFeasible ringUncertaintyMeasure ringDesignBox
      ![ringNegREWitness, ringSigmaWitness] ![-20, 13 / 20] ![-5, -(1 / 2)]
      ((X + 1 : ℝ[X]) ^ 5) ![1 / 20, 1 / 20] ringDesignWitness := by
  have : IsProbabilityMeasure ringUncertaintyMeasure := isProbabilityMeasure_ringUncertaintyMeasure
  have hx_mem : ringDesignWitness ∈ ringDesignBox := by
    intro i; fin_cases i <;> simp [ringDesignWitness] <;> norm_num
  have hυ_neg : ∀ i : Fin 2, (![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i < 0 := fun i ↦ by
    fin_cases i <;> norm_num
  have hlb : ∀ i : Fin 2, ∀ ξ ∈ ⋃ k : Fin 2, euclideanBox (ringLowers k) (ringUppers k),
      (![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i ≤
        yieldMetric (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
          ringDesignWitness ξ := by
    intro i ξ _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, yieldMetric_def, Matrix.cons_val_zero,
        ringNegREWitness, surrogateEval_add, surrogateEval_C, surrogateEval_mul, surrogateEval_pow,
        surrogateEval_X_inr]
      nlinarith [sq_nonneg (ξ 0)]
    · simp only [Fin.mk_one, Fin.isValue, yieldMetric_def, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ringSigmaWitness, surrogateEval_add, surrogateEval_C,
        surrogateEval_mul, surrogateEval_pow, surrogateEval_X_inr]
      nlinarith [sq_nonneg (ξ 1)]
  refine ⟨hlb, hx_mem, fun i ↦ ?_⟩
  rw [riskIntegral_def]
  have hint_k : Integrable (fun ξ ↦
      ((X + 1 : ℝ[X]) ^ 5).eval
        (scaledYieldEval ((![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i)
          (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
          ringDesignWitness ξ))
      ringUncertaintyMeasure := by
    rw [ringUncertaintyMeasure_def]
    exact integrable_truncNormalMixture_of_continuous halfTwoSimplex ringMeans ringCovs
      ringLowers ringUppers (by fun_prop)
  have hae0 : ∀ᵐ ξ ∂ringUncertaintyMeasure,
      ((X + 1 : ℝ[X]) ^ 5).eval
        (scaledYieldEval ((![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i)
          (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
          ringDesignWitness ξ) ≤ (1 / 2 : ℝ) ^ 5 := by
    filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex ringMeans
      ringCovs ringLowers ringUppers] with ξ hξ
    have hneg1 := neg_one_le_scaledYieldEval_of_le (hυ_neg i) (hlb i ξ hξ)
    have hsmall :
        scaledYieldEval ((![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i)
          (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
          ringDesignWitness ξ ≤ -(1 / 2 : ℝ) := by
      rw [scaledYieldEval_def]
      fin_cases i
      · have h0 := ringBox_coord_mem_Icc hξ 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ringNegREWitness,
          surrogateEval_add, surrogateEval_C, surrogateEval_mul, surrogateEval_pow,
          surrogateEval_X_inr]
        norm_num
        nlinarith [abs_le.mpr h0]
      · have h1 := ringBox_coord_mem_Icc hξ 1
        have h1sq : ξ 1 ^ 2 ≤ 9 / 625 := by
          nlinarith [mul_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ 3 / 25 + ξ 1)
            (by linarith [h1.2] : (0 : ℝ) ≤ 3 / 25 - ξ 1)]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ringSigmaWitness, surrogateEval_add, surrogateEval_C, surrogateEval_mul,
          surrogateEval_pow, surrogateEval_X_inr]
        norm_num
        nlinarith
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h_int_le : ∫ ξ, ((X + 1 : ℝ[X]) ^ 5).eval
      (scaledYieldEval ((![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i)
        (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
        ringDesignWitness ξ) ∂ringUncertaintyMeasure ≤ (1 / 2 : ℝ) ^ 5 := by
    calc ∫ ξ, ((X + 1 : ℝ[X]) ^ 5).eval
            (scaledYieldEval ((![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i)
              (![ringNegREWitness, ringSigmaWitness] i) (![-20, 13 / 20] i)
              ringDesignWitness ξ) ∂ringUncertaintyMeasure
        ≤ ∫ _ : EuclideanSpace ℝ (Fin 4), ((1 / 2 : ℝ) ^ 5) ∂ringUncertaintyMeasure :=
          integral_mono_ae hint_k (integrable_const _) hae0
      _ = (1 / 2 : ℝ) ^ 5 := by simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h_int_le ⊢ <;>
    linarith [show ((1 / 2 : ℝ) ^ 5) ≤ 1 / 20 by norm_num]

/-- **Non-degenerate Microring PoBO witness (§5.3)**: on `ringDesignBox = [0.3, 0.6]^4` and the
correlated 4D truncated Gaussian mixture `ringUncertaintyMeasure`, there exist degree-2 polynomial
surrogates `bw_hat, neg_re_hat, sigma_hat`, a degree-5 polynomial kinship function, a positive exact
degree-10 Tchakaloff cubature rule, and an interior design `x = (0.45, 0.45, 0.45, 0.45)`
satisfying `IsPoBOCubatureFeasible` and `IsRingChanceFeasible` at `ε = 1 / 20` with positive
expected bandwidth. -/
theorem exists_ring_pobo_surrogate_witness :
    ∃ (bw_hat neg_re_hat sigma_hat : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) (υmin : Fin 2 → ℝ)
      (κ : ℝ[X]) (M : ℕ) (nodes : Fin M → EuclideanSpace ℝ (Fin 4)) (weights : Fin M → ℝ)
      (x : EuclideanSpace ℝ (Fin 4)),
      bw_hat.totalDegree ≤ 2 ∧ neg_re_hat.totalDegree ≤ 2 ∧ sigma_hat.totalDegree ≤ 2 ∧
      IsPolyKinship 5 κ ∧ (∀ i : Fin 2, υmin i < 0) ∧
      IsPolyExactCubature ringUncertaintyMeasure 10 nodes weights ∧
      IsPoBOCubatureFeasible ringDesignBox ![neg_re_hat, sigma_hat] ![-20, 13 / 20] υmin κ
        nodes weights ![1 / 20, 1 / 20] x ∧
      IsRingChanceFeasible ringUncertaintyMeasure
        (fun x' ξ ↦ -surrogateEval neg_re_hat x' ξ)
        (fun x' ξ ↦ surrogateEval sigma_hat x' ξ) (1 / 20) x ∧
      0 < ringChanceObj ringUncertaintyMeasure (fun x' ξ ↦ surrogateEval bw_hat x' ξ) x := by
  have : IsProbabilityMeasure ringUncertaintyMeasure := isProbabilityMeasure_ringUncertaintyMeasure
  have hdeg2 : ∀ (p₀ p₂ : MvPolynomial (Fin 4 ⊕ Fin 4) ℝ) (c : ℝ),
      p₀.totalDegree ≤ 1 → p₂.totalDegree ≤ 1 →
        (p₀ + MvPolynomial.C c * p₂ ^ 2).totalDegree ≤ 2 := by
    intro p₀ p₂ c hp₀ hp₂
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hp₀.trans (by omega)) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hbw_deg : ringBWWitness.totalDegree ≤ 2 := by
    refine hdeg2 _ _ _ ?_ (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; simp
  have hre_deg : ringNegREWitness.totalDegree ≤ 2 :=
    hdeg2 _ _ _ (by rw [MvPolynomial.totalDegree_C]; omega) (by simp)
  have hsigma_deg : ringSigmaWitness.totalDegree ≤ 2 :=
    hdeg2 _ _ _ (by rw [MvPolynomial.totalDegree_C]; omega) (by simp)
  have hκ : IsPolyKinship 5 ((X + 1 : ℝ[X]) ^ 5) :=
    isPolyKinship_X_add_one_pow (by norm_num : 1 ≤ 5)
  have hy_deg : ∀ i : Fin 2, (![ringNegREWitness, ringSigmaWitness] i).totalDegree ≤ 2 := fun i ↦ by
    fin_cases i
    · simpa using hre_deg
    · simpa using hsigma_deg
  have hυ_neg : ∀ i : Fin 2, (![(-5 : ℝ), -(1 / 2)] : Fin 2 → ℝ) i < 0 := fun i ↦ by
    fin_cases i <;> norm_num
  obtain ⟨hlb, hrisk⟩ := ring_pobo_risk_witness
  obtain ⟨M, nodes, weights, _, _, _, _, _, hquad⟩ :=
    exists_pos_isPolyExactCubature_truncNormalMixture halfTwoSimplex ringMeans ringCovs
      ringLowers ringUppers (fun k _ ↦ ⟨posDef_ringCov, ringLower_lt_ringUpper k⟩) 10
  have hcub : IsPoBOCubatureFeasible ringDesignBox ![ringNegREWitness, ringSigmaWitness]
      ![-20, 13 / 20] ![-5, -(1 / 2)] ((X + 1 : ℝ[X]) ^ 5) nodes weights ![1 / 20, 1 / 20]
      ringDesignWitness :=
    (isPoBOCubatureFeasible_iff_isPoBORiskFeasible hy_deg hκ hquad (by norm_num : 5 * 2 ≤ 10)
      _ ringDesignWitness).mpr hrisk
  have hring : IsRingChanceFeasible ringUncertaintyMeasure
      (fun x' ξ ↦ -surrogateEval ringNegREWitness x' ξ)
      (fun x' ξ ↦ surrogateEval ringSigmaWitness x' ξ) (1 / 20) ringDesignWitness :=
    isRingChanceFeasible_of_isPoBOCubatureFeasible hre_deg hsigma_deg hυ_neg hκ
      hquad hlb hcub
  have hbw_pos : 0 <
      ringChanceObj ringUncertaintyMeasure (fun x' ξ ↦ surrogateEval ringBWWitness x' ξ)
        ringDesignWitness := by
    rw [ringChanceObj_def, chanceConstrainedObj_def]
    have hint_bw : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        surrogateEval ringBWWitness ringDesignWitness ξ) ringUncertaintyMeasure := by
      simpa [ringUncertaintyMeasure_def] using
        integrable_surrogateEval_truncNormalMixture halfTwoSimplex ringMeans ringCovs ringLowers
          ringUppers ringBWWitness ringDesignWitness
    have hae_bw : ∀ᵐ ξ ∂ringUncertaintyMeasure,
        (54 : ℝ) ≤ surrogateEval ringBWWitness ringDesignWitness ξ := by
      filter_upwards [ae_mem_iUnion_euclideanBox_truncNormalMixture halfTwoSimplex ringMeans
        ringCovs ringLowers ringUppers] with ξ _
      simp only [ringBWWitness, surrogateEval_add, surrogateEval_mul, surrogateEval_C,
        surrogateEval_X_inl, surrogateEval_pow, surrogateEval_X_inr,
        show ringDesignWitness 0 = 9 / 20 from rfl]
      nlinarith [sq_nonneg (ξ 0)]
    calc (0 : ℝ) < 54 := by norm_num
      _ = ∫ _ : EuclideanSpace ℝ (Fin 4), (54 : ℝ) ∂ringUncertaintyMeasure := by simp
      _ ≤ ∫ ξ, surrogateEval ringBWWitness ringDesignWitness ξ ∂ringUncertaintyMeasure :=
          integral_mono_ae (integrable_const _) hint_bw hae_bw
  exact ⟨ringBWWitness, ringNegREWitness, ringSigmaWitness, ![-5, -(1 / 2)], (X + 1 : ℝ[X]) ^ 5,
    M, nodes, weights, ringDesignWitness, hbw_deg, hre_deg, hsigma_deg, hκ, hυ_neg,
    hquad, hcub, hring, hbw_pos⟩

end MicroringCase

end Papers.arxiv_2107_12593
