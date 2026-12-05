module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kozbur, "Dimension-Free
   Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to
   Multiple Testing", arXiv:2107.10766, https://arxiv.org/abs/2107.10766. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.OrderStat.Anticoncentration
public import PaperLib.Probability.Gaussian.OrderStat.Defs
public import PaperLib.Probability.Gaussian.OrderStat.Density
public import PaperLib.Probability.Gaussian.OrderStat.TieBreaking

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics

Formalization of the main anticoncentration theory from Damian Kozbur, *Dimension-Free
Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to Multiple
Testing*, `arXiv:2107.10766` (`Anticoncentration_kmax.tex`,
lines 298–410), proved under standard Lean axioms on top of
`PaperLib.Probability.Gaussian.OrderStat.{Defs,TieBreaking,Density,Anticoncentration}`.

## Source correspondence

- **Construction of `kTildeMax` and coupling bounds** (lines 354–362, 407–409):
  - `Papers.arxiv_2107_10766.mem_kSubsetArgmax_iff_avg_le`: equivalence between maximizing the
    subset sum and maximizing the subset mean $\bar{X}_A = |A|^{-1} \sum_{j \in A} X_j$.
  - `Papers.arxiv_2107_10766.kTildeMax_le_max`: pointwise dominance
    $k\text{-}\widetilde{\max}(x) \le \max(x)$.
  - `Papers.arxiv_2107_10766.coupling_kTildeMax_eq_descOrderStat_ge`: the coupling lower bound
    $\Pr(k\text{-}\widetilde{\max}(X) = k\text{-}\max(X)) \ge 1 / k$.
  - `Papers.arxiv_2107_10766.coupling_descOrderStat_mem_le_mul_kTildeMax`: level-set dominance
    $\Pr(k\text{-}\max(X) \in B) \le k \Pr(k\text{-}\widetilde{\max}(X) \in B)$.
- **Lemma 1 and proof steps** (lines 370–375, 393–395, 405–408):
  - `Papers.arxiv_2107_10766.residual_decomposition_and_indep`: least-squares residual projection
    decomposition $X_l = \mathbb{E}[X_l X_j] X_j + V_{jl}$, coefficient bound $\le 1$, and
    independence of $\{V_{jl}\}_l$ from $X_j$.
  - `Papers.arxiv_2107_10766.residual_slice_ineq_iff`: affine slice equivalence
    $\min_{l \in A}(V_{jl} + c_l y) \le y \iff \min_{l \in A}(V_{jl} + (c_l - 1)y) \le 0$.
  - `Papers.arxiv_2107_10766.lemma1_kTildeMax_density`: absolute continuity, `HasPDF`,
    centered factorization $\tilde{f}_k(y) = \phi(y) \tilde{G}_k(y)$, monotonicity of $\tilde{G}_k$,
    and Radon–Nikodym density identification.
  - `Papers.arxiv_2107_10766.kTildeMaxDensity_le_inv_millsRatio_mul_tail` and
    `Papers.arxiv_2107_10766.prob_kTildeMax_ge_le_prob_max_ge`: Mills' ratio tail bound and
    domination by $\Pr(\max(X) \ge y)$.
  - `Papers.arxiv_2107_10766.kTildeMax_anticoncentration`: anticoncentration bound for
    $k\text{-}\widetilde{\max}(X)$.
- **Theorem 1** (lines 318–319, 349):
  - `Papers.arxiv_2107_10766.theorem1_multivariateGaussian` and
    `Papers.arxiv_2107_10766.theorem1_multivariateGaussian_apply`: `multivariateGaussian 0 S`
    form with unit diagonal `S j j = 1`.
  - `Papers.arxiv_2107_10766.theorem1_centered` and
    `Papers.arxiv_2107_10766.theorem1_centered_apply`: centered `HasGaussianLaw` form with
    $\mathbb{E}[X_j] = 0$ and $\mathbb{E}[X_j^2] = 1$.
  - `Papers.arxiv_2107_10766.anticoncentration_descOrderStat_of_variance_eq_one`: general-mean
    unit-variance form.
- **Intended-domain witness**:
  - `Papers.arxiv_2107_10766.theorem1_witness_finThree`: non-diagonal rank-2 correlated
    Gaussian witness on `Fin 3` at `k = 2`.

## Formalization Notes

Two statements in the compiled proof of Lemma 1 (lines 385 and 392 of `arXiv:2107.10766`) are
counterexampled and repaired in `Papers.arxiv_2107_10766.Errata` (`README.md#formalization-notes`
items 1–2); the
results in this module use the repaired sum-of-marginals and tie-weighted slice representations.
-/

public section

noncomputable section

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2107_10766

/-! ### 1. Randomized Tie-Breaking Construction and Coupling -/

section Coupling

/-- A `k`-element subset maximizes the coordinate average `k⁻¹ * ∑ j ∈ A, x j` iff it belongs
to `kSubsetArgmax k x`. -/
theorem mem_kSubsetArgmax_iff_avg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (x : ι → ℝ) (A : Finset ι) :
    A ∈ kSubsetArgmax k x ↔
      #A = k ∧ ∀ B : Finset ι, #B = k →
        (k : ℝ)⁻¹ * ∑ j ∈ B, x j ≤ (k : ℝ)⁻¹ * ∑ j ∈ A, x j := by
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
  rw [mem_kSubsetArgmax]
  refine ⟨fun ⟨hAk, hmax⟩ ↦ ⟨hAk, fun B hBk ↦ ?_⟩, fun ⟨hAk, hmax⟩ ↦ ⟨hAk, fun B hBk ↦ ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hmax B hBk) hk_pos.le
  · exact (mul_le_mul_iff_right₀ hk_pos).mp (hmax B hBk)

/-- Every tie-broken order-statistic value `kTildeMax k x t` is bounded above by the maximum
coordinate of `x`. -/
theorem kTildeMax_le_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℕ) (x : ι → ℝ) (t : OrderStatTieSpace ι k) :
    kTildeMax k x t ≤ Finset.univ.sup' Finset.univ_nonempty x :=
  ProbabilityTheory.kTildeMax_le_max k x t

/-- The tie-broken order statistic `kTildeMax` agrees with `Statistics.descOrderStat` with
probability at least `k⁻¹` under the product of `P` and the uniform tie-breaking measure. -/
theorem coupling_kTildeMax_eq_descOrderStat_ge {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X) :
    (k : ℝ)⁻¹ ≤
      (P.prod (tieMeasure ι k)).real
        {p | kTildeMax k (X p.1) p.2 = Statistics.descOrderStat (X p.1) k} :=
  measureReal_descOrderStat_eq_kTildeMax_ge P hk hkp hX

/-- Level-set dominance between `Statistics.descOrderStat` and its randomized tie-breaking
surrogate `kTildeMax` for any measurable set `B : Set ℝ`. -/
theorem coupling_descOrderStat_mem_le_mul_kTildeMax {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | Statistics.descOrderStat (X ω) k ∈ B} ≤
      (k : ℝ) * (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} :=
  measureReal_descOrderStat_mem_le_mul_kTildeMax P hk hkp hX hB

end Coupling

/-! ### 2. Residual Projection, Density Factorization, and Mills' Ratio Steps -/

section DensityAndMills

private lemma variance_eq_one_of_integral_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1) (j : ι) :
    Var[fun ω ↦ X ω j; P] = 1 := by
  have hXj : AEMeasurable (fun ω ↦ X ω j) P :=
    (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX j).aemeasurable
  rw [variance_of_integral_eq_zero hXj (hmean j), hsq j]

/-- Residual projection decomposition, upper bound `gaussianResidualCoeff X P l j ≤ 1`, and
independence between `X · j` and `gaussianResidual X P j` for centered jointly Gaussian vectors
with unit second moments. -/
theorem residual_decomposition_and_indep
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1) :
    (∀ j ω l, X ω l = X ω j * gaussianResidualCoeff X P l j + gaussianResidual X P j ω l) ∧
      (∀ l j, gaussianResidualCoeff X P l j ≤ 1) ∧
      (∀ j, IndepFun (fun ω ↦ X ω j) (gaussianResidual X P j) P) := by
  have := hX.isProbabilityMeasure
  have hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX i).memLp_two
  have hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1 :=
    variance_eq_one_of_integral_eq_zero hX hmean hsq
  refine ⟨fun j ω l ↦ eval_eq_mul_gaussianResidualCoeff_add_gaussianResidual X P j ω l,
    fun l j ↦ gaussianResidualCoeff_le_one (hL2 l) (hL2 j) (hvar l) (hvar j),
    fun j ↦ indepFun_eval_gaussianResidual hX hvar j⟩

/-- Affine slice equivalence on nonempty finite sets `A`:
`min_{l ∈ A} (v l + c l * y) ≤ y` iff `min_{l ∈ A} (v l + (c l - 1) * y) ≤ 0`. -/
theorem residual_slice_ineq_iff {ι : Type*} (A : Finset ι) (hA : A.Nonempty)
    (v c : ι → ℝ) (y : ℝ) :
    A.inf' hA (fun l ↦ v l + c l * y) ≤ y ↔
      A.inf' hA (fun l ↦ v l + (c l - 1) * y) ≤ 0 := by
  rw [Finset.inf'_le_iff, Finset.inf'_le_iff]
  constructor <;> rintro ⟨l, hl, hle⟩ <;> exact ⟨l, hl, by linarith⟩

/-- Centered density factorization and regularity of the randomized tie-broken order statistic
`kTildeMax`: absolute continuity with respect to Lebesgue measure, existence of a probability
density function, factorization as `gaussianPDFReal 0 1 * kTildeMaxWeightSum P X k`,
monotonicity of `kTildeMaxWeightSum P X k`, and Radon–Nikodym density identification. -/
theorem lemma1_kTildeMax_density
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hXm : Measurable X) (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1) :
    (P.prod (tieMeasure ι k)).map (fun p ↦ kTildeMax k (X p.1) p.2) ≪ volume ∧
      HasPDF (fun p ↦ kTildeMax k (X p.1) p.2) (P.prod (tieMeasure ι k)) volume ∧
      (∀ y : ℝ,
        kTildeMaxDensity P X k y = gaussianPDFReal 0 1 y * kTildeMaxWeightSum P X k y) ∧
      Monotone (kTildeMaxWeightSum P X k) ∧
      pdf (fun p ↦ kTildeMax k (X p.1) p.2) (P.prod (tieMeasure ι k)) volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal (kTildeMaxDensity P X k y) := by
  have := hX.isProbabilityMeasure
  have hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX i).memLp_two
  have hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1 :=
    variance_eq_one_of_integral_eq_zero hX hmean hsq
  exact ⟨absolutelyContinuous_map_kTildeMax_volume hk hkp hX hXm hvar,
    hasPDF_kTildeMax hk hkp hX hXm hvar,
    kTildeMaxDensity_eq_gaussianPDFReal_mul_kTildeMaxWeightSum P X k hmean,
    monotone_kTildeMaxWeightSum hk hkp hL2 hvar,
    pdf_kTildeMax_ae_eq hk hkp hX hXm hvar⟩

/-- Mills' ratio upper bound on `kTildeMaxDensity` in terms of the upper-tail probability of
`kTildeMax`. -/
theorem kTildeMaxDensity_le_inv_millsRatio_mul_tail
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hXm : Measurable X) (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1) (y : ℝ) :
    kTildeMaxDensity P X k y ≤
      (millsRatio y)⁻¹ * (P.prod (tieMeasure ι k)).real {p | y ≤ kTildeMax k (X p.1) p.2} := by
  have := hX.isProbabilityMeasure
  have hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1 :=
    variance_eq_one_of_integral_eq_zero hX hmean hsq
  obtain ⟨_, _, hfac, hmono, _⟩ := lemma1_kTildeMax_density hk hkp hXm hX hmean hsq
  have hmills_pos : 0 < millsRatio y := millsRatio_pos y
  have hIoi : ∫ t in Set.Ioi y, gaussianPDFReal 0 1 t ∂volume =
      millsRatio y * gaussianPDFReal 0 1 y := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero y]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]
    rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hIci_lhs : millsRatio y * kTildeMaxDensity P X k y =
      ∫ t in Set.Ici y, gaussianPDFReal 0 1 t * kTildeMaxWeightSum P X k y ∂volume := by
    rw [hfac y, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_mul_const, hIoi]
    ring
  have hint_lhs :
      IntegrableOn (fun t ↦ gaussianPDFReal 0 1 t * kTildeMaxWeightSum P X k y)
        (Set.Ici y) volume :=
    ((integrable_gaussianPDFReal 0 1).mul_const _).integrableOn
  have hint_rhs : IntegrableOn (kTildeMaxDensity P X k) (Set.Ici y) volume :=
    (integrable_kTildeMaxDensity P X k).integrableOn
  have hmono_int :
      ∫ t in Set.Ici y, gaussianPDFReal 0 1 t * kTildeMaxWeightSum P X k y ∂volume ≤
        ∫ t in Set.Ici y, kTildeMaxDensity P X k t ∂volume := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ici fun t ht ↦ ?_
    rw [hfac t]
    exact mul_le_mul_of_nonneg_left (hmono ht) (gaussianPDFReal_nonneg 0 1 t)
  have htail_eq :
      ∫ t in Set.Ici y, kTildeMaxDensity P X k t ∂volume =
        (P.prod (tieMeasure ι k)).real {p | y ≤ kTildeMax k (X p.1) p.2} :=
    (measureReal_kTildeMax_mem_eq_setIntegral hk hkp hX hXm hvar measurableSet_Ici).symm
  have hmul_le :
      millsRatio y * kTildeMaxDensity P X k y ≤
        (P.prod (tieMeasure ι k)).real {p | y ≤ kTildeMax k (X p.1) p.2} :=
    hIci_lhs.trans_le (hmono_int.trans_eq htail_eq)
  exact (le_inv_mul_iff₀ hmills_pos).mpr hmul_le

/-- Upper-tail probability of `kTildeMax` is bounded by the upper-tail probability of the
coordinatewise maximum. -/
theorem prob_kTildeMax_ge_le_prob_max_ge {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [Fintype ι] [Nonempty ι]
    {X : Ω → ι → ℝ} {k : ℕ} (y : ℝ) :
    (P.prod (tieMeasure ι k)).real {p | y ≤ kTildeMax k (X p.1) p.2} ≤
      P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (X ω)} := by
  have hsub : {p : Ω × OrderStatTieSpace ι k | y ≤ kTildeMax k (X p.1) p.2} ⊆
      {ω : Ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (X ω)} ×ˢ Set.univ := by
    intro p hp
    exact ⟨hp.trans (kTildeMax_le_max k (X p.1) p.2), Set.mem_univ p.2⟩
  refine (measureReal_mono hsub).trans_eq ?_
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

/-- Dimension-free anticoncentration bound for the randomized tie-broken order statistic
`kTildeMax` over an arbitrary closed interval `[y, y + ε]`. -/
theorem kTildeMax_anticoncentration {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P) (hXm : Measurable X)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ Set.Icc y (y + ε)} ≤
      ε * (1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P) :=
  measureReal_kTildeMax_mem_Icc_le hk hkp hX hXm hvar y hε

end DensityAndMills

/-! ### 3. Main Dimension-Free Anticoncentration Bounds -/

section MainTheorems

/-- Pointwise dimension-free anticoncentration bound for `Statistics.descOrderStat` under a
centered multivariate Gaussian law `multivariateGaussian 0 S` with unit diagonal entries
`S j j = 1`. -/
theorem theorem1_multivariateGaussian_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    (hS : S.PosSemidef) (hdiag : ∀ j, S j j = 1) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
        {x | Statistics.descOrderStat x.ofLp k ∈ Set.Icc y (y + ε)} ≤
      2 * ε * (k : ℝ) *
        (1 + ∫ x, ‖x.ofLp‖ ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S) :=
  measureReal_descOrderStat_mem_Icc_multivariateGaussian_le hk hkp hS hdiag y hε

/-- Uniform (supremum over `y : ℝ`) dimension-free anticoncentration bound for
`Statistics.descOrderStat` under a centered multivariate Gaussian law `multivariateGaussian 0 S`
with unit diagonal entries `S j j = 1`. -/
theorem theorem1_multivariateGaussian {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    (hS : S.PosSemidef) (hdiag : ∀ j, S j j = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ y : ℝ, (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).real
        {x | Statistics.descOrderStat x.ofLp k ∈ Set.Icc y (y + ε)}) ≤
      2 * ε * (k : ℝ) *
        (1 + ∫ x, ‖x.ofLp‖ ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S) :=
  iSup_measureReal_descOrderStat_mem_Icc_multivariateGaussian_le hk hkp hS hdiag hε

/-- Pointwise dimension-free anticoncentration bound for `Statistics.descOrderStat` of a centered
jointly Gaussian family `X` with unit second moments `∫ ω, (X ω j) ^ 2 ∂P = 1`. -/
theorem theorem1_centered_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1)
    (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)} ≤
      2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) :=
  measureReal_descOrderStat_mem_Icc_le hk hkp hX
    (variance_eq_one_of_integral_eq_zero hX hmean hsq) y hε

/-- Uniform (supremum over `y : ℝ`) dimension-free anticoncentration bound for
`Statistics.descOrderStat` of a centered jointly Gaussian family `X` with unit second moments
`∫ ω, (X ω j) ^ 2 ∂P = 1`. -/
theorem theorem1_centered {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hmean : ∀ j, ∫ ω, X ω j ∂P = 0) (hsq : ∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ y : ℝ, P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)}) ≤
      2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) :=
  iSup_measureReal_descOrderStat_mem_Icc_le hk hkp hX
    (variance_eq_one_of_integral_eq_zero hX hmean hsq) hε

/-- Uniform (supremum over `y : ℝ`) dimension-free anticoncentration bound for
`Statistics.descOrderStat` of an arbitrary jointly Gaussian family `X` with unit marginal
variances. -/
theorem anticoncentration_descOrderStat_of_variance_eq_one
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ y : ℝ, P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)}) ≤
      2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) :=
  iSup_measureReal_descOrderStat_mem_Icc_le hk hkp hX hvar hε

end MainTheorems

/-! ### 4. Non-Vacuity Intended-Domain Witness -/

section Witness

/-- Non-vacuity witness on a non-diagonal, rank-2 positive semidefinite `3 × 3` correlation
matrix at `k = 2`, reusing `ProbabilityTheory.anticoncentrationWitness_finThree` and exhibiting
a correlated centered `HasGaussianLaw` vector satisfying `theorem1_centered`. -/
theorem theorem1_witness_finThree :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ)
      (P : Measure (EuclideanSpace ℝ (Fin 3)))
      (X : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ),
      S.PosSemidef ∧ (∀ i, S i i = 1) ∧ S 0 1 ≠ 0 ∧
        Nontrivial (Fin 3) ∧ 1 ≤ 2 ∧ 2 ≤ Fintype.card (Fin 3) ∧
        HasGaussianLaw X P ∧
        (∀ j, ∫ ω, X ω j ∂P = 0) ∧
        (∀ j, ∫ ω, (X ω j) ^ 2 ∂P = 1) ∧
        cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P] ≠ 0 ∧
        (∀ {ε : ℝ}, 0 ≤ ε →
          (⨆ y : ℝ, P.real {ω | Statistics.descOrderStat (X ω) 2 ∈ Set.Icc y (y + ε)}) ≤
            2 * ε * (2 : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P)) ∧
        (∀ {ε : ℝ}, 0 ≤ ε →
          (⨆ y : ℝ,
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S).real
              {x | Statistics.descOrderStat x.ofLp 2 ∈ Set.Icc y (y + ε)}) ≤
            2 * ε * (2 : ℝ) *
              (1 + ∫ x, ‖x.ofLp‖
                ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S)) := by
  obtain ⟨S, hS, hdiag, h01, hnt, hk, hkp, hbound⟩ := anticoncentrationWitness_finThree
  let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S
  let X : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun x ↦ x.ofLp
  have hX : HasGaussianLaw X P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_equiv (EuclideanSpace.equiv (Fin 3) ℝ)
  have hmean : ∀ j : Fin 3, ∫ ω, X ω j ∂P = 0 := by
    intro j
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    have hL := L.integral_comp_id_comm (IsGaussian.hasGaussianLaw_id (μ := P)).integrable
    change ∫ ω, L ω ∂P = 0
    rw [hL, integral_id_multivariateGaussian, map_zero]
  have hsq : ∀ j : Fin 3, ∫ ω, (X ω j) ^ 2 ∂P = 1 := by
    intro j
    have hXj : AEMeasurable (fun ω ↦ X ω j) P :=
      (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX j).aemeasurable
    have hvar : Var[fun ω ↦ X ω j; P] = 1 := by
      change Var[fun x : EuclideanSpace ℝ (Fin 3) ↦ x j; P] = 1
      rw [variance_eval_multivariateGaussian hS j, hdiag j]
    rw [← variance_of_integral_eq_zero hXj (hmean j), hvar]
  have hcov : cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P] ≠ 0 := by
    change cov[fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0,
      fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1; P] ≠ 0
    rw [covariance_eval_multivariateGaussian hS 0 1]
    exact h01
  refine ⟨S, P, X, hS, hdiag, h01, hnt, hk, hkp, hX, hmean, hsq, hcov, ?_, hbound⟩
  intro ε hε
  exact theorem1_centered hk hkp hX hmean hsq hε

end Witness

end Papers.arxiv_2107_10766
