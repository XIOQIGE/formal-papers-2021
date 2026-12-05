module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2107_06040.ConditionD3
public import Papers.arxiv_2107_06040.Defs
public import Papers.arxiv_2107_06040.MaxExtremeValue
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Papers.arxiv_2107_06040.GaussianLemmas
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Quantiles, Signal-Block Decomposition, and Null-Block Extreme-Value Disappearance

Supporting results for the asymptotic power comparison between CCT and MAX (Corollary 1 and
Theorem 5 in v4, `TSA-MAIN-With-Details-With_supp.tex:327–335, 1462–1520`):

1. Standard Cauchy and Gumbel upper quantiles `cauchyUpperQuantile` ($\xi_{1-\alpha}$) and
   `gumbelUpperQuantile` ($\eta_{1-\alpha}$), their closed forms (`cauchyUpperQuantile_eq_cot`,
   `gumbelUpperQuantile_eq_neg_log_neg_log`), and `gumbelUpperQuantile_ne_paper_typo`
   documenting the typographical expression `-\log(\log \alpha)^{-1}` in
   `TSA-MAIN-With-Details-With_supp.tex:329`.
2. Monotonicity of `cauchyTransform ∘ twoSidedNormalPValue`
   (`cauchyTransform_twoSidedNormalPValue_mono`) and the CCT signal-block decomposition
   (`cctStatistic_twoSidedNormalPValue_ge_decomp`,
   `TSA-MAIN-With-Details-With_supp.tex:1465–1470`).
3. Null-block extreme-value disappearance (`tendsto_null_maxAbs_prob_zero`,
   `TSA-MAIN-With-Details-With_supp.tex:1495–1520`) via Corollary 1
   (`corollary1_maxAbs_gumbel_limit`).

## Main declarations

- `Papers.arxiv_2107_06040.cauchyUpperQuantile`,
  `Papers.arxiv_2107_06040.gumbelUpperQuantile`,
  `Papers.arxiv_2107_06040.cauchyUpperQuantile_eq_cot`,
  `Papers.arxiv_2107_06040.gumbelUpperQuantile_eq_neg_log_neg_log`,
  `Papers.arxiv_2107_06040.gumbelUpperQuantile_ne_paper_typo`
- `Papers.arxiv_2107_06040.twoSidedNormalPValue_mem_Ioo_of_pos`,
  `Papers.arxiv_2107_06040.cauchyTransform_twoSidedNormalPValue_mono`,
  `Papers.arxiv_2107_06040.cctStatistic_twoSidedNormalPValue_ge_decomp`,
  `Papers.arxiv_2107_06040.tendsto_null_maxAbs_prob_zero`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`), Section 2.3 & Supplementary
  Materials (lines 327–330, 1462–1520).

## Formalization notes

- `TSA-MAIN-With-Details-With_supp.tex:329`: prints the `(1 - α)` standard Gumbel quantile as
  `-\log(\log \alpha)^{-1}` instead of `-\log(-\log(1 - α))` (refuted at `α = 1 - exp(-1)` by
  `gumbelUpperQuantile_ne_paper_typo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

/-! ### 1. Standard Cauchy and Gumbel Upper Quantiles (`ArkivCCT.tex:213–215`) -/

/-- The `(1 - α)` quantile `\xi_{1 - α}` (`ArkivCCT.tex:214`) of the standard Cauchy distribution
`cauchyMeasure 0 1`. -/
def cauchyUpperQuantile (α : ℝ) : ℝ :=
  (cauchyMeasure 0 1).quantile (1 - α)

/-- Definitional unfolding of `cauchyUpperQuantile`. -/
theorem cauchyUpperQuantile_def (α : ℝ) :
    cauchyUpperQuantile α = (cauchyMeasure 0 1).quantile (1 - α) := by
  rw [cauchyUpperQuantile]

/-- Closed-form trigonometric expression `\xi_{1 - α} = \cot(\pi α)` (`ArkivCCT.tex:214`)
for `α ∈ (0, 1)`. -/
theorem cauchyUpperQuantile_eq_cot {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    cauchyUpperQuantile α = Real.cot (π * α) := by
  rw [cauchyUpperQuantile_def]
  have h_cdf_eq : ∀ x : ℝ, cdf (cauchyMeasure 0 1) x = 1 / 2 + Real.arctan x / π := by
    intro x
    rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x]
    simp
  have h_mono : StrictMonoOn (cdf (cauchyMeasure 0 1)) Set.univ := by
    intro x _ y _ hxy
    rw [h_cdf_eq x, h_cdf_eq y]
    linarith [div_lt_div_of_pos_right (Real.arctan_strictMono hxy) pi_pos]
  have h_cot_eq : Real.cot (π * α) = Real.tan (π / 2 - π * α) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hθ_lo : -(π / 2) < π / 2 - π * α := by nlinarith [hα.1, hα.2, pi_pos]
  have hθ_hi : π / 2 - π * α < π / 2 := by nlinarith [hα.1, hα.2, pi_pos]
  have h_arc : Real.arctan (Real.cot (π * α)) = π / 2 - π * α := by
    rw [h_cot_eq, Real.arctan_tan hθ_lo hθ_hi]
  have h_val : 1 / 2 + Real.arctan (Real.cot (π * α)) / π = 1 - α := by
    rw [h_arc]; field_simp [pi_ne_zero]; ring
  have h_cdf_cont : Continuous (cdf (cauchyMeasure 0 1)) := by
    have hfun : (cdf (cauchyMeasure 0 1) : ℝ → ℝ) = fun x ↦ 1 / 2 + Real.arctan x / π :=
      funext h_cdf_eq
    rw [hfun]
    fun_prop
  rw [Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (cauchyMeasure 0 1)
    Set.ordConnected_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    h_cdf_cont h_mono]
  · exact ⟨Set.mem_univ _, by rw [h_cdf_eq, h_val]⟩
  · exact ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- The `(1 - α)` quantile `\eta_{1 - α}` (`ArkivCCT.tex:214`) of the standard Gumbel
distribution `gumbelMeasure 0 1`. -/
def gumbelUpperQuantile (α : ℝ) : ℝ :=
  (gumbelMeasure 0 1).quantile (1 - α)

/-- Definitional unfolding of `gumbelUpperQuantile`. -/
theorem gumbelUpperQuantile_def (α : ℝ) :
    gumbelUpperQuantile α = (gumbelMeasure 0 1).quantile (1 - α) := by
  rw [gumbelUpperQuantile]

/-- Closed-form logarithmic expression `\eta_{1 - α} = -\log(-\log(1 - α))` (`ArkivCCT.tex:214`)
for `α ∈ (0, 1)`. -/
theorem gumbelUpperQuantile_eq_neg_log_neg_log {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    gumbelUpperQuantile α = -Real.log (-Real.log (1 - α)) := by
  rw [gumbelUpperQuantile_def,
    TauCeti.Probability.quantile_gumbelMeasure zero_lt_one 0
      ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  ring

/-- Counterexample witness for `ArkivCCT.tex:214`, where the `(1 - α)` Gumbel quantile is printed
as `-\log(\log \alpha)^{-1}` instead of `-\log(-\log(1 - α))`: at `α = 1 - exp(-1) ∈ (0, 1)`,
`gumbelUpperQuantile α = 0` whereas `-Real.log (Real.log α)⁻¹ ≠ 0`. -/
theorem gumbelUpperQuantile_ne_paper_typo :
    let α : ℝ := 1 - Real.exp (-1)
    α ∈ Ioo (0 : ℝ) 1 ∧ gumbelUpperQuantile α = 0 ∧
      -Real.log (Real.log α)⁻¹ ≠ gumbelUpperQuantile α := by
  intro α
  have hα0 : 0 < α := by
    dsimp only [α]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hα1 : α < 1 := by
    dsimp only [α]
    linarith [Real.exp_pos (-1 : ℝ)]
  have hq : gumbelUpperQuantile α = 0 := by
    rw [gumbelUpperQuantile_eq_neg_log_neg_log ⟨hα0, hα1⟩]
    dsimp only [α]
    simp
  refine ⟨⟨hα0, hα1⟩, hq, ?_⟩
  rw [hq, neg_ne_zero]
  have hlog_neg : Real.log α < 0 := Real.log_neg hα0 hα1
  have hinv_neg : (Real.log α)⁻¹ < 0 := inv_lt_zero.mpr hlog_neg
  have hinv_ne1 : (Real.log α)⁻¹ ≠ 1 := by linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg]
    have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two he_gt2
    linarith
  have hα_ne_exp : α ≠ Real.exp (-1) := by
    dsimp only [α]; linarith
  have hinv_ne_neg1 : (Real.log α)⁻¹ ≠ -1 := by
    intro h
    have hlog_eq : Real.log α = -1 := (inv_eq_iff_eq_inv.mp h).trans (by norm_num)
    have : α = Real.exp (-1) := by
      rw [← Real.exp_log hα0, hlog_eq]
    exact hα_ne_exp this
  intro hlog0
  rcases Real.log_eq_zero.mp hlog0 with h0 | h1 | hn1
  · exact hinv_neg.ne h0
  · exact hinv_ne1 h1
  · exact hinv_ne_neg1 hn1

/-! ### 2. Deterministic CCT Signal-Block Decomposition (`ArkivCCT.tex:756–760`) -/

/-- For `x > 0`, `twoSidedNormalPValue x ∈ (0, 1)`. -/
lemma twoSidedNormalPValue_mem_Ioo_of_pos {x : ℝ} (hx : 0 < x) :
    twoSidedNormalPValue x ∈ Ioo (0 : ℝ) 1 := by
  rw [twoSidedNormalPValue_apply, abs_of_pos hx]
  have hhalf : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) x := by
    have h0 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
    linarith
  have h1 : cdf (gaussianReal 0 1) x < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `cauchyTransform ∘ twoSidedNormalPValue` on `(0, ∞)`. -/
lemma cauchyTransform_twoSidedNormalPValue_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    cauchyTransform (twoSidedNormalPValue x) ≤ cauchyTransform (twoSidedNormalPValue y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hpx := twoSidedNormalPValue_mem_Ioo_of_pos hx
  have hpy := twoSidedNormalPValue_mem_Ioo_of_pos hy
  have hp_anti : twoSidedNormalPValue y ≤ twoSidedNormalPValue x := by
    rw [twoSidedNormalPValue_apply, twoSidedNormalPValue_apply, abs_of_pos hx, abs_of_pos hy]
    linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hxy]
  have hθx : (1 / 2 - twoSidedNormalPValue x) * π ∈ Ioo (-(π / 2)) (π / 2) := by
    refine ⟨by nlinarith [hpx.1, hpx.2, pi_pos], by nlinarith [hpx.1, hpx.2, pi_pos]⟩
  have hθy : (1 / 2 - twoSidedNormalPValue y) * π ∈ Ioo (-(π / 2)) (π / 2) := by
    refine ⟨by nlinarith [hpy.1, hpy.2, pi_pos], by nlinarith [hpy.1, hpy.2, pi_pos]⟩
  rw [cauchyTransform_def, cauchyTransform_def]
  exact Real.strictMonoOn_tan.monotoneOn hθx hθy
    (mul_le_mul_of_nonneg_right (by linarith) pi_pos.le)

/-- **Deterministic CCT signal-block decomposition (`ArkivCCT.tex:756–760`)**:
for any nonempty signal index set `Ω : Finset (Fin m)` on which `0 < |Z j|` and `0 ≤ c₀ / m ≤ ω j`,
$$\mathrm{CCT}(\omega, p(Z))
  \ge \frac{c_0}{m} \tan\!\bigl((0.5 - p(\max_{j \in \Omega} |Z_j|))\pi\bigr)
    + \Bigl(\sum_{j \in \Omega} \omega_j - \frac{c_0}{m}\Bigr)
        \tan\!\bigl((0.5 - p(\min_{j \in \Omega} |Z_j|))\pi\bigr)
    + \sum_{j \notin \Omega} \omega_j \tan\!\bigl((0.5 - p(|Z_j|))\pi\bigr).$$ -/
theorem cctStatistic_twoSidedNormalPValue_ge_decomp {m : ℕ}
    {Ω : Finset (Fin m)} (hΩ : Ω.Nonempty)
    {ω Z : Fin m → ℝ} {c₀ : ℝ}
    (hc₀_nn : 0 ≤ c₀ / (m : ℝ))
    (hω_lo : ∀ j ∈ Ω, c₀ / (m : ℝ) ≤ ω j)
    (hZ_pos : ∀ j ∈ Ω, 0 < |Z j|) :
    cctStatistic ω (fun j ↦ twoSidedNormalPValue (Z j)) ≥
      (c₀ / (m : ℝ)) *
        cauchyTransform (twoSidedNormalPValue (Ω.sup' hΩ (fun j ↦ |Z j|))) +
      ((∑ j ∈ Ω, ω j) - c₀ / (m : ℝ)) *
        cauchyTransform (twoSidedNormalPValue (Ω.inf' hΩ (fun j ↦ |Z j|))) +
      ∑ j ∈ Finset.univ \ Ω, ω j * cauchyTransform (twoSidedNormalPValue (Z j)) := by
  let T : ℝ → ℝ := fun x ↦ cauchyTransform (twoSidedNormalPValue x)
  have hT_abs : ∀ x : ℝ, T |x| = cauchyTransform (twoSidedNormalPValue x) := by
    intro x
    dsimp only [T]
    rw [twoSidedNormalPValue_apply, twoSidedNormalPValue_apply, abs_abs]
  set W_max : ℝ := Ω.sup' hΩ (fun j ↦ |Z j|)
  set W_min : ℝ := Ω.inf' hΩ (fun j ↦ |Z j|)
  have hWmin_pos : 0 < W_min := (Finset.lt_inf'_iff hΩ).mpr hZ_pos
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hΩ (fun j ↦ |Z j|)
  change W_max = |Z j₀| at hj₀_eq
  have h_split_univ : cctStatistic ω (fun j ↦ twoSidedNormalPValue (Z j)) =
      (∑ j ∈ Ω, ω j * T |Z j|) +
        ∑ j ∈ Finset.univ \ Ω, ω j * cauchyTransform (twoSidedNormalPValue (Z j)) := by
    rw [cctStatistic_def, ← Finset.sum_sdiff (Finset.subset_univ Ω), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hT_abs]
  have h_split_Ω : ∑ j ∈ Ω, ω j * T |Z j| =
      ω j₀ * T W_max + ∑ j ∈ Ω.erase j₀, ω j * T |Z j| := by
    rw [← Finset.add_sum_erase Ω (fun j ↦ ω j * T |Z j|) hj₀_mem, ← hj₀_eq]
  have h_sum_erase_eq : ∑ j ∈ Ω.erase j₀, ω j = (∑ j ∈ Ω, ω j) - ω j₀ := by
    rw [← Finset.add_sum_erase Ω ω hj₀_mem]
    ring
  have h_erase_ge : ∑ j ∈ Ω.erase j₀, ω j * T |Z j| ≥
      ((∑ j ∈ Ω, ω j) - ω j₀) * T W_min := by
    rw [← h_sum_erase_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_mem : j ∈ Ω := Finset.mem_of_mem_erase hj
    have hωj_nn : 0 ≤ ω j := hc₀_nn.trans (hω_lo j hj_mem)
    have hmin_le : W_min ≤ |Z j| := Finset.inf'_le (fun s ↦ |Z s|) hj_mem
    exact mul_le_mul_of_nonneg_left (cauchyTransform_twoSidedNormalPValue_mono hWmin_pos hmin_le)
      hωj_nn
  have h_j₀_ge : ω j₀ * T W_max ≥
      (c₀ / (m : ℝ)) * T W_max + (ω j₀ - c₀ / (m : ℝ)) * T W_min := by
    have hdiff_nn : 0 ≤ ω j₀ - c₀ / (m : ℝ) := sub_nonneg.mpr (hω_lo j₀ hj₀_mem)
    have hmin_max : W_min ≤ W_max := by
      rw [hj₀_eq]; exact Finset.inf'_le (fun s ↦ |Z s|) hj₀_mem
    have hT_le : T W_min ≤ T W_max :=
      cauchyTransform_twoSidedNormalPValue_mono hWmin_pos hmin_max
    nlinarith
  rw [h_split_univ, h_split_Ω]
  linarith

/-! ### 3. Null-Block Extreme-Value Disappearance (`ArkivCCT.tex:787–810`) -/

private lemma strictMono_nat_dist_le {a b : ℕ} {f : Fin a ↪o Fin b} (i j : Fin a) :
    ((i : ℤ) - (j : ℤ)).natAbs ≤ ((f i : ℤ) - (f j : ℤ)).natAbs := by
  have h_step : ∀ (x : Fin a) (δ : ℕ) (hlt : (x : ℕ) + δ < a),
      (f x : ℕ) + δ ≤ (f ⟨(x : ℕ) + δ, hlt⟩ : ℕ) := by
    intro x δ
    induction δ with
    | zero => intro _; simp
    | succ δ ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 : (f ⟨(x : ℕ) + δ, by omega⟩ : ℕ) < (f ⟨(x : ℕ) + (δ + 1), hlt⟩ : ℕ) :=
        f.strictMono (Fin.mk_lt_mk.mpr (by omega))
      omega
  rcases le_total i j with hij | hji
  · have hfij : (f i : ℕ) ≤ (f j : ℕ) := f.monotone hij
    have hspec := h_step i ((j : ℕ) - (i : ℕ)) (by omega)
    have hfin : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin a) = j := by
      ext; simp; omega
    rw [hfin] at hspec
    have h1 : ((i : ℤ) - (j : ℤ)).natAbs = (j : ℕ) - (i : ℕ) := by omega
    have h2 : ((f i : ℤ) - (f j : ℤ)).natAbs = (f j : ℕ) - (f i : ℕ) := by omega
    omega
  · have hfji : (f j : ℕ) ≤ (f i : ℕ) := f.monotone hji
    have hspec := h_step j ((i : ℕ) - (j : ℕ)) (by omega)
    have hfin : (⟨(j : ℕ) + ((i : ℕ) - (j : ℕ)), by omega⟩ : Fin a) = i := by
      ext; simp; omega
    rw [hfin] at hspec
    have h1 : ((i : ℤ) - (j : ℤ)).natAbs = (i : ℕ) - (j : ℕ) := by omega
    have h2 : ((f i : ℤ) - (f j : ℤ)).natAbs = (f i : ℕ) - (f j : ℕ) := by omega
    omega

private lemma tendsto_log_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0)).comp Real.tendsto_log_atTop

private lemma log_ll_four_pi_sub_log_four (x : ℝ) :
    Real.log x + Real.log (4 * π) - Real.log 4 = Real.log x + Real.log π := by
  rw [Real.log_mul (by norm_num) pi_ne_zero]
  ring

/-- **Null-block extreme-value disappearance (`ArkivCCT.tex:787–810`)**:
under Condition (D3) (`SatisfiesCondD3 m R`), if `Ωc n ⊆ Fin (m n)` is a sequence of nonempty
null coordinate sets (`∀ j ∈ Ωc n, μ n j = 0`) whose cardinality satisfies
`(m n)^{c₁} ≤ |Ωc n| ≤ (m n)^κ` eventually for some `0 < c₁ ≤ κ < 1`, then for every threshold
shift `G : ℝ` and `rem = O(1 / log m_n)`,
$$\lim_{n \to \infty}
  P_{H_1}\!\left(\max_{j \in \Omega_n^c} |Z_{n,j}|
    > a_{m_n} + b_{m_n} G + \mathrm{rem}_n\right) = 0.$$ -/
theorem tendsto_null_maxAbs_prob_zero {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {Ωc : ∀ n, Finset (Fin (m n))}
    (hΩc_ne : ∀ n, (Ωc n).Nonempty)
    (hμ_null : ∀ n, ∀ j ∈ Ωc n, μ n j = 0)
    {c₁ κ : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ κ) (hκ_lt1 : κ < 1)
    (hcard_lo : ∀ᶠ n in atTop, (m n : ℝ) ^ c₁ ≤ ((Ωc n).card : ℝ))
    (hcard_hi : ∀ᶠ n in atTop, ((Ωc n).card : ℝ) ≤ (m n : ℝ) ^ κ)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n)))
    (G : ℝ) :
    Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n <
            (Ωc n).sup' (hΩc_ne n) (fun j ↦ |z j|)})
      atTop (𝓝 0) := by
  let mStar : ℕ → ℕ := fun n ↦ (Ωc n).card
  have h_nezero_star : ∀ n, NeZero (mStar n) := fun n ↦ ⟨(hΩc_ne n).card_pos.ne'⟩
  let f : ∀ n, Fin (mStar n) ↪o Fin (m n) := fun n ↦ (Ωc n).orderEmbOfFin rfl
  let RStar : ∀ n, Matrix (Fin (mStar n)) (Fin (mStar n)) ℝ :=
    fun n ↦ (R n).submatrix (f n) (f n)
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hmStar_real : Tendsto (fun n ↦ (mStar n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hcard_lo ((tendsto_rpow_atTop hc₁_pos).comp hm_real)
  have hmStar_top : Tendsto mStar atTop atTop :=
    tendsto_natCast_atTop_iff.mp hmStar_real
  have hRStar_pd : ∀ n, (RStar n).PosDef := fun n ↦ (hR n).submatrix (f n).injective
  have hRStar_diag : ∀ n k, RStar n k k = 1 := fun n k ↦ hdiag n (f n k)
  have hD3_star : SatisfiesCondD3 mStar RStar := by
    rw [satisfiesCondD3_def] at hD3 ⊢
    obtain ⟨⟨ρ₁, hρ₁_lt1, hρ₁_bound⟩, d, hd_pos, h_d3_lim⟩ := hD3
    refine ⟨⟨ρ₁, hρ₁_lt1, fun n i j hij ↦ hρ₁_bound n (f n i) (f n j) ((f n).injective.ne hij)⟩,
      d, hd_pos, ?_⟩
    have h_lag_le : ∀ n k, lagSupCorr (RStar n) k ≤ lagSupCorr (R n) k := fun n k ↦
      lagSupCorr_le _ (lagSupCorr_nonneg (R n) k) fun i j hkd ↦
        abs_entry_le_lagSupCorr (R n) (hkd.trans (strictMono_nat_dist_le i j))
    have h_bdd_R : ∀ k, BddAbove (Set.range fun n ↦ lagSupCorr (R n) k) := by
      intro k
      refine ⟨max ρ₁ 1, ?_⟩
      rintro _ ⟨n, rfl⟩
      refine lagSupCorr_le _ (by positivity) fun i j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; rw [hdiag n i, abs_one]; exact le_max_right _ _
      · exact (hρ₁_bound n i j hij).trans (le_max_left _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_d3_lim
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_) ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    · have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      have hsup_nn : 0 ≤ sSup (Set.range fun n ↦ lagSupCorr (RStar n) k) :=
        Real.sSup_nonneg (by rintro _ ⟨n, rfl⟩; exact lagSupCorr_nonneg _ _)
      exact mul_nonneg hsup_nn (Real.rpow_nonneg hlog_nn _)
    · have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      have hsup_le : sSup (Set.range fun n ↦ lagSupCorr (RStar n) k) ≤
          sSup (Set.range fun n ↦ lagSupCorr (R n) k) := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        exact (h_lag_le n k).trans (le_csSup (h_bdd_R k) ⟨n, rfl⟩)
      exact mul_le_mul_of_nonneg_right hsup_le (Real.rpow_nonneg hlog_nn _)
  have h_push : ∀ n,
      (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n <
            (Ωc n).sup' (hΩc_ne n) (fun j ↦ |z j|)} =
      1 - (multivariateGaussian 0 (RStar n)).real
        {w : EuclideanSpace ℝ (Fin (mStar n)) |
          maxAbsStatistic w ≤ maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n} := by
    intro n
    let proj : EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin (mStar n)) :=
      fun z ↦ WithLp.toLp 2 fun k ↦ z (f n k)
    have hproj_meas : Measurable proj :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (mStar n) ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (f n k)).measurable)
    have hmap : (multivariateGaussian (μ n) (R n)).map proj = multivariateGaussian 0 (RStar n) := by
      have h1 := TauCeti.Probability.map_comp_multivariateGaussian (μ n) (hR n).posSemidef (f n)
      have hμ0 : (WithLp.toLp 2 fun k ↦ μ n (f n k)) = (0 : EuclideanSpace ℝ (Fin (mStar n))) := by
        ext k
        exact hμ_null n (f n k) (Finset.orderEmbOfFin_mem (Ωc n) rfl k)
      simpa only [proj, hμ0] using h1
    let u_thr : ℝ := maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n
    have hsup_eq : ∀ z : EuclideanSpace ℝ (Fin (m n)),
        (Ωc n).sup' (hΩc_ne n) (fun j ↦ |z j|) = maxAbsStatistic (proj z) := by
      intro z
      rw [maxAbsStatistic_def]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hmem_range : j ∈ Set.range (f n) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem_range with ⟨k, rfl⟩
        exact Finset.le_sup' (fun s : Fin (mStar n) ↦ |proj z s|) (Finset.mem_univ k)
      · refine Finset.sup'_le _ _ fun k _ ↦ ?_
        exact Finset.le_sup' (fun j ↦ |z j|) (Finset.orderEmbOfFin_mem (Ωc n) rfl k)
    have hset_pre : {z : EuclideanSpace ℝ (Fin (m n)) |
        u_thr < (Ωc n).sup' (hΩc_ne n) (fun j ↦ |z j|)} =
        proj ⁻¹' {w : EuclideanSpace ℝ (Fin (mStar n)) | u_thr < maxAbsStatistic w} := by
      ext z; simp only [mem_ofPred_eq, mem_preimage, hsup_eq z]
    have hmeas_gt : MeasurableSet
        {w : EuclideanSpace ℝ (Fin (mStar n)) | u_thr < maxAbsStatistic w} := by
      have h_eq_union : {w : EuclideanSpace ℝ (Fin (mStar n)) | u_thr < maxAbsStatistic w} =
          ⋃ k : Fin (mStar n), {w : EuclideanSpace ℝ (Fin (mStar n)) | u_thr < |w k|} := by
        ext w
        simp only [mem_ofPred_eq, mem_iUnion]
        rw [maxAbsStatistic_def, Finset.lt_sup'_iff]
        exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩⟩
      rw [h_eq_union]
      exact MeasurableSet.iUnion fun k ↦
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)).measurableSet
    rw [hset_pre, measureReal_def, ← Measure.map_apply hproj_meas hmeas_gt, hmap]
    have hcompl : {w : EuclideanSpace ℝ (Fin (mStar n)) | u_thr < maxAbsStatistic w} =
        {w : EuclideanSpace ℝ (Fin (mStar n)) | maxAbsStatistic w ≤ u_thr}ᶜ := by
      ext w; simp [not_le]
    have hmeas_le : MeasurableSet
        {w : EuclideanSpace ℝ (Fin (mStar n)) | maxAbsStatistic w ≤ u_thr} := by
      convert hmeas_gt.compl using 1
      rw [hcompl, compl_compl]
    rw [hcompl, measureReal_def, MeasureTheory.prob_compl_eq_one_sub hmeas_le,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have hmStar_ge3 : ∀ᶠ n in atTop, 3 ≤ mStar n := hmStar_top.eventually (eventually_ge_atTop 3)
  rw [Asymptotics.isBigO_iff] at hrem
  obtain ⟨C_rem, hrem_bound⟩ := hrem
  let C_rem' : ℝ := max C_rem 1
  have hκ_pos : 0 < κ := hc₁_pos.trans_le hc₁_le
  have h_gap_top : Tendsto (fun n ↦
      ((maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n) - maxAbsLocation (mStar n)) /
        maxAbsScale (mStar n)) atTop atTop := by
    have hc_pos : 0 < 2 * (1 / Real.sqrt κ - 1) := by
      have hsκ_lt1 : Real.sqrt κ < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hκ_pos.le hκ_lt1
      have hinv : 1 < 1 / Real.sqrt κ := one_lt_one_div (Real.sqrt_pos.mpr hκ_pos) hsκ_lt1
      linarith
    have h_err0 : Tendsto (fun n ↦
        (Real.log (Real.log (m n)) + Real.log π) /
          (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n))))
        atTop (𝓝 0) := by
      have h_rhs0 : Tendsto (fun n ↦
          (Real.log (Real.log (m n)) + Real.log π) / (2 * Real.sqrt c₁ * Real.log (m n)))
          atTop (𝓝 0) := by
        have h2 := ((tendsto_log_log_div_log.comp hm_real).add
          (tendsto_const_nhds (x := Real.log π) |>.div_atTop
            (Real.tendsto_log_atTop.comp hm_real))).div_const (2 * Real.sqrt c₁)
        rw [add_zero, zero_div] at h2
        refine h2.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs0
        (hm_ge3.and hmStar_ge3 |>.mono fun n ⟨hmn, hmSn⟩ ↦ ?_)
        (hm_ge3.and (hmStar_ge3.and hcard_lo) |>.mono fun n ⟨hmn, hmSn, hclo⟩ ↦ ?_)
      · have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
        have hmS1 : (1 : ℝ) < mStar n := by exact_mod_cast (by omega : 1 < mStar n)
        have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
        have hlogS_pos : 0 < Real.log (mStar n) := Real.log_pos hmS1
        have hlogm_ge1 : 1 ≤ Real.log (m n) := by
          have hm3 : (3 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 3 ≤ m n)
          have he3 : Real.exp 1 ≤ (m n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
          simpa using Real.log_le_log (Real.exp_pos 1) he3
        have hll_nn : 0 ≤ Real.log (Real.log (m n)) := Real.log_nonneg hlogm_ge1
        have hpi_nn : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
        positivity
      · have hm_pos : (0 : ℝ) < m n := by positivity
        have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
        have hmS1 : (1 : ℝ) < mStar n := by exact_mod_cast (by omega : 1 < mStar n)
        have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
        have hlogS_pos : 0 < Real.log (mStar n) := Real.log_pos hmS1
        have hlogm_ge1 : 1 ≤ Real.log (m n) := by
          have hm3 : (3 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 3 ≤ m n)
          have he3 : Real.exp 1 ≤ (m n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
          simpa using Real.log_le_log (Real.exp_pos 1) he3
        have hll_nn : 0 ≤ Real.log (Real.log (m n)) := Real.log_nonneg hlogm_ge1
        have hpi_nn : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
        have hlogS_ge : c₁ * Real.log (m n) ≤ Real.log (mStar n) := by
          rw [← Real.log_rpow hm_pos]
          exact Real.log_le_log (Real.rpow_pos_of_pos hm_pos c₁) hclo
        have hsqrtS_ge : Real.sqrt c₁ * Real.sqrt (Real.log (m n)) ≤
            Real.sqrt (Real.log (mStar n)) := by
          rw [← Real.sqrt_mul hc₁_pos.le]
          exact Real.sqrt_le_sqrt hlogS_ge
        have hden_ge : 2 * Real.sqrt c₁ * Real.log (m n) ≤
            2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)) := by
          have hsq_id : Real.sqrt (Real.log (m n)) ^ 2 = Real.log (m n) :=
            Real.sq_sqrt hlogm_pos.le
          calc 2 * Real.sqrt c₁ * Real.log (m n)
              = 2 * Real.sqrt c₁ * Real.sqrt (Real.log (m n)) ^ 2 := by rw [hsq_id]
            _ = 2 * Real.sqrt (Real.log (m n)) * (Real.sqrt c₁ * Real.sqrt (Real.log (m n))) := by
                ring
            _ ≤ 2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)) :=
                mul_le_mul_of_nonneg_left hsqrtS_ge (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have h_lead_top : Tendsto (fun n ↦
        Real.log (mStar n) * (2 * (1 / Real.sqrt κ - 1) -
          (Real.log (Real.log (m n)) + Real.log π) /
            (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)))) +
        (Real.log π / 2 - |G| - 2 * C_rem')) atTop atTop := by
      have h_sub_lim : Tendsto (fun n ↦
          2 * (1 / Real.sqrt κ - 1) -
            (Real.log (Real.log (m n)) + Real.log π) /
              (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n))))
          atTop (𝓝 (2 * (1 / Real.sqrt κ - 1))) := by
        simpa using tendsto_const_nhds.sub h_err0
      exact ((Real.tendsto_log_atTop.comp hmStar_real).atTop_mul_pos hc_pos h_sub_lim).atTop_add
        (tendsto_const_nhds (x := Real.log π / 2 - |G| - 2 * C_rem'))
    refine tendsto_atTop_mono' atTop ?_ h_lead_top
    filter_upwards [hm_ge3, hmStar_ge3, hcard_hi, hrem_bound] with n hmn hmSn hchi hrb
    have hm_pos : (0 : ℝ) < m n := by positivity
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hmS1 : (1 : ℝ) < mStar n := by exact_mod_cast (by omega : 1 < mStar n)
    have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have hlogS_pos : 0 < Real.log (mStar n) := Real.log_pos hmS1
    have hlogm_ge1 : 1 ≤ Real.log (m n) := by
      have hm3 : (3 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 3 ≤ m n)
      have he3 : Real.exp 1 ≤ (m n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
      simpa using Real.log_le_log (Real.exp_pos 1) he3
    have hlogS_ge1 : 1 ≤ Real.log (mStar n) := by
      have hmS3 : (3 : ℝ) ≤ (mStar n : ℝ) := by exact_mod_cast (by omega : 3 ≤ mStar n)
      have he3 : Real.exp 1 ≤ (mStar n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
      simpa using Real.log_le_log (Real.exp_pos 1) he3
    have hlogS_le_κ : Real.log (mStar n) ≤ κ * Real.log (m n) := by
      rw [← Real.log_rpow hm_pos]
      exact Real.log_le_log (by positivity) hchi
    have hlogS_le_m : Real.log (mStar n) ≤ Real.log (m n) :=
      hlogS_le_κ.trans (mul_le_of_le_one_left hlogm_pos.le hκ_lt1.le)
    have hsqrt_lead : 2 * (1 / Real.sqrt κ - 1) * Real.log (mStar n) ≤
        Real.sqrt (2 * Real.log (mStar n)) *
          (Real.sqrt (2 * Real.log (m n)) - Real.sqrt (2 * Real.log (mStar n))) := by
      have h_m_ge : Real.sqrt (Real.log (mStar n) / κ) ≤ Real.sqrt (Real.log (m n)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀' hκ_pos]
        exact hlogS_le_κ
      have h_div : Real.sqrt (Real.log (mStar n)) / Real.sqrt κ ≤ Real.sqrt (Real.log (m n)) := by
        rwa [Real.sqrt_div hlogS_pos.le] at h_m_ge
      have h2m : Real.sqrt (2 * Real.log (m n)) = Real.sqrt 2 * Real.sqrt (Real.log (m n)) :=
        Real.sqrt_mul zero_le_two (Real.log (m n))
      have h2S : Real.sqrt (2 * Real.log (mStar n)) =
          Real.sqrt 2 * Real.sqrt (Real.log (mStar n)) :=
        Real.sqrt_mul zero_le_two (Real.log (mStar n))
      rw [h2m, h2S]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hsqS : Real.sqrt (Real.log (mStar n)) * Real.sqrt (Real.log (mStar n)) =
          Real.log (mStar n) := Real.mul_self_sqrt hlogS_pos.le
      calc 2 * (1 / Real.sqrt κ - 1) * Real.log (mStar n)
          = (Real.sqrt 2 * Real.sqrt (Real.log (mStar n))) *
              (Real.sqrt 2 * (Real.sqrt (Real.log (mStar n)) / Real.sqrt κ -
                Real.sqrt (Real.log (mStar n)))) := by
            have : (Real.sqrt 2 * Real.sqrt (Real.log (mStar n))) *
                (Real.sqrt 2 * (Real.sqrt (Real.log (mStar n)) / Real.sqrt κ -
                  Real.sqrt (Real.log (mStar n)))) =
                (Real.sqrt 2 * Real.sqrt 2) *
                  (Real.sqrt (Real.log (mStar n)) * Real.sqrt (Real.log (mStar n))) *
                  (1 / Real.sqrt κ - 1) := by ring
            rw [this, hsq2, hsqS]; ring
        _ ≤ (Real.sqrt 2 * Real.sqrt (Real.log (mStar n))) *
              (Real.sqrt 2 * Real.sqrt (Real.log (m n)) -
                Real.sqrt 2 * Real.sqrt (Real.log (mStar n))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [Real.sqrt_nonneg 2]
    have h_G_ge : -|G| ≤ G * (Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n))) := by
      have hratio_le1 : Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n)) ≤ 1 :=
        div_le_one_of_le₀ (Real.sqrt_le_sqrt hlogS_le_m) (Real.sqrt_nonneg _)
      have h1 : |G * (Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n)))| ≤ |G| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (abs_nonneg G) hratio_le1
      linarith [(abs_le.mp h1).1]
    have h_rem_ge : -2 * C_rem' ≤ rem n * Real.sqrt (2 * Real.log (mStar n)) := by
      have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlogm_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hrb
      have hrem_abs : |rem n| ≤ C_rem' / Real.log (m n) := by
        calc |rem n| ≤ C_rem * (1 / Real.log (m n)) := hrb
          _ ≤ C_rem' * (1 / Real.log (m n)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = C_rem' / Real.log (m n) := by ring
      have hsqrt_le : Real.sqrt (2 * Real.log (mStar n)) ≤ 2 * Real.log (m n) := by
        have h1 : 2 * Real.log (mStar n) ≤ (2 * Real.log (m n)) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
      have hprod_le : |rem n * Real.sqrt (2 * Real.log (mStar n))| ≤ 2 * C_rem' := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |rem n| * Real.sqrt (2 * Real.log (mStar n))
            ≤ (C_rem' / Real.log (m n)) * (2 * Real.log (m n)) :=
              mul_le_mul hrem_abs hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * C_rem' := by field_simp [hlogm_pos.ne']
      linarith [(abs_le.mp hprod_le).1]
    have h8m : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
      rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h8S : Real.sqrt (8 * Real.log (mStar n)) = 2 * Real.sqrt (2 * Real.log (mStar n)) := by
      rw [show 8 * Real.log (mStar n) = 4 * (2 * Real.log (mStar n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2m : Real.sqrt (2 * Real.log (m n)) = Real.sqrt 2 * Real.sqrt (Real.log (m n)) :=
      Real.sqrt_mul zero_le_two (Real.log (m n))
    have h2S : Real.sqrt (2 * Real.log (mStar n)) =
        Real.sqrt 2 * Real.sqrt (Real.log (mStar n)) :=
      Real.sqrt_mul zero_le_two (Real.log (mStar n))
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsm : Real.sqrt (Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr hlogm_pos).ne'
    have hsS : Real.sqrt (Real.log (mStar n)) ≠ 0 := (Real.sqrt_pos.mpr hlogS_pos).ne'
    have hllS_nn : 0 ≤ Real.log (Real.log (mStar n)) := Real.log_nonneg hlogS_ge1
    have h_term_llS : (Real.log (Real.log (mStar n)) + Real.log π) / 2 ≥ Real.log π / 2 := by
      linarith
    have h_ratio_m : Real.sqrt (2 * Real.log (mStar n)) / Real.sqrt (2 * Real.log (m n)) =
        Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n)) := by
      rw [h2S, h2m, mul_div_mul_left _ _ hs2]
    have h_ratio_ll : Real.sqrt (2 * Real.log (mStar n)) *
        ((Real.log (Real.log (m n)) + Real.log π) / Real.sqrt (8 * Real.log (m n))) =
        (Real.log (Real.log (m n)) + Real.log π) * Real.sqrt (Real.log (mStar n)) /
          (2 * Real.sqrt (Real.log (m n))) := by
      rw [h8m, h2m, h2S]
      field_simp [hs2, hsm]
    have h_ratio_llS : Real.sqrt (2 * Real.log (mStar n)) *
        ((Real.log (Real.log (mStar n)) + Real.log π) / Real.sqrt (8 * Real.log (mStar n))) =
        (Real.log (Real.log (mStar n)) + Real.log π) / 2 := by
      rw [h8S, h2S]
      field_simp [hs2, hsS]
    have h_ratio_G : Real.sqrt (2 * Real.log (mStar n)) * (maxAbsScale (m n) * G) =
        G * (Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n))) := by
      rw [maxAbsScale_def, inv_mul_eq_div, ← mul_div_assoc, mul_comm _ G, mul_div_assoc, h_ratio_m]
    have h_lhs_eq : ((maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n) -
        maxAbsLocation (mStar n)) / maxAbsScale (mStar n) =
        Real.sqrt (2 * Real.log (mStar n)) *
          (Real.sqrt (2 * Real.log (m n)) - Real.sqrt (2 * Real.log (mStar n))) -
        (Real.log (Real.log (m n)) + Real.log π) * Real.sqrt (Real.log (mStar n)) /
          (2 * Real.sqrt (Real.log (m n))) +
        (Real.log (Real.log (mStar n)) + Real.log π) / 2 +
        G * (Real.sqrt (Real.log (mStar n)) / Real.sqrt (Real.log (m n))) +
        rem n * Real.sqrt (2 * Real.log (mStar n)) := by
      rw [maxAbsScale_def (mStar n), div_inv_eq_mul, maxAbsLocation_def, maxAbsLocation_def,
        log_ll_four_pi_sub_log_four, log_ll_four_pi_sub_log_four, mul_comm]
      calc Real.sqrt (2 * Real.log (mStar n)) *
              ((Real.sqrt (2 * Real.log (m n)) -
                  (Real.log (Real.log (m n)) + Real.log π) / Real.sqrt (8 * Real.log (m n)) +
                  maxAbsScale (m n) * G + rem n) -
                (Real.sqrt (2 * Real.log (mStar n)) -
                  (Real.log (Real.log (mStar n)) + Real.log π) /
                    Real.sqrt (8 * Real.log (mStar n))))
          = Real.sqrt (2 * Real.log (mStar n)) *
                (Real.sqrt (2 * Real.log (m n)) - Real.sqrt (2 * Real.log (mStar n))) -
              Real.sqrt (2 * Real.log (mStar n)) *
                ((Real.log (Real.log (m n)) + Real.log π) / Real.sqrt (8 * Real.log (m n))) +
              Real.sqrt (2 * Real.log (mStar n)) *
                ((Real.log (Real.log (mStar n)) + Real.log π) /
                  Real.sqrt (8 * Real.log (mStar n))) +
              Real.sqrt (2 * Real.log (mStar n)) * (maxAbsScale (m n) * G) +
              rem n * Real.sqrt (2 * Real.log (mStar n)) := by ring
        _ = _ := by rw [h_ratio_ll, h_ratio_llS, h_ratio_G]
    have h_rhs_eq : Real.log (mStar n) * (2 * (1 / Real.sqrt κ - 1) -
        (Real.log (Real.log (m n)) + Real.log π) /
          (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)))) +
        (Real.log π / 2 - |G| - 2 * C_rem') =
        2 * (1 / Real.sqrt κ - 1) * Real.log (mStar n) -
        (Real.log (Real.log (m n)) + Real.log π) * Real.sqrt (Real.log (mStar n)) /
          (2 * Real.sqrt (Real.log (m n))) +
        Real.log π / 2 - |G| - 2 * C_rem' := by
      have hsqS2 : Real.sqrt (Real.log (mStar n)) ^ 2 = Real.log (mStar n) :=
        Real.sq_sqrt hlogS_pos.le
      calc Real.log (mStar n) * (2 * (1 / Real.sqrt κ - 1) -
              (Real.log (Real.log (m n)) + Real.log π) /
                (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)))) +
            (Real.log π / 2 - |G| - 2 * C_rem')
          = Real.sqrt (Real.log (mStar n)) ^ 2 * (2 * (1 / Real.sqrt κ - 1) -
              (Real.log (Real.log (m n)) + Real.log π) /
                (2 * Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (mStar n)))) +
            (Real.log π / 2 - |G| - 2 * C_rem') := by rw [hsqS2]
        _ = _ := by field_simp [hsm, hsS]; ring_nf; rw [hsqS2]; ring
    rw [h_lhs_eq, h_rhs_eq]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT_bound⟩ : ∃ T : ℝ, 1 - Real.exp (-Real.exp (-T)) < ε / 2 := by
    have h_lim_T : Tendsto (fun T : ℝ ↦ 1 - Real.exp (-Real.exp (-T))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ -Real.exp (-T)) atTop (𝓝 (-0)) :=
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      rw [neg_zero] at h1
      have h2 := (Real.continuous_exp.tendsto 0).comp h1
      rw [Real.exp_zero] at h2
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp h_lim_T) (ε / 2) (by linarith)
    refine ⟨T, ?_⟩
    have h1 := hT T le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  let h_cor1 := @corollary1_maxAbs_gumbel_limit mStar h_nezero_star hmStar_top RStar
    hRStar_pd hRStar_diag hD3_star (fun _ ↦ 0) (Asymptotics.isBigO_zero _ _) T
  rw [Metric.tendsto_atTop] at h_cor1
  obtain ⟨N₁, hN₁⟩ := h_cor1 (ε / 2) (by linarith)
  have h_gap_ev : ∀ᶠ n in atTop, T <
      ((maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n) - maxAbsLocation (mStar n)) /
        maxAbsScale (mStar n) :=
    h_gap_top.eventually (eventually_gt_atTop T)
  rw [eventually_atTop] at h_gap_ev hmStar_ge3
  obtain ⟨N₂, hN₂⟩ := h_gap_ev
  obtain ⟨N₃, hN₃⟩ := hmStar_ge3
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_of_max_le_left hn
  have hn₂ : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn₃ : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hmSn : 3 ≤ mStar n := hN₃ n hn₃
  have h_thr_le : maxAbsLocation (mStar n) + maxAbsScale (mStar n) * T ≤
      maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n := by
    have hmS1 : (1 : ℝ) < mStar n := by exact_mod_cast (by omega : 1 < mStar n)
    have hlogS_pos : 0 < Real.log (mStar n) := Real.log_pos hmS1
    have hbS_pos : 0 < maxAbsScale (mStar n) := by
      rw [maxAbsScale_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hgap := (lt_div_iff₀ hbS_pos).mp (hN₂ n hn₂)
    linarith [mul_comm T (maxAbsScale (mStar n))]
  have h_sub_box : {w : EuclideanSpace ℝ (Fin (mStar n)) |
      (maxAbsStatistic w - maxAbsLocation (mStar n) - 0) / maxAbsScale (mStar n) < T} ⊆
      {w : EuclideanSpace ℝ (Fin (mStar n)) |
        maxAbsStatistic w ≤ maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n} := by
    intro w hw
    simp only [mem_ofPred_eq, sub_zero] at hw ⊢
    have hmS1 : (1 : ℝ) < mStar n := by exact_mod_cast (by omega : 1 < mStar n)
    have hlogS_pos : 0 < Real.log (mStar n) := Real.log_pos hmS1
    have hbS_pos : 0 < maxAbsScale (mStar n) := by
      rw [maxAbsScale_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hw_lt := (div_lt_iff₀ hbS_pos).mp hw
    linarith [mul_comm T (maxAbsScale (mStar n))]
  have h_prob_mono :
      (multivariateGaussian 0 (RStar n)).real
        {w : EuclideanSpace ℝ (Fin (mStar n)) |
          (maxAbsStatistic w - maxAbsLocation (mStar n) - 0) / maxAbsScale (mStar n) < T} ≤
      (multivariateGaussian 0 (RStar n)).real
        {w : EuclideanSpace ℝ (Fin (mStar n)) |
          maxAbsStatistic w ≤ maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n} :=
    measureReal_mono h_sub_box (measure_ne_top _ _)
  have h_near := hN₁ n hn₁
  rw [Real.dist_eq] at h_near
  have h_lower_gumbel : Real.exp (-Real.exp (-T)) - ε / 2 <
      (multivariateGaussian 0 (RStar n)).real
        {w : EuclideanSpace ℝ (Fin (mStar n)) |
          (maxAbsStatistic w - maxAbsLocation (mStar n) - 0) / maxAbsScale (mStar n) < T} := by
    linarith [(abs_lt.mp h_near).1]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, h_push n]
  linarith

end Papers.arxiv_2107_06040
