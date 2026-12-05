module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_00492.BILSUpperBound

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section III Detector Relationships, Boundary Counterexamples, and Ordering Chains

This module formalizes Section III (`\label{s:PRPBrelation}`), including Example 1
(`\label{ex:rounding}`) and Example 2 (`\label{ex:BBBL}`), together with the Section II-D box
monotonicity remarks and the complete Section V random-parameter ordering chain of Jinming Wen and
Xiao-Wen Chang, *"On the Success Probability of Three Detectors for the Box-Constrained Integer
Linear Model"* (`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.bilsVoronoiRegion_anti_box`,
  `Papers.arxiv_2108_00492.detBILSSuccessProb_anti_box`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb_le_half_one_add_phiSigma_col`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb_le_half_one_add_phiSigma_min_col`,
  `Papers.arxiv_2108_00492.randBoxRounding_le_randBoxBabai_le_randBILS_le_bilsUpperBoundMu`:
  Section II-D remarks on box monotonicity and random-parameter upper bounds, and the Section V
  ordering chain `P_{\mathrm{R}}^{\mathrm{BR}} \le P_{\mathrm{R}}^{\mathrm{BB}} \le
  P_{\mathrm{R}}^{\mathrm{BL}} \le \mu^{\mathrm{BL}}`.
* `Papers.arxiv_2108_00492.example1Matrix`,
  `Papers.arxiv_2108_00492.detBoxRoundingSuccessProb_example1_eq_integral`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_example1_eq`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_lt_detBoxRoundingSuccessProb_example1`:
  Example 1 (`\label{ex:rounding}`), showing that on `\hat{x}_1 = \ell_1`, `\hat{x}_2 = \ell_2`
  with `\sigma = 1` and `R = \begin{bmatrix} 2 & -1 \\ 0 & 1 \end{bmatrix}`,
  `P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x}) > P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})`.
* `Papers.arxiv_2108_00492.example2Matrix`, `Papers.arxiv_2108_00492.example2Lower`,
  `Papers.arxiv_2108_00492.example2Upper`, `Papers.arxiv_2108_00492.example2Xhat`,
  `Papers.arxiv_2108_00492.detBoxBabaiSuccessProb_example2_eq`,
  `Papers.arxiv_2108_00492.mem_bilsVoronoiRegion_example2_iff`,
  `Papers.arxiv_2108_00492.bilsVoronoiRegion_example2_eq_union`,
  `Papers.arxiv_2108_00492.detBILSSuccessProb_example2_eq_integral`,
  `Papers.arxiv_2108_00492.detBILSSuccessProb_lt_detBoxBabaiSuccessProb_example2`:
  Example 2 (`\label{ex:BBBL}`), giving the closed-form Babai formula, the 3-half-plane and
  2-branch union characterizations of `\mathcal{S}^{\mathrm{BL}}(\hat{x})`, the Gaussian integral
  representation, and `P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) >
  P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})`.

## Source correspondence

* Section II-D remarks (lines 733–739, 776–778), Section III-A Example 1 (`\label{ex:rounding}`,
  lines 874–882), Section III-B Example 2 (`\label{ex:BBBL}`, lines 954–978), and Section V
  Conclusion (lines 1240–1242).
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal
namespace Papers.arxiv_2108_00492

/-! ### 1. Section II-D and Section V remarks: box monotonicity and complete ordering chain -/
/-- Section II-D (lines 736–738): Shrinking the constraint box `\mathcal{B}(\ell', u') \subseteq
\mathcal{B}(\ell, u)` enlarges the BILS Voronoi region `\mathcal{S}^{\mathrm{BL}}(\hat{x})`. -/
theorem bilsVoronoiRegion_anti_box {n : ℕ} {ℓ u ℓ' u' : Fin n → ℤ}
    (hℓ : ∀ i, ℓ i ≤ ℓ' i) (hu : ∀ i, u' i ≤ u i)
    (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    bilsVoronoiRegion ℓ u R xhat ⊆ bilsVoronoiRegion ℓ' u' R xhat := by
  intro ξ hξ x hx
  refine hξ x (mem_bilsBox_iff.mpr fun i => ?_)
  rcases (mem_bilsBox_iff.mp hx) i with ⟨h₁, h₂⟩
  exact ⟨(hℓ i).trans h₁, h₂.trans (hu i)⟩
/-- Section II-D (lines 736–738): For fixed `R`, `\sigma`, and `\hat{x} \in \mathcal{B}(\ell', u')`,
the deterministic BILS success probability `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})` increases as the
constraint box `\mathcal{B}` gets smaller (`\mathcal{B}(\ell', u') \subseteq \mathcal{B}(\ell, u)`).
-/
theorem detBILSSuccessProb_anti_box {n : ℕ} {ℓ u ℓ' u' : Fin n → ℤ}
    (hℓ : ∀ i, ℓ i ≤ ℓ' i) (hu : ∀ i, u' i ≤ u i)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xhat : Fin n → ℤ} (hxhat' : xhat ∈ bilsBox ℓ' u') {xBL xBL' : (Fin n → ℝ) → (Fin n → ℤ)}
    (hBL : IsBILSSolution ℓ u R xBL) (hBL' : IsBILSSolution ℓ' u' R xBL') :
    detBILSSuccessProb R σ xBL xhat ≤ detBILSSuccessProb R σ xBL' xhat := by
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i =>
    ⟨(hℓ i).trans ((mem_bilsBox_iff.mp hxhat') i).1,
     ((mem_bilsBox_iff.mp hxhat') i).2.trans (hu i)⟩
  rw [detBILSSuccessProb_eq_measureReal hR hσ hBL hxhat,
    detBILSSuccessProb_eq_measureReal hR hσ hBL' hxhat']
  exact measureReal_mono (bilsVoronoiRegion_anti_box hℓ hu R xhat)
/-- Section II-D (lines 776–777): By Theorem 6 (`\eqref{e:PBLDUB}`) and Theorem 7
(`\eqref{e:PBLR}`), for every column index `i`,
`P_{\mathrm{R}}^{\mathrm{BL}} \le \frac{1}{2}(1 + \phi_\sigma(\|R e_i\|_2))`. -/
theorem randBILSSuccessProb_le_half_one_add_phiSigma_col {n : ℕ} {ℓ u : Fin n → ℤ}
    (hlu : ∀ j, ℓ j < u j) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det)
    {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL)
    (i : Fin n) : randBILSSuccessProb ℓ u R σ xBL ≤
      (1 + phiSigma σ ‖WithLp.toLp 2 (fun k => R k i)‖) / 2 := by
  have hlu_le : ∀ j, ℓ j ≤ u j := fun j => (hlu j).le
  rw [randBILSSuccessProb_eq_sum_detBILSSuccessProb hlu_le R σ hBL]
  have hprod_pos : 0 < ∏ j : Fin n, ((u j - ℓ j + 1 : ℤ) : ℝ) :=
    Finset.prod_pos fun j _ => by
      have := hlu j; exact_mod_cast (by omega : (0 : ℤ) < u j - ℓ j + 1)
  have hsum_le : ∑ xbar ∈ bilsFinbox ℓ u, detBILSSuccessProb R σ xBL xbar ≤
      ∑ _xbar ∈ bilsFinbox ℓ u, (1 + phiSigma σ ‖WithLp.toLp 2 (fun k => R k i)‖) / 2 := by
    refine Finset.sum_le_sum fun xbar hxbar => ?_
    have hxbar_box : xbar ∈ bilsBox ℓ u := by rwa [mem_bilsBox_iff, ← mem_bilsFinbox_iff]
    exact detBILSSuccessProb_le_half_one_add_phiSigma_col hlu hR hσ hBL hxbar_box i
  rw [Finset.sum_const, nsmul_eq_mul, card_bilsFinbox_eq_prod hlu_le] at hsum_le
  exact (inv_mul_le_iff₀ hprod_pos).mpr hsum_le
/-- Section II-D (lines 776–777): When `n > 0`, the minimum-column upper bound of Theorem 6
(`\eqref{e:PBLDUB}`) is also an upper bound on `P_{\mathrm{R}}^{\mathrm{BL}}`. -/
theorem randBILSSuccessProb_le_half_one_add_phiSigma_min_col {n : ℕ} [NeZero n] {ℓ u : Fin n → ℤ}
    (hlu : ∀ j, ℓ j < u j) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det)
    {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    randBILSSuccessProb ℓ u R σ xBL ≤
      (1 + phiSigma σ (Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n => ‖WithLp.toLp 2 (fun k => R k i)‖))) / 2 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin n => ‖WithLp.toLp 2 (fun k => R k i)‖)
  rw [hi₀]; exact randBILSSuccessProb_le_half_one_add_phiSigma_col hlu hR hσ hBL i₀
/-- Section V (lines 1240–1242): Complete random-parameter success-probability ordering chain
`P_{\mathrm{R}}^{\mathrm{BR}} \le P_{\mathrm{R}}^{\mathrm{BB}} \le P_{\mathrm{R}}^{\mathrm{BL}} \le
\mu^{\mathrm{BL}}`. -/
theorem randBoxRounding_le_randBoxBabai_le_randBILS_le_bilsUpperBoundMu {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    randBoxRoundingSuccessProb ℓ u R σ ≤ randBoxBabaiSuccessProb ℓ u R σ ∧
      randBoxBabaiSuccessProb ℓ u R σ ≤ randBILSSuccessProb ℓ u R σ xBL ∧
      randBILSSuccessProb ℓ u R σ xBL ≤ bilsUpperBoundMu ℓ u R σ :=
  ⟨randBoxRoundingSuccessProb_le_randBoxBabaiSuccessProb hR hR_pos hσ hlu,
   randBoxBabaiSuccessProb_le_randBILSSuccessProb (fun i => (hlu i).le) R hσ hBL,
   randBILSSuccessProb_le_bilsUpperBoundMu hR hR_pos hσ hlu hBL⟩

/-! ### 2. 2D standard Gaussian comparison engine for Section III counterexamples -/
private abbrev stdGaussKernel2D (v : Fin 2 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * 1 ^ 2)))
private theorem measurable_stdGaussKernel2D : Measurable stdGaussKernel2D := by
  unfold stdGaussKernel2D; fun_prop
private theorem lintegral_stdGaussKernel2D_ne_top :
    (∫⁻ v : Fin 2 → ℝ, stdGaussKernel2D v) ≠ ⊤ := by
  have huniv : (gaussianVecMeasure 2 1).real Set.univ = 1 := by simp [measureReal_def]
  rw [gaussianVecMeasure_real_eq_integral one_pos Set.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop)]
    at huniv
  intro htop
  change (∫⁻ v : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * 1 ^ 2)))) = ⊤
    at htop
  rw [htop, ENNReal.toReal_top, mul_zero] at huniv; exact one_ne_zero huniv.symm
private theorem norm_toLp_fin2_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
private theorem exp_neg_half_le_sum_three {a b₁ b₂ b₃ : ℝ}
    (ht₁ : 0 ≤ 1 - (b₁ - a) / 4) (ht₂ : 0 ≤ 1 - (b₂ - a) / 4) (ht₃ : 0 ≤ 1 - (b₃ - a) / 4)
    (hsq : 1 ≤ (1 - (b₁ - a) / 4) ^ 2 + (1 - (b₂ - a) / 4) ^ 2 + (1 - (b₃ - a) / 4) ^ 2) :
    Real.exp (-a / (2 * 1 ^ 2)) ≤ Real.exp (-b₁ / (2 * 1 ^ 2)) +
      Real.exp (-b₂ / (2 * 1 ^ 2)) + Real.exp (-b₃ / (2 * 1 ^ 2)) := by
  have hstep : ∀ b, 0 ≤ 1 - (b - a) / 4 →
      Real.exp (-a / (2 * 1 ^ 2)) * (1 - (b - a) / 4) ^ 2 ≤ Real.exp (-b / (2 * 1 ^ 2)) := by
    intro b ht
    have hexp : 1 - (b - a) / 4 ≤ Real.exp (-(b - a) / 4) := by
      have h := Real.add_one_le_exp (-(b - a) / 4); linarith
    have hsq_le : (1 - (b - a) / 4) ^ 2 ≤ Real.exp (-(b - a) / 2) := by
      have hmul : (1 - (b - a) / 4) ^ 2 ≤ (Real.exp (-(b - a) / 4)) ^ 2 := by nlinarith
      have hpow : (Real.exp (-(b - a) / 4)) ^ 2 = Real.exp (-(b - a) / 2) := by
        rw [sq, ← Real.exp_add]; ring_nf
      linarith
    have hprod := mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos (-a / (2 * 1 ^ 2))).le
    rw [← Real.exp_add] at hprod; refine hprod.trans_eq ?_; congr 1; ring
  have h₁ := hstep b₁ ht₁; have h₂ := hstep b₂ ht₂; have h₃ := hstep b₃ ht₃
  have h₀ : Real.exp (-a / (2 * 1 ^ 2)) * 1 ≤ Real.exp (-a / (2 * 1 ^ 2)) *
      ((1 - (b₁ - a) / 4) ^ 2 + (1 - (b₂ - a) / 4) ^ 2 + (1 - (b₃ - a) / 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  linarith
private theorem lintegral_indicator_preimage_add (S : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) :
    (∫⁻ w, ((fun w => w - c) ⁻¹' S).indicator f w) = ∫⁻ v, S.indicator (fun v => f (v + c)) v := by
  rw [← lintegral_add_right_eq_self (fun w => ((fun w => w - c) ⁻¹' S).indicator f w) c]
  refine lintegral_congr fun v => ?_; by_cases hv : v ∈ S
  · have hv' : v + c ∈ (fun w => w - c) ⁻¹' S := by simpa [Set.mem_preimage] using hv
    rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
  · have hv' : v + c ∉ (fun w => w - c) ⁻¹' S := by simpa [Set.mem_preimage] using hv
    rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
private theorem lintegral_indicator_preimage_sub_left (S : Set (Fin 2 → ℝ)) (c : Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) :
    (∫⁻ w, ((fun w => c - w) ⁻¹' S).indicator f w) = ∫⁻ v, S.indicator (fun v => f (c - v)) v := by
  rw [← lintegral_sub_left_eq_self (fun w => ((fun w => c - w) ⁻¹' S).indicator f w) c]
  refine lintegral_congr fun v => ?_; by_cases hv : v ∈ S
  · have hv' : c - v ∈ (fun w => c - w) ⁻¹' S := by simpa [Set.mem_preimage] using hv
    rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
  · have hv' : c - v ∉ (fun w => c - w) ⁻¹' S := by simpa [Set.mem_preimage] using hv
    rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]
private theorem lintegral_indicator_stdGaussKernel2D_pos {S : Set (Fin 2 → ℝ)}
    (hS : MeasurableSet S) {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (hsub : Set.pi univ (fun i => Set.Ioc (a i) (b i)) ⊆ S) :
    0 < ∫⁻ v, S.indicator stdGaussKernel2D v := by
  rw [lintegral_pos_iff_support (measurable_stdGaussKernel2D.indicator hS)]
  have hbox_sub : Set.pi univ (fun i => Set.Ioc (a i) (b i)) ⊆
      Function.support (S.indicator stdGaussKernel2D) := fun v hv => by
    rw [Function.mem_support, Set.indicator_of_mem (hsub hv)]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hbox_sub)
  change 0 < (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
    (Set.pi univ fun i => Set.Ioc (a i) (b i))
  rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab 0))).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab 1))).ne'
private theorem gaussianVecMeasure_real_eq_toReal_lintegral (S : Set (Fin 2 → ℝ))
    (hS : MeasurableSet S) : (gaussianVecMeasure 2 1).real S =
      ((Real.sqrt (2 * Real.pi) * 1) ^ 2)⁻¹ * (∫⁻ v, S.indicator stdGaussKernel2D v).toReal := by
  rw [gaussianVecMeasure_real_eq_integral one_pos S,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop),
    ← lintegral_indicator hS]
private theorem indicator_four_disjoint_le {α : Type*} {S₁ S₂ S₃ S₄ T : Set α}
    (h₁ : S₁ ⊆ T) (h₂ : S₂ ⊆ T) (h₃ : S₃ ⊆ T) (h₄ : S₄ ⊆ T)
    (hd₁₂ : Disjoint S₁ S₂) (hd₁₃ : Disjoint S₁ S₃) (hd₁₄ : Disjoint S₁ S₄)
    (hd₂₃ : Disjoint S₂ S₃) (hd₂₄ : Disjoint S₂ S₄) (hd₃₄ : Disjoint S₃ S₄)
    (f : α → ℝ≥0∞) (x : α) :
    S₁.indicator f x + S₂.indicator f x + S₃.indicator f x + S₄.indicator f x ≤
      T.indicator f x := by
  by_cases hx₁ : x ∈ S₁
  · rw [Set.indicator_of_mem hx₁, Set.indicator_of_notMem (Set.disjoint_left.mp hd₁₂ hx₁),
      Set.indicator_of_notMem (Set.disjoint_left.mp hd₁₃ hx₁),
      Set.indicator_of_notMem (Set.disjoint_left.mp hd₁₄ hx₁), Set.indicator_of_mem (h₁ hx₁)]; simp
  · rw [Set.indicator_of_notMem hx₁, zero_add]; by_cases hx₂ : x ∈ S₂
    · rw [Set.indicator_of_mem hx₂, Set.indicator_of_notMem (Set.disjoint_left.mp hd₂₃ hx₂),
        Set.indicator_of_notMem (Set.disjoint_left.mp hd₂₄ hx₂),
        Set.indicator_of_mem (h₂ hx₂)]; simp
    · rw [Set.indicator_of_notMem hx₂, zero_add]
      by_cases hx₃ : x ∈ S₃
      · rw [Set.indicator_of_mem hx₃, Set.indicator_of_notMem (Set.disjoint_left.mp hd₃₄ hx₃),
          Set.indicator_of_mem (h₃ hx₃)]; simp
      · rw [Set.indicator_of_notMem hx₃, zero_add]
        by_cases hx₄ : x ∈ S₄
        · rw [Set.indicator_of_mem hx₄, Set.indicator_of_mem (h₄ hx₄)]
        · rw [Set.indicator_of_notMem hx₄]; exact bot_le
private theorem gaussianVecMeasure_real_lt_of_three_maps
    {E₁ E₂ S S₁ S₂ S₃ : Set (Fin 2 → ℝ)} {a b : Fin 2 → ℝ}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hS : MeasurableSet S)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    (hnull : gaussianVecMeasure 2 1 ((E₁ \ E₂) \ S) = 0) (hab : ∀ i, a i < b i)
    (hsub₁ : S₁ ⊆ E₂ \ E₁) (hsub₂ : S₂ ⊆ E₂ \ E₁) (hsub₃ : S₃ ⊆ E₂ \ E₁)
    (hsub₄ : Set.pi univ (fun i => Set.Ioc (a i) (b i)) ⊆ E₂ \ E₁)
    (hd₁₂ : Disjoint S₁ S₂) (hd₁₃ : Disjoint S₁ S₃)
    (hd₁₄ : Disjoint S₁ (Set.pi univ (fun i => Set.Ioc (a i) (b i)))) (hd₂₃ : Disjoint S₂ S₃)
    (hd₂₄ : Disjoint S₂ (Set.pi univ (fun i => Set.Ioc (a i) (b i))))
    (hd₃₄ : Disjoint S₃ (Set.pi univ (fun i => Set.Ioc (a i) (b i))))
    (hdom : (∫⁻ v, S.indicator stdGaussKernel2D v) ≤
      (∫⁻ v, S₁.indicator stdGaussKernel2D v) + (∫⁻ v, S₂.indicator stdGaussKernel2D v) +
        (∫⁻ v, S₃.indicator stdGaussKernel2D v)) :
    (gaussianVecMeasure 2 1).real E₁ < (gaussianVecMeasure 2 1).real E₂ := by
  let R₀ : Set (Fin 2 → ℝ) := Set.pi univ (fun i => Set.Ioc (a i) (b i))
  have hR₀ : MeasurableSet R₀ := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hsplit₁ : E₁ = (E₁ ∩ E₂) ∪ (E₁ \ E₂) := (Set.inter_union_sdiff E₁ E₂).symm
  have hsplit₂ : E₂ = (E₁ ∩ E₂) ∪ (E₂ \ E₁) := by
    rw [Set.inter_comm]; exact (Set.inter_union_sdiff E₂ E₁).symm
  have hdisj₁ : Disjoint (E₁ ∩ E₂) (E₁ \ E₂) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hdisj₂ : Disjoint (E₁ ∩ E₂) (E₂ \ E₁) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.1
  have hval₁ : (gaussianVecMeasure 2 1).real E₁ =
      (gaussianVecMeasure 2 1).real (E₁ ∩ E₂) + (gaussianVecMeasure 2 1).real (E₁ \ E₂) := by
    conv_lhs => rw [hsplit₁]
    exact measureReal_union hdisj₁ (hE₁.diff hE₂)
  have hval₂ : (gaussianVecMeasure 2 1).real E₂ =
      (gaussianVecMeasure 2 1).real (E₁ ∩ E₂) + (gaussianVecMeasure 2 1).real (E₂ \ E₁) := by
    conv_lhs => rw [hsplit₂]
    exact measureReal_union hdisj₂ (hE₂.diff hE₁)
  rw [hval₁, hval₂]
  have hle_diff : (gaussianVecMeasure 2 1).real (E₁ \ E₂) ≤ (gaussianVecMeasure 2 1).real S := by
    rw [measureReal_def, measureReal_def]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hcov : E₁ \ E₂ ⊆ S ∪ ((E₁ \ E₂) \ S) := fun v hv =>
      (em (v ∈ S)).imp id fun hvS => ⟨hv, hvS⟩
    calc gaussianVecMeasure 2 1 (E₁ \ E₂)
        ≤ gaussianVecMeasure 2 1 (S ∪ ((E₁ \ E₂) \ S)) := measure_mono hcov
      _ ≤ gaussianVecMeasure 2 1 S + gaussianVecMeasure 2 1 ((E₁ \ E₂) \ S) :=
        measure_union_le S ((E₁ \ E₂) \ S)
      _ = gaussianVecMeasure 2 1 S := by rw [hnull, add_zero]
  have hlt_diff : (gaussianVecMeasure 2 1).real S < (gaussianVecMeasure 2 1).real (E₂ \ E₁) := by
    rw [gaussianVecMeasure_real_eq_toReal_lintegral S hS,
      gaussianVecMeasure_real_eq_toReal_lintegral (E₂ \ E₁) (hE₂.diff hE₁)]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hne_top : (∫⁻ v, (E₂ \ E₁).indicator stdGaussKernel2D v) ≠ ⊤ :=
      ne_top_of_le_ne_top lintegral_stdGaussKernel2D_ne_top
        (lintegral_mono fun v => Set.indicator_le_self _ _ v)
    have hR₀_pos : 0 < ∫⁻ v, R₀.indicator stdGaussKernel2D v :=
      lintegral_indicator_stdGaussKernel2D_pos hR₀ hab Subset.rfl
    have hsum_le : (∫⁻ v, S₁.indicator stdGaussKernel2D v) +
        (∫⁻ v, S₂.indicator stdGaussKernel2D v) + (∫⁻ v, S₃.indicator stdGaussKernel2D v) +
        (∫⁻ v, R₀.indicator stdGaussKernel2D v) ≤ ∫⁻ v, (E₂ \ E₁).indicator stdGaussKernel2D v := by
      have hm₁ := measurable_stdGaussKernel2D.indicator hS₁
      have hm₂ := measurable_stdGaussKernel2D.indicator hS₂
      have hm₃ := measurable_stdGaussKernel2D.indicator hS₃
      rw [← lintegral_add_left hm₁, ← lintegral_add_left (f := fun v =>
        S₁.indicator stdGaussKernel2D v + S₂.indicator stdGaussKernel2D v) (hm₁.add hm₂),
        ← lintegral_add_left (f := fun v => S₁.indicator stdGaussKernel2D v +
          S₂.indicator stdGaussKernel2D v + S₃.indicator stdGaussKernel2D v)
          ((hm₁.add hm₂).add hm₃)]
      exact lintegral_mono (indicator_four_disjoint_le hsub₁ hsub₂ hsub₃ hsub₄
        hd₁₂ hd₁₃ hd₁₄ hd₂₃ hd₂₄ hd₃₄ stdGaussKernel2D)
    have hS_ne_top : (∫⁻ v, S.indicator stdGaussKernel2D v) ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top ((hdom.trans le_self_add).trans hsum_le)
    have hsum3_ne_top : (∫⁻ v, S₁.indicator stdGaussKernel2D v) +
        (∫⁻ v, S₂.indicator stdGaussKernel2D v) + (∫⁻ v, S₃.indicator stdGaussKernel2D v) ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top (le_self_add.trans hsum_le)
    rw [ENNReal.toReal_lt_toReal hS_ne_top hne_top]
    exact lt_of_le_of_lt hdom ((ENNReal.lt_add_right hsum3_ne_top hR₀_pos.ne').trans_le hsum_le)
  linarith

/-! ### 3. Section III-A, Example 1 (`\label{ex:rounding}`): `P_{\mathrm{D}}^{\mathrm{BR}} >
P_{\mathrm{D}}^{\mathrm{BB}}` on the boundary -/
/-- Upper triangular matrix `R = \begin{bmatrix} 2 & -1 \\ 0 & 1 \end{bmatrix}` from Example 1
(`\label{ex:rounding}`, line 875). -/
def example1Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 0, 1]
theorem example1Matrix_def : example1Matrix = !![(2 : ℝ), -1; 0, 1] := rfl
@[simp] theorem example1Matrix_apply_zero_zero : example1Matrix 0 0 = 2 := rfl
@[simp] theorem example1Matrix_apply_zero_one : example1Matrix 0 1 = -1 := rfl
@[simp] theorem example1Matrix_apply_one_zero : example1Matrix 1 0 = 0 := rfl
@[simp] theorem example1Matrix_apply_one_one : example1Matrix 1 1 = 1 := rfl
/-- `example1Matrix` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_example1Matrix : example1Matrix.BlockTriangular id := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact False.elim (lt_irrefl _ hij)
  · exact False.elim (Nat.not_lt_zero _ hij)
  · rfl
  · exact False.elim (lt_irrefl _ hij)
/-- `example1Matrix` has positive diagonal entries `r_{11} = 2 > 0` and `r_{22} = 1 > 0`. -/
theorem example1Matrix_diag_pos (i : Fin 2) : 0 < example1Matrix i i := by
  fin_cases i <;> norm_num [example1Matrix]
/-- `\det(R) = 2` in Example 1 (`\label{ex:rounding}`). -/
@[simp] theorem det_example1Matrix : example1Matrix.det = 2 := by
  rw [Matrix.det_of_isUpperTriangular blockTriangular_example1Matrix, Fin.prod_univ_two]; norm_num
/-- Example 1 (`\label{ex:rounding}`, line 878): Exact integral formula for
`P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})` when `\sigma = 1`, `R = \begin{bmatrix} 2 & -1 \\ 0 & 1
\end{bmatrix}`, `\hat{x}_1 = \ell_1 < u_1`, and `\hat{x}_2 = \ell_2 < u_2`. -/
theorem detBoxRoundingSuccessProb_example1_eq_integral {ℓ u xhat : Fin 2 → ℤ}
    (hlu : ∀ i, ℓ i < u i) (hx0 : xhat 0 = ℓ 0) (hx1 : xhat 1 = ℓ 1) :
    detBoxRoundingSuccessProb ℓ u example1Matrix 1 xhat =
      (2 / (2 * Real.pi)) *
        ∫ ξ in Set.pi univ (fun _ : Fin 2 => Set.Iic (1 / 2 : ℝ)),
          Real.exp (-‖WithLp.toLp 2 (example1Matrix *ᵥ ξ)‖ ^ 2 / 2) := by
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => by
    fin_cases i
    · exact ⟨hx0.ge, hx0.trans_le (hlu 0).le⟩
    · exact ⟨hx1.ge, hx1.trans_le (hlu 1).le⟩
  rw [detBoxRoundingSuccessProb_eq_integral blockTriangular_example1Matrix
    example1Matrix_diag_pos one_pos hlu hxhat, det_example1Matrix]
  have hconst : (Real.sqrt (2 * Real.pi) * 1) ^ 2 = 2 * Real.pi := by
    rw [mul_one, Real.sq_sqrt (by positivity)]
  have hset : boxRoundingInterval ℓ u xhat = fun _ : Fin 2 => Set.Iic (1 / 2 : ℝ) := by
    ext i t; fin_cases i
    · simp [boxRoundingInterval_of_eq_left hx0]
    · simp [boxRoundingInterval_of_eq_left hx1]
  rw [hconst, hset]; congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Iic) fun ξ _ => ?_
  ring_nf
/-- Example 1 (`\label{ex:rounding}`, line 879): Exact closed-form product formula for
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})` when `\sigma = 1`, `R = \begin{bmatrix} 2 & -1 \\ 0 & 1
\end{bmatrix}`, `\hat{x}_1 = \ell_1 < u_1`, and `\hat{x}_2 = \ell_2 < u_2`:
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) = \frac{1}{4}(1 + \phi_1(1))(1 + \phi_1(2))`. -/
theorem detBoxBabaiSuccessProb_example1_eq {ℓ u xhat : Fin 2 → ℤ}
    (hlu : ∀ i, ℓ i < u i) (hx0 : xhat 0 = ℓ 0) (hx1 : xhat 1 = ℓ 1) :
    detBoxBabaiSuccessProb ℓ u example1Matrix 1 xhat =
      (1 / 4 : ℝ) * (1 + phiSigma 1 1) * (1 + phiSigma 1 2) := by
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => by
    fin_cases i
    · exact ⟨hx0.ge, hx0.trans_le (hlu 0).le⟩
    · exact ⟨hx1.ge, hx1.trans_le (hlu 1).le⟩
  rw [detBoxBabaiSuccessProb_eq_prod blockTriangular_example1Matrix
    example1Matrix_diag_pos one_pos hlu hxhat, Fin.prod_univ_two,
    babaiCoordSuccessProb_def, babaiCoordSuccessProb_def,
    ite_eq_left (Or.inl hx0), ite_eq_left (Or.inl hx1),
    example1Matrix_apply_zero_zero, example1Matrix_apply_one_one]; ring
private theorem inv_example1Matrix_mulVec (v : Fin 2 → ℝ) :
    example1Matrix⁻¹ *ᵥ v = ![(v 0 + v 1) / 2, v 1] := by
  have hunit : IsUnit example1Matrix.det :=
    isUnit_det_of_blockTriangular blockTriangular_example1Matrix example1Matrix_diag_pos
  have hmul : example1Matrix *ᵥ ![(v 0 + v 1) / 2, v 1] = v := by
    ext i; fin_cases i
    · simp [example1Matrix, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [example1Matrix, mulVec, dotProduct, Fin.sum_univ_two]
  calc example1Matrix⁻¹ *ᵥ v
      = example1Matrix⁻¹ *ᵥ (example1Matrix *ᵥ ![(v 0 + v 1) / 2, v 1]) := by rw [hmul]
    _ = ![(v 0 + v 1) / 2, v 1] := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul example1Matrix hunit, one_mulVec]
/-- Example 1 (`\label{ex:rounding}`, line 881): On the lower corner `\hat{x}_1 = \ell_1 < u_1`,
`\hat{x}_2 = \ell_2 < u_2` with `\sigma = 1` and
`R = \begin{bmatrix} 2 & -1 \\ 0 & 1 \end{bmatrix}`, the box-constrained rounding detector strictly
outperforms the box-constrained Babai detector:
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) < P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})`. -/
theorem detBoxBabaiSuccessProb_lt_detBoxRoundingSuccessProb_example1 {ℓ u xhat : Fin 2 → ℤ}
    (hlu : ∀ i, ℓ i < u i) (hx0 : xhat 0 = ℓ 0) (hx1 : xhat 1 = ℓ 1) :
    detBoxBabaiSuccessProb ℓ u example1Matrix 1 xhat <
      detBoxRoundingSuccessProb ℓ u example1Matrix 1 xhat := by
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => by
    fin_cases i
    · exact ⟨hx0.ge, hx0.trans_le (hlu 0).le⟩
    · exact ⟨hx1.ge, hx1.trans_le (hlu 1).le⟩
  have hunit : IsUnit example1Matrix.det :=
    isUnit_det_of_blockTriangular blockTriangular_example1Matrix example1Matrix_diag_pos
  let E_BB : Set (Fin 2 → ℝ) := {v | v 0 ≤ 1 ∧ v 1 ≤ 1 / 2}
  let E_BR : Set (Fin 2 → ℝ) := {v | v 0 + v 1 ≤ 1 ∧ v 1 ≤ 1 / 2}
  have hBB_set : {v : Fin 2 → ℝ |
      boxBabaiDetector ℓ u example1Matrix (example1Matrix *ᵥ intVecToReal xhat + v) = xhat} =
      E_BB := by
    ext v; rw [Set.mem_ofPred_eq, boxBabaiDetector_eq_iff blockTriangular_example1Matrix
      example1Matrix_diag_pos hlu hxhat v, Fin.forall_fin_two,
      boxRoundingInterval_of_eq_left hx0, boxRoundingInterval_of_eq_left hx1,
      example1Matrix_apply_zero_zero, example1Matrix_apply_one_one]
    simp only [E_BB, Set.mem_Iic, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> refine ⟨by linarith, by linarith⟩
  have hBR_set : {v : Fin 2 → ℝ |
      boxRoundingDetector ℓ u example1Matrix (example1Matrix *ᵥ intVecToReal xhat + v) = xhat} =
      E_BR := by
    ext v; rw [Set.mem_ofPred_eq, boxRoundingDetector_eq_iff hunit hlu hxhat,
      inv_example1Matrix_mulVec v, Fin.forall_fin_two,
      boxRoundingInterval_of_eq_left hx0, boxRoundingInterval_of_eq_left hx1]
    simp only [E_BR, Set.mem_Iic, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> refine ⟨by linarith, by linarith⟩
  rw [detBoxBabaiSuccessProb_def, detDetectorSuccessProb_def, hBB_set,
    detBoxRoundingSuccessProb_def, detDetectorSuccessProb_def, hBR_set]
  let S : Set (Fin 2 → ℝ) := {v | v 0 < 1 ∧ v 1 < 1 / 2 ∧ 1 < v 0 + v 1}
  let c₁ : Fin 2 → ℝ := ![2, 0]; let c₂ : Fin 2 → ℝ := ![1 / 2, -1]
  let c₃ : Fin 2 → ℝ := ![1 / 2, -3 / 2]
  let S₁ : Set (Fin 2 → ℝ) := (fun w => c₁ - w) ⁻¹' S
  let S₂ : Set (Fin 2 → ℝ) := (fun w => w - c₂) ⁻¹' S
  let S₃ : Set (Fin 2 → ℝ) := (fun w => w - c₃) ⁻¹' S
  have hE_BB : MeasurableSet E_BB := (measurableSet_le (measurable_pi_apply 0)
    measurable_const).inter (measurableSet_le (measurable_pi_apply 1) measurable_const)
  have hE_BR : MeasurableSet E_BR :=
    (measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1))
      measurable_const).inter (measurableSet_le (measurable_pi_apply 1) measurable_const)
  have hS : MeasurableSet S := by
    have hS_eq : S = {v : Fin 2 → ℝ | v 0 < 1} ∩
        ({v : Fin 2 → ℝ | v 1 < 1 / 2} ∩ {v : Fin 2 → ℝ | 1 < v 0 + v 1}) := by ext v; simp [S]
    rw [hS_eq]; exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
  have hS₁ : MeasurableSet S₁ := hS.preimage (measurable_const.sub measurable_id)
  have hS₂ : MeasurableSet S₂ := hS.preimage (measurable_id.sub measurable_const)
  have hS₃ : MeasurableSet S₃ := hS.preimage (measurable_id.sub measurable_const)
  have hnull : gaussianVecMeasure 2 1 ((E_BB \ E_BR) \ S) = 0 := by
    let H₀ : Set (Fin 2 → ℝ) := {v | (![1, 0] : Fin 2 → ℝ) ⬝ᵥ v = 1}
    let H₁ : Set (Fin 2 → ℝ) := {v | (![0, 1] : Fin 2 → ℝ) ⬝ᵥ v = 1 / 2}
    have hsub : (E_BB \ E_BR) \ S ⊆ H₀ ∪ H₁ := by
      rintro v ⟨⟨⟨hv0, hv1⟩, hnotBR⟩, hnotS⟩
      have hsum : 1 < v 0 + v 1 := not_le.mp fun hle => hnotBR ⟨hle, hv1⟩
      rcases lt_or_eq_of_le hv0 with hlt0 | heq0
      · rcases lt_or_eq_of_le hv1 with hlt1 | heq1
        · exact False.elim (hnotS ⟨hlt0, hlt1, hsum⟩)
        · right; simp [H₁, dotProduct, Fin.sum_univ_two, heq1]
      · left; simp [H₀, dotProduct, Fin.sum_univ_two, heq0]
    have hH₀ : gaussianVecMeasure 2 1 H₀ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos (fun h => one_ne_zero (congrFun h 0)) 1
    have hH₁ : gaussianVecMeasure 2 1 H₁ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos (fun h => one_ne_zero (congrFun h 1)) (1 / 2)
    exact measure_mono_null hsub (measure_union_null hH₀ hH₁)
  refine gaussianVecMeasure_real_lt_of_three_maps hE_BB hE_BR hS hS₁ hS₂ hS₃ hnull
    (a := ![1, -2]) (b := ![3 / 2, -3 / 2]) (fun i => by fin_cases i <;> norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro w ⟨hw0, hw1, hwsum⟩
    simp only [c₁, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1 hwsum
    refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · rintro w ⟨hw0, hw1, hwsum⟩
    simp only [c₂, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1 hwsum
    refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · rintro w ⟨hw0, hw1, hwsum⟩
    simp only [c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1 hwsum
    refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · intro w hw; have hw0 := hw 0 trivial; have hw1 := hw 1 trivial
    simp only [Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1
    refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ ⟨hw0', hw1', hwsum'⟩
    simp only [c₁, c₂, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ ⟨hw0', hw1', hwsum'⟩
    simp only [c₁, c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₁, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ ⟨hw0', hw1', hwsum'⟩
    simp only [c₂, c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₂, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [Set.disjoint_left]; rintro w ⟨hw0, hw1, hwsum⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₃, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [lintegral_indicator_preimage_sub_left S c₁ stdGaussKernel2D,
      lintegral_indicator_preimage_add S c₂ stdGaussKernel2D,
      lintegral_indicator_preimage_add S c₃ stdGaussKernel2D]
    have hm1 : Measurable (S.indicator fun v => stdGaussKernel2D (c₁ - v)) :=
      (measurable_stdGaussKernel2D.comp (measurable_const.sub measurable_id)).indicator hS
    have hm2 : Measurable (S.indicator fun v => stdGaussKernel2D (v + c₂)) :=
      (measurable_stdGaussKernel2D.comp (measurable_id.add measurable_const)).indicator hS
    rw [← lintegral_add_left hm1,
      ← lintegral_add_left (f := fun v => S.indicator (fun u => stdGaussKernel2D (c₁ - u)) v +
        S.indicator (fun u => stdGaussKernel2D (u + c₂)) v) (hm1.add hm2)]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Set.indicator_of_mem hv,
        Set.indicator_of_mem hv]
      rcases hv with ⟨hv0, hv1, hvsum⟩
      simp only [stdGaussKernel2D, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_toLp_fin2_sq v, norm_toLp_fin2_sq (c₁ - v), norm_toLp_fin2_sq (v + c₂),
        norm_toLp_fin2_sq (v + c₃)]
      simp only [c₁, c₂, c₃, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine exp_neg_half_le_sum_three (by linarith) (by linarith) (by linarith) ?_
      nlinarith [sq_nonneg (164 * v 0 - 129), sq_nonneg (v 0 + v 1 - 1)]
    · simp [Set.indicator_of_notMem hv]

/-! ### 4. Section III-B, Example 2 (`\label{ex:BBBL}`): `P_{\mathrm{D}}^{\mathrm{BB}} >
P_{\mathrm{D}}^{\mathrm{BL}}` on the boundary -/
/-- Upper triangular matrix `R = \begin{bmatrix} 2 & -1 \\ 0 & 2 \end{bmatrix}` from Example 2
(`\label{ex:BBBL}`, line 956). -/
def example2Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 0, 2]
theorem example2Matrix_def : example2Matrix = !![(2 : ℝ), -1; 0, 2] := rfl
@[simp] theorem example2Matrix_apply_zero_zero : example2Matrix 0 0 = 2 := rfl
@[simp] theorem example2Matrix_apply_zero_one : example2Matrix 0 1 = -1 := rfl
@[simp] theorem example2Matrix_apply_one_zero : example2Matrix 1 0 = 0 := rfl
@[simp] theorem example2Matrix_apply_one_one : example2Matrix 1 1 = 2 := rfl
/-- Box lower bound `\ell = [1, 1]^T` in Example 2 (`\label{ex:BBBL}`, line 957). -/
def example2Lower : Fin 2 → ℤ := ![1, 1]
/-- Box upper bound `u = [2, 2]^T` in Example 2 (`\label{ex:BBBL}`, line 957). -/
def example2Upper : Fin 2 → ℤ := ![2, 2]
/-- True parameter vector `\hat{x} = [2, 2]^T` in Example 2 (`\label{ex:BBBL}`, line 957). -/
def example2Xhat : Fin 2 → ℤ := ![2, 2]
/-- `example2Matrix` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_example2Matrix : example2Matrix.BlockTriangular id := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact False.elim (lt_irrefl _ hij)
  · exact False.elim (Nat.not_lt_zero _ hij)
  · rfl
  · exact False.elim (lt_irrefl _ hij)
/-- `example2Matrix` has positive diagonal entries `r_{11} = 2 > 0` and `r_{22} = 2 > 0`. -/
theorem example2Matrix_diag_pos (i : Fin 2) : 0 < example2Matrix i i := by
  fin_cases i <;> norm_num [example2Matrix]
/-- Strict box bounds `\ell_i < u_i` in Example 2 (`1 < 2`). -/
theorem example2Lower_lt_example2Upper (i : Fin 2) : example2Lower i < example2Upper i := by
  fin_cases i <;> decide
/-- `\hat{x} = [2, 2]^T \in \mathcal{B} = [1, 2]^2` in Example 2. -/
theorem example2Xhat_mem_bilsBox : example2Xhat ∈ bilsBox example2Lower example2Upper := by
  rw [mem_bilsBox_iff]; intro i; fin_cases i <;> decide
/-- Example 2 (`\label{ex:BBBL}`, line 961): Closed-form Babai success probability
`P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x}) = \frac{1}{4}(1 + \phi_1(2))^2`. -/
theorem detBoxBabaiSuccessProb_example2_eq :
    detBoxBabaiSuccessProb example2Lower example2Upper example2Matrix 1 example2Xhat =
      (1 / 4 : ℝ) * (1 + phiSigma 1 2) ^ 2 := by
  have hx0 : example2Xhat 0 = example2Upper 0 := rfl
  have hx1 : example2Xhat 1 = example2Upper 1 := rfl
  have hc0 : babaiCoordSuccessProb example2Lower example2Upper example2Xhat 1 0
      (example2Matrix 0 0) = (1 + phiSigma 1 2) / 2 := by
    rw [babaiCoordSuccessProb_def, ite_eq_left (Or.inr hx0), example2Matrix_apply_zero_zero]
  have hc1 : babaiCoordSuccessProb example2Lower example2Upper example2Xhat 1 1
      (example2Matrix 1 1) = (1 + phiSigma 1 2) / 2 := by
    rw [babaiCoordSuccessProb_def, ite_eq_left (Or.inr hx1), example2Matrix_apply_one_one]
  rw [detBoxBabaiSuccessProb_eq_prod blockTriangular_example2Matrix
    example2Matrix_diag_pos one_pos example2Lower_lt_example2Upper example2Xhat_mem_bilsBox,
    Fin.prod_univ_two, hc0, hc1]; ring
/-- Example 2 (`\label{ex:BBBL}`, lines 964–969): Exact 3-half-plane characterization of the BILS
Voronoi region `\mathcal{S}^{\mathrm{BL}}(\hat{x})` corresponding to the three non-`\hat{x}` box
points `x = [1, 1]^T`, `x = [1, 2]^T`, and `x = [2, 1]^T`:
`\xi \in \mathcal{S}^{\mathrm{BL}}(\hat{x}) \iff \xi_2 \ge -\frac{1}{2}\xi_1 - \frac{5}{4} \land
\xi_1 \ge -1 \land \xi_2 \ge \frac{1}{2}\xi_1 - \frac{5}{4}`. -/
theorem mem_bilsVoronoiRegion_example2_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat ↔
      -1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 ∧ -1 ≤ ξ 0 ∧ 1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 := by
  rw [mem_bilsVoronoiRegion_iff]
  have h11 : (![1, 1] : Fin 2 → ℤ) ∈ bilsBox example2Lower example2Upper := by
    rw [mem_bilsBox_iff]; intro i; fin_cases i <;> decide
  have h12 : (![1, 2] : Fin 2 → ℤ) ∈ bilsBox example2Lower example2Upper := by
    rw [mem_bilsBox_iff]; intro i; fin_cases i <;> decide
  have h21 : (![2, 1] : Fin 2 → ℤ) ∈ bilsBox example2Lower example2Upper := by
    rw [mem_bilsBox_iff]; intro i; fin_cases i <;> decide
  have hineq11 : (2 * ((intVecToReal ![1, 1] - intVecToReal example2Xhat) ⬝ᵥ
        (example2Matrixᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (example2Matrix *ᵥ
        (intVecToReal ![1, 1] - intVecToReal example2Xhat))‖ ^ 2) ↔
      -1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 := by
    rw [norm_toLp_fin2_sq]; simp only [example2Matrix, example2Xhat, intVecToReal_apply, mulVec,
      dotProduct, Fin.sum_univ_two, transpose_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num; constructor <;> intro h <;> linarith
  have hineq12 : (2 * ((intVecToReal ![1, 2] - intVecToReal example2Xhat) ⬝ᵥ
        (example2Matrixᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (example2Matrix *ᵥ
        (intVecToReal ![1, 2] - intVecToReal example2Xhat))‖ ^ 2) ↔ -1 ≤ ξ 0 := by
    rw [norm_toLp_fin2_sq]; simp only [example2Matrix, example2Xhat, intVecToReal_apply, mulVec,
      dotProduct, Fin.sum_univ_two, transpose_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num; constructor <;> intro h <;> linarith
  have hineq21 : (2 * ((intVecToReal ![2, 1] - intVecToReal example2Xhat) ⬝ᵥ
        (example2Matrixᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (example2Matrix *ᵥ
        (intVecToReal ![2, 1] - intVecToReal example2Xhat))‖ ^ 2) ↔
      1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 := by
    rw [norm_toLp_fin2_sq]; simp only [example2Matrix, example2Xhat, intVecToReal_apply, mulVec,
      dotProduct, Fin.sum_univ_two, transpose_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num; constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨hineq11.mp (h ![1, 1] h11), hineq12.mp (h ![1, 2] h12), hineq21.mp (h ![2, 1] h21)⟩
  · rintro ⟨ha, hb, hc⟩ x hx; rw [mem_bilsBox_iff, Fin.forall_fin_two] at hx
    rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
    simp only [example2Lower, example2Upper, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx0_lo hx0_hi hx1_lo hx1_hi
    have hx0_cases : x 0 = 1 ∨ x 0 = 2 := by omega
    have hx1_cases : x 1 = 1 ∨ x 1 = 2 := by omega
    rcases hx0_cases with hx0 | hx0 <;> rcases hx1_cases with hx1 | hx1
    · have hx_eq : x = ![1, 1] := by ext i; fin_cases i <;> assumption
      rw [hx_eq]; exact hineq11.mpr ha
    · have hx_eq : x = ![1, 2] := by ext i; fin_cases i <;> assumption
      rw [hx_eq]; exact hineq12.mpr hb
    · have hx_eq : x = ![2, 1] := by ext i; fin_cases i <;> assumption
      rw [hx_eq]; exact hineq21.mpr hc
    · have hx_eq : x = example2Xhat := by ext i; fin_cases i <;> assumption
      rw [hx_eq, sub_self, zero_dotProduct, mulVec_zero, mul_zero]; exact sq_nonneg _
/-- Example 2 (`\label{ex:BBBL}`, lines 971–974): Two-branch union decomposition of
`\mathcal{S}^{\mathrm{BL}}(\hat{x})`:
`\mathcal{S}^{\mathrm{BL}} = \{\xi \mid \xi_2 \ge \frac{1}{2}\xi_1 - \frac{5}{4} \land \xi_1 \ge 0\}
\cup \{\xi \mid \xi_2 \ge -\frac{1}{2}\xi_1 - \frac{5}{4} \land -1 \le \xi_1 \le 0\}`. -/
theorem bilsVoronoiRegion_example2_eq_union :
    bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat =
      {ξ : Fin 2 → ℝ | 1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 ∧ 0 ≤ ξ 0} ∪
        {ξ : Fin 2 → ℝ | -1 / 2 * ξ 0 - 5 / 4 ≤ ξ 1 ∧ -1 ≤ ξ 0 ∧ ξ 0 ≤ 0} := by
  ext ξ
  rw [mem_bilsVoronoiRegion_example2_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; rcases le_total 0 (ξ 0) with hpos | hneg
    · exact Or.inl ⟨h₃, hpos⟩
    · exact Or.inr ⟨h₁, h₂, hneg⟩
  · rintro (⟨h₃, hpos⟩ | ⟨h₁, h₂, hneg⟩); · refine ⟨by linarith, by linarith, h₃⟩
    · refine ⟨h₁, h₂, by linarith⟩
/-- Example 2 (`\label{ex:BBBL}`, line 976): Gaussian integral expression for
`P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})` in Example 2. -/
theorem detBILSSuccessProb_example2_eq_integral {xBL : (Fin 2 → ℝ) → (Fin 2 → ℤ)}
    (hBL : IsBILSSolution example2Lower example2Upper example2Matrix xBL) :
    detBILSSuccessProb example2Matrix 1 xBL example2Xhat =
      (1 / (2 * Real.pi)) *
        ∫ ξ in bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat,
          Real.exp (-(ξ 0 ^ 2 + ξ 1 ^ 2) / 2) := by
  have hunit : IsUnit example2Matrix.det :=
    isUnit_det_of_blockTriangular blockTriangular_example2Matrix example2Matrix_diag_pos
  rw [detBILSSuccessProb_eq_integral hunit one_pos hBL example2Xhat_mem_bilsBox]
  have hconst : ((Real.sqrt (2 * Real.pi) * 1) ^ 2)⁻¹ = 1 / (2 * Real.pi) := by
    rw [mul_one, Real.sq_sqrt (by positivity), one_div]
  rw [hconst]; congr 1
  refine setIntegral_congr_fun
    (measurableSet_bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat)
    fun ξ _ => ?_
  rw [norm_toLp_fin2_sq]; ring_nf
/-- Example 2 (`\label{ex:BBBL}`, line 977): For `\sigma = 1`,
`R = \begin{bmatrix} 2 & -1 \\ 0 & 2 \end{bmatrix}`, `\mathcal{B} = [1, 2]^2`, and
`\hat{x} = [2, 2]^T`, the box-constrained Babai detector strictly outperforms any BILS detector
`x^{\mathrm{BL}}`: `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x}) < P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})`.
-/
theorem detBILSSuccessProb_lt_detBoxBabaiSuccessProb_example2 {xBL : (Fin 2 → ℝ) → (Fin 2 → ℤ)}
    (hBL : IsBILSSolution example2Lower example2Upper example2Matrix xBL) :
    detBILSSuccessProb example2Matrix 1 xBL example2Xhat <
      detBoxBabaiSuccessProb example2Lower example2Upper example2Matrix 1 example2Xhat := by
  have hunit : IsUnit example2Matrix.det :=
    isUnit_det_of_blockTriangular blockTriangular_example2Matrix example2Matrix_diag_pos
  rw [detBILSSuccessProb_eq_measureReal hunit one_pos hBL example2Xhat_mem_bilsBox]
  let E_BL : Set (Fin 2 → ℝ) :=
    bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat
  let E_BB : Set (Fin 2 → ℝ) := {v | -1 < v 0 ∧ -1 < v 1}
  have hBB_set : {v : Fin 2 → ℝ |
      boxBabaiDetector example2Lower example2Upper example2Matrix
        (example2Matrix *ᵥ intVecToReal example2Xhat + v) = example2Xhat} = E_BB := by
    ext v
    have h0 : boxRoundingInterval example2Lower example2Upper example2Xhat 0 = Set.Ioi (-1 / 2) :=
      boxRoundingInterval_of_eq_right (example2Lower_lt_example2Upper 0) rfl
    have h1 : boxRoundingInterval example2Lower example2Upper example2Xhat 1 = Set.Ioi (-1 / 2) :=
      boxRoundingInterval_of_eq_right (example2Lower_lt_example2Upper 1) rfl
    rw [Set.mem_ofPred_eq, boxBabaiDetector_eq_iff blockTriangular_example2Matrix
      example2Matrix_diag_pos example2Lower_lt_example2Upper example2Xhat_mem_bilsBox v,
      Fin.forall_fin_two, h0, h1, example2Matrix_apply_zero_zero, example2Matrix_apply_one_one]
    simp only [E_BB, Set.mem_Ioi, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> refine ⟨by linarith, by linarith⟩
  rw [detBoxBabaiSuccessProb_def, detDetectorSuccessProb_def, hBB_set]
  let S : Set (Fin 2 → ℝ) :=
    {v | -1 / 2 * v 0 - 5 / 4 < v 1 ∧ 1 / 2 * v 0 - 5 / 4 < v 1 ∧ v 1 < -1}
  let c₁ : Fin 2 → ℝ := ![1, -2]; let c₂ : Fin 2 → ℝ := ![3 / 2, 1 / 4]
  let c₃ : Fin 2 → ℝ := ![3 / 2, -7 / 4]
  let S₁ : Set (Fin 2 → ℝ) := (fun w => c₁ - w) ⁻¹' S
  let S₂ : Set (Fin 2 → ℝ) := (fun w => w - c₂) ⁻¹' S
  let S₃ : Set (Fin 2 → ℝ) := (fun w => c₃ - w) ⁻¹' S
  have hE_BL : MeasurableSet E_BL :=
    measurableSet_bilsVoronoiRegion example2Lower example2Upper example2Matrix example2Xhat
  have hE_BB : MeasurableSet E_BB := (measurableSet_lt measurable_const
    (measurable_pi_apply 0)).inter (measurableSet_lt measurable_const (measurable_pi_apply 1))
  have hS : MeasurableSet S := by
    have hS_eq : S = {v : Fin 2 → ℝ | -1 / 2 * v 0 - 5 / 4 < v 1} ∩
        ({v : Fin 2 → ℝ | 1 / 2 * v 0 - 5 / 4 < v 1} ∩ {v : Fin 2 → ℝ | v 1 < -1}) := by
      ext v; simp [S]
    rw [hS_eq]; exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
  have hS₁ : MeasurableSet S₁ := hS.preimage (measurable_const.sub measurable_id)
  have hS₂ : MeasurableSet S₂ := hS.preimage (measurable_id.sub measurable_const)
  have hS₃ : MeasurableSet S₃ := hS.preimage (measurable_const.sub measurable_id)
  have hnull : gaussianVecMeasure 2 1 ((E_BL \ E_BB) \ S) = 0 := by
    let H₀ : Set (Fin 2 → ℝ) := {v | (![0, 1] : Fin 2 → ℝ) ⬝ᵥ v = -1}
    let H₁ : Set (Fin 2 → ℝ) := {v | (![1, 2] : Fin 2 → ℝ) ⬝ᵥ v = -5 / 2}
    let H₂ : Set (Fin 2 → ℝ) := {v | (![-1, 2] : Fin 2 → ℝ) ⬝ᵥ v = -5 / 2}
    let H₃ : Set (Fin 2 → ℝ) := {v | (![1, 0] : Fin 2 → ℝ) ⬝ᵥ v = -1}
    have hsub : (E_BL \ E_BB) \ S ⊆ ((H₀ ∪ H₁) ∪ H₂) ∪ H₃ := by
      rintro v ⟨⟨hvBL, hnotBB⟩, hnotS⟩
      obtain ⟨ha, hb, hc⟩ := (mem_bilsVoronoiRegion_example2_iff v).mp hvBL
      rcases lt_or_eq_of_le hb with hv0_gt | hv0_eq
      · have hv1_le : v 1 ≤ -1 := not_lt.mp fun hgt => hnotBB ⟨hv0_gt, hgt⟩
        rcases lt_or_eq_of_le hv1_le with hv1_lt | hv1_eq
        · rcases lt_or_eq_of_le ha with ha_lt | ha_eq
          · rcases lt_or_eq_of_le hc with hc_lt | hc_eq
            · exact False.elim (hnotS ⟨ha_lt, hc_lt, hv1_lt⟩)
            · left; right; simp only [H₂, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two,
                Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
          · left; left; right; simp only [H₁, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
        · left; left; left; simp only [H₀, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · right; simp only [H₃, Set.mem_ofPred_eq, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hH₀ : gaussianVecMeasure 2 1 H₀ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos (fun h => one_ne_zero (congrFun h 1)) (-1)
    have hH₁ : gaussianVecMeasure 2 1 H₁ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos (fun h => one_ne_zero (congrFun h 0)) (-5 / 2)
    have hH₂ : gaussianVecMeasure 2 1 H₂ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos
        (fun h => by have := congrFun h 1; norm_num at this) (-5 / 2)
    have hH₃ : gaussianVecMeasure 2 1 H₃ = 0 :=
      gaussianVecMeasure_hyperplane_eq_zero one_pos (fun h => one_ne_zero (congrFun h 0)) (-1)
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null hH₀ hH₁) hH₂) hH₃)
  refine gaussianVecMeasure_real_lt_of_three_maps hE_BL hE_BB hS hS₁ hS₂ hS₃ hnull
    (a := ![2, -1 / 2]) (b := ![3, -1 / 4]) (fun i => by fin_cases i <;> norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro w ⟨hwa, hwc, hw1⟩
    simp only [c₁, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hwa hwc hw1
    refine ⟨⟨by linarith, by linarith⟩, fun hBLw => ?_⟩
    have := (mem_bilsVoronoiRegion_example2_iff w).mp hBLw; linarith
  · rintro w ⟨hwa, hwc, hw1⟩
    simp only [c₂, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hwa hwc hw1
    refine ⟨⟨by linarith, by linarith⟩, fun hBLw => ?_⟩
    have := (mem_bilsVoronoiRegion_example2_iff w).mp hBLw; linarith
  · rintro w ⟨hwa, hwc, hw1⟩
    simp only [c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hwa hwc hw1
    refine ⟨⟨by linarith, by linarith⟩, fun hBLw => ?_⟩
    have := (mem_bilsVoronoiRegion_example2_iff w).mp hBLw; linarith
  · intro w hw; have hw0 := hw 0 trivial; have hw1 := hw 1 trivial
    simp only [Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at hw0 hw1
    refine ⟨⟨by linarith, by linarith⟩, fun hBLw => ?_⟩
    have := (mem_bilsVoronoiRegion_example2_iff w).mp hBLw; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ ⟨hwa', hwc', hw1'⟩
    simp only [c₁, c₂, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ ⟨hwa', hwc', hw1'⟩
    simp only [c₁, c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₁, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ ⟨hwa', hwc', hw1'⟩
    simp only [c₂, c₃, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at *; linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₂, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [Set.disjoint_left]; rintro w ⟨hwa, hwc, hw1⟩ hwR; have hw1' := hwR 1 trivial
    simp only [c₃, Pi.sub_apply, Set.mem_Ioc, Matrix.cons_val_zero, Matrix.cons_val_one] at *
    linarith
  · rw [lintegral_indicator_preimage_sub_left S c₁ stdGaussKernel2D,
      lintegral_indicator_preimage_add S c₂ stdGaussKernel2D,
      lintegral_indicator_preimage_sub_left S c₃ stdGaussKernel2D]
    have hm1 : Measurable (S.indicator fun v => stdGaussKernel2D (c₁ - v)) :=
      (measurable_stdGaussKernel2D.comp (measurable_const.sub measurable_id)).indicator hS
    have hm2 : Measurable (S.indicator fun v => stdGaussKernel2D (v + c₂)) :=
      (measurable_stdGaussKernel2D.comp (measurable_id.add measurable_const)).indicator hS
    rw [← lintegral_add_left hm1,
      ← lintegral_add_left (f := fun v => S.indicator (fun u => stdGaussKernel2D (c₁ - u)) v +
        S.indicator (fun u => stdGaussKernel2D (u + c₂)) v) (hm1.add hm2)]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, Set.indicator_of_mem hv,
        Set.indicator_of_mem hv]
      rcases hv with ⟨hva, hvc, hv1⟩
      simp only [stdGaussKernel2D, ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_toLp_fin2_sq v, norm_toLp_fin2_sq (c₁ - v), norm_toLp_fin2_sq (v + c₂),
        norm_toLp_fin2_sq (c₃ - v)]
      simp only [c₁, c₂, c₃, Pi.sub_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine exp_neg_half_le_sum_three (by linarith) (by linarith) (by linarith) ?_
      nlinarith [sq_nonneg (64 * v 0 + 24), sq_nonneg (v 0), sq_nonneg (-1 - v 1)]
    · simp [Set.indicator_of_notMem hv]

end Papers.arxiv_2108_00492
