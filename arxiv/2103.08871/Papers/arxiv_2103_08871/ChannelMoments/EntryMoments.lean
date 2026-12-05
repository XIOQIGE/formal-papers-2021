module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.NormalizedEntries
public import Papers.arxiv_2103_08871.SystemModel.Channel

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2103_08871.ChannelMoments.QuadraticForms

/-!
# Entrywise Second- and Fourth-Order Rician Cascaded Channel Moments

This module formalizes entrywise integrability and exact second- and fourth-order expectations
of the Rician cascaded channel matrix $\mathbf{F} = (\mathbf{H}^H \mathbf{\Phi} \mathbf{G})^H
\in \mathbb{C}^{M \times K}$ under independent standard proper complex Gaussian small-scale
scattering (`arXiv:2103.08871v2`, Section III, Eqs. (21)–(22)). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_08871.integrable_norm_sq_cascadedChannelF_entry` and
  `Papers.arxiv_2103_08871.expectation_norm_sq_cascadedChannelF_entry` — integrability and
  exact second-order entry expectation $\mathbb{E}[|\mathbf{F}_{mk}|^2]$.
* `Papers.arxiv_2103_08871.expectation_norm_sq_cascadedUserVecF` and
  `Papers.arxiv_2103_08871.expectation_norm_sq_cascadedChannelF_entry_eq_div` — exact user
  vector norm expectation $\mathbb{E}[\|\mathbf{f}_k\|^2]$ and Eq. (21)'s identity
  $\mathbb{E}[|\mathbf{F}_{mk}|^2] = \frac{1}{M}\mathbb{E}[\|\mathbf{f}_k\|^2]$.
* `Papers.arxiv_2103_08871.integrable_norm_pow_four_cascadedChannelF_entry` and
  `Papers.arxiv_2103_08871.expectation_norm_pow_four_cascadedChannelF_entry` — integrability and
  exact fourth-order entry expectation $\mathbb{E}[|\mathbf{F}_{mk}|^4]$ (Eq. (22)).
* `Papers.arxiv_2103_08871.integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry` and
  `Papers.arxiv_2103_08871.expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry` —
  integrability and exact cross-user squared-modulus expectation
  $\mathbb{E}[|\mathbf{F}_{mk}|^2 |\mathbf{F}_{mi}|^2]$ for $i \neq k$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

/-! ### Second- and Fourth-Order Entrywise Cascaded Channel Moments -/

/-- Integrability of the squared modulus `‖F_{mk}‖ ^ 2` of each Rician cascaded channel entry
under arbitrary proper complex Gaussian scattering laws. -/
theorem integrable_norm_sq_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k : Fin K) (m : Fin M) :
    Integrable (fun ω ↦
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2) P :=
  (memLp_two_norm_sq_cascadedChannelF_entry
    ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde hG hh m k).integrable (by norm_num)

/-- Exact second-order entry expectation `𝔼[‖F_{mk}‖ ^ 2]` of the Rician cascaded channel:
`𝔼[‖F_{mk}‖ ^ 2] = δ_k (K_G K_k ‖ψ_k(Φ)‖ ^ 2 + N (K_G + K_k + 1))`. -/
theorem expectation_norm_sq_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) (m : Fin M) :
    ∫ ω,
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 ∂P =
      deltaFactor ε (β k) K_G (K_u k) *
        (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          N * (K_G + K_u k + 1)) := by
  have hscale :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2) =
      fun gh ↦ deltaFactor ε (β k) K_G (K_u k) *
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2 := by
    ext gh
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs,
      normScaleFactor_sq hε (hβ k) hKG (hKu k)]
  have hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2)
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
    rw [hscale]
    exact (memLp_two_norm_sq_normCascadedEntry_prod
      spacingRatio φ_r φ_t φ_u θ K_G K_u k m).aestronglyMeasurable.const_mul _
  rw [expectation_F_eq_prod ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    hG hh hindGH hindh hKG hKu
    (Φ := fun F : Fin M → Fin K → ℂ ↦ ‖F m k‖ ^ 2) hΦ,
    hscale, integral_const_mul,
    integral_norm_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu k m]

private lemma sum_norm_sq_cascadedUserVecF_eq
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) :
    (∑ m : Fin M,
      ‖cascadedUserVecF
        (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ h k n) n k)
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m‖ ^ 2) =
      ∑ m : Fin M,
        ‖cascadedChannelF
          (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ h k n))
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← cascadedChannelF_col_eq_cascadedUserVecF]

/-- Exact second-order user channel vector norm expectation `𝔼[‖f_k‖ ^ 2]`:
`𝔼[‖f_k‖ ^ 2] = M * δ_k (K_G K_k ‖ψ_k(Φ)‖ ^ 2 + N (K_G + K_k + 1))`. -/
theorem expectation_norm_sq_cascadedUserVecF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) :
    ∫ ω,
      ∑ m : Fin M,
        ‖cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m‖ ^ 2 ∂P =
      M * (deltaFactor ε (β k) K_G (K_u k) *
        (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          N * (K_G + K_u k + 1))) := by
  simp_rw [sum_norm_sq_cascadedUserVecF_eq]
  rw [integral_finsetSum Finset.univ fun m _ ↦
    integrable_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m]
  simp_rw [expectation_norm_sq_cascadedChannelF_entry
    ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Entrywise second-order expectation of the Rician cascaded channel as the `1 / M` average of
the user channel vector squared norm expectation:
`𝔼[‖F_{mk}‖ ^ 2] = (1 / M) * 𝔼[‖f_k‖ ^ 2]`. -/
theorem expectation_norm_sq_cascadedChannelF_entry_eq_div
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (hM : 0 < M) (k : Fin K) (m : Fin M) :
    ∫ ω,
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 ∂P =
      (1 / (M : ℝ)) *
        ∫ ω,
          ∑ m' : Fin M,
            ‖cascadedUserVecF
              (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
                (Matrix.of fun n k ↦ htilde ω k n) n k)
              (risPhaseMatrix θ)
              (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t)
                (Gtilde ω)) m'‖ ^ 2 ∂P := by
  rw [expectation_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k m,
    expectation_norm_sq_cascadedUserVecF
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

/-- Integrability of the fourth power `‖F_{mk}‖ ^ 4` of each Rician cascaded channel entry
under arbitrary proper complex Gaussian scattering laws. -/
theorem integrable_norm_pow_four_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k : Fin K) (m : Fin M) :
    Integrable (fun ω ↦
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 4) P :=
  (memLp_four_cascadedChannelF_entry
    ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh m k).integrable_norm_pow (by norm_num)

/-- Exact fourth-order entry expectation `𝔼[‖F_{mk}‖ ^ 4]` of the Rician cascaded channel
(Eq. (22)). -/
theorem expectation_norm_pow_four_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) (m : Fin M) :
    ∫ ω,
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 4 ∂P =
      deltaFactor ε (β k) K_G (K_u k) ^ 2 *
        ((K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2) ^ 2 +
          4 * K_G * K_u k * N * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 *
            (K_G + K_u k + 1) +
          8 * K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
          2 * N * (2 * K_G + 2 * K_u k + 1)) := by
  have hscale :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 4) =
      fun gh ↦ deltaFactor ε (β k) K_G (K_u k) ^ 2 *
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 4 := by
    ext gh
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow,
      show |normScaleFactor ε (β k) K_G (K_u k)| ^ 4 =
        (|normScaleFactor ε (β k) K_G (K_u k)| ^ 2) ^ 2 by ring,
      sq_abs, normScaleFactor_sq hε (hβ k) hKG (hKu k)]
  have hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
          star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 4)
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
    rw [hscale]
    exact ((memLp_four_normCascadedEntry_prod
      spacingRatio φ_r φ_t φ_u θ K_G K_u k m).integrable_norm_pow
      (by norm_num)).aestronglyMeasurable.const_mul _
  rw [expectation_F_eq_prod ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    hG hh hindGH hindh hKG hKu
    (Φ := fun F : Fin M → Fin K → ℂ ↦ ‖F m k‖ ^ 4) hΦ,
    hscale, integral_const_mul,
    integral_norm_pow_four_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu k m]

/-- Integrability of the cross-user squared-modulus product `‖F_{mk}‖ ^ 2 * ‖F_{mi}‖ ^ 2`
under arbitrary proper complex Gaussian scattering laws. -/
theorem integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k i : Fin K) (m : Fin M) :
    Integrable (fun ω ↦
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 *
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2) P :=
  (memLp_two_norm_sq_cascadedChannelF_entry
    ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde hG hh m k).integrable_mul
    (memLp_two_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde hG hh m i)

/-- Exact cross-user fourth-order entry expectation `𝔼[‖F_{mk}‖ ^ 2 * ‖F_{mi}‖ ^ 2]` for
distinct users `i ≠ k`, accounting for the shared BS-to-RIS channel `G`. -/
theorem expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    {i k : Fin K} (hik : i ≠ k) (m : Fin M) :
    ∫ ω,
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 *
      ‖cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2 ∂P =
      deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
        ((K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
            N * (K_G + K_u k + 1)) *
          (K_G * K_u i * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ‖ ^ 2 +
            N * (K_G + K_u i + 1)) +
        2 * K_G * K_u k * K_u i *
          (effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ *
            star (effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ) *
            (star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ
              losUserVec N spacingRatio (φ_u i))).re +
        2 * K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
        2 * K_G * K_u i * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ‖ ^ 2 +
        2 * K_G * N +
        K_u k * K_u i *
          ‖star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ
            losUserVec N spacingRatio (φ_u i)‖ ^ 2 +
        N * (K_u k + K_u i + 1)) := by
  have hint_prod :
      Integrable (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2 *
          ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m‖ ^ 2)
        ((stdMatMeasure N M).prod (stdUsersMeasure N K)) :=
    (memLp_two_norm_sq_normCascadedEntry_prod
      spacingRatio φ_r φ_t φ_u θ K_G K_u k m).integrable_mul
      (memLp_two_norm_sq_normCascadedEntry_prod
        spacingRatio φ_r φ_t φ_u θ K_G K_u i m)
  have hscale :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2 *
          ‖(normScaleFactor ε (β i) K_G (K_u i) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m)‖ ^ 2) =
      fun gh ↦ (deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i)) *
        (‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2 *
          ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m‖ ^ 2) := by
    ext gh
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_star, norm_star,
      mul_pow, mul_pow, sq_abs, sq_abs,
      normScaleFactor_sq hε (hβ k) hKG (hKu k), normScaleFactor_sq hε (hβ i) hKG (hKu i)]
    ring
  have hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2 *
          ‖(normScaleFactor ε (β i) K_G (K_u i) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m)‖ ^ 2)
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
    rw [hscale]; exact hint_prod.aestronglyMeasurable.const_mul _
  rw [expectation_F_eq_prod ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    hG hh hindGH hindh hKG hKu
    (Φ := fun F : Fin M → Fin K → ℂ ↦ ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2) hΦ,
    hscale, integral_const_mul,
    integral_norm_sq_mul_norm_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu hik m]

end Papers.arxiv_2103_08871
