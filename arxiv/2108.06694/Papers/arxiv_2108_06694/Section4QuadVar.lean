module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2108_06694.HeatMartingale
public import Papers.arxiv_2108_06694.ParabolicLiouville
public import Papers.arxiv_2108_06694.QuadVarBound

import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Quadratic-Variation Characterization of Time-Dependent Brownian Martingales (Section 4)

This module completes Section 4 of M. Mania and R. Tevzadze, *"Martingale Transformations of
Brownian Motion with Application to Functional Equations"* (`arXiv:2108.06694v1`), synthesizing the
backward-heat polynomial martingale construction (`HeatMartingale`), the predictable
quadratic-variation smoothing and spatial-gradient bound (`QuadVarBound`), and the parabolic
Liouville theorem (`ParabolicLiouville`):

1. **Parabolic quadratic-variation characterization of space-time Brownian martingales**:
   * `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE`:
     for a Brownian motion `W` on `(Ω, ℱ, P)`, `1 ≤ n`, and `f : ℝ≥0 → ℝ → ℝ` with continuous
     spatial slices, `f(t, W_t) - E[f(t, W_t)]` is an integrable `(ℱ, P)`-martingale admitting a
     predictable quadratic variation `A` such that
     `t ↦ A_t - C ∫_0^t (1 + s + W_s^2)^{n-1} ds` is `P`-a.s. antitone for some `C > 0` if and
     only if `f(t, x) = P(t, x) + c(t)` on `(0, ∞) × ℝ` for some backward heat polynomial `P` of
     degree at most `n` and deterministic function `c(t)`.
   * `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal`:
     jointly continuous extension onto `[0, ∞) × ℝ` with `c(t) = f(t, 0) - P(t, 0)`.
   * `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_exists_sum_scaledHermite`:
     Hermite-polynomial series form `f(t, x) = ∑_{k=0}^n C_k H_k(t, x) + c(t)`.
2. **Degree-`2` quadratic specialization**:
   * `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic` and
     `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic_on_nnreal`:
     the `n = 2` case characterizing `f(t, x) = a x^2 + b x + c(t)`.
3. **Measurable `a.e.` version without continuity**:
   * `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_ae_eq_isHeatPolynomialOfDegreeLE` and
     `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_ae_eq_quadratic`.
4. **Intended-domain witness on standard Wiener space**:
   * `Papers.«arxiv-2108.06694».exists_gluedWiener_degree_three_heatPoly_quadVar_witness`
     realizes `f(t, x) = x^3 - 3 t x + sin t` on `(gluedWienerNaturalFiltration,
     gluedWienerProcess, stdWienerInfinitePi)`.

## Main declarations

* `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal`,
  `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_exists_sum_scaledHermite`.
* `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic`,
  `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic_on_nnreal`.
* `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_ae_eq_isHeatPolynomialOfDegreeLE`,
  `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_ae_eq_quadratic`.
* `Papers.«arxiv-2108.06694».exists_gluedWiener_degree_three_heatPoly_quadVar_witness`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 4:
  * Theorem 5 (Eq. (45)):
    `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE`,
    `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal`.
  * Corollary 2 (Eq. (47)):
    `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic`,
    `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_quadratic_on_nnreal`.
  * Remark 2:
    `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_ae_eq_isHeatPolynomialOfDegreeLE`,
    `Papers.«arxiv-2108.06694».quadVar_bound_linear_martingale_iff_ae_eq_quadratic`.
  * Remark 4:
    `Papers.«arxiv-2108.06694».quadVar_bound_martingale_iff_exists_sum_scaledHermite`.

## Formalization notes

See `HeatPolynomial.lean` for the Remark 4 degree-`≤ n` convention.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma integrable_comp_eval_zero_of_preBrownian (hW : IsPreBrownianReal W P)
    (g : ℝ → ℝ) : Integrable (fun ω ↦ g (W 0 ω)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (integrable_const (g 0)).congr ?_
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

private lemma integral_comp_eval_zero_of_preBrownian (hW : IsPreBrownianReal W P)
    (g : ℝ → ℝ) : ∫ ω, g (W 0 ω) ∂P = g 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae : (fun ω ↦ g (W 0 ω)) =ᵐ[P] fun _ ↦ g 0 := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, integral_const]
  simp

private lemma tendsto_at_zero_of_continuous_uncurry {g₁ g₂ : ℝ≥0 → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hpos : ∀ t : ℝ≥0, 0 < t → g₁ t = g₂ t) : g₁ 0 = g₂ 0 := by
  have hlim₁ : Tendsto g₁ (𝓝[>] (0 : ℝ≥0)) (𝓝 (g₁ 0)) := hg₁.continuousWithinAt
  have hlim₂ : Tendsto g₂ (𝓝[>] (0 : ℝ≥0)) (𝓝 (g₂ 0)) := hg₂.continuousWithinAt
  have hev : g₁ =ᶠ[𝓝[>] (0 : ℝ≥0)] g₂ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpos t ht
  exact tendsto_nhds_unique (hlim₁.congr' hev) hlim₂

private lemma martingale_and_quadVar_of_ae_eq_heatPoly_add_drift
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ → ℝ} (hf_meas : ∀ t : ℝ≥0, Measurable (f t))
    {P_poly : ℝ → ℝ → ℝ} (hP : IsHeatPolynomialOfDegreeLE n P_poly)
    {c : ℝ≥0 → ℝ}
    (hae_vol : ∀ t : ℝ≥0, 0 < t →
      (fun x : ℝ ↦ f t x) =ᵐ[volume] fun x : ℝ ↦ P_poly (t : ℝ) x + c t) :
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hP_int, hM_P, A, hA_sp, -, hqv_P, C, hC, hanti, -⟩ :=
    exists_isPredictableQuadVar_of_isHeatPolynomialOfDegreeLE hW hWF hn hP
  have hae_comp : ∀ t : ℝ≥0, 0 < t →
      (fun ω ↦ f t (W t ω)) =ᵐ[P] fun ω ↦ P_poly (t : ℝ) (W t ω) + c t := fun t ht ↦
    ae_eq_comp_eval_of_ae_eq_volume hW.toIsPreBrownianReal ht (hae_vol t ht)
  have hf_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P := fun t ↦ by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact integrable_comp_eval_zero_of_preBrownian hW.toIsPreBrownianReal (f 0)
    · exact ((hP_int t).add (integrable_const (c t))).congr (hae_comp t ht).symm
  have hM_ae : ∀ t : ℝ≥0,
      (fun ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) =ᵐ[P]
        fun ω ↦ P_poly (t : ℝ) (W t ω) - ∫ ω', P_poly (t : ℝ) (W t ω') ∂P := fun t ↦ by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · have hf0 : (fun ω ↦ f 0 (W 0 ω) - ∫ ω', f 0 (W 0 ω') ∂P) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero_of_preBrownian hW.toIsPreBrownianReal (f 0)]
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      have hP0 : (fun ω ↦ P_poly 0 (W 0 ω) - ∫ ω', P_poly 0 (W 0 ω') ∂P) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        rw [integral_comp_eval_zero_of_preBrownian hW.toIsPreBrownianReal (P_poly 0)]
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        simp [hω]
      exact hf0.trans hP0.symm
    · have hmean_eq : ∫ ω', f t (W t ω') ∂P = (∫ ω', P_poly (t : ℝ) (W t ω') ∂P) + c t := by
        rw [integral_congr_ae (hae_comp t ht), integral_add (hP_int t) (integrable_const (c t)),
          integral_const]
        simp
      rw [hmean_eq]
      filter_upwards [hae_comp t ht] with ω hω
      rw [hω]
      ring
  have hM_sa : StronglyAdapted ℱ (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) := fun t ↦
    (((hf_meas t).comp (hWF.adapted t)).sub_const _).stronglyMeasurable
  have hM_f : Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P :=
    hM_P.congr hM_sa fun t ↦ (hM_ae t).symm
  have hqv_f : IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A :=
    hqv_P.congr hA_sp.stronglyAdapted hqv_P.ae_continuous_and_monotone
      (fun t ↦ (hM_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
      (fun t ↦ (hM_sa t).pow 2)
  exact ⟨hf_int, hM_f, A, hqv_f, C, hC, hanti⟩

end Helpers

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Quadratic-variation characterization of time-dependent Brownian martingales (positive-time
representation)**: for a Brownian motion `W` on `(Ω, ℱ, P)`, `1 ≤ n`, and `f : ℝ≥0 → ℝ → ℝ` with
continuous spatial slices `f t`, `f(t, W_t)` is integrable and `f(t, W_t) - E[f(t, W_t)]` is an
`(ℱ, P)`-martingale admitting a predictable quadratic variation `A` such that
`t ↦ A_t - C ∫_0^t (1 + s + W_s^2)^{n-1} ds` is `P`-almost surely antitone for some `C > 0` if and
only if there exist a backward heat polynomial `P_poly` of degree at most `n` and a deterministic
function `c : ℝ≥0 → ℝ` such that `f t x = P_poly t x + c t` for all `0 < t` and `x : ℝ`. -/
theorem quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ → ℝ} (hf_cont : ∀ t : ℝ≥0, Continuous (f t)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) ↔
    ∃ (P_poly : ℝ → ℝ → ℝ) (c : ℝ≥0 → ℝ),
      IsHeatPolynomialOfDegreeLE n P_poly ∧
      ∀ (t : ℝ≥0), 0 < t → ∀ x : ℝ, f t x = P_poly (t : ℝ) x + c t := by
  constructor
  · rintro ⟨_, hM, A, hqv, C, hC, hanti⟩
    obtain ⟨_, u, hu_eq, hu_smooth, hu_time, hu_pde, hu_semi, hu_bd⟩ :=
      exists_smooth_backwardHeat_and_sq_deriv_le_of_continuous hW hWF (n - 1)
        (fun t _ ↦ hf_cont t) hM hqv hC.le hanti
    obtain ⟨P_poly, hP_deg, hu_poly⟩ :=
      exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le (n - 1)
        hu_smooth hu_time hu_pde hu_semi hu_bd
    rw [Nat.sub_add_cancel hn] at hP_deg
    refine ⟨P_poly, fun t : ℝ≥0 ↦ ∫ ω', f t (W t ω') ∂P, hP_deg, fun t ht x ↦ ?_⟩
    have h1 := hu_eq t ht x
    have h2 := hu_poly (t : ℝ) (NNReal.coe_pos.mpr ht) x
    linarith
  · rintro ⟨P_poly, c, hP, hfeq⟩
    exact martingale_and_quadVar_of_ae_eq_heatPoly_add_drift hW hWF hn
      (fun t ↦ (hf_cont t).measurable) hP fun t ht ↦ Eventually.of_forall (hfeq t ht)

/-- **Jointly continuous `[0, ∞) × ℝ` version of
`quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE`**: when `f : ℝ≥0 → ℝ → ℝ` is jointly
continuous on `ℝ≥0 × ℝ`, the decomposition `f t x = P_poly t x + (f t 0 - P_poly t 0)` extends by
continuity to `t = 0` and holds for all `(t, x) : ℝ≥0 × ℝ`. -/
theorem quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) ↔
    ∃ P_poly : ℝ → ℝ → ℝ,
      IsHeatPolynomialOfDegreeLE n P_poly ∧
      ∀ (t : ℝ≥0) (x : ℝ), f t x = P_poly (t : ℝ) x + (f t 0 - P_poly (t : ℝ) 0) := by
  have hf_slice : ∀ t : ℝ≥0, Continuous (f t) := fun t ↦
    hf.comp (continuous_const.prodMk continuous_id)
  rw [quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE hW hWF hn hf_slice]
  constructor
  · rintro ⟨P_poly, c, hP, hfeq⟩
    have hc_eq : ∀ t : ℝ≥0, 0 < t → c t = f t 0 - P_poly (t : ℝ) 0 := fun t ht ↦ by
      have h0 := hfeq t ht 0
      linarith
    have hP_cont : ∀ y : ℝ, Continuous (fun t : ℝ≥0 ↦ P_poly (t : ℝ) y) := fun y ↦ by
      obtain ⟨coeff, hcoeff⟩ :=
        (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n P_poly).mp hP
      have heq : (fun t : ℝ≥0 ↦ P_poly (t : ℝ) y) =
          fun t : ℝ≥0 ↦ ∑ k : Fin (n + 1), coeff k * scaledHermite k (t : ℝ) y :=
        funext fun t ↦ hcoeff (t : ℝ) y
      rw [heq]
      have hterm : ∀ k : Fin (n + 1),
          Continuous (fun t : ℝ≥0 ↦ coeff k * scaledHermite k (t : ℝ) y) := fun k ↦
        continuous_const.mul ((contDiff_scaledHermite k).continuous.comp
          (NNReal.continuous_coe.prodMk continuous_const))
      fun_prop
    have hf_time : ∀ y : ℝ, Continuous (fun t : ℝ≥0 ↦ f t y) := fun y ↦
      hf.comp (continuous_id.prodMk continuous_const)
    refine ⟨P_poly, hP, fun t x ↦ ?_⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact tendsto_at_zero_of_continuous_uncurry (hf_time x)
        ((hP_cont x).add ((hf_time 0).sub (hP_cont 0)))
        fun s hs ↦ by
          change f s x = P_poly (s : ℝ) x + (f s 0 - P_poly (s : ℝ) 0)
          rw [hfeq s hs x, hc_eq s hs]
    · rw [hfeq t ht x, hc_eq t ht]
  · rintro ⟨P_poly, hP, hfeq⟩
    exact ⟨P_poly, fun t ↦ f t 0 - P_poly (t : ℝ) 0, hP, fun t _ x ↦ hfeq t x⟩

/-- **Hermite-series form of the parabolic quadratic-variation characterization**: under the
hypotheses of `quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE`, the condition is
equivalent to $f(t, x) = \sum_{k=0}^n C_k \mathcal{H}_k(t, x) + c(t)$ for constants
`C_coeff : Fin (n + 1) → ℝ` and a deterministic function `c : ℝ≥0 → ℝ`. -/
theorem quadVar_bound_martingale_iff_exists_sum_scaledHermite
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ → ℝ} (hf_cont : ∀ t : ℝ≥0, Continuous (f t)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) ↔
    ∃ (C_coeff : Fin (n + 1) → ℝ) (c : ℝ≥0 → ℝ),
      ∀ (t : ℝ≥0), 0 < t → ∀ x : ℝ,
        f t x = (∑ k : Fin (n + 1), C_coeff k * scaledHermite k (t : ℝ) x) + c t := by
  rw [quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE hW hWF hn hf_cont]
  constructor
  · rintro ⟨P_poly, c, hP, hfeq⟩
    obtain ⟨C_coeff, hC⟩ := (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n P_poly).mp hP
    exact ⟨C_coeff, c, fun t ht x ↦ by rw [hfeq t ht x, hC (t : ℝ) x]⟩
  · rintro ⟨C_coeff, c, hfeq⟩
    let P_poly : ℝ → ℝ → ℝ := fun t x ↦ ∑ k : Fin (n + 1), C_coeff k * scaledHermite k t x
    have hP : IsHeatPolynomialOfDegreeLE n P_poly :=
      (isHeatPolynomialOfDegreeLE_iff_exists_sum_scaledHermite n P_poly).mpr
        ⟨C_coeff, fun _ _ ↦ rfl⟩
    exact ⟨P_poly, c, hP, fun t ht x ↦ hfeq t ht x⟩

/-- **Degree-`2` quadratic-variation characterization (positive-time form)**: when
`t ↦ A_t - C ∫_0^t (1 + s + W_s^2) ds` is `P`-almost surely antitone, `f(t, x) = a x^2 + b x + c(t)`
on `(0, ∞) × ℝ` for constants `a, b : ℝ` and a deterministic function `c : ℝ≥0 → ℝ`. -/
theorem quadVar_bound_linear_martingale_iff_quadratic
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf_cont : ∀ t : ℝ≥0, Continuous (f t)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ∂nnvolume)) ↔
    ∃ (a b : ℝ) (c : ℝ≥0 → ℝ),
      ∀ (t : ℝ≥0), 0 < t → ∀ x : ℝ, f t x = a * x ^ 2 + b * x + c t := by
  have hmain :=
    quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE hW hWF (by norm_num : 1 ≤ 2) hf_cont
  simp only [Nat.reduceSubDiff, pow_one] at hmain
  rw [hmain]
  constructor
  · rintro ⟨P_poly, c, hP, hfeq⟩
    obtain ⟨a, b, c₀, hP2⟩ := (isHeatPolynomialOfDegreeLE_two_iff P_poly).mp hP
    refine ⟨a, b, fun t ↦ c t + c₀ - a * (t : ℝ), fun t ht x ↦ ?_⟩
    rw [hfeq t ht x, hP2 (t : ℝ) x]
    ring
  · rintro ⟨a, b, c, hfeq⟩
    let P_poly : ℝ → ℝ → ℝ := fun t x ↦ a * (x ^ 2 - t) + b * x
    have hP : IsHeatPolynomialOfDegreeLE 2 P_poly :=
      (isHeatPolynomialOfDegreeLE_two_iff P_poly).mpr ⟨a, b, 0, fun t x ↦ by dsimp [P_poly]; ring⟩
    refine ⟨P_poly, fun t ↦ c t + a * (t : ℝ), hP, fun t ht x ↦ ?_⟩
    rw [hfeq t ht x]
    dsimp [P_poly]
    ring

/-- **Jointly continuous `[0, ∞) × ℝ` version of
`quadVar_bound_linear_martingale_iff_quadratic`**: when `f : ℝ≥0 → ℝ → ℝ` is jointly continuous,
`f t x = a * x ^ 2 + b * x + f t 0` for all `t : ℝ≥0` and `x : ℝ`. -/
theorem quadVar_bound_linear_martingale_iff_quadratic_on_nnreal
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ∂nnvolume)) ↔
    ∃ a b : ℝ, ∀ (t : ℝ≥0) (x : ℝ), f t x = a * x ^ 2 + b * x + f t 0 := by
  have hmain :=
    quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal hW hWF (by norm_num : 1 ≤ 2)
    hf
  simp only [Nat.reduceSubDiff, pow_one] at hmain
  rw [hmain]
  constructor
  · rintro ⟨P_poly, hP, hfeq⟩
    obtain ⟨a, b, c₀, hP2⟩ := (isHeatPolynomialOfDegreeLE_two_iff P_poly).mp hP
    refine ⟨a, b, fun t x ↦ ?_⟩
    rw [hfeq t x, hP2 (t : ℝ) x, hP2 (t : ℝ) 0]
    ring
  · rintro ⟨a, b, hfeq⟩
    let P_poly : ℝ → ℝ → ℝ := fun t x ↦ a * (x ^ 2 - t) + b * x
    have hP : IsHeatPolynomialOfDegreeLE 2 P_poly :=
      (isHeatPolynomialOfDegreeLE_two_iff P_poly).mpr ⟨a, b, 0, fun t x ↦ by dsimp [P_poly]; ring⟩
    refine ⟨P_poly, hP, fun t x ↦ ?_⟩
    rw [hfeq t x]
    dsimp [P_poly]
    ring

/-- **Measurable (`a.e.`) version of the parabolic quadratic-variation characterization**: when
`f : ℝ≥0 → ℝ → ℝ` has Borel-measurable slices `f t` without continuity, the quadratic-variation
martingale condition holds if and only if for every `t > 0`, `f t` agrees Lebesgue almost
everywhere on `ℝ` with `x ↦ P_poly t x + c t` for a backward heat polynomial `P_poly` of degree at
most `n` and deterministic `c : ℝ≥0 → ℝ`. -/
theorem quadVar_bound_martingale_iff_ae_eq_isHeatPolynomialOfDegreeLE
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ → ℝ} (hf_meas : ∀ t : ℝ≥0, Measurable (f t)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ^ (n - 1) ∂nnvolume)) ↔
    ∃ (P_poly : ℝ → ℝ → ℝ) (c : ℝ≥0 → ℝ),
      IsHeatPolynomialOfDegreeLE n P_poly ∧
      ∀ (t : ℝ≥0), 0 < t →
        (fun x : ℝ ↦ f t x) =ᵐ[volume] fun x : ℝ ↦ P_poly (t : ℝ) x + c t := by
  constructor
  · rintro ⟨_, hM, A, hqv, C, hC, hanti⟩
    obtain ⟨_, u, hu_ae, hu_smooth, hu_time, hu_pde, hu_semi, hu_bd⟩ :=
      exists_smooth_backwardHeat_and_sq_deriv_le_of_isPredictableQuadVar hW hWF (n - 1)
        (fun t _ ↦ hf_meas t) hM hqv hC.le hanti
    obtain ⟨P_poly, hP_deg, hu_poly⟩ :=
      exists_isHeatPolynomialOfDegreeLE_of_backwardHeat_of_sq_deriv_le (n - 1)
        hu_smooth hu_time hu_pde hu_semi hu_bd
    rw [Nat.sub_add_cancel hn] at hP_deg
    refine ⟨P_poly, fun t : ℝ≥0 ↦ ∫ ω', f t (W t ω') ∂P, hP_deg, fun t ht ↦ ?_⟩
    filter_upwards [hu_ae t ht] with x hx
    have h2 := hu_poly (t : ℝ) (NNReal.coe_pos.mpr ht) x
    linarith
  · rintro ⟨P_poly, c, hP, hae⟩
    exact martingale_and_quadVar_of_ae_eq_heatPoly_add_drift hW hWF hn hf_meas hP hae

/-- **Measurable (`a.e.`) degree-`2` quadratic-variation characterization**: for Borel-measurable
slices `f t` without continuity, `t ↦ A_t - C ∫_0^t (1 + s + W_s^2) ds` is `P`-a.s. antitone if
and only if `f t =ᵐ[volume] fun x ↦ a * x ^ 2 + b * x + c t` for all `0 < t`. -/
theorem quadVar_bound_linear_martingale_iff_ae_eq_quadratic
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ≥0 → ℝ → ℝ} (hf_meas : ∀ t : ℝ≥0, Measurable (f t)) :
    ((∀ t : ℝ≥0, Integrable (fun ω ↦ f t (W t ω)) P) ∧
      Martingale (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) ℱ P ∧
      ∃ A : ℝ≥0 → Ω → ℝ,
        IsPredictableQuadVar ℱ P (fun t ω ↦ f t (W t ω) - ∫ ω', f t (W t ω') ∂P) A ∧
        ∃ C > 0, ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + W s ω ^ 2) ∂nnvolume)) ↔
    ∃ (a b : ℝ) (c : ℝ≥0 → ℝ),
      ∀ (t : ℝ≥0), 0 < t →
        (fun x : ℝ ↦ f t x) =ᵐ[volume] fun x : ℝ ↦ a * x ^ 2 + b * x + c t := by
  have hmain :=
    quadVar_bound_martingale_iff_ae_eq_isHeatPolynomialOfDegreeLE hW hWF
      (by norm_num : 1 ≤ 2) hf_meas
  simp only [Nat.reduceSubDiff, pow_one] at hmain
  rw [hmain]
  constructor
  · rintro ⟨P_poly, c, hP, hae⟩
    obtain ⟨a, b, c₀, hP2⟩ := (isHeatPolynomialOfDegreeLE_two_iff P_poly).mp hP
    refine ⟨a, b, fun t ↦ c t + c₀ - a * (t : ℝ), fun t ht ↦ ?_⟩
    filter_upwards [hae t ht] with x hx
    rw [hx, hP2 (t : ℝ) x]
    ring
  · rintro ⟨a, b, c, hae⟩
    let P_poly : ℝ → ℝ → ℝ := fun t x ↦ a * (x ^ 2 - t) + b * x
    have hP : IsHeatPolynomialOfDegreeLE 2 P_poly :=
      (isHeatPolynomialOfDegreeLE_two_iff P_poly).mpr ⟨a, b, 0, fun t x ↦ by dsimp [P_poly]; ring⟩
    refine ⟨P_poly, fun t ↦ c t + a * (t : ℝ), hP, fun t ht ↦ ?_⟩
    filter_upwards [hae t ht] with x hx
    rw [hx]
    dsimp [P_poly]
    ring

/-- **Intended-domain witness on standard Wiener space for the degree-`3` quadratic-variation
martingale characterization**: for `f(t, x) = x^3 - 3 t x + sin t` (`n = 3`), the centered
process `f(t, W_t) - E[f(t, W_t)]` is an integrable `gluedWienerNaturalFiltration`-martingale under
`stdWienerInfinitePi` whose predictable quadratic variation satisfies the degree-`2` parabolic
monotonicity bound. -/
theorem exists_gluedWiener_degree_three_heatPoly_quadVar_witness :
    let f : ℝ≥0 → ℝ → ℝ := fun t x ↦ x ^ 3 - 3 * (t : ℝ) * x + Real.sin (t : ℝ)
    (∀ t : ℝ≥0, Integrable (fun ω ↦ f t (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      Martingale (fun t ω ↦ f t (gluedWienerProcess t ω) -
        ∫ ω', f t (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      ∃ A : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ,
        IsPredictableQuadVar gluedWienerNaturalFiltration stdWienerInfinitePi
          (fun t ω ↦ f t (gluedWienerProcess t ω) -
            ∫ ω', f t (gluedWienerProcess t ω') ∂stdWienerInfinitePi) A ∧
        ∃ C > 0, ∀ᵐ ω ∂stdWienerInfinitePi, Antitone (fun t : ℝ≥0 ↦ A t ω -
          C * ∫ s in Set.Ioc 0 t, (1 + (s : ℝ) + gluedWienerProcess s ω ^ 2) ^ 2 ∂nnvolume) := by
  intro f
  let P_poly : ℝ → ℝ → ℝ := fun t x ↦ scaledHermite 3 t x
  have hP : IsHeatPolynomialOfDegreeLE 3 P_poly := isHeatPolynomialOfDegreeLE_scaledHermite le_rfl
  have hf_cont : Continuous (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    fun_prop
  have hmain := quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE_on_nnreal
    isBrownianReal_gluedWienerProcess isFilteredPreBrownianReal_gluedWienerProcess
    (by norm_num : 1 ≤ 3) hf_cont
  simp only [Nat.reduceSubDiff] at hmain
  refine hmain.mpr ⟨P_poly, hP, fun t x ↦ ?_⟩
  dsimp [f, P_poly]
  rw [scaledHermite_three, scaledHermite_three]
  ring

end MainTheorems

end Papers.arxiv_2108_06694

end
end
