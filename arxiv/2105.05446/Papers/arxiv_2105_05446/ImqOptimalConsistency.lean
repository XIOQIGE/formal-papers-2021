module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.AdaptiveParametersAndRollouts
public import Papers.arxiv_2105_05446.TableOneAndModifiedConsistency

/-!
# Optimal $O(h^2)$, $O(h^3)$, and $O(h^4)$ IMQ-RBF Euler Consistency (`arXiv:2105.05446`)

This module formalizes the optimal shape-parameter consistency analysis of the adaptive IMQ-RBF
Euler method from Section 3.1 (``) of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`):

1. **Second-order optimal parameter (``, ``)**: uniform $O(h^2)$ bound
   `abs_imqLocalTruncError_opt2_le`, pointwise consistency `imqLocalTruncError_opt2_isBigO`, and
   exact-limit C1 consistency `imqLocalTruncError_imqParamC1_isBigO`.
2. **Third-order optimal parameter (Section 3.1)**: repaired `imqOptParam3`, leading-term
   annihilation `imqOptParam3_annihilates`, limit `tendsto_imqOptParam3_zero`, and $O(h^3)$
   consistency `imqLocalTruncError_opt3_isBigO`.
3. **Fourth-order optimal branches and sign dichotomy (``)**: repaired quadratic roots
   `imqEpsSqPlus` and `imqEpsSqMinus`, cubic annihilation (`imqEpsSqPlus_eq_zero`,
   `imqEpsSqMinus_eq_zero`), $h \to 0$ branch-limit dichotomy (`tendsto_imqEpsSqPlus_of_pos`,
   `tendsto_mul_sq_imqEpsSqMinus_of_pos`, `tendsto_imqEpsSqMinus_of_neg`,
   `tendsto_mul_sq_imqEpsSqPlus_of_neg`), $O(h^4)$ consistency versus non-consistency for $u > 0$
   and $u < 0$, and the concrete non-vacuity and errata witness
   `exp_imq_consistency_and_errata_witness`.

## Main declarations

* `Papers.arxiv_2105_05446.abs_imqLocalTruncError_opt2_le`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt2_isBigO`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_imqParamC1_isBigO`.
* `Papers.arxiv_2105_05446.imqOptParam3`,
  `Papers.arxiv_2105_05446.imqOptParam3_def`,
  `Papers.arxiv_2105_05446.imqOptParam3_apply`,
  `Papers.arxiv_2105_05446.imqOptParam3_annihilates`,
  `Papers.arxiv_2105_05446.tendsto_imqOptParam3_zero`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt3_isBigO`.
* `Papers.arxiv_2105_05446.imqEpsSqPlus`,
  `Papers.arxiv_2105_05446.imqEpsSqMinus`,
  `Papers.arxiv_2105_05446.imqEpsSqPlus_eq_zero`,
  `Papers.arxiv_2105_05446.imqEpsSqMinus_eq_zero`,
  `Papers.arxiv_2105_05446.tendsto_imqEpsSqPlus_of_pos`,
  `Papers.arxiv_2105_05446.tendsto_mul_sq_imqEpsSqMinus_of_pos`,
  `Papers.arxiv_2105_05446.tendsto_imqEpsSqMinus_of_neg`,
  `Papers.arxiv_2105_05446.tendsto_mul_sq_imqEpsSqPlus_of_neg`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt4_pos_isBigO`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt4_tendsto_zero_of_pos`,
  `Papers.arxiv_2105_05446.not_tendsto_imqLocalTruncError_opt4_neg_of_pos`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt4_neg_isBigO`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_opt4_tendsto_zero_of_neg`,
  `Papers.arxiv_2105_05446.not_tendsto_imqLocalTruncError_opt4_pos_of_neg`,
  `Papers.arxiv_2105_05446.exp_imq_consistency_and_errata_witness`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 3.1 (``):
  * ``, `` ($O(h^2)$): `abs_imqLocalTruncError_opt2_le`,
    `imqLocalTruncError_opt2_isBigO`, `imqLocalTruncError_imqParamC1_isBigO`.
  * $O(h^3)$: `imqOptParam3`, `imqOptParam3_annihilates`, `tendsto_imqOptParam3_zero`,
    `imqLocalTruncError_opt3_isBigO`.
  * `` ($O(h^4)$): `imqEpsSqPlus`, `imqEpsSqMinus`, `imqEpsSqPlus_eq_zero`,
    `imqEpsSqMinus_eq_zero`, `tendsto_imqEpsSqPlus_of_pos`,
    `tendsto_mul_sq_imqEpsSqMinus_of_pos`, `tendsto_imqEpsSqMinus_of_neg`,
    `tendsto_mul_sq_imqEpsSqPlus_of_neg`, `imqLocalTruncError_opt4_pos_isBigO`,
    `imqLocalTruncError_opt4_tendsto_zero_of_pos`,
    `not_tendsto_imqLocalTruncError_opt4_neg_of_pos`,
    `imqLocalTruncError_opt4_neg_isBigO`, `imqLocalTruncError_opt4_tendsto_zero_of_neg`,
    `not_tendsto_imqLocalTruncError_opt4_pos_of_neg`.

## Formalization Notes

* Equation `` (line 242) and propagated displays (lines 254, 256--257, 262, 269,
  272, 276, 279, 284, 289): the $h^2$ sign error in `` propagates into the
  $O(h^3)$ and $O(h^4)$ shape-parameter formulas, which print $u_n + h u_n'$ instead of
  $u_n - h u_n'$. `Papers.arxiv_2105_05446.imqOptParam3`,
  `Papers.arxiv_2105_05446.imqEpsSqPlus`, and `Papers.arxiv_2105_05446.imqEpsSqMinus` use the
  repaired expressions. Additionally, line 289 retains an uncancelled $h^2$ in the denominator
  (`9 h^2 u_n` instead of `9 u_n`), though the stated limit $4 / 3$ is right.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter Asymptotics
open scoped Topology Nat

/-! ### 1. Second-Order Optimal Parameter (``, ``) -/

private lemma imq_split_ident_2 {uH u0 u1 u2 e h r invr : ℝ} (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h =
      h * (u2 / 2 + u0 * e / 2) + (uH - (u0 + h * u1 + h ^ 2 * u2 / 2)) / h -
        u1 * (r - 1) - (u0 / h) * (invr - (1 - (e * h ^ 2) / 2)) := by
  field_simp [hh]
  ring

/-- Uniform second-order local truncation error bound on `[a, b]` for IMQ-RBF Euler under the
optimal $O(h^2)$ parameter $\varepsilon^2 = -u'' / u$ (``, ``). -/
theorem abs_imqLocalTruncError_opt2_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ δ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 →
        |(-iteratedDerivWithin 2 u (Set.Icc a b) t / u t) * h ^ 2| ≤ 1 / 2 →
          |imqLocalTruncError u f
            (-iteratedDerivWithin 2 u (Set.Icc a b) t / u t) h t| ≤ C * |h| ^ 2 := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_taylor2_div_bound_on hab hu hsol
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  let E := M₂ / δ
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C₃ + M₁ * E + (7 / 4) * M₀ * E ^ 2 * (b - a), by positivity, fun t ht h hth hh hs ↦ ?_⟩
  have hut_ne : u t ≠ 0 := abs_pos.mp (hδ.trans_le (hbound t ht))
  set u'' := iteratedDerivWithin 2 u (Set.Icc a b) t
  set epsSq := -u'' / u t
  have hkill : u'' / 2 + u t * epsSq / 2 = 0 := by dsimp [epsSq]; field_simp [hut_ne]; ring
  rw [imqLocalTruncError_split_eq u f epsSq h t hs, imq_split_ident_2 (u2 := u'') (e := epsSq) hh,
    hkill, mul_zero, zero_add]
  have h1 := hC₃ t ht h hth hh
  have h_u0 : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have h_eps : |epsSq| ≤ E := by
    dsimp [epsSq, E]
    rw [abs_div, abs_neg]
    exact div_le_div₀ hM₂0 (hM₂ t ht) hδ (hbound t ht)
  have hesq : epsSq ^ 2 ≤ E ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h_eps 2
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have h2 : |f t (u t) * (Real.sqrt (1 + epsSq * h ^ 2) - 1)| ≤ M₁ * E * |h| ^ 2 := by
    rw [abs_mul]
    calc |f t (u t)| * |Real.sqrt (1 + epsSq * h ^ 2) - 1|
        ≤ M₁ * |epsSq * h ^ 2| :=
          mul_le_mul h_u1 (abs_sqrt_one_add_sub_one_le hs) (abs_nonneg _) hM₁0
      _ = M₁ * |epsSq| * |h| ^ 2 := by rw [abs_mul, abs_pow]; ring
      _ ≤ M₁ * E * |h| ^ 2 := by gcongr
  have h3 : |(u t / h) * ((Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - (1 - epsSq * h ^ 2 / 2))| ≤
      (7 / 4) * M₀ * E ^ 2 * (b - a) * |h| ^ 2 := by
    rw [abs_mul, abs_div]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
    calc (|u t| / |h|) * |(Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - (1 - epsSq * h ^ 2 / 2)|
        ≤ (M₀ / |h|) * ((7 / 4) * (epsSq * h ^ 2) ^ 2) :=
          mul_le_mul (by gcongr) (abs_inv_sqrt_one_add_sub_taylor1_le hs) (abs_nonneg _)
            (div_nonneg hM₀0 (abs_nonneg _))
      _ = (7 / 4) * M₀ * epsSq ^ 2 * |h| * |h| ^ 2 := by
          rw [mul_pow, ← sq_abs h]
          field_simp [hne]
      _ ≤ (7 / 4) * M₀ * E ^ 2 * (b - a) * |h| ^ 2 := by gcongr
  exact (abs_sub_sub_le h1 h2 h3).trans_eq (by ring)

/-- Pointwise second-order consistency of IMQ-RBF Euler at $\varepsilon^2 = -u''(t) / u(t)$
(``). -/
theorem imqLocalTruncError_opt2_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ imqLocalTruncError u f (-iteratedDeriv 2 u t / u t) h t) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, hu_on, hsol, hbound, hdrv, hiter⟩ :=
    exists_ivp_nhds_of_contDiffAt_ne_zero 2 hu hderiv hu0
  obtain ⟨C, hC0, hC⟩ := abs_imqLocalTruncError_opt2_le (by linarith) hu_on hsol
    (by positivity : 0 < |u t| / 2) hbound
  let epsSq := -iteratedDeriv 2 u t / u t
  obtain ⟨_, _, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto
    (epsSq := fun _ ↦ epsSq) (L := epsSq) tendsto_const_nhds
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, min δ δ₁, lt_min hδ hδ₁, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp (hh.trans (min_le_left _ _))
  have h1 := hC t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
    (by simpa only [hiter 2 (by omega)] using (heps h hne (hh.trans (min_le_right _ _))).2)
  simpa only [imqLocalTruncError_apply, imqEulerStep_apply, hdrv, hiter 2 (by omega)] using h1

/-- Pointwise second-order consistency of IMQ-RBF Euler under condition C1 `imqParamC1` when
$u(t) \ne 0$ (``). -/
theorem imqLocalTruncError_imqParamC1_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ imqLocalTruncError u f (imqParamC1 (u t) (iteratedDeriv 2 u t)) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  simpa only [imqParamC1_of_ne_zero hu0] using imqLocalTruncError_opt2_isBigO hu hderiv hu0

/-! ### 2. Third-Order Optimal Shape Parameter (Section 3.1) -/

/-- Repaired third-order optimal shape parameter $\varepsilon^2$ for IMQ-RBF Euler:
$-(3 u'' + h u''') / (3 (u - h u'))$ (Section 3.1). -/
noncomputable def imqOptParam3 (u u' u'' u''' h : ℝ) : ℝ :=
  -(3 * u'' + h * u''') / (3 * (u - h * u'))

/-- Definitional unfolding of `imqOptParam3`. -/
theorem imqOptParam3_def (u u' u'' u''' h : ℝ) :
    imqOptParam3 u u' u'' u''' h = -(3 * u'' + h * u''') / (3 * (u - h * u')) := by rfl

/-- Evaluation formula for `imqOptParam3`. -/
@[simp, grind =]
theorem imqOptParam3_apply (u u' u'' u''' h : ℝ) :
    imqOptParam3 u u' u'' u''' h = -(3 * u'' + h * u''') / (3 * (u - h * u')) := by rfl

/-- When $u - h u' \ne 0$, `imqOptParam3` annihilates the $h$ and $h^2$ terms of the IMQ-RBF local
truncation error (Section 3.1). -/
theorem imqOptParam3_annihilates (u u' u'' u''' h : ℝ) (hne : u - h * u' ≠ 0) :
    h * (u'' / 2 + u * imqOptParam3 u u' u'' u''' h / 2) +
      h ^ 2 * (u''' / 6 - u' * imqOptParam3 u u' u'' u''' h / 2) = 0 := by
  rw [imqOptParam3_apply]
  field_simp [hne]
  ring

/-- As $h \to 0$, `imqOptParam3 u u' u'' u''' h` converges to $-u'' / u$ whenever $u \ne 0$
(Section 3.1). -/
theorem tendsto_imqOptParam3_zero {u : ℝ} (hu : u ≠ 0) (u' u'' u''' : ℝ) :
    Tendsto (fun h ↦ imqOptParam3 u u' u'' u''' h) (𝓝 0) (𝓝 (-u'' / u)) := by
  have hc1 : Continuous (fun h : ℝ ↦ -(3 * u'' + h * u''')) := by fun_prop
  have hc2 : Continuous (fun h : ℝ ↦ 3 * (u - h * u')) := by fun_prop
  have hlim : Tendsto (fun h ↦ -(3 * u'' + h * u''') / (3 * (u - h * u'))) (𝓝 0)
      (𝓝 (-(3 * u'' + 0 * u''') / (3 * (u - 0 * u')))) :=
    (hc1.tendsto 0).div (hc2.tendsto 0) (by simp [hu])
  have hval : -(3 * u'' + 0 * u''') / (3 * (u - 0 * u')) = -u'' / u := by field_simp [hu]; ring
  simpa only [imqOptParam3_def, hval] using hlim

private lemma imq_split_ident_3 {uH u0 u1 u2 u3 e h r invr : ℝ} (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h =
      (h * (u2 / 2 + u0 * e / 2) + h ^ 2 * (u3 / 6 - u1 * e / 2)) +
        (uH - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6)) / h -
        u1 * (r - (1 + (e * h ^ 2) / 2)) - (u0 / h) * (invr - (1 - (e * h ^ 2) / 2)) := by
  field_simp [hh]
  ring

/-- Third-order consistency of IMQ-RBF Euler under the optimal $O(h^3)$ shape parameter
`imqOptParam3` when $u$ is $C^4$ at $t$, $u'(t) = f(t, u(t))$, and $u(t) \ne 0$ (Section 3.1). -/
theorem imqLocalTruncError_opt3_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ imqLocalTruncError u f
      (imqOptParam3 (u t) (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t) h) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
  let u0 := u t
  let u1 := f t (u t)
  let u2 := iteratedDeriv 2 u t
  let u3 := iteratedDeriv 3 u t
  let epsSq : ℝ → ℝ := fun h ↦ imqOptParam3 u0 u1 u2 u3 h
  obtain ⟨δ₀, hδ₀, hu_on, hsol, hdrv, hiter⟩ := exists_ivp_nhds_of_contDiffAt 3 hu hderiv
  obtain ⟨C₄, hC₄0, hC₄⟩ := abs_taylor_div_sum_le_of_contDiffOn 3 (by linarith) hu_on
  obtain ⟨E, hE0, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto
    ((tendsto_imqOptParam3_zero hu0 u1 u2 u3).mono_left nhdsWithin_le_nhds)
  have hne_ev : ∀ᶠ h in 𝓝[≠] 0, u0 - h * u1 ≠ 0 := by
    have hc : Continuous (fun h : ℝ ↦ u0 - h * u1) := by fun_prop
    exact ((hc.tendsto 0).eventually_ne (by simpa [u0] using hu0)).filter_mono nhdsWithin_le_nhds
  rw [eventually_nhdsWithin_iff] at hne_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hne_ev
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C₄ + |u1| * E ^ 2 / 4 + (7 / 4) * |u0| * E ^ 2,
    by positivity, min δ₀ (min δ₁ (min (r₂ / 2) 1)), by positivity, fun h hne hh ↦ ?_⟩
  have hh0 : |h| ≤ δ₀ := hh.trans (min_le_left _ _)
  have hh2 : h ∈ Metric.ball (0 : ℝ) r₂ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hh.trans_lt (lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith))
  have hh_one : |h| ≤ 1 :=
    hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hE_le, hs_le⟩ := heps h hne (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [imqLocalTruncError_split_eq u f (epsSq h) h t hs_le, imq_split_ident_3 hne,
    imqOptParam3_annihilates u0 u1 u2 u3 h (hr₂ hh2 hne), zero_add]
  have hh0_le := abs_le.mp hh0
  have h1 : |(u (t + h) - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6)) / h| ≤ C₄ * |h| ^ 3 := by
    have hsum := taylor_sum_range_4 (h := h)
      (hsol.derivWithin_eq (by linarith) (t := t) ⟨by linarith, by linarith⟩)
    rw [hdrv, hiter 2 (by omega), hiter 3 (by omega)] at hsum
    simpa [u0, u1, u2, u3, hsum] using hC₄ t ⟨by linarith, by linarith⟩ h
      ⟨by linarith [hh0_le.1], by linarith [hh0_le.2]⟩ hne
  have hesq : epsSq h ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (epsSq h)]; exact pow_le_pow_left₀ (abs_nonneg _) hE_le 2
  have h2 : |u1 * (Real.sqrt (1 + epsSq h * h ^ 2) - (1 + epsSq h * h ^ 2 / 2))| ≤
      (|u1| * E ^ 2 / 4) * |h| ^ 3 := by
    rw [abs_mul]
    calc |u1| * |Real.sqrt (1 + epsSq h * h ^ 2) - (1 + epsSq h * h ^ 2 / 2)|
        ≤ |u1| * ((epsSq h * h ^ 2) ^ 2 / 4) := by
          gcongr; exact abs_sqrt_one_add_sub_taylor1_le hs_le
      _ = (|u1| * epsSq h ^ 2 / 4) * |h| * |h| ^ 3 := by rw [mul_pow, ← sq_abs h]; ring
      _ ≤ (|u1| * E ^ 2 / 4) * 1 * |h| ^ 3 := by gcongr
      _ = _ := by ring
  have h3 : |(u0 / h) * ((Real.sqrt (1 + epsSq h * h ^ 2))⁻¹ - (1 - epsSq h * h ^ 2 / 2))| ≤
      ((7 / 4) * |u0| * E ^ 2) * |h| ^ 3 := by
    rw [abs_mul, abs_div]
    have hne' : |h| ≠ 0 := abs_ne_zero.mpr hne
    calc (|u0| / |h|) * |(Real.sqrt (1 + epsSq h * h ^ 2))⁻¹ - (1 - epsSq h * h ^ 2 / 2)|
        ≤ (|u0| / |h|) * ((7 / 4) * (epsSq h * h ^ 2) ^ 2) := by
          gcongr; exact abs_inv_sqrt_one_add_sub_taylor1_le hs_le
      _ = ((7 / 4) * |u0| * epsSq h ^ 2) * |h| ^ 3 := by
          rw [mul_pow, ← sq_abs h]; field_simp [hne']
      _ ≤ ((7 / 4) * |u0| * E ^ 2) * |h| ^ 3 := by gcongr
  exact (abs_sub_sub_le h1 h2 h3).trans_eq (by ring)

/-! ### 3. Fourth-Order Optimal Branches and Sign Dichotomy (``) -/

/-- Repaired first quadratic root $\varepsilon^{2+}$ for fourth-order IMQ-RBF Euler accuracy
(``):
$(6(u - h u') - \sqrt{36(u - h u')^2 + 9 h^2 u (12 u'' + 4 h u''' + h^2 u^{(4)})}) / (9 h^2 u)$. -/
noncomputable def imqEpsSqPlus (u u' u'' u''' u4 h : ℝ) : ℝ :=
  (6 * (u - h * u') -
    Real.sqrt (36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u)

/-- Definitional unfolding of `imqEpsSqPlus`. -/
theorem imqEpsSqPlus_def (u u' u'' u''' u4 h : ℝ) :
    imqEpsSqPlus u u' u'' u''' u4 h =
      (6 * (u - h * u') -
        Real.sqrt (36 * (u - h * u') ^ 2 +
          9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

/-- Evaluation formula for `imqEpsSqPlus`. -/
@[simp, grind =]
theorem imqEpsSqPlus_apply (u u' u'' u''' u4 h : ℝ) :
    imqEpsSqPlus u u' u'' u''' u4 h =
      (6 * (u - h * u') -
        Real.sqrt (36 * (u - h * u') ^ 2 +
          9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

/-- Repaired second quadratic root $\varepsilon^{2-}$ for fourth-order IMQ-RBF Euler accuracy
(``):
$(6(u - h u') + \sqrt{36(u - h u')^2 + 9 h^2 u (12 u'' + 4 h u''' + h^2 u^{(4)})}) / (9 h^2 u)$. -/
noncomputable def imqEpsSqMinus (u u' u'' u''' u4 h : ℝ) : ℝ :=
  (6 * (u - h * u') +
    Real.sqrt (36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u)

/-- Definitional unfolding of `imqEpsSqMinus`. -/
theorem imqEpsSqMinus_def (u u' u'' u''' u4 h : ℝ) :
    imqEpsSqMinus u u' u'' u''' u4 h =
      (6 * (u - h * u') +
        Real.sqrt (36 * (u - h * u') ^ 2 +
          9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

/-- Evaluation formula for `imqEpsSqMinus`. -/
@[simp, grind =]
theorem imqEpsSqMinus_apply (u u' u'' u''' u4 h : ℝ) :
    imqEpsSqMinus u u' u'' u''' u4 h =
      (6 * (u - h * u') +
        Real.sqrt (36 * (u - h * u') ^ 2 +
          9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

private lemma imq_quad_root_zero {u u' u'' u''' u4 h σ s : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hσ : σ ^ 2 = 1)
    (hs : s ^ 2 = 36 * (u - h * u') ^ 2 + 9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) :
    let e := (6 * (u - h * u') + σ * s) / (9 * h ^ 2 * u)
    h * (u'' / 2 + u * e / 2) + h ^ 2 * (u''' / 6 - u' * e / 2) +
      h ^ 3 * (u4 / 24 - 3 * u * e ^ 2 / 8) = 0 := by
  intro e
  let A := 6 * (u - h * u')
  let B := 12 * u'' + 4 * h * u''' + h ^ 2 * u4
  have h1 : h * (u'' / 2 + u * e / 2) + h ^ 2 * (u''' / 6 - u' * e / 2) +
      h ^ 3 * (u4 / 24 - 3 * u * e ^ 2 / 8) =
      h * (B / 24 + (A / 12) * e - (3 * u * h ^ 2 / 8) * e ^ 2) := by
    dsimp [A, B]; ring
  have h2 : B / 24 + (A / 12) * e - (3 * u * h ^ 2 / 8) * e ^ 2 = 0 := by
    dsimp [e, A, B]; field_simp [hu, hh]
    rw [add_sq, show (σ * s) ^ 2 = σ ^ 2 * s ^ 2 by ring, hσ, one_mul, hs]; ring
  rw [h1, h2, mul_zero]

/-- When $u \ne 0$, $h \ne 0$, and the quadratic discriminant is nonnegative, `imqEpsSqPlus`
annihilates the $h$, $h^2$, and $h^3$ terms of the IMQ-RBF local truncation error
(``). -/
theorem imqEpsSqPlus_eq_zero {u u' u'' u''' u4 h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdisc : 0 ≤ 36 * (u - h * u') ^ 2 + 9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) :
    h * (u'' / 2 + u * imqEpsSqPlus u u' u'' u''' u4 h / 2) +
      h ^ 2 * (u''' / 6 - u' * imqEpsSqPlus u u' u'' u''' u4 h / 2) +
      h ^ 3 * (u4 / 24 - 3 * u * (imqEpsSqPlus u u' u'' u''' u4 h) ^ 2 / 8) = 0 := by
  simpa only [imqEpsSqPlus_apply, neg_one_mul, ← sub_eq_add_neg] using
    imq_quad_root_zero (σ := -1) hu hh (by norm_num) (Real.sq_sqrt hdisc)

/-- When $u \ne 0$, $h \ne 0$, and the quadratic discriminant is nonnegative, `imqEpsSqMinus`
annihilates the $h$, $h^2$, and $h^3$ terms of the IMQ-RBF local truncation error
(``). -/
theorem imqEpsSqMinus_eq_zero {u u' u'' u''' u4 h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdisc : 0 ≤ 36 * (u - h * u') ^ 2 + 9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) :
    h * (u'' / 2 + u * imqEpsSqMinus u u' u'' u''' u4 h / 2) +
      h ^ 2 * (u''' / 6 - u' * imqEpsSqMinus u u' u'' u''' u4 h / 2) +
      h ^ 3 * (u4 / 24 - 3 * u * (imqEpsSqMinus u u' u'' u''' u4 h) ^ 2 / 8) = 0 := by
  simpa only [imqEpsSqMinus_apply, one_mul] using
    imq_quad_root_zero (σ := 1) hu hh (by norm_num) (Real.sq_sqrt hdisc)

private lemma tendsto_imq_disc_pos_ev {u : ℝ} (hu : u ≠ 0) (u' u'' u''' u4 : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), 0 ≤ 36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4) := by
  have hc : Continuous (fun h : ℝ ↦ 36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) := by fun_prop
  have hdisc : Tendsto (fun h : ℝ ↦ 36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) (𝓝 0) (𝓝 (36 * u ^ 2)) := by
    simpa using hc.tendsto 0
  exact (hdisc.eventually (lt_mem_nhds (by positivity : 0 < 36 * u ^ 2))).mono fun _ h ↦ h.le

private lemma tendsto_imq_disc_sqrt_eq {u : ℝ} (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h : ℝ ↦ Real.sqrt (36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)))
      (𝓝 0) (𝓝 (Real.sqrt (36 * u ^ 2))) := by
  have hc : Continuous (fun h : ℝ ↦ 36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)) := by fun_prop
  simpa using (hc.tendsto 0).sqrt

private lemma tendsto_imq_branch_consistent {u : ℝ} (hu : u ≠ 0) (u' u'' u''' u4 σ s0 : ℝ)
    (hσ : σ ^ 2 = 1) (hs0 : Real.sqrt (36 * u ^ 2) = s0) (hzero : 6 * u + σ * s0 = 0) :
    Tendsto (fun h ↦ (6 * (u - h * u') + σ * Real.sqrt (36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u))
      (𝓝[≠] 0) (𝓝 (-u'' / u)) := by
  let D : ℝ → ℝ := fun h ↦ 36 * (u - h * u') ^ 2 +
    9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)
  have hcA : Continuous (fun h : ℝ ↦ 6 * (u - h * u')) := by fun_prop
  have hcB : Continuous (fun h : ℝ ↦ -(12 * u'' + 4 * h * u''' + h ^ 2 * u4)) := by fun_prop
  have hsqrt : Tendsto (fun h ↦ Real.sqrt (D h)) (𝓝 0) (𝓝 s0) :=
    hs0 ▸ tendsto_imq_disc_sqrt_eq u' u'' u''' u4
  have hden : Tendsto (fun h ↦ 6 * (u - h * u') - σ * Real.sqrt (D h)) (𝓝 0) (𝓝 (12 * u)) := by
    have h1 := (by simpa using hcA.tendsto 0 : Tendsto (fun h : ℝ ↦ 6 * (u - h * u')) (𝓝 0)
      (𝓝 (6 * u))).sub (hsqrt.const_mul σ)
    rwa [show 6 * u - σ * s0 = 12 * u by linarith] at h1
  have hB : Tendsto (fun h : ℝ ↦ -(12 * u'' + 4 * h * u''' + h ^ 2 * u4)) (𝓝 0)
      (𝓝 (-(12 * u''))) := by simpa using hcB.tendsto 0
  have h12 : (12 * u : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hu
  have hrat : Tendsto (fun h ↦ -(12 * u'' + 4 * h * u''' + h ^ 2 * u4) /
      (6 * (u - h * u') - σ * Real.sqrt (D h))) (𝓝 0) (𝓝 (-u'' / u)) := by
    have hq := hB.div hden h12
    rwa [show -(12 * u'') / (12 * u) = -u'' / u by field_simp [hu]] at hq
  refine (hrat.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (tendsto_imq_disc_pos_ev hu u' u'' u''' u4),
    nhdsWithin_le_nhds (hden.eventually_ne h12)] with h hne hD hden_ne
  have hh0 : h ≠ 0 := hne
  set s := Real.sqrt (D h)
  have hs2 : s ^ 2 = D h := Real.sq_sqrt hD
  field_simp [hu, hh0, hden_ne]
  have hprod : (6 * (u - h * u') - σ * s) * (6 * (u - h * u') + σ * s) =
      (6 * (u - h * u')) ^ 2 - σ ^ 2 * s ^ 2 := by ring
  rw [hprod, hσ, one_mul, hs2]; dsimp [D]; ring

private lemma tendsto_imq_branch_mul_sq {u : ℝ} (hu : u ≠ 0) (u' u'' u''' u4 σ s0 : ℝ)
    (hs0 : Real.sqrt (36 * u ^ 2) = s0) (htw : 6 * u + σ * s0 = 12 * u) :
    Tendsto (fun h ↦ h ^ 2 * ((6 * (u - h * u') + σ * Real.sqrt (36 * (u - h * u') ^ 2 +
      9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u)))
      (𝓝[≠] 0) (𝓝 (4 / 3)) := by
  let D : ℝ → ℝ := fun h ↦ 36 * (u - h * u') ^ 2 +
    9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4)
  have hcA : Continuous (fun h : ℝ ↦ 6 * (u - h * u')) := by fun_prop
  have hsqrt : Tendsto (fun h ↦ Real.sqrt (D h)) (𝓝 0) (𝓝 s0) :=
    hs0 ▸ tendsto_imq_disc_sqrt_eq u' u'' u''' u4
  have hlim : Tendsto (fun h ↦ (6 * (u - h * u') + σ * Real.sqrt (D h)) / (9 * u)) (𝓝 0)
      (𝓝 (4 / 3)) := by
    have hq := ((by simpa using hcA.tendsto 0 : Tendsto (fun h : ℝ ↦ 6 * (u - h * u')) (𝓝 0)
      (𝓝 (6 * u))).add (hsqrt.const_mul σ)).div_const (9 * u)
    rwa [htw, show (12 * u) / (9 * u) = 4 / 3 by field_simp [hu]; ring] at hq
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hne
  have hh0 : h ≠ 0 := hne
  dsimp [D]; field_simp [hu, hh0]

/-- When $u > 0$, the branch `imqEpsSqPlus` converges to $-u'' / u$ as $h \to 0$ along
$\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem tendsto_imqEpsSqPlus_of_pos {u : ℝ} (hu : 0 < u) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ imqEpsSqPlus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (-u'' / u)) := by
  simpa only [imqEpsSqPlus_apply, neg_one_mul, ← sub_eq_add_neg] using
    tendsto_imq_branch_consistent hu.ne' u' u'' u''' u4 (-1) (6 * u) (by norm_num)
      (by rw [show (36 * u ^ 2 : ℝ) = (6 * u) ^ 2 by ring, Real.sqrt_sq (by linarith)]) (by ring)

/-- When $u > 0$, $h^2 \cdot \mathrm{imqEpsSqMinus}$ converges to $4 / 3$ as $h \to 0$ along
$\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem tendsto_mul_sq_imqEpsSqMinus_of_pos {u : ℝ} (hu : 0 < u) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ h ^ 2 * imqEpsSqMinus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (4 / 3)) := by
  simpa only [imqEpsSqMinus_apply, one_mul] using
    tendsto_imq_branch_mul_sq hu.ne' u' u'' u''' u4 1 (6 * u)
      (by rw [show (36 * u ^ 2 : ℝ) = (6 * u) ^ 2 by ring, Real.sqrt_sq (by linarith)]) (by ring)

/-- When $u < 0$, the branch `imqEpsSqMinus` converges to $-u'' / u$ as $h \to 0$ along
$\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem tendsto_imqEpsSqMinus_of_neg {u : ℝ} (hu : u < 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ imqEpsSqMinus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (-u'' / u)) := by
  simpa only [imqEpsSqMinus_apply, one_mul] using
    tendsto_imq_branch_consistent hu.ne u' u'' u''' u4 1 (-6 * u) (by norm_num)
      (by rw [show (36 * u ^ 2 : ℝ) = (-6 * u) ^ 2 by ring, Real.sqrt_sq (by linarith)]) (by ring)

/-- When $u < 0$, $h^2 \cdot \mathrm{imqEpsSqPlus}$ converges to $4 / 3$ as $h \to 0$ along
$\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem tendsto_mul_sq_imqEpsSqPlus_of_neg {u : ℝ} (hu : u < 0) (u' u'' u''' u4 : ℝ) :
    Tendsto (fun h ↦ h ^ 2 * imqEpsSqPlus u u' u'' u''' u4 h) (𝓝[≠] 0) (𝓝 (4 / 3)) := by
  simpa only [imqEpsSqPlus_apply, neg_one_mul, ← sub_eq_add_neg] using
    tendsto_imq_branch_mul_sq hu.ne u' u'' u''' u4 (-1) (-6 * u)
      (by rw [show (36 * u ^ 2 : ℝ) = (-6 * u) ^ 2 by ring, Real.sqrt_sq (by linarith)]) (by ring)

private lemma imq_split_ident_4 {uH u0 u1 u2 u3 u4 e h r invr : ℝ} (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h =
      (h * (u2 / 2 + u0 * e / 2) + h ^ 2 * (u3 / 6 - u1 * e / 2) +
        h ^ 3 * (u4 / 24 - 3 * u0 * e ^ 2 / 8)) +
        (uH - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6 + h ^ 4 * u4 / 24)) / h -
        u1 * (r - (1 + (e * h ^ 2) / 2)) -
        (u0 / h) * (invr - (1 - (e * h ^ 2) / 2 + 3 * (e * h ^ 2) ^ 2 / 8)) := by
  field_simp [hh]
  ring

private lemma imqLocalTruncError_opt4_isBigO_of_annihilates
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ → ℝ) {L : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hderiv : HasDerivAt u (f t (u t)) t)
    (htend : Tendsto epsSq (𝓝[≠] 0) (𝓝 L))
    (hannih : ∀ᶠ h in 𝓝[≠] 0,
      h * (iteratedDeriv 2 u t / 2 + u t * epsSq h / 2) +
        h ^ 2 * (iteratedDeriv 3 u t / 6 - f t (u t) * epsSq h / 2) +
        h ^ 3 * (iteratedDeriv 4 u t / 24 - 3 * u t * (epsSq h) ^ 2 / 8) = 0) :
    (fun h ↦ imqLocalTruncError u f (epsSq h) h t) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  let u0 := u t
  let u1 := f t (u t)
  let u2 := iteratedDeriv 2 u t
  let u3 := iteratedDeriv 3 u t
  let u4 := iteratedDeriv 4 u t
  obtain ⟨δ₀, hδ₀, hu_on, hsol, hdrv, hiter⟩ := exists_ivp_nhds_of_contDiffAt 4 hu hderiv
  obtain ⟨C₅, hC₅0, hC₅⟩ := abs_taylor_div_sum_le_of_contDiffOn 4 (by linarith) hu_on
  obtain ⟨E, hE0, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto htend
  rw [eventually_nhdsWithin_iff] at hannih
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hannih
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C₅ + |u1| * E ^ 2 / 4 + 2 * |u0| * E ^ 3,
    by positivity, min δ₀ (min δ₁ (min (r₂ / 2) 1)), by positivity, fun h hne hh ↦ ?_⟩
  have hh0 : |h| ≤ δ₀ := hh.trans (min_le_left _ _)
  have hh2 : h ∈ Metric.ball (0 : ℝ) r₂ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact hh.trans_lt (lt_of_le_of_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith))
  have hh_one : |h| ≤ 1 :=
    hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hE_le, hs_le⟩ := heps h hne (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [imqLocalTruncError_split_eq u f (epsSq h) h t hs_le, imq_split_ident_4 hne,
    hr₂ hh2 hne, zero_add]
  have hh0_le := abs_le.mp hh0
  have h1 : |(u (t + h) - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6 +
      h ^ 4 * u4 / 24)) / h| ≤ C₅ * |h| ^ 4 := by
    have hsum : (∑ k ∈ Finset.range 5,
        (k ! : ℝ)⁻¹ * iteratedDerivWithin k u (Set.Icc (t - δ₀) (t + δ₀)) t * h ^ k) =
        u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6 + h ^ 4 * u4 / 24 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega), hiter 3 (by omega),
        hiter 4 (by omega), iteratedDeriv_zero, iteratedDeriv_one, hderiv.deriv]
      norm_num [Nat.factorial]; ring
    simpa [hsum] using hC₅ t ⟨by linarith, by linarith⟩ h
      ⟨by linarith [hh0_le.1], by linarith [hh0_le.2]⟩ hne
  have hesq : epsSq h ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (epsSq h)]; exact pow_le_pow_left₀ (abs_nonneg _) hE_le 2
  have h2 : |u1 * (Real.sqrt (1 + epsSq h * h ^ 2) - (1 + epsSq h * h ^ 2 / 2))| ≤
      (|u1| * E ^ 2 / 4) * |h| ^ 4 := by
    rw [abs_mul]
    calc |u1| * |Real.sqrt (1 + epsSq h * h ^ 2) - (1 + epsSq h * h ^ 2 / 2)|
        ≤ |u1| * ((epsSq h * h ^ 2) ^ 2 / 4) := by
          gcongr; exact abs_sqrt_one_add_sub_taylor1_le hs_le
      _ = (|u1| * epsSq h ^ 2 / 4) * |h| ^ 4 := by rw [mul_pow, ← sq_abs h]; ring
      _ ≤ (|u1| * E ^ 2 / 4) * |h| ^ 4 := by gcongr
  have h3 : |(u0 / h) * ((Real.sqrt (1 + epsSq h * h ^ 2))⁻¹ -
      (1 - epsSq h * h ^ 2 / 2 + 3 * (epsSq h * h ^ 2) ^ 2 / 8))| ≤
      (2 * |u0| * E ^ 3) * |h| ^ 4 := by
    rw [abs_mul, abs_div]
    have hne' : |h| ≠ 0 := abs_ne_zero.mpr hne
    calc (|u0| / |h|) * |(Real.sqrt (1 + epsSq h * h ^ 2))⁻¹ -
          (1 - epsSq h * h ^ 2 / 2 + 3 * (epsSq h * h ^ 2) ^ 2 / 8)|
        ≤ (|u0| / |h|) * (2 * |epsSq h * h ^ 2| ^ 3) := by
          gcongr; exact abs_inv_sqrt_one_add_sub_taylor2_le hs_le
      _ = (2 * |u0| * |epsSq h| ^ 3) * |h| * |h| ^ 4 := by
          rw [abs_mul, abs_pow, mul_pow]; field_simp [hne']
      _ ≤ (2 * |u0| * E ^ 3) * 1 * |h| ^ 4 := by gcongr
      _ = _ := by ring
  exact (abs_sub_sub_le h1 h2 h3).trans_eq (by ring)

private lemma not_tendsto_imqLocalTruncError_of_tendsto_mul_sq
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ → ℝ)
    (hu_cont : ContinuousAt u t) (hu0 : u t ≠ 0)
    (heps : Tendsto (fun h ↦ h ^ 2 * epsSq h) (𝓝[≠] 0) (𝓝 (4 / 3))) :
    ¬ Tendsto (fun h ↦ imqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0) (𝓝 0) := by
  intro htau
  have hmul_zero : Tendsto (fun h ↦ h * imqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul htau
  have hu_shift : Tendsto (fun h : ℝ ↦ u (t + h)) (𝓝[≠] 0) (𝓝 (u t)) := by
    have hc : Continuous (fun h : ℝ ↦ t + h) := by fun_prop
    exact (hu_cont.tendsto.comp (by simpa using hc.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hs_lim : Tendsto (fun h ↦ 1 + epsSq h * h ^ 2) (𝓝[≠] 0) (𝓝 (7 / 3)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add heps
    simpa [mul_comm, show (1 + 4 / 3 : ℝ) = 7 / 3 by norm_num] using h1
  have hstep_lim : Tendsto (fun h ↦ imqEulerStep f (epsSq h) h t (u t)) (𝓝[≠] 0)
      (𝓝 (u t / Real.sqrt (7 / 3))) := by
    have hnum : Tendsto (fun h ↦ (1 + epsSq h * h ^ 2) * h * f t (u t) + u t) (𝓝[≠] 0)
        (𝓝 (u t)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((hs_lim.mul h0).mul_const (f t (u t))).add tendsto_const_nhds
    simp_rw [imqEulerStep_apply]
    exact hnum.div hs_lim.sqrt (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdiff_lim : Tendsto (fun h ↦ h * imqLocalTruncError u f (epsSq h) h t) (𝓝[≠] 0)
      (𝓝 (u t - u t / Real.sqrt (7 / 3))) := by
    refine (hu_shift.sub hstep_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [imqLocalTruncError_apply, mul_div_cancel₀ _ hne]
  have heq : u t - u t / Real.sqrt (7 / 3) = 0 := tendsto_nhds_unique hdiff_lim hmul_zero
  have hsqrt_ne : Real.sqrt (7 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt_eq : Real.sqrt (7 / 3) = 1 := by
    have hmul : u t * (Real.sqrt (7 / 3) - 1) = 0 := by field_simp [hsqrt_ne] at heq; linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact False.elim (hu0 h0)
    · linarith
  have hsq : (7 / 3 : ℝ) = 1 := by
    calc (7 / 3 : ℝ) = Real.sqrt (7 / 3) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 1 ^ 2 := by rw [hsqrt_eq]
      _ = 1 := by norm_num
  norm_num at hsq

/-- When $u(t) > 0$ and $u$ is $C^5$ at $t$ with $u'(t) = f(t, u(t))$, the branch `imqEpsSqPlus`
achieves fourth-order local truncation error $O(h^4)$ (Section 3.1). -/
theorem imqLocalTruncError_opt4_pos_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu_pos : 0 < u t) :
    (fun h ↦ imqLocalTruncError u f
      (imqEpsSqPlus (u t) (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        (iteratedDeriv 4 u t) h) h t) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  refine imqLocalTruncError_opt4_isBigO_of_annihilates _ hu hderiv
    (tendsto_imqEpsSqPlus_of_pos hu_pos _ _ _ _) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (tendsto_imq_disc_pos_ev hu_pos.ne'
    (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t) (iteratedDeriv 4 u t))]
    with h hne hdisc
  exact imqEpsSqPlus_eq_zero hu_pos.ne' hne hdisc

/-- When $u(t) > 0$ and $u$ is $C^5$ at $t$ with $u'(t) = f(t, u(t))$, `imqLocalTruncError`
with `imqEpsSqPlus` converges to $0$ as $h \to 0$ (Section 3.1). -/
theorem imqLocalTruncError_opt4_tendsto_zero_of_pos
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu_pos : 0 < u t) :
    Tendsto (fun h ↦ imqLocalTruncError u f
      (imqEpsSqPlus (u t) (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  (imqLocalTruncError_opt4_pos_isBigO hu hderiv hu_pos).trans_tendsto
    ((tendsto_id.pow 4).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))

/-- When $u(t) > 0$, the opposite branch `imqEpsSqMinus` fails to be consistent: its local
truncation error does not converge to $0$ as $h \to 0$ along $\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem not_tendsto_imqLocalTruncError_opt4_neg_of_pos
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (u' u'' u''' u4 : ℝ)
    (hu_cont : ContinuousAt u t) (hu_pos : 0 < u t) :
    ¬ Tendsto (fun h ↦ imqLocalTruncError u f
      (imqEpsSqMinus (u t) u' u'' u''' u4 h) h t) (𝓝[≠] 0) (𝓝 0) :=
  not_tendsto_imqLocalTruncError_of_tendsto_mul_sq _ hu_cont hu_pos.ne'
    (tendsto_mul_sq_imqEpsSqMinus_of_pos hu_pos u' u'' u''' u4)

/-- When $u(t) < 0$ and $u$ is $C^5$ at $t$ with $u'(t) = f(t, u(t))$, the branch `imqEpsSqMinus`
achieves fourth-order local truncation error $O(h^4)$ (Section 3.1). -/
theorem imqLocalTruncError_opt4_neg_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu_neg : u t < 0) :
    (fun h ↦ imqLocalTruncError u f
      (imqEpsSqMinus (u t) (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        (iteratedDeriv 4 u t) h) h t) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  refine imqLocalTruncError_opt4_isBigO_of_annihilates _ hu hderiv
    (tendsto_imqEpsSqMinus_of_neg hu_neg _ _ _ _) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (tendsto_imq_disc_pos_ev hu_neg.ne
    (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t) (iteratedDeriv 4 u t))]
    with h hne hdisc
  exact imqEpsSqMinus_eq_zero hu_neg.ne hne hdisc

/-- When $u(t) < 0$ and $u$ is $C^5$ at $t$ with $u'(t) = f(t, u(t))$, `imqLocalTruncError`
with `imqEpsSqMinus` converges to $0$ as $h \to 0$ (Section 3.1). -/
theorem imqLocalTruncError_opt4_tendsto_zero_of_neg
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu_neg : u t < 0) :
    Tendsto (fun h ↦ imqLocalTruncError u f
      (imqEpsSqMinus (u t) (f t (u t)) (iteratedDeriv 2 u t) (iteratedDeriv 3 u t)
        (iteratedDeriv 4 u t) h) h t) (𝓝[≠] 0) (𝓝 0) :=
  (imqLocalTruncError_opt4_neg_isBigO hu hderiv hu_neg).trans_tendsto
    ((tendsto_id.pow 4).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))

/-- When $u(t) < 0$, the opposite branch `imqEpsSqPlus` fails to be consistent: its local
truncation error does not converge to $0$ as $h \to 0$ along $\mathcal{N}[\ne] 0$ (Section 3.1). -/
theorem not_tendsto_imqLocalTruncError_opt4_pos_of_neg
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (u' u'' u''' u4 : ℝ)
    (hu_cont : ContinuousAt u t) (hu_neg : u t < 0) :
    ¬ Tendsto (fun h ↦ imqLocalTruncError u f
      (imqEpsSqPlus (u t) u' u'' u''' u4 h) h t) (𝓝[≠] 0) (𝓝 0) :=
  not_tendsto_imqLocalTruncError_of_tendsto_mul_sq _ hu_cont hu_neg.ne
    (tendsto_mul_sq_imqEpsSqPlus_of_neg hu_neg u' u'' u''' u4)

/-! ### 4. Non-Vacuity and Separating Errata Witnesses -/

/-- Non-vacuity and separating errata witness on $u(t) = e^t$ solving $u' = u$ at $t = 0$:
the optimal $O(h^4)$ consistency dichotomy holds on $u(0) = 1 > 0$, and the repaired
`imqTruncTaylorMain` and `modImqTruncTaylorMain` differ at $O(h^2)$ from the formulas printed in
`` and ``. -/
theorem exp_imq_consistency_and_errata_witness :
    IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqEpsSqPlus 1 1 1 1 1 h) h 0) (𝓝[≠] 0) (𝓝 0) ∧
      ¬ Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqEpsSqMinus 1 1 1 1 1 h) h 0) (𝓝[≠] 0) (𝓝 0) ∧
      (∀ h : ℝ,
        (h * (1 / 2 + 1 / 2) + h ^ 2 * (1 / 6 + 1 / 2) + h ^ 3 * (1 / 24 - 3 / 8) +
            h ^ 4 * (1 / 120 - 3 / 8)) -
          imqTruncTaylorMain 1 1 1 1 1 1 1 h = h ^ 2 - h ^ 4 / 2) ∧
      (∀ h : ℝ,
        (h * (1 * (-1) / 2 + 1 / 2) + h ^ 2 * (1 * (-1) / 2 + 1 / 6)) -
          modImqTruncTaylorMain 1 1 1 1 (-1) h = -h ^ 2) := by
  have hsol : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hcont5 : ContDiffAt ℝ 5 Real.exp 0 := (Real.contDiff_exp (n := 5)).contDiffAt
  have hderiv : HasDerivAt Real.exp (Real.exp 0) 0 := Real.hasDerivAt_exp 0
  have hiter : ∀ k : ℕ, iteratedDeriv k Real.exp 0 = 1 := by
    intro k
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
  have hpos_tend := imqLocalTruncError_opt4_tendsto_zero_of_pos (f := fun _ y ↦ y) hcont5 hderiv
    (Real.exp_pos 0)
  simp only [Real.exp_zero, hiter] at hpos_tend
  have hneg_not := not_tendsto_imqLocalTruncError_opt4_neg_of_pos (f := fun _ y ↦ y) 1 1 1 1
    Real.continuous_exp.continuousAt (Real.exp_pos 0)
  simp only [Real.exp_zero] at hneg_not
  refine ⟨hsol, hpos_tend, hneg_not, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [imqTruncTaylorMain_apply]; ring
  · simp [modImqTruncTaylorMain_apply]; ring

end Papers.arxiv_2105_05446
