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
public import Papers.arxiv_2105_05446.ImqConsistency

/-!
# Table 1, Modified IMQ, and Backward-Difference Consistency (`arXiv:2105.05446`)

This module formalizes the classical Euler $O(h)$ consistency row and the MQ/Gaussian $O(h^2)$
consistency rows of Table 1 (``), the third-order Taylor expansion and $O(h^2)$
consistency of the modified IMQ-RBF Euler scheme (``), and the $O(h^2)$ consistency
of all Table 1 adaptive schemes using the backward-difference shape parameter (Section 3.1 lines
325, 329) from Samala Rathan and Deepit Shah, *Construction and comparative study of Euler method
with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **Classical Euler (``, Row 1)**:
  `Papers.arxiv_2105_05446.abs_eulerLocalTruncError_le_of_contDiffOn`,
  `Papers.arxiv_2105_05446.eulerLocalTruncError_isBigO`,
  `Papers.arxiv_2105_05446.tendsto_eulerLocalTruncError_zero`.
* **Modified IMQ-RBF Euler (``)**:
  `Papers.arxiv_2105_05446.modImqTruncTaylorMain`,
  `Papers.arxiv_2105_05446.modImqTruncTaylorMain_def`,
  `Papers.arxiv_2105_05446.modImqTruncTaylorMain_apply`,
  `Papers.arxiv_2105_05446.abs_modImqLocalTruncError_sub_taylorMain_le`,
  `Papers.arxiv_2105_05446.modImqLocalTruncError_sub_taylorMain_isBigO`,
  `Papers.arxiv_2105_05446.abs_modImqLocalTruncError_opt2_le`,
  `Papers.arxiv_2105_05446.modImqLocalTruncError_opt2_isBigO`.
* **MQ & Gaussian Table 1 $O(h^2)$ consistency (``, Rows 2–3)**:
  `Papers.arxiv_2105_05446.abs_mqLocalTruncError_opt2_le`,
  `Papers.arxiv_2105_05446.mqLocalTruncError_opt2_isBigO`,
  `Papers.arxiv_2105_05446.abs_gaussianLocalTruncError_opt2_le`,
  `Papers.arxiv_2105_05446.gaussianLocalTruncError_opt2_isBigO`.
* **Backward-difference $O(h^2)$ consistency (Table 1 & Section 3.1 lines 325, 329)**:
  `Papers.arxiv_2105_05446.backwardDiff_sub_iteratedDeriv_two_isBigO`,
  `Papers.arxiv_2105_05446.imqLocalTruncError_fd_isBigO`,
  `Papers.arxiv_2105_05446.modImqFdStep_localTruncError_isBigO`,
  `Papers.arxiv_2105_05446.mqLocalTruncError_fd_isBigO`,
  `Papers.arxiv_2105_05446.gaussianLocalTruncError_fd_isBigO`,
  `Papers.arxiv_2105_05446.exp_table_one_and_modified_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Table 1 (``): classical Euler ($O(h)$), MQ-RBF Euler ($O(h^2)$), Gaussian-RBF
  Euler ($O(h^2)$), and backward-difference optimal shape parameters.
* Section 3.1 (``, ``, lines 316, 325, 329):
  `modImqTruncTaylorMain`, `abs_modImqLocalTruncError_sub_taylorMain_le`,
  `modImqLocalTruncError_sub_taylorMain_isBigO`, `abs_modImqLocalTruncError_opt2_le`,
  `modImqLocalTruncError_opt2_isBigO`, `imqLocalTruncError_fd_isBigO`,
  `modImqFdStep_localTruncError_isBigO`.

## Formalization Notes

* Line 316 following ``: the source prints
  $\big(\frac{u_n'' \varepsilon_n^2}{2} + \frac{u_n'''}{6}\big) h^2$ instead of
  $\big(\frac{u_n'''}{6} - \frac{u_n' \varepsilon_n^2}{2}\big) h^2$;
  `Papers.arxiv_2105_05446.modImqTruncTaylorMain` adopts the exact $h^2$ coefficient.
* Line 329: see `AdaptiveParametersAndRollouts.lean` for the repaired `modImqFdStep` algebraic
  substitution verified here to achieve $O(h^2)$ consistency.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter Asymptotics
open scoped Topology Nat

/-! ### 1. Classical Euler First-Order Consistency (``, Row 1) -/

/-- Uniform first-order local truncation error bound on `[a, b]` for classical forward Euler when
$u \in C^2([a, b])$ solves $u' = f(t, u)$ (``). -/
theorem abs_eulerLocalTruncError_le_of_contDiffOn
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 → |eulerLocalTruncError u f h t| ≤ C * |h| := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_taylor_div_sum_le_of_contDiffOn 1 hab hu
  refine ⟨C₂, hC₂0, fun t ht h hth hh ↦ ?_⟩
  rw [eulerLocalTruncError_apply, eulerNonautoStep_apply]
  simpa [taylor_sum_range_2 (hsol.derivWithin_eq hab ht)] using hC₂ t ht h hth hh

/-- Pointwise first-order consistency of classical forward Euler at $t$ when $u$ is $C^2$ at $t$
and $u'(t) = f(t, u(t))$ (``). -/
theorem eulerLocalTruncError_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    (fun h ↦ eulerLocalTruncError u f h t) =O[𝓝[≠] 0] id := by
  obtain ⟨δ, hδ, hu_on, hsol, hdrv, _⟩ := exists_ivp_nhds_of_contDiffAt 1 hu hderiv
  obtain ⟨C, hC0, hC⟩ := abs_eulerLocalTruncError_le_of_contDiffOn (by linarith) hu_on hsol
  rw [show (id : ℝ → ℝ) = fun h ↦ h ^ 1 by ext h; simp]
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, δ, hδ, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp hh
  have h1 := hC t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
  simpa only [eulerLocalTruncError_apply, eulerNonautoStep_apply, hdrv, pow_one] using h1

/-- Classical forward Euler is consistent for any $C^2$ solution with $u'(t) = f(t, u(t))$
(``). -/
theorem tendsto_eulerLocalTruncError_zero
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    Tendsto (fun h ↦ eulerLocalTruncError u f h t) (𝓝[≠] 0) (𝓝 0) :=
  (eulerLocalTruncError_isBigO hu hderiv).trans_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-! ### 2. Modified IMQ-RBF Euler Taylor Expansion and $O(h^2)$ Consistency (``)
-/

/-- Repaired third-order Taylor main part of `modImqLocalTruncError` (``):
$h(u \varepsilon^2 / 2 + u'' / 2) + h^2(u''' / 6 - u' \varepsilon^2 / 2)$. -/
noncomputable def modImqTruncTaylorMain (u u' u'' u''' epsSq h : ℝ) : ℝ :=
  h * (u * epsSq / 2 + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2)

/-- Definitional unfolding of `modImqTruncTaylorMain`. -/
theorem modImqTruncTaylorMain_def (u u' u'' u''' epsSq h : ℝ) :
    modImqTruncTaylorMain u u' u'' u''' epsSq h =
      h * (u * epsSq / 2 + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) := by rfl

/-- Evaluation formula for `modImqTruncTaylorMain`. -/
@[simp, grind =]
theorem modImqTruncTaylorMain_apply (u u' u'' u''' epsSq h : ℝ) :
    modImqTruncTaylorMain u u' u'' u''' epsSq h =
      h * (u * epsSq / 2 + u'' / 2) + h ^ 2 * (u''' / 6 - u' * epsSq / 2) := by rfl

private lemma modImq_split_ident_3 {uH u0 u1 u2 u3 e h : ℝ} (hh : h ≠ 0) :
    (uH - (1 - e * h ^ 2 / 2) * ((1 + e * h ^ 2) * h * u1 + u0)) / h -
        modImqTruncTaylorMain u0 u1 u2 u3 e h =
      (uH - (u0 + h * u1 + h ^ 2 * u2 / 2 + h ^ 3 * u3 / 6)) / h + h ^ 4 * (e ^ 2 * u1 / 2) := by
  rw [modImqTruncTaylorMain_apply]
  field_simp [hh]
  ring

/-- Uniform $O(h^3)$ Taylor remainder estimate for `modImqLocalTruncError` relative to
`modImqTruncTaylorMain` on `[a, b]` when $u \in C^4([a, b])$ (``, repaired). -/
theorem abs_modImqLocalTruncError_sub_taylorMain_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 4 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (E : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ epsSq h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 → |epsSq| ≤ E →
        |modImqLocalTruncError u f epsSq h t -
          modImqTruncTaylorMain (u t) (f t (u t))
            (iteratedDerivWithin 2 u (Set.Icc a b) t)
            (iteratedDerivWithin 3 u (Set.Icc a b) t) epsSq h| ≤ C * |h| ^ 3 := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := abs_taylor_div_sum_le_of_contDiffOn 3 hab hu
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  let E' := max E 0
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨C₄ + (b - a) * E' ^ 2 * M₁ / 2, by positivity, fun t ht epsSq h hth hh hE ↦ ?_⟩
  rw [modImqLocalTruncError_apply, modImqEulerStep_apply, modImq_split_ident_3 hh]
  have h1 : |(u (t + h) - (u t + h * f t (u t) +
      h ^ 2 * iteratedDerivWithin 2 u (Set.Icc a b) t / 2 +
      h ^ 3 * iteratedDerivWithin 3 u (Set.Icc a b) t / 6)) / h| ≤ C₄ * |h| ^ 3 := by
    simpa [taylor_sum_range_4 (hsol.derivWithin_eq hab ht)] using hC₄ t ht h hth hh
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have hesq : |epsSq| ^ 2 ≤ E' ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hE.trans (le_max_left _ _)) 2
  have h2 : |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| ≤ (b - a) * E' ^ 2 * M₁ / 2 * |h| ^ 3 := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 4 * (|epsSq| ^ 2 * |f t (u t)| / 2) =
          |h| * (|epsSq| ^ 2 * |f t (u t)| / 2) * |h| ^ 3 := by ring
      _ ≤ (b - a) * (E' ^ 2 * M₁ / 2) * |h| ^ 3 := by gcongr
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Pointwise asymptotic $O(h^3)$ Taylor expansion of `modImqLocalTruncError` relative to
`modImqTruncTaylorMain` as $h \to 0$ (``, repaired). -/
theorem modImqLocalTruncError_sub_taylorMain_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (epsSq : ℝ)
    (hu : ContDiffAt ℝ 4 u t) (hderiv : HasDerivAt u (f t (u t)) t) :
    (fun h ↦ modImqLocalTruncError u f epsSq h t -
      modImqTruncTaylorMain (u t) (f t (u t)) (iteratedDeriv 2 u t)
        (iteratedDeriv 3 u t) epsSq h) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
  obtain ⟨δ, hδ, hu_on, hsol, hdrv, hiter⟩ := exists_ivp_nhds_of_contDiffAt 3 hu hderiv
  obtain ⟨C, hC0, hC⟩ :=
    abs_modImqLocalTruncError_sub_taylorMain_le (by linarith) hu_on hsol |epsSq|
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, δ, hδ, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp hh
  have h1 := hC t ⟨by linarith, by linarith⟩ epsSq h ⟨by linarith, by linarith⟩ hne le_rfl
  simpa only [modImqLocalTruncError_apply, modImqEulerStep_apply, hdrv,
    hiter 2 (by omega), hiter 3 (by omega)] using h1

/-- Uniform second-order local truncation error bound on `[a, b]` for the modified IMQ-RBF Euler
scheme `modImqEulerStep` at $\varepsilon^2 = -u'' / u$ (``). -/
theorem abs_modImqLocalTruncError_opt2_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ δ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 →
        |modImqLocalTruncError u f
          (-iteratedDerivWithin 2 u (Set.Icc a b) t / u t) h t| ≤ C * |h| ^ 2 := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_taylor2_div_bound_on hab hu hsol
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  let E := M₂ / δ
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C₃ + M₁ * E / 2 + (b - a) ^ 2 * E ^ 2 * M₁ / 2, by positivity,
    fun t ht h hth hh ↦ ?_⟩
  have hut_ne : u t ≠ 0 := abs_pos.mp (hδ.trans_le (hbound t ht))
  set u'' := iteratedDerivWithin 2 u (Set.Icc a b) t
  set epsSq := -u'' / u t
  have heq : modImqLocalTruncError u f epsSq h t =
      -h ^ 2 * (f t (u t) * epsSq / 2) + h ^ 4 * (epsSq ^ 2 * f t (u t) / 2) +
        (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h := by
    rw [modImqLocalTruncError_apply, modImqEulerStep_apply]
    dsimp [epsSq]
    field_simp [hh, hut_ne]
    ring
  rw [heq]
  have h1 := hC₃ t ht h hth hh
  have h_eps : |epsSq| ≤ E := by
    dsimp [epsSq, E]
    rw [abs_div, abs_neg]
    exact div_le_div₀ hM₂0 (hM₂ t ht) hδ (hbound t ht)
  have hesq : |epsSq| ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_eps 2
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have hh2 : |h| ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_h 2
  have h2 : |-h ^ 2 * (f t (u t) * epsSq / 2)| ≤ M₁ * E / 2 * |h| ^ 2 := by
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 2 * (|f t (u t)| * |epsSq| / 2) ≤ |h| ^ 2 * (M₁ * E / 2) := by gcongr
      _ = _ := by ring
  have h3 : |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| ≤ (b - a) ^ 2 * E ^ 2 * M₁ / 2 * |h| ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 4 * (|epsSq| ^ 2 * |f t (u t)| / 2) =
          |h| ^ 2 * (|epsSq| ^ 2 * |f t (u t)| / 2) * |h| ^ 2 := by ring
      _ ≤ (b - a) ^ 2 * (E ^ 2 * M₁ / 2) * |h| ^ 2 := by gcongr
      _ = _ := by ring
  calc |-h ^ 2 * (f t (u t) * epsSq / 2) + h ^ 4 * (epsSq ^ 2 * f t (u t) / 2) +
        (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h|
      ≤ |-h ^ 2 * (f t (u t) * epsSq / 2) + h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| +
        |(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h| := abs_add_le _ _
    _ ≤ (|-h ^ 2 * (f t (u t) * epsSq / 2)| + |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)|) +
        |(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (C₃ + M₁ * E / 2 + (b - a) ^ 2 * E ^ 2 * M₁ / 2) * |h| ^ 2 := by linarith

/-- Pointwise second-order consistency of `modImqLocalTruncError` at
$\varepsilon^2 = -u''(t) / u(t)$ (``). -/
theorem modImqLocalTruncError_opt2_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ modImqLocalTruncError u f (-iteratedDeriv 2 u t / u t) h t) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, hu_on, hsol, hbound, hdrv, hiter⟩ :=
    exists_ivp_nhds_of_contDiffAt_ne_zero 2 hu hderiv hu0
  obtain ⟨C, hC0, hC⟩ := abs_modImqLocalTruncError_opt2_le (by linarith) hu_on hsol
    (by positivity : 0 < |u t| / 2) hbound
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, δ, hδ, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp hh
  have h1 := hC t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
  simpa only [modImqLocalTruncError_apply, modImqEulerStep_apply, hdrv,
    hiter 2 (by omega)] using h1

/-! ### 3. MQ and Gaussian Table 1 Second-Order Consistency (``, Rows 2–3) -/

/-- Uniform second-order local truncation error bound on `[a, b]` for the adaptive MQ-RBF Euler
method with optimal shape parameter $\varepsilon^2 = u'' / u$ when $\lvert u \rvert \ge \delta > 0$
(``). -/
theorem abs_mqLocalTruncError_opt2_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ δ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 →
        |mqLocalTruncError u f (iteratedDerivWithin 2 u (Set.Icc a b) t / u t) h t| ≤
          C * |h| ^ 2 := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_taylor2_div_bound_on hab hu hsol
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  refine ⟨C₃ + M₁ * (M₂ / δ) / 2, by positivity, fun t ht h hth hh ↦ ?_⟩
  have hut_ne : u t ≠ 0 := abs_pos.mp (hδ.trans_le (hbound t ht))
  set u'' := iteratedDerivWithin 2 u (Set.Icc a b) t
  have heq : mqLocalTruncError u f (u'' / u t) h t =
      -h ^ 2 * (f t (u t) * (u'' / u t) / 2) +
        (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h := by
    rw [mqLocalTruncError_apply, mqEulerStep_apply]
    field_simp [hh, hut_ne]
    ring
  rw [heq]
  have h1 := hC₃ t ht h hth hh
  have h_eps : |u'' / u t| ≤ M₂ / δ := by
    rw [abs_div]
    exact div_le_div₀ hM₂0 (hM₂ t ht) hδ (hbound t ht)
  have h_u1 : |f t (u t)| ≤ M₁ := by
    simpa [iteratedDerivWithin_one, hsol.derivWithin_eq hab ht] using hM₁ t ht
  have h2 : |-h ^ 2 * (f t (u t) * (u'' / u t) / 2)| ≤ M₁ * (M₂ / δ) / 2 * |h| ^ 2 := by
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 2 * (|f t (u t)| * |u'' / u t| / 2) ≤ |h| ^ 2 * (M₁ * (M₂ / δ) / 2) := by gcongr
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Pointwise second-order consistency of the adaptive MQ-RBF Euler method at
$\varepsilon^2 = u''(t) / u(t)$ (``). -/
theorem mqLocalTruncError_opt2_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ mqLocalTruncError u f (iteratedDeriv 2 u t / u t) h t) =O[𝓝[≠] 0]
      (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, hu_on, hsol, hbound, hdrv, hiter⟩ :=
    exists_ivp_nhds_of_contDiffAt_ne_zero 2 hu hderiv hu0
  obtain ⟨C, hC0, hC⟩ := abs_mqLocalTruncError_opt2_le (by linarith) hu_on hsol
    (by positivity : 0 < |u t| / 2) hbound
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, δ, hδ, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp hh
  have h1 := hC t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
  simpa only [mqLocalTruncError_apply, mqEulerStep_apply, hdrv, hiter 2 (by omega)] using h1

/-- Uniform second-order local truncation error bound on `[a, b]` for the adaptive Gaussian-RBF
Euler method with optimal shape parameter $\varepsilon^2 = -u'' / (2 u)$ when
$\lvert u \rvert \ge \delta > 0$ (``). -/
theorem abs_gaussianLocalTruncError_opt2_le
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {a b u₀ δ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ h : ℝ,
      t + h ∈ Set.Icc a b → h ≠ 0 →
        |(-iteratedDerivWithin 2 u (Set.Icc a b) t / (2 * u t)) * h ^ 2| ≤ 1 / 2 →
          |gaussianLocalTruncError u f
            (-iteratedDerivWithin 2 u (Set.Icc a b) t / (2 * u t)) h t| ≤ C * |h| ^ 2 := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_taylor2_div_bound_on hab hu hsol
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  let E := M₂ / (2 * δ)
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C₃ + M₀ * E ^ 2 * (b - a), by positivity, fun t ht h hth hh hs ↦ ?_⟩
  have hut_ne : u t ≠ 0 := abs_pos.mp (hδ.trans_le (hbound t ht))
  set u'' := iteratedDerivWithin 2 u (Set.Icc a b) t
  set epsSq := -u'' / (2 * u t)
  have heq : gaussianLocalTruncError u f epsSq h t =
      (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u'' / 2)) / h -
        (u t / h) * (Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2)) := by
    rw [gaussianLocalTruncError_apply, gaussianEulerStep_apply,
      show -epsSq * h ^ 2 = -(epsSq * h ^ 2) by ring]
    dsimp [epsSq]
    field_simp [hh, hut_ne]
    ring
  rw [heq]
  have h1 := hC₃ t ht h hth hh
  have h_u0 : |u t| ≤ M₀ := by simpa [iteratedDerivWithin_zero] using hM₀ t ht
  have h_eps : |epsSq| ≤ E := by
    dsimp [epsSq, E]
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div₀ hM₂0 (hM₂ t ht) (by positivity) (by gcongr; exact hbound t ht)
  have hesq : epsSq ^ 2 ≤ E ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h_eps 2
  have h_h : |h| ≤ b - a := abs_le.mpr ⟨by linarith [ht.2, hth.1], by linarith [ht.1, hth.2]⟩
  have h2 : |(u t / h) * (Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2))| ≤
      M₀ * E ^ 2 * (b - a) * |h| ^ 2 := by
    rw [abs_mul, abs_div]
    have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
    calc (|u t| / |h|) * |Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2)|
        ≤ (M₀ / |h|) * (epsSq * h ^ 2) ^ 2 :=
          mul_le_mul (by gcongr) (abs_exp_neg_sub_one_sub_le hs) (abs_nonneg _)
            (div_nonneg hM₀0 (abs_nonneg _))
      _ = M₀ * epsSq ^ 2 * |h| * |h| ^ 2 := by rw [mul_pow, ← sq_abs h]; field_simp [hne]
      _ ≤ M₀ * E ^ 2 * (b - a) * |h| ^ 2 := by gcongr
  exact (abs_sub _ _).trans (by linarith)

/-- Pointwise second-order consistency of the adaptive Gaussian-RBF Euler method at
$\varepsilon^2 = -u''(t) / (2 u(t))$ (``). -/
theorem gaussianLocalTruncError_opt2_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : HasDerivAt u (f t (u t)) t) (hu0 : u t ≠ 0) :
    (fun h ↦ gaussianLocalTruncError u f (-iteratedDeriv 2 u t / (2 * u t)) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, hu_on, hsol, hbound, hdrv, hiter⟩ :=
    exists_ivp_nhds_of_contDiffAt_ne_zero 2 hu hderiv hu0
  obtain ⟨C, hC0, hC⟩ := abs_gaussianLocalTruncError_opt2_le (by linarith) hu_on hsol
    (by positivity : 0 < |u t| / 2) hbound
  let epsSq := -iteratedDeriv 2 u t / (2 * u t)
  obtain ⟨_, _, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto
    (epsSq := fun _ ↦ epsSq) (L := epsSq) tendsto_const_nhds
  refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, min δ δ₁, lt_min hδ hδ₁, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp (hh.trans (min_le_left _ _))
  have h1 := hC t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
    (by simpa only [hiter 2 (by omega)] using (heps h hne (hh.trans (min_le_right _ _))).2)
  simpa only [gaussianLocalTruncError_apply, gaussianEulerStep_apply, hdrv,
    hiter 2 (by omega)] using h1

/-! ### 4. Backward-Difference $O(h^2)$ Consistency (Table 1 & Section 3.1 lines 325, 329) -/

/-- Backward-difference approximation $(f(t, u(t)) - f(t - h, u(t - h))) / h$ to $u''(t)$ is
$O(h)$ accurate as $h \to 0$ along $\mathcal{N}[\ne] 0$ when $u$ is $C^3$ at $t$ and
$u'(s) = f(s, u(s))$ on a neighborhood of $t$ (Table 1, Section 3.1). -/
theorem backwardDiff_sub_iteratedDeriv_two_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) :
    (fun h ↦ (f t (u t) - f (t - h) (u (t - h))) / h - iteratedDeriv 2 u t)
      =O[𝓝[≠] 0] (fun h ↦ h) := by
  obtain ⟨δ₀, hδ₀, hu_on, _, _, _⟩ := exists_ivp_nhds_of_contDiffAt 2 hu hderiv.self_of_nhds
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hderiv
  let δ := min δ₀ (r / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsub : Set.Icc (t - δ) (t + δ) ⊆ Set.Icc (t - δ₀) (t + δ₀) :=
    Set.Icc_subset_Icc (by linarith [min_le_left δ₀ (r / 2)])
      (by linarith [min_le_left δ₀ (r / 2)])
  have hab : t - δ < t + δ := by linarith
  have hu_on' : ContDiffOn ℝ 3 u (Set.Icc (t - δ) (t + δ)) := hu_on.mono hsub
  have hv_on :
      ContDiffOn ℝ 2 (derivWithin u (Set.Icc (t - δ) (t + δ))) (Set.Icc (t - δ) (t + δ)) :=
    hu_on'.derivWithin (uniqueDiffOn_Icc hab) (m := 2) (by norm_num)
  obtain ⟨C, hC0, hC⟩ := abs_taylor_div_sum_le_of_contDiffOn 1 hab hv_on
  have hmem_ball : ∀ y ∈ Set.Icc (t - δ) (t + δ), y ∈ Metric.ball t r := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδr : δ ≤ r / 2 := min_le_right _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hv_eq : ∀ y ∈ Set.Icc (t - δ) (t + δ),
      derivWithin u (Set.Icc (t - δ) (t + δ)) y = f y (u y) := fun y hy ↦
    ((hr (hmem_ball y hy)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab y hy)
  have ht_mem : t ∈ Set.Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hfeq : derivWithin u (Set.Icc (t - δ) (t + δ)) =ᶠ[𝓝 t] deriv u := by
    refine Filter.eventually_of_mem
      (Icc_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ)) fun y hy ↦ ?_
    rw [hv_eq y hy, (hr (hmem_ball y hy)).deriv]
  have hdrv2 : derivWithin (derivWithin u (Set.Icc (t - δ) (t + δ)))
      (Set.Icc (t - δ) (t + δ)) t = iteratedDeriv 2 u t := by
    have hv_diff : DifferentiableAt ℝ (derivWithin u (Set.Icc (t - δ) (t + δ))) t :=
      ((hv_on.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le
        (by norm_num)).differentiableAt_one
    rw [(hv_diff.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht_mem),
      hfeq.deriv_eq]
    simp [iteratedDeriv_succ]
  have hres : (fun h ↦ (f t (u t) - f (t - h) (u (t - h))) / h - iteratedDeriv 2 u t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 1) := by
    refine isBigO_nhdsWithin_ne_zero_of_bound ⟨C, hC0, δ, hδ, fun h hne hh ↦ ?_⟩
    have hh_le := abs_le.mp hh
    have hth : t + (-h) ∈ Set.Icc (t - δ) (t + δ) :=
      ⟨by linarith [hh_le.2], by linarith [hh_le.1]⟩
    have h1 := hC t ht_mem (-h) hth (neg_ne_zero.mpr hne)
    rw [taylor_sum_range_2 hdrv2, hv_eq t ht_mem, hv_eq (t + (-h)) hth] at h1
    have hlhs : (f (t + -h) (u (t + -h)) - (f t (u t) + -h * iteratedDeriv 2 u t)) / -h =
        (f t (u t) - f (t - h) (u (t - h))) / h - iteratedDeriv 2 u t := by
      rw [show t + -h = t - h by ring]
      field_simp [hne]
      ring
    rw [hlhs, abs_neg, pow_one] at h1
    simpa only [pow_one] using h1
  simpa only [pow_one] using hres

private lemma fd_param_setup {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ} (c : ℝ)
    (hu : ContDiffAt ℝ 3 u t) (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) :
    ∃ δ > 0, ∃ C₃ ≥ 0, ∃ E ≥ 0, ∃ C_e ≥ 0,
      ∀ h : ℝ, h ≠ 0 → |h| ≤ δ →
        |(u (t + h) - (u t + h * f t (u t) + h ^ 2 * iteratedDeriv 2 u t / 2)) / h| ≤
          C₃ * |h| ^ 2 ∧
        |c * (f t (u t) - f (t - h) (u (t - h))) / (h * u t)| ≤ E ∧
        |c * (f t (u t) - f (t - h) (u (t - h))) / (h * u t) * h ^ 2| ≤ 1 / 2 ∧
        |c * (f t (u t) - f (t - h) (u (t - h))) / (h * u t) -
          c * iteratedDeriv 2 u t / u t| ≤ C_e * |h| ∧ |h| ≤ 1 := by
  let epsSq : ℝ → ℝ := fun h ↦ c * (f t (u t) - f (t - h) (u (t - h))) / (h * u t)
  let L : ℝ := c * iteratedDeriv 2 u t / u t
  have h_bd := backwardDiff_sub_iteratedDeriv_two_isBigO hu hderiv
  have h_eps : (fun h ↦ epsSq h - L) =O[𝓝[≠] 0] (fun h ↦ h) := by
    have heq : (fun h ↦ epsSq h - L) =
        fun h ↦ (c / u t) * ((f t (u t) - f (t - h) (u (t - h))) / h - iteratedDeriv 2 u t) := by
      ext h
      simp only [epsSq, L]
      rw [← div_div]
      ring
    rw [heq]
    exact h_bd.const_mul_left (c / u t)
  have htend : Tendsto epsSq (𝓝[≠] 0) (𝓝 L) := by
    have h0 : Tendsto (fun h ↦ epsSq h - L) (𝓝[≠] 0) (𝓝 0) :=
      h_eps.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using h0.add (tendsto_const_nhds (x := L))
  obtain ⟨δ₀, hδ₀, hu_on, hsol, hdrv, hiter⟩ :=
    exists_ivp_nhds_of_contDiffAt 2 hu hderiv.self_of_nhds
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_taylor2_div_bound_on (by linarith) hu_on hsol
  obtain ⟨E, hE0, δ₁, hδ₁, heps⟩ := eventually_small_and_bounded_of_tendsto htend
  obtain ⟨C, hC_ev⟩ := h_eps.bound
  rw [eventually_nhdsWithin_iff] at hC_ev
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hC_ev
  refine ⟨min δ₀ (min δ₁ (min (r / 2) 1)), by positivity, C₃, hC₃0, E, hE0, max C 0,
    le_max_right _ _, fun h hne hh ↦ ?_⟩
  have hh0 := abs_le.mp (hh.trans (min_le_left _ _))
  have h1 := hC₃ t ⟨by linarith, by linarith⟩ h ⟨by linarith, by linarith⟩ hne
  simp only [hdrv, hiter 2 (by omega)] at h1
  obtain ⟨hE_le, hs_le⟩ := heps h hne (hh.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hball : h ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have hle := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hCe := hr hball hne
  simp only [Real.norm_eq_abs] at hCe
  exact ⟨h1, hE_le, hs_le, hCe.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

private lemma imq_fd_split_ident {uH u0 u1 u2 e h r invr : ℝ} (hu0 : u0 ≠ 0) (hh : h ≠ 0) :
    (uH - (r * h * u1 + u0 * invr)) / h =
      h * u0 * (e - (-u2 / u0)) / 2 + (uH - (u0 + h * u1 + h ^ 2 * u2 / 2)) / h -
        u1 * (r - 1) - (u0 / h) * (invr - (1 - e * h ^ 2 / 2)) := by
  field_simp [hu0, hh]
  ring

/-- Second-order consistency of `imqLocalTruncError` using the backward-difference shape parameter
`imqFdParam` (``, Section 3.1 line 325). -/
theorem imqLocalTruncError_fd_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t)
    (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) (hu0 : u t ≠ 0) :
    (fun h ↦ imqLocalTruncError u f
      (imqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, C₃, hC₃0, E, hE0, C_e, hCe0, hbd⟩ := fd_param_setup (-1) hu hderiv
  refine isBigO_nhdsWithin_ne_zero_of_bound
    ⟨C₃ + |u t| * C_e / 2 + |f t (u t)| * E + (7 / 4) * |u t| * E ^ 2,
      by positivity, δ, hδ, fun h hne hh ↦ ?_⟩
  obtain ⟨h1, hE_le, hs_le, hCe_le, hh_one⟩ := hbd h hne hh
  have heps_eq : (-1 : ℝ) * (f t (u t) - f (t - h) (u (t - h))) / (h * u t) =
      imqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t) := by
    rw [imqFdParam_apply]; ring
  rw [heps_eq] at hE_le hs_le hCe_le
  set epsSq := imqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)
  rw [imqLocalTruncError_split_eq u f epsSq h t hs_le,
    imq_fd_split_ident (u2 := iteratedDeriv 2 u t) (e := epsSq) hu0 hne]
  have h0 : |h * u t * (epsSq - (-iteratedDeriv 2 u t / u t)) / 2| ≤
      (|u t| * C_e / 2) * |h| ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| * |u t| * |epsSq - (-iteratedDeriv 2 u t / u t)| / 2
        ≤ |h| * |u t| * (C_e * |h|) / 2 := by
          gcongr
          simpa only [show (-1 : ℝ) * iteratedDeriv 2 u t / u t =
            -iteratedDeriv 2 u t / u t by ring] using hCe_le
      _ = (|u t| * C_e / 2) * |h| ^ 2 := by ring
  have hesq : epsSq ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs epsSq]; exact pow_le_pow_left₀ (abs_nonneg _) hE_le 2
  have h2 : |f t (u t) * (Real.sqrt (1 + epsSq * h ^ 2) - 1)| ≤ |f t (u t)| * E * |h| ^ 2 := by
    rw [abs_mul]
    calc |f t (u t)| * |Real.sqrt (1 + epsSq * h ^ 2) - 1|
        ≤ |f t (u t)| * |epsSq * h ^ 2| :=
          mul_le_mul_of_nonneg_left (abs_sqrt_one_add_sub_one_le hs_le) (abs_nonneg _)
      _ = |f t (u t)| * |epsSq| * |h| ^ 2 := by rw [abs_mul, abs_pow]; ring
      _ ≤ |f t (u t)| * E * |h| ^ 2 := by gcongr
  have h3 : |(u t / h) * ((Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - (1 - epsSq * h ^ 2 / 2))| ≤
      ((7 / 4) * |u t| * E ^ 2) * |h| ^ 2 := by
    rw [abs_mul, abs_div]
    have hne' : |h| ≠ 0 := abs_ne_zero.mpr hne
    calc (|u t| / |h|) * |(Real.sqrt (1 + epsSq * h ^ 2))⁻¹ - (1 - epsSq * h ^ 2 / 2)|
        ≤ (|u t| / |h|) * ((7 / 4) * (epsSq * h ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_inv_sqrt_one_add_sub_taylor1_le hs_le) (by positivity)
      _ = ((7 / 4) * |u t| * epsSq ^ 2) * |h| * |h| ^ 2 := by
          rw [mul_pow, ← sq_abs h]; field_simp [hne']
      _ ≤ ((7 / 4) * |u t| * E ^ 2) * 1 * |h| ^ 2 := by gcongr
      _ = _ := by ring
  exact (abs_sub_sub_le ((abs_add_le _ _).trans (add_le_add h0 h1)) h2 h3).trans_eq (by ring)

/-- Second-order consistency of the backward-difference modified IMQ-RBF Euler step `modImqFdStep`
(Section 3.1 line 329, repaired). -/
theorem modImqFdStep_localTruncError_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t)
    (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) (hu0 : u t ≠ 0) :
    (fun h ↦ (u (t + h) -
      modImqFdStep (f (t - h) (u (t - h))) (f t (u t)) h (u t)) / h)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, C₃, hC₃0, E, hE0, C_e, hCe0, hbd⟩ := fd_param_setup (-1) hu hderiv
  refine isBigO_nhdsWithin_ne_zero_of_bound
    ⟨C₃ + |u t| * C_e / 2 + |f t (u t)| * E / 2 + E ^ 2 * |f t (u t)| / 2,
      by positivity, δ, hδ, fun h hne hh ↦ ?_⟩
  obtain ⟨h1, hE_le, _, hCe_le, hh_one⟩ := hbd h hne hh
  have heps_eq : (-1 : ℝ) * (f t (u t) - f (t - h) (u (t - h))) / (h * u t) =
      imqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t) := by
    rw [imqFdParam_apply]; ring
  rw [heps_eq] at hE_le hCe_le
  set epsSq := imqFdParam (f (t - h) (u (t - h))) (f t (u t)) h (u t)
  set u2 := iteratedDeriv 2 u t
  have heq : (u (t + h) - modImqFdStep (f (t - h) (u (t - h))) (f t (u t)) h (u t)) / h =
      (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h +
        h * u t * (epsSq - (-u2 / u t)) / 2 -
        h ^ 2 * (epsSq * f t (u t) / 2) + h ^ 4 * (epsSq ^ 2 * f t (u t) / 2) := by
    rw [← modImqFdStep_eq f (t - h) (u (t - h)) t (u t) hne hu0, modImqEulerStep_apply]
    field_simp [hne, hu0]; ring
  rw [heq]
  have h0 : |h * u t * (epsSq - (-u2 / u t)) / 2| ≤ (|u t| * C_e / 2) * |h| ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| * |u t| * |epsSq - (-u2 / u t)| / 2 ≤ |h| * |u t| * (C_e * |h|) / 2 := by
          gcongr; simpa only [show (-1 : ℝ) * u2 / u t = -u2 / u t by ring] using hCe_le
      _ = (|u t| * C_e / 2) * |h| ^ 2 := by ring
  have h2 : |h ^ 2 * (epsSq * f t (u t) / 2)| ≤ (|f t (u t)| * E / 2) * |h| ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 2 * (|epsSq| * |f t (u t)| / 2) ≤ |h| ^ 2 * (E * |f t (u t)| / 2) := by gcongr
      _ = _ := by ring
  have hesq : |epsSq| ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE_le 2
  have hh2 : |h| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hh_one 2
  have h3 : |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| ≤ (E ^ 2 * |f t (u t)| / 2) * |h| ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 4 * (|epsSq| ^ 2 * |f t (u t)| / 2) =
          |h| ^ 2 * (|epsSq| ^ 2 * |f t (u t)| / 2) * |h| ^ 2 := by ring
      _ ≤ 1 * (E ^ 2 * |f t (u t)| / 2) * |h| ^ 2 := by gcongr
      _ = _ := by ring
  calc |(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h +
        h * u t * (epsSq - (-u2 / u t)) / 2 -
        h ^ 2 * (epsSq * f t (u t) / 2) + h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)|
      ≤ |(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h +
          h * u t * (epsSq - (-u2 / u t)) / 2 - h ^ 2 * (epsSq * f t (u t) / 2)| +
        |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| := abs_add_le _ _
    _ ≤ (|(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h +
          h * u t * (epsSq - (-u2 / u t)) / 2| + |h ^ 2 * (epsSq * f t (u t) / 2)|) +
        |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| := by gcongr; exact abs_sub _ _
    _ ≤ (|(u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h| +
          |h * u t * (epsSq - (-u2 / u t)) / 2| + |h ^ 2 * (epsSq * f t (u t) / 2)|) +
        |h ^ 4 * (epsSq ^ 2 * f t (u t) / 2)| := by gcongr; exact abs_add_le _ _
    _ ≤ (C₃ + |u t| * C_e / 2 + |f t (u t)| * E / 2 + E ^ 2 * |f t (u t)| / 2) * |h| ^ 2 := by
        linarith

/-- Second-order consistency of `mqLocalTruncError` using the Table 1 backward-difference shape
parameter $(f_n - f_{n-1}) / (h u_n)$ (``, Row 2). -/
theorem mqLocalTruncError_fd_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t)
    (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) (hu0 : u t ≠ 0) :
    (fun h ↦ mqLocalTruncError u f
      ((f t (u t) - f (t - h) (u (t - h))) / (h * u t)) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, C₃, hC₃0, E, hE0, C_e, hCe0, hbd⟩ := fd_param_setup 1 hu hderiv
  refine isBigO_nhdsWithin_ne_zero_of_bound
    ⟨C₃ + |u t| * C_e / 2 + |f t (u t)| * E / 2, by positivity, δ, hδ, fun h hne hh ↦ ?_⟩
  obtain ⟨h1, hE_le, _, hCe_le, _⟩ := hbd h hne hh
  simp only [one_mul] at hE_le hCe_le
  set epsSq := (f t (u t) - f (t - h) (u (t - h))) / (h * u t)
  set u2 := iteratedDeriv 2 u t
  have heq : mqLocalTruncError u f epsSq h t =
      (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h -
        h * u t * (epsSq - u2 / u t) / 2 - h ^ 2 * (epsSq * f t (u t) / 2) := by
    rw [mqLocalTruncError_apply, mqEulerStep_apply]
    field_simp [hne, hu0]; ring
  rw [heq]
  have h0 : |h * u t * (epsSq - u2 / u t) / 2| ≤ (|u t| * C_e / 2) * |h| ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| * |u t| * |epsSq - u2 / u t| / 2 ≤ |h| * |u t| * (C_e * |h|) / 2 := by gcongr
      _ = (|u t| * C_e / 2) * |h| ^ 2 := by ring
  have h2 : |h ^ 2 * (epsSq * f t (u t) / 2)| ≤ (|f t (u t)| * E / 2) * |h| ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |h| ^ 2 * (|epsSq| * |f t (u t)| / 2) ≤ |h| ^ 2 * (E * |f t (u t)| / 2) := by gcongr
      _ = _ := by ring
  exact (abs_sub_sub_le h1 h0 h2).trans_eq (by ring)

/-- Second-order consistency of `gaussianLocalTruncError` using the Table 1 backward-difference
shape parameter $-(f_n - f_{n-1}) / (2 h u_n)$ (``, Row 3). -/
theorem gaussianLocalTruncError_fd_isBigO
    {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t)
    (hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt u (f s (u s)) s) (hu0 : u t ≠ 0) :
    (fun h ↦ gaussianLocalTruncError u f
      (-(f t (u t) - f (t - h) (u (t - h))) / (2 * h * u t)) h t)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 2) := by
  obtain ⟨δ, hδ, C₃, hC₃0, E, hE0, C_e, hCe0, hbd⟩ := fd_param_setup (-1 / 2) hu hderiv
  refine isBigO_nhdsWithin_ne_zero_of_bound
    ⟨C₃ + |u t| * C_e + |u t| * E ^ 2, by positivity, δ, hδ, fun h hne hh ↦ ?_⟩
  obtain ⟨h1, hE_le, hs_le, hCe_le, hh_one⟩ := hbd h hne hh
  have heps_eq : (-1 / 2 : ℝ) * (f t (u t) - f (t - h) (u (t - h))) / (h * u t) =
      -(f t (u t) - f (t - h) (u (t - h))) / (2 * h * u t) := by ring
  rw [heps_eq] at hE_le hs_le hCe_le
  set epsSq := -(f t (u t) - f (t - h) (u (t - h))) / (2 * h * u t)
  set u2 := iteratedDeriv 2 u t
  have heq : gaussianLocalTruncError u f epsSq h t =
      (u (t + h) - (u t + h * f t (u t) + h ^ 2 * u2 / 2)) / h +
        h * u t * (epsSq - (-u2 / (2 * u t))) -
        (u t / h) * (Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2)) := by
    rw [gaussianLocalTruncError_apply, gaussianEulerStep_apply,
      show -epsSq * h ^ 2 = -(epsSq * h ^ 2) by ring]
    field_simp [hne, hu0]; ring
  rw [heq]
  have h0 : |h * u t * (epsSq - (-u2 / (2 * u t)))| ≤ (|u t| * C_e) * |h| ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |h| * |u t| * |epsSq - (-u2 / (2 * u t))| ≤ |h| * |u t| * (C_e * |h|) := by
          gcongr
          simpa only [show (-1 / 2 : ℝ) * u2 / u t = -u2 / (2 * u t) by ring] using hCe_le
      _ = (|u t| * C_e) * |h| ^ 2 := by ring
  have hesq : epsSq ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs epsSq]; exact pow_le_pow_left₀ (abs_nonneg _) hE_le 2
  have h2 : |(u t / h) * (Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2))| ≤
      (|u t| * E ^ 2) * |h| ^ 2 := by
    rw [abs_mul, abs_div]
    have hne' : |h| ≠ 0 := abs_ne_zero.mpr hne
    calc (|u t| / |h|) * |Real.exp (-(epsSq * h ^ 2)) - (1 - epsSq * h ^ 2)|
        ≤ (|u t| / |h|) * (epsSq * h ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_sub_le hs_le) (by positivity)
      _ = (|u t| * epsSq ^ 2) * |h| * |h| ^ 2 := by rw [mul_pow, ← sq_abs h]; field_simp [hne']
      _ ≤ (|u t| * E ^ 2) * 1 * |h| ^ 2 := by gcongr
      _ = _ := by ring
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h0)) h2)).trans_eq
    (by ring)

/-! ### 5. Non-Vacuity Sanity Check -/

/-- Non-vacuity sanity check on $u(t) = e^t$ solving $u' = u$ at $t = 0$: verifies classical Euler
$O(h)$ consistency, optimal $O(h^2)$ consistency for modified IMQ/MQ/Gaussian, backward-difference
$O(h^2)$ consistency for IMQ and `modImqFdStep`, and the `` line 316 erratum. -/
theorem exp_table_one_and_modified_sanity :
    IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ eulerLocalTruncError Real.exp (fun _ y ↦ y) h 0) (𝓝[≠] 0) (𝓝 0) ∧
      (fun h ↦ modImqLocalTruncError Real.exp (fun _ y ↦ y) (-1) h 0) =O[𝓝[≠] 0]
        (fun h ↦ h ^ 2) ∧
      (fun h ↦ mqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0) =O[𝓝[≠] 0] (fun h ↦ h ^ 2) ∧
      (fun h ↦ gaussianLocalTruncError Real.exp (fun _ y ↦ y) (-1 / 2) h 0) =O[𝓝[≠] 0]
        (fun h ↦ h ^ 2) ∧
      (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqFdParam (Real.exp (0 - h)) (Real.exp 0) h (Real.exp 0)) h 0) =O[𝓝[≠] 0]
        (fun h ↦ h ^ 2) ∧
      (∀ h : ℝ,
        (h * (1 * (-1) / 2 + 1 / 2) + h ^ 2 * (1 * (-1) / 2 + 1 / 6)) -
          modImqTruncTaylorMain 1 1 1 1 (-1) h = -h ^ 2) := by
  have hsol : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hcont3 : ContDiffAt ℝ 3 Real.exp 0 := (Real.contDiff_exp (n := 3)).contDiffAt
  have hderiv : HasDerivAt Real.exp (Real.exp 0) 0 := Real.hasDerivAt_exp 0
  have hderiv_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt Real.exp (Real.exp s) s :=
    Filter.Eventually.of_forall Real.hasDerivAt_exp
  have hiter2 : iteratedDeriv 2 Real.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
  have hmimq :=
    modImqLocalTruncError_opt2_isBigO (f := fun _ y ↦ y) hcont3 hderiv (Real.exp_pos 0).ne'
  have hmq := mqLocalTruncError_opt2_isBigO (f := fun _ y ↦ y) hcont3 hderiv (Real.exp_pos 0).ne'
  have hgauss :=
    gaussianLocalTruncError_opt2_isBigO (f := fun _ y ↦ y) hcont3 hderiv (Real.exp_pos 0).ne'
  have hfd := imqLocalTruncError_fd_isBigO (f := fun _ y ↦ y) hcont3 hderiv_ev (Real.exp_pos 0).ne'
  simp only [Real.exp_zero, hiter2, div_one, mul_one] at hmimq hmq hgauss
  refine ⟨hsol, tendsto_eulerLocalTruncError_zero (f := fun _ y ↦ y)
    (hcont3.of_le (by norm_num)) hderiv, hmimq, hmq, hgauss, hfd, fun h ↦ ?_⟩
  simp [modImqTruncTaylorMain_apply]
  ring

end Papers.arxiv_2105_05446
