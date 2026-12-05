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

public import Papers.arxiv_2105_05446.ImqOptimalConsistency
public import Papers.arxiv_2105_05446.IqOptimalConsistency
public import Papers.arxiv_2105_05446.RbfConvergence

/-!
# End-to-End $O(h^2)$ Global Convergence (`arXiv:2105.05446`)

This module unites the Section 3 optimal second-order local truncation error bounds
(`ImqOptimalConsistency`, `IqOptimalConsistency`) with the Section 4 discrete Grönwall global
convergence bounds (`RbfConvergence`) from Samala Rathan and Deepit Shah, *Construction and
comparative study of Euler method with adaptive IQ and IMQ-RBFs* (`arXiv:2105.05446`,
`Adaptive-Euler.tex`):

1. **Global-Lipschitz $O(h^2)$ convergence**: uniform $O(h^2)$ global error bounds
   `imq_opt2_global_error_le` and `iq_opt2_global_error_le`, together with $N \to \infty$
   convergence `imq_opt2_tendsto_zero` and `iq_opt2_tendsto_zero` under the optimal C1
   shape-parameter schedules `imqParamC1` and `iqParamC1`.
2. **Tubular local-Lipschitz $O(h^2)$ convergence**: `imq_opt2_local_lipschitz_global_error_le`
   and `iq_opt2_local_lipschitz_global_error_le` on an $r$-tube $\lvert y - u(t) \rvert \le r$
   around the exact solution over $[a, b]$.
3. **Non-vacuity sanity check**: `exp_global_convergence_sanity` instantiates both global
   convergence theorems on the exponential IVP $u' = u$, $u(0) = 1$ over $[0, 1]$.

## Main declarations

* `Papers.arxiv_2105_05446.uniformGrid_step_pos`,
  `Papers.arxiv_2105_05446.eventually_div_le_pos`.
* `Papers.arxiv_2105_05446.imq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.iq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.imq_opt2_tendsto_zero`,
  `Papers.arxiv_2105_05446.iq_opt2_tendsto_zero`.
* `Papers.arxiv_2105_05446.imq_opt2_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.iq_opt2_local_lipschitz_global_error_le`.
* `Papers.arxiv_2105_05446.exp_global_convergence_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Sections 3–4: `imq_opt2_global_error_le`, `iq_opt2_global_error_le`, `imq_opt2_tendsto_zero`,
  `iq_opt2_tendsto_zero`, `imq_opt2_local_lipschitz_global_error_le`,
  `iq_opt2_local_lipschitz_global_error_le`.

## Formalization Notes

None beyond the Section 3–4 statement discrepancies documented in the imported modules.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Grid, Truncation, and Exponential Scaling Helpers -/

private lemma exists_bound_paramC1_on_Icc {u : ℝ → ℝ} {a b δ : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b)) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b,
      |imqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)| ≤ M ∧
      |iqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)| ≤ M / 2 := by
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab))
  refine ⟨max M₂ 0 / δ, by positivity, fun t ht ↦ ?_⟩
  have hut : u t ≠ 0 := abs_pos.mp (hδ.trans_le (hbound t ht))
  have hdiv : |iteratedDerivWithin 2 u (Set.Icc a b) t / u t| ≤ max M₂ 0 / δ := by
    rw [abs_div]
    exact div_le_div₀ (le_max_right M₂ 0)
      (by simpa [Real.norm_eq_abs] using (hM₂ t ht).trans (le_max_left M₂ 0))
      hδ (hbound t ht)
  refine ⟨by simpa [imqParamC1_of_ne_zero hut, neg_div, abs_neg] using hdiv, ?_⟩
  rw [iqParamC1_eq_half_imqParamC1, imqParamC1_of_ne_zero hut]
  simpa [abs_div, abs_neg, abs_two] using div_le_div_of_nonneg_right hdiv (by norm_num)

private lemma mul_sq_le_half_of_le_inv_sqrt {M h : ℝ} (hM : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh : h ≤ (Real.sqrt (2 * M + 1))⁻¹) : M * h ^ 2 ≤ 1 / 2 := by
  have hpos : 0 < 2 * M + 1 := by linarith
  have hsq : h ^ 2 ≤ (2 * M + 1)⁻¹ := calc
    h ^ 2 ≤ ((Real.sqrt (2 * M + 1))⁻¹) ^ 2 := pow_le_pow_left₀ hh0 hh 2
    _ = (2 * M + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hpos.le]
  calc M * h ^ 2 ≤ M * (2 * M + 1)⁻¹ := mul_le_mul_of_nonneg_left hsq hM
    _ = M / (2 * M + 1) := div_eq_mul_inv _ _
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos (by norm_num)]; linarith

/-- Positivity of the uniform grid step `(b - a) / N` when `a < b` and `N ≠ 0`. -/
theorem uniformGrid_step_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : N ≠ 0) :
    0 < (b - a) / (N : ℝ) :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))

/-- Eventually along `atTop`, `N ≠ 0` and `(b - a) / N ≤ h₀` for any `h₀ > 0`. -/
theorem eventually_div_le_pos {a b h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ (b - a) / (N : ℝ) ≤ h₀ := by
  have ht : Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ne_atTop 0, ht.eventually (Iic_mem_nhds hh₀)] with N hN hle
  exact ⟨hN, hle⟩

private lemma tendsto_const_mul_gridSq_zero (a b C : ℝ) :
    Tendsto (fun N : ℕ ↦ C * ((b - a) / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun N : ℕ ↦ (b - a) / (N : ℝ)) atTop (𝓝 0)).pow 2).const_mul C

private lemma exp_scale_le_const {a b Lf M c h h₀ Cτ err : ℝ}
    (hab : 0 ≤ b - a) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hhle : h ≤ h₀) (hCτ : 0 ≤ Cτ)
    (herr : err ≤ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * (b - a)) * (b - a) *
      (Cτ * h ^ 2)) :
    err ≤ Real.exp ((Lf + c * M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ *
      h ^ 2 := by
  have hrate :
      Lf + c * M * h + Lf * M * h ^ 2 / 2 ≤ Lf + c * M * h₀ + Lf * M * h₀ ^ 2 / 2 := by
    gcongr
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hab)
  calc err ≤ Real.exp ((Lf + c * M * h + Lf * M * h ^ 2 / 2) * (b - a)) * (b - a) *
        (Cτ * h ^ 2) := herr
    _ ≤ Real.exp ((Lf + c * M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) *
        (Cτ * h ^ 2) := by gcongr
    _ = Real.exp ((Lf + c * M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ *
        h ^ 2 := by ring

private lemma imq_opt2_trunc_bound_of_grid
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b δ Cτ M : ℝ} {N m j : ℕ}
    (hab : a < b) (hN : N ≠ 0) (hm : m ≤ N) (hj : j < m) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|)
    (hM : ∀ t ∈ Set.Icc a b,
      |imqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)| ≤ M)
    (hMh : M * ((b - a) / (N : ℝ)) ^ 2 ≤ 1 / 2)
    (hCτ : ∀ t ∈ Set.Icc a b, ∀ h : ℝ, t + h ∈ Set.Icc a b → h ≠ 0 →
      |(-iteratedDerivWithin 2 u (Set.Icc a b) t / u t) * h ^ 2| ≤ 1 / 2 →
      |imqLocalTruncError u f (-iteratedDerivWithin 2 u (Set.Icc a b) t / u t) h t| ≤
        Cτ * |h| ^ 2) :
    let h : ℝ := (b - a) / (N : ℝ)
    let epsSq : ℝ := imqParamC1 (u (uniformGrid a b N j))
      (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
    |imqLocalTruncError u f epsSq h (uniformGrid a b N j)| ≤ Cτ * h ^ 2 := by
  intro h epsSq
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hj_mem : uniformGrid a b N j ∈ Set.Icc a b :=
    uniformGrid_mem_Icc hab.le (hj.le.trans hm)
  have hj1_mem : uniformGrid a b N j + h ∈ Set.Icc a b := by
    rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le (Nat.le_trans hj hm)
  have hut : u (uniformGrid a b N j) ≠ 0 := abs_pos.mp (hδ.trans_le (hbound _ hj_mem))
  have hprod_le : |epsSq * h ^ 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_sq]
    exact (mul_le_mul_of_nonneg_right (hM _ hj_mem) (sq_nonneg h)).trans hMh
  have h1 := hCτ _ hj_mem h hj1_mem hh_pos.ne' (by rwa [← imqParamC1_of_ne_zero hut])
  rwa [← imqParamC1_of_ne_zero hut, abs_of_pos hh_pos] at h1

private lemma iq_opt2_trunc_bound_of_grid
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b Cτ h₁ : ℝ} {N m j : ℕ}
    (hab : a < b) (hN : N ≠ 0) (hm : m ≤ N) (hj : j < m) (hhle : (b - a) / (N : ℝ) ≤ h₁)
    (hCτ : ∀ t ∈ Set.Icc a b, ∀ {h : ℝ}, h ≠ 0 → |h| ≤ h₁ → t + h ∈ Set.Icc a b →
      |iqLocalTruncError u f
        (iqParamC1 (u t) (iteratedDerivWithin 2 u (Set.Icc a b) t)) h t| ≤ Cτ * |h| ^ 2) :
    let h : ℝ := (b - a) / (N : ℝ)
    let epsSq : ℝ := iqParamC1 (u (uniformGrid a b N j))
      (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
    |iqLocalTruncError u f epsSq h (uniformGrid a b N j)| ≤ Cτ * h ^ 2 := by
  intro h epsSq
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hj_mem : uniformGrid a b N j ∈ Set.Icc a b :=
    uniformGrid_mem_Icc hab.le (hj.le.trans hm)
  have hj1_mem : uniformGrid a b N j + h ∈ Set.Icc a b := by
    rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le (Nat.le_trans hj hm)
  have h1 := hCτ _ hj_mem hh_pos.ne' (by rwa [abs_of_pos hh_pos]) hj1_mem
  rwa [abs_of_pos hh_pos] at h1

/-! ### 2. End-to-End $O(h^2)$ Global Convergence Theorems -/

/-- End-to-end global-Lipschitz $O(h^2)$ convergence for the adaptive IMQ-RBF Euler method under
the optimal $O(h^2)$ shape-parameter schedule `imqParamC1` on $[a, b]$. -/
theorem imq_opt2_global_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N n : ℕ}, N ≠ 0 → n ≤ N → (b - a) / (N : ℝ) ≤ h₀ →
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      |u (uniformGrid a b N n) - paramEulerSeq (imqEulerStep f) epsSeq a h u₀ n| ≤
        C * h ^ 2 := by
  obtain ⟨Cτ, hCτ0, hCτ⟩ := abs_imqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M, hM0, hM⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let h₀ : ℝ := (Real.sqrt (2 * M + 1))⁻¹
  refine ⟨Real.exp ((Lf + M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ,
    by positivity, h₀, inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)),
    fun {N n} hN hn hhle ↦ ?_⟩
  intro h epsSeq
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hMh : M * h ^ 2 ≤ 1 / 2 := mul_sq_le_half_of_le_inv_sqrt hM0 hh_pos.le hhle
  have hglob := imq_paramEulerSeq_uniformGrid_global_error_le hab hN hn hLf hM0 (by positivity)
    hsol.init_eq (fun j hj ↦ (hM _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn))).1) hMh hf
    (fun j hj ↦ imq_opt2_trunc_bound_of_grid hab hN hn hj hδ hbound (fun t ht ↦ (hM t ht).1)
      hMh hCτ)
  simpa only [one_mul] using exp_scale_le_const (sub_nonneg.mpr hab.le) hLf hM0 zero_le_one
    hh_pos.le hhle hCτ0 (by simpa only [one_mul] using hglob)

/-- End-to-end global-Lipschitz $O(h^2)$ convergence for the adaptive IQ-RBF Euler method under
the optimal $O(h^2)$ shape-parameter schedule `iqParamC1` on $[a, b]$. -/
theorem iq_opt2_global_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N n : ℕ}, N ≠ 0 → n ≤ N → (b - a) / (N : ℝ) ≤ h₀ →
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      |u (uniformGrid a b N n) - paramEulerSeq (iqEulerStep f) epsSeq a h u₀ n| ≤
        C * h ^ 2 := by
  obtain ⟨Cτ, hCτ0, h₁, hh₁, hCτ⟩ := abs_iqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M', hM'0, hM'⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let M : ℝ := M' / 2
  let h₀ : ℝ := min h₁ (Real.sqrt (2 * M + 1))⁻¹
  refine ⟨Real.exp ((Lf + 2 * M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ,
    by positivity, h₀, lt_min hh₁ (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    fun {N n} hN hn hhle ↦ ?_⟩
  intro h epsSeq
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hMh : M * h ^ 2 ≤ 1 / 2 :=
    mul_sq_le_half_of_le_inv_sqrt (by positivity) hh_pos.le (hhle.trans (min_le_right _ _))
  have hglob := iq_paramEulerSeq_uniformGrid_global_error_le hab hN hn hLf (by positivity)
    (by positivity) hsol.init_eq
    (fun j hj ↦ (hM' _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn))).2) hMh hf
    (fun j hj ↦ iq_opt2_trunc_bound_of_grid hab hN hn hj (hhle.trans (min_le_left _ _)) hCτ)
  exact exp_scale_le_const (sub_nonneg.mpr hab.le) hLf (by positivity) (by norm_num) hh_pos.le
    hhle hCτ0 hglob

/-- Global convergence as $N \to \infty$ for the adaptive IMQ-RBF Euler method under `imqParamC1`
on $[a, b]$ with globally Lipschitz $f$ along any index sequence $n_N \le N$. -/
theorem imq_opt2_tendsto_zero {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ} {n : ℕ → ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (hn : ∀ N, n N ≤ N) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      |u (uniformGrid a b N (n N)) -
        paramEulerSeq (imqEulerStep f) epsSeq a h u₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, _, hh₀, hbd⟩ := imq_opt2_global_error_le hab hu hsol hδ hbound hLf hf
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_gridSq_zero a b C)
  filter_upwards [eventually_div_le_pos (a := a) (b := b) hh₀] with N ⟨hN, hle⟩
  exact hbd hN (hn N) hle

/-- Global convergence as $N \to \infty$ for the adaptive IQ-RBF Euler method under `iqParamC1`
on $[a, b]$ with globally Lipschitz $f$ along any index sequence $n_N \le N$. -/
theorem iq_opt2_tendsto_zero {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ} {n : ℕ → ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (hn : ∀ N, n N ≤ N) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      |u (uniformGrid a b N (n N)) -
        paramEulerSeq (iqEulerStep f) epsSeq a h u₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, _, hh₀, hbd⟩ := iq_opt2_global_error_le hab hu hsol hδ hbound hLf hf
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_gridSq_zero a b C)
  filter_upwards [eventually_div_le_pos (a := a) (b := b) hh₀] with N ⟨hN, hle⟩
  exact hbd hN (hn N) hle

/-- Tubular local-Lipschitz $O(h^2)$ global convergence for the adaptive IMQ-RBF Euler method:
if $f(t, \cdot)$ is $L_f$-Lipschitz on the $r$-tube $\lvert y - u(t) \rvert \le r$ around $u$ over
$[a, b]$ and $C h^2 \le r$, then every iterate stays in the tube and satisfies
$\lvert u(t_n) - u_n \rvert \le C h^2$ for all $n \le N$. -/
theorem imq_opt2_local_lipschitz_global_error_le
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ r Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hr : 0 < r) (hLf : 0 ≤ Lf)
    (hf : ∀ t ∈ Set.Icc a b, ∀ y₁ y₂,
      |y₁ - u t| ≤ r → |y₂ - u t| ≤ r → |f t y₁ - f t y₂| ≤ Lf * |y₁ - y₂|) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      h ≤ h₀ → C * h ^ 2 ≤ r → ∀ n ≤ N,
        |u (uniformGrid a b N n) - paramEulerSeq (imqEulerStep f) epsSeq a h u₀ n| ≤
          C * h ^ 2 := by
  obtain ⟨Cτ, hCτ0, hCτ⟩ := abs_imqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M, hM0, hM⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let h₀ : ℝ := (Real.sqrt (2 * M + 1))⁻¹
  let C : ℝ := Real.exp ((Lf + M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ
  refine ⟨C, by positivity, h₀, inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)), fun {N} hN ↦ ?_⟩
  intro h epsSeq hhle hCr n hn
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hMh : M * h ^ 2 ≤ 1 / 2 := mul_sq_le_half_of_le_inv_sqrt hM0 hh_pos.le hhle
  have hnT_all : ∀ m ≤ N, (m : ℝ) * h ≤ b - a := fun m hm ↦ calc
    (m : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le
    _ = b - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have hhf : ∀ j < m,
        |f (uniformGrid a b N j) (u (uniformGrid a b N j)) -
          f (uniformGrid a b N j) (paramEulerSeq (imqEulerStep f) epsSeq a h u₀ j)| ≤
          Lf * |u (uniformGrid a b N j) -
            paramEulerSeq (imqEulerStep f) epsSeq a h u₀ j| :=
      fun j hj ↦ hf _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn)) _ _ (by simp [hr.le])
        (by rw [abs_sub_comm]; exact (ih j hj (hj.le.trans hn)).trans hCr)
    have hglob := imq_global_error_le_exp_of_bound (f := f) (epsSeq := epsSeq)
      (t := uniformGrid a b N) (u := paramEulerSeq (imqEulerStep f) epsSeq a h u₀)
      (v := fun j ↦ u (uniformGrid a b N j))
      (τ := fun j ↦ imqLocalTruncError u f (epsSeq j) h (uniformGrid a b N j))
      hh_pos.le hLf hM0 (by positivity) (by simp [hsol.init_eq])
      (fun j hj ↦ (hM _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn))).1) hMh hhf
      (fun j _ ↦ by rw [paramEulerSeq_succ, uniformGrid_apply])
      (fun j _ ↦ by
        rw [uniformGrid_succ]
        exact eq_add_mul_imqLocalTruncError u f (epsSeq j) hh_pos.ne' (uniformGrid a b N j))
      (fun j hj ↦ imq_opt2_trunc_bound_of_grid hab hN hn hj hδ hbound
        (fun t ht ↦ (hM t ht).1) hMh hCτ)
      (hnT_all m hn)
    dsimp only [C]
    simpa only [one_mul] using exp_scale_le_const (sub_nonneg.mpr hab.le)
      hLf hM0 zero_le_one hh_pos.le hhle hCτ0 (by simpa only [one_mul] using hglob)

/-- Tubular local-Lipschitz $O(h^2)$ global convergence for the adaptive IQ-RBF Euler method:
if $f(t, \cdot)$ is $L_f$-Lipschitz on the $r$-tube $\lvert y - u(t) \rvert \le r$ around $u$ over
$[a, b]$ and $C h^2 \le r$, then every iterate stays in the tube and satisfies
$\lvert u(t_n) - u_n \rvert \le C h^2$ for all $n \le N$. -/
theorem iq_opt2_local_lipschitz_global_error_le
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ r Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hr : 0 < r) (hLf : 0 ≤ Lf)
    (hf : ∀ t ∈ Set.Icc a b, ∀ y₁ y₂,
      |y₁ - u t| ≤ r → |y₂ - u t| ≤ r → |f t y₁ - f t y₂| ≤ Lf * |y₁ - y₂|) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (u (uniformGrid a b N j))
          (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N j))
      h ≤ h₀ → C * h ^ 2 ≤ r → ∀ n ≤ N,
        |u (uniformGrid a b N n) - paramEulerSeq (iqEulerStep f) epsSeq a h u₀ n| ≤
          C * h ^ 2 := by
  obtain ⟨Cτ, hCτ0, h₁, hh₁, hCτ⟩ := abs_iqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M', hM'0, hM'⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let M : ℝ := M' / 2
  let h₀ : ℝ := min h₁ (Real.sqrt (2 * M + 1))⁻¹
  let C : ℝ := Real.exp ((Lf + 2 * M * h₀ + Lf * M * h₀ ^ 2 / 2) * (b - a)) * (b - a) * Cτ
  refine ⟨C, by positivity, h₀, lt_min hh₁ (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    fun {N} hN ↦ ?_⟩
  intro h epsSeq hhle hCr n hn
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hMh : M * h ^ 2 ≤ 1 / 2 :=
    mul_sq_le_half_of_le_inv_sqrt (by positivity) hh_pos.le (hhle.trans (min_le_right _ _))
  have hnT_all : ∀ m ≤ N, (m : ℝ) * h ≤ b - a := fun m hm ↦ calc
    (m : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh_pos.le
    _ = b - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have hhf : ∀ j < m,
        |f (uniformGrid a b N j) (u (uniformGrid a b N j)) -
          f (uniformGrid a b N j) (paramEulerSeq (iqEulerStep f) epsSeq a h u₀ j)| ≤
          Lf * |u (uniformGrid a b N j) -
            paramEulerSeq (iqEulerStep f) epsSeq a h u₀ j| :=
      fun j hj ↦ hf _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn)) _ _ (by simp [hr.le])
        (by rw [abs_sub_comm]; exact (ih j hj (hj.le.trans hn)).trans hCr)
    have hglob := iq_global_error_le_exp_of_bound (f := f) (epsSeq := epsSeq)
      (t := uniformGrid a b N) (u := paramEulerSeq (iqEulerStep f) epsSeq a h u₀)
      (v := fun j ↦ u (uniformGrid a b N j))
      (τ := fun j ↦ iqLocalTruncError u f (epsSeq j) h (uniformGrid a b N j))
      hh_pos.le hLf (by positivity) (by positivity) (by simp [hsol.init_eq])
      (fun j hj ↦ (hM' _ (uniformGrid_mem_Icc hab.le (hj.le.trans hn))).2) hMh hhf
      (fun j _ ↦ by rw [paramEulerSeq_succ, uniformGrid_apply])
      (fun j _ ↦ by
        rw [uniformGrid_succ]
        exact eq_add_mul_iqLocalTruncError u f (epsSeq j) hh_pos.ne' (uniformGrid a b N j))
      (fun j hj ↦ iq_opt2_trunc_bound_of_grid hab hN hn hj (hhle.trans (min_le_left _ _)) hCτ)
      (hnT_all m hn)
    exact exp_scale_le_const (sub_nonneg.mpr hab.le) hLf (by positivity) (by norm_num) hh_pos.le
      hhle hCτ0 hglob

/-! ### 3. Non-Vacuity Sanity Check -/

/-- Non-vacuity witness applying `imq_opt2_global_error_le` and `iq_opt2_global_error_le` to the
exponential IVP $u' = u$ on $[0, 1]$ with $u(0) = 1$ and exact solution $u(t) = e^t$. -/
theorem exp_global_convergence_sanity :
    (∃ C ≥ 0, ∃ h₀ > 0, ∀ {N n : ℕ}, N ≠ 0 → n ≤ N → (1 - 0 : ℝ) / (N : ℝ) ≤ h₀ →
      let h : ℝ := (1 - 0) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        imqParamC1 (Real.exp (uniformGrid 0 1 N j))
          (iteratedDerivWithin 2 Real.exp (Set.Icc 0 1) (uniformGrid 0 1 N j))
      |Real.exp (uniformGrid 0 1 N n) -
        paramEulerSeq (imqEulerStep fun _ y ↦ y) epsSeq 0 h 1 n| ≤ C * h ^ 2) ∧
    (∃ C ≥ 0, ∃ h₀ > 0, ∀ {N n : ℕ}, N ≠ 0 → n ≤ N → (1 - 0 : ℝ) / (N : ℝ) ≤ h₀ →
      let h : ℝ := (1 - 0) / (N : ℝ)
      let epsSeq : ℕ → ℝ := fun j ↦
        iqParamC1 (Real.exp (uniformGrid 0 1 N j))
          (iteratedDerivWithin 2 Real.exp (Set.Icc 0 1) (uniformGrid 0 1 N j))
      |Real.exp (uniformGrid 0 1 N n) -
        paramEulerSeq (iqEulerStep fun _ y ↦ y) epsSeq 0 h 1 n| ≤ C * h ^ 2) := by
  have hu : ContDiffOn ℝ 3 Real.exp (Set.Icc (0 : ℝ) 1) :=
    (Real.contDiff_exp (n := 3)).contDiffOn
  have hsol : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ |Real.exp t| :=
    fun t ht ↦ (Real.one_le_exp ht.1).trans (le_abs_self _)
  have hf : ∀ (_ : ℝ) (x y : ℝ), |x - y| ≤ 1 * |x - y| := fun _ x y ↦ by rw [one_mul]
  exact ⟨imq_opt2_global_error_le zero_lt_one hu hsol one_pos hbound zero_le_one hf,
    iq_opt2_global_error_le zero_lt_one hu hsol one_pos hbound zero_le_one hf⟩

end Papers.arxiv_2105_05446
