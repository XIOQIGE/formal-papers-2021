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

1. **Global-Lipschitz $O(h^2)$ convergence (C1 schedule & self-adaptive FD)**: uniform $O(h^2)$
   global error bounds `imq_opt2_global_error_le` and `iq_opt2_global_error_le` (plus $N \to \infty$
   convergence `imq_opt2_tendsto_zero` and `iq_opt2_tendsto_zero`) under the exact-solution C1
   schedules `imqParamC1` and `iqParamC1`, together with the self-adaptive backward-difference
   rollout bounds `imq_fd_global_error_le`, `iq_fd_global_error_le`, `imq_fd_tendsto_zero`, and
   `iq_fd_tendsto_zero` using `adaptiveRbfSeq` with `imqFdParam` and `iqFdParam`.
2. **Tubular local-Lipschitz $O(h^2)$ convergence**: `imq_opt2_local_lipschitz_global_error_le`,
   `iq_opt2_local_lipschitz_global_error_le`, `imq_fd_local_lipschitz_global_error_le`, and
   `iq_fd_local_lipschitz_global_error_le` on an $r$-tube $\lvert y - u(t) \rvert \le r$ around
   the exact solution over $[a, b]$.
3. **Non-vacuity sanity checks**: `exp_global_convergence_sanity` and
   `exp_fd_global_convergence_sanity` instantiate the global convergence theorems on the
   exponential IVP $u' = u$, $u(0) = 1$ over $[0, 1]$.

## Main declarations

* `Papers.arxiv_2105_05446.uniformGrid_step_pos`,
  `Papers.arxiv_2105_05446.eventually_div_le_pos`.
* `Papers.arxiv_2105_05446.imq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.iq_opt2_global_error_le`,
  `Papers.arxiv_2105_05446.imq_opt2_tendsto_zero`,
  `Papers.arxiv_2105_05446.iq_opt2_tendsto_zero`.
* `Papers.arxiv_2105_05446.imq_opt2_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.iq_opt2_local_lipschitz_global_error_le`.
* `Papers.arxiv_2105_05446.imq_fd_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.iq_fd_local_lipschitz_global_error_le`,
  `Papers.arxiv_2105_05446.imq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.iq_fd_global_error_le`,
  `Papers.arxiv_2105_05446.imq_fd_tendsto_zero`,
  `Papers.arxiv_2105_05446.iq_fd_tendsto_zero`.
* `Papers.arxiv_2105_05446.exp_global_convergence_sanity`,
  `Papers.arxiv_2105_05446.exp_fd_global_convergence_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Sections 3–4 (`imqParamC1`, `iqParamC1`, `imqFdParam`, `iqFdParam`, Table 1):
  `imq_opt2_global_error_le`, `iq_opt2_global_error_le`, `imq_opt2_tendsto_zero`,
  `iq_opt2_tendsto_zero`, `imq_opt2_local_lipschitz_global_error_le`,
  `iq_opt2_local_lipschitz_global_error_le`, `imq_fd_local_lipschitz_global_error_le`,
  `iq_fd_local_lipschitz_global_error_le`, `imq_fd_global_error_le`,
  `iq_fd_global_error_le`, `imq_fd_tendsto_zero`, `iq_fd_tendsto_zero`.

## Formalization Notes

* Section 4 (`RbfConvergence.lean`) analyzes `paramEulerSeq` with a shared shape-parameter
  sequence $\varepsilon_n^2$, formalized for exact-solution C1 schedules in `imq_opt2_*` and
  `iq_opt2_*`. For smooth nonvanishing solutions ($\lvert u(t) \rvert \ge \delta > 0$), the
  self-adaptive two-step backward-difference rollout `adaptiveRbfSeq` with `imqFdParam` /
  `iqFdParam` (Section 3.1 line 325, Section 3.2 line 425, Table 1 Rows 4–5) also achieves
  rigorous $O(h^2)$ global convergence for any initial parameter `eps₀` (`imq_fd_*`, `iq_fd_*`).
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

/-! ### 3. Self-Adaptive Finite-Difference $O(h^2)$ Global Convergence -/

private lemma exists_backwardDiff_second_deriv_bound {u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b)) :
    ∃ C₃ ≥ 0, ∀ t₀ ∈ Set.Icc a b, ∀ t₁ ∈ Set.Icc a b, ∀ {h : ℝ},
      h ≠ 0 → t₁ - t₀ = h →
      |(derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀) / h -
        iteratedDerivWithin 2 u (Set.Icc a b) t₁| ≤ C₃ * |h| := by
  have hu' : ContDiffOn ℝ ((1 : ℕ) + 1) (derivWithin u (Set.Icc a b)) (Set.Icc a b) :=
    hu.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  obtain ⟨C₃, hC₃0, hC₃⟩ := abs_taylor_div_sum_le_of_contDiffOn 1 hab hu'
  refine ⟨C₃, hC₃0, fun t₀ ht₀ t₁ ht₁ {h} hh ht_eq ↦ ?_⟩
  have h1 : t₁ + (-h) = t₀ := by linarith
  have h2 := hC₃ t₁ ht₁ (-h) (by rwa [h1]) (neg_ne_zero.mpr hh)
  have hsum : (∑ k ∈ Finset.range (1 + 1),
      (Nat.factorial k : ℝ)⁻¹ *
        iteratedDerivWithin k (derivWithin u (Set.Icc a b)) (Set.Icc a b) t₁ * (-h) ^ k) =
      derivWithin u (Set.Icc a b) t₁ - h * iteratedDerivWithin 2 u (Set.Icc a b) t₁ := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero,
      mul_one, Nat.factorial_one, pow_one]
    rw [iteratedDerivWithin_zero, ← iteratedDerivWithin_succ']
    simp only [Nat.reduceAdd]
    ring
  rw [h1, hsum] at h2
  have hdiv : (derivWithin u (Set.Icc a b) t₀ -
      (derivWithin u (Set.Icc a b) t₁ - h * iteratedDerivWithin 2 u (Set.Icc a b) t₁)) / (-h) =
      (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀) / h -
        iteratedDerivWithin 2 u (Set.Icc a b) t₁ := by
    field_simp [hh]
    ring
  rw [hdiv, abs_neg] at h2
  simpa using h2

private lemma abs_imqLocalTruncError_sub_le {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t eps₁ eps₂ h M₀ M₁ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hu : |u t| ≤ M₀) (hf : |f t (u t)| ≤ M₁)
    (h1 : |eps₁ * h ^ 2| ≤ 1 / 2) (h2 : |eps₂ * h ^ 2| ≤ 1 / 2) :
    |imqLocalTruncError u f eps₁ h t - imqLocalTruncError u f eps₂ h t| ≤
      (M₁ + 4 * M₀) * (h * |eps₁ - eps₂|) := by
  have hs1 : 1 / 2 ≤ Real.sqrt (1 + eps₁ * h ^ 2) := sqrt_one_add_ge_half h1
  have hs2 : 1 / 2 ≤ Real.sqrt (1 + eps₂ * h ^ 2) := sqrt_one_add_ge_half h2
  have hy1 : 0 ≤ 1 + eps₁ * h ^ 2 := (one_add_pos_of_abs_le h1).le
  have hy2 : 0 ≤ 1 + eps₂ * h ^ 2 := (one_add_pos_of_abs_le h2).le
  set s₁ := Real.sqrt (1 + eps₁ * h ^ 2)
  set s₂ := Real.sqrt (1 + eps₂ * h ^ 2)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hu
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hf
  have hs_diff : |s₂ - s₁| ≤ |eps₁ - eps₂| * h ^ 2 := by
    have hsum : 1 ≤ s₂ + s₁ := by linarith
    have hid : s₂ - s₁ = (eps₂ - eps₁) * h ^ 2 / (s₂ + s₁) := by
      have hsq : s₂ ^ 2 - s₁ ^ 2 = (eps₂ - eps₁) * h ^ 2 := by
        rw [Real.sq_sqrt hy2, Real.sq_sqrt hy1]; ring
      field_simp [(by linarith : s₂ + s₁ ≠ 0)]
      linear_combination hsq
    rw [hid, abs_div, abs_mul, abs_sq, abs_sub_comm eps₂ eps₁,
      abs_of_pos (by linarith : 0 < s₂ + s₁)]
    exact div_le_self (by positivity) hsum
  have hinv_diff : |s₂⁻¹ - s₁⁻¹| ≤ 4 * (|eps₁ - eps₂| * h ^ 2) := by
    have hprod : 1 / 4 ≤ s₁ * s₂ := by nlinarith
    have hid : s₂⁻¹ - s₁⁻¹ = (s₁ - s₂) / (s₁ * s₂) := by
      field_simp [(by linarith : s₁ ≠ 0), (by linarith : s₂ ≠ 0)]
    rw [hid, abs_div, abs_sub_comm s₁ s₂, abs_of_pos (by linarith : 0 < s₁ * s₂)]
    calc |s₂ - s₁| / (s₁ * s₂) ≤ (|eps₁ - eps₂| * h ^ 2) / (1 / 4) :=
          div_le_div₀ (by positivity) hs_diff (by norm_num) hprod
      _ = 4 * (|eps₁ - eps₂| * h ^ 2) := by ring
  rw [imqLocalTruncError_split_eq u f eps₁ h t h1, imqLocalTruncError_split_eq u f eps₂ h t h2]
  have hrew :
      (u (t + h) - (s₁ * h * f t (u t) + u t * s₁⁻¹)) / h -
          (u (t + h) - (s₂ * h * f t (u t) + u t * s₂⁻¹)) / h =
        (s₂ - s₁) * f t (u t) + (u t / h) * (s₂⁻¹ - s₁⁻¹) := by
    field_simp [hh.ne']
    ring
  rw [hrew]
  calc |(s₂ - s₁) * f t (u t) + (u t / h) * (s₂⁻¹ - s₁⁻¹)|
      ≤ |(s₂ - s₁) * f t (u t)| + |(u t / h) * (s₂⁻¹ - s₁⁻¹)| := abs_add_le _ _
    _ = |s₂ - s₁| * |f t (u t)| + (|u t| / h) * |s₂⁻¹ - s₁⁻¹| := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hh]
    _ ≤ (|eps₁ - eps₂| * h ^ 2) * M₁ + (M₀ / h) * (4 * (|eps₁ - eps₂| * h ^ 2)) := by
        gcongr
    _ = (M₁ * h + 4 * M₀) * (h * |eps₁ - eps₂|) := by field_simp [hh.ne']
    _ ≤ (M₁ + 4 * M₀) * (h * |eps₁ - eps₂|) := by
        gcongr
        nlinarith

private lemma abs_iqLocalTruncError_sub_le {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t eps₁ eps₂ h M₀ M₁ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hu : |u t| ≤ M₀) (hf : |f t (u t)| ≤ M₁)
    (h1 : |eps₁ * h ^ 2| ≤ 1 / 2) (h2 : |eps₂ * h ^ 2| ≤ 1 / 2) :
    |iqLocalTruncError u f eps₁ h t - iqLocalTruncError u f eps₂ h t| ≤
      (M₁ + 4 * M₀) * (h * |eps₁ - eps₂|) := by
  have hy1 : 1 / 2 ≤ 1 + eps₁ * h ^ 2 := by linarith [(abs_le.mp h1).1]
  have hy2 : 1 / 2 ≤ 1 + eps₂ * h ^ 2 := by linarith [(abs_le.mp h2).1]
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hu
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hf
  have hne1 : 1 + eps₁ * h ^ 2 ≠ 0 := by linarith
  have hne2 : 1 + eps₂ * h ^ 2 ≠ 0 := by linarith
  rw [iqLocalTruncError_apply, iqLocalTruncError_apply,
    iqEulerStep_eq_add _ hne1, iqEulerStep_eq_add _ hne2]
  have hrew :
      (u (t + h) - ((2 + eps₁ * h ^ 2) * h * f t (u t) / 2 + u t / (1 + eps₁ * h ^ 2))) / h -
          (u (t + h) - ((2 + eps₂ * h ^ 2) * h * f t (u t) / 2 + u t / (1 + eps₂ * h ^ 2))) /
            h =
        ((eps₂ - eps₁) * h ^ 2 / 2) * f t (u t) +
          (u t / h) * ((1 + eps₂ * h ^ 2)⁻¹ - (1 + eps₁ * h ^ 2)⁻¹) := by
    field_simp [hh.ne', hne1, hne2]
    ring
  have hinv_diff :
      |(1 + eps₂ * h ^ 2)⁻¹ - (1 + eps₁ * h ^ 2)⁻¹| ≤ 4 * (|eps₁ - eps₂| * h ^ 2) := by
    set a₁ : ℝ := 1 + eps₁ * h ^ 2
    set a₂ : ℝ := 1 + eps₂ * h ^ 2
    have hprod : 1 / 4 ≤ a₁ * a₂ := by nlinarith
    have hid : a₂⁻¹ - a₁⁻¹ = (eps₁ - eps₂) * h ^ 2 / (a₁ * a₂) := by
      have ha₁ : a₁ ≠ 0 := hne1
      have ha₂ : a₂ ≠ 0 := hne2
      have hsub : a₁ - a₂ = (eps₁ - eps₂) * h ^ 2 := by dsimp only [a₁, a₂]; ring
      field_simp [ha₁, ha₂]
      linear_combination hsub
    rw [hid, abs_div, abs_mul, abs_sq, abs_of_pos (by linarith : 0 < a₁ * a₂)]
    calc |eps₁ - eps₂| * h ^ 2 / (a₁ * a₂)
        ≤ (|eps₁ - eps₂| * h ^ 2) / (1 / 4) :=
          div_le_div₀ (by positivity) le_rfl (by norm_num) hprod
      _ = 4 * (|eps₁ - eps₂| * h ^ 2) := by ring
  rw [hrew]
  calc |((eps₂ - eps₁) * h ^ 2 / 2) * f t (u t) +
          (u t / h) * ((1 + eps₂ * h ^ 2)⁻¹ - (1 + eps₁ * h ^ 2)⁻¹)|
      ≤ |((eps₂ - eps₁) * h ^ 2 / 2) * f t (u t)| +
          |(u t / h) * ((1 + eps₂ * h ^ 2)⁻¹ - (1 + eps₁ * h ^ 2)⁻¹)| := abs_add_le _ _
    _ = (|eps₁ - eps₂| * h ^ 2 / 2) * |f t (u t)| +
          (|u t| / h) * |(1 + eps₂ * h ^ 2)⁻¹ - (1 + eps₁ * h ^ 2)⁻¹| := by
        rw [abs_mul, abs_mul, abs_div, abs_two, abs_div, abs_of_pos hh, abs_mul, abs_sq,
          abs_sub_comm eps₂ eps₁]
    _ ≤ (|eps₁ - eps₂| * h ^ 2 / 2) * M₁ + (M₀ / h) * (4 * (|eps₁ - eps₂| * h ^ 2)) := by
        gcongr
    _ = (M₁ * (h / 2) + 4 * M₀) * (h * |eps₁ - eps₂|) := by field_simp [hh.ne']
    _ ≤ (M₁ + 4 * M₀) * (h * |eps₁ - eps₂|) := by
        gcongr
        nlinarith

private lemma imqFdParam_sub_imqParamC1_bound
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b t₀ t₁ y₀ y₁ h δ Lf M₂ C₃ M_ex : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ) (hLf : 0 ≤ Lf) (hM₂ : 0 ≤ M₂) (hC₃ : 0 ≤ C₃)
    (hv₁ : δ ≤ |u t₁|) (hu₂ : |iteratedDerivWithin 2 u (Set.Icc a b) t₁| ≤ M₂)
    (hex : |imqParamC1 (u t₁) (iteratedDerivWithin 2 u (Set.Icc a b) t₁)| ≤ M_ex)
    (hf₀ : |f t₀ y₀ - f t₀ (u t₀)| ≤ Lf * |y₀ - u t₀|)
    (hf₁ : |f t₁ y₁ - f t₁ (u t₁)| ≤ Lf * |y₁ - u t₁|)
    (hd₀ : f t₀ (u t₀) = derivWithin u (Set.Icc a b) t₀)
    (hd₁ : f t₁ (u t₁) = derivWithin u (Set.Icc a b) t₁)
    (hbd : |(derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀) / h -
      iteratedDerivWithin 2 u (Set.Icc a b) t₁| ≤ C₃ * h)
    (hy₁_δ : |y₁ - u t₁| ≤ δ / 2) (hy₀_h : |y₀ - u t₀| ≤ h) (hy₁_h : |y₁ - u t₁| ≤ h) :
    let eps := imqFdParam (f t₀ y₀) (f t₁ y₁) h y₁
    let epsEx := imqParamC1 (u t₁) (iteratedDerivWithin 2 u (Set.Icc a b) t₁)
    h * |eps - epsEx| ≤
        (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) +
          (2 * M₂ / δ ^ 2) * (h * |y₁ - u t₁|) + (2 * C₃ / δ) * h ^ 2 ∧
      |eps| ≤ M_ex + 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ := by
  intro eps epsEx
  have hut₁ : u t₁ ≠ 0 := abs_pos.mp (hδ.trans_le hv₁)
  have hy₁_lb : δ / 2 ≤ |y₁| := by
    have htri : |u t₁| - |y₁ - u t₁| ≤ |y₁| := by
      have := abs_sub_le (u t₁) y₁ 0
      simp only [sub_zero] at this
      linarith [abs_sub_comm y₁ (u t₁)]
    linarith
  have hy₁_ne : y₁ ≠ 0 := abs_pos.mp (by linarith)
  set u'' := iteratedDerivWithin 2 u (Set.Icc a b) t₁
  have hid :
      eps - epsEx =
        -((f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀)) +
            (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'')) /
            (h * y₁) +
          u'' * (1 / u t₁ - 1 / y₁) := by
    dsimp only [eps, epsEx, u'']
    rw [imqFdParam_apply, imqParamC1_of_ne_zero hut₁, hd₀, hd₁]
    field_simp [hh.ne', hut₁, hy₁_ne]
    ring
  have hnum1 :
      |(f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀)) +
          (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'')| ≤
        Lf * (|y₁ - u t₁| + |y₀ - u t₀|) + C₃ * h ^ 2 := by
    have hdrv_h :
        |derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u''| ≤
          C₃ * h ^ 2 := by
      have heq :
          derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'' =
            h * ((derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀) / h - u'') := by
        field_simp [hh.ne']
      rw [heq, abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_left hbd hh.le).trans_eq (by ring)
    calc |(f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀)) +
            (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'')|
        ≤ |(f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀))| +
            |derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u''| :=
          abs_add_le _ _
      _ ≤ (|f t₁ y₁ - f t₁ (u t₁)| + |f t₀ y₀ - f t₀ (u t₀)|) + C₃ * h ^ 2 := by
          gcongr; exact abs_sub _ _
      _ ≤ (Lf * |y₁ - u t₁| + Lf * |y₀ - u t₀|) + C₃ * h ^ 2 := by gcongr
      _ = Lf * (|y₁ - u t₁| + |y₀ - u t₀|) + C₃ * h ^ 2 := by ring
  have hterm1 :
      |-((f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀)) +
            (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'')) /
          (h * y₁)| ≤
        (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h + (2 * C₃ / δ) * h := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hh]
    calc |(f t₁ y₁ - f t₁ (u t₁)) - (f t₀ y₀ - f t₀ (u t₀)) +
            (derivWithin u (Set.Icc a b) t₁ - derivWithin u (Set.Icc a b) t₀ - h * u'')| /
            (h * |y₁|)
        ≤ (Lf * (|y₁ - u t₁| + |y₀ - u t₀|) + C₃ * h ^ 2) / (h * (δ / 2)) :=
          div_le_div₀ (by positivity) hnum1 (by positivity) (by gcongr)
      _ = (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h + (2 * C₃ / δ) * h := by
          field_simp [hh.ne', hδ.ne']
  have hterm2 : |u'' * (1 / u t₁ - 1 / y₁)| ≤ (2 * M₂ / δ ^ 2) * |y₁ - u t₁| := by
    have hrec : 1 / u t₁ - 1 / y₁ = (y₁ - u t₁) / (u t₁ * y₁) := by
      field_simp [hut₁, hy₁_ne]
    rw [hrec, abs_mul, abs_div, abs_mul]
    calc |u''| * (|y₁ - u t₁| / (|u t₁| * |y₁|))
        ≤ M₂ * (|y₁ - u t₁| / (δ * (δ / 2))) := by gcongr
      _ = (2 * M₂ / δ ^ 2) * |y₁ - u t₁| := by field_simp [hδ.ne']
  have hdiff_le :
      |eps - epsEx| ≤
        (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h +
          (2 * M₂ / δ ^ 2) * |y₁ - u t₁| + (2 * C₃ / δ) * h := by
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  have hmul :
      h * |eps - epsEx| ≤
        (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) +
          (2 * M₂ / δ ^ 2) * (h * |y₁ - u t₁|) + (2 * C₃ / δ) * h ^ 2 := by
    calc h * |eps - epsEx|
        ≤ h * ((2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h +
            (2 * M₂ / δ ^ 2) * |y₁ - u t₁| + (2 * C₃ / δ) * h) :=
          mul_le_mul_of_nonneg_left hdiff_le hh.le
      _ = (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) +
            (2 * M₂ / δ ^ 2) * (h * |y₁ - u t₁|) + (2 * C₃ / δ) * h ^ 2 := by
          field_simp [hh.ne']
  refine ⟨hmul, ?_⟩
  have hstep1 : (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h ≤ 4 * Lf / δ := by
    have hsum : |y₁ - u t₁| + |y₀ - u t₀| ≤ 2 * h := by linarith
    calc (2 * Lf / δ) * (|y₁ - u t₁| + |y₀ - u t₀|) / h
        ≤ (2 * Lf / δ) * (2 * h) / h := by gcongr
      _ = 4 * Lf / δ := by field_simp [hh.ne', hδ.ne']; ring
  have hstep2 : (2 * M₂ / δ ^ 2) * |y₁ - u t₁| ≤ 2 * M₂ / δ ^ 2 := by
    calc (2 * M₂ / δ ^ 2) * |y₁ - u t₁| ≤ (2 * M₂ / δ ^ 2) * 1 := by gcongr; linarith
      _ = 2 * M₂ / δ ^ 2 := mul_one _
  have hstep3 : (2 * C₃ / δ) * h ≤ 2 * C₃ / δ := by
    calc (2 * C₃ / δ) * h ≤ (2 * C₃ / δ) * 1 := by gcongr
      _ = 2 * C₃ / δ := mul_one _
  calc |eps| = |epsEx + (eps - epsEx)| := by ring_nf
    _ ≤ |epsEx| + |eps - epsEx| := abs_add_le _ _
    _ ≤ M_ex + (4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ) := by linarith
    _ = M_ex + 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ := by ring

private lemma nonempty_range_succ (k : ℕ) : (Finset.range (k + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma two_step_gronwall_O_h_sq
    {E : ℕ → ℝ} {C₁ C_τ Λ T h C_fin : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hCτ : 0 ≤ C_τ) (hT : (N : ℝ) * h ≤ T)
    (hE_nn : ∀ k, 0 ≤ E k) (hE0 : E 0 = 0) (hE1 : E 1 ≤ C₁ * h ^ 2)
    (hC_fin : Real.exp (Λ * T) * (C₁ + T * C_τ) ≤ C_fin)
    (hstep : ∀ k, k + 2 ≤ N → (∀ j ≤ k + 1, E j ≤ C_fin * h ^ 2) →
      E (k + 2) ≤ (1 + h * Λ) *
        ((Finset.range (k + 2)).sup' (nonempty_range_succ _) E) + h * (C_τ * h ^ 2)) :
    ∀ m ≤ N, ∀ j ≤ m, E j ≤ C_fin * h ^ 2 := by
  have hT_nn : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) hh) hT
  have h1_exp : 1 ≤ Real.exp (Λ * T) := Real.one_le_exp (mul_nonneg hΛ hT_nn)
  have hC₁_le : C₁ ≤ C_fin := by
    calc C₁ ≤ 1 * (C₁ + T * C_τ) := by linarith [mul_nonneg hT_nn hCτ]
      _ ≤ Real.exp (Λ * T) * (C₁ + T * C_τ) := by gcongr
      _ ≤ C_fin := hC_fin
  intro m
  induction m with
  | zero =>
    intro _ j hj
    rw [Nat.le_zero.mp hj, hE0]
    exact mul_nonneg (le_trans hC₁ hC₁_le) (sq_nonneg h)
  | succ m ih =>
    intro hm1
    have ih' : ∀ j ≤ m, E j ≤ C_fin * h ^ 2 := ih (Nat.le_of_succ_le hm1)
    rcases m with _ | k
    · intro j hj
      rcases Nat.le_succ_iff.mp hj with hj0 | rfl
      · exact ih' j hj0
      · exact hE1.trans (mul_le_mul_of_nonneg_right hC₁_le (sq_nonneg h))
    · let F : ℕ → ℝ := fun j ↦ (Finset.range (j + 2)).sup' (nonempty_range_succ _) E
      have hF0_nn : 0 ≤ F 0 :=
        (hE_nn 0).trans (Finset.le_sup' E (Finset.mem_range.mpr (by omega)))
      have hF0 : F 0 ≤ C₁ * h ^ 2 := by
        refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hj2 : j < 2 := Finset.mem_range.mp hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [hE0]; positivity
        · exact hE1
      have hFstep : ∀ j < k + 1, F (j + 1) ≤ (1 + h * Λ) * F j + h * (C_τ * h ^ 2) := by
        intro j hj
        have hj_le : j + 2 ≤ N := by omega
        have hFj_le : ∀ l ≤ j + 1, E l ≤ C_fin * h ^ 2 :=
          fun l hl ↦ ih' l (by omega)
        have hE_next := hstep j hj_le hFj_le
        refine Finset.sup'_le _ _ fun l hl ↦ ?_
        rw [Finset.mem_range] at hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl_lt | rfl
        · have hl_mem : l ∈ Finset.range (j + 2) := Finset.mem_range.mpr hl_lt
          have hle_Fj : E l ≤ F j := Finset.le_sup' E hl_mem
          have hle_mul : F j ≤ (1 + h * Λ) * F j :=
            le_mul_of_one_le_left
              ((hE_nn 0).trans (Finset.le_sup' E (Finset.mem_range.mpr (by omega))))
              (by linarith [mul_nonneg hh hΛ])
          have h_Fnn : 0 ≤ F j :=
            (hE_nn 0).trans (Finset.le_sup' E (Finset.mem_range.mpr (by omega)))
          calc E l ≤ F j := hle_Fj
            _ ≤ (1 + h * Λ) * F j := by
                nlinarith [mul_nonneg hh hΛ]
            _ ≤ (1 + h * Λ) * F j + h * (C_τ * h ^ 2) := by
                linarith [mul_nonneg hh (mul_nonneg hCτ (sq_nonneg h))]
        · exact hE_next
      have hk1_T : ((k + 1 : ℕ) : ℝ) * h ≤ T := by
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := by
              gcongr; exact_mod_cast (by omega : k + 1 ≤ N)
          _ ≤ T := hT
      have hgron := discreteGronwall_le_exp (E := F) (τ := fun _ ↦ C_τ * h ^ 2)
        (A := fun _ ↦ 1 + h * Λ) (h := h) (Λ := Λ) (T := T) (τMax := C_τ * h ^ 2)
        (n := k + 1) hh hΛ hF0_nn (mul_nonneg hCτ (sq_nonneg h))
        (fun _ _ ↦ by linarith [mul_nonneg hh hΛ]) (fun _ _ ↦ le_rfl)
        (fun j hj ↦ by simpa [abs_of_nonneg (mul_nonneg hCτ (sq_nonneg h))] using hFstep j hj)
        (fun _ _ ↦ by rw [abs_of_nonneg (mul_nonneg hCτ (sq_nonneg h))]) hk1_T
      have hFk1 : F (k + 1) ≤ C_fin * h ^ 2 := by
        calc F (k + 1) ≤ Real.exp (Λ * T) * F 0 + Real.exp (Λ * T) * T * (C_τ * h ^ 2) := hgron
          _ ≤ Real.exp (Λ * T) * (C₁ * h ^ 2) + Real.exp (Λ * T) * T * (C_τ * h ^ 2) := by
              gcongr
          _ = Real.exp (Λ * T) * (C₁ + T * C_τ) * h ^ 2 := by ring
          _ ≤ C_fin * h ^ 2 := by gcongr
      have hEk2 : E (k + 2) ≤ C_fin * h ^ 2 :=
        (Finset.le_sup' E (Finset.mem_range.mpr (by omega : k + 2 < (k + 1) + 2))).trans hFk1
      intro j hj
      rcases Nat.le_succ_iff.mp hj with hj_le | rfl
      · exact ih' j hj_le
      · exact hEk2

/-- Tubular local-Lipschitz $O(h^2)$ global convergence for the self-adaptive finite-difference
IMQ-RBF Euler rollout `adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀`:
if $u \in C^3([a, b])$ solves $u' = f(t, u)$ with $\lvert u(t) \rvert \ge \delta > 0$ on $[a, b]$
and $f(t, \cdot)$ is $L_f$-Lipschitz on the $r$-tube $\lvert y - u(t) \rvert \le r$, then for any
initial parameter `eps₀` and sufficiently small step size $h$, every iterate stays in the tube and
satisfies $\lvert u(t_n) - u_n \rvert \le C h^2$ for all $n \le N$. -/
theorem imq_fd_local_lipschitz_global_error_le
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ r Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hr : 0 < r) (hLf : 0 ≤ Lf)
    (hf : ∀ t ∈ Set.Icc a b, ∀ y₁ y₂,
      |y₁ - u t| ≤ r → |y₂ - u t| ≤ r → |f t y₁ - f t y₂| ≤ Lf * |y₁ - y₂|)
    (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |u (uniformGrid a b N n) -
          adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀ n| ≤ C * h ^ 2 := by
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_backwardDiff_second_deriv_bound hab hu
  obtain ⟨C_init, hC_init0, hC_init⟩ :=
    abs_imqLocalTruncError_le_of_contDiffOn hab (hu.of_le (by norm_num)) hsol |eps₀|
  obtain ⟨Cτ_ex, hCτ_ex0, hCτ_ex⟩ := abs_imqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M_ex, hM_ex0, hM_ex⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let M_fd : ℝ := M_ex + 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ
  have hM_fd0 : 0 ≤ M_fd := by positivity
  let C_sens : ℝ := M₁ + 4 * M₀
  have hC_sens0 : 0 ≤ C_sens := by positivity
  let Λ : ℝ :=
    Lf + M_fd + Lf * M_fd / 2 + C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2)
  have hΛ0 : 0 ≤ Λ := by positivity
  let C_τ : ℝ := Cτ_ex + C_sens * (2 * C₃ / δ)
  have hC_τ0 : 0 ≤ C_τ := by positivity
  let C_fin : ℝ := Real.exp (Λ * (b - a)) * (C_init + (b - a) * C_τ)
  have hC_fin0 : 0 ≤ C_fin := mul_nonneg (Real.exp_pos _).le (by positivity)
  let m₁ : ℝ := min r (δ / 2)
  have hm₁ : 0 < m₁ := lt_min hr (by positivity)
  let h₀ : ℝ := min 1 (min (1 / (C_fin + 1)) (min (Real.sqrt (m₁ / (C_fin + 1)))
    (min (Real.sqrt (1 / (2 * M_fd + 1))) (Real.sqrt (1 / (2 * |eps₀| + 1))))))
  have hh₀ : 0 < h₀ := by
    refine lt_min zero_lt_one (lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity))
      (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))))
  refine ⟨C_fin, hC_fin0, h₀, hh₀, fun {N} hN ↦ ?_⟩
  intro h hhle n hn
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hh1 : h ≤ 1 := hhle.trans (min_le_left _ _)
  have hCh_le1 : C_fin * h ≤ 1 := by
    have h1 : h ≤ 1 / (C_fin + 1) := hhle.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_fin * h ≤ C_fin * (1 / (C_fin + 1)) := mul_le_mul_of_nonneg_left h1 hC_fin0
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith
  have hCh2_le : C_fin * h ^ 2 ≤ m₁ := by
    have h2 : h ≤ Real.sqrt (m₁ / (C_fin + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsq : h ^ 2 ≤ m₁ / (C_fin + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc C_fin * h ^ 2 ≤ C_fin * (m₁ / (C_fin + 1)) := mul_le_mul_of_nonneg_left hsq hC_fin0
      _ ≤ m₁ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hm₁]
  have hMfd_h2 : M_fd * h ^ 2 ≤ 1 / 2 := by
    have h3 : h ≤ Real.sqrt (1 / (2 * M_fd + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hsq : h ^ 2 ≤ 1 / (2 * M_fd + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h3 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc M_fd * h ^ 2 ≤ M_fd * (1 / (2 * M_fd + 1)) := mul_le_mul_of_nonneg_left hsq hM_fd0
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heps0_h2 : |eps₀ * h ^ 2| ≤ 1 / 2 := by
    have h4 : h ≤ Real.sqrt (1 / (2 * |eps₀| + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hsq : h ^ 2 ≤ 1 / (2 * |eps₀| + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h4 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [abs_mul, abs_sq]
    calc |eps₀| * h ^ 2 ≤ |eps₀| * (1 / (2 * |eps₀| + 1)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let u_seq := adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀
  let E : ℕ → ℝ := fun k ↦ |u (uniformGrid a b N k) - u_seq k|
  have hE0 : E 0 = 0 := by simp [E, u_seq, hsol.init_eq]
  have hE1 : E 1 ≤ C_init * h ^ 2 := by
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hmem0 : uniformGrid a b N 0 ∈ Set.Icc a b := uniformGrid_mem_Icc hab.le (by omega)
    have hmem1 : uniformGrid a b N 0 + h ∈ Set.Icc a b := by
      rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le hN1
    have hloc := hC_init (uniformGrid a b N 0) hmem0 eps₀ h hmem1 hh_pos.ne' le_rfl heps0_h2
    rw [abs_of_pos hh_pos] at hloc
    have heq1 : u (uniformGrid a b N 1) - u_seq 1 =
        h * imqLocalTruncError u f eps₀ h (uniformGrid a b N 0) := by
      rw [uniformGrid_succ, eq_add_mul_imqLocalTruncError u f eps₀ hh_pos.ne' (uniformGrid a b N 0)]
      dsimp only [u_seq]
      rw [adaptiveRbfSeq_one, uniformGrid_zero, hsol.init_eq]
      ring
    rw [show E 1 = |u (uniformGrid a b N 1) - u_seq 1| by rfl, heq1, abs_mul, abs_of_pos hh_pos]
    calc h * |imqLocalTruncError u f eps₀ h (uniformGrid a b N 0)|
        ≤ h * (C_init * h) := mul_le_mul_of_nonneg_left hloc hh_pos.le
      _ = C_init * h ^ 2 := by ring
  have hN_T : (N : ℝ) * h ≤ b - a := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  have hmain := two_step_gronwall_O_h_sq (E := E) hh_pos.le hΛ0 hC_init0 hC_τ0 hN_T
    (fun _ ↦ abs_nonneg _) hE0 hE1 le_rfl (fun k hk2 ih ↦ ?_)
  · exact hmain N le_rfl n hn
  · have hmem0 : uniformGrid a b N k ∈ Set.Icc a b := uniformGrid_mem_Icc hab.le (by omega)
    have hmem1 : uniformGrid a b N (k + 1) ∈ Set.Icc a b :=
      uniformGrid_mem_Icc hab.le (by omega)
    have hmem2 : uniformGrid a b N (k + 1) + h ∈ Set.Icc a b := by
      rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le hk2
    have hEk_le : E k ≤ C_fin * h ^ 2 := ih k (by omega)
    have hEk1_le : E (k + 1) ≤ C_fin * h ^ 2 := ih (k + 1) le_rfl
    have hEk_r : E k ≤ r := hEk_le.trans (hCh2_le.trans (min_le_left _ _))
    have hEk1_r : E (k + 1) ≤ r := hEk1_le.trans (hCh2_le.trans (min_le_left _ _))
    have hEk1_δ : E (k + 1) ≤ δ / 2 := hEk1_le.trans (hCh2_le.trans (min_le_right _ _))
    have hEk_h : E k ≤ h := hEk_le.trans (by
      calc C_fin * h ^ 2 = (C_fin * h) * h := by ring
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hCh_le1 hh_pos.le
        _ = h := one_mul h)
    have hEk1_h : E (k + 1) ≤ h := hEk1_le.trans (by
      calc C_fin * h ^ 2 = (C_fin * h) * h := by ring
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hCh_le1 hh_pos.le
        _ = h := one_mul h)
    have hCbd := hC₃ (uniformGrid a b N k) hmem0 (uniformGrid a b N (k + 1)) hmem1 hh_pos.ne'
      (by rw [uniformGrid_succ]; ring)
    rw [abs_of_pos hh_pos] at hCbd
    have hf₀ : |f (uniformGrid a b N k) (u_seq k) -
        f (uniformGrid a b N k) (u (uniformGrid a b N k))| ≤ Lf * E k := by
      simpa [E, abs_sub_comm] using
        hf _ hmem0 (u_seq k) (u (uniformGrid a b N k))
          (by rw [abs_sub_comm]; exact hEk_r) (by simp [hr.le])
    have hf₁ : |f (uniformGrid a b N (k + 1)) (u_seq (k + 1)) -
        f (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1)))| ≤ Lf * E (k + 1) := by
      simpa [E, abs_sub_comm] using
        hf _ hmem1 (u_seq (k + 1)) (u (uniformGrid a b N (k + 1)))
          (by rw [abs_sub_comm]; exact hEk1_r) (by simp [hr.le])
    obtain ⟨heps_diff, heps_bd⟩ := imqFdParam_sub_imqParamC1_bound (f := f) (a := a) (b := b)
      (y₀ := u_seq k) (y₁ := u_seq (k + 1)) hh_pos hh1 hδ hLf hM₂0 hC₃0 (hbound _ hmem1)
      (hM₂ _ hmem1) (hM_ex _ hmem1).1 (by simpa [E, abs_sub_comm] using hf₀)
      (by simpa [E, abs_sub_comm] using hf₁) (hsol.derivWithin_eq hab hmem0).symm
      (hsol.derivWithin_eq hab hmem1).symm hCbd (by simpa [E, abs_sub_comm] using hEk1_δ)
      (by simpa [E, abs_sub_comm] using hEk_h) (by simpa [E, abs_sub_comm] using hEk1_h)
    have h_abs_u : |u (uniformGrid a b N (k + 1))| ≤ M₀ := by
      simpa [iteratedDerivWithin_zero] using hM₀ _ hmem1
    have h_abs_f : |f (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1)))| ≤ M₁ := by
      rw [← hsol.derivWithin_eq hab hmem1, ← iteratedDerivWithin_one]
      exact hM₁ _ hmem1
    let eps := imqFdParam (f (uniformGrid a b N k) (u_seq k))
      (f (uniformGrid a b N (k + 1)) (u_seq (k + 1))) h (u_seq (k + 1))
    let epsEx := imqParamC1 (u (uniformGrid a b N (k + 1)))
      (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N (k + 1)))
    have heps_h2 : |eps * h ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right heps_bd (sq_nonneg h)).trans hMfd_h2
    have hepsEx_h2 : |epsEx * h ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_sq]
      have hle_mfd : |epsEx| ≤ M_fd := (hM_ex _ hmem1).1.trans (by
        dsimp only [M_fd]; linarith [show 0 ≤ 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ by
          positivity])
      exact (mul_le_mul_of_nonneg_right hle_mfd (sq_nonneg h)).trans hMfd_h2
    have hpos : 0 < 1 + eps * h ^ 2 := one_add_pos_of_abs_le heps_h2
    have hu_step :
        u_seq (k + 2) = imqEulerStep f eps h (uniformGrid a b N (k + 1)) (u_seq (k + 1)) := by
      dsimp only [u_seq, eps]
      rw [adaptiveRbfSeq_succ, uniformGrid_apply, uniformGrid_apply]
      dsimp only [h]
      simp only [Nat.cast_add, Nat.cast_one]
    have hv_step :
        u (uniformGrid a b N (k + 2)) =
          imqEulerStep f eps h (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1))) +
            h * imqLocalTruncError u f eps h (uniformGrid a b N (k + 1)) := by
      rw [uniformGrid_succ]
      exact eq_add_mul_imqLocalTruncError u f eps hh_pos.ne' (uniformGrid a b N (k + 1))
    have hrec := imq_error_step_le hh_pos.le hpos
      (by rw [abs_sub_comm]; simpa [E] using hf₁) hu_step hv_step
    have hamp :
        imqAmpFactor eps h Lf ≤
          1 + h * (Lf + M_fd * h + Lf * M_fd * h ^ 2 / 2) :=
      imqAmpFactor_le_of_bound hLf hh_pos.le heps_bd hMfd_h2
    have hamp1 : imqAmpFactor eps h Lf ≤ 1 + h * (Lf + M_fd + Lf * M_fd / 2) := by
      refine hamp.trans ?_
      have hh2_1 : h ^ 2 ≤ 1 := by
        calc h ^ 2 = h * h := sq h
          _ ≤ 1 * 1 := mul_le_mul hh1 hh1 hh_pos.le zero_le_one
          _ = 1 := one_mul 1
      have hMfd_le : M_fd * h ≤ M_fd := mul_le_of_le_one_right hM_fd0 hh1
      have hprod_le : Lf * M_fd * h ^ 2 / 2 ≤ Lf * M_fd / 2 := by
        have h1 : Lf * M_fd * h ^ 2 ≤ Lf * M_fd :=
          mul_le_of_le_one_right (mul_nonneg hLf hM_fd0) hh2_1
        linarith only [h1]
      have hsum : Lf + M_fd * h + Lf * M_fd * h ^ 2 / 2 ≤ Lf + M_fd + Lf * M_fd / 2 := by
        linarith only [hMfd_le, hprod_le]
      have hmul := mul_le_mul_of_nonneg_left hsum hh_pos.le
      linarith only [hmul]
    have hut_ne : u (uniformGrid a b N (k + 1)) ≠ 0 :=
      abs_pos.mp (hδ.trans_le (hbound _ hmem1))
    have hτ_ex_bd :
        |imqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| ≤ Cτ_ex * h ^ 2 := by
      have h1 := hCτ_ex _ hmem1 h hmem2 hh_pos.ne'
        (by rwa [← imqParamC1_of_ne_zero hut_ne])
      rwa [← imqParamC1_of_ne_zero hut_ne, abs_of_pos hh_pos] at h1
    have hτ_sens := abs_imqLocalTruncError_sub_le hh_pos hh1 h_abs_u h_abs_f heps_h2 hepsEx_h2
    have hτ_bd :
        |imqLocalTruncError u f eps h (uniformGrid a b N (k + 1))| ≤
          Cτ_ex * h ^ 2 +
            C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
              (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2) := by
      calc |imqLocalTruncError u f eps h (uniformGrid a b N (k + 1))|
          ≤ |imqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| +
              |imqLocalTruncError u f eps h (uniformGrid a b N (k + 1)) -
                imqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| := by
            have h1 := abs_sub_le (imqLocalTruncError u f eps h (uniformGrid a b N (k + 1)))
              (imqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))) 0
            simp only [sub_zero] at h1
            linarith only [h1,
              abs_sub_comm (imqLocalTruncError u f eps h (uniformGrid a b N (k + 1)))
                (imqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1)))]
        _ ≤ Cτ_ex * h ^ 2 + C_sens * (h * |eps - epsEx|) := add_le_add hτ_ex_bd hτ_sens
        _ ≤ Cτ_ex * h ^ 2 +
              C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2) := by
            gcongr
            dsimp only [eps, epsEx]
            simpa [E, abs_sub_comm] using heps_diff
    set Fk : ℝ := (Finset.range (k + 2)).sup' (nonempty_range_succ _) E
    have hEk_Fk : E k ≤ Fk := Finset.le_sup' E (Finset.mem_range.mpr (by omega))
    have hEk1_Fk : E (k + 1) ≤ Fk := Finset.le_sup' E (Finset.mem_range.mpr (by omega))
    have hFk_nn : 0 ≤ Fk := (abs_nonneg _).trans hEk1_Fk
    have h_couple :
        C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
            (2 * M₂ / δ ^ 2) * (h * E (k + 1))) ≤
          C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk := by
      have h1 : E (k + 1) + E k ≤ 2 * Fk := by linarith only [hEk_Fk, hEk1_Fk]
      have h2 : h * E (k + 1) ≤ 1 * Fk := mul_le_mul hh1 hEk1_Fk (abs_nonneg _) zero_le_one
      calc C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
              (2 * M₂ / δ ^ 2) * (h * E (k + 1)))
          ≤ C_sens * ((2 * Lf / δ) * (2 * Fk) + (2 * M₂ / δ ^ 2) * (1 * Fk)) := by gcongr
        _ = C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk := by ring
    calc E (k + 2) ≤ imqAmpFactor eps h Lf * E (k + 1) +
            h * |imqLocalTruncError u f eps h (uniformGrid a b N (k + 1))| := hrec
      _ ≤ (1 + h * (Lf + M_fd + Lf * M_fd / 2)) * Fk +
            h * (C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk + C_τ * h ^ 2) := by
          gcongr
          refine hτ_bd.trans ?_
          calc Cτ_ex * h ^ 2 + C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                  (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2)
                = C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                    (2 * M₂ / δ ^ 2) * (h * E (k + 1))) + C_τ * h ^ 2 := by
                  dsimp only [C_τ]; ring
              _ ≤ C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk + C_τ * h ^ 2 := by
                  linarith only [h_couple]
      _ = (1 + h * Λ) * Fk + h * (C_τ * h ^ 2) := by dsimp only [Λ]; ring

/-- Tubular local-Lipschitz $O(h^2)$ global convergence for the self-adaptive finite-difference
IQ-RBF Euler rollout `adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀`:
if $u \in C^3([a, b])$ solves $u' = f(t, u)$ with $\lvert u(t) \rvert \ge \delta > 0$ on $[a, b]$
and $f(t, \cdot)$ is $L_f$-Lipschitz on the $r$-tube $\lvert y - u(t) \rvert \le r$, then for any
initial parameter `eps₀` and sufficiently small step size $h$, every iterate stays in the tube and
satisfies $\lvert u(t_n) - u_n \rvert \le C h^2$ for all $n \le N$. -/
theorem iq_fd_local_lipschitz_global_error_le
    {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ r Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hr : 0 < r) (hLf : 0 ≤ Lf)
    (hf : ∀ t ∈ Set.Icc a b, ∀ y₁ y₂,
      |y₁ - u t| ≤ r → |y₂ - u t| ≤ r → |f t y₁ - f t y₂| ≤ Lf * |y₁ - y₂|)
    (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |u (uniformGrid a b N n) -
          adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀ n| ≤ C * h ^ 2 := by
  obtain ⟨M₀, hM₀0, hM₀⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 0) (hu.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 1) (hu.of_le (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂⟩ :=
    exists_bound_iteratedDerivWithin_Icc hab (n := 2) (hu.of_le (by norm_num))
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_backwardDiff_second_deriv_bound hab hu
  obtain ⟨C_init, hC_init0, hC_init⟩ :=
    abs_iqLocalTruncError_le_of_contDiffOn hab (hu.of_le (by norm_num)) hsol (abs_nonneg eps₀)
  obtain ⟨Cτ_ex, hCτ_ex0, h₁, hh₁, hCτ_ex⟩ := abs_iqLocalTruncError_opt2_le hab hu hsol hδ hbound
  obtain ⟨M_ex, hM_ex0, hM_ex⟩ := exists_bound_paramC1_on_Icc hab hu hδ hbound
  let M_fd : ℝ := M_ex + 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ
  have hM_fd0 : 0 ≤ M_fd := by positivity
  let C_sens : ℝ := M₁ + 4 * M₀
  have hC_sens0 : 0 ≤ C_sens := by positivity
  let Λ : ℝ :=
    Lf + 2 * M_fd + Lf * M_fd / 2 + C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2)
  have hΛ0 : 0 ≤ Λ := by positivity
  let C_τ : ℝ := Cτ_ex + C_sens * (2 * C₃ / δ)
  have hC_τ0 : 0 ≤ C_τ := by positivity
  let C_fin : ℝ := Real.exp (Λ * (b - a)) * (C_init + (b - a) * C_τ)
  have hC_fin0 : 0 ≤ C_fin := mul_nonneg (Real.exp_pos _).le (by positivity)
  let m₁ : ℝ := min r (δ / 2)
  have hm₁ : 0 < m₁ := lt_min hr (by positivity)
  let h₀ : ℝ := min (min 1 h₁) (min (1 / (C_fin + 1)) (min (Real.sqrt (m₁ / (C_fin + 1)))
    (min (Real.sqrt (1 / (2 * M_fd + 1))) (Real.sqrt (1 / (2 * |eps₀| + 1))))))
  have hh₀ : 0 < h₀ := by
    refine lt_min (lt_min zero_lt_one hh₁) (lt_min (by positivity)
      (lt_min (Real.sqrt_pos.mpr (by positivity))
        (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))))
  refine ⟨C_fin, hC_fin0, h₀, hh₀, fun {N} hN ↦ ?_⟩
  intro h hhle n hn
  have hh_pos : 0 < h := uniformGrid_step_pos hab hN
  have hh1 : h ≤ 1 := hhle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh_h₁ : h ≤ h₁ := hhle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCh_le1 : C_fin * h ≤ 1 := by
    have h1 : h ≤ 1 / (C_fin + 1) := hhle.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_fin * h ≤ C_fin * (1 / (C_fin + 1)) := mul_le_mul_of_nonneg_left h1 hC_fin0
      _ ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith
  have hCh2_le : C_fin * h ^ 2 ≤ m₁ := by
    have h2 : h ≤ Real.sqrt (m₁ / (C_fin + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsq : h ^ 2 ≤ m₁ / (C_fin + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc C_fin * h ^ 2 ≤ C_fin * (m₁ / (C_fin + 1)) := mul_le_mul_of_nonneg_left hsq hC_fin0
      _ ≤ m₁ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hm₁]
  have hMfd_h2 : M_fd * h ^ 2 ≤ 1 / 2 := by
    have h3 : h ≤ Real.sqrt (1 / (2 * M_fd + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hsq : h ^ 2 ≤ 1 / (2 * M_fd + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h3 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc M_fd * h ^ 2 ≤ M_fd * (1 / (2 * M_fd + 1)) := mul_le_mul_of_nonneg_left hsq hM_fd0
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have heps0_h2 : |eps₀ * h ^ 2| ≤ 1 / 2 := by
    have h4 : h ≤ Real.sqrt (1 / (2 * |eps₀| + 1)) :=
      hhle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hsq : h ^ 2 ≤ 1 / (2 * |eps₀| + 1) := by
      have := pow_le_pow_left₀ hh_pos.le h4 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [abs_mul, abs_sq]
    calc |eps₀| * h ^ 2 ≤ |eps₀| * (1 / (2 * |eps₀| + 1)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let u_seq := adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀
  let E : ℕ → ℝ := fun k ↦ |u (uniformGrid a b N k) - u_seq k|
  have hE0 : E 0 = 0 := by simp [E, u_seq, hsol.init_eq]
  have hE1 : E 1 ≤ C_init * h ^ 2 := by
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hmem0 : uniformGrid a b N 0 ∈ Set.Icc a b := uniformGrid_mem_Icc hab.le (by omega)
    have hmem1 : uniformGrid a b N 0 + h ∈ Set.Icc a b := by
      rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le hN1
    have hloc := hC_init (uniformGrid a b N 0) hmem0 eps₀ le_rfl hh_pos.ne' hmem1 heps0_h2
    rw [abs_of_pos hh_pos] at hloc
    have heq1 : u (uniformGrid a b N 1) - u_seq 1 =
        h * iqLocalTruncError u f eps₀ h (uniformGrid a b N 0) := by
      rw [uniformGrid_succ, eq_add_mul_iqLocalTruncError u f eps₀ hh_pos.ne' (uniformGrid a b N 0)]
      dsimp only [u_seq]
      rw [adaptiveRbfSeq_one, uniformGrid_zero, hsol.init_eq]
      ring
    rw [show E 1 = |u (uniformGrid a b N 1) - u_seq 1| by rfl, heq1, abs_mul, abs_of_pos hh_pos]
    calc h * |iqLocalTruncError u f eps₀ h (uniformGrid a b N 0)|
        ≤ h * (C_init * h) := mul_le_mul_of_nonneg_left hloc hh_pos.le
      _ = C_init * h ^ 2 := by ring
  have hN_T : (N : ℝ) * h ≤ b - a := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  have hmain := two_step_gronwall_O_h_sq (E := E) hh_pos.le hΛ0 hC_init0 hC_τ0 hN_T
    (fun _ ↦ abs_nonneg _) hE0 hE1 le_rfl (fun k hk2 ih ↦ ?_)
  · exact hmain N le_rfl n hn
  · have hmem0 : uniformGrid a b N k ∈ Set.Icc a b := uniformGrid_mem_Icc hab.le (by omega)
    have hmem1 : uniformGrid a b N (k + 1) ∈ Set.Icc a b :=
      uniformGrid_mem_Icc hab.le (by omega)
    have hmem2 : uniformGrid a b N (k + 1) + h ∈ Set.Icc a b := by
      rw [← uniformGrid_succ]; exact uniformGrid_mem_Icc hab.le hk2
    have hEk_le : E k ≤ C_fin * h ^ 2 := ih k (by omega)
    have hEk1_le : E (k + 1) ≤ C_fin * h ^ 2 := ih (k + 1) le_rfl
    have hEk_r : E k ≤ r := hEk_le.trans (hCh2_le.trans (min_le_left _ _))
    have hEk1_r : E (k + 1) ≤ r := hEk1_le.trans (hCh2_le.trans (min_le_left _ _))
    have hEk1_δ : E (k + 1) ≤ δ / 2 := hEk1_le.trans (hCh2_le.trans (min_le_right _ _))
    have hEk_h : E k ≤ h := hEk_le.trans (by
      calc C_fin * h ^ 2 = (C_fin * h) * h := by ring
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hCh_le1 hh_pos.le
        _ = h := one_mul h)
    have hEk1_h : E (k + 1) ≤ h := hEk1_le.trans (by
      calc C_fin * h ^ 2 = (C_fin * h) * h := by ring
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hCh_le1 hh_pos.le
        _ = h := one_mul h)
    have hCbd := hC₃ (uniformGrid a b N k) hmem0 (uniformGrid a b N (k + 1)) hmem1 hh_pos.ne'
      (by rw [uniformGrid_succ]; ring)
    rw [abs_of_pos hh_pos] at hCbd
    have hf₀ : |f (uniformGrid a b N k) (u_seq k) -
        f (uniformGrid a b N k) (u (uniformGrid a b N k))| ≤ Lf * E k := by
      simpa [E, abs_sub_comm] using
        hf _ hmem0 (u_seq k) (u (uniformGrid a b N k))
          (by rw [abs_sub_comm]; exact hEk_r) (by simp [hr.le])
    have hf₁ : |f (uniformGrid a b N (k + 1)) (u_seq (k + 1)) -
        f (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1)))| ≤ Lf * E (k + 1) := by
      simpa [E, abs_sub_comm] using
        hf _ hmem1 (u_seq (k + 1)) (u (uniformGrid a b N (k + 1)))
          (by rw [abs_sub_comm]; exact hEk1_r) (by simp [hr.le])
    obtain ⟨heps_diff_imq, heps_bd_imq⟩ := imqFdParam_sub_imqParamC1_bound (f := f) (a := a)
      (b := b) (y₀ := u_seq k) (y₁ := u_seq (k + 1)) hh_pos hh1 hδ hLf hM₂0 hC₃0 (hbound _ hmem1)
      (hM₂ _ hmem1) (hM_ex _ hmem1).1 (by simpa [E, abs_sub_comm] using hf₀)
      (by simpa [E, abs_sub_comm] using hf₁) (hsol.derivWithin_eq hab hmem0).symm
      (hsol.derivWithin_eq hab hmem1).symm hCbd (by simpa [E, abs_sub_comm] using hEk1_δ)
      (by simpa [E, abs_sub_comm] using hEk_h) (by simpa [E, abs_sub_comm] using hEk1_h)
    let eps := iqFdParam (f (uniformGrid a b N k) (u_seq k))
      (f (uniformGrid a b N (k + 1)) (u_seq (k + 1))) h (u_seq (k + 1))
    let epsEx := iqParamC1 (u (uniformGrid a b N (k + 1)))
      (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N (k + 1)))
    have heps_sub_eq :
        |eps - epsEx| =
          |imqFdParam (f (uniformGrid a b N k) (u_seq k))
              (f (uniformGrid a b N (k + 1)) (u_seq (k + 1))) h (u_seq (k + 1)) -
            imqParamC1 (u (uniformGrid a b N (k + 1)))
              (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N (k + 1)))| / 2 := by
      dsimp only [eps, epsEx]
      rw [iqFdParam_eq_half_imqFdParam, iqParamC1_eq_half_imqParamC1, ← sub_div, abs_div, abs_two]
    have heps_diff :
        h * |eps - epsEx| ≤
          (2 * Lf / δ) * (E (k + 1) + E k) +
            (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2 := by
      rw [heps_sub_eq]
      have hhalf : h * (|imqFdParam (f (uniformGrid a b N k) (u_seq k))
            (f (uniformGrid a b N (k + 1)) (u_seq (k + 1))) h (u_seq (k + 1)) -
          imqParamC1 (u (uniformGrid a b N (k + 1)))
            (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N (k + 1)))| / 2) ≤
          h * |imqFdParam (f (uniformGrid a b N k) (u_seq k))
              (f (uniformGrid a b N (k + 1)) (u_seq (k + 1))) h (u_seq (k + 1)) -
            imqParamC1 (u (uniformGrid a b N (k + 1)))
              (iteratedDerivWithin 2 u (Set.Icc a b) (uniformGrid a b N (k + 1)))| := by
        gcongr; exact half_le_self (abs_nonneg _)
      exact hhalf.trans (by simpa [E, abs_sub_comm] using heps_diff_imq)
    have heps_bd : |eps| ≤ M_fd := by
      dsimp only [eps]
      rw [iqFdParam_eq_half_imqFdParam, abs_div, abs_two]
      exact (half_le_self (abs_nonneg _)).trans heps_bd_imq
    have h_abs_u : |u (uniformGrid a b N (k + 1))| ≤ M₀ := by
      simpa [iteratedDerivWithin_zero] using hM₀ _ hmem1
    have h_abs_f : |f (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1)))| ≤ M₁ := by
      rw [← hsol.derivWithin_eq hab hmem1, ← iteratedDerivWithin_one]
      exact hM₁ _ hmem1
    have heps_h2 : |eps * h ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right heps_bd (sq_nonneg h)).trans hMfd_h2
    have hepsEx_h2 : |epsEx * h ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_sq]
      have hle_mfd : |epsEx| ≤ M_fd := (hM_ex _ hmem1).2.trans (by
        have : M_ex / 2 ≤ M_ex := half_le_self hM_ex0
        dsimp only [M_fd]; linarith [show 0 ≤ 4 * Lf / δ + 2 * M₂ / δ ^ 2 + 2 * C₃ / δ by
          positivity])
      exact (mul_le_mul_of_nonneg_right hle_mfd (sq_nonneg h)).trans hMfd_h2
    have hpos : 0 < 1 + eps * h ^ 2 := one_add_pos_of_abs_le heps_h2
    have hu_step :
        u_seq (k + 2) = iqEulerStep f eps h (uniformGrid a b N (k + 1)) (u_seq (k + 1)) := by
      dsimp only [u_seq, eps]
      rw [adaptiveRbfSeq_succ, uniformGrid_apply, uniformGrid_apply]
      dsimp only [h]
      simp only [Nat.cast_add, Nat.cast_one]
    have hv_step :
        u (uniformGrid a b N (k + 2)) =
          iqEulerStep f eps h (uniformGrid a b N (k + 1)) (u (uniformGrid a b N (k + 1))) +
            h * iqLocalTruncError u f eps h (uniformGrid a b N (k + 1)) := by
      rw [uniformGrid_succ]
      exact eq_add_mul_iqLocalTruncError u f eps hh_pos.ne' (uniformGrid a b N (k + 1))
    have hrec := iq_error_step_le hh_pos.le hpos
      (by rw [abs_sub_comm]; simpa [E] using hf₁) hu_step hv_step
    have hamp :
        iqAmpFactor eps h Lf ≤
          1 + h * (Lf + 2 * M_fd * h + Lf * M_fd * h ^ 2 / 2) :=
      iqAmpFactor_le_of_bound hLf hh_pos.le heps_bd hMfd_h2
    have hamp1 : iqAmpFactor eps h Lf ≤ 1 + h * (Lf + 2 * M_fd + Lf * M_fd / 2) := by
      refine hamp.trans ?_
      have hh2_1 : h ^ 2 ≤ 1 := by
        calc h ^ 2 = h * h := sq h
          _ ≤ 1 * 1 := mul_le_mul hh1 hh1 hh_pos.le zero_le_one
          _ = 1 := one_mul 1
      have hMfd_le : M_fd * h ≤ M_fd := mul_le_of_le_one_right hM_fd0 hh1
      have hprod_le : Lf * M_fd * h ^ 2 / 2 ≤ Lf * M_fd / 2 := by
        have h1 : Lf * M_fd * h ^ 2 ≤ Lf * M_fd :=
          mul_le_of_le_one_right (mul_nonneg hLf hM_fd0) hh2_1
        linarith only [h1]
      have hsum : Lf + 2 * M_fd * h + Lf * M_fd * h ^ 2 / 2 ≤ Lf + 2 * M_fd + Lf * M_fd / 2 := by
        linarith only [hMfd_le, hprod_le]
      have hmul := mul_le_mul_of_nonneg_left hsum hh_pos.le
      linarith only [hmul]
    have hτ_ex_bd :
        |iqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| ≤ Cτ_ex * h ^ 2 := by
      have h1 := hCτ_ex _ hmem1 hh_pos.ne' (by rwa [abs_of_pos hh_pos]) hmem2
      rwa [abs_of_pos hh_pos] at h1
    have hτ_sens := abs_iqLocalTruncError_sub_le hh_pos hh1 h_abs_u h_abs_f heps_h2 hepsEx_h2
    have hτ_bd :
        |iqLocalTruncError u f eps h (uniformGrid a b N (k + 1))| ≤
          Cτ_ex * h ^ 2 +
            C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
              (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2) := by
      calc |iqLocalTruncError u f eps h (uniformGrid a b N (k + 1))|
          ≤ |iqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| +
              |iqLocalTruncError u f eps h (uniformGrid a b N (k + 1)) -
                iqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))| := by
            have h1 := abs_sub_le (iqLocalTruncError u f eps h (uniformGrid a b N (k + 1)))
              (iqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1))) 0
            simp only [sub_zero] at h1
            linarith only [h1,
              abs_sub_comm (iqLocalTruncError u f eps h (uniformGrid a b N (k + 1)))
                (iqLocalTruncError u f epsEx h (uniformGrid a b N (k + 1)))]
        _ ≤ Cτ_ex * h ^ 2 + C_sens * (h * |eps - epsEx|) := add_le_add hτ_ex_bd hτ_sens
        _ ≤ Cτ_ex * h ^ 2 +
              C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2) := by
            gcongr
    set Fk : ℝ := (Finset.range (k + 2)).sup' (nonempty_range_succ _) E
    have hEk_Fk : E k ≤ Fk := Finset.le_sup' E (Finset.mem_range.mpr (by omega))
    have hEk1_Fk : E (k + 1) ≤ Fk := Finset.le_sup' E (Finset.mem_range.mpr (by omega))
    have hFk_nn : 0 ≤ Fk := (abs_nonneg _).trans hEk1_Fk
    have h_couple :
        C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
            (2 * M₂ / δ ^ 2) * (h * E (k + 1))) ≤
          C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk := by
      have h1 : E (k + 1) + E k ≤ 2 * Fk := by linarith only [hEk_Fk, hEk1_Fk]
      have h2 : h * E (k + 1) ≤ 1 * Fk := mul_le_mul hh1 hEk1_Fk (abs_nonneg _) zero_le_one
      calc C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
              (2 * M₂ / δ ^ 2) * (h * E (k + 1)))
          ≤ C_sens * ((2 * Lf / δ) * (2 * Fk) + (2 * M₂ / δ ^ 2) * (1 * Fk)) := by gcongr
        _ = C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk := by ring
    calc E (k + 2) ≤ iqAmpFactor eps h Lf * E (k + 1) +
            h * |iqLocalTruncError u f eps h (uniformGrid a b N (k + 1))| := hrec
      _ ≤ (1 + h * (Lf + 2 * M_fd + Lf * M_fd / 2)) * Fk +
            h * (C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk + C_τ * h ^ 2) := by
          gcongr
          refine hτ_bd.trans ?_
          calc Cτ_ex * h ^ 2 + C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                  (2 * M₂ / δ ^ 2) * (h * E (k + 1)) + (2 * C₃ / δ) * h ^ 2)
                = C_sens * ((2 * Lf / δ) * (E (k + 1) + E k) +
                    (2 * M₂ / δ ^ 2) * (h * E (k + 1))) + C_τ * h ^ 2 := by
                  dsimp only [C_τ]; ring
              _ ≤ C_sens * (4 * Lf / δ + 2 * M₂ / δ ^ 2) * Fk + C_τ * h ^ 2 := by
                  linarith only [h_couple]
      _ = (1 + h * Λ) * Fk + h * (C_τ * h ^ 2) := by dsimp only [Λ]; ring

/-- Global-Lipschitz $O(h^2)$ convergence for the self-adaptive finite-difference IMQ-RBF Euler
rollout `adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀`. -/
theorem imq_fd_global_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |u (uniformGrid a b N n) -
          adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀ n| ≤ C * h ^ 2 :=
  imq_fd_local_lipschitz_global_error_le hab hu hsol hδ hbound one_pos hLf
    (fun t _ y₁ y₂ _ _ ↦ hf t y₁ y₂) eps₀

/-- Global-Lipschitz $O(h^2)$ convergence for the self-adaptive finite-difference IQ-RBF Euler
rollout `adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀`. -/
theorem iq_fd_global_error_le {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (eps₀ : ℝ) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (b - a) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |u (uniformGrid a b N n) -
          adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀ n| ≤ C * h ^ 2 :=
  iq_fd_local_lipschitz_global_error_le hab hu hsol hδ hbound one_pos hLf
    (fun t _ y₁ y₂ _ _ ↦ hf t y₁ y₂) eps₀

/-- Global convergence as $N \to \infty$ for the self-adaptive finite-difference IMQ-RBF Euler
rollout `adaptiveRbfSeq (imqEulerStep f) imqFdParam` along any index sequence $n_N \le N$. -/
theorem imq_fd_tendsto_zero {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ} {n : ℕ → ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (eps₀ : ℝ) (hn : ∀ N, n N ≤ N) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (b - a) / (N : ℝ)
      |u (uniformGrid a b N (n N)) -
        adaptiveRbfSeq (imqEulerStep f) imqFdParam f a h u₀ eps₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, _, hh₀, hbd⟩ := imq_fd_global_error_le hab hu hsol hδ hbound hLf hf eps₀
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_gridSq_zero a b C)
  filter_upwards [eventually_div_le_pos (a := a) (b := b) hh₀] with N ⟨hN, hle⟩
  exact hbd hN hle (n N) (hn N)

/-- Global convergence as $N \to \infty$ for the self-adaptive finite-difference IQ-RBF Euler
rollout `adaptiveRbfSeq (iqEulerStep f) iqFdParam` along any index sequence $n_N \le N$. -/
theorem iq_fd_tendsto_zero {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b u₀ δ Lf : ℝ} {n : ℕ → ℕ}
    (hab : a < b) (hu : ContDiffOn ℝ 3 u (Set.Icc a b))
    (hsol : IsIvpSolutionOn f a b u₀ u) (hδ : 0 < δ)
    (hbound : ∀ t ∈ Set.Icc a b, δ ≤ |u t|) (hLf : 0 ≤ Lf)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|) (eps₀ : ℝ) (hn : ∀ N, n N ≤ N) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (b - a) / (N : ℝ)
      |u (uniformGrid a b N (n N)) -
        adaptiveRbfSeq (iqEulerStep f) iqFdParam f a h u₀ eps₀ (n N)|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, _, hh₀, hbd⟩ := iq_fd_global_error_le hab hu hsol hδ hbound hLf hf eps₀
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_const_mul_gridSq_zero a b C)
  filter_upwards [eventually_div_le_pos (a := a) (b := b) hh₀] with N ⟨hN, hle⟩
  exact hbd hN hle (n N) (hn N)

/-! ### 4. Non-Vacuity Sanity Checks -/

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

/-- Non-vacuity witness applying `imq_fd_global_error_le` and `iq_fd_global_error_le` to the
exponential IVP $u' = u$ on $[0, 1]$ with $u(0) = 1$ and initial shape parameter `eps₀ = -1`. -/
theorem exp_fd_global_convergence_sanity :
    (∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |Real.exp (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (imqEulerStep fun _ y ↦ y) imqFdParam (fun _ y ↦ y) 0 h 1 (-1) n| ≤
          C * h ^ 2) ∧
    (∃ C ≥ 0, ∃ h₀ > 0, ∀ {N : ℕ}, N ≠ 0 →
      let h : ℝ := (1 - 0) / (N : ℝ)
      h ≤ h₀ → ∀ n ≤ N,
        |Real.exp (uniformGrid 0 1 N n) -
          adaptiveRbfSeq (iqEulerStep fun _ y ↦ y) iqFdParam (fun _ y ↦ y) 0 h 1 (-1 / 2) n| ≤
          C * h ^ 2) := by
  have hu : ContDiffOn ℝ 3 Real.exp (Set.Icc (0 : ℝ) 1) :=
    (Real.contDiff_exp (n := 3)).contDiffOn
  have hsol : IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp :=
    isIvpSolutionOn_iff.mpr
      ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ |Real.exp t| :=
    fun t ht ↦ (Real.one_le_exp ht.1).trans (le_abs_self _)
  have hf : ∀ (_ : ℝ) (x y : ℝ), |x - y| ≤ 1 * |x - y| := fun _ x y ↦ by rw [one_mul]
  exact ⟨imq_fd_global_error_le zero_lt_one hu hsol one_pos hbound zero_le_one hf (-1),
    iq_fd_global_error_le zero_lt_one hu hsol one_pos hbound zero_le_one hf (-1 / 2)⟩

end Papers.arxiv_2105_05446
