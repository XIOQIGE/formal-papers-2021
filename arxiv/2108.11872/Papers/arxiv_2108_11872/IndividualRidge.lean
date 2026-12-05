module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.Setup

/-!
# Excess Risk Bounds for Individual Ridge Regression Grids

Formalization of spectral error functions, exact ridge excess risk formulas, monotonicity around
$\lambda_{\star}$, discretization bounds for fine uniform, coarse uniform, and logarithmic ridge
grids, and uniform risk-inflation suprema for ridge regression.

## Main declarations

- `Papers.arxiv_2108_11872.ridgeErrorFun`,
  `Papers.arxiv_2108_11872.coarseRidgeErrorFun`,
  `Papers.arxiv_2108_11872.logRidgeErrorFun`,
  `Papers.arxiv_2108_11872.logRidgeGridLam`: spectral error functions $G^{\mathrm{Ridge}}$,
  $G^{\mathrm{Coarse\ Ridge}}$, and $G^{\log\text{-Ridge}}$, and logarithmic grid penalties.
- `Papers.arxiv_2108_11872.LinearRegressionModel.excessRisk_ridgeShrinker`,
  `Papers.arxiv_2108_11872.ridgeTerm`,
  `Papers.arxiv_2108_11872.ridgeTerm_add_mono`,
  `Papers.arxiv_2108_11872.ridgeTerm_sub_mono`: exact ridge excess risk decomposition and
  monotonicity in the distance from $\lambda_{\star}$.
- `Papers.arxiv_2108_11872.ridge_fine_discretization_bounds`: two-sided discretization bounds
  for fine uniform ridge grids $\mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k)$.
- `Papers.arxiv_2108_11872.sSup_ridgeErrorFun_mul_add`,
  `Papers.arxiv_2108_11872.sSup_coarseRidgeErrorFun_mul_add`,
  `Papers.arxiv_2108_11872.sSup_logRidgeErrorFun_mul_add`: exact uniform risk-inflation
  suprema over $(0, s_1]$ for fine uniform, coarse uniform, and logarithmic ridge grids.
- `Papers.arxiv_2108_11872.ridge_coarse_discretization_bounds`: two-sided discretization bounds
  for coarse uniform ridge grids $\mathcal{C}^{\mathrm{Ridge}}(0, k)$.
- `Papers.arxiv_2108_11872.log_ridge_lower_bound_counterexample`,
  `Papers.arxiv_2108_11872.log_ridge_upper_bound_counterexample`,
  `Papers.arxiv_2108_11872.log_ridge_discretization_bounds`,
  `Papers.arxiv_2108_11872.log_ridge_linear_upper_bound`: counterexamples to the un-squared
  logarithmic-grid lower bound and unit-constant quadratic upper bound, together with the sharp
  repaired two-sided logarithmic-grid discretization theorem.

## Source correspondence

- Fine uniform ridge grid bounds and risk-inflation suprema: Section 2.1.1 and Appendix B.6.
- Coarse uniform ridge grid bounds: Appendix A.5.1 and Appendix B.6.
- Logarithmic ridge grid bounds: Appendix A.5.1 and Appendix B.9.2.

## Formalization Notes

- Logarithmic-grid discretization lower bound (Appendix A.5.1): the source states a lower bound
  prefactor of $\min\{\varepsilon, 1 - \varepsilon\} / 12$, omitting the square on
  $\min\{\varepsilon, 1 - \varepsilon\}$ arising from $(\lambda_j - \lambda_{\star})^2$. For
  instance, on the unit-variance one-dimensional Gaussian model with
  $\lambda_{\min} = e^{-1}$, $k = 5$, $j_{\star} = 3$, and $\varepsilon = 1/20$, the excess risk
  is strictly smaller than $(\min\{\varepsilon, 1 - \varepsilon\} / 12) \lambda_{\star}
  \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$
  (`Papers.arxiv_2108_11872.log_ridge_lower_bound_counterexample`). The sharp two-sided
  discretization bounds scale quadratically as $\min\{\varepsilon, 1 - \varepsilon\}^2$ with
  prefactors $1/36$ and $4$ (and indeed $2$ on the upper bound;
  `Papers.arxiv_2108_11872.log_ridge_discretization_bounds`). Moreover, without a constant
  factor $> 1$, the un-inflated quadratic upper bound
  $\min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star}
  \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$ also fails, e.g., at
  $\lambda_{\min} = 10^{-4}$, $k = 29$, $j_{\star} = 3$, and $\varepsilon = 1/13$
  (`Papers.arxiv_2108_11872.log_ridge_upper_bound_counterexample`), whereas the weaker linear
  upper bound $\min\{\varepsilon, 1 - \varepsilon\} \lambda_{\star}
  \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$ holds because
  $2 \min\{\varepsilon, 1 - \varepsilon\}^2 \le \min\{\varepsilon, 1 - \varepsilon\}$ for
  $\varepsilon \in (0, 1)$ (`Papers.arxiv_2108_11872.log_ridge_linear_upper_bound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Spectral Error Functions and Logarithmic Grid Penalties -/

/-- Spectral error function $G^{\mathrm{Ridge}}(s)$ for ridge regression on a fine uniform grid,
defined by $\delta^2 / (\lambda_{\star} s^2)$ for $s > \lambda_{\star}$ and
$\delta^2 s / \lambda_{\star}^4$ for $s \le \lambda_{\star}$. -/
def ridgeErrorFun (lamStar δ s : ℝ) : ℝ :=
  δ ^ 2 * if lamStar < s then (lamStar * s ^ 2)⁻¹ else s / lamStar ^ 4

theorem ridgeErrorFun_def (lamStar δ s : ℝ) :
    ridgeErrorFun lamStar δ s =
      δ ^ 2 * if lamStar < s then (lamStar * s ^ 2)⁻¹ else s / lamStar ^ 4 := rfl

@[simp, grind =]
theorem ridgeErrorFun_apply (lamStar δ s : ℝ) :
    ridgeErrorFun lamStar δ s =
      δ ^ 2 * if lamStar < s then (lamStar * s ^ 2)⁻¹ else s / lamStar ^ 4 := rfl

/-- `ridgeErrorFun lamStar δ 0` vanishes whenever `0 ≤ lamStar`. -/
theorem ridgeErrorFun_zero {lamStar : ℝ} (hlam : 0 ≤ lamStar) (δ : ℝ) :
    ridgeErrorFun lamStar δ 0 = 0 := by
  rw [ridgeErrorFun_apply]
  split_ifs with h
  · linarith
  · simp

/-- Spectral error function $G^{\mathrm{Coarse\ Ridge}}(s)$ for ridge regression on a coarse
uniform grid, defined by
$\frac{s}{\lambda_{\star}(s + \lambda_{\star})} \min\{(\delta / s)^2, 1\}$. -/
def coarseRidgeErrorFun (lamStar δ s : ℝ) : ℝ :=
  (s / (lamStar * (s + lamStar))) * min ((δ / s) ^ 2) 1

theorem coarseRidgeErrorFun_def (lamStar δ s : ℝ) :
    coarseRidgeErrorFun lamStar δ s =
      (s / (lamStar * (s + lamStar))) * min ((δ / s) ^ 2) 1 := rfl

@[simp, grind =]
theorem coarseRidgeErrorFun_apply (lamStar δ s : ℝ) :
    coarseRidgeErrorFun lamStar δ s =
      (s / (lamStar * (s + lamStar))) * min ((δ / s) ^ 2) 1 := rfl

/-- `coarseRidgeErrorFun lamStar δ 0` vanishes for all `lamStar` and `δ`. -/
theorem coarseRidgeErrorFun_zero (lamStar δ : ℝ) :
    coarseRidgeErrorFun lamStar δ 0 = 0 := by
  rw [coarseRidgeErrorFun_apply, zero_div, zero_mul]

/-- Spectral error function $G^{\log\text{-Ridge}}(s)$ for ridge regression on a logarithmic grid,
defined by
$\frac{\log^2(1 / \lambda_{\min})}{(k - 1)^2} \frac{s \lambda_{\star}}{(\lambda_{\star} + s)^3}$.
-/
def logRidgeErrorFun (lamMin lamStar : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ((Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2) * ((s * lamStar) / (lamStar + s) ^ 3)

theorem logRidgeErrorFun_def (lamMin lamStar : ℝ) (k : ℕ) (s : ℝ) :
    logRidgeErrorFun lamMin lamStar k s =
      ((Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2) * ((s * lamStar) / (lamStar + s) ^ 3) := rfl

@[simp, grind =]
theorem logRidgeErrorFun_apply (lamMin lamStar : ℝ) (k : ℕ) (s : ℝ) :
    logRidgeErrorFun lamMin lamStar k s =
      ((Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2) * ((s * lamStar) / (lamStar + s) ^ 3) := rfl

/-- `logRidgeErrorFun lamMin lamStar k 0` vanishes for all `lamMin`, `lamStar`, and `k`. -/
theorem logRidgeErrorFun_zero (lamMin lamStar : ℝ) (k : ℕ) :
    logRidgeErrorFun lamMin lamStar k 0 = 0 := by
  rw [logRidgeErrorFun_apply, zero_mul, zero_div, mul_zero]

/-- Penalty parameter $\lambda_m = \exp(-m \log(1 / \lambda_{\min}) / (k - 1))$ at index `m`
of the logarithmic ridge grid `logRidgeGrid lamMin k`. -/
def logRidgeGridLam (lamMin : ℝ) (k : ℕ) (m : ℕ) : ℝ :=
  Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ)))

theorem logRidgeGridLam_def (lamMin : ℝ) (k : ℕ) (m : ℕ) :
    logRidgeGridLam lamMin k m =
      Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ))) := rfl

@[simp, grind =]
theorem logRidgeGridLam_apply (lamMin : ℝ) (k : ℕ) (m : ℕ) :
    logRidgeGridLam lamMin k m =
      Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ))) := rfl

/-! ### Exact Ridge Excess Risk Identity and Monotonicity -/

/-- Per-eigenvalue excess risk kernel
$\frac{s (\lambda - \lambda_{\star})^2}{(\lambda + s)^2 (\lambda_{\star} + s)}$ for ridge
regression at penalty `lam` and eigenvalue `s`. -/
def ridgeTerm (s optLam lam : ℝ) : ℝ :=
  (s * (lam - optLam) ^ 2) / ((lam + s) ^ 2 * (optLam + s))

theorem ridgeTerm_def (s optLam lam : ℝ) :
    ridgeTerm s optLam lam = (s * (lam - optLam) ^ 2) / ((lam + s) ^ 2 * (optLam + s)) := rfl

@[simp, grind =]
theorem ridgeTerm_apply (s optLam lam : ℝ) :
    ridgeTerm s optLam lam = (s * (lam - optLam) ^ 2) / ((lam + s) ^ 2 * (optLam + s)) := rfl

private lemma ridgeTerm_diff_eq {s optLam l₁ l₂ : ℝ}
    (hl₁ : l₁ + s ≠ 0) (hl₂ : l₂ + s ≠ 0) (hopt : optLam + s ≠ 0) :
    ridgeTerm s optLam l₂ - ridgeTerm s optLam l₁ =
      s * (l₂ - l₁) * (s + optLam) *
        ((l₂ - optLam) * (l₁ + s) + (l₁ - optLam) * (l₂ + s)) /
        ((l₂ + s) ^ 2 * (l₁ + s) ^ 2 * (optLam + s)) := by
  rw [ridgeTerm_apply, ridgeTerm_apply]
  field_simp
  ring

/-- Monotonicity of `ridgeTerm s optLam` to the right of `optLam`: for `0 ≤ Δ₁ ≤ Δ₂`,
`ridgeTerm s optLam (optLam + Δ₁) ≤ ridgeTerm s optLam (optLam + Δ₂)`. -/
theorem ridgeTerm_add_mono {s optLam Δ₁ Δ₂ : ℝ}
    (hs : 0 < s) (hopt : 0 < optLam) (h₁ : 0 ≤ Δ₁) (h₁₂ : Δ₁ ≤ Δ₂) :
    ridgeTerm s optLam (optLam + Δ₁) ≤ ridgeTerm s optLam (optLam + Δ₂) := by
  rw [← sub_nonneg, ridgeTerm_diff_eq (by linarith) (by linarith) (by linarith)]
  have hd : 0 ≤ Δ₂ - Δ₁ := sub_nonneg.mpr h₁₂
  have h₂ : 0 ≤ Δ₂ := h₁.trans h₁₂
  have hs1 : 0 ≤ optLam + Δ₁ + s := by linarith
  have hs2 : 0 ≤ optLam + Δ₂ + s := by linarith
  rw [show s * (optLam + Δ₂ - (optLam + Δ₁)) * (s + optLam) *
        ((optLam + Δ₂ - optLam) * (optLam + Δ₁ + s) +
          (optLam + Δ₁ - optLam) * (optLam + Δ₂ + s)) =
      s * (Δ₂ - Δ₁) * (s + optLam) *
        (Δ₂ * (optLam + Δ₁ + s) + Δ₁ * (optLam + Δ₂ + s)) by ring]
  positivity

/-- Monotonicity of `ridgeTerm s optLam` to the left of `optLam`: for `0 ≤ Δ₁ ≤ Δ₂ ≤ optLam`,
`ridgeTerm s optLam (optLam - Δ₁) ≤ ridgeTerm s optLam (optLam - Δ₂)`. -/
theorem ridgeTerm_sub_mono {s optLam Δ₁ Δ₂ : ℝ}
    (hs : 0 < s) (hopt : 0 < optLam) (h₁ : 0 ≤ Δ₁) (h₁₂ : Δ₁ ≤ Δ₂) (h₂ : Δ₂ ≤ optLam) :
    ridgeTerm s optLam (optLam - Δ₁) ≤ ridgeTerm s optLam (optLam - Δ₂) := by
  rw [← sub_nonneg, ridgeTerm_diff_eq (by linarith) (by linarith) (by linarith)]
  have hd : 0 ≤ Δ₂ - Δ₁ := sub_nonneg.mpr h₁₂
  have h₂' : 0 ≤ Δ₂ := h₁.trans h₁₂
  have hs1 : 0 ≤ optLam - Δ₁ + s := by linarith
  have hs2 : 0 ≤ optLam - Δ₂ + s := by linarith
  rw [show s * (optLam - Δ₂ - (optLam - Δ₁)) * (s + optLam) *
        ((optLam - Δ₂ - optLam) * (optLam - Δ₁ + s) +
          (optLam - Δ₁ - optLam) * (optLam - Δ₂ + s)) =
      s * (Δ₂ - Δ₁) * (s + optLam) *
        (Δ₂ * (optLam - Δ₁ + s) + Δ₁ * (optLam - Δ₂ + s)) by ring]
  positivity

section ExcessRiskAndBracketing

variable {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]

/-- Exact excess estimation risk of ridge regression at penalty `lam ≥ 0`:
$$\mathcal{E}(\widehat{\beta}_{\lambda}) =
  \frac{\psi}{d} \sum_{i = 1}^{r}
    \frac{s_i (\lambda - \lambda_{\star})^2}{(\lambda + s_i)^2 (\lambda_{\star} + s_i)}.$$ -/
theorem LinearRegressionModel.excessRisk_ridgeShrinker
    (M : LinearRegressionModel n d Ω) (lam : ℝ) (hlam : 0 ≤ lam) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) =
      (M.ψ / d) * ∑ i : Fin M.sampleCov.rank,
        (M.posEigenvalues i * (lam - M.optLam) ^ 2) /
          ((lam + M.posEigenvalues i) ^ 2 * (M.optLam + M.posEigenvalues i)) := by
  rw [M.excessRisk_spectralShrinker (ridgeShrinker lam)]
  have hopt : 0 < M.optLam := M.optLam_pos
  have hsum :
      M.optLam * ∑ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          (1 - ridgeShrinker lam (M.posEigenvalues i) * M.posEigenvalues i -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 =
      ∑ i : Fin M.sampleCov.rank,
        (M.posEigenvalues i * (lam - M.optLam) ^ 2) /
          ((lam + M.posEigenvalues i) ^ 2 * (M.optLam + M.posEigenvalues i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    have hsl : M.posEigenvalues i + lam ≠ 0 := by linarith
    have hos : M.optLam + M.posEigenvalues i ≠ 0 := by linarith
    rw [ridgeShrinker_apply]; field_simp; ring
  rw [← hsum]; ring

private lemma excessRisk_ridgeShrinker_eq_sum_ridgeTerm
    (M : LinearRegressionModel n d Ω) {lam : ℝ} (hlam : 0 ≤ lam) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) =
      (M.ψ / d) * ∑ i : Fin M.sampleCov.rank,
        ridgeTerm (M.posEigenvalues i) M.optLam lam := by
  rw [M.excessRisk_ridgeShrinker lam hlam]
  exact congrArg ((M.ψ / d) * ·) (Finset.sum_congr rfl fun i _ => (ridgeTerm_apply _ _ _).symm)

/-- Monotonicity of ridge excess risk for penalties at or above `M.optLam`. -/
theorem LinearRegressionModel.excessRisk_ridgeShrinker_mono_right
    (M : LinearRegressionModel n d Ω) {lam₁ lam₂ : ℝ}
    (h₁ : M.optLam ≤ lam₁) (h₁₂ : lam₁ ≤ lam₂) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam₁)) ≤
      M.excessRisk (M.spectralShrinker (ridgeShrinker lam₂)) := by
  have hopt : 0 < M.optLam := M.optLam_pos
  rw [excessRisk_ridgeShrinker_eq_sum_ridgeTerm M (hopt.le.trans h₁),
    excessRisk_ridgeShrinker_eq_sum_ridgeTerm M (hopt.le.trans (h₁.trans h₁₂))]
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [show lam₁ = M.optLam + (lam₁ - M.optLam) by ring,
    show lam₂ = M.optLam + (lam₂ - M.optLam) by ring]
  exact ridgeTerm_add_mono (M.posEigenvalues_pos i) hopt (sub_nonneg.mpr h₁)
    (sub_le_sub_right h₁₂ M.optLam)

/-- Monotonicity of ridge excess risk for penalties in `[0, M.optLam]`. -/
theorem LinearRegressionModel.excessRisk_ridgeShrinker_mono_left
    (M : LinearRegressionModel n d Ω) {lam₁ lam₂ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₂₁ : lam₂ ≤ lam₁) (h₁ : lam₁ ≤ M.optLam) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam₁)) ≤
      M.excessRisk (M.spectralShrinker (ridgeShrinker lam₂)) := by
  have hopt : 0 < M.optLam := M.optLam_pos
  rw [excessRisk_ridgeShrinker_eq_sum_ridgeTerm M (h₂.trans h₂₁),
    excessRisk_ridgeShrinker_eq_sum_ridgeTerm M h₂]
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [show lam₁ = M.optLam - (M.optLam - lam₁) by ring,
    show lam₂ = M.optLam - (M.optLam - lam₂) by ring]
  exact ridgeTerm_sub_mono (M.posEigenvalues_pos i) hopt (sub_nonneg.mpr h₁)
    (sub_le_sub_left h₂₁ M.optLam) (sub_le_self M.optLam h₂)

private lemma classExcessRisk_ridgeGrid_eq_min
    (M : LinearRegressionModel n d Ω) (lam : ℕ → ℝ) {k j₁ j₂ : ℕ}
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hnonneg : ∀ m < k, 0 ≤ lam m)
    (hbrack : ∀ m < k,
      (lam m ≤ lam j₁ ∧ lam j₁ ≤ M.optLam) ∨ (M.optLam ≤ lam j₂ ∧ lam j₂ ≤ lam m)) :
    M.classExcessRisk
        (@Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) (fun m => ridgeShrinker (lam m))
          (Finset.range k)) =
      min (M.excessRisk (M.spectralShrinker (ridgeShrinker (lam j₁))))
        (M.excessRisk (M.spectralShrinker (ridgeShrinker (lam j₂)))) := by
  classical
  set C : Finset (ℝ → ℝ) :=
    @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) (fun m => ridgeShrinker (lam m))
      (Finset.range k)
  have hC : C.Nonempty :=
    @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
      (Finset.nonempty_range_iff.mpr (by omega)) _
  refine le_antisymm ?_ ?_
  · rw [M.classExcessRisk_eq_min' C hC]
    refine le_min ?_ ?_
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem (fun m => ridgeShrinker (lam m)) (Finset.mem_range.mpr hj₁)))
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem (fun m => ridgeShrinker (lam m)) (Finset.mem_range.mpr hj₂)))
  · rw [M.le_classExcessRisk_iff C hC]
    intro Φ hΦ
    obtain ⟨m, hm, rfl⟩ := (@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _) _ _ _).mp hΦ
    have hm' : m < k := Finset.mem_range.mp hm
    rcases hbrack m hm' with ⟨hmj, hjopt⟩ | ⟨hoptj, hjm⟩
    · exact (min_le_left _ _).trans
        (M.excessRisk_ridgeShrinker_mono_left (hnonneg m hm') hmj hjopt)
    · exact (min_le_right _ _).trans (M.excessRisk_ridgeShrinker_mono_right hoptj hjm)

private lemma mul_integral_spectralMeasure_eq
    (M : LinearRegressionModel n d Ω) {c : ℝ} {G : ℝ → ℝ} (hG0 : G 0 = 0) (hψ : M.ψ = 1) :
    c * M.optLam * ∫ s, G s ∂(M.spectralMeasure : Measure ℝ) =
      (M.ψ / d) * ∑ i : Fin M.sampleCov.rank, c * (M.optLam * G (M.posEigenvalues i)) := by
  rw [M.integral_spectralMeasure_of_zero_eq_zero hG0, hψ]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma excessRisk_ridgeShrinker_le_of_pointwise
    (M : LinearRegressionModel n d Ω) {lam c : ℝ} (hlam : 0 ≤ lam)
    {G : ℝ → ℝ} (hG0 : G 0 = 0) (hψ : M.ψ = 1)
    (hpt : ∀ s > 0, ridgeTerm s M.optLam lam ≤ c * (M.optLam * G s)) :
    M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) ≤
      c * M.optLam * ∫ s, G s ∂(M.spectralMeasure : Measure ℝ) := by
  rw [excessRisk_ridgeShrinker_eq_sum_ridgeTerm M hlam, mul_integral_spectralMeasure_eq M hG0 hψ]
  have hψpos : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hpt (M.posEigenvalues i) (M.posEigenvalues_pos i)) (by positivity)

private lemma le_excessRisk_ridgeShrinker_of_pointwise
    (M : LinearRegressionModel n d Ω) {lam c : ℝ} (hlam : 0 ≤ lam)
    {G : ℝ → ℝ} (hG0 : G 0 = 0) (hψ : M.ψ = 1)
    (hpt : ∀ s > 0, c * (M.optLam * G s) ≤ ridgeTerm s M.optLam lam) :
    c * M.optLam * ∫ s, G s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.excessRisk (M.spectralShrinker (ridgeShrinker lam)) := by
  rw [excessRisk_ridgeShrinker_eq_sum_ridgeTerm M hlam, mul_integral_spectralMeasure_eq M hG0 hψ]
  have hψpos : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hpt (M.posEigenvalues i) (M.posEigenvalues_pos i)) (by positivity)

end ExcessRiskAndBracketing

/-! ### Fine Uniform Ridge Grid Discretization Bounds -/

private lemma sq_le_sq_of_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  gcongr

private lemma sq_le_four_sq_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 2 * y) :
    x ^ 2 ≤ 4 * y ^ 2 := by
  calc x ^ 2 ≤ (2 * y) ^ 2 := by gcongr
    _ = 4 * y ^ 2 := by ring

private lemma add_cube_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ 3 ≤ (a + b) ^ 3 ∧ (a + b) ^ 3 ≤ 8 * b ^ 3 := by
  have hb : 0 ≤ b := ha.trans hab
  refine ⟨?_, ?_⟩
  · have h : b ≤ a + b := by linarith
    gcongr
  · have h : a + b ≤ 2 * b := by linarith
    calc (a + b) ^ 3 ≤ (2 * b) ^ 3 := by gcongr
      _ = 8 * b ^ 3 := by ring

private lemma ridgeErrorFun_kernel_bounds {optLam : ℝ} (δ : ℝ) {s : ℝ}
    (hopt : 0 < optLam) (hs : 0 < s) :
    (1 / 8 : ℝ) * (optLam * ridgeErrorFun optLam δ s) ≤ s * δ ^ 2 / (optLam + s) ^ 3 ∧
      s * δ ^ 2 / (optLam + s) ^ 3 ≤ optLam * ridgeErrorFun optLam δ s := by
  rw [ridgeErrorFun_apply]
  have hds : 0 ≤ δ ^ 2 * s := by positivity
  split_ifs with hlt
  · rw [show optLam * (δ ^ 2 * (optLam * s ^ 2)⁻¹) = δ ^ 2 / s ^ 2 by field_simp]
    obtain ⟨hpow2, hpow1⟩ := add_cube_bounds hopt.le hlt.le
    refine ⟨?_, ?_⟩
    · rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      calc δ ^ 2 * (optLam + s) ^ 3 ≤ δ ^ 2 * (8 * s ^ 3) := by gcongr
        _ = s * δ ^ 2 * (8 * s ^ 2) := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc s * δ ^ 2 * s ^ 2 = δ ^ 2 * s ^ 3 := by ring
        _ ≤ δ ^ 2 * (optLam + s) ^ 3 := by gcongr
  · obtain ⟨hpow2, hpow1⟩ := add_cube_bounds hs.le (not_lt.mp hlt)
    rw [add_comm s optLam] at hpow1 hpow2
    rw [show optLam * (δ ^ 2 * (s / optLam ^ 4)) = δ ^ 2 * s / optLam ^ 3 by field_simp]
    refine ⟨?_, ?_⟩
    · rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      calc δ ^ 2 * s * (optLam + s) ^ 3 ≤ δ ^ 2 * s * (8 * optLam ^ 3) := by gcongr
        _ = s * δ ^ 2 * (8 * optLam ^ 3) := by ring
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc s * δ ^ 2 * optLam ^ 3 = δ ^ 2 * s * optLam ^ 3 := by ring
        _ ≤ δ ^ 2 * s * (optLam + s) ^ 3 := by gcongr

private lemma ridgeTerm_fine_left_lower {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ : 0 ≤ δ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hlam0 : 0 ≤ optLam - eps * δ) (hs : 0 < s) :
    (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) ≤
      ridgeTerm s optLam (optLam - eps * δ) := by
  have hmin_sq : min (1 - eps) eps ^ 2 ≤ eps ^ 2 :=
    sq_le_sq_of_nonneg_le (le_min (sub_nonneg.mpr heps1) heps0) (min_le_right (1 - eps) eps)
  have hden : (optLam - eps * δ + s) ^ 2 ≤ (optLam + s) ^ 2 :=
    sq_le_sq_of_nonneg_le (by linarith) (by nlinarith)
  rw [show (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) =
      ((1 / 4 : ℝ) * min (1 - eps) eps ^ 2) *
        ((1 / 8 : ℝ) * (optLam * ridgeErrorFun optLam δ s)) by ring]
  refine (mul_le_mul_of_nonneg_left (ridgeErrorFun_kernel_bounds δ hopt hs).1
    (by positivity)).trans ?_
  have hc : (1 / 4 : ℝ) * min (1 - eps) eps ^ 2 ≤ eps ^ 2 := by nlinarith
  have h1 : (1 / 4 : ℝ) * min (1 - eps) eps ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) ≤
      eps ^ 2 * (s * δ ^ 2) / (optLam + s) ^ 3 :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  refine h1.trans ?_
  rw [ridgeTerm_apply, show s * (optLam - eps * δ - optLam) ^ 2 = eps ^ 2 * (s * δ ^ 2) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hden (by positivity))

private lemma ridgeTerm_fine_right_lower {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ : 0 ≤ δ) (hδ_le : δ ≤ optLam)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hs : 0 < s) :
    (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) ≤
      ridgeTerm s optLam (optLam + (1 - eps) * δ) := by
  have hmin_sq : min (1 - eps) eps ^ 2 ≤ (1 - eps) ^ 2 :=
    sq_le_sq_of_nonneg_le (le_min (sub_nonneg.mpr heps1) heps0) (min_le_left (1 - eps) eps)
  have hden : (optLam + (1 - eps) * δ + s) ^ 2 ≤ 4 * (optLam + s) ^ 2 :=
    sq_le_four_sq_of_le (by nlinarith) (by nlinarith)
  rw [show (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) =
      ((1 / 4 : ℝ) * min (1 - eps) eps ^ 2) *
        ((1 / 8 : ℝ) * (optLam * ridgeErrorFun optLam δ s)) by ring]
  refine (mul_le_mul_of_nonneg_left (ridgeErrorFun_kernel_bounds δ hopt hs).1
    (by positivity)).trans ?_
  have h1 : (1 / 4 : ℝ) * min (1 - eps) eps ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) ≤
      (1 - eps) ^ 2 * (s * δ ^ 2) / (4 * (optLam + s) ^ 3) := by
    rw [show (1 - eps) ^ 2 * (s * δ ^ 2) / (4 * (optLam + s) ^ 3) =
      ((1 / 4 : ℝ) * (1 - eps) ^ 2) * (s * δ ^ 2 / (optLam + s) ^ 3) by field_simp]
    gcongr
  refine h1.trans ?_
  rw [ridgeTerm_apply,
    show s * (optLam + (1 - eps) * δ - optLam) ^ 2 = (1 - eps) ^ 2 * (s * δ ^ 2) by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have hmul := mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ optLam + s)
  linarith [show 4 * (optLam + s) ^ 2 * (optLam + s) = 4 * (optLam + s) ^ 3 by ring]

private lemma ridgeTerm_fine_left_upper {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (_hδ : 0 ≤ δ) (hδ_le : δ ≤ optLam)
    (heps0 : 0 ≤ eps) (heps_half : eps < 1 / 2) (hs : 0 < s) :
    ridgeTerm s optLam (optLam - eps * δ) ≤
      4 * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) := by
  have h1eps_pos : 0 < 1 - eps := by linarith
  have hden : (1 - eps) ^ 2 * (optLam + s) ^ 2 ≤ (optLam - eps * δ + s) ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
  have hker :
      ridgeTerm s optLam (optLam - eps * δ) ≤
        4 * min (1 - eps) eps ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) := by
    rw [ridgeTerm_apply, min_eq_right (by linarith),
      show s * (optLam - eps * δ - optLam) ^ 2 = eps ^ 2 * (s * δ ^ 2) by ring]
    have hden_pos : 0 < (1 - eps) ^ 2 * (optLam + s) ^ 2 * (optLam + s) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hden_pos
      (mul_le_mul_of_nonneg_right hden (by positivity))).trans ?_
    rw [show eps ^ 2 * (s * δ ^ 2) / ((1 - eps) ^ 2 * (optLam + s) ^ 2 * (optLam + s)) =
        (eps / (1 - eps)) ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) by field_simp]
    exact mul_le_mul_of_nonneg_right
      (sq_le_four_sq_of_le (by positivity) (by rw [div_le_iff₀ h1eps_pos]; nlinarith))
      (by positivity)
  exact hker.trans (mul_le_mul_of_nonneg_left (ridgeErrorFun_kernel_bounds δ hopt hs).2
    (by positivity))

private lemma ridgeTerm_fine_right_upper {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ : 0 ≤ δ) (heps_half : 1 / 2 ≤ eps) (heps1 : eps ≤ 1) (hs : 0 < s) :
    ridgeTerm s optLam (optLam + (1 - eps) * δ) ≤
      4 * min (1 - eps) eps ^ 2 * (optLam * ridgeErrorFun optLam δ s) := by
  have h1eps : 0 ≤ 1 - eps := by linarith
  have hden : (optLam + s) ^ 2 ≤ (optLam + (1 - eps) * δ + s) ^ 2 :=
    sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
  have hker :
      ridgeTerm s optLam (optLam + (1 - eps) * δ) ≤
        4 * min (1 - eps) eps ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) := by
    rw [ridgeTerm_apply, min_eq_left (by linarith),
      show s * (optLam + (1 - eps) * δ - optLam) ^ 2 = (1 - eps) ^ 2 * (s * δ ^ 2) by ring]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hden (by positivity))).trans ?_
    rw [show (1 - eps) ^ 2 * (s * δ ^ 2) / ((optLam + s) ^ 2 * (optLam + s)) =
        (1 - eps) ^ 2 * (s * δ ^ 2 / (optLam + s) ^ 3) by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 - eps)]) (by positivity)
  exact hker.trans (mul_le_mul_of_nonneg_left (ridgeErrorFun_kernel_bounds δ hopt hs).2
    (by positivity))

/-- Two-sided excess-risk discretization bounds for ridge regression on a fine uniform grid
$\mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k)$: when $\delta = (1 - \lambda_{\min}) / (k - 1)
\le \lambda_{\star}$ and $\lambda_{\star} = \lambda_{\min} + (j + \varepsilon)\delta$ with
$0 \le j \le k - 2$ and $\varepsilon \in [0, 1]$,
$$\frac{1}{32} \min\{1 - \varepsilon, \varepsilon\}^2 \lambda_{\star}
    \int G^{\mathrm{Ridge}}(s)\, d\widehat{H}(s)
  \le \mathcal{E}(\mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))
  \le 4 \min\{1 - \varepsilon, \varepsilon\}^2 \lambda_{\star}
    \int G^{\mathrm{Ridge}}(s)\, d\widehat{H}(s).$$ -/
theorem ridge_fine_discretization_bounds
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps δ : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hlamMin0 : 0 ≤ lamMin)
    (hlamMin : lamMin ≤ M.optLam) (hoptLam1 : M.optLam ≤ 1) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ M.optLam) (hj : j ≤ k - 2) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ) (hψ : M.ψ = 1) :
    (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
        ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (uniformRidgeGrid lamMin k) ∧
    M.classExcessRisk (uniformRidgeGrid lamMin k) ≤
      4 * min (1 - eps) eps ^ 2 * M.optLam *
        ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) := by
  have hnum_nonneg : 0 ≤ 1 - lamMin := by linarith [hlamMin, hoptLam1]
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ_nonneg : 0 ≤ δ := hδ_def ▸ div_nonneg hnum_nonneg (by linarith)
  set lam : ℕ → ℝ := fun m => lamMin + (m : ℝ) * δ
  have hgrid :
      uniformRidgeGrid lamMin k =
        @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) (fun m => ridgeShrinker (lam m))
          (Finset.range k) := by
    change @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) _ (Finset.range k) = _
    congr 1; ext m; dsimp [lam]; rw [hδ_def]
  have hnonneg : ∀ m < k, 0 ≤ lam m := fun m _ => by
    dsimp [lam]; exact add_nonneg hlamMin0 (mul_nonneg (Nat.cast_nonneg m) hδ_nonneg)
  have hlamj_eq : lam j = M.optLam - eps * δ := by dsimp [lam]; rw [hopt_eq]; ring
  have hlamj1_eq : lam (j + 1) = M.optLam + (1 - eps) * δ := by
    dsimp [lam]; rw [hopt_eq, Nat.cast_add, Nat.cast_one]; ring
  have hbrack :
      ∀ m < k,
        (lam m ≤ lam j ∧ lam j ≤ M.optLam) ∨
          (M.optLam ≤ lam (j + 1) ∧ lam (j + 1) ≤ lam m) := by
    intro m _
    rcases le_or_gt m j with hmj | hjm
    · left
      have hmj' : (m : ℝ) ≤ j := Nat.cast_le.mpr hmj
      exact ⟨by dsimp [lam]; nlinarith, by rw [hlamj_eq]; nlinarith⟩
    · right
      have hjm'' : ((j + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hjm
      exact ⟨by rw [hlamj1_eq]; nlinarith, by dsimp [lam]; nlinarith⟩
  have hmin_eq :
      M.classExcessRisk (uniformRidgeGrid lamMin k) =
        min (M.excessRisk (M.spectralShrinker (ridgeShrinker (lam j))))
          (M.excessRisk (M.spectralShrinker (ridgeShrinker (lam (j + 1))))) := by
    rw [hgrid]; exact classExcessRisk_ridgeGrid_eq_min M lam (by omega) (by omega) hnonneg hbrack
  have hG0 : ridgeErrorFun M.optLam δ 0 = 0 := ridgeErrorFun_zero M.optLam_pos.le δ
  refine ⟨?_, ?_⟩
  · rw [hmin_eq]
    refine le_min ?_ ?_
    · exact le_excessRisk_ridgeShrinker_of_pointwise M (hnonneg j (by omega)) hG0 hψ
        fun s hs => hlamj_eq ▸ ridgeTerm_fine_left_lower M.optLam_pos hδ_pos.le heps0 heps1
          (hlamj_eq ▸ hnonneg j (by omega)) hs
    · exact le_excessRisk_ridgeShrinker_of_pointwise M (hnonneg (j + 1) (by omega)) hG0 hψ
        fun s hs =>
          hlamj1_eq ▸ ridgeTerm_fine_right_lower M.optLam_pos hδ_pos.le hδ_le heps0 heps1 hs
  · rw [hmin_eq]
    rcases le_or_gt (1 / 2 : ℝ) eps with heps_half | heps_half
    · exact (min_le_right _ _).trans
        (excessRisk_ridgeShrinker_le_of_pointwise M (hnonneg (j + 1) (by omega)) hG0 hψ
          fun s hs =>
            hlamj1_eq ▸ ridgeTerm_fine_right_upper M.optLam_pos hδ_pos.le heps_half heps1 hs)
    · exact (min_le_left _ _).trans
        (excessRisk_ridgeShrinker_le_of_pointwise M (hnonneg j (by omega)) hG0 hψ
          fun s hs =>
            hlamj_eq ▸ ridgeTerm_fine_left_upper M.optLam_pos hδ_pos.le hδ_le heps0 heps_half hs)

/-! ### Uniform Risk-Inflation Bounds on `(0, s₁]` -/

/-- Pointwise uniform risk-inflation bound for `ridgeErrorFun`: for all `s > 0`,
`ridgeErrorFun lamStar δ s * (s + lamStar) ≤ 2 * δ ^ 2 / lamStar ^ 2`. -/
theorem ridgeErrorFun_mul_add_le {lamStar δ s : ℝ} (hlam : 0 < lamStar) (hs : 0 < s) :
    ridgeErrorFun lamStar δ s * (s + lamStar) ≤ 2 * δ ^ 2 / lamStar ^ 2 := by
  rw [ridgeErrorFun_apply]
  split_ifs with hlt
  · rw [show δ ^ 2 * (lamStar * s ^ 2)⁻¹ * (s + lamStar) =
        (δ ^ 2 / lamStar) * (1 / s + lamStar / s ^ 2) by field_simp]
    have h1 : 1 / s ≤ 1 / lamStar := one_div_le_one_div_of_le hlam hlt.le
    have h2 : lamStar / s ^ 2 ≤ 1 / lamStar := by
      rw [div_le_div_iff₀ (by positivity) hlam]; nlinarith
    calc (δ ^ 2 / lamStar) * (1 / s + lamStar / s ^ 2)
        ≤ (δ ^ 2 / lamStar) * (1 / lamStar + 1 / lamStar) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 2 * δ ^ 2 / lamStar ^ 2 := by ring
  · have hle : s ≤ lamStar := not_lt.mp hlt
    rw [show δ ^ 2 * (s / lamStar ^ 4) * (s + lamStar) =
        δ ^ 2 * (s * (s + lamStar)) / lamStar ^ 4 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : s * (s + lamStar) ≤ 2 * lamStar ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg δ)
    exact (mul_le_mul_of_nonneg_right hmul (sq_pos_of_pos hlam).le).trans_eq (by ring)

/-- Attainment of the uniform risk-inflation bound for `ridgeErrorFun` at `s = lamStar`. -/
theorem ridgeErrorFun_mul_add_self {lamStar : ℝ} (hlam : lamStar ≠ 0) (δ : ℝ) :
    ridgeErrorFun lamStar δ lamStar * (lamStar + lamStar) = 2 * δ ^ 2 / lamStar ^ 2 := by
  rw [ridgeErrorFun_apply]
  split_ifs with hlt
  · exact absurd hlt (lt_irrefl lamStar)
  · field_simp; ring

/-- Exact supremum of the fine uniform ridge risk inflation
`ridgeErrorFun lamStar δ s * (s + lamStar)` over `s ∈ (0, s₁]` when `0 < lamStar ≤ s₁`. -/
theorem sSup_ridgeErrorFun_mul_add {lamStar δ s₁ : ℝ}
    (hlam : 0 < lamStar) (hs₁ : lamStar ≤ s₁) :
    sSup ((fun s => ridgeErrorFun lamStar δ s * (s + lamStar)) '' Set.Ioc 0 s₁) =
      2 * δ ^ 2 / lamStar ^ 2 := by
  refine IsGreatest.csSup_eq ⟨⟨lamStar, ⟨hlam, hs₁⟩, ridgeErrorFun_mul_add_self hlam.ne' δ⟩, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  exact ridgeErrorFun_mul_add_le hlam hs.1

/-- Exact supremum of the fine uniform ridge risk inflation with step size `δ = 1 / k` over
`s ∈ (0, s₁]` when `0 < lamStar ≤ s₁`. -/
theorem sSup_ridgeErrorFun_mul_add_inv {lamStar s₁ : ℝ} {k : ℕ}
    (hlam : 0 < lamStar) (hs₁ : lamStar ≤ s₁) :
    sSup ((fun s => ridgeErrorFun lamStar (1 / (k : ℝ)) s * (s + lamStar)) '' Set.Ioc 0 s₁) =
      2 / (k : ℝ) ^ 2 * (1 / lamStar ^ 2) := by
  rw [sSup_ridgeErrorFun_mul_add hlam hs₁]; ring

private lemma coarseRidgeErrorFun_mul_add_eq {lamStar δ s : ℝ}
    (hlam : 0 < lamStar) (hs : 0 < s) :
    coarseRidgeErrorFun lamStar δ s * (s + lamStar) = min (δ ^ 2 / s) s / lamStar := by
  rw [coarseRidgeErrorFun_apply]
  have hslam : s + lamStar ≠ 0 := by linarith
  have h1 : (s / (lamStar * (s + lamStar))) * (s + lamStar) = s / lamStar := by field_simp
  rw [mul_assoc, mul_comm (min ((δ / s) ^ 2) 1) (s + lamStar), ← mul_assoc, h1,
    div_mul_eq_mul_div, mul_min_of_nonneg _ _ hs.le, mul_one]
  congr 2; field_simp

/-- Pointwise uniform risk-inflation bound for `coarseRidgeErrorFun`: for all `s > 0`,
`coarseRidgeErrorFun lamStar δ s * (s + lamStar) ≤ δ / lamStar`. -/
theorem coarseRidgeErrorFun_mul_add_le {lamStar δ s : ℝ}
    (hlam : 0 < lamStar) (hδ : 0 ≤ δ) (hs : 0 < s) :
    coarseRidgeErrorFun lamStar δ s * (s + lamStar) ≤ δ / lamStar := by
  rw [coarseRidgeErrorFun_mul_add_eq hlam hs]
  refine div_le_div_of_nonneg_right ?_ hlam.le
  rcases le_or_gt s δ with hsδ | hδs
  · exact (min_le_right (δ ^ 2 / s) s).trans hsδ
  · refine (min_le_left (δ ^ 2 / s) s).trans ?_; rw [div_le_iff₀ hs]; nlinarith

/-- Attainment of the uniform risk-inflation bound for `coarseRidgeErrorFun` at `s = δ`. -/
theorem coarseRidgeErrorFun_mul_add_self {lamStar δ : ℝ}
    (hlam : 0 < lamStar) (hδ : 0 < δ) :
    coarseRidgeErrorFun lamStar δ δ * (δ + lamStar) = δ / lamStar := by
  rw [coarseRidgeErrorFun_mul_add_eq hlam hδ, show δ ^ 2 / δ = δ by field_simp, min_self]

/-- Exact supremum of the coarse ridge risk inflation
`coarseRidgeErrorFun lamStar δ s * (s + lamStar)` over `s ∈ (0, s₁]` for any `0 < δ` and
`0 < s₁`. -/
theorem sSup_coarseRidgeErrorFun_mul_add_eq_min_div {lamStar δ s₁ : ℝ}
    (hlam : 0 < lamStar) (hδ : 0 < δ) (hs₁ : 0 < s₁) :
    sSup ((fun s => coarseRidgeErrorFun lamStar δ s * (s + lamStar)) '' Set.Ioc 0 s₁) =
      min δ s₁ / lamStar := by
  rcases le_or_gt δ s₁ with hδs₁ | hs₁δ
  · rw [min_eq_left hδs₁]
    refine IsGreatest.csSup_eq ⟨⟨δ, ⟨hδ, hδs₁⟩, coarseRidgeErrorFun_mul_add_self hlam hδ⟩, ?_⟩
    rintro y ⟨s, hs, rfl⟩; exact coarseRidgeErrorFun_mul_add_le hlam hδ.le hs.1
  · rw [min_eq_right hs₁δ.le]
    refine IsGreatest.csSup_eq ⟨⟨s₁, ⟨hs₁, le_rfl⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [coarseRidgeErrorFun_mul_add_eq hlam hs₁,
        min_eq_right (by rw [le_div_iff₀ hs₁]; nlinarith)]
    · rintro y ⟨s, hs, rfl⟩; dsimp only; rw [coarseRidgeErrorFun_mul_add_eq hlam hs.1]
      exact div_le_div_of_nonneg_right ((min_le_right (δ ^ 2 / s) s).trans hs.2) hlam.le

/-- Exact supremum of the coarse ridge risk inflation
`coarseRidgeErrorFun lamStar δ s * (s + lamStar)` over `s ∈ (0, s₁]` when `0 < δ ≤ s₁`. -/
theorem sSup_coarseRidgeErrorFun_mul_add {lamStar δ s₁ : ℝ}
    (hlam : 0 < lamStar) (hδ : 0 < δ) (hs₁ : δ ≤ s₁) :
    sSup ((fun s => coarseRidgeErrorFun lamStar δ s * (s + lamStar)) '' Set.Ioc 0 s₁) =
      δ / lamStar := by
  rw [sSup_coarseRidgeErrorFun_mul_add_eq_min_div hlam hδ (hδ.trans_le hs₁), min_eq_left hs₁]

/-- Exact supremum of the coarse ridge risk inflation with step size `δ = 1 / k` over
`s ∈ (0, s₁]` when `0 < k` and `1 / k ≤ s₁`. -/
theorem sSup_coarseRidgeErrorFun_mul_add_inv {lamStar s₁ : ℝ} {k : ℕ}
    (hlam : 0 < lamStar) (hk : 0 < k) (hs₁ : 1 / (k : ℝ) ≤ s₁) :
    sSup ((fun s => coarseRidgeErrorFun lamStar (1 / (k : ℝ)) s * (s + lamStar)) ''
        Set.Ioc 0 s₁) =
      1 / ((k : ℝ) * lamStar) := by
  rw [sSup_coarseRidgeErrorFun_mul_add hlam (one_div_pos.mpr (Nat.cast_pos.mpr hk)) hs₁]; ring

/-- Pointwise uniform risk-inflation bound for `logRidgeErrorFun`: for all `s > 0`,
`logRidgeErrorFun lamMin lamStar k s * (s + lamStar) ≤
  Real.log (1 / lamMin) ^ 2 / (4 * (k - 1 : ℝ) ^ 2)`. -/
theorem logRidgeErrorFun_mul_add_le {lamMin lamStar s : ℝ} {k : ℕ}
    (hlam : 0 < lamStar) (hs : 0 < s) :
    logRidgeErrorFun lamMin lamStar k s * (s + lamStar) ≤
      Real.log (1 / lamMin) ^ 2 / (4 * (k - 1 : ℝ) ^ 2) := by
  rw [logRidgeErrorFun_apply]
  have hsum : lamStar + s ≠ 0 := by linarith
  rw [show ((Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2) *
        ((s * lamStar) / (lamStar + s) ^ 3) * (s + lamStar) =
      (Real.log (1 / lamMin) / (k - 1 : ℝ)) ^ 2 * ((s * lamStar) / (lamStar + s) ^ 2) by
    field_simp; ring]
  have hquarter : (s * lamStar) / (lamStar + s) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [sq_nonneg (lamStar - s)]
  refine (mul_le_mul_of_nonneg_left hquarter (sq_nonneg _)).trans_eq ?_
  rw [div_pow, div_mul_div_comm, mul_one, mul_comm ((k - 1 : ℝ) ^ 2) 4]

/-- Attainment of the uniform risk-inflation bound for `logRidgeErrorFun` at `s = lamStar`. -/
theorem logRidgeErrorFun_mul_add_self {lamMin lamStar : ℝ} {k : ℕ} (hlam : lamStar ≠ 0) :
    logRidgeErrorFun lamMin lamStar k lamStar * (lamStar + lamStar) =
      Real.log (1 / lamMin) ^ 2 / (4 * (k - 1 : ℝ) ^ 2) := by
  rw [logRidgeErrorFun_apply]; field_simp; ring

/-- Exact supremum of the logarithmic ridge risk inflation
`logRidgeErrorFun lamMin lamStar k s * (s + lamStar)` over `s ∈ (0, s₁]` when `0 < lamStar ≤ s₁`.
-/
theorem sSup_logRidgeErrorFun_mul_add {lamMin lamStar s₁ : ℝ} {k : ℕ}
    (hlam : 0 < lamStar) (hs₁ : lamStar ≤ s₁) :
    sSup ((fun s => logRidgeErrorFun lamMin lamStar k s * (s + lamStar)) '' Set.Ioc 0 s₁) =
      Real.log (1 / lamMin) ^ 2 / (4 * (k - 1 : ℝ) ^ 2) := by
  refine IsGreatest.csSup_eq ⟨⟨lamStar, ⟨hlam, hs₁⟩, logRidgeErrorFun_mul_add_self hlam.ne'⟩, ?_⟩
  rintro y ⟨s, hs, rfl⟩; exact logRidgeErrorFun_mul_add_le hlam hs.1

/-! ### Coarse Uniform Ridge Grid Discretization Bounds -/

private lemma coarse_div_bounds {s a b c : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) (hcb : c ≤ 4 * b) :
    (1 / 4 : ℝ) * (a / b) * s ≤ s * (a / c) ∧ s * (a / c) ≤ (a / b) * s := by
  rw [show (1 / 4 : ℝ) * (a / b) * s = s * (a / (4 * b)) by ring,
    show (a / b) * s = s * (a / b) by ring]
  exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha (hb.trans_le hbc) hcb) hs,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha hb hbc) hs⟩

private lemma ridgeTerm_coarse_bounds {δ δ' s : ℝ}
    (hδ : 0 < δ) (hδ'0 : 0 < δ') (hδ'_le : δ' ≤ δ / 2) (hs : 0 < s) :
    ridgeTerm s (δ - δ') δ ≤ ridgeTerm s (δ - δ') 0 ∧
      (1 / 4 : ℝ) * (δ' / δ) ^ 2 * ((δ - δ') * coarseRidgeErrorFun (δ - δ') δ s) ≤
        ridgeTerm s (δ - δ') δ ∧
      ridgeTerm s (δ - δ') δ ≤
        (δ' / δ) ^ 2 * ((δ - δ') * coarseRidgeErrorFun (δ - δ') δ s) := by
  have hopt : 0 < δ - δ' := by linarith
  have hle_zero : ridgeTerm s (δ - δ') δ ≤ ridgeTerm s (δ - δ') 0 := by
    rw [ridgeTerm_apply, ridgeTerm_apply, show δ - (δ - δ') = δ' by ring,
      show s * δ' ^ 2 / ((δ + s) ^ 2 * (δ - δ' + s)) =
        (δ' / (δ + s)) ^ 2 * (s / (δ - δ' + s)) by field_simp,
      show s * (0 - (δ - δ')) ^ 2 / ((0 + s) ^ 2 * (δ - δ' + s)) =
        ((δ - δ') / s) ^ 2 * (s / (δ - δ' + s)) by field_simp; ring]
    have hdiv : δ' / (δ + s) ≤ (δ - δ') / s := by
      rw [div_le_div_iff₀ (by positivity) hs]; nlinarith
    exact mul_le_mul_of_nonneg_right (sq_le_sq_of_nonneg_le (by positivity) hdiv) (by positivity)
  have hne : δ - δ' ≠ 0 := hopt.ne'
  have hne2 : s + (δ - δ') ≠ 0 := by linarith
  refine ⟨hle_zero, ?_⟩
  rw [coarseRidgeErrorFun_apply, ridgeTerm_apply, show δ - (δ - δ') = δ' by ring,
    show (δ - δ') * ((s / ((δ - δ') * (s + (δ - δ')))) * min ((δ / s) ^ 2) 1) =
      (s / (δ - δ' + s)) * min ((δ / s) ^ 2) 1 by field_simp; ring,
    show s * δ' ^ 2 / ((δ + s) ^ 2 * (δ - δ' + s)) =
      (s / (δ - δ' + s)) * (δ' ^ 2 / (δ + s) ^ 2) by field_simp]
  rcases le_or_gt s δ with hsδ | hδs
  · rw [min_eq_right (by nlinarith [(one_le_div hs).mpr hsδ]), mul_one,
      show (1 / 4 : ℝ) * (δ' / δ) ^ 2 * (s / (δ - δ' + s)) =
        (1 / 4 : ℝ) * (δ' ^ 2 / δ ^ 2) * (s / (δ - δ' + s)) by ring,
      show (δ' / δ) ^ 2 * (s / (δ - δ' + s)) = (δ' ^ 2 / δ ^ 2) * (s / (δ - δ' + s)) by ring]
    exact coarse_div_bounds (by positivity) (sq_nonneg δ') (by positivity)
      (sq_le_sq_of_nonneg_le hδ.le (by linarith))
      (sq_le_four_sq_of_le (by positivity) (by linarith))
  · have hmin : min ((δ / s) ^ 2) 1 = (δ / s) ^ 2 := by
      have h0 : 0 ≤ δ / s := by positivity
      have h1 : δ / s ≤ 1 := (div_le_one hs).mpr hδs.le
      exact min_eq_left (by nlinarith)
    rw [hmin,
      show (1 / 4 : ℝ) * (δ' / δ) ^ 2 * ((s / (δ - δ' + s)) * (δ / s) ^ 2) =
        (1 / 4 : ℝ) * (δ' ^ 2 / s ^ 2) * (s / (δ - δ' + s)) by field_simp,
      show (δ' / δ) ^ 2 * ((s / (δ - δ' + s)) * (δ / s) ^ 2) =
        (δ' ^ 2 / s ^ 2) * (s / (δ - δ' + s)) by field_simp]
    exact coarse_div_bounds (by positivity) (sq_nonneg δ') (by positivity)
      (sq_le_sq_of_nonneg_le hs.le (by linarith))
      (sq_le_four_sq_of_le (by positivity) (by linarith))

/-- Two-sided excess-risk discretization bounds for ridge regression on a coarse uniform grid
$\mathcal{C}^{\mathrm{Ridge}}(0, k)$: when $\delta = 1 / (k - 1)$ and
$\lambda_{\star} = \delta - \delta'$ with $0 < \delta' \le \delta / 2$,
$$\frac{1}{4} \left(\frac{\delta'}{\delta}\right)^2 \lambda_{\star}
    \int G^{\mathrm{Coarse\ Ridge}}(s)\, d\widehat{H}(s)
  \le \mathcal{E}(\mathcal{C}^{\mathrm{Ridge}}(0, k))
  \le \left(\frac{\delta'}{\delta}\right)^2 \lambda_{\star}
    \int G^{\mathrm{Coarse\ Ridge}}(s)\, d\widehat{H}(s).$$ -/
theorem ridge_coarse_discretization_bounds
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {δ δ' : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hδ_def : δ = 1 / (k - 1 : ℝ)) (hδ'_pos : 0 < δ')
    (hδ'_le : δ' ≤ δ / 2) (hopt_eq : M.optLam = δ - δ') (hψ : M.ψ = 1) :
    (1 / 4 : ℝ) * (δ' / δ) ^ 2 * M.optLam *
        ∫ s, coarseRidgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (coarseRidgeGrid k) ∧
    M.classExcessRisk (coarseRidgeGrid k) ≤
      (δ' / δ) ^ 2 * M.optLam *
        ∫ s, coarseRidgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) := by
  have hk1 : (0 : ℝ) < (k - 1 : ℝ) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hδ_pos : 0 < δ := hδ_def ▸ one_div_pos.mpr hk1
  set lam : ℕ → ℝ := fun m => (m : ℝ) * δ
  have hgrid :
      coarseRidgeGrid k =
        @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) (fun m => ridgeShrinker (lam m))
          (Finset.range k) := by
    change @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _) _ (Finset.range k) = _
    congr 1; ext m; dsimp [lam]; rw [zero_add, sub_zero, hδ_def]
  have hnonneg : ∀ m < k, 0 ≤ lam m := fun m _ => by dsimp [lam]; positivity
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hlam1 : lam 1 = δ := by simp [lam]
  have hbrack :
      ∀ m < k,
        (lam m ≤ lam 0 ∧ lam 0 ≤ M.optLam) ∨ (M.optLam ≤ lam 1 ∧ lam 1 ≤ lam m) := by
    intro m _
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · left; rw [hlam0, hopt_eq]; exact ⟨le_rfl, by linarith⟩
    · right
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      rw [hlam1, hopt_eq]
      exact ⟨by linarith, by dsimp [lam]; nlinarith⟩
  have hmin_eq :
      M.classExcessRisk (coarseRidgeGrid k) =
        min (M.excessRisk (M.spectralShrinker (ridgeShrinker 0)))
          (M.excessRisk (M.spectralShrinker (ridgeShrinker δ))) := by
    rw [hgrid]
    have h := classExcessRisk_ridgeGrid_eq_min M lam (by omega) (by omega) hnonneg hbrack
    rwa [hlam0, hlam1] at h
  have hG0 : coarseRidgeErrorFun M.optLam δ 0 = 0 := coarseRidgeErrorFun_zero M.optLam δ
  have hle01 :
      M.excessRisk (M.spectralShrinker (ridgeShrinker δ)) ≤
        M.excessRisk (M.spectralShrinker (ridgeShrinker 0)) := by
    rw [excessRisk_ridgeShrinker_eq_sum_ridgeTerm M hδ_pos.le,
      excessRisk_ridgeShrinker_eq_sum_ridgeTerm M le_rfl]
    have hψpos : 0 < M.ψ := M.hψ
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact hopt_eq ▸ (ridgeTerm_coarse_bounds hδ_pos hδ'_pos hδ'_le (M.posEigenvalues_pos i)).1
  rw [hmin_eq, min_eq_right hle01]
  refine ⟨?_, ?_⟩
  · exact le_excessRisk_ridgeShrinker_of_pointwise M hδ_pos.le hG0 hψ
      fun s hs => hopt_eq ▸ (ridgeTerm_coarse_bounds hδ_pos hδ'_pos hδ'_le hs).2.1
  · exact excessRisk_ridgeShrinker_le_of_pointwise M hδ_pos.le hG0 hψ
      fun s hs => hopt_eq ▸ (ridgeTerm_coarse_bounds hδ_pos hδ'_pos hδ'_le hs).2.2

/-! ### Logarithmic Ridge Grid Discretization: Counterexamples and Sharp Repaired Theorem -/

private lemma sum_range_three (x : ℝ) :
    (∑ m ∈ Finset.range 3, x ^ m / m.factorial) = 1 + x + x ^ 2 / 2 := by
  simp [Finset.sum_range_succ, Nat.factorial]

private lemma exp_small_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    Real.exp u ≤ 3 / 2 ∧
      Real.exp u - 1 ≤ (67 / 54 : ℝ) * u ∧
      u ≤ Real.exp u - 1 ∧
      2 / 3 ≤ Real.exp (-u) ∧
      u / 3 ≤ 1 - Real.exp (-u) := by
  have hexp_le : Real.exp u ≤ 3 / 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)
    have h2 : (1 : ℝ) / (1 - u) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact h1.trans h2
  have hexp_sub_le : Real.exp u - 1 ≤ (67 / 54 : ℝ) * u := by
    have hb := Real.exp_bound' hu0 (by linarith : u ≤ 1) (by norm_num : 0 < 3)
    rw [sum_range_three u, show u ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) =
      (2 / 9 : ℝ) * u ^ 3 by norm_num [Nat.factorial]; ring] at hb
    have hu2 : u ^ 2 ≤ (1 / 3 : ℝ) * u := by nlinarith
    have hu3 : u ^ 3 ≤ (1 / 9 : ℝ) * u := by nlinarith
    linarith
  have hle_exp_sub : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hneg_ge : 2 / 3 ≤ Real.exp (-u) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos u)]; linarith
  have hlow_sub : u / 3 ≤ 1 - Real.exp (-u) := by
    have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [Real.exp_neg, ← one_div, one_sub_div hexp_pos.ne', div_le_div_iff₀ (by norm_num) hexp_pos]
    nlinarith
  exact ⟨hexp_le, hexp_sub_le, hle_exp_sub, hneg_ge, hlow_sub⟩

private lemma exp_sub_one_sq_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    (Real.exp u - 1) ^ 2 ≤ 2 * u ^ 2 := by
  have hexp_sub := (exp_small_bounds hu0 hu1).2.1
  have h0 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu0)
  have h1 : (Real.exp u - 1) ^ 2 ≤ ((67 / 54 : ℝ) * u) ^ 2 := by gcongr
  nlinarith

private lemma ridgeTerm_log_right_bounds {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hs : 0 < s) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) ≤
      ridgeTerm s optLam (optLam * Real.exp (eps * δ)) ∧
    ridgeTerm s optLam (optLam * Real.exp (eps * δ)) ≤
      2 * eps ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) := by
  set u : ℝ := eps * δ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 3 := by nlinarith
  obtain ⟨hexp_le, _, hle_exp_sub, _, _⟩ := exp_small_bounds hu0 hu1
  have hexp_ge : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hmin_sq : min eps (1 - eps) ^ 2 ≤ eps ^ 2 :=
    sq_le_sq_of_nonneg_le (le_min heps0.le (sub_nonneg.mpr heps1.le)) (min_le_left eps (1 - eps))
  rw [show optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3)) =
        s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3 by ring,
    ridgeTerm_apply,
    show s * (optLam * Real.exp u - optLam) ^ 2 / ((optLam * Real.exp u + s) ^ 2 * (optLam + s)) =
      s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / ((optLam * Real.exp u + s) ^ 2 * (optLam + s)) by
      ring]
  have hden_lo : (optLam + s) ^ 2 ≤ (optLam * Real.exp u + s) ^ 2 :=
    sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
  have hden_hi : (optLam * Real.exp u + s) ^ 2 ≤ 4 * (optLam + s) ^ 2 :=
    sq_le_four_sq_of_le (by positivity) (by nlinarith)
  refine ⟨?_, ?_⟩
  · have hnum : eps ^ 2 * δ ^ 2 ≤ (Real.exp u - 1) ^ 2 := by
      have heq : eps * δ = u := rfl; rw [← mul_pow, heq]; gcongr
    have hc : (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 ≤ (1 / 4 : ℝ) * eps ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [show (1 / 4 : ℝ) * eps ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) =
        s * optLam ^ 2 * (eps ^ 2 * δ ^ 2) / (4 * (optLam + s) ^ 3) by field_simp]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_right hden_hi (by positivity : 0 ≤ optLam + s)
    linarith [show 4 * (optLam + s) ^ 2 * (optLam + s) = 4 * (optLam + s) ^ 3 by ring]
  · have hnum : (Real.exp u - 1) ^ 2 ≤ 2 * (eps ^ 2 * δ ^ 2) :=
      (exp_sub_one_sq_le hu0 hu1).trans_eq (by dsimp [u]; ring)
    have hden3 : (optLam + s) ^ 3 ≤ (optLam * Real.exp u + s) ^ 2 * (optLam + s) := by
      have hmul := mul_le_mul_of_nonneg_right hden_lo (by positivity : 0 ≤ optLam + s)
      linarith [show (optLam + s) ^ 3 = (optLam + s) ^ 2 * (optLam + s) by ring]
    have hdiv := div_le_div₀ (by positivity) (by gcongr : s * optLam ^ 2 * (Real.exp u - 1) ^ 2 ≤
      s * optLam ^ 2 * (2 * (eps ^ 2 * δ ^ 2))) (by positivity) hden3
    exact hdiv.trans_eq (by ring)

private lemma ridgeTerm_log_left_bounds {optLam δ eps s : ℝ}
    (hopt : 0 < optLam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hs : 0 < s) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) ≤
      ridgeTerm s optLam (optLam * Real.exp (-((1 - eps) * δ))) ∧
    ridgeTerm s optLam (optLam * Real.exp (-((1 - eps) * δ))) ≤
      2 * (1 - eps) ^ 2 *
        (optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3))) := by
  set u : ℝ := (1 - eps) * δ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 3 := by nlinarith
  obtain ⟨_, _, _, hneg_ge, hlow_sub⟩ := exp_small_bounds hu0 hu1
  have hneg_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmin_sq : min eps (1 - eps) ^ 2 ≤ (1 - eps) ^ 2 :=
    sq_le_sq_of_nonneg_le (le_min heps0.le (sub_nonneg.mpr heps1.le)) (min_le_right eps (1 - eps))
  rw [show optLam * (δ ^ 2 * ((s * optLam) / (optLam + s) ^ 3)) =
        s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3 by ring,
    ridgeTerm_apply,
    show s * (optLam * Real.exp (-u) - optLam) ^ 2 /
        ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s)) =
      s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
        ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s)) by ring]
  have hden_hi : (optLam * Real.exp (-u) + s) ^ 2 ≤ (optLam + s) ^ 2 :=
    sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
  have hden_lo : Real.exp (-u) ^ 2 * (optLam + s) ^ 2 ≤ (optLam * Real.exp (-u) + s) ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
  refine ⟨?_, ?_⟩
  · have hnum : (1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2) ≤ (1 - Real.exp (-u)) ^ 2 := by
      have h1 : (u / 3) ^ 2 ≤ (1 - Real.exp (-u)) ^ 2 := by gcongr
      exact (show (1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2) = (u / 3) ^ 2 by dsimp [u]; ring) ▸ h1
    have hc : (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 ≤ (1 / 9 : ℝ) * (1 - eps) ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [show (1 / 9 : ℝ) * (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) =
        s * optLam ^ 2 * ((1 / 9 : ℝ) * ((1 - eps) ^ 2 * δ ^ 2)) / (optLam + s) ^ 3 by ring]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
    have hmul := mul_le_mul_of_nonneg_right hden_hi (by positivity : 0 ≤ optLam + s)
    linarith [show (optLam + s) ^ 3 = (optLam + s) ^ 2 * (optLam + s) by ring]
  · have hdiv_lo :
        s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s)) ≤
          s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            (Real.exp (-u) ^ 2 * (optLam + s) ^ 2 * (optLam + s)) :=
      div_le_div₀ (by positivity) le_rfl (by positivity)
        (mul_le_mul_of_nonneg_right hden_lo (by positivity))
    have hratio_eq :
        s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            (Real.exp (-u) ^ 2 * (optLam + s) ^ 2 * (optLam + s)) =
          s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / (optLam + s) ^ 3 := by
      have hexp_ne : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
      have hsub_ne : optLam + s ≠ 0 := by linarith
      rw [Real.exp_neg]; field_simp
    have hnum : (Real.exp u - 1) ^ 2 ≤ 2 * ((1 - eps) ^ 2 * δ ^ 2) :=
      (exp_sub_one_sq_le hu0 hu1).trans_eq (by dsimp [u]; ring)
    have hstep :
        s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s)) ≤
          s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / (optLam + s) ^ 3 :=
      hdiv_lo.trans_eq hratio_eq
    calc s * optLam ^ 2 * (1 - Real.exp (-u)) ^ 2 /
            ((optLam * Real.exp (-u) + s) ^ 2 * (optLam + s))
        ≤ s * optLam ^ 2 * (Real.exp u - 1) ^ 2 / (optLam + s) ^ 3 := hstep
      _ ≤ s * optLam ^ 2 * (2 * ((1 - eps) ^ 2 * δ ^ 2)) / (optLam + s) ^ 3 := by gcongr
      _ = 2 * (1 - eps) ^ 2 * (s * optLam ^ 2 * δ ^ 2 / (optLam + s) ^ 3) := by ring

private lemma log_ridge_delta_bounds {lamMin : ℝ} {k : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1) (hk4 : 4 ≤ k)
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) :
    0 < Real.log (1 / lamMin) / (k - 1 : ℝ) ∧
      Real.log (1 / lamMin) / (k - 1 : ℝ) ≤ 1 / 3 := by
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  refine ⟨div_pos hlog_pos hk1_pos, ?_⟩
  rw [div_le_div_iff₀ hk1_pos (by norm_num)]
  linarith

private lemma log_ridge_grid_reduction
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k jStar : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1)
    (hj1 : 2 < jStar) (hj2 : jStar < k) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq :
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ))) :
    M.classExcessRisk (logRidgeGrid lamMin k) =
      min (M.excessRisk (M.spectralShrinker (ridgeShrinker
          (M.optLam * Real.exp (-((1 - eps) * (Real.log (1 / lamMin) / (k - 1 : ℝ))))))))
        (M.excessRisk (M.spectralShrinker (ridgeShrinker
          (M.optLam * Real.exp (eps * (Real.log (1 / lamMin) / (k - 1 : ℝ))))))) := by
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    linarith
  have hlog_pos : 0 < Real.log (1 / lamMin) := Real.log_pos (one_lt_one_div hlamMin0 hlamMin1)
  have hδ_pos : 0 < δ := div_pos hlog_pos hk1_pos
  have hlog_inv : Real.log lamMin = -Real.log (1 / lamMin) := by rw [one_div, Real.log_inv, neg_neg]
  have hopt_δ : M.optLam = Real.exp (-(((jStar : ℝ) - 2 + eps) * δ)) := by
    rw [hopt_eq, hlog_inv]; congr 1; dsimp [δ]; ring
  have hnonneg : ∀ m < k, 0 ≤ logRidgeGridLam lamMin k m := fun m _ => by
    rw [logRidgeGridLam_apply]; exact (Real.exp_pos _).le
  have hlam1_eq :
      logRidgeGridLam lamMin k (jStar - 1) = M.optLam * Real.exp (-((1 - eps) * δ)) := by
    rw [logRidgeGridLam_apply, hopt_δ, ← Real.exp_add]
    congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [δ]; ring
  have hlam2_eq :
      logRidgeGridLam lamMin k (jStar - 2) = M.optLam * Real.exp (eps * δ) := by
    rw [logRidgeGridLam_apply, hopt_δ, ← Real.exp_add]
    congr 1; rw [Nat.cast_sub (by omega), Nat.cast_two]; dsimp [δ]; ring
  have hbrack :
      ∀ m < k,
        (logRidgeGridLam lamMin k m ≤ logRidgeGridLam lamMin k (jStar - 1) ∧
          logRidgeGridLam lamMin k (jStar - 1) ≤ M.optLam) ∨
        (M.optLam ≤ logRidgeGridLam lamMin k (jStar - 2) ∧
          logRidgeGridLam lamMin k (jStar - 2) ≤ logRidgeGridLam lamMin k m) := by
    intro m _
    rcases le_or_gt m (jStar - 2) with hm2 | hm2
    · right
      have hexp : 1 ≤ Real.exp (eps * δ) := Real.one_le_exp (by positivity)
      refine ⟨by rw [hlam2_eq]; nlinarith [M.optLam_pos], ?_⟩
      rw [logRidgeGridLam_apply, logRidgeGridLam_apply, Real.exp_le_exp]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm2) hlog_pos.le) hk1_pos.le)
    · left
      have hexp : Real.exp (-((1 - eps) * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      refine ⟨?_, by rw [hlam1_eq]; nlinarith [M.optLam_pos]⟩
      rw [logRidgeGridLam_apply, logRidgeGridLam_apply, Real.exp_le_exp]
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : jStar - 1 ≤ m)) hlog_pos.le)
        hk1_pos.le)
  have h := classExcessRisk_ridgeGrid_eq_min M (logRidgeGridLam lamMin k)
    (by omega) (by omega) hnonneg hbrack
  change M.classExcessRisk
      (@Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
        (fun m => ridgeShrinker (logRidgeGridLam lamMin k m)) (Finset.range k)) = _
  rwa [hlam1_eq, hlam2_eq] at h

private lemma optLam_mul_int_logErrorFun_nonneg
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) (lamMin : ℝ) (k : ℕ) (hψ : M.ψ = 1) :
    0 ≤ M.optLam *
      ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  have h := mul_integral_spectralMeasure_eq M (c := 1) (logRidgeErrorFun_zero lamMin M.optLam k) hψ
  rw [one_mul] at h
  rw [h]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have hs : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
  have hopt : 0 < M.optLam := M.optLam_pos
  rw [logRidgeErrorFun_apply]; positivity

private lemma log_ridge_two_sq_upper_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k jStar : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1) (hj1 : 2 < jStar)
    (hj2 : jStar < k) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq :
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ)))
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    M.classExcessRisk (logRidgeGrid lamMin k) ≤
      (2 * min eps (1 - eps) ^ 2) * (M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ)) := by
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  obtain ⟨hδ_pos, hδ_le⟩ := log_ridge_delta_bounds hlamMin0 hlamMin1 (by omega) hk_log
  have hG0 : logRidgeErrorFun lamMin M.optLam k 0 = 0 := logRidgeErrorFun_zero lamMin M.optLam k
  rw [log_ridge_grid_reduction M hlamMin0 hlamMin1 hj1 hj2 heps0 heps1 hopt_eq, ← mul_assoc]
  rcases le_or_gt eps (1 - eps) with heps | heps
  · rw [min_eq_left heps]
    refine (min_le_right _ _).trans (excessRisk_ridgeShrinker_le_of_pointwise M
      (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hG0 hψ fun s hs => ?_)
    rw [logRidgeErrorFun_apply]
    exact (ridgeTerm_log_right_bounds M.optLam_pos hδ_pos hδ_le heps0 heps1 hs).2
  · rw [min_eq_right heps.le]
    refine (min_le_left _ _).trans (excessRisk_ridgeShrinker_le_of_pointwise M
      (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hG0 hψ fun s hs => ?_)
    rw [logRidgeErrorFun_apply]
    exact (ridgeTerm_log_left_bounds M.optLam_pos hδ_pos hδ_le heps0 heps1 hs).2

/-- Sharp repaired two-sided excess-risk discretization bounds for ridge regression on a logarithmic
grid $\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)$: when $0 < \lambda_{\min} < 1$,
$2 < j_{\star} < k$, $\varepsilon \in (0, 1)$,
$\lambda_{\star} = \exp((j_{\star} - 2 + \varepsilon) \log(\lambda_{\min}) / (k - 1))$, and
$k \ge 1 + 3 \log(1 / \lambda_{\min})$,
$$\frac{1}{36} \min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star}
    \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)
  \le \mathcal{E}(\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k))
  \le 4 \min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star}
    \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s).$$ -/
theorem log_ridge_discretization_bounds
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k jStar : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1) (hj1 : 2 < jStar)
    (hj2 : jStar < k) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq :
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ)))
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (logRidgeGrid lamMin k) ∧
    M.classExcessRisk (logRidgeGrid lamMin k) ≤
      4 * min eps (1 - eps) ^ 2 * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  set δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  obtain ⟨hδ_pos, hδ_le⟩ := log_ridge_delta_bounds hlamMin0 hlamMin1 (by omega) hk_log
  have hG0 : logRidgeErrorFun lamMin M.optLam k 0 = 0 := logRidgeErrorFun_zero lamMin M.optLam k
  refine ⟨?_, ?_⟩
  · rw [log_ridge_grid_reduction M hlamMin0 hlamMin1 hj1 hj2 heps0 heps1 hopt_eq]
    refine le_min ?_ ?_
    · refine le_excessRisk_ridgeShrinker_of_pointwise M
        (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hG0 hψ fun s hs => ?_
      rw [logRidgeErrorFun_apply]
      exact (ridgeTerm_log_left_bounds M.optLam_pos hδ_pos hδ_le heps0 heps1 hs).1
    · refine le_excessRisk_ridgeShrinker_of_pointwise M
        (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le) hG0 hψ fun s hs => ?_
      rw [logRidgeErrorFun_apply]
      exact (ridgeTerm_log_right_bounds M.optLam_pos hδ_pos hδ_le heps0 heps1 hs).1
  · have h2 :=
      log_ridge_two_sq_upper_bound M hlamMin0 hlamMin1 hj1 hj2 heps0 heps1 hopt_eq hk_log hψ
    have hint_nonneg := optLam_mul_int_logErrorFun_nonneg M lamMin k hψ
    have hcoeff : 2 * min eps (1 - eps) ^ 2 ≤ 4 * min eps (1 - eps) ^ 2 := by
      linarith [sq_nonneg (min eps (1 - eps))]
    rw [mul_assoc (4 * min eps (1 - eps) ^ 2)]
    exact h2.trans (mul_le_mul_of_nonneg_right hcoeff hint_nonneg)

/-- Weaker linear-in-`min eps (1 - eps)` upper bound on the logarithmic ridge grid excess risk,
following immediately from `2 * min eps (1 - eps) ^ 2 ≤ min eps (1 - eps)` on `(0, 1)`. -/
theorem log_ridge_linear_upper_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps : ℝ} {k jStar : ℕ}
    (hlamMin0 : 0 < lamMin) (hlamMin1 : lamMin < 1) (hj1 : 2 < jStar)
    (hj2 : jStar < k) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq :
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ)))
    (hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ)) (hψ : M.ψ = 1) :
    M.classExcessRisk (logRidgeGrid lamMin k) ≤
      min eps (1 - eps) * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  have h2 := log_ridge_two_sq_upper_bound M hlamMin0 hlamMin1 hj1 hj2 heps0 heps1 hopt_eq
    hk_log hψ
  have hint_nonneg := optLam_mul_int_logErrorFun_nonneg M lamMin k hψ
  have hmin_half : min eps (1 - eps) ≤ 1 / 2 :=
    by linarith [min_le_left eps (1 - eps), min_le_right eps (1 - eps)]
  have hmin_nonneg : 0 ≤ min eps (1 - eps) := le_min heps0.le (sub_nonneg.mpr heps1.le)
  rw [mul_assoc (min eps (1 - eps))]
  exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hint_nonneg)

private lemma unit_gaussian_sampleCov (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).sampleCov = 1 := by
  rw [LinearRegressionModel.sampleCov_def]
  change ((1 : ℕ) : ℝ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1) = 1
  norm_num

private lemma unit_gaussian_rank (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).sampleCov.rank = 1 := by
  rw [unit_gaussian_sampleCov σ hσ, Matrix.rank_one, Fintype.card_fin]

private lemma unit_gaussian_sum_eq (σ : ℝ) (hσ : 0 < σ)
    (f : Fin (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).sampleCov.rank → ℝ)
    (i : Fin (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).sampleCov.rank) :
    (∑ a, f a) = f i := by
  refine Finset.sum_eq_single i (fun b _ hbi => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
  have hrank := unit_gaussian_rank σ hσ
  exact absurd (Fin.ext (by omega)) hbi

private lemma unit_gaussian_posEigenvalue (σ : ℝ) (hσ : 0 < σ)
    (i : Fin (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).sampleCov.rank) :
    (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).posEigenvalues i = 1 := by
  let M := gaussianLinearModel 1 1 1 σ 1 hσ one_pos
  have hint1 : ∫ x, x ∂(M.spectralMeasure : Measure ℝ) =
      ((1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin M.sampleCov.rank, M.posEigenvalues a :=
    M.integral_spectralMeasure_of_zero_eq_zero (f := id) rfl
  have hint2 := Matrix.integral_pow_spectralMeasure M.sampleCov M.isHermitian_sampleCov 1
  simp only [pow_one] at hint2
  change ∫ x : ℝ, x ∂(M.spectralMeasure : Measure ℝ) =
      ((Fintype.card (Fin 1) : ℕ) : ℝ)⁻¹ * RCLike.re M.sampleCov.trace at hint2
  rw [unit_gaussian_sampleCov σ hσ, Matrix.trace_one, Fintype.card_fin] at hint2
  have h12 := hint1.symm.trans hint2
  simp only [Nat.cast_one, inv_one, one_mul, RCLike.re_to_real] at h12
  exact (unit_gaussian_sum_eq σ hσ M.posEigenvalues i).symm.trans h12

private lemma unit_gaussian_integral_of_zero {σ : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    ∫ x, f x ∂((gaussianLinearModel 1 1 1 σ 1 hσ one_pos).spectralMeasure : Measure ℝ) = f 1 := by
  set M := gaussianLinearModel 1 1 1 σ 1 hσ one_pos
  let i₀ : Fin M.sampleCov.rank := ⟨0, by rw [unit_gaussian_rank σ hσ]; decide⟩
  rw [M.integral_spectralMeasure_of_zero_eq_zero hf0,
    unit_gaussian_sum_eq σ hσ (fun a => f (M.posEigenvalues a)) i₀,
    unit_gaussian_posEigenvalue σ hσ i₀]
  norm_num

private lemma unit_gaussian_excessRisk_ridgeShrinker {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 ≤ lam) :
    (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).excessRisk
        ((gaussianLinearModel 1 1 1 σ 1 hσ one_pos).spectralShrinker (ridgeShrinker lam)) =
      (lam - (gaussianLinearModel 1 1 1 σ 1 hσ one_pos).optLam) ^ 2 /
        ((lam + 1) ^ 2 * ((gaussianLinearModel 1 1 1 σ 1 hσ one_pos).optLam + 1)) := by
  set M := gaussianLinearModel 1 1 1 σ 1 hσ one_pos
  let i₀ : Fin M.sampleCov.rank := ⟨0, by rw [unit_gaussian_rank σ hσ]; decide⟩
  rw [M.excessRisk_ridgeShrinker lam hlam, unit_gaussian_sum_eq σ hσ _ i₀,
    unit_gaussian_posEigenvalue σ hσ i₀]
  change ((1 : ℝ) / ((1 : ℕ) : ℝ)) *
      ((1 * (lam - M.optLam) ^ 2) / ((lam + 1) ^ 2 * (M.optLam + 1))) = _
  norm_num

/-- Counterexample to the un-squared logarithmic-grid lower bound prefactor
$\min\{\varepsilon, 1 - \varepsilon\} / 12$: on the unit-variance one-dimensional Gaussian linear
regression model with $\lambda_{\min} = e^{-1}$, $k = 5$, $j_{\star} = 3$, and
$\varepsilon = 1/20$, all standing and local hypotheses hold yet
$$\mathcal{E}(\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)) <
  \frac{\min\{\varepsilon, 1 - \varepsilon\}}{12} \lambda_{\star}
  \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s).$$ -/
theorem log_ridge_lower_bound_counterexample :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (lamMin eps : ℝ) (k jStar : ℕ),
      0 < lamMin ∧ lamMin ≤ M.optLam ∧ M.optLam ≤ 1 ∧
      2 < jStar ∧ jStar < k ∧ 0 < eps ∧ eps < 1 ∧
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ)) ∧
      1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ) ∧ M.ψ = 1 ∧
      M.classExcessRisk (logRidgeGrid lamMin k) <
        (min eps (1 - eps) / 12) * M.optLam *
          ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) := by
  classical
  let σ : ℝ := Real.exp (-21 / 160)
  have hσ : 0 < σ := Real.exp_pos _
  let M := gaussianLinearModel 1 1 1 σ 1 hσ one_pos
  refine ⟨1, 1, inferInstance, inferInstance, (Fin 1 → ℝ) × (Fin 1 → ℝ), inferInstance,
    M, Real.exp (-1), 1 / 20, 5, 3, ?_⟩
  have hopt_val : M.optLam = Real.exp (-21 / 80) := by
    change σ ^ 2 * ((1 : ℕ) : ℝ) / (1 * ((1 : ℕ) : ℝ)) = Real.exp (-21 / 80)
    dsimp [σ]; rw [← Real.exp_nat_mul]; norm_num
  have hlog_val : Real.log (1 / Real.exp (-1)) = 1 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨Real.exp_pos (-1), ?_, ?_, by omega, by omega, by norm_num, by norm_num, ?_, ?_, rfl, ?_⟩
  · rw [hopt_val, Real.exp_le_exp]; norm_num
  · rw [hopt_val]; exact Real.exp_le_one_iff.mpr (by norm_num)
  · rw [hopt_val, Real.log_exp]; congr 1; norm_num
  · rw [hlog_val]; norm_num
  · set lamMin : ℝ := Real.exp (-1)
    set eps : ℝ := 1 / 20
    set lam₁ : ℝ := logRidgeGridLam lamMin 5 1
    have hclass_le :
        M.classExcessRisk (logRidgeGrid lamMin 5) ≤
          M.excessRisk (M.spectralShrinker (ridgeShrinker lam₁)) := by
      rw [M.classExcessRisk_eq_min' (logRidgeGrid lamMin 5)
        (logRidgeGrid_nonempty lamMin (by omega))]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem
        (fun m => ridgeShrinker (logRidgeGridLam lamMin 5 m)) (Finset.mem_range.mpr (by decide))))
    have hlam₁_val : lam₁ = Real.exp (-1 / 4) := by
      rw [show lam₁ = logRidgeGridLam lamMin 5 1 from rfl, logRidgeGridLam_apply, hlog_val]
      congr 1; norm_num
    refine hclass_le.trans_lt ?_
    rw [unit_gaussian_excessRisk_ridgeShrinker hσ (hlam₁_val ▸ (Real.exp_pos _).le),
      hlam₁_val, unit_gaussian_integral_of_zero hσ (logRidgeErrorFun_zero lamMin M.optLam 5),
      logRidgeErrorFun_apply, hlog_val, hopt_val,
      show min eps (1 - eps) = 1 / 20 by dsimp [eps]; norm_num]
    have hrhs :
        (1 / 20 / 12) * Real.exp (-21 / 80) *
            ((1 / ((5 : ℕ) - 1 : ℝ)) ^ 2 *
              ((1 * Real.exp (-21 / 80)) / (Real.exp (-21 / 80) + 1) ^ 3)) =
          Real.exp (-21 / 80) ^ 2 / (3840 * (Real.exp (-21 / 80) + 1) ^ 3) := by
      norm_num; field_simp; ring
    rw [hrhs]
    have hdiff_le : Real.exp (-1 / 4) - Real.exp (-21 / 80) ≤ 1 / 100 := by
      have hexp_prod : Real.exp (-21 / 80) = Real.exp (-1 / 4) * Real.exp (-(1 / 80 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; norm_num
      have h1 : 1 - Real.exp (-(1 / 80 : ℝ)) ≤ 1 / 80 := by
        linarith [Real.one_sub_le_exp_neg (1 / 80 : ℝ)]
      have h2 : Real.exp (-1 / 4) ≤ 4 / 5 := by
        rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.exp_neg, ← one_div,
          div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have h4 : 0 ≤ 1 - Real.exp (-(1 / 80 : ℝ)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
      rw [hexp_prod]; nlinarith
    have hnum_lt :
        (Real.exp (-1 / 4) - Real.exp (-21 / 80)) ^ 2 < Real.exp (-21 / 80) ^ 2 / 3840 := by
      have hsq1 : (Real.exp (-1 / 4) - Real.exp (-21 / 80)) ^ 2 ≤ (1 / 100) ^ 2 :=
        sq_le_sq_of_nonneg_le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num))) hdiff_le
      have hexp_ge : (59 / 80 : ℝ) ≤ Real.exp (-21 / 80) := by
        have h := Real.one_sub_le_exp_neg (21 / 80 : ℝ)
        simpa [show -(21 / 80 : ℝ) = -21 / 80 by norm_num] using (by linarith : (59 / 80 : ℝ) ≤ _)
      have hsq2 : (59 / 80 : ℝ) ^ 2 ≤ Real.exp (-21 / 80) ^ 2 := by gcongr
      linarith [(by norm_num : (1 / 100 : ℝ) ^ 2 < (59 / 80 : ℝ) ^ 2 / 3840)]
    have hden_gt :
        (Real.exp (-21 / 80) + 1) ^ 3 ≤
          (Real.exp (-1 / 4) + 1) ^ 2 * (Real.exp (-21 / 80) + 1) := by
      have hsq : (Real.exp (-21 / 80) + 1) ^ 2 ≤ (Real.exp (-1 / 4) + 1) ^ 2 :=
        sq_le_sq_of_nonneg_le (by positivity)
          (add_le_add_left (Real.exp_le_exp.mpr (by norm_num)) 1)
      nlinarith [show (0 : ℝ) < Real.exp (-21 / 80) + 1 by positivity]
    have hden_pos : 0 < (Real.exp (-21 / 80) + 1) ^ 3 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hnum' :
        3840 * (Real.exp (-1 / 4) - Real.exp (-21 / 80)) ^ 2 < Real.exp (-21 / 80) ^ 2 := by
      linarith [hnum_lt]
    nlinarith [hden_gt, hden_pos]

private lemma log_ten_thousand_bounds : 9 < Real.log 10000 ∧ Real.log 10000 < 28 / 3 := by
  have hexp_lo : (1957 / 720 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 7
    rwa [show (∑ m ∈ Finset.range 7, (1 : ℝ) ^ m / m.factorial) = 1957 / 720 by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at h
  have hexp_hi : Real.exp 1 ≤ 1631 / 600 := by
    have h := Real.exp_bound' zero_le_one le_rfl (by norm_num : 0 < 5)
    rw [show (∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / m.factorial) = 65 / 24 by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at h
    norm_num [Nat.factorial] at h; exact h
  have hlow : 9 < Real.log 10000 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num),
      show Real.exp 9 = (Real.exp 1) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
    have hpow : (Real.exp 1) ^ 9 ≤ (1631 / 600 : ℝ) ^ 9 := by gcongr
    linarith [(by norm_num : (1631 / 600 : ℝ) ^ 9 < 10000)]
  have hhigh : Real.log 10000 < 28 / 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (1957 / 720 : ℝ) ^ 28 ≤ (Real.exp 1) ^ 28 := by gcongr
    have hcube : (10000 : ℝ) ^ 3 < (Real.exp (28 / 3)) ^ 3 := by
      rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (28 / 3) = 28 by norm_num,
        show Real.exp 28 = (Real.exp 1) ^ 28 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [(by norm_num : (10000 : ℝ) ^ 3 < (1957 / 720 : ℝ) ^ 28)]
    by_contra hle
    have hcube' : (Real.exp (28 / 3)) ^ 3 ≤ 10000 ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (not_lt.mp hle) 3
    linarith
  exact ⟨hlow, hhigh⟩

/-- Counterexample to the unit-constant quadratic logarithmic-grid upper bound
$\min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star}
\int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$: on the unit-variance one-dimensional Gaussian
linear regression model with $\lambda_{\min} = 10^{-4}$, $k = 29$, $j_{\star} = 3$, and
$\varepsilon = 1/13$, all standing and local hypotheses hold yet
$$\min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star}
    \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s) <
  \mathcal{E}(\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)).$$ -/
theorem log_ridge_upper_bound_counterexample :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (lamMin eps : ℝ) (k jStar : ℕ),
      0 < lamMin ∧ lamMin ≤ M.optLam ∧ M.optLam ≤ 1 ∧
      2 < jStar ∧ jStar < k ∧ 0 < eps ∧ eps < 1 ∧
      M.optLam = Real.exp (((jStar : ℝ) - 2 + eps) * Real.log lamMin / (k - 1 : ℝ)) ∧
      1 + 3 * Real.log (1 / lamMin) ≤ (k : ℝ) ∧ M.ψ = 1 ∧
      min eps (1 - eps) ^ 2 * M.optLam *
          ∫ s, logRidgeErrorFun lamMin M.optLam k s ∂(M.spectralMeasure : Measure ℝ) <
        M.classExcessRisk (logRidgeGrid lamMin k) := by
  let σ : ℝ := Real.exp (((3 : ℝ) - 2 + 1 / 13) * Real.log (1 / 10000) / (2 * (29 - 1 : ℝ)))
  have hσ : 0 < σ := Real.exp_pos _
  let M := gaussianLinearModel 1 1 1 σ 1 hσ one_pos
  refine ⟨1, 1, inferInstance, inferInstance, (Fin 1 → ℝ) × (Fin 1 → ℝ), inferInstance,
    M, 1 / 10000, 1 / 13, 29, 3, ?_⟩
  have hlog_inv : Real.log (1 / (1 / 10000 : ℝ)) = Real.log 10000 := by norm_num
  have hlog_neg : Real.log (1 / 10000 : ℝ) = -Real.log 10000 := by rw [one_div, Real.log_inv]
  obtain ⟨hlog9, hlog28⟩ := log_ten_thousand_bounds
  have hopt_eq :
      M.optLam = Real.exp (((3 : ℝ) - 2 + 1 / 13) * Real.log (1 / 10000) / (29 - 1 : ℝ)) := by
    change σ ^ 2 * ((1 : ℕ) : ℝ) / (1 * ((1 : ℕ) : ℝ)) = _
    dsimp [σ]; rw [← Real.exp_nat_mul, Nat.cast_one, mul_one, one_mul, div_one]
    congr 1; rw [Nat.cast_ofNat, mul_div_assoc', mul_div_mul_left _ _ (by norm_num)]
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    hopt_eq, ?_, rfl, ?_⟩
  · rw [hopt_eq, hlog_neg, show (1 / 10000 : ℝ) = Real.exp (-Real.log 10000) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, Real.exp_le_exp]
    linarith
  · rw [hopt_eq, hlog_neg, Real.exp_le_one_iff]; nlinarith
  · rw [hlog_inv]; norm_num; linarith
  · set lamMin : ℝ := 1 / 10000
    set eps : ℝ := 1 / 13
    set δ : ℝ := Real.log (1 / lamMin) / ((29 : ℕ) - 1 : ℝ)
    set u : ℝ := eps * δ
    have hu_eq : u = Real.log 10000 / 364 := by dsimp [u, eps, δ, lamMin]; rw [hlog_inv]; ring
    have hu_hi : u < 1 / 39 := by rw [hu_eq]; linarith
    have hu_pos : 0 < u := by rw [hu_eq]; linarith
    change min eps (1 - eps) ^ 2 * M.optLam *
        ∫ s, logRidgeErrorFun lamMin M.optLam 29 s ∂(M.spectralMeasure : Measure ℝ) <
      M.classExcessRisk (logRidgeGrid lamMin 29)
    rw [log_ridge_grid_reduction M (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hopt_eq,
      unit_gaussian_integral_of_zero hσ (logRidgeErrorFun_zero lamMin M.optLam 29),
      logRidgeErrorFun_apply, show min eps (1 - eps) = eps by dsimp [eps]; norm_num]
    have hint_eq :
        eps ^ 2 * M.optLam * ((Real.log (1 / lamMin) / ((29 : ℕ) - 1 : ℝ)) ^ 2 *
            ((1 * M.optLam) / (M.optLam + 1) ^ 3)) =
          M.optLam ^ 2 * u ^ 2 / (M.optLam + 1) ^ 3 := by
      dsimp [u, δ, eps, lamMin]; norm_num; ring
    rw [hint_eq]
    have hopt_u : M.optLam = Real.exp (-(14 * u)) := by
      rw [hopt_eq, hlog_neg]; congr 1; rw [hu_eq]; ring
    have hopt_pos : 0 < M.optLam := M.optLam_pos
    refine lt_min ?_ ?_
    · rw [unit_gaussian_excessRisk_ridgeShrinker hσ
          (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le),
        show (1 - eps) * δ = 12 * u by dsimp [u, eps]; ring]
      have hexp12 : Real.exp (-(12 * u)) ≤ 1 - 6 * u := by
        have h1 : 1 + 12 * u ≤ Real.exp (12 * u) := by linarith [Real.add_one_le_exp (12 * u)]
        rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]; nlinarith
      have h1 : Real.exp (-(12 * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hnum : 36 * u ^ 2 ≤ (1 - Real.exp (-(12 * u))) ^ 2 := by
        rw [show 36 * u ^ 2 = (6 * u) ^ 2 by ring]
        exact sq_le_sq_of_nonneg_le (by linarith) (by linarith)
      have hden : (M.optLam * Real.exp (-(12 * u)) + 1) ^ 2 ≤ (M.optLam + 1) ^ 2 :=
        sq_le_sq_of_nonneg_le (by positivity) (by nlinarith)
      have hnum' : M.optLam ^ 2 * u ^ 2 < M.optLam ^ 2 * (1 - Real.exp (-(12 * u))) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith [sq_pos_of_pos hu_pos]) (sq_pos_of_pos hopt_pos)
      have hden' :
          (M.optLam * Real.exp (-(12 * u)) + 1) ^ 2 * (M.optLam + 1) ≤ (M.optLam + 1) ^ 3 := by
        nlinarith [show (0 : ℝ) < M.optLam + 1 by positivity]
      rw [show (M.optLam * Real.exp (-(12 * u)) - M.optLam) ^ 2 /
          ((M.optLam * Real.exp (-(12 * u)) + 1) ^ 2 * (M.optLam + 1)) =
        M.optLam ^ 2 * (1 - Real.exp (-(12 * u))) ^ 2 /
          ((M.optLam * Real.exp (-(12 * u)) + 1) ^ 2 * (M.optLam + 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      exact mul_lt_mul_of_nonneg_of_pos hnum' hden' (by positivity) (by positivity)
    · rw [unit_gaussian_excessRisk_ridgeShrinker hσ
          (mul_nonneg M.optLam_pos.le (Real.exp_pos _).le)]
      have hepsδ : eps * δ = u := rfl
      rw [hepsδ]
      have hopt_lt : M.optLam < 5 / 6 := by
        rw [hopt_u, Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (14 * u)]
      have hsum3 : 1 + u + u ^ 2 / 2 ≤ Real.exp u :=
        sum_range_three u ▸ Real.sum_le_exp_of_nonneg hu_pos.le 3
      have hgap2 : u * Real.exp u - Real.exp u + 1 < (3 / 5 : ℝ) * u ^ 2 := by
        have hmul := mul_le_mul_of_nonpos_left hsum3 (by linarith : u - 1 ≤ 0)
        have hcubic : u ^ 3 < (1 / 39 : ℝ) * u ^ 2 := by nlinarith [sq_pos_of_pos hu_pos]
        nlinarith [sq_pos_of_pos hu_pos]
      have hgap2_nonneg : 0 ≤ u * Real.exp u - Real.exp u + 1 := by
        have h1 := Real.one_sub_le_exp_neg u
        rw [Real.exp_neg] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
        rw [inv_mul_cancel₀ (Real.exp_pos u).ne'] at hmul; linarith
      have hcross : u * (M.optLam * Real.exp u + 1) < (Real.exp u - 1) * (M.optLam + 1) := by
        have h1 := mul_lt_mul' hopt_lt.le hgap2 hgap2_nonneg (by norm_num : (0 : ℝ) < 5 / 6)
        linarith
      have hsq :
          u ^ 2 * (M.optLam * Real.exp u + 1) ^ 2 < (Real.exp u - 1) ^ 2 * (M.optLam + 1) ^ 2 := by
        rw [← mul_pow, ← mul_pow]; exact pow_lt_pow_left₀ hcross (by positivity) (by norm_num)
      rw [show (M.optLam * Real.exp u - M.optLam) ^ 2 /
          ((M.optLam * Real.exp u + 1) ^ 2 * (M.optLam + 1)) =
        M.optLam ^ 2 * (Real.exp u - 1) ^ 2 /
          ((M.optLam * Real.exp u + 1) ^ 2 * (M.optLam + 1)) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity),
        show M.optLam ^ 2 * u ^ 2 * ((M.optLam * Real.exp u + 1) ^ 2 * (M.optLam + 1)) =
          u ^ 2 * (M.optLam * Real.exp u + 1) ^ 2 * (M.optLam ^ 2 * (M.optLam + 1)) by ring,
        show M.optLam ^ 2 * (Real.exp u - 1) ^ 2 * (M.optLam + 1) ^ 3 =
          (Real.exp u - 1) ^ 2 * (M.optLam + 1) ^ 2 * (M.optLam ^ 2 * (M.optLam + 1)) by ring]
      exact mul_lt_mul_of_pos_right hsq (by positivity)

end Papers.arxiv_2108_11872

