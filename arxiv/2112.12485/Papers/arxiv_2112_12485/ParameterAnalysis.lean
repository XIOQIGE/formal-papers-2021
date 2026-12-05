module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roya Paridar, Nader Mokari, Eduard
   Jorswieck, Mohammad Reza Javan, "On the Reception Process of Molecular Communication-Based
   Drug Delivery", arXiv:2112.12485 (v1), https://arxiv.org/abs/2112.12485. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12485.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2112_12485.QueuingModel
import Papers.arxiv_2112_12485.ReleaseBounds

/-!
# Analytical Parameter Comparisons and Rejection-Rate Decomposition

Formalization of the comparative analysis and parameter monotonicity properties of Section V of
Paridar, Mokari, Jorswieck, and Javan (`arXiv:2112.12485v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12485.rejectionRate_strictMono_lam`,
  `Papers.arxiv_2112_12485.rejectionRate_strictAnti_mu`,
  `Papers.arxiv_2112_12485.tendsto_rejectionRate_atTop_mu`: monotonicity and vanishing limit of
  the rejection rate $\gamma(\lambda, \mu)$.
- `Papers.arxiv_2112_12485.activeOnlyRejectionRate_le_rejectionRate`,
  `Papers.arxiv_2112_12485.activeOnlyRejectionRate_lt_rejectionRate`,
  `Papers.arxiv_2112_12485.rejectionRate_sub_activeOnly_strictMono_lam`,
  `Papers.arxiv_2112_12485.tendsto_rejectionRate_sub_activeOnly_atTop_mu`: comparison
  $\gamma \ge \gamma'$ against the active-receptor-only model, growth of $\gamma - \gamma'$ in
  $\lambda$, and asymptotic convergence $\gamma - \gamma' \to 0$ as $\mu \to \infty$.
- `Papers.arxiv_2112_12485.minReleaseRate_strictMono_R`,
  `Papers.arxiv_2112_12485.maxReleaseRate_strictMono_R`,
  `Papers.arxiv_2112_12485.minReleaseRate_strictMono_f`,
  `Papers.arxiv_2112_12485.admissibleIntervalWidth_strictAnti_f`,
  `Papers.arxiv_2112_12485.minReleaseRate_sub_noRejection_eq`,
  `Papers.arxiv_2112_12485.noRejectionMinReleaseRate_lt_minReleaseRate`,
  `Papers.arxiv_2112_12485.minReleaseRate_sub_noRejection_strictMono_f`: monotonicity of
  $Q_{\min}/\Delta t$ and $Q_{\max}/\Delta t$, shrinking interval width in $f$, and strict
  comparison $Q_{\min} > Q^{[28]}_{\min}$.
- `Papers.arxiv_2112_12485.rejectionRateActive_add_other`,
  `Papers.arxiv_2112_12485.rejectionRateActive_nonneg`,
  `Papers.arxiv_2112_12485.rejectionRateOther_nonneg`,
  `Papers.arxiv_2112_12485.rejectionRateActive_eq_other_half`,
  `Papers.arxiv_2112_12485.rejectionRateActive_lt_other_of_lt_half`: decomposition
  $\gamma = \gamma_a + \gamma_b$.

## Source correspondence

Compiled source `Queuing_theory.tex` (`arXiv:2112.12485v1`):
- Section V.A–B: monotonicity of $\gamma$ and comparison $\gamma \ge \gamma'$.
- Section V.D: monotonicity of $Q_{\min}/\Delta t, Q_{\max}/\Delta t$ and comparison with
  $Q^{[28]}_{\min}/\Delta t$.
- Section V.E, Eq. `\eqref{eq:alanyse}`: decomposition $\gamma = \gamma_a + \gamma_b$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12485

/-! ### Private Algebraic Helpers for $\gamma$ and $\gamma'$ -/

private lemma rejectionRate_zero_left {mu : ℝ} (hmu : 0 ≤ mu) :
    rejectionRate 0 mu = 0 := by
  rw [rejectionRate_apply]
  have h0 : mu ^ 2 + 4 * (0 : ℝ) ^ 2 = mu ^ 2 := by ring
  rw [h0, Real.sqrt_sq hmu]
  ring

private lemma rejectionRate_eq_two_mul_sq_div {lam mu : ℝ} (hlam : 0 < lam) :
    rejectionRate lam mu = (2 * lam ^ 2) / (Real.sqrt (mu ^ 2 + 4 * lam ^ 2) + mu) := by
  rw [rejectionRate_apply]
  have hsq_nonneg : 0 ≤ mu ^ 2 + 4 * lam ^ 2 := by positivity
  have hden_pos : 0 < Real.sqrt (mu ^ 2 + 4 * lam ^ 2) + mu := by
    have hlt : -mu < Real.sqrt (mu ^ 2 + 4 * lam ^ 2) :=
      calc -mu ≤ |mu| := neg_le_abs mu
        _ = Real.sqrt (mu ^ 2) := (Real.sqrt_sq_eq_abs mu).symm
        _ < Real.sqrt (mu ^ 2 + 4 * lam ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg mu) (by nlinarith [sq_pos_of_pos hlam])
    linarith
  rw [eq_div_iff hden_pos.ne']
  have hprod : (Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 = mu ^ 2 + 4 * lam ^ 2 :=
    Real.sq_sqrt hsq_nonneg
  nlinarith

private lemma rejectionRate_sub_activeOnly_eq {lam mu : ℝ} (hsum : 0 < mu + lam) :
    rejectionRate lam mu - activeOnlyRejectionRate lam mu =
      (2 * mu * lam ^ 3) /
        ((mu + lam) * ((mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) +
          (mu ^ 2 + mu * lam + 2 * lam ^ 2))) := by
  rw [rejectionRate_apply, activeOnlyRejectionRate_apply]
  have hA_pos : 0 < (mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) +
      (mu ^ 2 + mu * lam + 2 * lam ^ 2) := by
    have h1 : 0 ≤ (mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) :=
      mul_nonneg hsum.le (Real.sqrt_nonneg _)
    have h2 : 0 < mu ^ 2 + mu * lam + 2 * lam ^ 2 := by
      have hsq : 0 < (mu + lam) ^ 2 + mu ^ 2 + 3 * lam ^ 2 := by positivity
      linarith
    linarith
  have hden_ne := mul_ne_zero hsum.ne' hA_pos.ne'
  have hlhs :
      (1 / 2 : ℝ) * (Real.sqrt (mu ^ 2 + 4 * lam ^ 2) - mu) - lam ^ 2 / (mu + lam) =
        ((mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) -
          (mu ^ 2 + mu * lam + 2 * lam ^ 2)) / (2 * (mu + lam)) := by
    field_simp [hsum.ne']
    ring
  rw [hlhs, div_eq_div_iff (mul_ne_zero two_ne_zero hsum.ne') hden_ne]
  have hsq : (Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 = mu ^ 2 + 4 * lam ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination (mu + lam) ^ 3 * hsq

/-! ### Section V.A–B: Monotonicity of $\gamma$ and Comparison $\gamma \ge \gamma'$ -/

/-- The rejection rate `γ(λ, μ)` is strictly increasing in `λ ≥ 0` for any `μ : ℝ`. -/
theorem rejectionRate_strictMono_lam (mu : ℝ) :
    StrictMonoOn (fun lam ↦ rejectionRate lam mu) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hlt
  dsimp only
  rw [rejectionRate_apply, rejectionRate_apply]
  have hsq : lam₁ ^ 2 < lam₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hlam₁]
  have hsqrt : Real.sqrt (mu ^ 2 + 4 * lam₁ ^ 2) < Real.sqrt (mu ^ 2 + 4 * lam₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- For `λ > 0`, the rejection rate `γ(λ, μ)` is strictly decreasing in `μ > 0`. -/
theorem rejectionRate_strictAnti_mu {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (fun mu ↦ rejectionRate lam mu) (Set.Ioi 0) := by
  intro mu₁ hmu₁ mu₂ _ hlt
  dsimp only
  rw [rejectionRate_eq_two_mul_sq_div hlam, rejectionRate_eq_two_mul_sq_div hlam]
  have hmu₁_pos : 0 < mu₁ := Set.mem_Ioi.mp hmu₁
  have hsqrt : Real.sqrt (mu₁ ^ 2 + 4 * lam ^ 2) < Real.sqrt (mu₂ ^ 2 + 4 * lam ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-- As the unbinding rate `μ → ∞`, the rejection rate `γ(λ, μ)` vanishes. -/
theorem tendsto_rejectionRate_atTop_mu (lam : ℝ) :
    Filter.Tendsto (fun mu ↦ rejectionRate lam mu) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun mu : ℝ ↦ (2 * lam ^ 2) / mu) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with mu hmu
    exact rejectionRate_nonneg (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with mu hmu
    have hmu_pos : 0 < mu := by linarith
    rcases eq_or_ne lam 0 with rfl | hlam_ne
    · rw [rejectionRate_zero_left hmu_pos.le]; positivity
    · have hlam_pos : 0 < |lam| := abs_pos.mpr hlam_ne
      have hlam_sq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
      have h1 : rejectionRate |lam| mu = rejectionRate lam mu := by
        rw [rejectionRate_apply, rejectionRate_apply, hlam_sq]
      rw [← h1, rejectionRate_eq_two_mul_sq_div hlam_pos, hlam_sq]
      exact div_le_div_of_nonneg_left (by positivity) hmu_pos
        (by linarith [Real.sqrt_nonneg (mu ^ 2 + 4 * lam ^ 2)])

/-- The proposed rejection rate `γ` is always at least the active-receptor-only rate
`γ' = λ² / (μ + λ)`. -/
theorem activeOnlyRejectionRate_le_rejectionRate {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : 0 < mu + lam) :
    activeOnlyRejectionRate lam mu ≤ rejectionRate lam mu := by
  have hdiff : 0 ≤ rejectionRate lam mu - activeOnlyRejectionRate lam mu := by
    rw [rejectionRate_sub_activeOnly_eq hsum]
    have hpos : 0 < (mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) +
        (mu ^ 2 + mu * lam + 2 * lam ^ 2) := by
      nlinarith [mul_nonneg hsum.le (Real.sqrt_nonneg (mu ^ 2 + 4 * lam ^ 2)),
        mul_nonneg hmu hlam]
    positivity
  linarith

/-- Strict inequality `γ' < γ` whenever both `λ > 0` and `μ > 0`. -/
theorem activeOnlyRejectionRate_lt_rejectionRate {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    activeOnlyRejectionRate lam mu < rejectionRate lam mu := by
  have hdiff : 0 < rejectionRate lam mu - activeOnlyRejectionRate lam mu := by
    rw [rejectionRate_sub_activeOnly_eq (by linarith)]
    positivity
  linarith

private lemma rejectionRate_sub_activeOnly_scaled {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    rejectionRate lam mu - activeOnlyRejectionRate lam mu =
      (2 * mu) /
        ((mu / lam + 1) *
          ((mu / lam + 1) * Real.sqrt ((mu / lam) ^ 2 + 4) +
            ((mu / lam) ^ 2 + mu / lam + 2))) := by
  rw [rejectionRate_sub_activeOnly_eq (by linarith)]
  have hsqrt : lam * Real.sqrt ((mu / lam) ^ 2 + 4) = Real.sqrt (mu ^ 2 + 4 * lam ^ 2) :=
    calc lam * Real.sqrt ((mu / lam) ^ 2 + 4) =
          Real.sqrt (lam ^ 2) * Real.sqrt ((mu / lam) ^ 2 + 4) := by rw [Real.sqrt_sq hlam.le]
      _ = Real.sqrt (lam ^ 2 * ((mu / lam) ^ 2 + 4)) := (Real.sqrt_mul (sq_nonneg lam) _).symm
      _ = Real.sqrt (mu ^ 2 + 4 * lam ^ 2) := by congr 1; field_simp [hlam.ne']
  have hden_pos : 0 < (mu / lam + 1) *
      ((mu / lam + 1) * Real.sqrt ((mu / lam) ^ 2 + 4) +
        ((mu / lam) ^ 2 + mu / lam + 2)) := by positivity
  have hden2_pos : 0 < (mu + lam) * ((mu + lam) * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) +
      (mu ^ 2 + mu * lam + 2 * lam ^ 2)) := by positivity
  rw [div_eq_div_iff hden2_pos.ne' hden_pos.ne', ← hsqrt]
  field_simp [hlam.ne']

/-- For `μ > 0`, the excess rejection rate `γ(λ, μ) - γ'(λ, μ)` strictly increases with
`λ ≥ 0` (and hence with the release rate `Q`). -/
theorem rejectionRate_sub_activeOnly_strictMono_lam {mu : ℝ} (hmu : 0 < mu) :
    StrictMonoOn (fun lam ↦ rejectionRate lam mu - activeOnlyRejectionRate lam mu) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hlt
  dsimp only
  have hlam₁_nonneg : 0 ≤ lam₁ := Set.mem_Ici.mp hlam₁
  have hlam₂_pos : 0 < lam₂ := lt_of_le_of_lt hlam₁_nonneg hlt
  rcases eq_or_lt_of_le hlam₁_nonneg with rfl | hlam₁_pos
  · have hzero : rejectionRate 0 mu - activeOnlyRejectionRate 0 mu = 0 := by
      rw [rejectionRate_zero_left hmu.le, activeOnlyRejectionRate_apply]; ring
    rw [hzero]
    exact sub_pos.mpr (activeOnlyRejectionRate_lt_rejectionRate hlam₂_pos hmu)
  · rw [rejectionRate_sub_activeOnly_scaled hlam₁_pos hmu,
      rejectionRate_sub_activeOnly_scaled hlam₂_pos hmu]
    set t₁ := mu / lam₁
    set t₂ := mu / lam₂
    have ht₂_pos : 0 < t₂ := div_pos hmu hlam₂_pos
    have ht_lt : t₂ < t₁ := div_lt_div_of_pos_left hmu hlam₁_pos hlt
    have hsqrt_lt : Real.sqrt (t₂ ^ 2 + 4) < Real.sqrt (t₁ ^ 2 + 4) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have h1 : (t₂ + 1) * Real.sqrt (t₂ ^ 2 + 4) < (t₁ + 1) * Real.sqrt (t₁ ^ 2 + 4) :=
      mul_lt_mul'' (by linarith) hsqrt_lt (by positivity) (Real.sqrt_nonneg _)
    have hden_lt :
        (t₂ + 1) * ((t₂ + 1) * Real.sqrt (t₂ ^ 2 + 4) + (t₂ ^ 2 + t₂ + 2)) <
          (t₁ + 1) * ((t₁ + 1) * Real.sqrt (t₁ ^ 2 + 4) + (t₁ ^ 2 + t₁ + 2)) :=
      mul_lt_mul'' (by linarith) (by nlinarith) (by positivity) (by positivity)
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt

/-- As the unbinding rate `μ → ∞`, the difference `γ(λ, μ) - γ'(λ, μ)` vanishes. -/
theorem tendsto_rejectionRate_sub_activeOnly_atTop_mu (lam : ℝ) :
    Filter.Tendsto (fun mu ↦ rejectionRate lam mu - activeOnlyRejectionRate lam mu)
      Filter.atTop (nhds 0) := by
  have hactive :
      Filter.Tendsto (fun mu : ℝ ↦ activeOnlyRejectionRate lam mu) Filter.atTop (nhds 0) := by
    simp only [activeOnlyRejectionRate_apply]
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop lam Filter.tendsto_id)
  simpa using (tendsto_rejectionRate_atTop_mu lam).sub hactive

/-! ### Section V.D: Monotonicity of Release Bounds and Baseline Comparison -/

/-- For feasible parameters, `minReleaseRate D R mu f KPlus` is strictly increasing in the
transmitter-receiver distance `R > 0`. -/
theorem minReleaseRate_strictMono_R {D mu f KPlus : ℝ}
    (hD : 0 < D) (hmu : 0 < mu) (hK : 0 < KPlus) (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    StrictMonoOn (fun R ↦ minReleaseRate D R mu f KPlus) (Set.Ioi 0) := by
  intro R₁ _ R₂ _ hlt
  dsimp only
  have hslope : 0 < minReleaseRate D 1 mu f KPlus :=
    minReleaseRate_pos hD zero_lt_one hmu hK hf₀ hf₁
  have hlin : ∀ R : ℝ, minReleaseRate D R mu f KPlus = R * minReleaseRate D 1 mu f KPlus := by
    intro R; rw [minReleaseRate_apply, minReleaseRate_apply]; ring
  rw [hlin R₁, hlin R₂]
  exact mul_lt_mul_of_pos_right hlt hslope

/-- For `D > 0` and `N_m > 0`, `maxReleaseRate D R Nm` is strictly increasing in the
transmitter-receiver distance `R > 0`. -/
theorem maxReleaseRate_strictMono_R {D : ℝ} {Nm : ℕ} (hD : 0 < D) (hNm : 0 < Nm) :
    StrictMonoOn (fun R ↦ maxReleaseRate D R Nm) (Set.Ioi 0) := by
  intro R₁ _ R₂ _ hlt
  dsimp only
  rw [maxReleaseRate_apply, maxReleaseRate_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNm_pos : (0 : ℝ) < (Nm : ℝ) := Nat.cast_pos.mpr hNm
  have hslope : 0 < 4 * Real.pi * D * (Nm : ℝ) := by positivity
  nlinarith

/-- The minimum effective release rate `Q_min / Δt` is strictly increasing in the target
occupancy factor `f ∈ (0, K⁺ / (K⁺ + 1))`. -/
theorem minReleaseRate_strictMono_f {D R mu KPlus : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus) :
    StrictMonoOn (fun f ↦ minReleaseRate D R mu f KPlus) (Set.Ioo 0 (KPlus / (KPlus + 1))) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rcases Set.mem_Ioo.mp hf₁ with ⟨hf₁_pos, hf₁_hi⟩
  rcases Set.mem_Ioo.mp hf₂ with ⟨hf₂_pos, hf₂_hi⟩
  have hf₁_lt1 : f₁ < 1 := lt_trans hf₁_hi ((div_lt_one (by linarith)).mpr (by linarith))
  have hf₂_lt1 : f₂ < 1 := lt_trans hf₂_hi ((div_lt_one (by linarith)).mpr (by linarith))
  have h1f₁ : 0 < 1 - f₁ := by linarith
  have h1f₂ : 0 < 1 - f₂ := by linarith
  have hden₁ := (minReleaseRate_denom_pos_iff hK hf₁_pos.le hf₁_lt1.le).mpr hf₁_hi
  have hden₂ := (minReleaseRate_denom_pos_iff hK hf₂_pos.le hf₂_lt1.le).mpr hf₂_hi
  rw [minReleaseRate_apply, minReleaseRate_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 4 * Real.pi * D * R * mu := by positivity
  have hrewrite : ∀ f : ℝ,
      4 * Real.pi * D * R * mu * f * (1 - f) / (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) =
        (4 * Real.pi * D * R * mu) * ((f * (1 - f)) / (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus)) := by
    intro f; ring
  rw [hrewrite f₁, hrewrite f₂]
  apply mul_lt_mul_of_pos_left _ hc
  have hu_lt : f₁ / (1 - f₁) < f₂ / (1 - f₂) := (div_lt_div_iff₀ h1f₁ h1f₂).mpr (by linarith)
  have hv_lt : (1 - f₂) / f₂ < (1 - f₁) / f₁ := (div_lt_div_iff₀ hf₂_pos hf₁_pos).mpr (by linarith)
  have hd_pos : 0 < KPlus * ((1 - f₂) / f₂) - (f₂ / (1 - f₂)) / KPlus := by
    have heq : (f₂ * (1 - f₂)) * (KPlus * ((1 - f₂) / f₂) - (f₂ / (1 - f₂)) / KPlus) =
        KPlus * (1 - f₂) ^ 2 - f₂ ^ 2 / KPlus := by field_simp [hf₂_pos.ne', h1f₂.ne', hK.ne']
    exact pos_of_mul_pos_right (heq.symm ▸ hden₂) (by positivity)
  have hd_lt : KPlus * ((1 - f₂) / f₂) - (f₂ / (1 - f₂)) / KPlus <
      KPlus * ((1 - f₁) / f₁) - (f₁ / (1 - f₁)) / KPlus := by
    linarith [mul_lt_mul_of_pos_left hv_lt hK, div_lt_div_of_pos_right hu_lt hK]
  have hform₁ : (f₁ * (1 - f₁)) / (KPlus * (1 - f₁) ^ 2 - f₁ ^ 2 / KPlus) =
      1 / (KPlus * ((1 - f₁) / f₁) - (f₁ / (1 - f₁)) / KPlus) := by
    rw [div_eq_div_iff hden₁.ne' (lt_trans hd_pos hd_lt).ne']
    field_simp [hf₁_pos.ne', h1f₁.ne', hK.ne']
  have hform₂ : (f₂ * (1 - f₂)) / (KPlus * (1 - f₂) ^ 2 - f₂ ^ 2 / KPlus) =
      1 / (KPlus * ((1 - f₂) / f₂) - (f₂ / (1 - f₂)) / KPlus) := by
    rw [div_eq_div_iff hden₂.ne' hd_pos.ne']
    field_simp [hf₂_pos.ne', h1f₂.ne', hK.ne']
  rw [hform₁, hform₂]
  exact div_lt_div_of_pos_left zero_lt_one hd_pos hd_lt

/-- The length `Q_max / Δt - Q_min / Δt` of the admissible release-rate interval strictly
decreases as the target occupancy factor `f ∈ (0, K⁺ / (K⁺ + 1))` increases. -/
theorem admissibleIntervalWidth_strictAnti_f {D R mu KPlus : ℝ} {Nm : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus) :
    StrictAntiOn (fun f ↦ maxReleaseRate D R Nm - minReleaseRate D R mu f KPlus)
      (Set.Ioo 0 (KPlus / (KPlus + 1))) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  exact sub_lt_sub_left (minReleaseRate_strictMono_f hD hR hmu hK hf₁ hf₂ hlt) _

/-- Closed-form excess of `minReleaseRate` over the no-rejection lower bound
`noRejectionMinReleaseRate`. -/
theorem minReleaseRate_sub_noRejection_eq {D R mu f KPlus : ℝ}
    (hK : 0 < KPlus) (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    minReleaseRate D R mu f KPlus - noRejectionMinReleaseRate D R mu f KPlus =
      (4 * Real.pi * D * R * mu * f ^ 3) /
        (KPlus ^ 2 * (1 - f) * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus)) := by
  rw [minReleaseRate_apply, noRejectionMinReleaseRate_apply]
  have hf_lt1 : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have h1f : 1 - f ≠ 0 := by linarith
  have hden := ((minReleaseRate_denom_pos_iff hK hf₀.le hf_lt1.le).mpr hf₁).ne'
  have hd1 := mul_ne_zero hK.ne' h1f
  have hd2 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hK.ne') h1f) hden
  rw [div_sub_div _ _ hden hd1, div_eq_div_iff (mul_ne_zero hden hd1) hd2]
  have hKdiv : f ^ 2 / KPlus * KPlus = f ^ 2 := div_mul_cancel₀ (f ^ 2) hK.ne'
  linear_combination
    4 * Real.pi * D * R * mu * f * KPlus * (1 - f) * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) *
      hKdiv

/-- The proposed minimum release rate `minReleaseRate` strictly exceeds the no-rejection baseline
`noRejectionMinReleaseRate` throughout the feasible regime `0 < f < K⁺ / (K⁺ + 1)`. -/
theorem noRejectionMinReleaseRate_lt_minReleaseRate {D R mu f KPlus : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    noRejectionMinReleaseRate D R mu f KPlus < minReleaseRate D R mu f KPlus := by
  have hdiff : 0 < minReleaseRate D R mu f KPlus - noRejectionMinReleaseRate D R mu f KPlus := by
    rw [minReleaseRate_sub_noRejection_eq hK hf₀ hf₁]
    have hf_lt1 : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
    have h1f : 0 < 1 - f := by linarith
    have hden := (minReleaseRate_denom_pos_iff hK hf₀.le hf_lt1.le).mpr hf₁
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  linarith

/-- The excess release rate `minReleaseRate - noRejectionMinReleaseRate` strictly increases with
the target occupancy factor `f ∈ (0, K⁺ / (K⁺ + 1))`. -/
theorem minReleaseRate_sub_noRejection_strictMono_f {D R mu KPlus : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus) :
    StrictMonoOn
      (fun f ↦ minReleaseRate D R mu f KPlus - noRejectionMinReleaseRate D R mu f KPlus)
      (Set.Ioo 0 (KPlus / (KPlus + 1))) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rcases Set.mem_Ioo.mp hf₁ with ⟨hf₁_pos, hf₁_hi⟩
  rcases Set.mem_Ioo.mp hf₂ with ⟨hf₂_pos, hf₂_hi⟩
  rw [minReleaseRate_sub_noRejection_eq hK hf₁_pos hf₁_hi,
    minReleaseRate_sub_noRejection_eq hK hf₂_pos hf₂_hi]
  have hf₁_lt1 : f₁ < 1 := lt_trans hf₁_hi ((div_lt_one (by linarith)).mpr (by linarith))
  have hf₂_lt1 : f₂ < 1 := lt_trans hf₂_hi ((div_lt_one (by linarith)).mpr (by linarith))
  have h1f₁ : 0 < 1 - f₁ := by linarith
  have h1f₂ : 0 < 1 - f₂ := by linarith
  have hden₁ := (minReleaseRate_denom_pos_iff hK hf₁_pos.le hf₁_lt1.le).mpr hf₁_hi
  have hden₂ := (minReleaseRate_denom_pos_iff hK hf₂_pos.le hf₂_lt1.le).mpr hf₂_hi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < (4 * Real.pi * D * R * mu) / KPlus ^ 2 := by positivity
  have hrewrite : ∀ f : ℝ,
      (4 * Real.pi * D * R * mu * f ^ 3) /
          (KPlus ^ 2 * (1 - f) * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus)) =
        ((4 * Real.pi * D * R * mu) / KPlus ^ 2) *
          (f ^ 3 / ((1 - f) * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus))) := by
    intro f; rw [mul_assoc (KPlus ^ 2), mul_div_mul_comm]
  rw [hrewrite f₁, hrewrite f₂]
  apply mul_lt_mul_of_pos_left _ hc
  have hsq_lt : f₁ ^ 2 < f₂ ^ 2 := by rw [sq, sq]; exact mul_lt_mul'' hlt hlt hf₁_pos.le hf₁_pos.le
  have hnum_lt : f₁ ^ 3 < f₂ ^ 3 :=
    calc f₁ ^ 3 = f₁ ^ 2 * f₁ := by ring
      _ < f₂ ^ 2 * f₂ := mul_lt_mul'' hsq_lt hlt (sq_nonneg f₁) hf₁_pos.le
      _ = f₂ ^ 3 := by ring
  have hpoly_lt :
      KPlus * (1 - f₂) ^ 2 - f₂ ^ 2 / KPlus < KPlus * (1 - f₁) ^ 2 - f₁ ^ 2 / KPlus := by
    have hsq1 : (1 - f₂) ^ 2 < (1 - f₁) ^ 2 := by
      rw [sq, sq]; exact mul_lt_mul'' (by linarith) (by linarith) h1f₂.le h1f₂.le
    have hsq2 : f₁ ^ 2 / KPlus < f₂ ^ 2 / KPlus := div_lt_div_of_pos_right hsq_lt hK
    nlinarith
  have hden_lt :
      (1 - f₂) * (KPlus * (1 - f₂) ^ 2 - f₂ ^ 2 / KPlus) <
        (1 - f₁) * (KPlus * (1 - f₁) ^ 2 - f₁ ^ 2 / KPlus) :=
    mul_lt_mul'' (by linarith) hpoly_lt h1f₂.le hden₂.le
  rw [div_lt_div_iff₀ (mul_pos h1f₁ hden₁) (mul_pos h1f₂ hden₂)]
  exact lt_trans (mul_lt_mul_of_pos_right hnum_lt (mul_pos h1f₂ hden₂))
    (mul_lt_mul_of_pos_left hden_lt (by positivity))

/-! ### Section V.E: Decomposition $\gamma = \gamma_a + \gamma_b$ -/

/-- Additive decomposition `γ = γ_a + γ_b` into active-receptor and non-receptor rejection
components (`\eqref{eq:alanyse}`). -/
theorem rejectionRateActive_add_other (alpha lam mu : ℝ) :
    rejectionRateActive alpha lam mu + rejectionRateOther alpha lam mu = rejectionRate lam mu := by
  rw [rejectionRateActive_apply, rejectionRateOther_apply]
  ring

/-- Nonnegativity of the active-receptor rejection component `γ_a = α γ` for `α ≥ 0` and
`μ ≥ 0`. -/
theorem rejectionRateActive_nonneg {alpha lam mu : ℝ}
    (halpha₀ : 0 ≤ alpha) (hmu : 0 ≤ mu) :
    0 ≤ rejectionRateActive alpha lam mu := by
  rw [rejectionRateActive_apply]
  exact mul_nonneg halpha₀ (rejectionRate_nonneg hmu)

/-- Nonnegativity of the non-receptor rejection component `γ_b = (1 - α) γ` for `α ≤ 1`
and `μ ≥ 0`. -/
theorem rejectionRateOther_nonneg {alpha lam mu : ℝ}
    (halpha₁ : alpha ≤ 1) (hmu : 0 ≤ mu) :
    0 ≤ rejectionRateOther alpha lam mu := by
  rw [rejectionRateOther_apply]
  exact mul_nonneg (sub_nonneg.mpr halpha₁) (rejectionRate_nonneg hmu)

/-- At `α = 1 / 2`, the active-receptor and non-receptor rejection components are equal
(`γ_a = γ_b`). -/
theorem rejectionRateActive_eq_other_half {alpha lam mu : ℝ} (halpha : alpha = 1 / 2) :
    rejectionRateActive alpha lam mu = rejectionRateOther alpha lam mu := by
  rw [rejectionRateActive_apply, rejectionRateOther_apply, halpha]
  ring

/-- For `α < 1 / 2`, `λ > 0`, and `μ ≥ 0`, non-receptor causes strictly dominate active-receptor
rejection (`γ_a < γ_b`). -/
theorem rejectionRateActive_lt_other_of_lt_half {alpha lam mu : ℝ}
    (halpha : alpha < 1 / 2) (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    rejectionRateActive alpha lam mu < rejectionRateOther alpha lam mu := by
  rw [rejectionRateActive_apply, rejectionRateOther_apply]
  exact mul_lt_mul_of_pos_right (by linarith) (rejectionRate_pos hlam hmu)

end Papers.arxiv_2112_12485
