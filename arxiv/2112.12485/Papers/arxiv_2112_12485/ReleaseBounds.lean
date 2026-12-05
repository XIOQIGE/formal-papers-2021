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
import Papers.arxiv_2112_12485.QueuingModel

/-!
# Rate-Theory and Occupancy-Theory Dosage Release Bounds

Formalization of Section IV of Paridar, Mokari, Jorswieck, and Javan
(`arXiv:2112.12485v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12485.occupancyFactor_eq_iff_effectiveConcentration`: equivalence between
  receptor occupancy factor $f$ and effective concentration $C$.
- `Papers.arxiv_2112_12485.occupancyFactor_coupled_lt_ceiling`: sharp feasibility ceiling
  $f < K^+ / (K^+ + 1)$ under the coupled arrival-rejection law.
- `Papers.arxiv_2112_12485.minReleaseRate_denom_pos_iff`,
  `Papers.arxiv_2112_12485.minReleaseRate_pos`: denominator positivity criterion and strict
  positivity of $Q_{\min} / \Delta t$.
- `Papers.arxiv_2112_12485.coupled_occupancyFactor_eq_iff_minReleaseRate`,
  `Papers.arxiv_2112_12485.coupled_occupancyFactor_ge_iff_minReleaseRate`,
  `Papers.arxiv_2112_12485.minReleaseRate_eq_rateTheory_form`: equivalence of the coupled
  steady-state occupancy threshold and the closed-form lower bound $Q_{\min}/\Delta t$.
- `Papers.arxiv_2112_12485.enterRate_le_capacity_iff_maxReleaseRate`,
  `Papers.arxiv_2112_12485.isAdmissibleReleaseRate_iff_physical`,
  `Papers.arxiv_2112_12485.admissibleReleaseInterval_nonempty_iff`: occupancy-theory capacity
  upper bound $Q_{\max}/\Delta t$ and admissibility interval characterization.

## Source correspondence

Compiled source `Queuing_theory.tex` (`arXiv:2112.12485v1`):
- Section IV.A, Eqs. `\eqref{eq:f_factor}`, `\eqref{eq:least_effective}`,
  `\eqref{eq:Q_min1}`, `\eqref{eq:Q_min}`.
- Section IV.B, Eqs. `\eqref{eq:Q_max}`, `\eqref{eq:bound}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12485

/-! ### Section IV.A: Rate Theory and Coupled Lower Release Bound -/

/-- Equivalence between steady-state receptor occupancy factor `f` and minimum effective ligand
concentration `C` (`\eqref{eq:f_factor}` and `\eqref{eq:least_effective}`). -/
theorem occupancyFactor_eq_iff_effectiveConcentration {KPlus C mu gamma f : ℝ}
    (hK : 0 < KPlus) (hmg : 0 < mu + gamma) (hC : 0 ≤ C) (hf₁ : f < 1) :
    occupancyFactor KPlus C mu gamma = f ↔ C = effectiveConcentration KPlus f mu gamma := by
  rw [occupancyFactor_apply, effectiveConcentration_apply]
  have hden1 : KPlus * C + mu + gamma ≠ 0 := by linarith [mul_nonneg hK.le hC]
  have hden2 : KPlus * (1 - f) ≠ 0 := mul_ne_zero hK.ne' (by linarith)
  rw [div_eq_iff hden1, eq_div_iff hden2]
  constructor <;> intro h <;> linarith

/-- Sharp feasibility ceiling of the coupled rejection-occupancy model: for any nonnegative
concentration `C` and positive `K⁺, μ`, the coupled occupancy factor never reaches
`K⁺ / (K⁺ + 1)`. -/
theorem occupancyFactor_coupled_lt_ceiling {KPlus C mu : ℝ}
    (hK : 0 < KPlus) (hmu : 0 < mu) (hC : 0 ≤ C) :
    occupancyFactor KPlus C mu (rejectionRate C mu) < KPlus / (KPlus + 1) := by
  rw [occupancyFactor_apply]
  have hgam : 0 ≤ rejectionRate C mu := rejectionRate_nonneg hmu.le
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  have hC_lt : C < mu + rejectionRate C mu := by
    rw [rejectionRate_apply]
    have hsqrt : 2 * C - mu < Real.sqrt (mu ^ 2 + 4 * C ^ 2) := by
      by_cases hcase : 2 * C - mu < 0
      · exact lt_of_lt_of_le hcase (Real.sqrt_nonneg _)
      · push Not at hcase
        rw [← Real.sqrt_sq hcase]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  nlinarith

/-- Positivity criterion for the denominator `K⁺ (1 - f)² - f² / K⁺` of `minReleaseRate`. -/
theorem minReleaseRate_denom_pos_iff {KPlus f : ℝ} (hK : 0 < KPlus) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) :
    0 < KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus ↔ f < KPlus / (KPlus + 1) := by
  have hK1 : 0 < KPlus + 1 := by linarith
  have hsum_pos : 0 < KPlus * (1 - f) + f := by
    rcases eq_or_lt_of_le hf₀ with rfl | hf_pos
    · linarith
    · linarith [mul_nonneg hK.le (sub_nonneg.mpr hf₁)]
  have hfac : KPlus * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) =
      (KPlus * (1 - f) - f) * (KPlus * (1 - f) + f) := by
    field_simp [hK.ne']
    ring
  constructor
  · intro hpos
    have hprod : 0 < (KPlus * (1 - f) - f) * (KPlus * (1 - f) + f) := hfac ▸ mul_pos hK hpos
    have hlin : 0 < KPlus * (1 - f) - f := pos_of_mul_pos_left hprod hsum_pos.le
    rw [lt_div_iff₀ hK1]
    linarith
  · intro hlt
    rw [lt_div_iff₀ hK1] at hlt
    have hprod : 0 < KPlus * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) := by
      rw [hfac]
      exact mul_pos (by linarith) hsum_pos
    exact pos_of_mul_pos_right hprod hK.le

/-- Strict positivity of the minimum effective molecule release rate `Q_min / Δt` in the feasible
regime `0 < f < K⁺ / (K⁺ + 1)`. -/
theorem minReleaseRate_pos {D R mu f KPlus : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    0 < minReleaseRate D R mu f KPlus := by
  rw [minReleaseRate_apply]
  have hf_lt_one : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have h1f : 0 < 1 - f := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  exact div_pos (by positivity) ((minReleaseRate_denom_pos_iff hK hf₀.le hf_lt_one.le).mpr hf₁)

private lemma coupled_occupancy_quad_iff {D R dt mu KPlus f Q : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hdt : 0 < dt) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) (hQ : 0 < Q) :
    let lam := enterRate Q D R dt
    let a := f / (KPlus * (1 - f))
    (occupancyFactor KPlus lam mu (rejectionRate lam mu) = f ↔
        a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) = 2 * lam - a * mu) ∧
      (f ≤ occupancyFactor KPlus lam mu (rejectionRate lam mu) ↔
        a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) ≤ 2 * lam - a * mu) ∧
      (Q / dt = minReleaseRate D R mu f KPlus ↔
        (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 = (2 * lam - a * mu) ^ 2 ∧
          0 < 2 * lam - a * mu) ∧
      (minReleaseRate D R mu f KPlus ≤ Q / dt ↔
        (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 ≤ (2 * lam - a * mu) ^ 2 ∧
          0 < 2 * lam - a * mu) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4piDR : 0 < 4 * Real.pi * D * R := by positivity
  have hlam : 0 < enterRate Q D R dt := by rw [enterRate_apply]; positivity
  have hf_lt1 : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have h1f : 0 < 1 - f := by linarith
  have hden : 0 < KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus :=
    (minReleaseRate_denom_pos_iff hK hf₀.le hf_lt1.le).mpr hf₁
  set lam := enterRate Q D R dt
  set a := f / (KPlus * (1 - f))
  have hgam_pos : 0 < rejectionRate lam mu := rejectionRate_pos hlam hmu.le
  have hK1f : 0 < KPlus * (1 - f) := mul_pos hK h1f
  have ha_mul : a * (KPlus * (1 - f)) = f := div_mul_cancel₀ f hK1f.ne'
  have hK1f2 : 0 < KPlus * (1 - f) ^ 2 := by positivity
  have hocc_eq : occupancyFactor KPlus lam mu (rejectionRate lam mu) = f ↔
      a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) = 2 * lam - a * mu := by
    rw [occupancyFactor_apply,
      div_eq_iff (by positivity : KPlus * lam + mu + rejectionRate lam mu ≠ 0)]
    have h1 : KPlus * lam = f * (KPlus * lam + mu + rejectionRate lam mu) ↔
        a * (mu + rejectionRate lam mu) = lam := by
      constructor <;> intro h
      · exact mul_right_cancel₀ hK1f.ne' (by nlinarith)
      · have h' : a * (mu + rejectionRate lam mu) * (KPlus * (1 - f)) =
            lam * (KPlus * (1 - f)) := by rw [h]
        nlinarith
    rw [h1, rejectionRate_apply]
    constructor <;> intro h <;> linarith
  have hocc_le : f ≤ occupancyFactor KPlus lam mu (rejectionRate lam mu) ↔
      a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2) ≤ 2 * lam - a * mu := by
    rw [occupancyFactor_apply, le_div_iff₀ (by positivity)]
    have h1 : f * (KPlus * lam + mu + rejectionRate lam mu) ≤ KPlus * lam ↔
        a * (mu + rejectionRate lam mu) ≤ lam := by
      constructor <;> intro h
      · exact le_of_mul_le_mul_right (by nlinarith) hK1f
      · have h' := mul_le_mul_of_nonneg_right h hK1f.le; nlinarith
    rw [h1, rejectionRate_apply]
    constructor <;> intro h <;> linarith
  have hlam_mul : lam * (4 * Real.pi * D * R) = Q / dt := by
    have : lam = (Q / dt) / (4 * Real.pi * D * R) := by
      dsimp [lam]; rw [enterRate_apply]; ring
    rw [this]; exact div_mul_cancel₀ (Q / dt) h4piDR.ne'
  have hsq_lhs : (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 =
      a ^ 2 * mu ^ 2 + 4 * a ^ 2 * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hid : ((2 * lam - a * mu) ^ 2 - (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2) *
      (KPlus * (1 - f) ^ 2) =
      4 * lam * ((KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam - mu * f * (1 - f)) := by
    rw [hsq_lhs]; dsimp [a]; field_simp [hK.ne', h1f.ne']; ring
  have hpos_of_le : mu * f * (1 - f) ≤ (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam →
      0 < 2 * lam - a * mu := by
    intro h1
    have hsub : 0 < (f ^ 2 / KPlus) * lam := by positivity
    have ha_eq : a * mu * (KPlus * (1 - f) ^ 2) = mu * f * (1 - f) := by
      dsimp [a]; field_simp [hK.ne', h1f.ne']
    have hsub2 : a * mu * (KPlus * (1 - f) ^ 2) < 2 * lam * (KPlus * (1 - f) ^ 2) := by
      rw [ha_eq]; linarith [mul_pos hK1f2 hlam]
    linarith [lt_of_mul_lt_mul_right hsub2 hK1f2.le]
  have hmin_eq : Q / dt = minReleaseRate D R mu f KPlus ↔
      (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 = (2 * lam - a * mu) ^ 2 ∧
        0 < 2 * lam - a * mu := by
    rw [minReleaseRate_apply, eq_div_iff hden.ne', ← hlam_mul]
    constructor
    · intro heq
      have h1 : (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam = mu * f * (1 - f) :=
        mul_left_cancel₀ h4piDR.ne' (by linarith)
      have h2 : ((2 * lam - a * mu) ^ 2 - (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2) *
          (KPlus * (1 - f) ^ 2) = 0 := by rw [hid, h1, sub_self, mul_zero]
      have h3 := (mul_eq_zero.mp h2).resolve_right hK1f2.ne'
      exact ⟨by linarith, hpos_of_le h1.symm.le⟩
    · rintro ⟨hsq, _⟩
      have h2 : 4 * lam * ((KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam - mu * f * (1 - f)) = 0 := by
        rw [← hid, ← hsq, sub_self, zero_mul]
      have h1 : (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam = mu * f * (1 - f) := by
        linarith [(mul_eq_zero.mp h2).resolve_left (by positivity : 4 * lam ≠ 0)]
      linear_combination (4 * Real.pi * D * R) * h1
  have hmin_le : minReleaseRate D R mu f KPlus ≤ Q / dt ↔
      (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2 ≤ (2 * lam - a * mu) ^ 2 ∧
        0 < 2 * lam - a * mu := by
    rw [minReleaseRate_apply, div_le_iff₀ hden, ← hlam_mul]
    constructor
    · intro hle
      have h1 : mu * f * (1 - f) ≤ (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam :=
        le_of_mul_le_mul_left (by linarith) h4piDR
      have h2 : 0 ≤ ((2 * lam - a * mu) ^ 2 - (a * Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) ^ 2) *
          (KPlus * (1 - f) ^ 2) := by rw [hid]; exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
      have h3 := nonneg_of_mul_nonneg_left h2 hK1f2
      exact ⟨by linarith, hpos_of_le h1⟩
    · rintro ⟨hsq, _⟩
      have h2 : 0 ≤ 4 * lam * ((KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam -
          mu * f * (1 - f)) := by
        rw [← hid]; exact mul_nonneg (sub_nonneg.mpr hsq) hK1f2.le
      have h1 : mu * f * (1 - f) ≤ (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) * lam := by
        linarith [nonneg_of_mul_nonneg_right h2 (by positivity : 0 < 4 * lam)]
      nlinarith
  exact ⟨hocc_eq, hocc_le, hmin_eq, hmin_le⟩

/-- Exact equivalence between achieving occupancy factor `f` under the coupled rejection rate
and releasing at rate `minReleaseRate D R mu f KPlus` (`\eqref{eq:Q_min}`). -/
theorem coupled_occupancyFactor_eq_iff_minReleaseRate {D R dt mu KPlus f Q : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hdt : 0 < dt) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) (hQ : 0 < Q) :
    occupancyFactor KPlus (enterRate Q D R dt) mu (rejectionRate (enterRate Q D R dt) mu) = f ↔
      Q / dt = minReleaseRate D R mu f KPlus := by
  obtain ⟨hocc, _, hmin, _⟩ := coupled_occupancy_quad_iff hD hR hdt hmu hK hf₀ hf₁ hQ
  rw [hocc, hmin]
  have hf_lt1 : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have hlhs_pos : 0 < (f / (KPlus * (1 - f))) *
      Real.sqrt (mu ^ 2 + 4 * (enterRate Q D R dt) ^ 2) :=
    mul_pos (div_pos hf₀ (mul_pos hK (by linarith))) (Real.sqrt_pos.mpr (by positivity))
  constructor
  · intro heq
    exact ⟨by rw [heq], by linarith⟩
  · rintro ⟨hsq, hrhs_pos⟩
    nlinarith

/-- Algebraic equivalence between the coupled steady-state occupancy threshold and the explicit
lower bound `minReleaseRate D R mu f KPlus ≤ Q / dt`. -/
theorem coupled_occupancyFactor_ge_iff_minReleaseRate {D R dt mu KPlus f Q : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hdt : 0 < dt) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) (hQ : 0 < Q) :
    f ≤ occupancyFactor KPlus (enterRate Q D R dt) mu (rejectionRate (enterRate Q D R dt) mu) ↔
      minReleaseRate D R mu f KPlus ≤ Q / dt := by
  obtain ⟨_, hocc, _, hmin⟩ := coupled_occupancy_quad_iff hD hR hdt hmu hK hf₀ hf₁ hQ
  rw [hocc, hmin]
  have hf_lt1 : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have hlhs_pos : 0 < (f / (KPlus * (1 - f))) *
      Real.sqrt (mu ^ 2 + 4 * (enterRate Q D R dt) ^ 2) :=
    mul_pos (div_pos hf₀ (mul_pos hK (by linarith))) (Real.sqrt_pos.mpr (by positivity))
  constructor
  · intro hle
    have hsq := mul_self_le_mul_self hlhs_pos.le hle
    rw [← sq, ← sq] at hsq
    exact ⟨hsq, lt_of_lt_of_le hlhs_pos hle⟩
  · rintro ⟨hsq, hrhs_pos⟩
    nlinarith

/-- Self-consistent rate-theory equation satisfied by `minReleaseRate` (`\eqref{eq:Q_min1}`). -/
theorem minReleaseRate_eq_rateTheory_form {D R mu KPlus f : ℝ}
    (hD : 0 < D) (hR : 0 < R) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    minReleaseRate D R mu f KPlus =
      4 * Real.pi * D * R * f *
          (mu + rejectionRate (minReleaseRate D R mu f KPlus / (4 * Real.pi * D * R)) mu) /
        (KPlus * (1 - f)) := by
  set Qmin := minReleaseRate D R mu f KPlus
  have hQmin : 0 < Qmin := minReleaseRate_pos hD hR hmu hK hf₀ hf₁
  have hf_lt_one : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4piDR : 0 < 4 * Real.pi * D * R := by positivity
  have henter : enterRate Qmin D R 1 = Qmin / (4 * Real.pi * D * R) := by
    rw [enterRate_apply]; ring
  have hocc : occupancyFactor KPlus (enterRate Qmin D R 1) mu
      (rejectionRate (enterRate Qmin D R 1) mu) = f := by
    rw [coupled_occupancyFactor_eq_iff_minReleaseRate hD hR zero_lt_one hmu hK hf₀ hf₁ hQmin]
    ring
  have hgam_nonneg : 0 ≤ rejectionRate (enterRate Qmin D R 1) mu := rejectionRate_nonneg hmu.le
  have henter_nonneg : 0 ≤ enterRate Qmin D R 1 := by rw [henter]; positivity
  have heff := (occupancyFactor_eq_iff_effectiveConcentration hK (by linarith)
    henter_nonneg hf_lt_one).mp hocc
  rw [henter, effectiveConcentration_apply, div_eq_iff h4piDR.ne'] at heff
  linear_combination heff

/-! ### Section IV.B: Occupancy Theory, Capacity Upper Bound, and Admissible Interval -/

/-- Equivalence between the reception-space molecule capacity bound `enterRate Q D R dt ≤ N_m`
and the occupancy-theory upper release bound `Q / Δt ≤ Q_max / Δt` (`\eqref{eq:Q_max}`). -/
theorem enterRate_le_capacity_iff_maxReleaseRate {Q D R : ℝ} (dt : ℝ) {Nm : ℕ}
    (hD : 0 < D) (hR : 0 < R) :
    enterRate Q D R dt ≤ (Nm : ℝ) ↔ Q / dt ≤ maxReleaseRate D R Nm := by
  rw [enterRate_apply, maxReleaseRate_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4piDR : 0 < 4 * Real.pi * D * R := by positivity
  have heq : Q / (4 * Real.pi * D * R * dt) = (Q / dt) / (4 * Real.pi * D * R) := by ring
  rw [heq, div_le_iff₀ h4piDR]
  ring_nf

/-- Equivalence between `IsAdmissibleReleaseRate` and simultaneous satisfaction of the
steady-state receptor occupancy target and finite reception capacity (`\eqref{eq:bound}`). -/
theorem isAdmissibleReleaseRate_iff_physical {D R dt mu KPlus f Q : ℝ} {Nm : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hdt : 0 < dt) (hmu : 0 < mu) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) (hQ : 0 < Q) :
    IsAdmissibleReleaseRate D R mu f KPlus Nm (Q / dt) ↔
      (f ≤ occupancyFactor KPlus (enterRate Q D R dt) mu (rejectionRate (enterRate Q D R dt) mu) ∧
        enterRate Q D R dt ≤ (Nm : ℝ)) := by
  rw [isAdmissibleReleaseRate_iff,
    coupled_occupancyFactor_ge_iff_minReleaseRate hD hR hdt hmu hK hf₀ hf₁ hQ,
    enterRate_le_capacity_iff_maxReleaseRate dt hD hR]

/-- Necessary and sufficient condition for the admissible drug release interval
`[Q_min / Δt, Q_max / Δt]` to be non-empty. -/
theorem admissibleReleaseInterval_nonempty_iff {D R mu KPlus f : ℝ} {Nm : ℕ}
    (hD : 0 < D) (hR : 0 < R) (hK : 0 < KPlus)
    (hf₀ : 0 < f) (hf₁ : f < KPlus / (KPlus + 1)) :
    minReleaseRate D R mu f KPlus ≤ maxReleaseRate D R Nm ↔
      mu * f * (1 - f) ≤ (Nm : ℝ) * (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) := by
  rw [minReleaseRate_apply, maxReleaseRate_apply]
  have hf_lt_one : f < 1 := lt_trans hf₁ ((div_lt_one (by linarith)).mpr (by linarith))
  have hden : 0 < KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus :=
    (minReleaseRate_denom_pos_iff hK hf₀.le hf_lt_one.le).mpr hf₁
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4piDR : 0 < 4 * Real.pi * D * R := by positivity
  rw [div_le_iff₀ hden]
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by linarith) h4piDR
  · nlinarith

end Papers.arxiv_2112_12485
