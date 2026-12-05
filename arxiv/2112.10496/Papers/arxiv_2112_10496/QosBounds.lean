module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Koolivand, Mohammad Hossein
   Bahonar, Mohammad Sadegh Fazel, "Improving Energy Efficiency of Massive MIMO Relay Systems
   using Power Bisection Allocation for Cell-Edge Users", arXiv:2112.10496 (v1),
   https://arxiv.org/abs/2112.10496, DOI: https://doi.org/10.1109/IranianCEE.2019.8786368.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10496.SignalAndRates

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-User QoS Rate Constraints, Minimum Transmit Power Bounds, and Source Counterexamples

Formalization of per-user downlink Quality-of-Service (QoS) SINR thresholds, exact minimum
feasible relay and BS transmit power bounds `P_{r,min}(P_b)` and `P_{b,min}(P_r)`, feasibility
interval reductions, and genuine-carrier counterexamples in Sections IV.1–IV.2 of Mohammad
Koolivand, Mohammad Hossein Bahonar, and Mohammad Sadegh Fazel, *Improving Energy Efficiency of
Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users*
(`arXiv:2112.10496v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_10496.RelayChannel.sinrThreshold`, `maxSinrThreshold`,
  `userRate_ge_iff_sinr_ge`, `forall_userRate_ge_iff_maxSinrThreshold`: SINR thresholds.
- `Papers.arxiv_2112_10496.RelayChannel.relayMinPower`, `forall_userRate_ge_iff_relayMinPower`,
  `bsMinPower`, `forall_userRate_ge_iff_bsMinPower`, `qos_feasible_iff_relayMinPower`,
  `qos_feasible_iff_bsMinPower`: exact minimum transmit power bounds and interval feasibility.
- `Papers.arxiv_2112_10496.RelayChannel.paperRelayMinPowerRaw`, `paperBsMinPowerRaw`,
  `bsTraceConst_eq_eight_thirds`, `relayTraceConst_eq_five_thirds`,
  `paperRelayMinPowerRaw_violates_qos_of_params`, `paperBsMinPowerRaw_violates_qos_of_params`:
  trace evaluations and QoS-violation counterexamples to compiled formulas.

## Source correspondence & errata

Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`, lines 341–378,
, , ,
). Lines 354–357 omit `1 / W` and replace `σ_r^2` by `σ_u^2` in the
denominator of `P_{r,min}`; lines 376–378 retain `P_b`-dependent `M, α_r`, omit `1 / W`, and
introduce an undefined `α_u`, underestimating `P_{b,min}` and violating QoS.
-/

public section

namespace Papers.arxiv_2112_10496

open Complex Matrix
open scoped ComplexConjugate ComplexOrder Matrix

section SinrThresholds

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Non-emptiness of the user index finset `Finset.univ : Finset (Fin K)`. -/
theorem RelayChannel.usersUniv_nonempty (ch : RelayChannel K N_r N_b) :
    (Finset.univ : Finset (Fin K)).Nonempty := @Finset.univ_nonempty (Fin K) _ ⟨⟨0, ch.users_pos⟩⟩

/-- Per-user SINR threshold `2^(2 R_min / W) - 1` corresponding to target rate `R_min`. -/
noncomputable def RelayChannel.sinrThreshold (R_min : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * R_min / ch.bandwidth) - 1

theorem RelayChannel.sinrThreshold_def (R_min : ℝ) :
    ch.sinrThreshold R_min = (2 : ℝ) ^ (2 * R_min / ch.bandwidth) - 1 := by rfl

@[simp]
theorem RelayChannel.sinrThreshold_zero : ch.sinrThreshold 0 = 0 := by
  rw [RelayChannel.sinrThreshold_def, mul_zero, zero_div, Real.rpow_zero, sub_self]

/-- Non-negativity `0 ≤ ch.sinrThreshold R_min` for `0 ≤ R_min`. -/
theorem RelayChannel.sinrThreshold_nonneg {R_min : ℝ} (hR : 0 ≤ R_min) :
    0 ≤ ch.sinrThreshold R_min := by
  rw [RelayChannel.sinrThreshold_def, sub_nonneg]
  exact Real.one_le_rpow one_le_two (div_nonneg (mul_nonneg zero_le_two hR) ch.bandwidth_pos.le)

/-- Exact positivity criterion `0 < ch.sinrThreshold R_min ↔ 0 < R_min`. -/
theorem RelayChannel.sinrThreshold_pos_iff (R_min : ℝ) :
    0 < ch.sinrThreshold R_min ↔ 0 < R_min := by
  rw [RelayChannel.sinrThreshold_def, sub_pos, ← Real.rpow_zero (2 : ℝ),
    Real.rpow_lt_rpow_left_iff one_lt_two, div_pos_iff_of_pos_right ch.bandwidth_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict positivity `0 < ch.sinrThreshold R_min` for `0 < R_min`. -/
theorem RelayChannel.sinrThreshold_pos {R_min : ℝ} (hR : 0 < R_min) :
    0 < ch.sinrThreshold R_min := (ch.sinrThreshold_pos_iff R_min).mpr hR

/-- Monotonicity of `R_min ↦ ch.sinrThreshold R_min`. -/
theorem RelayChannel.sinrThreshold_mono : Monotone ch.sinrThreshold := fun _ _ hab ↦ by
  rw [RelayChannel.sinrThreshold_def, RelayChannel.sinrThreshold_def]
  exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two
    (div_le_div_of_nonneg_right (by linarith) ch.bandwidth_pos.le)) 1

/-- Equivalence between per-user rate target `R_min ≤ R_k(P_b, P_r)` and SINR threshold
`ch.sinrThreshold R_min ≤ γ_u(P_b, P_r)` for `P_b ≥ 0`, `P_r ≥ 0`. -/
theorem RelayChannel.userRate_ge_iff_sinr_ge {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r)
    (R_min : ℝ) : R_min ≤ ch.userRate P_b P_r ↔ ch.sinrThreshold R_min ≤ ch.userSinr P_b P_r := by
  have hW : 0 < ch.bandwidth / 2 := div_pos ch.bandwidth_pos two_pos
  have h1sinr : 0 < 1 + ch.userSinr P_b P_r := by linarith [ch.userSinr_nonneg hPb hPr]
  rw [RelayChannel.userRate_def, RelayChannel.sinrThreshold_def, mul_comm (ch.bandwidth / 2),
    ← div_le_iff₀ hW, show R_min / (ch.bandwidth / 2) = 2 * R_min / ch.bandwidth by ring,
    Real.le_logb_iff_rpow_le one_lt_two h1sinr, sub_le_iff_le_add, add_comm]

/-- Strict rate violation characterization `R_k(P_b, P_r) < R_min ↔ γ_u(P_b, P_r) < θ`. -/
theorem RelayChannel.userRate_lt_iff_sinr_lt {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r)
    (R_min : ℝ) : ch.userRate P_b P_r < R_min ↔ ch.userSinr P_b P_r < ch.sinrThreshold R_min := by
  rw [← not_le, ch.userRate_ge_iff_sinr_ge hPb hPr, not_le]

/-- Worst-case SINR threshold `max_{k=1,…,K} (2^(2 R_{min,k} / W) - 1)` across all `K` users. -/
noncomputable def RelayChannel.maxSinrThreshold {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
    (R_min : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' ch.usersUniv_nonempty fun k ↦ ch.sinrThreshold (R_min k)

theorem RelayChannel.maxSinrThreshold_def (R_min : Fin K → ℝ) : ch.maxSinrThreshold R_min =
    Finset.univ.sup' ch.usersUniv_nonempty fun k ↦ ch.sinrThreshold (R_min k) := by rfl

@[simp]
theorem RelayChannel.maxSinrThreshold_const (r : ℝ) :
    ch.maxSinrThreshold (fun _ ↦ r) = ch.sinrThreshold r := by
  rw [RelayChannel.maxSinrThreshold_def, Finset.sup'_const]

/-- Pointwise bound `ch.sinrThreshold (R_min k) ≤ ch.maxSinrThreshold R_min`. -/
theorem RelayChannel.sinrThreshold_le_maxSinrThreshold (R_min : Fin K → ℝ) (k : Fin K) :
    ch.sinrThreshold (R_min k) ≤ ch.maxSinrThreshold R_min := by
  rw [RelayChannel.maxSinrThreshold_def]
  exact Finset.le_sup' (fun i ↦ ch.sinrThreshold (R_min i)) (Finset.mem_univ k)

/-- Universal upper-bound property of `maxSinrThreshold`. -/
theorem RelayChannel.maxSinrThreshold_le_iff (R_min : Fin K → ℝ) (x : ℝ) :
    ch.maxSinrThreshold R_min ≤ x ↔ ∀ k, ch.sinrThreshold (R_min k) ≤ x := by
  rw [RelayChannel.maxSinrThreshold_def, Finset.sup'_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Non-negativity `0 ≤ ch.maxSinrThreshold R_min` when `∀ k, 0 ≤ R_min k`. -/
theorem RelayChannel.maxSinrThreshold_nonneg {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k) :
    0 ≤ ch.maxSinrThreshold R_min :=
  (ch.sinrThreshold_nonneg (hR ⟨0, ch.users_pos⟩)).trans
    (ch.sinrThreshold_le_maxSinrThreshold R_min _)

/-- Strict positivity criterion `0 < ch.maxSinrThreshold R_min ↔ ∃ k, 0 < R_min k`. -/
theorem RelayChannel.maxSinrThreshold_pos_iff (R_min : Fin K → ℝ) :
    0 < ch.maxSinrThreshold R_min ↔ ∃ k, 0 < R_min k := by
  rw [RelayChannel.maxSinrThreshold_def, Finset.lt_sup'_iff]
  simp only [Finset.mem_univ, true_and, ch.sinrThreshold_pos_iff]

/-- Simultaneous QoS rate satisfaction across all `K` users is equivalent to the common user SINR
dominating `ch.maxSinrThreshold R_min`. -/
theorem RelayChannel.forall_userRate_ge_iff_maxSinrThreshold {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 ≤ P_r) (R_min : Fin K → ℝ) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔ ch.maxSinrThreshold R_min ≤ ch.userSinr P_b P_r := by
  rw [ch.maxSinrThreshold_le_iff]
  exact forall_congr' fun k ↦ ch.userRate_ge_iff_sinr_ge hPb hPr (R_min k)

end SinrThresholds

section MinimumPowerBounds

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

private lemma rat_sinr_ge_iff_minPow {A B x y θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hθx : 0 < θ ∨ 0 ≤ θ ∧ 0 < x) :
    θ ≤ (x * y) / (B * x + A * y + A * B) ↔
      θ * A < x ∧ (θ * B * (x + A)) / (x - θ * A) ≤ y := by
  rw [le_div_iff₀ (by positivity),
    show (θ * (B * x + A * y + A * B) ≤ x * y) ↔ θ * B * (x + A) ≤ y * (x - θ * A) from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  refine ⟨fun h ↦ ?_, fun ⟨hpole, hmin⟩ ↦ (div_le_iff₀ (sub_pos.mpr hpole)).mp hmin⟩
  have hpos_pole : 0 < θ → θ * A < x := fun hθ ↦ by
    by_contra hle; push Not at hle
    linarith [show 0 < θ * B * (x + A) by positivity,
      mul_nonpos_of_nonneg_of_nonpos hy (show x - θ * A ≤ 0 by linarith)]
  have hpole : θ * A < x := by
    rcases hθx with hθ | ⟨hθ0, hx0⟩; · exact hpos_pole hθ
    rcases hθ0.eq_or_lt with rfl | hθ; · simpa using hx0
    exact hpos_pole hθ
  exact ⟨hpole, (div_le_iff₀ (sub_pos.mpr hpole)).mpr h⟩

private lemma strictAntiOn_minPow {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hθ : 0 < θ) :
    StrictAntiOn (fun x ↦ (θ * B * (x + A)) / (x - θ * A)) (Set.Ioi (θ * A)) :=
  fun x₁ (hx₁ : θ * A < x₁) x₂ (hx₂ : θ * A < x₂) hlt ↦ by
    dsimp only; rw [div_lt_div_iff₀ (sub_pos.mpr hx₂) (sub_pos.mpr hx₁)]
    linarith [show 0 < θ * B * A * (1 + θ) * (x₂ - x₁) by positivity,
      show θ * B * (x₁ + A) * (x₂ - θ * A) - θ * B * (x₂ + A) * (x₁ - θ * A) =
        θ * B * A * (1 + θ) * (x₂ - x₁) by ring]

/-- Exact minimum feasible relay transmit power `P_{r,min}(P_b)` required to satisfy all per-user
QoS rate targets `R_min` at fixed BS transmit power `P_b`. -/
noncomputable def RelayChannel.relayMinPower (P_b : ℝ) (R_min : Fin K → ℝ) : ℝ :=
  let θ := ch.maxSinrThreshold R_min
  let M := (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst
  (θ * M * ch.userNoiseVar) / (ch.bsPowerNorm P_b ^ 2 - θ * ch.relayNoiseVar)

theorem RelayChannel.relayMinPower_def (P_b : ℝ) (R_min : Fin K → ℝ) :
    ch.relayMinPower P_b R_min = ((ch.maxSinrThreshold R_min *
      ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst)) * ch.userNoiseVar) /
      (ch.bsPowerNorm P_b ^ 2 - ch.maxSinrThreshold R_min * ch.relayNoiseVar) := by rfl

@[simp]
theorem RelayChannel.relayMinPower_zero_right (P_b : ℝ) :
    ch.relayMinPower P_b (fun _ ↦ 0) = 0 := by
  rw [RelayChannel.relayMinPower_def, ch.maxSinrThreshold_const, ch.sinrThreshold_zero]; simp

/-- Rational closed form of `relayMinPower` in `P_b ≥ 0`:
`P_{r,min}(P_b) = (θ c_r σ_u^2 (P_b + c_b σ_r^2)) / (P_b - θ c_b σ_r^2)`. -/
theorem RelayChannel.relayMinPower_eq_rational {P_b : ℝ} (hPb : 0 ≤ P_b) (R_min : Fin K → ℝ) :
    ch.relayMinPower P_b R_min = (ch.maxSinrThreshold R_min * ch.relayTraceConst *
      ch.userNoiseVar * (P_b + ch.bsTraceConst * ch.relayNoiseVar)) /
      (P_b - ch.maxSinrThreshold R_min * ch.bsTraceConst * ch.relayNoiseVar) := by
  rw [RelayChannel.relayMinPower_def, ch.bsPowerNorm_sq hPb]
  have hcb : ch.bsTraceConst ≠ 0 := ch.bsTraceConst_pos.ne'
  by_cases hden : P_b - ch.maxSinrThreshold R_min * ch.bsTraceConst * ch.relayNoiseVar = 0
  · have hden' : P_b / ch.bsTraceConst - ch.maxSinrThreshold R_min * ch.relayNoiseVar = 0 := by
      rw [div_sub' hcb, div_eq_zero_iff]; exact Or.inl (by linear_combination hden)
    rw [hden, hden', div_zero, div_zero]
  · have hden' : P_b / ch.bsTraceConst - ch.maxSinrThreshold R_min * ch.relayNoiseVar ≠ 0 := by
      rw [div_sub' hcb, div_ne_zero_iff]; exact ⟨fun h ↦ hden (by linear_combination h), hcb⟩
    field_simp [hcb, hden, hden']

/-- Equivalence of BS pole conditions `θ σ_r^2 < α_b(P_b)^2 ↔ θ c_b σ_r^2 < P_b` for `P_b ≥ 0`. -/
theorem RelayChannel.bsPole_iff {P_b : ℝ} (hPb : 0 ≤ P_b) (R_min : Fin K → ℝ) :
    ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2 ↔
      ch.maxSinrThreshold R_min * ch.bsTraceConst * ch.relayNoiseVar < P_b := by
  rw [ch.bsPowerNorm_sq hPb, lt_div_iff₀ ch.bsTraceConst_pos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-negativity `0 ≤ P_{r,min}(P_b)` above the BS power pole when `∀ k, 0 ≤ R_min k`. -/
theorem RelayChannel.relayMinPower_nonneg {P_b : ℝ} {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k)
    (hpole : ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2) :
    0 ≤ ch.relayMinPower P_b R_min := by
  rw [RelayChannel.relayMinPower_def]; have := ch.maxSinrThreshold_nonneg hR
  have := ch.relayTraceConst_pos; have := ch.relayNoiseVar_pos
  have := ch.userNoiseVar_pos; have := sub_pos.mpr hpole; positivity

/-- Strict positivity `0 < P_{r,min}(P_b)` above the BS power pole when `0 < maxSinrThreshold`. -/
theorem RelayChannel.relayMinPower_pos {P_b : ℝ} {R_min : Fin K → ℝ}
    (hθ : 0 < ch.maxSinrThreshold R_min)
    (hpole : ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2) :
    0 < ch.relayMinPower P_b R_min := by
  rw [RelayChannel.relayMinPower_def]; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos; have := sub_pos.mpr hpole; positivity

/-- Strict decrease of `P_b ↦ P_{r,min}(P_b)` above the BS power pole when `0 < θ`. -/
theorem RelayChannel.relayMinPower_anti_bs {R_min : Fin K → ℝ}
    (hθ : 0 < ch.maxSinrThreshold R_min) :
    StrictAntiOn (fun P_b ↦ ch.relayMinPower P_b R_min)
      (Set.Ioi (ch.maxSinrThreshold R_min * ch.bsTraceConst * ch.relayNoiseVar)) := by
  have hA := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  have hB := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  rw [mul_assoc]; refine (strictAntiOn_minPow hA hB hθ).congr fun P_b (hPb : _ < P_b) ↦ ?_
  rw [ch.relayMinPower_eq_rational ((mul_pos hθ hA).le.trans hPb.le)]; ring

private lemma forall_userRate_ge_iff_relayMinPower_aux {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 ≤ P_r) {R_min : Fin K → ℝ}
    (hθx : 0 < ch.maxSinrThreshold R_min ∨ 0 ≤ ch.maxSinrThreshold R_min ∧ 0 < P_b) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2 ∧
        ch.relayMinPower P_b R_min ≤ P_r := by
  let A := ch.bsTraceConst * ch.relayNoiseVar; let B := ch.relayTraceConst * ch.userNoiseVar
  rw [ch.forall_userRate_ge_iff_maxSinrThreshold hPb hPr, ch.userSinr_eq_rational hPb hPr,
    show ch.relayTraceConst * ch.userNoiseVar * P_b + ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar =
      B * P_b + A * P_r + A * B by dsimp [A, B]; ring,
    rat_sinr_ge_iff_minPow (mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos)
      (mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos) hPb hPr hθx,
    ch.bsPole_iff hPb, ch.relayMinPower_eq_rational hPb]
  simp only [mul_assoc]

/-- Exact QoS relay-power characterization for positive SINR threshold (`0 < maxSinrThreshold`):
all users achieve `R_{min,k} ≤ R_k(P_b, P_r)` if and only if `P_b` exceeds the BS pole and
`P_{r,min}(P_b) ≤ P_r`. -/
theorem RelayChannel.forall_userRate_ge_iff_relayMinPower {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 ≤ P_r) {R_min : Fin K → ℝ} (hθ : 0 < ch.maxSinrThreshold R_min) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2 ∧
        ch.relayMinPower P_b R_min ≤ P_r :=
  forall_userRate_ge_iff_relayMinPower_aux ch hPb hPr (Or.inl hθ)

/-- QoS relay-power characterization for strictly positive BS power `0 < P_b` and arbitrary
non-negative rate targets `∀ k, 0 ≤ R_min k` (including the zero-threshold boundary `θ = 0`). -/
theorem RelayChannel.forall_userRate_ge_iff_relayMinPower_of_pos {P_b P_r : ℝ} (hPb : 0 < P_b)
    (hPr : 0 ≤ P_r) {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2 ∧
        ch.relayMinPower P_b R_min ≤ P_r :=
  forall_userRate_ge_iff_relayMinPower_aux ch hPb.le hPr
    (Or.inr ⟨ch.maxSinrThreshold_nonneg hR, hPb⟩)

/-- Verbatim compiled-source minimum relay power formula `max_k ((2^(2 R_{min,k}) - 1) M σ_u^2) /
(α_b^2 - (2^(2 R_{min,k}) - 1) σ_u^2)`, retaining `σ_u^2` in place of `σ_r^2` in the
denominator and omitting `1 / W` in the exponent. -/
noncomputable def RelayChannel.paperRelayMinPowerRaw {K N_r N_b : ℕ}
    (ch : RelayChannel K N_r N_b) (P_b : ℝ) (R_min : Fin K → ℝ) : ℝ :=
  let M := (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst
  Finset.univ.sup' ch.usersUniv_nonempty fun k ↦
    (((2 : ℝ) ^ (2 * R_min k) - 1) * M * ch.userNoiseVar) /
      (ch.bsPowerNorm P_b ^ 2 - ((2 : ℝ) ^ (2 * R_min k) - 1) * ch.userNoiseVar)

theorem RelayChannel.paperRelayMinPowerRaw_def (P_b : ℝ) (R_min : Fin K → ℝ) :
    ch.paperRelayMinPowerRaw P_b R_min = Finset.univ.sup' ch.usersUniv_nonempty fun k ↦
      (((2 : ℝ) ^ (2 * R_min k) - 1) *
        ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst) * ch.userNoiseVar) /
        (ch.bsPowerNorm P_b ^ 2 - ((2 : ℝ) ^ (2 * R_min k) - 1) * ch.userNoiseVar) := by rfl

/-- Exact minimum feasible BS transmit power `P_{b,min}(P_r)` required to satisfy all per-user QoS
rate targets `R_min` at fixed relay transmit power `P_r`. -/
noncomputable def RelayChannel.bsMinPower (P_r : ℝ) (R_min : Fin K → ℝ) : ℝ :=
  let θ := ch.maxSinrThreshold R_min
  (θ * ch.bsTraceConst * ch.relayNoiseVar * (P_r + ch.relayTraceConst * ch.userNoiseVar)) /
    (P_r - θ * ch.relayTraceConst * ch.userNoiseVar)

theorem RelayChannel.bsMinPower_def (P_r : ℝ) (R_min : Fin K → ℝ) : ch.bsMinPower P_r R_min =
    (ch.maxSinrThreshold R_min * ch.bsTraceConst * ch.relayNoiseVar *
      (P_r + ch.relayTraceConst * ch.userNoiseVar)) /
      (P_r - ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar) := by rfl

@[simp]
theorem RelayChannel.bsMinPower_zero_right (P_r : ℝ) :
    ch.bsMinPower P_r (fun _ ↦ 0) = 0 := by
  rw [RelayChannel.bsMinPower_def, ch.maxSinrThreshold_const, ch.sinrThreshold_zero]; simp

/-- Non-negativity `0 ≤ P_{b,min}(P_r)` above the relay power pole when `∀ k, 0 ≤ R_min k`. -/
theorem RelayChannel.bsMinPower_nonneg {P_r : ℝ} {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k)
    (hpole : ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r) :
    0 ≤ ch.bsMinPower P_r R_min := by
  rw [RelayChannel.bsMinPower_def]; have hθ := ch.maxSinrThreshold_nonneg hR
  have := ch.bsTraceConst_pos; have hB := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have := ch.relayNoiseVar_pos; have := ch.relayTraceConst_pos; have := ch.userNoiseVar_pos
  have : 0 ≤ P_r := (mul_nonneg hθ hB.le).trans (by linarith)
  have := sub_pos.mpr hpole; positivity

/-- Strict positivity `0 < P_{b,min}(P_r)` above the relay power pole when `0 < θ`. -/
theorem RelayChannel.bsMinPower_pos {P_r : ℝ} {R_min : Fin K → ℝ}
    (hθ : 0 < ch.maxSinrThreshold R_min)
    (hpole : ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r) :
    0 < ch.bsMinPower P_r R_min := by
  rw [RelayChannel.bsMinPower_def]
  have := ch.bsTraceConst_pos; have hB := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have := ch.relayNoiseVar_pos; have := ch.relayTraceConst_pos; have := ch.userNoiseVar_pos
  have : 0 < P_r := (mul_pos hθ hB).trans (by linarith)
  have := sub_pos.mpr hpole; positivity

/-- Strict decrease of `P_r ↦ P_{b,min}(P_r)` above the relay power pole when `0 < θ`. -/
theorem RelayChannel.bsMinPower_anti_relay {R_min : Fin K → ℝ}
    (hθ : 0 < ch.maxSinrThreshold R_min) :
    StrictAntiOn (fun P_r ↦ ch.bsMinPower P_r R_min)
      (Set.Ioi (ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar)) := by
  have hA := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have hB := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  rw [mul_assoc]; refine (strictAntiOn_minPow hA hB hθ).congr fun P_r _ ↦ ?_
  rw [RelayChannel.bsMinPower_def]; ring

private lemma forall_userRate_ge_iff_bsMinPower_aux {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 ≤ P_r) {R_min : Fin K → ℝ}
    (hθx : 0 < ch.maxSinrThreshold R_min ∨ 0 ≤ ch.maxSinrThreshold R_min ∧ 0 < P_r) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r ∧
        ch.bsMinPower P_r R_min ≤ P_b := by
  let A := ch.relayTraceConst * ch.userNoiseVar; let B := ch.bsTraceConst * ch.relayNoiseVar
  rw [ch.forall_userRate_ge_iff_maxSinrThreshold hPb hPr, ch.userSinr_eq_rational hPb hPr,
    show (P_b * P_r) / (ch.relayTraceConst * ch.userNoiseVar * P_b +
      ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar) =
      (P_r * P_b) / (B * P_r + A * P_b + A * B) by dsimp [A, B]; ring,
    rat_sinr_ge_iff_minPow (mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos)
      (mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos) hPr hPb hθx,
    RelayChannel.bsMinPower_def]
  simp only [mul_assoc]

/-- Exact QoS BS-power characterization for positive SINR threshold (`0 < maxSinrThreshold`):
all users achieve `R_{min,k} ≤ R_k(P_b, P_r)` if and only if `P_r` exceeds the relay pole and
`P_{b,min}(P_r) ≤ P_b`. -/
theorem RelayChannel.forall_userRate_ge_iff_bsMinPower {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 ≤ P_r) {R_min : Fin K → ℝ} (hθ : 0 < ch.maxSinrThreshold R_min) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r ∧
        ch.bsMinPower P_r R_min ≤ P_b :=
  forall_userRate_ge_iff_bsMinPower_aux ch hPb hPr (Or.inl hθ)

/-- QoS BS-power characterization for strictly positive relay power `0 < P_r` and arbitrary
non-negative rate targets `∀ k, 0 ≤ R_min k` (including the zero-threshold boundary `θ = 0`). -/
theorem RelayChannel.forall_userRate_ge_iff_bsMinPower_of_pos {P_b P_r : ℝ} (hPb : 0 ≤ P_b)
    (hPr : 0 < P_r) {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k) :
    (∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r ∧
        ch.bsMinPower P_r R_min ≤ P_b :=
  forall_userRate_ge_iff_bsMinPower_aux ch hPb hPr.le
    (Or.inr ⟨ch.maxSinrThreshold_nonneg hR, hPr⟩)

/-- Verbatim compiled-source minimum BS power formula `max_k ((2^(2 R_{min,k}) - 1) M
(α_r^2 + σ_r^2 + α_u^2)) / α_r^2`, parameterized by the undefined symbol `α_u` and the implicit
`P_b` dependence of `M` and `α_r`. -/
noncomputable def RelayChannel.paperBsMinPowerRaw {K N_r N_b : ℕ}
    (ch : RelayChannel K N_r N_b) (P_b P_r : ℝ) (R_min : Fin K → ℝ) (α_u : ℝ) : ℝ :=
  let M := (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst
  let α_r := ch.relayPowerNorm P_b P_r
  Finset.univ.sup' ch.usersUniv_nonempty fun k ↦
    (((2 : ℝ) ^ (2 * R_min k) - 1) * M * (α_r ^ 2 + ch.relayNoiseVar + α_u ^ 2)) / (α_r ^ 2)

theorem RelayChannel.paperBsMinPowerRaw_def (P_b P_r : ℝ) (R_min : Fin K → ℝ) (α_u : ℝ) :
    ch.paperBsMinPowerRaw P_b P_r R_min α_u = Finset.univ.sup' ch.usersUniv_nonempty fun k ↦
      (((2 : ℝ) ^ (2 * R_min k) - 1) *
        ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst) *
        (ch.relayPowerNorm P_b P_r ^ 2 + ch.relayNoiseVar + α_u ^ 2)) /
        (ch.relayPowerNorm P_b P_r ^ 2) := by rfl

end MinimumPowerBounds

section FeasibilityIntervals

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Bounded-budget relay QoS feasibility equivalence (`0 < maxSinrThreshold`): a feasible relay
power `P_r ∈ [0, P_{r,max}]` exists if and only if `P_b` exceeds the BS pole and
`P_{r,min}(P_b) ≤ P_{r,max}`. -/
theorem RelayChannel.qos_feasible_iff_relayMinPower {P_b : ℝ} (hPb : 0 ≤ P_b) (P_r_max : ℝ)
    {R_min : Fin K → ℝ} (hθ : 0 < ch.maxSinrThreshold R_min) :
    (∃ P_r ∈ Set.Icc 0 P_r_max, ∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2 ∧
        ch.relayMinPower P_b R_min ≤ P_r_max := by
  refine ⟨fun ⟨P_r, ⟨hPr0, hPrmax⟩, hqos⟩ ↦ ?_, fun ⟨hpole, hle⟩ ↦ ?_⟩
  · obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_relayMinPower hPb hPr0 hθ).mp hqos
    exact ⟨hpole, hmin.trans hPrmax⟩
  · have hpos := ch.relayMinPower_pos hθ hpole
    exact ⟨ch.relayMinPower P_b R_min, ⟨hpos.le, hle⟩,
      (ch.forall_userRate_ge_iff_relayMinPower hPb hpos.le hθ).mpr ⟨hpole, le_rfl⟩⟩

/-- Bounded-budget BS QoS feasibility equivalence (`0 < maxSinrThreshold`): a feasible BS power
`P_b ∈ [0, P_{b,max}]` exists if and only if `P_r` exceeds the relay pole and
`P_{b,min}(P_r) ≤ P_{b,max}`. -/
theorem RelayChannel.qos_feasible_iff_bsMinPower {P_r : ℝ} (hPr : 0 ≤ P_r) (P_b_max : ℝ)
    {R_min : Fin K → ℝ} (hθ : 0 < ch.maxSinrThreshold R_min) :
    (∃ P_b ∈ Set.Icc 0 P_b_max, ∀ k, R_min k ≤ ch.userRate P_b P_r) ↔
      ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r ∧
        ch.bsMinPower P_r R_min ≤ P_b_max := by
  refine ⟨fun ⟨P_b, ⟨hPb0, hPbmax⟩, hqos⟩ ↦ ?_, fun ⟨hpole, hle⟩ ↦ ?_⟩
  · obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_bsMinPower hPb0 hPr hθ).mp hqos
    exact ⟨hpole, hmin.trans hPbmax⟩
  · have hpos := ch.bsMinPower_pos hθ hpole
    exact ⟨ch.bsMinPower P_r R_min, ⟨hpos.le, hle⟩,
      (ch.forall_userRate_ge_iff_bsMinPower hpos.le hPr hθ).mpr ⟨hpole, le_rfl⟩⟩

/-- Exact interval reduction of the relay subproblem feasible set above the BS pole:
`{P_r ∈ [0, P_{r,max}] | ∀ k, R_{min,k} ≤ R_k(P_b, P_r)} = [P_{r,min}(P_b), P_{r,max}]`. -/
theorem RelayChannel.qos_relaySet_eq_Icc {P_b : ℝ} (hPb : 0 < P_b) (P_r_max : ℝ)
    {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k)
    (hpole : ch.maxSinrThreshold R_min * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2) :
    {P_r ∈ Set.Icc 0 P_r_max | ∀ k, R_min k ≤ ch.userRate P_b P_r} =
      Set.Icc (ch.relayMinPower P_b R_min) P_r_max := by
  ext P_r; simp only [Set.mem_Icc]
  refine ⟨fun ⟨⟨hPr0, hPrmax⟩, hqos⟩ ↦
      ⟨((ch.forall_userRate_ge_iff_relayMinPower_of_pos hPb hPr0 hR).mp hqos).2, hPrmax⟩,
    fun ⟨hmin, hPrmax⟩ ↦ ?_⟩
  have hPr0 := (ch.relayMinPower_nonneg hR hpole).trans hmin
  exact ⟨⟨hPr0, hPrmax⟩,
    (ch.forall_userRate_ge_iff_relayMinPower_of_pos hPb hPr0 hR).mpr ⟨hpole, hmin⟩⟩

/-- Exact interval reduction of the BS subproblem feasible set above the relay pole:
`{P_b ∈ [0, P_{b,max}] | ∀ k, R_{min,k} ≤ R_k(P_b, P_r)} = [P_{b,min}(P_r), P_{b,max}]`. -/
theorem RelayChannel.qos_bsSet_eq_Icc {P_r : ℝ} (hPr : 0 < P_r) (P_b_max : ℝ)
    {R_min : Fin K → ℝ} (hR : ∀ k, 0 ≤ R_min k)
    (hpole : ch.maxSinrThreshold R_min * ch.relayTraceConst * ch.userNoiseVar < P_r) :
    {P_b ∈ Set.Icc 0 P_b_max | ∀ k, R_min k ≤ ch.userRate P_b P_r} =
      Set.Icc (ch.bsMinPower P_r R_min) P_b_max := by
  ext P_b; simp only [Set.mem_Icc]
  refine ⟨fun ⟨⟨hPb0, hPbmax⟩, hqos⟩ ↦
      ⟨((ch.forall_userRate_ge_iff_bsMinPower_of_pos hPb0 hPr hR).mp hqos).2, hPbmax⟩,
    fun ⟨hmin, hPbmax⟩ ↦ ?_⟩
  have hPb0 := (ch.bsMinPower_nonneg hR hpole).trans hmin
  exact ⟨⟨hPb0, hPbmax⟩,
    (ch.forall_userRate_ge_iff_bsMinPower_of_pos hPb0 hPr hR).mpr ⟨hpole, hmin⟩⟩

end FeasibilityIntervals

section SampleChannelAndErrata

/-- Exact BS zero-forcing trace constant `c_b = 8 / 3` on any `K = 2, N_r = 3, N_b = 6` channel
with the BS-to-relay fading parameters of `sampleRelayChannel`. -/
theorem bsTraceConst_eq_eight_thirds (ch : RelayChannel 2 3 6) (hg : ch.bsRelayGain = 1 / 4)
    (hG : ch.bsRelaySmall = Matrix.of fun (i : Fin 3) (j : Fin 6) ↦
      if (i : ℕ) = j then (1 + Complex.I) else if (i : ℕ) + 3 = j then 1 else 0) :
    ch.bsTraceConst = 8 / 3 := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgram : ch.bsChannel * ch.bsChannelᴴ = (3 / 4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i₁ i₂; apply Complex.ext <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [RelayChannel.bsChannel_apply, hg, hG, hsqrt4, Matrix.mul_apply, Fin.sum_univ_six] <;>
      norm_num
  have hinv : (ch.bsChannel * ch.bsChannelᴴ)⁻¹ =
      (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := Matrix.inv_eq_right_inv (by
    rw [hgram, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
  have hpinv : ch.bsChannel.pinv = (4 / 3 : ℂ) • ch.bsChannelᴴ := by
    rw [Matrix.pinv_eq_of_vecMul_injective ch.bsChannel_vecMul_injective, hinv,
      Matrix.mul_smul, Matrix.mul_one]
  set J := truncCols 3 2 ch.users_le_relay
  have htrunc : ch.bsTruncPinvᴴ * ch.bsTruncPinv =
      (4 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [RelayChannel.bsTruncPinv_def, hpinv, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show star (4 / 3 : ℂ) = 4 / 3 by apply Complex.ext <;> simp,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show Jᴴ * ch.bsChannel * (ch.bsChannelᴴ * J) =
        Jᴴ * (ch.bsChannel * ch.bsChannelᴴ) * J by simp only [Matrix.mul_assoc],
      hgram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      truncCols_conjTranspose_mul_self]
    norm_num
  rw [RelayChannel.bsTraceConst_def, Matrix.trace_mul_comm, htrunc]
  simp [Matrix.trace, Matrix.diag]; norm_num

/-- Exact relay zero-forcing trace constant `c_r = 5 / 3` on any `K = 2, N_r = 3, N_b = 6` channel
with the relay-to-user fading parameters of `sampleRelayChannel`. -/
theorem relayTraceConst_eq_five_thirds (ch : RelayChannel 2 3 6)
    (hd : ch.relayUserGain = fun k ↦ if k = 0 then 1 else 1 / 4)
    (hG : ch.relayUserSmall = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if (i : ℕ) = j then (1 + Complex.I) else if (j : ℕ) = 2 then (1 - Complex.I) else 0) :
    ch.relayTraceConst = 5 / 3 := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 4 else 1
  let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 / 3 : ℂ) else if i = 1 ∧ j = 1 then (4 / 3 : ℂ) else (-1 / 3 : ℂ)
  have hgram : ch.relayUserChannel * ch.relayUserChannelᴴ = S := by
    ext i₁ i₂; apply Complex.ext <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [S, RelayChannel.relayUserChannel_apply, hd, hG, hsqrt4, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num
  have hST : S * T = 1 := by
    ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;>
      simp [S, T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [RelayChannel.relayTraceConst_def, hgram, Matrix.inv_eq_right_inv hST]
  simp [T, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

/-- Counterexample to the compiled-source minimum relay power expression: at `P_b = 1` and unit
rate target `R_min = 1`, `paperRelayMinPowerRaw = 19 / 36 < 19 / 12 = relayMinPower`, violating
the per-user QoS constraint `1 ≤ userRate`. -/
theorem paperRelayMinPowerRaw_violates_qos_of_params (ch : RelayChannel 2 3 6)
    (hcb : ch.bsTraceConst = 8 / 3) (hcr : ch.relayTraceConst = 5 / 3)
    (hsr : ch.relayNoiseVar = 1 / 10) (hsu : ch.userNoiseVar = 1 / 20) (hW : ch.bandwidth = 1) :
    ch.paperRelayMinPowerRaw 1 (fun _ ↦ 1) = 19 / 36 ∧ (0 : ℝ) ≤ 19 / 36 ∧
      ch.relayMinPower 1 (fun _ ↦ 1) = 19 / 12 ∧
      ch.userRate 1 (ch.paperRelayMinPowerRaw 1 (fun _ ↦ 1)) < 1 := by
  have hpow2 : (2 : ℝ) ^ (2 * (1 : ℝ)) - 1 = 3 := by norm_num
  have hθ : ch.maxSinrThreshold (fun _ ↦ 1) = 3 := by
    rw [ch.maxSinrThreshold_const, RelayChannel.sinrThreshold_def, hW]; norm_num
  have hraw : ch.paperRelayMinPowerRaw 1 (fun _ ↦ 1) = 19 / 36 := by
    rw [RelayChannel.paperRelayMinPowerRaw_def, Finset.sup'_const,
      ch.bsPowerNorm_sq (by norm_num), hcb, hcr, hsr, hsu, hpow2]; norm_num
  have hmin : ch.relayMinPower 1 (fun _ ↦ 1) = 19 / 12 := by
    rw [ch.relayMinPower_eq_rational (by norm_num), hθ, hcb, hcr, hsr, hsu]; norm_num
  refine ⟨hraw, by norm_num, hmin, ?_⟩
  rw [hraw, ch.userRate_lt_iff_sinr_lt (by norm_num) (by norm_num),
    RelayChannel.sinrThreshold_def, hW, ch.userSinr_eq_rational (by norm_num) (by norm_num),
    hcb, hcr, hsr, hsu]; norm_num

/-- Counterexample to the compiled-source minimum BS power expression: at `P_b = 1`,
`P_r = 3 / 10`, and `R_min = 1`, for both `α_u = 0` and `α_u = √σ_u^2`, `paperBsMinPowerRaw` is
strictly positive yet strictly below `bsMinPower = 92 / 15`, violating `1 ≤ userRate`. -/
theorem paperBsMinPowerRaw_violates_qos_of_params (ch : RelayChannel 2 3 6)
    (hcb : ch.bsTraceConst = 8 / 3) (hcr : ch.relayTraceConst = 5 / 3)
    (hsr : ch.relayNoiseVar = 1 / 10) (hsu : ch.userNoiseVar = 1 / 20)
    (hW : ch.bandwidth = 1) {α_u : ℝ} (hα : α_u = 0 ∨ α_u = √ch.userNoiseVar) :
    0 < ch.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u ∧
      ch.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u < ch.bsMinPower (3 / 10) (fun _ ↦ 1) ∧
      ch.bsMinPower (3 / 10) (fun _ ↦ 1) = 92 / 15 ∧
      ch.userRate (ch.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u) (3 / 10) < 1 := by
  have hpow2 : (2 : ℝ) ^ (2 * (1 : ℝ)) - 1 = 3 := by norm_num
  have hθ : ch.maxSinrThreshold (fun _ ↦ 1) = 3 := by
    rw [ch.maxSinrThreshold_const, RelayChannel.sinrThreshold_def, hW]; norm_num
  have hmin : ch.bsMinPower (3 / 10) (fun _ ↦ 1) = 92 / 15 := by
    rw [RelayChannel.bsMinPower_def, hθ, hcb, hcr, hsr, hsu]; norm_num
  have hαsq : α_u ^ 2 = 0 ∨ α_u ^ 2 = 1 / 20 := by
    rcases hα with rfl | rfl; · exact Or.inl (by norm_num)
    exact Or.inr (by rw [Real.sq_sqrt ch.userNoiseVar_pos.le, hsu])
  have hbounds : 0 < ch.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u ∧
      ch.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u < 92 / 15 := by
    rw [RelayChannel.paperBsMinPowerRaw_def, Finset.sup'_const,
      ch.relayPowerNorm_sq 1 (by norm_num), ch.bsPowerNorm_sq (by norm_num), hcb, hcr, hsr, hpow2]
    rcases hαsq with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  refine ⟨hbounds.1, hmin ▸ hbounds.2, hmin, ?_⟩
  by_contra hge; push Not at hge
  have hθpos : 0 < ch.maxSinrThreshold (fun _ ↦ 1) := by linarith
  have hle := ((ch.forall_userRate_ge_iff_bsMinPower hbounds.1.le (by norm_num) hθpos).mp
    fun _ ↦ hge).2
  linarith [hbounds.2, hmin]

/-- Exact BS trace constant `c_b = 8 / 3` on `sampleRelayChannel`. -/
@[simp] theorem sampleRelayChannel_bsTraceConst : sampleRelayChannel.bsTraceConst = 8 / 3 :=
  bsTraceConst_eq_eight_thirds sampleRelayChannel sampleRelayChannel_bsRelayGain
    sampleRelayChannel_bsRelaySmall

/-- Exact relay trace constant `c_r = 5 / 3` on `sampleRelayChannel`. -/
@[simp] theorem sampleRelayChannel_relayTraceConst : sampleRelayChannel.relayTraceConst = 5 / 3 :=
  relayTraceConst_eq_five_thirds sampleRelayChannel sampleRelayChannel_relayUserGain
    sampleRelayChannel_relayUserSmall

/-- Erratum 3 concrete counterexample on `sampleRelayChannel` at `P_b = 1` and `R_min = 1`. -/
theorem paperRelayMinPowerRaw_violates_qos :
    sampleRelayChannel.paperRelayMinPowerRaw 1 (fun _ ↦ 1) = 19 / 36 ∧ (0 : ℝ) ≤ 19 / 36 ∧
      sampleRelayChannel.relayMinPower 1 (fun _ ↦ 1) = 19 / 12 ∧
      sampleRelayChannel.userRate 1 (sampleRelayChannel.paperRelayMinPowerRaw 1 (fun _ ↦ 1)) < 1 :=
  paperRelayMinPowerRaw_violates_qos_of_params sampleRelayChannel sampleRelayChannel_bsTraceConst
    sampleRelayChannel_relayTraceConst sampleRelayChannel_relayNoiseVar
    sampleRelayChannel_userNoiseVar sampleRelayChannel_bandwidth

/-- Erratum 4 concrete counterexample on `sampleRelayChannel` at `P_b = 1`, `P_r = 3 / 10`, and
`R_min = 1`, for both `α_u = 0` and `α_u = √σ_u^2`. -/
theorem paperBsMinPowerRaw_violates_qos {α_u : ℝ}
    (hα : α_u = 0 ∨ α_u = √sampleRelayChannel.userNoiseVar) :
    0 < sampleRelayChannel.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u ∧
      sampleRelayChannel.paperBsMinPowerRaw 1 (3 / 10) (fun _ ↦ 1) α_u <
        sampleRelayChannel.bsMinPower (3 / 10) (fun _ ↦ 1) ∧
      sampleRelayChannel.bsMinPower (3 / 10) (fun _ ↦ 1) = 92 / 15 ∧
      sampleRelayChannel.userRate (sampleRelayChannel.paperBsMinPowerRaw 1 (3 / 10)
        (fun _ ↦ 1) α_u) (3 / 10) < 1 :=
  paperBsMinPowerRaw_violates_qos_of_params sampleRelayChannel sampleRelayChannel_bsTraceConst
    sampleRelayChannel_relayTraceConst sampleRelayChannel_relayNoiseVar
    sampleRelayChannel_userNoiseVar sampleRelayChannel_bandwidth hα

end SampleChannelAndErrata

end Papers.arxiv_2112_10496
