module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2102_08170.GlobalExistence
public import Papers.arxiv_2102_08170.MatterPolynomials
public import Papers.arxiv_2102_08170.ShellBounds

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytropic Ansatz Scaling, Logarithmic Shell Factorizations, and Discrepancy Witnesses

Establishes the phase-space scaling invariance removing the angular-momentum cutoff `L₀` in favor
of a rescaled energy cutoff `E₀ / √L₀`, evaluates the asymptotic shell-thickness exponents `τ`,
derives the logarithmic shell-potential (`gammaExponent`) corollaries of the general polytropic
matter factorizations, and proves genuine-carrier counterexamples witnessing the five compiled-TeX
discrepancies recorded in `Papers/arxiv-2102.08170/README.md`, all under standard Lean axioms.

## Main declarations

- **Phase-space scaling & shell-width exponents**: `polytropicAnsatz_scale_L₀`,
  `vacuumPhotonEq_scale_L₀`, `rescaled_cutoff_polytropicAnsatz`, `shellWidthExponent_zero_half`,
  `shellWidthExponent_one_half`, `shellWidthExponent_zero_three_halves`.
- **Logarithmic shell-variable (`gammaExponent`) factorizations**:
  `energyDensity_polytropic_gamma_general`, `radialPressure_polytropic_gamma_general`,
  `energyDensity_polytropic_gamma_zero_k`, `radialPressure_polytropic_gamma_zero_k`.
- **Genuine-carrier discrepancy counterexamples**:
  `hawkingMass_unscaled_ne_on_shell`, `iterated_integral_massive_ne_energyDensity`,
  `iterated_integral_massive_ne_radialPressure`, `energyDensity_polytropic_one_half`,
  `no_pure_polynomial_factorization_k_one`, `rescaled_cutoff_exp_pos_shift_breaks_vanishing`,
  `fundamental_tov_boundary_R₀_sq_false`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2–5):
- Section 3, Remark 3.1 (lines 202–203): scaling removal of `L₀` via
  `\tilde{E}_0 = E_0 / \sqrt{L_0}`.
- Section 3, Lemma 3.3 (Eqs. (16)–(17), lines 292–301): `gammaExponent`
  representation of `ρ(r)` and `p(r)`.
- Section 5.2 (Eqs. (38)–(39), lines 749–758): shell-thickness
  exponents `τ = 0, 1/4, -1/4` for `(k, l) = (0, 1/2), (1, 1/2), (0, 3/2)`.

## Formalization notes

Provides compiling genuine-carrier counterexamples for all five discrepancies documented in
`Papers/arxiv-2102.08170/README.md`:
1. Section 2 (line 180): omitted `4π` factor in the radial Hawking mass integral.
2. Section 3 (Eqs. (14)–(15), lines 284–287): massive-dispersion radicand
   `√(s² - 1 - L / r²)` and upper `L`-limit `r² (s² - 1)`.
3. Section 3, Lemma 3.3 (Eqs. (16)–(17), lines 292–300): omitted `e^{-k γ}`
   prefactor and polynomial degree `l + 5/2 - k` for `k ≥ 1`.
4. Section 3, Remark 3.6 (line 330): uninverted asymptotic rescaling cutoff
   `Ẽ₀ = e^{μ(∞)}` rather than `e^{-μ(∞)}`.
5. Section 4 (Eq. (26), line 487): boundary term `-M₀ / R₀²` rather than
   `-M₀ / r²`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

/-! ### 1. Phase-Space Scaling Removal of `L₀` and Shell-Thickness Exponents -/

section PhaseSpaceScalingAndWidthExponents

/-- Phase-space scaling identity removing the angular-momentum threshold `L₀ > 0` by normalizing
`L` to `L / L₀` and rescaling energies by `√L₀`:
`Φ_{E₀, L₀}(E, L) = L₀^{k / 2 + l} Φ_{E₀ / √L₀, 1}(E / √L₀, L / L₀)`. -/
theorem polytropicAnsatz_scale_L₀ {L₀ : ℝ} (hL₀ : 0 < L₀) (E₀ k l E L : ℝ) :
    polytropicAnsatz E₀ L₀ k l E L =
      L₀ ^ (k / 2 + l) *
        polytropicAnsatz (E₀ / Real.sqrt L₀) 1 k l (E / Real.sqrt L₀) (L / L₀) := by
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hle_iff : E / Real.sqrt L₀ ≤ E₀ / Real.sqrt L₀ ↔ E ≤ E₀ :=
    div_le_div_iff_of_pos_right hsqrt
  rw [polytropicAnsatz_def, polytropicAnsatz_def]
  by_cases hE : E ≤ E₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hE h,
      ite_eq_left_iff.mpr fun h ↦ absurd (hle_iff.mpr hE) h]
    have hE_sub : E₀ - E = Real.sqrt L₀ * (E₀ / Real.sqrt L₀ - E / Real.sqrt L₀) := by
      field_simp [hsqrt.ne']
    have hE_nn : 0 ≤ E₀ / Real.sqrt L₀ - E / Real.sqrt L₀ :=
      sub_nonneg.mpr (hle_iff.mpr hE)
    have hsqrt_pow : (Real.sqrt L₀) ^ k = L₀ ^ (k / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀.le]
      congr 1
      ring
    have hL_sub : L - L₀ = L₀ * (L / L₀ - 1) := by field_simp [hL₀.ne']
    have hL_max : max (L - L₀) 0 = L₀ * max (L / L₀ - 1) 0 := by
      rw [hL_sub, mul_max_of_nonneg _ _ hL₀.le, mul_zero]
    rw [hE_sub, Real.mul_rpow hsqrt.le hE_nn, hsqrt_pow, hL_max,
      Real.mul_rpow hL₀.le (le_max_right _ _), Real.rpow_add hL₀]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hE,
      ite_eq_right_iff.mpr fun h ↦ absurd (hle_iff.mp h) hE, mul_zero]

/-- Equivalence of the Schwarzschild vacuum threshold equation under the scaling `L₀ ↦ 1`,
`E₀ ↦ E₀ / √L₀` for `L₀ > 0`. -/
theorem vacuumPhotonEq_scale_L₀ {L₀ : ℝ} (hL₀ : 0 < L₀) (M₀ E₀ r : ℝ) :
    vacuumPhotonEq M₀ L₀ E₀ r ↔ vacuumPhotonEq M₀ 1 (E₀ / Real.sqrt L₀) r := by
  rw [vacuumPhotonEq_iff, vacuumPhotonEq_iff, div_pow, Real.sq_sqrt hL₀.le]
  constructor
  · intro h
    rw [eq_div_iff hL₀.ne']
    linear_combination h
  · intro h
    have hmul := congrArg (· * L₀) h
    rw [div_mul_cancel₀ _ hL₀.ne'] at hmul
    linear_combination hmul

/-- Shifting the metric potential by a constant `μ_inf` (`μ̃ = μ - μ_inf`) while multiplying the
energy cutoff by `e^{-μ_inf}` scales the polytropic phase-space density by `e^{-k μ_inf}` (and is
strictly invariant when `k = 0`). -/
theorem rescaled_cutoff_polytropicAnsatz (E₀ L₀ k l μ_inf : ℝ) (μ : ℝ → ℝ) (r w L : ℝ) :
    polytropicAnsatz (Real.exp (-μ_inf) * E₀) L₀ k l
        (conservedEnergy (fun u ↦ μ u - μ_inf) r w L) L =
      Real.exp (-k * μ_inf) *
        polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L := by
  have hce : conservedEnergy (fun u ↦ μ u - μ_inf) r w L =
      Real.exp (-μ_inf) * conservedEnergy μ r w L := by
    rw [conservedEnergy_def, conservedEnergy_def, sub_eq_add_neg, Real.exp_add]
    ring
  have hexp_pos : 0 < Real.exp (-μ_inf) := Real.exp_pos _
  have hle_iff : Real.exp (-μ_inf) * conservedEnergy μ r w L ≤ Real.exp (-μ_inf) * E₀ ↔
      conservedEnergy μ r w L ≤ E₀ := mul_le_mul_iff_right₀ hexp_pos
  rw [hce, polytropicAnsatz_def, polytropicAnsatz_def]
  by_cases hE : conservedEnergy μ r w L ≤ E₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle_iff.mpr hE) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hE h, ← mul_sub,
      Real.mul_rpow hexp_pos.le (sub_nonneg.mpr hE), ← Real.exp_mul]
    ring_nf
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hle_iff.mp h) hE,
      ite_eq_right_iff.mpr fun h ↦ absurd h hE, mul_zero]

/-- For `(k, l) = (0, 1 / 2)`, the asymptotic shell-thickness exponent vanishes (`τ = 0`). -/
theorem shellWidthExponent_zero_half :
    shellWidthExponent 0 (1 / 2) = 0 := by
  rw [← shellWidthExponent_eq]
  norm_num

/-- For `(k, l) = (1, 1 / 2)`, the asymptotic shell-thickness exponent equals `1 / 4`. -/
theorem shellWidthExponent_one_half :
    shellWidthExponent 1 (1 / 2) = 1 / 4 := by
  rw [← shellWidthExponent_eq]
  norm_num

/-- For `(k, l) = (0, 3 / 2)`, the asymptotic shell-thickness exponent equals `-1 / 4`. -/
theorem shellWidthExponent_zero_three_halves :
    shellWidthExponent 0 (3 / 2) = -(1 / 4) := by
  rw [← shellWidthExponent_eq]
  norm_num

end PhaseSpaceScalingAndWidthExponents

/-! ### 2. Logarithmic Shell-Variable (`gammaExponent`) Polytropic Factorizations -/

section GammaExponentFactorizations

private theorem exp_neg_nat_mul_gamma {k : ℕ} {γ : ℝ} :
    1 / (Real.exp γ) ^ k = Real.exp (-(k : ℝ) * γ) := by
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, neg_mul]

/-- General `(k, j + 1 / 2)` polytropic energy density in terms of the logarithmic shell variable
`γ(r) = gammaExponent μ L₀ r` at unit energy cutoff `E₀ = 1`: `ρ(r) = 0` for `γ(r) < 0`, while for
`γ(r) ≥ 0` it carries the exponential factor `e^{-k γ(r)}`, `(e^{γ(r)} - 1)^{k + j + 2}`, and a
polynomial `P(e^{γ(r)}) > 0` of exact degree `j + 3`. -/
theorem energyDensity_polytropic_gamma_general (k j : ℕ) :
    ∃ (c : ℝ) (P : Polynomial ℝ), 0 < c ∧ P.natDegree = j + 3 ∧ (∀ t ≥ 1, 0 < P.eval t) ∧
      ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        energyDensity (fun s w L ↦
          polytropicAnsatz 1 L₀ k ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if gammaExponent μ L₀ r < 0 then 0
          else
            let γ := gammaExponent μ L₀ r
            c * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              Real.exp (-(k : ℝ) * γ) * (Real.exp γ - 1) ^ (k + j + 2) *
              P.eval (Real.exp γ) := by
  obtain ⟨c, P, hc, hdeg, hpos, heval⟩ := energyDensity_polytropic_general k j
  refine ⟨c, P, hc, hdeg, hpos, fun {L₀} hL₀ μ {r} hr ↦ ?_⟩
  rw [heval zero_lt_one hL₀ μ hr]
  set γ := gammaExponent μ L₀ r
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have ht_eq : r * 1 * Real.exp (-μ r) / Real.sqrt L₀ = Real.exp γ := by
    rw [mul_one, ← exp_gammaExponent hL₀ hr]
  split_ifs with hle hlt hlt
  · rfl
  · have hγ_np : γ ≤ 0 := Real.exp_le_one_iff.mp (ht_eq ▸ (div_le_one hsqrt).mpr hle)
    have hγ_zero : γ = 0 := le_antisymm hγ_np (not_lt.mp hlt)
    simp [hγ_zero]
  · exfalso
    have hgt : 1 < Real.exp γ := ht_eq ▸ (one_lt_div hsqrt).mpr (lt_of_not_ge hle)
    linarith [Real.exp_lt_one_iff.mpr hlt]
  · dsimp only
    rw [ht_eq, one_pow, mul_one, exp_neg_nat_mul_gamma]

/-- General `(k, j + 1 / 2)` polytropic radial pressure in terms of the logarithmic shell variable
`γ(r) = gammaExponent μ L₀ r` at unit energy cutoff `E₀ = 1`: `p(r) = 0` for `γ(r) < 0`, while for
`γ(r) ≥ 0` it carries the exponential factor `e^{-k γ(r)}`, `(e^{γ(r)} - 1)^{k + j + 3}`, and a
polynomial `P(e^{γ(r)}) > 0` of exact degree `j + 2`. -/
theorem radialPressure_polytropic_gamma_general (k j : ℕ) :
    ∃ (c : ℝ) (P : Polynomial ℝ), 0 < c ∧ P.natDegree = j + 2 ∧ (∀ t ≥ 1, 0 < P.eval t) ∧
      ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        radialPressure (fun s w L ↦
          polytropicAnsatz 1 L₀ k ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if gammaExponent μ L₀ r < 0 then 0
          else
            let γ := gammaExponent μ L₀ r
            c * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              Real.exp (-(k : ℝ) * γ) * (Real.exp γ - 1) ^ (k + j + 3) *
              P.eval (Real.exp γ) := by
  obtain ⟨c, P, hc, hdeg, hpos, heval⟩ := radialPressure_polytropic_general k j
  refine ⟨c, P, hc, hdeg, hpos, fun {L₀} hL₀ μ {r} hr ↦ ?_⟩
  rw [heval zero_lt_one hL₀ μ hr]
  set γ := gammaExponent μ L₀ r
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have ht_eq : r * 1 * Real.exp (-μ r) / Real.sqrt L₀ = Real.exp γ := by
    rw [mul_one, ← exp_gammaExponent hL₀ hr]
  split_ifs with hle hlt hlt
  · rfl
  · have hγ_np : γ ≤ 0 := Real.exp_le_one_iff.mp (ht_eq ▸ (div_le_one hsqrt).mpr hle)
    have hγ_zero : γ = 0 := le_antisymm hγ_np (not_lt.mp hlt)
    simp [hγ_zero]
  · exfalso
    have hgt : 1 < Real.exp γ := ht_eq ▸ (one_lt_div hsqrt).mpr (lt_of_not_ge hle)
    linarith [Real.exp_lt_one_iff.mpr hlt]
  · dsimp only
    rw [ht_eq, one_pow, mul_one, exp_neg_nat_mul_gamma]

/-- Pure polynomial `gammaExponent` factorization of `energyDensity` when `k = 0` and
`l = j + 1 / 2` (`E₀ = 1`): for `γ(r) ≥ 0`,
`ρ(r) = c r^{2 j + 1} (L₀ / r²)^{j + 5 / 2} (e^{γ(r)} - 1)^{j + 2} P(e^{γ(r)})` with
`P.natDegree = j + 3` and `P > 0` on `[1, ∞)`, while `ρ(r) = 0` for `γ(r) < 0`. -/
theorem energyDensity_polytropic_gamma_zero_k (j : ℕ) :
    ∃ (c : ℝ) (P : Polynomial ℝ), 0 < c ∧ P.natDegree = j + 3 ∧ (∀ t ≥ 1, 0 < P.eval t) ∧
      ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        energyDensity (fun s w L ↦
          polytropicAnsatz 1 L₀ 0 ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if gammaExponent μ L₀ r < 0 then 0
          else
            let γ := gammaExponent μ L₀ r
            c * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              (Real.exp γ - 1) ^ (j + 2) * P.eval (Real.exp γ) := by
  obtain ⟨c, P, hc, hdeg, hpos, heval⟩ := energyDensity_polytropic_gamma_general 0 j
  refine ⟨c, P, hc, hdeg, hpos, fun {L₀} hL₀ μ {r} hr ↦ ?_⟩
  simpa using heval hL₀ μ hr

/-- Pure polynomial `gammaExponent` factorization of `radialPressure` when `k = 0` and
`l = j + 1 / 2` (`E₀ = 1`): for `γ(r) ≥ 0`,
`p(r) = c r^{2 j + 1} (L₀ / r²)^{j + 5 / 2} (e^{γ(r)} - 1)^{j + 3} P(e^{γ(r)})` with
`P.natDegree = j + 2` and `P > 0` on `[1, ∞)`, while `p(r) = 0` for `γ(r) < 0`. -/
theorem radialPressure_polytropic_gamma_zero_k (j : ℕ) :
    ∃ (c : ℝ) (P : Polynomial ℝ), 0 < c ∧ P.natDegree = j + 2 ∧ (∀ t ≥ 1, 0 < P.eval t) ∧
      ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (μ : ℝ → ℝ) {r : ℝ}, 0 < r →
        radialPressure (fun s w L ↦
          polytropicAnsatz 1 L₀ 0 ((j : ℝ) + 1 / 2) (conservedEnergy μ s w L) L) r =
          if gammaExponent μ L₀ r < 0 then 0
          else
            let γ := gammaExponent μ L₀ r
            c * r ^ (2 * j + 1) * (L₀ / r ^ 2) ^ ((j : ℝ) + 5 / 2) *
              (Real.exp γ - 1) ^ (j + 3) * P.eval (Real.exp γ) := by
  obtain ⟨c, P, hc, hdeg, hpos, heval⟩ := radialPressure_polytropic_gamma_general 0 j
  refine ⟨c, P, hc, hdeg, hpos, fun {L₀} hL₀ μ {r} hr ↦ ?_⟩
  simpa using heval hL₀ μ hr

end GammaExponentFactorizations

/-! ### 3. Genuine-Carrier Discrepancy Counterexamples -/

section DiscrepancyWitnesses

private theorem isShellOdeSolOn_shellSol {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀) Rmax
      (shellMuSol M₀ L₀) (shellMassSol M₀ L₀) := by
  rw [isShellOdeSolOn_iff]
  refine ⟨(continuousOn_shellMuSol hM₀ hL₀).mono Icc_subset_Ici_self,
    (continuousOn_shellMassSol hM₀ hL₀).mono Icc_subset_Ici_self,
    shellMassSol_init M₀ L₀,
    exp_two_mul_shellMuSol_init hM₀ hL₀,
    fun r hr ↦ shellMassSol_compactness_lt hM₀ hL₀ r hr.1,
    fun r hr ↦ hasDerivAt_shellMassSol hM₀ hL₀ hr.1,
    fun r hr ↦ hasDerivAt_shellMuSol hM₀ hL₀ hr.1⟩

private theorem continuousOn_shellSol_rho {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    let R₀ := innerShellRadius M₀ L₀
    ContinuousOn (polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀)) (Icc R₀ Rmax) := by
  intro R₀
  have hL₀_pos : 0 < L₀ := lt_of_le_of_lt
    (by
      rw [criticalAngularMomentum_def]
      positivity) hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hμ : ContinuousOn (shellMuSol M₀ L₀) (Icc R₀ Rmax) :=
    (continuousOn_shellMuSol hM₀ hL₀).mono Icc_subset_Ici_self
  let τ : ℝ → ℝ := fun r ↦ r * 1 * Real.exp (-shellMuSol M₀ L₀ r) / Real.sqrt L₀
  have hτ : ContinuousOn τ (Icc R₀ Rmax) :=
    ((continuousOn_id.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hμ.neg)).div_const _
  have hτ_ne : ∀ r ∈ Icc R₀ Rmax, 60 * τ r ^ 5 ≠ 0 := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr.1
    have hτ_pos : 0 < τ r := div_pos (mul_pos (mul_pos hr_pos zero_lt_one) (Real.exp_pos _))
      (Real.sqrt_pos.mpr hL₀_pos)
    positivity
  have hmax : ContinuousOn (fun r ↦ (max (τ r - 1) 0) ^ 2) (Icc R₀ Rmax) :=
    ((hτ.sub continuousOn_const).sup continuousOn_const).pow 2
  have hrat : ContinuousOn
      (fun r ↦ 4 * (3 * τ r ^ 3 + 6 * τ r ^ 2 + 4 * τ r + 2) / (60 * τ r ^ 5))
      (Icc R₀ Rmax) :=
    ((by fun_prop : Continuous fun y : ℝ ↦
        4 * (3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2)).comp_continuousOn
      hτ).div (continuousOn_const.mul (hτ.pow 5)) hτ_ne
  let ρ_sep : ℝ → ℝ := fun r ↦ Real.pi ^ 2 * 1 ^ 5 * r * Real.exp (-5 * shellMuSol M₀ L₀ r) *
    ((max (τ r - 1) 0) ^ 2 *
      (4 * (3 * τ r ^ 3 + 6 * τ r ^ 2 + 4 * τ r + 2) / (60 * τ r ^ 5)))
  have hρ_sep : ContinuousOn ρ_sep (Icc R₀ Rmax) :=
    (((continuousOn_const.mul continuousOn_id).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hμ))).mul
      (hmax.mul hrat))
  refine hρ_sep.congr fun r hr ↦ ?_
  dsimp only [ρ_sep, τ]
  rw [polytropicRhoZeroHalf_eq_separable zero_lt_one hL₀_pos (shellMuSol M₀ L₀)
    (lt_of_lt_of_le hR₀_pos hr.1)]
  ring

/-- **Discrepancy 1 witness (missing `4π` in the Hawking mass integral)**: on any canonical
Einstein–Vlasov shell `(shellMuSol M₀ L₀, shellLamSol M₀ L₀)` with `M₀ ≥ 0` and
`L₀ ≥ L_thresh M₀`, at `r = R₀ + shellScale` all three Einstein equations hold and
`e^{-2 λ(r)} = 1 - 2 m(r) / r` holds for `hawkingMass M₀ R₀ ρ r`, whereas the `4π`-omitted radial
integral `m_raw = M₀ + ∫_{R₀}^r s² ρ(s) ds` (which also equals `M₀ + ∫_{2 M₀}^r s² ρ_ext(s) ds`
when extended by `0` across the vacuum region `[2 M₀, R₀]`) strictly disagrees with
`hawkingMass M₀ R₀ ρ r` and falsifies `e^{-2 λ(r)} = 1 - 2 m_raw / r`. -/
theorem hawkingMass_unscaled_ne_on_shell {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    let R₀ := innerShellRadius M₀ L₀
    let μ := shellMuSol M₀ L₀
    let lam := shellLamSol M₀ L₀
    let ρ := polytropicRhoZeroHalf 1 L₀ μ
    let ρ_ext : ℝ → ℝ := fun s ↦ if s < R₀ then 0 else ρ s
    let r := R₀ + shellScale
    let m_raw := M₀ + ∫ s in R₀..r, s ^ 2 * ρ s
    (einsteinEq12 lam ρ r ∧
        einsteinEq22 μ lam (polytropicPressZeroHalf 1 L₀ μ) r ∧
        einsteinEq4 μ lam (polytropicTangPressZeroHalf 1 L₀ μ) r) ∧
      Real.exp (-2 * lam r) = 1 - 2 * hawkingMass M₀ R₀ ρ r / r ∧
      M₀ + (∫ s in (2 * M₀)..r, s ^ 2 * ρ_ext s) = m_raw ∧
      m_raw ≠ hawkingMass M₀ R₀ ρ r ∧
      Real.exp (-2 * lam r) ≠ 1 - 2 * m_raw / r := by
  intro R₀ μ lam ρ ρ_ext r m_raw
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ :=
    lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hL₀_pos : 0 < L₀ := lt_of_le_of_lt
    (by
      rw [criticalAngularMomentum_def]
      positivity) hcrit
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hcrit
  have h2M_lt : 2 * M₀ < R₀ := two_mul_lt_innerShellRadius hM₀ hcrit
  have hδ_pos : 0 < shellScale := shellScale_pos
  have hr_gt : R₀ < r := by
    dsimp only [r]
    linarith
  have hr_pos : 0 < r := lt_trans hR₀_pos hr_gt
  have hsol50 := isShellOdeSolOn_shellSol (Rmax := R₀ + 50 * shellScale) hM₀ hcrit
  obtain ⟨_, hγ_ge⟩ := gamma_ge_on_I₁ hM₀ hL₀ hsol50
  have hγ_pos : 0 < gammaExponent μ L₀ r := lt_of_lt_of_le (gammaStar_pos hR₀_pos.le) hγ_ge
  have hr50 : r ∈ Icc R₀ (R₀ + 50 * shellScale) :=
    ⟨hr_gt.le, by
      dsimp only [r]
      linarith⟩
  have hρ_r_ge := (polytropicRhoZeroHalf_approx_on_shell hM₀ hL₀ hsol50 hr50 hγ_pos.le).1
  have hρ_r_pos : 0 < ρ r := lt_of_lt_of_le (by positivity) hρ_r_ge
  have hf_cont : ContinuousOn (fun s ↦ s ^ 2 * ρ s) (Icc R₀ r) :=
    (continuousOn_pow 2).mul (continuousOn_shellSol_rho hM₀ hcrit)
  have hint_pos : 0 < ∫ s in R₀..r, s ^ 2 * ρ s := by
    refine intervalIntegral.integral_pos hr_gt hf_cont (fun s hs ↦ ?_)
      ⟨r, right_mem_Icc.mpr hr_gt.le, mul_pos (sq_pos_of_pos hr_pos) hρ_r_pos⟩
    exact mul_nonneg (sq_nonneg s) (polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le μ
      (lt_trans hR₀_pos hs.1).le)
  have hρ_R₀ : ρ R₀ = 0 := (gammaExponent_and_matter_init_eq_zero hM₀ hcrit hsol50).2.1
  have hvac_eq : ∀ s ≤ R₀, s ^ 2 * ρ_ext s = 0 := fun s hs ↦ by
    dsimp only [ρ_ext]
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [hlt]
    · simp [hρ_R₀]
  have hvac_int : ∫ s in (2 * M₀)..R₀, s ^ 2 * ρ_ext s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hvac_eq s ((uIcc_of_le h2M_lt.le ▸ hs).2), intervalIntegral.integral_zero]
  have hint_vac : IntervalIntegrable (fun s ↦ s ^ 2 * ρ_ext s) volume (2 * M₀) R₀ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦
      (hvac_eq s (uIoc_of_le h2M_lt.le ▸ hs).2).symm
  have hcongr_shell : EqOn (fun s ↦ s ^ 2 * ρ_ext s) (fun s ↦ s ^ 2 * ρ s) (Icc R₀ r) :=
    fun s hs ↦ by
      dsimp only [ρ_ext]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_le.mpr h)]
  have hint_shell : IntervalIntegrable (fun s ↦ s ^ 2 * ρ_ext s) volume R₀ r :=
    (hf_cont.congr hcongr_shell).intervalIntegrable_of_Icc hr_gt.le
  have hext_eq : M₀ + (∫ s in (2 * M₀)..r, s ^ 2 * ρ_ext s) = m_raw := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_vac hint_shell, hvac_int,
      zero_add]
    exact congrArg (M₀ + ·) (intervalIntegral.integral_congr fun s hs ↦
      hcongr_shell (uIcc_of_le hr_gt.le ▸ hs))
  have hexp_lam : Real.exp (-2 * lam r) = 1 - 2 * hawkingMass M₀ R₀ ρ r / r := by
    rw [exp_neg_two_mul_shellLamSol hM₀ hcrit hr_gt.le,
      shellMassSol_eq_hawkingMass hM₀ hcrit hr_gt.le]
  have hm_ne : m_raw ≠ hawkingMass M₀ R₀ ρ r := by
    dsimp only [m_raw]
    rw [hawkingMass_def]
    have h4pi : 1 < 4 * Real.pi := by linarith [Real.two_le_pi]
    intro heq
    nlinarith
  have hexp_ne : Real.exp (-2 * lam r) ≠ 1 - 2 * m_raw / r := by
    rw [hexp_lam]
    intro heq
    have hdiv : 2 * hawkingMass M₀ R₀ ρ r / r = 2 * m_raw / r := by linarith
    exact hm_ne (by linarith [(div_left_inj₀ hr_pos.ne').mp hdiv])
  exact ⟨⟨einsteinEq12_shellSol hM₀ hcrit hr_gt,
      einsteinEq22_shellSol hM₀ hcrit hr_gt,
      einsteinEq4_shellSol hM₀ hcrit hr_gt⟩,
    hexp_lam, hext_eq, hm_ne, hexp_ne⟩

private theorem massive_iterated_integral_eq_zero (K : ℝ → ℝ → ℝ) :
    (2 * Real.pi / (2 : ℝ) ^ 2) *
      (∫ s in (Real.sqrt 1 / 2)..(1 * Real.exp (-(0 : ℝ))),
        ∫ L in (1 : ℝ)..((2 : ℝ) ^ 2 * (s ^ 2 - 1)),
          polytropicAnsatz 1 1 0 (1 / 2) (Real.exp (0 : ℝ) * s) L * K s L) = 0 := by
  simp only [Real.sqrt_one, neg_zero, Real.exp_zero, mul_one, one_mul]
  have hout : (∫ s in (1 / 2 : ℝ)..1,
      ∫ L in (1 : ℝ)..((2 : ℝ) ^ 2 * (s ^ 2 - 1)),
        polytropicAnsatz 1 1 0 (1 / 2) s L * K s L) =
      ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    have hupper_le : (2 : ℝ) ^ 2 * (s ^ 2 - 1) ≤ 1 := by nlinarith [hs.1, hs.2]
    have hcongr : (∫ L in (1 : ℝ)..((2 : ℝ) ^ 2 * (s ^ 2 - 1)),
        polytropicAnsatz 1 1 0 (1 / 2) s L * K s L) =
        ∫ _ in (1 : ℝ)..((2 : ℝ) ^ 2 * (s ^ 2 - 1)), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun L hL ↦ ?_
      rw [uIcc_of_ge hupper_le] at hL
      rw [polytropicAnsatz_eq_zero_of_le (by norm_num) hL.2, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hout, intervalIntegral.integral_zero, mul_zero]

/-- **Discrepancy 2a witness (massive-dispersion iterated integral vs `energyDensity`)**: at
`E₀ = 1, L₀ = 1, k = 0, l = 1 / 2, r = 2 > 0`, and `μ = 0`, the true massless `energyDensity` is
strictly positive, whereas the iterated integral with massive-dispersion upper limit `r² (s² - 1)`
and radicand `√(s² - 1 - L / r²)` vanishes identically because `s ≤ 1` throughout `[1 / 2, 1]`. -/
theorem iterated_integral_massive_ne_energyDensity :
    let E₀ : ℝ := 1
    let L₀ : ℝ := 1
    let r : ℝ := 2
    let μ : ℝ → ℝ := fun _ ↦ 0
    let I_massive := (2 * Real.pi / r ^ 2) *
      ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        ∫ L in L₀..(r ^ 2 * (s ^ 2 - 1)),
          polytropicAnsatz E₀ L₀ 0 (1 / 2) (Real.exp (μ r) * s) L *
            (s ^ 2 / Real.sqrt (s ^ 2 - 1 - L / r ^ 2))
    0 < energyDensity (fun x w L ↦
        polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r ∧
      I_massive = 0 ∧
      energyDensity (fun x w L ↦
        polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r ≠ I_massive := by
  intro E₀ L₀ r μ I_massive
  have hρ_pos : 0 < energyDensity (fun x w L ↦
      polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r := by
    rw [energyDensity_polytropic_zero_half zero_lt_one μ two_pos,
      polytropicRhoZeroHalf_def]
    have hcond : ¬ (r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) := by
      dsimp only [E₀, L₀, r, μ]
      norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    dsimp only [E₀, L₀, r, μ]
    norm_num
    positivity
  have hI_zero : I_massive = 0 :=
    massive_iterated_integral_eq_zero fun s L ↦ s ^ 2 / Real.sqrt (s ^ 2 - 1 - L / (2 : ℝ) ^ 2)
  exact ⟨hρ_pos, hI_zero, fun h ↦ hρ_pos.ne' (h.trans hI_zero)⟩

/-- **Discrepancy 2b witness (massive-dispersion iterated integral vs `radialPressure`)**: at
`E₀ = 1, L₀ = 1, k = 0, l = 1 / 2, r = 2 > 0`, and `μ = 0`, the true massless `radialPressure` is
strictly positive, whereas the massive-dispersion iterated integral evaluates to `0`. -/
theorem iterated_integral_massive_ne_radialPressure :
    let E₀ : ℝ := 1
    let L₀ : ℝ := 1
    let r : ℝ := 2
    let μ : ℝ → ℝ := fun _ ↦ 0
    let J_massive := (2 * Real.pi / r ^ 2) *
      ∫ s in (Real.sqrt L₀ / r)..(E₀ * Real.exp (-μ r)),
        ∫ L in L₀..(r ^ 2 * (s ^ 2 - 1)),
          polytropicAnsatz E₀ L₀ 0 (1 / 2) (Real.exp (μ r) * s) L *
            Real.sqrt (s ^ 2 - 1 - L / r ^ 2)
    0 < radialPressure (fun x w L ↦
        polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r ∧
      J_massive = 0 ∧
      radialPressure (fun x w L ↦
        polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r ≠ J_massive := by
  intro E₀ L₀ r μ J_massive
  have hp_pos : 0 < radialPressure (fun x w L ↦
      polytropicAnsatz E₀ L₀ 0 (1 / 2) (conservedEnergy μ x w L) L) r := by
    rw [radialPressure_polytropic_zero_half zero_lt_one μ two_pos,
      polytropicPressZeroHalf_def]
    have hcond : ¬ (r * E₀ * Real.exp (-μ r) ≤ Real.sqrt L₀) := by
      dsimp only [E₀, L₀, r, μ]
      norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    dsimp only [E₀, L₀, r, μ]
    norm_num
    positivity
  have hJ_zero : J_massive = 0 :=
    massive_iterated_integral_eq_zero fun s L ↦ Real.sqrt (s ^ 2 - 1 - L / (2 : ℝ) ^ 2)
  exact ⟨hp_pos, hJ_zero, fun h ↦ hp_pos.ne' (h.trans hJ_zero)⟩

private theorem hasDerivAt_poly_rho_k_one (a s₀ s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ x ^ 5 / 5 - s₀ ^ 2 * x ^ 3 / 3 - a * x ^ 6 / 6 + a * s₀ ^ 2 * x ^ 4 / 4)
      ((1 - a * s) * (s ^ 4 - s₀ ^ 2 * s ^ 2)) s := by
  refine ((((((hasDerivAt_pow 5 s).div_const 5).sub
    (((hasDerivAt_pow 3 s).const_mul (s₀ ^ 2)).div_const 3)).sub
    (((hasDerivAt_pow 6 s).const_mul a).div_const 6)).add
    (((hasDerivAt_pow 4 s).const_mul (a * s₀ ^ 2)).div_const 4))).congr_deriv ?_
  norm_num
  ring

/-- Exact closed-form evaluation of `energyDensity` for `(k = 1, l = 1 / 2, E₀ = 1)`: when
`t = r e^{-μ(r)} / √L₀ > 1`, `ρ(r)` carries both the non-polynomial factor `1 / t = e^{-γ(r)}` and
the degree-`3` polynomial `(2 t³ + 6 t² + 7 t + 5) / 60`. -/
theorem energyDensity_polytropic_one_half {L₀ : ℝ} (hL₀ : 0 < L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) (hgt : 1 < r * Real.exp (-μ r) / Real.sqrt L₀) :
    let t := r * Real.exp (-μ r) / Real.sqrt L₀
    energyDensity (fun s w L ↦
      polytropicAnsatz 1 L₀ 1 (1 / 2) (conservedEnergy μ s w L) L) r =
      Real.pi ^ 2 * r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) * (1 / t) * (t - 1) ^ 3 *
        ((2 * t ^ 3 + 6 * t ^ 2 + 7 * t + 5) / 60) := by
  intro t
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have ht_pos : 0 < t := lt_trans zero_lt_one hgt
  have hgt_raw : Real.sqrt L₀ < r * 1 * Real.exp (-μ r) := by
    linarith [(one_lt_div hsqrtL_pos).mp hgt]
  have heval := phaseSpaceIntegral_general_eval hL₀ 1 0 μ hr hgt_raw
    (fun w L ↦ particleEnergy r w L) (fun s _ ↦ s)
    (measurable_particleEnergy r)
    (fun s θ hs _ ↦ particleEnergy_polar hr.ne' hs.le θ) continuous_fst
  norm_num at heval
  rw [energyDensity_def, heval]
  set s₀ := Real.sqrt L₀ / r
  set B := Real.exp (-μ r)
  set a := Real.exp (μ r)
  have hs₀_pos : 0 < s₀ := div_pos hsqrtL_pos hr
  have hB_eq : B = s₀ * t := by
    dsimp only [B, s₀, t]
    field_simp [hr.ne', hsqrtL_pos.ne']
  have hs02 : L₀ = r ^ 2 * s₀ ^ 2 := by
    dsimp only [s₀]
    rw [div_pow, Real.sq_sqrt hL₀.le]
    field_simp [hr.ne']
  have ha_eq : a = 1 / (s₀ * t) := by
    rw [eq_div_iff (mul_ne_zero hs₀_pos.ne' ht_pos.ne'), ← hB_eq]
    dsimp only [a, B]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hint_id : ∫ s in s₀..B,
      s ^ 2 * (1 - a * s) *
        (r * s * (1 - L₀ / (r ^ 2 * s ^ 2)) *
          (s * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2))) =
      (Real.pi / 2) * r * ∫ s in s₀..B, (1 - a * s) * (s ^ 4 - s₀ ^ 2 * s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs₀_lt_B : s₀ < B := by
      rw [hB_eq]
      exact lt_mul_of_one_lt_right hs₀_pos hgt
    rw [uIcc_of_le hs₀_lt_B.le] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
    rw [integral_sqrt_one_sub_sq, hs02]
    field_simp [hr.ne', hs_pos.ne']
  have hrpow : (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = s₀ ^ 5 := by
    have h1 : L₀ ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L₀ ^ ((1 : ℝ) / 2)) 5, ← Real.rpow_mul hL₀.le]
      norm_num
    have h2 : (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 5]
      norm_num
    rw [Real.div_rpow hL₀.le (sq_nonneg r), h1, h2]
    dsimp only [s₀]
    rw [div_pow]
  rw [hint_id, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_poly_rho_k_one a s₀ s)
    ((by fun_prop : Continuous fun s : ℝ ↦
      (1 - a * s) * (s ^ 4 - s₀ ^ 2 * s ^ 2)).intervalIntegrable s₀ B),
    hB_eq, ha_eq, hrpow]
  field_simp [hr.ne', hs₀_pos.ne', ht_pos.ne']
  ring

/-- **Discrepancy 3 witness (omitted `e^{-k γ}` factor in general `(k, l)` factorization)**: for
`k = 1, l = 1 / 2` (`E₀ = 1, L₀ = 1, r = 1`), there do **not** exist any constant `c : ℝ` and
polynomial `P : Polynomial ℝ` (of degree `l + 5 / 2 - k = 2` or of **any** degree) such that
`ρ(1) = c (e^{γ(1)} - 1)³ P(e^{γ(1)})` holds for all metric profiles `μ` with `γ(1) ≥ 0`. -/
theorem no_pure_polynomial_factorization_k_one :
    ¬ ∃ (c : ℝ) (P : Polynomial ℝ), ∀ (μ : ℝ → ℝ), 0 ≤ gammaExponent μ 1 1 →
      energyDensity (fun s w L ↦
        polytropicAnsatz 1 1 1 (1 / 2) (conservedEnergy μ s w L) L) 1 =
        c * (Real.exp (gammaExponent μ 1 1) - 1) ^ 3 *
          P.eval (Real.exp (gammaExponent μ 1 1)) := by
  rintro ⟨c, P, hfact⟩
  have hpoly_eq : ∀ t : ℝ, 1 < t →
      Real.pi ^ 2 * (2 * t ^ 3 + 6 * t ^ 2 + 7 * t + 5) = 60 * c * t * P.eval t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    let μ : ℝ → ℝ := fun _ ↦ -Real.log t
    have hγ : gammaExponent μ 1 1 = Real.log t := by
      rw [gammaExponent_def]
      simp [μ]
    have hγ_nn : 0 ≤ gammaExponent μ 1 1 := hγ ▸ (Real.log_pos ht).le
    have hexp_γ : Real.exp (gammaExponent μ 1 1) = t := by rw [hγ, Real.exp_log ht_pos]
    have ht_eval : 1 * Real.exp (-μ 1) / Real.sqrt 1 = t := by simp [μ, Real.exp_log ht_pos]
    have h1 := energyDensity_polytropic_one_half zero_lt_one μ zero_lt_one (ht_eval ▸ ht)
    dsimp only at h1
    rw [hfact μ hγ_nn, hexp_γ, ht_eval] at h1
    norm_num at h1
    have hsub_ne : (t - 1) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr ht.ne')
    have hmul : (t - 1) ^ 3 * (Real.pi ^ 2 * (2 * t ^ 3 + 6 * t ^ 2 + 7 * t + 5) -
        60 * c * t * P.eval t) = 0 := by
      have hclear := congrArg (60 * t * ·) h1
      calc (t - 1) ^ 3 * (Real.pi ^ 2 * (2 * t ^ 3 + 6 * t ^ 2 + 7 * t + 5) -
            60 * c * t * P.eval t)
          = 60 * t * (Real.pi ^ 2 * t⁻¹ * (t - 1) ^ 3 *
              ((2 * t ^ 3 + 6 * t ^ 2 + 7 * t + 5) / 60)) -
              60 * t * (c * (t - 1) ^ 3 * P.eval t) := by
            field_simp [ht_pos.ne']
        _ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsub_ne)
  let R : Polynomial ℝ :=
    Polynomial.C (Real.pi ^ 2) *
        (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 2 +
          Polynomial.C 7 * Polynomial.X + Polynomial.C 5) -
      Polynomial.C (60 * c) * Polynomial.X * P
  let z : Fin (R.natDegree + 1) → ℝ := fun i ↦ (i.val : ℝ) + 2
  have hz_inj : Function.Injective z := fun i j hij ↦
    Fin.ext (Nat.cast_injective (R := ℝ) (by
      dsimp only [z] at hij
      linarith))
  have hz_eval : ∀ i : Fin (R.natDegree + 1), R.eval (z i) = 0 := fun i ↦ by
    have ht : 1 < z i := by
      dsimp only [z]
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    exact sub_eq_zero.mpr (hpoly_eq (z i) ht)
  have hR_zero : R = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hz_inj hz_eval
      (by simp [Fintype.card_fin])
  have h0 : R.eval 0 = 0 := by rw [hR_zero, Polynomial.eval_zero]
  simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] at h0
  nlinarith [Real.two_le_pi]

/-- **Discrepancy 4 witness (`\tilde{E}_0 = e^{\mu(\infty)}` vs `e^{-\mu(\infty)}`)**: at any
shell boundary `r > 0` (`L₀ > 0`) where `gammaExponent μ L₀ r = 0` and for any positive asymptotic
shift `μ_inf > 0`, `energyDensity` vanishes both for `(E₀ = 1, μ)` and for the properly rescaled
pair `(E₀ = e^{-μ_inf}, μ - μ_inf)`, whereas using the uninverted cutoff `E₀ = e^{μ_inf}` with
`μ - μ_inf` yields `energyDensity > 0`, shifting the support boundary of the shell. -/
theorem rescaled_cutoff_exp_pos_shift_breaks_vanishing {L₀ r μ_inf : ℝ}
    (hL₀ : 0 < L₀) (hr : 0 < r) (hμ_inf : 0 < μ_inf) (μ : ℝ → ℝ)
    (hγ : gammaExponent μ L₀ r = 0) :
    energyDensity (fun s w L ↦
        polytropicAnsatz 1 L₀ 0 (1 / 2) (conservedEnergy μ s w L) L) r = 0 ∧
      energyDensity (fun s w L ↦
        polytropicAnsatz (Real.exp (-μ_inf)) L₀ 0 (1 / 2)
          (conservedEnergy (fun u ↦ μ u - μ_inf) s w L) L) r = 0 ∧
      0 < energyDensity (fun s w L ↦
        polytropicAnsatz (Real.exp μ_inf) L₀ 0 (1 / 2)
          (conservedEnergy (fun u ↦ μ u - μ_inf) s w L) L) r := by
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hexp_γ := exp_gammaExponent hL₀ hr (μ := μ)
  rw [hγ, Real.exp_zero] at hexp_γ
  have hbase : r * Real.exp (-μ r) = Real.sqrt L₀ := by
    simpa using (div_eq_iff hsqrt.ne').mp hexp_γ.symm
  have hzero1 : energyDensity (fun s w L ↦
      polytropicAnsatz 1 L₀ 0 (1 / 2) (conservedEnergy μ s w L) L) r = 0 := by
    rw [energyDensity_polytropic_zero_half hL₀ μ hr]
    exact polytropicRhoZeroHalf_eq_zero_of_le (by rw [mul_one, hbase])
  have hzero2 : energyDensity (fun s w L ↦
      polytropicAnsatz (Real.exp (-μ_inf)) L₀ 0 (1 / 2)
        (conservedEnergy (fun u ↦ μ u - μ_inf) s w L) L) r = 0 := by
    have hfun : (fun s w L ↦
        polytropicAnsatz (Real.exp (-μ_inf)) L₀ 0 (1 / 2)
          (conservedEnergy (fun u ↦ μ u - μ_inf) s w L) L) =
        fun s w L ↦ polytropicAnsatz 1 L₀ 0 (1 / 2) (conservedEnergy μ s w L) L := by
      ext s w L
      simpa using rescaled_cutoff_polytropicAnsatz 1 L₀ 0 (1 / 2) μ_inf μ s w L
    rw [hfun, hzero1]
  refine ⟨hzero1, hzero2, ?_⟩
  rw [energyDensity_polytropic_zero_half hL₀ (fun u ↦ μ u - μ_inf) hr,
    polytropicRhoZeroHalf_def]
  have hprod : r * Real.exp μ_inf * Real.exp (-(μ r - μ_inf)) =
      Real.sqrt L₀ * Real.exp (2 * μ_inf) := by
    calc r * Real.exp μ_inf * Real.exp (-(μ r - μ_inf))
        = (r * Real.exp (-μ r)) * (Real.exp μ_inf * Real.exp μ_inf) := by
          rw [show -(μ r - μ_inf) = -μ r + μ_inf by ring, Real.exp_add]
          ring
      _ = Real.sqrt L₀ * Real.exp (2 * μ_inf) := by
          rw [hbase, ← Real.exp_add]
          congr 2
          ring
  have hexp2_gt : 1 < Real.exp (2 * μ_inf) := Real.one_lt_exp_iff.mpr (by linarith)
  have hgt : Real.sqrt L₀ < r * Real.exp μ_inf * Real.exp (-(μ r - μ_inf)) :=
    hprod ▸ lt_mul_of_one_lt_right hsqrt hexp2_gt
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
  dsimp only
  rw [hprod, mul_div_cancel_left₀ _ hsqrt.ne']
  have hsub_pos : 0 < Real.exp (2 * μ_inf) - 1 := sub_pos.mpr hexp2_gt
  positivity

/-- **Discrepancy 5 witness (`-M₀ / R₀²` vs `-M₀ / r²` in the TOV integral identity)**: for any
positive black-hole mass `M₀ > 0` and supercritical angular momentum
`L₀ > criticalAngularMomentum M₀ 1`, on the canonical Einstein–Vlasov shell
`(shellMuSol M₀ L₀, shellMassSol M₀ L₀, shellLamSol M₀ L₀)` at every `r > innerShellRadius M₀ L₀`,
the generalized TOV integral identity holds with boundary term `-M₀ / r²`, whereas replacing
`-M₀ / r²` by `-M₀ / R₀²` strictly underestimates and falsifies the identity. -/
theorem fundamental_tov_boundary_R₀_sq_false {M₀ L₀ r : ℝ} (hM₀ : 0 < M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ < r) :
    let R₀ := innerShellRadius M₀ L₀
    let μ := shellMuSol M₀ L₀
    let m := shellMassSol M₀ L₀
    let lam := shellLamSol M₀ L₀
    let ρ := polytropicRhoZeroHalf 1 L₀ μ
    let p := polytropicPressZeroHalf 1 L₀ μ
    let pT := polytropicTangPressZeroHalf 1 L₀ μ
    let rhs := (1 / r ^ 2) * ∫ η in R₀..r,
      4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * (ρ η + p η + 2 * pT η)
    (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / r ^ 2 = rhs ∧
      (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / R₀ ^ 2 < rhs ∧
      (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / R₀ ^ 2 ≠ rhs := by
  intro R₀ μ m lam ρ p pT rhs
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀.le hL₀
  have hsol := isShellOdeSolOn_shellSol (Rmax := r) hM₀.le hL₀
  have htov := shell_tov_integral_eq hM₀.le hL₀ hsol (right_mem_Icc.mpr hr.le)
  dsimp only at htov
  have hlam_eq : shellLambda m = lam := by
    ext s
    dsimp only [m, lam]
    rw [shellLambda_def, shellLamSol_def]
  rw [hlam_eq] at htov
  have hrhs_eq : (1 / r ^ 2) * (∫ η in R₀..r,
      8 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * ρ η) = rhs := by
    dsimp only [rhs]
    congr 1
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    have htrace := polytropicPressZeroHalf_add_two_mul_tang 1 L₀ μ η
    dsimp only [ρ, p, pT]
    linear_combination -4 * Real.pi * η ^ 2 * Real.exp (μ η + lam η) * htrace
  rw [hrhs_eq] at htov
  have hsq_lt : R₀ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr hR₀_pos.le (by norm_num)
  have hdiv_lt : M₀ / r ^ 2 < M₀ / R₀ ^ 2 :=
    div_lt_div_of_pos_left hM₀ (sq_pos_of_pos hR₀_pos) hsq_lt
  have hlt : (m r / r ^ 2 + 4 * Real.pi * r * p r) * Real.exp (μ r + lam r) - M₀ / R₀ ^ 2 < rhs :=
    by linarith
  exact ⟨htov, hlt, hlt.ne⟩

end DiscrepancyWitnesses

end Papers.arxiv_2102_08170
