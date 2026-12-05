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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2102_08170.Compactness
public import Papers.arxiv_2102_08170.PolytropicZeroHalf
public import Papers.arxiv_2102_08170.Vacuum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Existence, Uniqueness, and Compactness of Exterior Einstein–Vlasov Shells

Proves global existence, uniqueness, monotonicity, `C²`/`C¹` regularity, and the sharp compactness
bound `2 m(r) / r < 8 / 9` on `[R₀, ∞)` under standard Lean axioms for static spherically
symmetric solutions of the massless Einstein–Vlasov system with `(k = 0, l = 1 / 2, E₀ = 1)` and
Schwarzschild vacuum initial data at `R₀ = innerShellRadius M₀ L₀` (`M₀ ≥ 0`, `L₀ > 27 M₀²`).

The proof constructs a clamped globally Lipschitz nonautonomous vector field `shellOdeField` on
each compact interval `[R₀, Rmax]`, integrates it via `ODE.nonautFlow`, establishes by a
bootstrap continuation argument using `andreasson_compactness_bound` that `2 m(r) / r < 8 / 9`
everywhere so all clamps are inactive on `[R₀, Rmax]`, and glues the resulting unique local flows
into canonical global profiles `(shellMuSol, shellMassSol, shellLamSol)` on `[R₀, ∞)`.

## Main declarations

- **Truncated Lipschitz ODE field**: `shellOdeField`, `shellOdeField_def`,
  `continuousOn_shellOdeField`, `lipschitz_shellOdeField`.
- **Global exterior shell solution**: `shellMuSol`, `shellMassSol`, `shellLamSol` and initial-value
  identities `shellMassSol_init`, `shellMuSol_init`, `shellLamSol_init`,
  `shellMuSol_add_shellLamSol_init`, `exp_two_mul_shellMuSol_init`,
  `exp_neg_two_mul_shellLamSol_init`, `gammaExponent_shellMuSol_init`.
- **Global compactness, monotonicity, and Hawking mass**: `shellMassSol_compactness_lt`,
  `shellMassSol_ge_M₀`, `monotoneOn_shellMassSol`, `shellMuSol_ge_init`, `monotoneOn_shellMuSol`,
  `shellMassSol_eq_hawkingMass`, `exp_neg_two_mul_shellLamSol`.
- **Regularity, Einstein equations, and uniqueness**: `hasDerivWithinAt_shellMassSol`,
  `hasDerivAt_shellMassSol`, `hasDerivWithinAt_shellMuSol`, `hasDerivAt_shellMuSol`,
  `hasDerivWithinAt_shellLamSol`, `hasDerivAt_shellLamSol`, `einsteinEq12_within_shellSol`,
  `einsteinEq22_within_shellSol`, `einsteinEq12_shellSol`, `einsteinEq22_shellSol`,
  `einsteinEq4_shellSol`, `shellSol_unique`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2–4):
prescribed vacuum boundary data at `r = R₀` (`e^{2μ(R₀)} = e^{-2λ(R₀)} = 1 - 2 M₀ / R₀`), global
existence on `[R₀, ∞)` with `2 m(r) / r < 8 / 9`, Hawking mass law `e^{-2λ(r)} = 1 - 2 m(r) / r`,
and reduced-to-full Einstein–Vlasov equations (1)–(3) for `(k = 0, l = 1/2)`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

/-! ### 1. Clamped Globally Lipschitz Radial ODE Vector Field -/

section ClampedVectorField

/-- Truncated globally Lipschitz radial ODE vector field on `[R₀, Rmax]` for the state
`u = (μ, m)` of the `(k = 0, l = 1 / 2, E₀ = 1)` static massless Einstein–Vlasov system. -/
noncomputable def shellOdeField (L₀ R₀ Rmax : ℝ) (r : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  let ρ_cl := polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r
  let p_cl := polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r
  let m_cl := min (max u.2 0) Rmax
  let w_cl := max (1 - 2 * u.2 / r) (1 / 18)
  ((m_cl / r ^ 2 + 4 * Real.pi * r * p_cl) / w_cl, 4 * Real.pi * r ^ 2 * ρ_cl)

theorem shellOdeField_def (L₀ R₀ Rmax : ℝ) (r : ℝ) (u : ℝ × ℝ) :
    shellOdeField L₀ R₀ Rmax r u =
      let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
      let ρ_cl := polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r
      let p_cl := polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r
      let m_cl := min (max u.2 0) Rmax
      let w_cl := max (1 - 2 * u.2 / r) (1 / 18)
      ((m_cl / r ^ 2 + 4 * Real.pi * r * p_cl) / w_cl, 4 * Real.pi * r ^ 2 * ρ_cl) := by rfl

private noncomputable def rhoPolyClamped (t : ℝ) : ℝ :=
  (3 * (max t 1) ^ 5 - 5 * (max t 1) ^ 3 + 2) / 15

private theorem rhoPolyClamped_def (t : ℝ) :
    rhoPolyClamped t = (3 * (max t 1) ^ 5 - 5 * (max t 1) ^ 3 + 2) / 15 := rfl

private noncomputable def pressPolyClamped (t : ℝ) : ℝ :=
  (3 * (max t 1) ^ 5 - 10 * (max t 1) ^ 3 + 15 * max t 1 - 8) / 60

private theorem pressPolyClamped_def (t : ℝ) :
    pressPolyClamped t = (3 * (max t 1) ^ 5 - 10 * (max t 1) ^ 3 + 15 * max t 1 - 8) / 60 := rfl

private theorem rpow_five_half_div {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) :
    r * (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 / r ^ 4 := by
  have h1 : L₀ ^ ((5 : ℝ) / 2) = (Real.sqrt L₀) ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L₀ ^ ((1 : ℝ) / 2)) 5, ← Real.rpow_mul hL₀.le]
    norm_num
  have h2 : (r ^ 2) ^ ((5 : ℝ) / 2) = r ^ 5 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 5]
    norm_num
  rw [Real.div_rpow hL₀.le (sq_nonneg r), h1, h2]
  field_simp [hr.ne']

private theorem polytropicRhoZeroHalf_one_eq_poly {L₀ : ℝ} (hL₀ : 0 < L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) :
    polytropicRhoZeroHalf 1 L₀ μ r =
      Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4) *
        rhoPolyClamped (r * Real.exp (-μ r) / Real.sqrt L₀) := by
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  rw [polytropicRhoZeroHalf_def, rhoPolyClamped_def]
  simp only [mul_one]
  split_ifs with hle
  · rw [max_eq_right ((div_le_one hsqrt).mpr hle)]
    norm_num
  · rw [max_eq_left ((one_le_div hsqrt).mpr (lt_of_not_ge hle).le),
      mul_assoc (Real.pi ^ 2) r, rpow_five_half_div hL₀ hr]
    ring

private theorem polytropicPressZeroHalf_one_eq_poly {L₀ : ℝ} (hL₀ : 0 < L₀) (μ : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) :
    polytropicPressZeroHalf 1 L₀ μ r =
      Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4) *
        pressPolyClamped (r * Real.exp (-μ r) / Real.sqrt L₀) := by
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  rw [polytropicPressZeroHalf_def, pressPolyClamped_def]
  simp only [mul_one]
  split_ifs with hle
  · rw [max_eq_right ((div_le_one hsqrt).mpr hle)]
    norm_num
  · rw [max_eq_left ((one_le_div hsqrt).mpr (lt_of_not_ge hle).le),
      mul_assoc (Real.pi ^ 2) r, rpow_five_half_div hL₀ hr]
    ring

private theorem polytropicRhoZeroHalf_congr_pt {E₀ L₀ : ℝ} {μ₁ μ₂ : ℝ → ℝ} {r : ℝ}
    (h : μ₁ r = μ₂ r) :
    polytropicRhoZeroHalf E₀ L₀ μ₁ r = polytropicRhoZeroHalf E₀ L₀ μ₂ r := by
  rw [polytropicRhoZeroHalf_def, polytropicRhoZeroHalf_def, h]

private theorem polytropicPressZeroHalf_congr_pt {E₀ L₀ : ℝ} {μ₁ μ₂ : ℝ → ℝ} {r : ℝ}
    (h : μ₁ r = μ₂ r) :
    polytropicPressZeroHalf E₀ L₀ μ₁ r = polytropicPressZeroHalf E₀ L₀ μ₂ r := by
  rw [polytropicPressZeroHalf_def, polytropicPressZeroHalf_def, h]

private theorem exp_neg_init_mu {L₀ R₀ : ℝ} (hL₀ : 0 < L₀) (hR₀ : 0 < R₀) :
    Real.exp (-(-(1 / 2) * Real.log (L₀ / R₀ ^ 2))) = Real.sqrt L₀ / R₀ := by
  have hdiv : 0 < L₀ / R₀ ^ 2 := div_pos hL₀ (sq_pos_of_pos hR₀)
  have harg : -(-(1 / 2) * Real.log (L₀ / R₀ ^ 2)) = Real.log (Real.sqrt (L₀ / R₀ ^ 2)) := by
    rw [Real.log_sqrt hdiv.le]
    ring
  rw [harg, Real.exp_log (Real.sqrt_pos.mpr hdiv), Real.sqrt_div hL₀.le, Real.sqrt_sq hR₀.le]

private theorem abs_max_sub_max_right_le (a b c : ℝ) : |max a c - max b c| ≤ |a - b| := by
  rcases le_total a c with hac | hac
  · rcases le_total b c with hbc | hbc
    · simp [max_eq_right hac, max_eq_right hbc]
    · rw [max_eq_right hac, max_eq_left hbc, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  · rcases le_total b c with hbc | hbc
    · rw [max_eq_left hac, max_eq_right hbc, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hac, max_eq_left hbc]

private theorem abs_min_sub_min_right_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hac
  · rcases le_total b c with hbc | hbc
    · rw [min_eq_left hac, min_eq_left hbc]
    · rw [min_eq_left hac, min_eq_right hbc, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
  · rcases le_total b c with hbc | hbc
    · rw [min_eq_right hac, min_eq_left hbc, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right hac, min_eq_right hbc]

private theorem abs_exp_sub_exp_le_of_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have haux : ∀ {a b : ℝ}, a ≤ b → b ≤ B → Real.exp b - Real.exp a ≤ Real.exp B * (b - a) := by
    intro a b hab hbB
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    have h2 : 0 ≤ 1 - Real.exp (a - b) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab))
    have hadd : b + (a - b) = a := by ring
    have hprod : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, hadd]
    rw [hprod]
    exact mul_le_mul (Real.exp_le_exp.mpr hbB) h1 h2 (Real.exp_pos _).le
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact haux hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux hyx hx

private theorem poly_quot_bounds {a b T : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haT : a ≤ T)
    (hbT : b ≤ T) :
    0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ∧
      a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≤ 5 * T ^ 4 ∧
      0 ≤ a ^ 2 + a * b + b ^ 2 ∧ a ^ 2 + a * b + b ^ 2 ≤ 3 * T ^ 2 := by
  have hT0 : 0 ≤ T := le_trans ha0 haT
  have h1 : a ^ 4 ≤ T ^ 4 := by gcongr
  have h2 : a ^ 3 * b ≤ T ^ 3 * T := by gcongr
  have h3 : a ^ 2 * b ^ 2 ≤ T ^ 2 * T ^ 2 := by gcongr
  have h4 : a * b ^ 3 ≤ T * T ^ 3 := by gcongr
  have h5 : b ^ 4 ≤ T ^ 4 := by gcongr
  have h6 : a ^ 2 ≤ T ^ 2 := by gcongr
  have h7 : a * b ≤ T * T := by gcongr
  have h8 : b ^ 2 ≤ T ^ 2 := by gcongr
  exact ⟨by positivity, by linarith, by positivity, by linarith⟩

private theorem abs_rhoPolyClamped_sub_le {t₁ t₂ T : ℝ} (hT : 1 ≤ T) (ht₁ : t₁ ≤ T)
    (ht₂ : t₂ ≤ T) :
    |rhoPolyClamped t₁ - rhoPolyClamped t₂| ≤ (T ^ 4 + T ^ 2) * |t₁ - t₂| := by
  set a := max t₁ 1
  set b := max t₂ 1
  obtain ⟨hq0, hq5, hc0, hc3⟩ := poly_quot_bounds (le_trans zero_le_one (le_max_right t₁ 1))
    (le_trans zero_le_one (le_max_right t₂ 1)) (max_le ht₁ hT) (max_le ht₂ hT)
  have hfact : rhoPolyClamped t₁ - rhoPolyClamped t₂ =
      ((a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) / 5 -
        (a ^ 2 + a * b + b ^ 2) / 3) * (a - b) := by
    rw [rhoPolyClamped_def, rhoPolyClamped_def]
    ring
  rw [hfact, abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_max_sub_max_right_le t₁ t₂ 1) (abs_nonneg _) (by positivity)

private theorem abs_pressPolyClamped_sub_le {t₁ t₂ T : ℝ} (hT : 1 ≤ T) (ht₁ : t₁ ≤ T)
    (ht₂ : t₂ ≤ T) :
    |pressPolyClamped t₁ - pressPolyClamped t₂| ≤
      (T ^ 4 / 4 + T ^ 2 / 2 + 1 / 4) * |t₁ - t₂| := by
  set a := max t₁ 1
  set b := max t₂ 1
  obtain ⟨hq0, hq5, hc0, hc3⟩ := poly_quot_bounds (le_trans zero_le_one (le_max_right t₁ 1))
    (le_trans zero_le_one (le_max_right t₂ 1)) (max_le ht₁ hT) (max_le ht₂ hT)
  have hfact : pressPolyClamped t₁ - pressPolyClamped t₂ =
      (((a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) / 20 + 1 / 4) -
        (a ^ 2 + a * b + b ^ 2) / 6) * (a - b) := by
    rw [pressPolyClamped_def, pressPolyClamped_def]
    ring
  rw [hfact, abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_max_sub_max_right_le t₁ t₂ 1) (abs_nonneg _) (by positivity)

private theorem pressPolyClamped_le {t T : ℝ} (hT : 1 ≤ T) (ht : t ≤ T) :
    0 ≤ pressPolyClamped t ∧ pressPolyClamped t ≤ T ^ 5 / 20 + T / 4 := by
  set s := max t 1
  have hs1 : 1 ≤ s := le_max_right t 1
  have hs0 : 0 ≤ s := le_trans zero_le_one hs1
  have hsT : s ≤ T := max_le ht hT
  constructor
  · have hident : pressPolyClamped t = (s - 1) ^ 3 * ((3 * s ^ 2 + 9 * s + 8) / 60) := by
      rw [pressPolyClamped_def]
      ring
    rw [hident]
    have hsub : 0 ≤ s - 1 := sub_nonneg.mpr hs1
    positivity
  · rw [pressPolyClamped_def]
    have h1 : s ^ 5 ≤ T ^ 5 := by gcongr
    have h2 : 0 ≤ s ^ 3 := by positivity
    linarith

/-- Joint continuity of `shellOdeField L₀ R₀ Rmax` on `[R₀, Rmax] × ℝ²` for `L₀ > 0, R₀ > 0`. -/
theorem continuousOn_shellOdeField {L₀ R₀ Rmax : ℝ} (hL₀ : 0 < L₀) (hR₀ : 0 < R₀) :
    ContinuousOn (Function.uncurry (shellOdeField L₀ R₀ Rmax)) (Icc R₀ Rmax ×ˢ univ) := by
  let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  let τ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ q.1 * Real.exp (-max q.2.1 μ₀) / Real.sqrt L₀
  let ρ_alt : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / q.1 ^ 4) * rhoPolyClamped (τ q)
  let p_alt : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / q.1 ^ 4) * pressPolyClamped (τ q)
  let F_alt : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    (((min (max q.2.2 0) Rmax / q.1 ^ 2 + 4 * Real.pi * q.1 * p_alt q) /
        max (1 - 2 * q.2.2 / q.1) (1 / 18)),
      4 * Real.pi * q.1 ^ 2 * ρ_alt q)
  have hτ_cont : Continuous τ := by
    dsimp only [τ]
    fun_prop
  have hρp_cont : Continuous rhoPolyClamped := by
    rw [funext rhoPolyClamped_def]
    fun_prop
  have hpp_cont : Continuous pressPolyClamped := by
    rw [funext pressPolyClamped_def]
    fun_prop
  have hr_ne : ∀ q ∈ Icc R₀ Rmax ×ˢ (univ : Set (ℝ × ℝ)), q.1 ≠ 0 :=
    fun q hq ↦ (lt_of_lt_of_le hR₀ hq.1.1).ne'
  have hr2_ne : ∀ q ∈ Icc R₀ Rmax ×ˢ (univ : Set (ℝ × ℝ)), q.1 ^ 2 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 2 (hr_ne q hq)
  have hr4_ne : ∀ q ∈ Icc R₀ Rmax ×ˢ (univ : Set (ℝ × ℝ)), q.1 ^ 4 ≠ 0 :=
    fun q hq ↦ pow_ne_zero 4 (hr_ne q hq)
  have hw_ne : ∀ q ∈ Icc R₀ Rmax ×ˢ (univ : Set (ℝ × ℝ)),
      max (1 - 2 * q.2.2 / q.1) (1 / 18 : ℝ) ≠ 0 :=
    fun q _ ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 18) (le_max_right _ _)).ne'
  have hpre_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / q.1 ^ 4)) (Icc R₀ Rmax ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_const.div (continuous_fst.pow 4).continuousOn hr4_ne)
  have hρ_cont : ContinuousOn ρ_alt (Icc R₀ Rmax ×ˢ univ) :=
    hpre_cont.mul (hρp_cont.comp hτ_cont).continuousOn
  have hp_cont : ContinuousOn p_alt (Icc R₀ Rmax ×ˢ univ) :=
    hpre_cont.mul (hpp_cont.comp hτ_cont).continuousOn
  have hm_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ min (max q.2.2 0) Rmax) := by fun_prop
  have hw_raw : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ 1 - 2 * q.2.2 / q.1) (Icc R₀ Rmax ×ˢ univ) :=
    continuousOn_const.sub
      ((continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn).div
        continuous_fst.continuousOn hr_ne)
  have hw_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ max (1 - 2 * q.2.2 / q.1) (1 / 18))
      (Icc R₀ Rmax ×ˢ univ) :=
    continuous_max.comp_continuousOn (hw_raw.prodMk continuousOn_const)
  have hF_cont : ContinuousOn F_alt (Icc R₀ Rmax ×ˢ univ) :=
    (((hm_cont.continuousOn.div (continuous_fst.pow 2).continuousOn hr2_ne).add
      ((continuousOn_const.mul continuous_fst.continuousOn).mul hp_cont)).div hw_cont hw_ne).prodMk
      ((continuousOn_const.mul (continuous_fst.pow 2).continuousOn).mul hρ_cont)
  refine hF_cont.congr fun q hq ↦ ?_
  have hr_pos : 0 < q.1 := lt_of_lt_of_le hR₀ hq.1.1
  simp only [Function.uncurry, shellOdeField_def, F_alt, ρ_alt, p_alt, τ, μ₀]
  rw [polytropicRhoZeroHalf_one_eq_poly hL₀ _ hr_pos,
    polytropicPressZeroHalf_one_eq_poly hL₀ _ hr_pos]

/-- Global spatial Lipschitz bound for `shellOdeField L₀ R₀ Rmax` uniformly on `r ∈ [R₀, Rmax]`. -/
theorem lipschitz_shellOdeField {L₀ R₀ Rmax : ℝ} (hL₀ : 0 < L₀) (hR₀ : 0 < R₀)
    (hRmax : R₀ ≤ Rmax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc R₀ Rmax, ∀ u v : ℝ × ℝ,
      ‖shellOdeField L₀ R₀ Rmax r u - shellOdeField L₀ R₀ Rmax r v‖ ≤ K * ‖u - v‖ := by
  have hRmax_pos : 0 < Rmax := lt_of_lt_of_le hR₀ hRmax
  let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  set T := Rmax / R₀
  have hT_ge : 1 ≤ T := (one_le_div hR₀).mpr hRmax
  set A₀ := Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / R₀ ^ 4)
  have hA₀_nn : 0 ≤ A₀ := by positivity
  set Lp := A₀ * (T ^ 4 / 4 + T ^ 2 / 2 + 1 / 4) * T
  set Lρ := A₀ * (T ^ 4 + T ^ 2) * T
  set Bp := A₀ * (T ^ 5 / 20 + T / 4)
  set Nmax := Rmax / R₀ ^ 2 + 4 * Real.pi * Rmax * Bp
  set LN := 1 / R₀ ^ 2 + 4 * Real.pi * Rmax * Lp
  set K₁ := Nmax * (648 / R₀) + 18 * LN
  set K₂ := 4 * Real.pi * Rmax ^ 2 * Lρ
  refine ⟨max K₁ K₂, by positivity, fun r hr u v ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀ hr.1
  have hsqrt : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀
  have hexp_μ₀ : Real.exp (-μ₀) = Real.sqrt L₀ / R₀ := exp_neg_init_mu hL₀ hR₀
  let τ : ℝ → ℝ := fun x ↦ r * Real.exp (-max x μ₀) / Real.sqrt L₀
  have hτ_le : ∀ x, τ x ≤ T := fun x ↦ by
    have hexp_le : Real.exp (-max x μ₀) ≤ Real.sqrt L₀ / R₀ := by
      rw [← hexp_μ₀]
      exact Real.exp_le_exp.mpr (neg_le_neg (le_max_right x μ₀))
    calc r * Real.exp (-max x μ₀) / Real.sqrt L₀
        ≤ r * (Real.sqrt L₀ / R₀) / Real.sqrt L₀ := by gcongr
      _ = r / R₀ := by field_simp [hsqrt.ne', hR₀.ne']
      _ ≤ Rmax / R₀ := by
          gcongr
          exact hr.2
  have hτ_lip : |τ u.1 - τ v.1| ≤ T * ‖u - v‖ := by
    have hdiff : τ u.1 - τ v.1 =
        (r / Real.sqrt L₀) * (Real.exp (-max u.1 μ₀) - Real.exp (-max v.1 μ₀)) := by
      dsimp only [τ]
      ring
    have hexp_lip : |Real.exp (-max u.1 μ₀) - Real.exp (-max v.1 μ₀)| ≤
        (Real.sqrt L₀ / R₀) * |u.1 - v.1| := by
      rw [← hexp_μ₀]
      have h1 := abs_exp_sub_exp_le_of_le (neg_le_neg (le_max_right u.1 μ₀))
        (neg_le_neg (le_max_right v.1 μ₀))
      have h2 : |-max u.1 μ₀ - -max v.1 μ₀| ≤ |u.1 - v.1| := by
        rw [show -max u.1 μ₀ - -max v.1 μ₀ = -(max u.1 μ₀ - max v.1 μ₀) by ring, abs_neg]
        exact abs_max_sub_max_right_le u.1 v.1 μ₀
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    rw [hdiff, abs_mul, abs_of_pos (div_pos hr_pos hsqrt)]
    calc (r / Real.sqrt L₀) * |Real.exp (-max u.1 μ₀) - Real.exp (-max v.1 μ₀)|
        ≤ (r / Real.sqrt L₀) * ((Real.sqrt L₀ / R₀) * |u.1 - v.1|) := by gcongr
      _ = (r / R₀) * |u.1 - v.1| := by field_simp [hsqrt.ne', hR₀.ne']
      _ ≤ (Rmax / R₀) * ‖u - v‖ := by
          gcongr
          exacts [hr.2, norm_fst_le (u - v)]
  set Ar := Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4)
  have hAr_nn : 0 ≤ Ar := by positivity
  have hAr_le : Ar ≤ A₀ := by
    dsimp only [Ar, A₀]
    gcongr
    exact hr.1
  have hρ_lip : |polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
      polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r| ≤ Lρ * ‖u - v‖ := by
    rw [polytropicRhoZeroHalf_one_eq_poly hL₀ _ hr_pos,
      polytropicRhoZeroHalf_one_eq_poly hL₀ _ hr_pos, ← mul_sub, abs_mul, abs_of_nonneg hAr_nn]
    calc Ar * |rhoPolyClamped (τ u.1) - rhoPolyClamped (τ v.1)|
        ≤ A₀ * ((T ^ 4 + T ^ 2) * |τ u.1 - τ v.1|) :=
          mul_le_mul hAr_le (abs_rhoPolyClamped_sub_le hT_ge (hτ_le u.1) (hτ_le v.1))
            (abs_nonneg _) hA₀_nn
      _ ≤ A₀ * ((T ^ 4 + T ^ 2) * (T * ‖u - v‖)) := by gcongr
      _ = Lρ * ‖u - v‖ := by
          dsimp only [Lρ]
          ring
  have hp_lip : |polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
      polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r| ≤ Lp * ‖u - v‖ := by
    rw [polytropicPressZeroHalf_one_eq_poly hL₀ _ hr_pos,
      polytropicPressZeroHalf_one_eq_poly hL₀ _ hr_pos, ← mul_sub, abs_mul, abs_of_nonneg hAr_nn]
    calc Ar * |pressPolyClamped (τ u.1) - pressPolyClamped (τ v.1)|
        ≤ A₀ * ((T ^ 4 / 4 + T ^ 2 / 2 + 1 / 4) * |τ u.1 - τ v.1|) :=
          mul_le_mul hAr_le (abs_pressPolyClamped_sub_le hT_ge (hτ_le u.1) (hτ_le v.1))
            (abs_nonneg _) hA₀_nn
      _ ≤ A₀ * ((T ^ 4 / 4 + T ^ 2 / 2 + 1 / 4) * (T * ‖u - v‖)) := by gcongr
      _ = Lp * ‖u - v‖ := by
          dsimp only [Lp]
          ring
  have hp_le : polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r ≤ Bp := by
    rw [polytropicPressZeroHalf_one_eq_poly hL₀ _ hr_pos]
    obtain ⟨hp0, hpB⟩ := pressPolyClamped_le hT_ge (hτ_le u.1)
    exact mul_le_mul hAr_le hpB hp0 hA₀_nn
  set mu := min (max u.2 0) Rmax
  set mv := min (max v.2 0) Rmax
  have hmu_nn : 0 ≤ mu := le_min (le_max_right _ _) hRmax_pos.le
  have hmu_le : mu ≤ Rmax := min_le_right _ _
  have hm_lip : |mu - mv| ≤ ‖u - v‖ :=
    (abs_min_sub_min_right_le _ _ Rmax).trans
      ((abs_max_sub_max_right_le u.2 v.2 0).trans (norm_snd_le (u - v)))
  set Nu := mu / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r
  set Nv := mv / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r
  have hp_nn_u := polytropicPressZeroHalf_nonneg 1 hL₀.le (fun _ ↦ max u.1 μ₀) hr_pos.le
  have hNu_nn : 0 ≤ Nu := by
    dsimp only [Nu]
    positivity
  have hNu_le : Nu ≤ Nmax := by
    dsimp only [Nu, Nmax]
    have h1 : mu / r ^ 2 ≤ Rmax / R₀ ^ 2 := by
      gcongr
      exact hr.1
    have h2 : 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r ≤
        4 * Real.pi * Rmax * Bp :=
      mul_le_mul (by
        gcongr
        exact hr.2) hp_le hp_nn_u (by positivity)
    linarith
  have hN_lip : |Nu - Nv| ≤ LN * ‖u - v‖ := by
    have hsplit : Nu - Nv = (mu - mv) / r ^ 2 +
        4 * Real.pi * r * (polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
          polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r) := by
      dsimp only [Nu, Nv]
      ring
    have h1 : |mu - mv| / r ^ 2 ≤ ‖u - v‖ / R₀ ^ 2 := by
      gcongr
      exact hr.1
    have h2 : 4 * Real.pi * r * |polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
        polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r| ≤
        4 * Real.pi * Rmax * (Lp * ‖u - v‖) :=
      mul_le_mul (by
        gcongr
        exact hr.2) hp_lip (abs_nonneg _) (by positivity)
    calc |Nu - Nv|
        ≤ |(mu - mv) / r ^ 2| + |4 * Real.pi * r *
            (polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
              polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r)| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ = |mu - mv| / r ^ 2 + 4 * Real.pi * r *
            |polytropicPressZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
              polytropicPressZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r| := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hr_pos), abs_mul,
            abs_of_pos (by positivity : 0 < 4 * Real.pi * r)]
      _ ≤ ‖u - v‖ / R₀ ^ 2 + 4 * Real.pi * Rmax * (Lp * ‖u - v‖) := add_le_add h1 h2
      _ = LN * ‖u - v‖ := by
          dsimp only [LN]
          ring
  set wu := max (1 - 2 * u.2 / r) (1 / 18)
  set wv := max (1 - 2 * v.2 / r) (1 / 18)
  have hwu_ge : (1 / 18 : ℝ) ≤ wu := le_max_right _ _
  have hwv_ge : (1 / 18 : ℝ) ≤ wv := le_max_right _ _
  have hwu_pos : 0 < wu := lt_of_lt_of_le (by norm_num) hwu_ge
  have hwv_pos : 0 < wv := lt_of_lt_of_le (by norm_num) hwv_ge
  have hinv_wv : wv⁻¹ ≤ 18 := by
    rw [inv_le_comm₀ hwv_pos (by norm_num)]
    linarith
  have hinv_lip : |wu⁻¹ - wv⁻¹| ≤ (648 / R₀) * ‖u - v‖ := by
    have hdiff : wu⁻¹ - wv⁻¹ = (wv - wu) / (wu * wv) := by field_simp [hwu_pos.ne', hwv_pos.ne']
    have hprod_ge : (1 / 324 : ℝ) ≤ wu * wv := by nlinarith
    have hw_lip : |wv - wu| ≤ (2 / R₀) * ‖u - v‖ := by
      rw [abs_sub_comm]
      calc |wu - wv|
          ≤ |(1 - 2 * u.2 / r) - (1 - 2 * v.2 / r)| := abs_max_sub_max_right_le _ _ _
        _ = (2 / r) * |u.2 - v.2| := by
            rw [show (1 - 2 * u.2 / r) - (1 - 2 * v.2 / r) = -(2 / r * (u.2 - v.2)) by ring,
              abs_neg, abs_mul, abs_of_pos (div_pos zero_lt_two hr_pos)]
        _ ≤ (2 / R₀) * ‖u - v‖ := by
            gcongr
            exacts [hr.1, norm_snd_le (u - v)]
    rw [hdiff, abs_div, abs_of_pos (mul_pos hwu_pos hwv_pos)]
    exact (div_le_div₀ (by positivity) hw_lip (by norm_num) hprod_ge).trans_eq (by ring)
  have hcomp1 : |Nu / wu - Nv / wv| ≤ K₁ * ‖u - v‖ := by
    have hsplit : Nu / wu - Nv / wv = Nu * (wu⁻¹ - wv⁻¹) + (Nu - Nv) * wv⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    calc |Nu / wu - Nv / wv|
        ≤ |Nu * (wu⁻¹ - wv⁻¹)| + |(Nu - Nv) * wv⁻¹| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ = Nu * |wu⁻¹ - wv⁻¹| + |Nu - Nv| * wv⁻¹ := by
          rw [abs_mul, abs_of_nonneg hNu_nn, abs_mul, abs_of_pos (inv_pos.mpr hwv_pos)]
      _ ≤ Nmax * ((648 / R₀) * ‖u - v‖) + (LN * ‖u - v‖) * 18 :=
          add_le_add (mul_le_mul hNu_le hinv_lip (abs_nonneg _) (by linarith))
            (mul_le_mul hN_lip hinv_wv (inv_pos.mpr hwv_pos).le (by positivity))
      _ = K₁ * ‖u - v‖ := by
          dsimp only [K₁]
          ring
  have hcomp2 : |4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
      4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r| ≤
      K₂ * ‖u - v‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi * r ^ 2)]
    calc 4 * Real.pi * r ^ 2 * |polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max u.1 μ₀) r -
          polytropicRhoZeroHalf 1 L₀ (fun _ ↦ max v.1 μ₀) r|
        ≤ 4 * Real.pi * Rmax ^ 2 * (Lρ * ‖u - v‖) :=
          mul_le_mul (by
            gcongr
            exact hr.2) hρ_lip (abs_nonneg _) (by positivity)
      _ = K₂ * ‖u - v‖ := by
          dsimp only [K₂]
          ring
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, shellOdeField_def]
  exact max_le (hcomp1.trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (norm_nonneg _)))
    (hcomp2.trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (norm_nonneg _)))

end ClampedVectorField

/-! ### 2. A Priori Compactness Bootstrap on `[R₀, Rmax]` -/

section CompactnessBootstrap

private theorem pos_of_gt_criticalAngularMomentum {M₀ L₀ : ℝ}
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) : 0 < L₀ := by
  rw [criticalAngularMomentum_def] at hL₀
  nlinarith [sq_nonneg M₀]

private theorem init_mu_eq_half_log {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    -(1 / 2) * Real.log (L₀ / (innerShellRadius M₀ L₀) ^ 2) =
      (1 / 2) * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀) := by
  have hspec : (1 - 2 * M₀ / innerShellRadius M₀ L₀) *
      (L₀ / (innerShellRadius M₀ L₀) ^ 2) = 1 := by
    simpa [vacuumPhotonEq_iff] using innerShellRadius_spec hM₀ hL₀
  rw [eq_inv_of_mul_eq_one_right hspec, Real.log_inv]
  ring

private theorem hasDerivWithinAt_fst {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt f v s r) : HasDerivWithinAt (fun x ↦ (f x).1) v.1 s r :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r h

private theorem hasDerivWithinAt_snd {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt f v s r) : HasDerivWithinAt (fun x ↦ (f x).2) v.2 s r :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt r h

private theorem hasDerivAt_fst {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {r : ℝ} (h : HasDerivAt f v r) :
    HasDerivAt (fun x ↦ (f x).1) v.1 r :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r h

private theorem hasDerivAt_snd {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {r : ℝ} (h : HasDerivAt f v r) :
    HasDerivAt (fun x ↦ (f x).2) v.2 r :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r h

private theorem hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') r := by
  have h1 := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hf
  have h2 := (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hg
  exact ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ Prod.ext (by simp) (by simp))).congr_deriv (by simp)

private theorem einstein12_alg {s m ρ E : ℝ} (hs : s ≠ 0) (hE : E = 1 - 2 * m / s)
    (hw : 1 - 2 * m / s ≠ 0) :
    E * (2 * s * ((4 * Real.pi * s * ρ - m / s ^ 2) / (1 - 2 * m / s)) - 1) + 1 =
      8 * Real.pi * s ^ 2 * ρ := by
  have h1 : ∀ w : ℝ, w ≠ 0 →
      w * (2 * s * ((4 * Real.pi * s * ρ - m / s ^ 2) / w) - 1) + 1 =
        2 * s * (4 * Real.pi * s * ρ - m / s ^ 2) - w + 1 := fun w hne ↦ by field_simp [hne]
  rw [hE, h1 _ hw]
  field_simp [hs]
  ring

private theorem einstein22_alg {s m p E : ℝ} (hs : s ≠ 0) (hE : E = 1 - 2 * m / s)
    (hw : 1 - 2 * m / s ≠ 0) :
    E * (2 * s * ((m / s ^ 2 + 4 * Real.pi * s * p) / (1 - 2 * m / s)) + 1) - 1 =
      8 * Real.pi * s ^ 2 * p := by
  have h1 : ∀ w : ℝ, w ≠ 0 →
      w * (2 * s * ((m / s ^ 2 + 4 * Real.pi * s * p) / w) + 1) - 1 =
        2 * s * (m / s ^ 2 + 4 * Real.pi * s * p) + w - 1 := fun w hne ↦ by field_simp [hne]
  rw [hE, h1 _ hw]
  field_simp [hs]
  ring

private theorem continuousOn_polytropicRho_press {L₀ a b : ℝ} (hL₀ : 0 < L₀) (ha : 0 < a)
    {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc a b)) :
    ContinuousOn (polytropicRhoZeroHalf 1 L₀ μ) (Icc a b) ∧
      ContinuousOn (polytropicPressZeroHalf 1 L₀ μ) (Icc a b) := by
  have hr4_ne : ∀ r ∈ Icc a b, r ^ 4 ≠ 0 := fun r hr ↦ pow_ne_zero 4 (lt_of_lt_of_le ha hr.1).ne'
  have hpre : ContinuousOn (fun r ↦ Real.pi ^ 2 * ((Real.sqrt L₀) ^ 5 / r ^ 4)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 4) hr4_ne)
  have hτ : ContinuousOn (fun r ↦ r * Real.exp (-μ r) / Real.sqrt L₀) (Icc a b) :=
    (continuousOn_id.mul (Real.continuous_exp.comp_continuousOn hμ.neg)).div_const _
  have hρp : Continuous rhoPolyClamped := by
    rw [funext rhoPolyClamped_def]
    fun_prop
  have hpp : Continuous pressPolyClamped := by
    rw [funext pressPolyClamped_def]
    fun_prop
  exact ⟨(hpre.mul (hρp.comp_continuousOn hτ)).congr fun r hr ↦
      polytropicRhoZeroHalf_one_eq_poly hL₀ μ (lt_of_lt_of_le ha hr.1),
    (hpre.mul (hpp.comp_continuousOn hτ)).congr fun r hr ↦
      polytropicPressZeroHalf_one_eq_poly hL₀ μ (lt_of_lt_of_le ha hr.1)⟩

private theorem shellOdeField_nonneg {L₀ R₀ Rmax r : ℝ} (hL₀ : 0 < L₀) (hR₀ : 0 < R₀)
    (hRmax : R₀ ≤ Rmax) (hr : r ∈ Icc R₀ Rmax) (u : ℝ × ℝ) :
    0 ≤ (shellOdeField L₀ R₀ Rmax r u).1 ∧ 0 ≤ (shellOdeField L₀ R₀ Rmax r u).2 := by
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀ hr.1
  have hm_nn : 0 ≤ min (max u.2 0) Rmax := le_min (le_max_right _ _) (lt_of_lt_of_le hR₀ hRmax).le
  have hp_nn := polytropicPressZeroHalf_nonneg 1 hL₀.le
    (fun _ ↦ max u.1 (-(1 / 2) * Real.log (L₀ / R₀ ^ 2))) hr_pos.le
  have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀.le
    (fun _ ↦ max u.1 (-(1 / 2) * Real.log (L₀ / R₀ ^ 2))) hr_pos.le
  have hw_pos : 0 < max (1 - 2 * u.2 / r) (1 / 18 : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [shellOdeField_def]
  exact ⟨by positivity, by positivity⟩

private theorem shellOdeField_eq_unclamped {L₀ R₀ Rmax r : ℝ} {u : ℝ × ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ Rmax)
    (hu1 : -(1 / 2) * Real.log (L₀ / R₀ ^ 2) ≤ u.1)
    (hu2_nn : 0 ≤ u.2) (hu2_bnd : 2 * u.2 / r ≤ 17 / 18) :
    shellOdeField L₀ R₀ Rmax r u =
      ((u.2 / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (fun _ ↦ u.1) r) /
          (1 - 2 * u.2 / r),
        4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (fun _ ↦ u.1) r) := by
  have hu2_lt_r : u.2 ≤ r := by linarith [(div_le_iff₀ hr_pos).mp hu2_bnd]
  rw [shellOdeField_def]
  simp only [max_eq_left hu1, max_eq_left hu2_nn, min_eq_left (hu2_lt_r.trans hr_le),
    max_eq_left (by linarith : (1 / 18 : ℝ) ≤ 1 - 2 * u.2 / r)]

private theorem hasDerivAt_lam_of_mass {m ρ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hw : 0 < 1 - 2 * m s / s) (hm : HasDerivAt m (4 * Real.pi * s ^ 2 * ρ s) s) :
    HasDerivAt (fun t ↦ -(1 / 2) * Real.log (1 - 2 * m t / t))
      ((4 * Real.pi * s * ρ s - m s / s ^ 2) / (1 - 2 * m s / s)) s := by
  have hquot : HasDerivAt (fun t ↦ 2 * m t / t)
      (((2 * (4 * Real.pi * s ^ 2 * ρ s)) * s - (2 * m s) * 1) / s ^ 2) s :=
    (hm.const_mul 2).div (hasDerivAt_id s) hs.ne'
  have hinner : HasDerivAt (fun t ↦ 1 - 2 * m t / t)
      (0 - (((2 * (4 * Real.pi * s ^ 2 * ρ s)) * s - (2 * m s) * 1) / s ^ 2)) s :=
    (hasDerivAt_const s (1 : ℝ)).sub hquot
  refine ((hinner.log hw.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  field_simp [hs.ne', hw.ne']
  ring

private theorem hasDerivWithinAt_lam_of_mass {m ρ : ℝ → ℝ} {U : Set ℝ} {s : ℝ} (hs : 0 < s)
    (hw : 0 < 1 - 2 * m s / s)
    (hm : HasDerivWithinAt m (4 * Real.pi * s ^ 2 * ρ s) U s) :
    HasDerivWithinAt (fun t ↦ -(1 / 2) * Real.log (1 - 2 * m t / t))
      ((4 * Real.pi * s * ρ s - m s / s ^ 2) / (1 - 2 * m s / s)) U s := by
  have hquot : HasDerivWithinAt (fun t ↦ 2 * m t / t)
      (((2 * (4 * Real.pi * s ^ 2 * ρ s)) * s - (2 * m s) * 1) / s ^ 2) U s :=
    (hm.const_mul 2).div (hasDerivWithinAt_id s U) hs.ne'
  have hinner : HasDerivWithinAt (fun t ↦ 1 - 2 * m t / t)
      (0 - (((2 * (4 * Real.pi * s ^ 2 * ρ s)) * s - (2 * m s) * 1) / s ^ 2)) U s :=
    (hasDerivWithinAt_const s U (1 : ℝ)).sub hquot
  refine ((hinner.log hw.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  field_simp [hs.ne', hw.ne']
  ring

private theorem local_compactness_of_le_seventeen_eighteenths
    {M₀ L₀ Rmax R₁ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : criticalAngularMomentum M₀ 1 < L₀)
    (hR₁_ge : innerShellRadius M₀ L₀ ≤ R₁) (hR₁_le : R₁ ≤ Rmax)
    (hbnd17 : ∀ s ∈ Icc (innerShellRadius M₀ L₀) R₁,
      2 * (ODE.nonautFlow (shellOdeField L₀ (innerShellRadius M₀ L₀) Rmax)
        (innerShellRadius M₀ L₀) Rmax (innerShellRadius M₀ L₀)
        (-(1 / 2) * Real.log (L₀ / (innerShellRadius M₀ L₀) ^ 2), M₀) s).2 / s ≤ 17 / 18) :
    let R₀ := innerShellRadius M₀ L₀
    let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
    let γ := ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀)
    (∀ s ∈ Icc R₀ Rmax, μ₀ ≤ (γ s).1 ∧ M₀ ≤ (γ s).2 ∧
      (γ s).2 = hawkingMass M₀ R₀ (polytropicRhoZeroHalf 1 L₀ (fun t ↦ (γ t).1)) s) ∧
    (∀ r ∈ Icc R₀ R₁, 2 * (γ r).2 / r < 8 / 9) := by
  intro R₀ μ₀ γ
  let μ_loc := fun s ↦ (γ s).1
  let m_loc := fun s ↦ (γ s).2
  let lam_loc := fun s ↦ -(1 / 2) * Real.log (1 - 2 * m_loc s / s)
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_gt3 : 3 * M₀ < R₀ := by
    simpa only [photonSphereRadius_def] using innerShellRadius_gt_photonSphere hM₀ hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hRmax : R₀ ≤ Rmax := hR₁_ge.trans hR₁_le
  have hR₀_mem : R₀ ∈ Icc R₀ Rmax := left_mem_Icc.mpr hRmax
  have hF_cont := continuousOn_shellOdeField (Rmax := Rmax) hL₀_pos hR₀_pos
  obtain ⟨K, _, hF_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax
  have hγ_init : γ R₀ = (μ₀, M₀) := ODE.nonautFlow_init _ hR₀_mem (μ₀, M₀)
  have hγ_cont : ContinuousOn γ (Icc R₀ Rmax) :=
    ODE.continuousOn_nonautFlow hR₀_mem hF_cont hF_lip (μ₀, M₀)
  have hμ_cont_all : ContinuousOn μ_loc (Icc R₀ Rmax) := continuous_fst.comp_continuousOn hγ_cont
  have hm_cont_all : ContinuousOn m_loc (Icc R₀ Rmax) := continuous_snd.comp_continuousOn hγ_cont
  have hγ_deriv : ∀ s ∈ Ioo R₀ Rmax, HasDerivAt γ (shellOdeField L₀ R₀ Rmax s (γ s)) s :=
    fun s hs ↦ ODE.hasDerivAt_nonautFlow hR₀_mem hF_cont hF_lip (μ₀, M₀) hs
  have hμ_mono : MonotoneOn μ_loc (Icc R₀ Rmax) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hμ_cont_all
      (fun s hs ↦ (hasDerivAt_fst (hγ_deriv s (by rwa [interior_Icc] at hs))).hasDerivWithinAt)
      (fun s hs ↦ (shellOdeField_nonneg hL₀_pos hR₀_pos hRmax
        (Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)) (γ s)).1)
  have hm_mono : MonotoneOn m_loc (Icc R₀ Rmax) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hm_cont_all
      (fun s hs ↦ (hasDerivAt_snd (hγ_deriv s (by rwa [interior_Icc] at hs))).hasDerivWithinAt)
      (fun s hs ↦ (shellOdeField_nonneg hL₀_pos hR₀_pos hRmax
        (Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)) (γ s)).2)
  have hμ_ge : ∀ s ∈ Icc R₀ Rmax, μ₀ ≤ μ_loc s := fun s hs ↦ by
    have h0 : μ_loc R₀ = μ₀ := congrArg Prod.fst hγ_init
    exact h0 ▸ hμ_mono hR₀_mem hs hs.1
  have hm_ge : ∀ s ∈ Icc R₀ Rmax, M₀ ≤ m_loc s := fun s hs ↦ by
    have h0 : m_loc R₀ = M₀ := congrArg Prod.snd hγ_init
    exact h0 ▸ hm_mono hR₀_mem hs hs.1
  let ρ_loc := polytropicRhoZeroHalf 1 L₀ μ_loc
  let p_loc := polytropicPressZeroHalf 1 L₀ μ_loc
  let pT_loc := polytropicTangPressZeroHalf 1 L₀ μ_loc
  have hF2_eq : ∀ s ∈ Icc R₀ Rmax,
      (shellOdeField L₀ R₀ Rmax s (γ s)).2 = 4 * Real.pi * s ^ 2 * ρ_loc s := fun s hs ↦ by
    rw [shellOdeField_def]
    dsimp only [ρ_loc]
    exact congrArg (4 * Real.pi * s ^ 2 * ·)
      (polytropicRhoZeroHalf_congr_pt (max_eq_left (hμ_ge s hs)))
  have hm_eq_hawk : ∀ s ∈ Icc R₀ Rmax, m_loc s = hawkingMass M₀ R₀ ρ_loc s := fun s hs ↦ by
    have hint_eq := congrArg Prod.snd
      (ODE.nonautFlow_eq_integral hR₀_mem hF_cont hF_lip (μ₀, M₀) hs)
    have hcomp_cont : ContinuousOn (fun t ↦ shellOdeField L₀ R₀ Rmax t (γ t)) (Icc R₀ Rmax) :=
      hF_cont.comp (continuousOn_id.prodMk hγ_cont) fun t ht ↦ ⟨ht, mem_univ _⟩
    have hint_prod : IntervalIntegrable (fun t ↦ shellOdeField L₀ R₀ Rmax t (γ t)) volume R₀ s :=
      (hcomp_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hsnd_int : (∫ t in R₀..s, shellOdeField L₀ R₀ Rmax t (γ t)).2 =
        ∫ t in R₀..s, (shellOdeField L₀ R₀ Rmax t (γ t)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint_prod).symm
    have hcongr : ∫ t in R₀..s, (shellOdeField L₀ R₀ Rmax t (γ t)).2 =
        4 * Real.pi * ∫ t in R₀..s, t ^ 2 * ρ_loc t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hs.1] at ht
      rw [hF2_eq t ⟨ht.1, ht.2.trans hs.2⟩]
      ring
    dsimp only [m_loc]
    rw [hint_eq, Prod.snd_add, hsnd_int, hcongr, hawkingMass_def]
  have hsub_cc : Icc R₀ R₁ ⊆ Icc R₀ Rmax := Icc_subset_Icc_right hR₁_le
  have hsub_oo : Ioo R₀ R₁ ⊆ Ioo R₀ Rmax := Ioo_subset_Ioo_right hR₁_le
  obtain ⟨hρ_cont, hp_cont⟩ := continuousOn_polytropicRho_press hL₀_pos hR₀_pos
    (hμ_cont_all.mono hsub_cc)
  have hw_pos : ∀ s ∈ Icc R₀ R₁, 0 < 1 - 2 * m_loc s / s := fun s hs ↦ by linarith [hbnd17 s hs]
  have hexp_lam : ∀ s ∈ Icc R₀ R₁, Real.exp (-2 * lam_loc s) = 1 - 2 * m_loc s / s := fun s hs ↦ by
    dsimp only [lam_loc]
    rw [show -2 * (-(1 / 2) * Real.log (1 - 2 * m_loc s / s)) =
      Real.log (1 - 2 * m_loc s / s) by ring, Real.exp_log (hw_pos s hs)]
  let μ' : ℝ → ℝ := fun s ↦ (m_loc s / s ^ 2 + 4 * Real.pi * s * p_loc s) / (1 - 2 * m_loc s / s)
  let lam' : ℝ → ℝ := fun s ↦ (4 * Real.pi * s * ρ_loc s - m_loc s / s ^ 2) / (1 - 2 * m_loc s / s)
  have hs_ne : ∀ s ∈ Icc R₀ R₁, s ≠ 0 := fun s hs ↦ (lt_of_lt_of_le hR₀_pos hs.1).ne'
  have hs2_ne : ∀ s ∈ Icc R₀ R₁, s ^ 2 ≠ 0 := fun s hs ↦ pow_ne_zero 2 (hs_ne s hs)
  have hw_cont : ContinuousOn (fun s ↦ 1 - 2 * m_loc s / s) (Icc R₀ R₁) :=
    continuousOn_const.sub
      ((continuousOn_const.mul (hm_cont_all.mono hsub_cc)).div continuousOn_id hs_ne)
  have hμ'_cont : ContinuousOn μ' (Icc R₀ R₁) :=
    (((hm_cont_all.mono hsub_cc).div (continuousOn_pow 2) hs2_ne).add
      ((continuousOn_const.mul continuousOn_id).mul hp_cont)).div hw_cont
      fun s hs ↦ (hw_pos s hs).ne'
  have hlam_cont : ContinuousOn lam_loc (Icc R₀ R₁) :=
    continuousOn_const.mul (hw_cont.log fun s hs ↦ (hw_pos s hs).ne')
  have hμ_deriv_oo : ∀ s ∈ Ioo R₀ R₁, HasDerivAt μ_loc (μ' s) s := fun s hs ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hcl := shellOdeField_eq_unclamped (lt_of_lt_of_le hR₀_pos hs_cc.1) (hs_cc.2.trans hR₁_le)
      (hμ_ge s (hsub_cc hs_cc)) (le_trans hM₀ (hm_ge s (hsub_cc hs_cc))) (hbnd17 s hs_cc)
    have hd := hasDerivAt_fst (hγ_deriv s (hsub_oo hs))
    rw [hcl] at hd
    exact hd.congr_deriv (by
      dsimp only [μ', p_loc]
      rw [polytropicPressZeroHalf_congr_pt (μ₁ := fun _ ↦ μ_loc s) (μ₂ := μ_loc) rfl])
  have hm_deriv_oo : ∀ s ∈ Ioo R₀ R₁, HasDerivAt m_loc (4 * Real.pi * s ^ 2 * ρ_loc s) s :=
    fun s hs ↦ by
      have hd := hasDerivAt_snd (hγ_deriv s (hsub_oo hs))
      rwa [hF2_eq s (hsub_cc (Ioo_subset_Icc_self hs))] at hd
  have hlam_deriv_oo : ∀ s ∈ Ioo R₀ R₁, HasDerivAt lam_loc (lam' s) s := fun s hs ↦
    hasDerivAt_lam_of_mass (lt_trans hR₀_pos hs.1) (hw_pos s (Ioo_subset_Icc_self hs))
      (hm_deriv_oo s hs)
  have hee12_cc : ∀ s ∈ Icc R₀ R₁,
      Real.exp (-2 * lam_loc s) * (2 * s * lam' s - 1) + 1 = 8 * Real.pi * s ^ 2 * ρ_loc s :=
    fun s hs ↦ einstein12_alg (hs_ne s hs) (hexp_lam s hs) (hw_pos s hs).ne'
  have hee22_cc : ∀ s ∈ Icc R₀ R₁,
      Real.exp (-2 * lam_loc s) * (2 * s * μ' s + 1) - 1 = 8 * Real.pi * s ^ 2 * p_loc s :=
    fun s hs ↦ einstein22_alg (hs_ne s hs) (hexp_lam s hs) (hw_pos s hs).ne'
  have hμ'_diff_oo : ∀ s ∈ Ioo R₀ R₁, DifferentiableAt ℝ μ' s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have hp_d := differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos hs_pos
      (hμ_deriv_oo s hs).differentiableAt
    have hm_d := (hm_deriv_oo s hs).differentiableAt
    have hw_d : DifferentiableAt ℝ (fun t ↦ 1 - 2 * m_loc t / t) s :=
      (differentiableAt_const 1).sub ((hm_d.const_mul 2).div differentiableAt_id hs_pos.ne')
    exact ((hm_d.div (differentiableAt_pow 2) (pow_ne_zero 2 hs_pos.ne')).add
      ((differentiableAt_id.const_mul (4 * Real.pi)).mul hp_d)).div hw_d
      (hw_pos s (Ioo_subset_Icc_self hs)).ne'
  have hdμ_eq : ∀ s ∈ Ioo R₀ R₁, deriv μ_loc =ᶠ[𝓝 s] μ' := fun s hs ↦ by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using (hμ_deriv_oo t ht).deriv
  have hderiv_oo : ∀ s ∈ Ioo R₀ R₁,
      HasDerivAt μ_loc (μ' s) s ∧ HasDerivAt μ' (deriv (deriv μ_loc) s) s ∧
        HasDerivAt lam_loc (lam' s) s := fun s hs ↦
    ⟨hμ_deriv_oo s hs,
      ((hμ'_diff_oo s hs).congr_of_eventuallyEq (hdμ_eq s hs)).hasDerivAt.congr_of_eventuallyEq
        (hdμ_eq s hs).symm,
      hlam_deriv_oo s hs⟩
  have hee4_oo : ∀ s ∈ Ioo R₀ R₁,
      deriv (deriv μ_loc) s + (μ' s - lam' s) * (μ' s + 1 / s) =
        8 * Real.pi * pT_loc s * Real.exp (2 * lam_loc s) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    have h12 : einsteinEq12 lam_loc ρ_loc s := by
      rw [einsteinEq12_iff, (hlam_deriv_oo s hs).deriv]
      exact hee12_cc s (Ioo_subset_Icc_self hs)
    have h22_ev : ∀ᶠ t in 𝓝 s, einsteinEq22 μ_loc lam_loc p_loc t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      rw [einsteinEq22_iff, (hμ_deriv_oo t ht).deriv]
      exact hee22_cc t (Ioo_subset_Icc_self ht)
    have h4 := einsteinEq4_of_reduced_and_tov hs_pos.ne'
      ((hμ'_diff_oo s hs).congr_of_eventuallyEq (hdμ_eq s hs))
      (hlam_deriv_oo s hs).differentiableAt
      (differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos hs_pos
        (hμ_deriv_oo s hs).differentiableAt)
      h12 h22_ev
      (tov_polytropicZeroHalf zero_lt_one hL₀_pos hs_pos (hμ_deriv_oo s hs).differentiableAt)
    rwa [einsteinEq4_iff, (hμ_deriv_oo s hs).deriv, (hlam_deriv_oo s hs).deriv] at h4
  have hlam0 : Real.exp (-2 * lam_loc R₀) = 1 - 2 * M₀ / R₀ := by
    rw [hexp_lam R₀ (left_mem_Icc.mpr hR₁_ge), show m_loc R₀ = M₀ from congrArg Prod.snd hγ_init]
  have hp0 : p_loc R₀ = 0 := by
    refine polytropicPressZeroHalf_eq_zero_of_le ?_
    have hμ0 : μ_loc R₀ = μ₀ := congrArg Prod.fst hγ_init
    rw [hμ0, mul_one, exp_neg_init_mu hL₀_pos hR₀_pos, mul_div_cancel₀ _ hR₀_pos.ne']
  have hcomp_hawk := andreasson_compactness_bound hM₀ hR₀_gt3 hR₁_ge
    (hμ_cont_all.mono hsub_cc) hμ'_cont hlam_cont hderiv_oo hρ_cont hee12_cc hee22_cc hee4_oo
    hlam0 hp0
    (fun s hs ↦ polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le μ_loc (lt_of_lt_of_le hR₀_pos hs.1).le)
    (fun s hs ↦ polytropicPressZeroHalf_nonneg 1 hL₀_pos.le μ_loc (lt_of_lt_of_le hR₀_pos hs.1).le)
    (fun s _ ↦ (polytropicPressZeroHalf_add_two_mul_tang 1 L₀ μ_loc s).le)
  refine ⟨fun s hs ↦ ⟨hμ_ge s hs, hm_ge s hs, hm_eq_hawk s hs⟩, fun r hr ↦ ?_⟩
  change 2 * m_loc r / r < 8 / 9
  rw [hm_eq_hawk r (hsub_cc hr)]
  exact hcomp_hawk r hr

private theorem local_flow_unclamped_and_compactness {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hRmax : innerShellRadius M₀ L₀ ≤ Rmax) :
    let R₀ := innerShellRadius M₀ L₀
    let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
    let γ := ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀)
    (∀ s ∈ Icc R₀ Rmax, μ₀ ≤ (γ s).1 ∧ M₀ ≤ (γ s).2 ∧
      (γ s).2 = hawkingMass M₀ R₀ (polytropicRhoZeroHalf 1 L₀ (fun t ↦ (γ t).1)) s) ∧
    (∀ r ∈ Icc R₀ Rmax, 2 * (γ r).2 / r < 8 / 9) := by
  set R₀ := innerShellRadius M₀ L₀
  set μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  set γ := ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀)
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_gt3 : 3 * M₀ < R₀ := by
    simpa only [photonSphereRadius_def] using innerShellRadius_gt_photonSphere hM₀ hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hR₀_mem : R₀ ∈ Icc R₀ Rmax := left_mem_Icc.mpr hRmax
  have hF_cont := continuousOn_shellOdeField (Rmax := Rmax) hL₀_pos hR₀_pos
  obtain ⟨K, _, hF_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax
  have hγ_init : γ R₀ = (μ₀, M₀) := ODE.nonautFlow_init _ hR₀_mem (μ₀, M₀)
  have hm_cont : ContinuousOn (fun s ↦ (γ s).2) (Icc R₀ Rmax) :=
    continuous_snd.comp_continuousOn (ODE.continuousOn_nonautFlow hR₀_mem hF_cont hF_lip (μ₀, M₀))
  have hq_cont : ContinuousOn (fun r ↦ 2 * (γ r).2 / r) (Icc R₀ Rmax) :=
    (continuousOn_const.mul hm_cont).div continuousOn_id
      fun r hr ↦ (lt_of_lt_of_le hR₀_pos hr.1).ne'
  have hlt17 : ∀ r ∈ Icc R₀ Rmax, 2 * (γ r).2 / r < 17 / 18 := by
    by_contra! hbad
    obtain ⟨r₁, hr₁_mem, hr₁_ge⟩ := hbad
    let S : Set ℝ := {r ∈ Icc R₀ Rmax | 17 / 18 ≤ 2 * (γ r).2 / r}
    have hS_ne : S.Nonempty := ⟨r₁, hr₁_mem, hr₁_ge⟩
    have hS_bdd : BddBelow S := ⟨R₀, fun r hr ↦ hr.1.1⟩
    have hS_closed : IsClosed S :=
      hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set r_star := sInf S
    have hr_star_S : r_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hr_star_cc : r_star ∈ Icc R₀ Rmax := hr_star_S.1
    have hr_star_ge17 : 17 / 18 ≤ 2 * (γ r_star).2 / r_star := hr_star_S.2
    have hq_R₀ : 2 * (γ R₀).2 / R₀ < 17 / 18 := by
      rw [show (γ R₀).2 = M₀ from congrArg Prod.snd hγ_init]
      have h23 : 2 * M₀ / R₀ < 2 / 3 := by
        rw [div_lt_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      linarith
    have hR₀_lt_star : R₀ < r_star := by
      rcases eq_or_lt_of_le hr_star_cc.1 with hEq | hlt
      · exfalso
        rw [← hEq] at hr_star_ge17
        linarith
      · exact hlt
    have hlt_before : ∀ s ∈ Ico R₀ r_star, 2 * (γ s).2 / s < 17 / 18 := fun s hs ↦ by
      by_contra! hge
      exact not_le.mpr hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hr_star_cc.2⟩, hge⟩)
    have hr_star_le17 : 2 * (γ r_star).2 / r_star ≤ 17 / 18 := by
      by_contra! hgt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hq_cont r_star hr_star_cc)
        (2 * (γ r_star).2 / r_star - 17 / 18) (sub_pos.mpr hgt)
      set s := max R₀ (r_star - δ / 2)
      have hs_Ico : s ∈ Ico R₀ r_star := ⟨le_max_left _ _, max_lt hR₀_lt_star (by linarith)⟩
      have hdist : dist s r_star < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ico.2)]
        linarith [le_max_right R₀ (r_star - δ / 2)]
      have hclose := hδ ⟨hs_Ico.1, hs_Ico.2.le.trans hr_star_cc.2⟩ hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1, hlt_before s hs_Ico]
    have hle_on_star : ∀ s ∈ Icc R₀ r_star, 2 * (γ s).2 / s ≤ 17 / 18 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hr_star_le17
      · exact (hlt_before s ⟨hs.1, hlt⟩).le
    have hlt89 := (local_compactness_of_le_seventeen_eighteenths hM₀ hL₀ hr_star_cc.1 hr_star_cc.2
      hle_on_star).2 r_star (right_mem_Icc.mpr hr_star_cc.1)
    linarith
  exact local_compactness_of_le_seventeen_eighteenths hM₀ hL₀ hRmax le_rfl
    fun s hs ↦ (hlt17 s hs).le

end CompactnessBootstrap

/-! ### 3. Global Exterior Shell Solution, Regularity, Einstein System, and Uniqueness -/

section GlobalShellSolution

/-- Global radial metric potential `μ(r)` on `[R₀, ∞)` for the `(k = 0, l = 1 / 2, E₀ = 1)`
massless Einstein–Vlasov shell starting at `R₀ = innerShellRadius M₀ L₀`. -/
noncomputable def shellMuSol (M₀ L₀ : ℝ) (r : ℝ) : ℝ :=
  let R₀ := innerShellRadius M₀ L₀
  let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  (ODE.nonautFlow (shellOdeField L₀ R₀ (max R₀ r)) R₀ (max R₀ r) R₀ (μ₀, M₀) r).1

theorem shellMuSol_def (M₀ L₀ r : ℝ) :
    shellMuSol M₀ L₀ r =
      let R₀ := innerShellRadius M₀ L₀
      let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
      (ODE.nonautFlow (shellOdeField L₀ R₀ (max R₀ r)) R₀ (max R₀ r) R₀ (μ₀, M₀) r).1 := by rfl

/-- Global Hawking mass profile `m(r)` on `[R₀, ∞)` for the `(k = 0, l = 1 / 2, E₀ = 1)`
massless Einstein–Vlasov shell starting at `R₀ = innerShellRadius M₀ L₀`. -/
noncomputable def shellMassSol (M₀ L₀ : ℝ) (r : ℝ) : ℝ :=
  let R₀ := innerShellRadius M₀ L₀
  let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  (ODE.nonautFlow (shellOdeField L₀ R₀ (max R₀ r)) R₀ (max R₀ r) R₀ (μ₀, M₀) r).2

theorem shellMassSol_def (M₀ L₀ r : ℝ) :
    shellMassSol M₀ L₀ r =
      let R₀ := innerShellRadius M₀ L₀
      let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
      (ODE.nonautFlow (shellOdeField L₀ R₀ (max R₀ r)) R₀ (max R₀ r) R₀ (μ₀, M₀) r).2 := by rfl

/-- Global radial metric potential `λ(r) = -(1 / 2) log(1 - 2 m(r) / r)` on `[R₀, ∞)` for the
`(k = 0, l = 1 / 2, E₀ = 1)` massless Einstein–Vlasov shell. -/
noncomputable def shellLamSol (M₀ L₀ : ℝ) (r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - 2 * shellMassSol M₀ L₀ r / r)

theorem shellLamSol_def (M₀ L₀ r : ℝ) :
    shellLamSol M₀ L₀ r = -(1 / 2) * Real.log (1 - 2 * shellMassSol M₀ L₀ r / r) := by rfl

private theorem nonautFlow_shellOdeField_restrict {M₀ L₀ Rmax₁ Rmax₂ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀)
    (hRmax₁ : innerShellRadius M₀ L₀ ≤ Rmax₁) (h12 : Rmax₁ ≤ Rmax₂) :
    let R₀ := innerShellRadius M₀ L₀
    let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
    EqOn (ODE.nonautFlow (shellOdeField L₀ R₀ Rmax₂) R₀ Rmax₂ R₀ (μ₀, M₀))
      (ODE.nonautFlow (shellOdeField L₀ R₀ Rmax₁) R₀ Rmax₁ R₀ (μ₀, M₀)) (Icc R₀ Rmax₁) := by
  intro R₀ μ₀
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hRmax₂ : R₀ ≤ Rmax₂ := hRmax₁.trans h12
  have hR₀_mem₁ : R₀ ∈ Icc R₀ Rmax₁ := left_mem_Icc.mpr hRmax₁
  have hR₀_mem₂ : R₀ ∈ Icc R₀ Rmax₂ := left_mem_Icc.mpr hRmax₂
  have hF₁_cont := continuousOn_shellOdeField (Rmax := Rmax₁) hL₀_pos hR₀_pos
  obtain ⟨K₁, _, hF₁_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax₁
  have hF₂_cont := continuousOn_shellOdeField (Rmax := Rmax₂) hL₀_pos hR₀_pos
  obtain ⟨K₂, _, hF₂_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax₂
  obtain ⟨hglob₂, hbnd₂⟩ := local_flow_unclamped_and_compactness hM₀ hL₀ hRmax₂
  set γ₂ := ODE.nonautFlow (shellOdeField L₀ R₀ Rmax₂) R₀ Rmax₂ R₀ (μ₀, M₀)
  refine ODE.eq_nonautFlow_of_hasDerivAt hR₀_mem₁ hF₁_cont hF₁_lip
    ((ODE.continuousOn_nonautFlow hR₀_mem₂ hF₂_cont hF₂_lip (μ₀, M₀)).mono
      (Icc_subset_Icc_right h12))
    (ODE.nonautFlow_init _ hR₀_mem₂ (μ₀, M₀)) (fun s hs ↦ ?_)
  have hs₂ : s ∈ Ioo R₀ Rmax₂ := ⟨hs.1, hs.2.trans_le h12⟩
  have hs₂_cc : s ∈ Icc R₀ Rmax₂ := Ioo_subset_Icc_self hs₂
  have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
  have hbnd17 : 2 * (γ₂ s).2 / s ≤ 17 / 18 := by linarith [hbnd₂ s hs₂_cc]
  have hd₂ := ODE.hasDerivAt_nonautFlow hR₀_mem₂ hF₂_cont hF₂_lip (μ₀, M₀) hs₂
  have heq_field : shellOdeField L₀ R₀ Rmax₂ s (γ₂ s) = shellOdeField L₀ R₀ Rmax₁ s (γ₂ s) := by
    rw [shellOdeField_eq_unclamped hs_pos hs₂_cc.2 (hglob₂ s hs₂_cc).1
      (le_trans hM₀ (hglob₂ s hs₂_cc).2.1) hbnd17,
      shellOdeField_eq_unclamped hs_pos hs.2.le (hglob₂ s hs₂_cc).1
      (le_trans hM₀ (hglob₂ s hs₂_cc).2.1) hbnd17]
  rwa [heq_field] at hd₂

private theorem shellSol_eq_local_flow {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hRmax : innerShellRadius M₀ L₀ ≤ Rmax) :
    let R₀ := innerShellRadius M₀ L₀
    let μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
    ∀ r ∈ Icc R₀ Rmax,
      shellMuSol M₀ L₀ r = (ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀) r).1 ∧
        shellMassSol M₀ L₀ r =
          (ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀) r).2 := by
  intro R₀ μ₀ r hr
  have hpatch := nonautFlow_shellOdeField_restrict hM₀ hL₀ (le_max_left R₀ r)
    (max_le hRmax hr.2) ⟨hr.1, le_max_right R₀ r⟩
  rw [shellMuSol_def, shellMassSol_def]
  exact ⟨congrArg Prod.fst hpatch.symm, congrArg Prod.snd hpatch.symm⟩

/-- Initial condition `shellMassSol M₀ L₀ R₀ = M₀` at the inner shell radius `R₀`. -/
@[simp, grind =]
theorem shellMassSol_init (M₀ L₀ : ℝ) :
    shellMassSol M₀ L₀ (innerShellRadius M₀ L₀) = M₀ := by
  rw [shellMassSol_def]
  exact congrArg Prod.snd (ODE.nonautFlow_init _ ⟨le_rfl, le_max_left _ _⟩ _)

/-- Logarithmic form of `shellMuSol M₀ L₀ R₀` at the inner shell radius `R₀`. -/
theorem shellMuSol_init_log_div (M₀ L₀ : ℝ) :
    shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) =
      -(1 / 2) * Real.log (L₀ / (innerShellRadius M₀ L₀) ^ 2) := by
  rw [shellMuSol_def]
  exact congrArg Prod.fst (ODE.nonautFlow_init _ ⟨le_rfl, le_max_left _ _⟩ _)

/-- Schwarzschild vacuum matching `shellMuSol M₀ L₀ R₀ = (1 / 2) log(1 - 2 M₀ / R₀)` at `R₀`. -/
theorem shellMuSol_init {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) =
      (1 / 2) * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀) := by
  rw [shellMuSol_init_log_div, init_mu_eq_half_log hM₀ hL₀]

/-- Initial condition `shellLamSol M₀ L₀ R₀ = -(1 / 2) log(1 - 2 M₀ / R₀)` at `R₀`. -/
@[simp, grind =]
theorem shellLamSol_init (M₀ L₀ : ℝ) :
    shellLamSol M₀ L₀ (innerShellRadius M₀ L₀) =
      -(1 / 2) * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀) := by
  rw [shellLamSol_def, shellMassSol_init]

/-- Vacuum sum relation `μ(R₀) + λ(R₀) = 0` at the inner shell radius `R₀`. -/
theorem shellMuSol_add_shellLamSol_init {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) + shellLamSol M₀ L₀ (innerShellRadius M₀ L₀) = 0 := by
  rw [shellMuSol_init hM₀ hL₀, shellLamSol_init]
  ring

/-- Exponential metric matching `e^{2 μ(R₀)} = 1 - 2 M₀ / R₀` at `R₀`. -/
theorem exp_two_mul_shellMuSol_init {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    Real.exp (2 * shellMuSol M₀ L₀ (innerShellRadius M₀ L₀)) =
      1 - 2 * M₀ / innerShellRadius M₀ L₀ := by
  have h1m_pos : 0 < 1 - 2 * M₀ / innerShellRadius M₀ L₀ := by
    rw [sub_pos, div_lt_one (innerShellRadius_pos hM₀ hL₀)]
    exact two_mul_lt_innerShellRadius hM₀ hL₀
  rw [shellMuSol_init hM₀ hL₀,
    show 2 * (1 / 2 * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀)) =
      Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀) by ring,
    Real.exp_log h1m_pos]

/-- Exponential metric matching `e^{-2 λ(R₀)} = 1 - 2 M₀ / R₀` at `R₀`. -/
theorem exp_neg_two_mul_shellLamSol_init {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    Real.exp (-2 * shellLamSol M₀ L₀ (innerShellRadius M₀ L₀)) =
      1 - 2 * M₀ / innerShellRadius M₀ L₀ := by
  have h1m_pos : 0 < 1 - 2 * M₀ / innerShellRadius M₀ L₀ := by
    rw [sub_pos, div_lt_one (innerShellRadius_pos hM₀ hL₀)]
    exact two_mul_lt_innerShellRadius hM₀ hL₀
  rw [shellLamSol_init,
    show -2 * (-(1 / 2) * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀)) =
      Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀) by ring,
    Real.exp_log h1m_pos]

/-- Vanishing of the logarithmic shell variable `γ(R₀) = 0` at the inner shell radius `R₀`. -/
@[simp, grind =]
theorem gammaExponent_shellMuSol_init (M₀ L₀ : ℝ) :
    gammaExponent (shellMuSol M₀ L₀) L₀ (innerShellRadius M₀ L₀) = 0 := by
  rw [gammaExponent_def, shellMuSol_init_log_div]
  ring

/-- Global Andréasson compactness bound `2 m(r) / r < 8 / 9` for all `r ≥ R₀`. -/
theorem shellMassSol_compactness_lt {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    ∀ r ≥ innerShellRadius M₀ L₀, 2 * shellMassSol M₀ L₀ r / r < 8 / 9 := by
  intro r hr
  rw [(shellSol_eq_local_flow hM₀ hL₀ hr r (right_mem_Icc.mpr hr)).2]
  exact (local_flow_unclamped_and_compactness hM₀ hL₀ hr).2 r (right_mem_Icc.mpr hr)

/-- Global Hawking mass relation `e^{-2 λ(r)} = 1 - 2 m(r) / r` for all `r ≥ R₀`. -/
theorem exp_neg_two_mul_shellLamSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    Real.exp (-2 * shellLamSol M₀ L₀ r) = 1 - 2 * shellMassSol M₀ L₀ r / r := by
  have hpos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr]
  rw [shellLamSol_def,
    show -2 * (-(1 / 2) * Real.log (1 - 2 * shellMassSol M₀ L₀ r / r)) =
      Real.log (1 - 2 * shellMassSol M₀ L₀ r / r) by ring,
    Real.exp_log hpos]

/-- Lower bound `M₀ ≤ m(r)` for all `r ≥ R₀`. -/
theorem shellMassSol_ge_M₀ {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    M₀ ≤ shellMassSol M₀ L₀ r := by
  rw [(shellSol_eq_local_flow hM₀ hL₀ hr r (right_mem_Icc.mpr hr)).2]
  exact (local_flow_unclamped_and_compactness hM₀ hL₀ hr).1 r (right_mem_Icc.mpr hr) |>.2.1

/-- Lower bound `μ(R₀) ≤ μ(r)` for all `r ≥ R₀`. -/
theorem shellMuSol_ge_init {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) ≤ shellMuSol M₀ L₀ r := by
  rw [shellMuSol_init_log_div, (shellSol_eq_local_flow hM₀ hL₀ hr r (right_mem_Icc.mpr hr)).1]
  exact (local_flow_unclamped_and_compactness hM₀ hL₀ hr).1 r (right_mem_Icc.mpr hr) |>.1

/-- Exact Hawking mass representation `m(r) = hawkingMass M₀ R₀ ρ(r)` for all `r ≥ R₀`. -/
theorem shellMassSol_eq_hawkingMass {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    shellMassSol M₀ L₀ r =
      hawkingMass M₀ (innerShellRadius M₀ L₀)
        (polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀)) r := by
  have hpatch := shellSol_eq_local_flow hM₀ hL₀ hr
  have hm_eq := (local_flow_unclamped_and_compactness hM₀ hL₀ hr).1 r (right_mem_Icc.mpr hr) |>.2.2
  rw [(hpatch r (right_mem_Icc.mpr hr)).2, hm_eq, hawkingMass_def, hawkingMass_def]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr] at hs
  exact congrArg (s ^ 2 * ·)
    (polytropicRhoZeroHalf_congr_pt (μ₂ := shellMuSol M₀ L₀) (hpatch s hs).1.symm)

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' R₀ r : ℝ}
    (hd : HasDerivWithinAt f f' (Icc R₀ (r + 1)) r) :
    HasDerivWithinAt f f' (Ici R₀) r := by
  have heq_set : Icc R₀ (r + 1) = Iic (r + 1) ∩ Ici R₀ := by
    ext x
    simp [and_comm]
  rw [hasDerivWithinAt_iff_tendsto] at hd ⊢
  rwa [heq_set, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)))] at hd

private theorem hasDerivWithinAt_shellSol_pair {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    HasDerivWithinAt (shellMuSol M₀ L₀)
      ((shellMassSol M₀ L₀ r / r ^ 2 +
          4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) /
        (1 - 2 * shellMassSol M₀ L₀ r / r))
      (Ici (innerShellRadius M₀ L₀)) r ∧
    HasDerivWithinAt (shellMassSol M₀ L₀)
      (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r)
      (Ici (innerShellRadius M₀ L₀)) r := by
  set R₀ := innerShellRadius M₀ L₀
  set μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hRmax : R₀ ≤ r + 1 := by linarith
  have hR₀_mem : R₀ ∈ Icc R₀ (r + 1) := left_mem_Icc.mpr hRmax
  have hr_mem : r ∈ Icc R₀ (r + 1) := ⟨hr, by linarith⟩
  have hF_cont := continuousOn_shellOdeField (Rmax := r + 1) hL₀_pos hR₀_pos
  obtain ⟨K, _, hF_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax
  have hpatch := shellSol_eq_local_flow hM₀ hL₀ hRmax
  obtain ⟨hglob, hbnd⟩ := local_flow_unclamped_and_compactness hM₀ hL₀ hRmax
  have hd_pair := ODE.hasDerivWithinAt_nonautFlow hR₀_mem hF_cont hF_lip (μ₀, M₀) hr_mem
  have hcl := shellOdeField_eq_unclamped (lt_of_lt_of_le hR₀_pos hr) hr_mem.2 (hglob r hr_mem).1
    (le_trans hM₀ (hglob r hr_mem).2.1) (by linarith [hbnd r hr_mem])
  rw [hcl] at hd_pair
  have hd₁ := ((hasDerivWithinAt_fst hd_pair).congr (fun s hs ↦ (hpatch s hs).1)
    (hpatch r hr_mem).1).congr_deriv (by
      rw [← (hpatch r hr_mem).2,
        polytropicPressZeroHalf_congr_pt (μ₂ := shellMuSol M₀ L₀) (hpatch r hr_mem).1.symm])
  have hd₂ := ((hasDerivWithinAt_snd hd_pair).congr (fun s hs ↦ (hpatch s hs).2)
    (hpatch r hr_mem).2).congr_deriv (by
      rw [polytropicRhoZeroHalf_congr_pt (μ₂ := shellMuSol M₀ L₀) (hpatch r hr_mem).1.symm])
  exact ⟨hasDerivWithinAt_Ici_of_Icc hd₁, hasDerivWithinAt_Ici_of_Icc hd₂⟩

/-- Within-ray derivative `m'(r) = 4π r² ρ(r)` on `[R₀, ∞)` at every `r ≥ R₀`. -/
theorem hasDerivWithinAt_shellMassSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    HasDerivWithinAt (shellMassSol M₀ L₀)
      (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r)
      (Ici (innerShellRadius M₀ L₀)) r :=
  (hasDerivWithinAt_shellSol_pair hM₀ hL₀ hr).2

/-- Interior derivative `m'(r) = 4π r² ρ(r)` at every `r > R₀`. -/
theorem hasDerivAt_shellMassSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ < r) :
    HasDerivAt (shellMassSol M₀ L₀)
      (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) r :=
  (hasDerivWithinAt_shellMassSol hM₀ hL₀ hr.le).hasDerivAt (Ici_mem_nhds hr)

/-- Within-ray derivative `μ'(r) = (m(r) / r² + 4π r p(r)) / (1 - 2 m(r) / r)` on `[R₀, ∞)` at
every `r ≥ R₀`. -/
theorem hasDerivWithinAt_shellMuSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    HasDerivWithinAt (shellMuSol M₀ L₀)
      ((shellMassSol M₀ L₀ r / r ^ 2 +
          4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) /
        (1 - 2 * shellMassSol M₀ L₀ r / r))
      (Ici (innerShellRadius M₀ L₀)) r :=
  (hasDerivWithinAt_shellSol_pair hM₀ hL₀ hr).1

/-- Interior derivative `μ'(r) = (m(r) / r² + 4π r p(r)) / (1 - 2 m(r) / r)` at every `r > R₀`. -/
theorem hasDerivAt_shellMuSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ < r) :
    HasDerivAt (shellMuSol M₀ L₀)
      ((shellMassSol M₀ L₀ r / r ^ 2 +
          4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) /
        (1 - 2 * shellMassSol M₀ L₀ r / r)) r :=
  (hasDerivWithinAt_shellMuSol hM₀ hL₀ hr.le).hasDerivAt (Ici_mem_nhds hr)

/-- Within-ray derivative `λ'(r) = (4π r ρ(r) - m(r) / r²) / (1 - 2 m(r) / r)` on `[R₀, ∞)` at
every `r ≥ R₀`. -/
theorem hasDerivWithinAt_shellLamSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    HasDerivWithinAt (shellLamSol M₀ L₀)
      ((4 * Real.pi * r * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r -
          shellMassSol M₀ L₀ r / r ^ 2) /
        (1 - 2 * shellMassSol M₀ L₀ r / r))
      (Ici (innerShellRadius M₀ L₀)) r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr]
  rw [funext (shellLamSol_def M₀ L₀)]
  exact hasDerivWithinAt_lam_of_mass hr_pos hw_pos (hasDerivWithinAt_shellMassSol hM₀ hL₀ hr)

/-- Interior derivative `λ'(r) = (4π r ρ(r) - m(r) / r²) / (1 - 2 m(r) / r)` at every `r > R₀`. -/
theorem hasDerivAt_shellLamSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ < r) :
    HasDerivAt (shellLamSol M₀ L₀)
      ((4 * Real.pi * r * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r -
          shellMassSol M₀ L₀ r / r ^ 2) /
        (1 - 2 * shellMassSol M₀ L₀ r / r)) r :=
  (hasDerivWithinAt_shellLamSol hM₀ hL₀ hr.le).hasDerivAt (Ici_mem_nhds hr)

/-- Continuity of `shellMassSol M₀ L₀` on `[R₀, ∞)`. -/
theorem continuousOn_shellMassSol {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    ContinuousOn (shellMassSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) :=
  fun _ hr ↦ (hasDerivWithinAt_shellMassSol hM₀ hL₀ hr).continuousWithinAt

/-- Continuity of `shellMuSol M₀ L₀` on `[R₀, ∞)`. -/
theorem continuousOn_shellMuSol {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    ContinuousOn (shellMuSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) :=
  fun _ hr ↦ (hasDerivWithinAt_shellMuSol hM₀ hL₀ hr).continuousWithinAt

/-- Continuity of `shellLamSol M₀ L₀` on `[R₀, ∞)`. -/
theorem continuousOn_shellLamSol {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    ContinuousOn (shellLamSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) :=
  fun _ hr ↦ (hasDerivWithinAt_shellLamSol hM₀ hL₀ hr).continuousWithinAt

/-- Monotonicity of `shellMassSol M₀ L₀` on `[R₀, ∞)`. -/
theorem monotoneOn_shellMassSol {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    MonotoneOn (shellMassSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) := by
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_pos : 0 < innerShellRadius M₀ L₀ := innerShellRadius_pos hM₀ hL₀
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (continuousOn_shellMassSol hM₀ hL₀)
    (fun s hs ↦ (hasDerivAt_shellMassSol hM₀ hL₀ (by rwa [interior_Ici] at hs)).hasDerivWithinAt)
    (fun s hs ↦ ?_)
  rw [interior_Ici] at hs
  have hs_pos : 0 < s := lt_trans hR₀_pos hs
  have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le (shellMuSol M₀ L₀) hs_pos.le
  positivity

/-- Monotonicity of `shellMuSol M₀ L₀` on `[R₀, ∞)`. -/
theorem monotoneOn_shellMuSol {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    MonotoneOn (shellMuSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) := by
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_pos : 0 < innerShellRadius M₀ L₀ := innerShellRadius_pos hM₀ hL₀
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (continuousOn_shellMuSol hM₀ hL₀)
    (fun s hs ↦ (hasDerivAt_shellMuSol hM₀ hL₀ (by rwa [interior_Ici] at hs)).hasDerivWithinAt)
    (fun s hs ↦ ?_)
  rw [interior_Ici] at hs
  have hs_pos : 0 < s := lt_trans hR₀_pos hs
  have hm_nn : 0 ≤ shellMassSol M₀ L₀ s := le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hL₀ hs.le)
  have hp_nn := polytropicPressZeroHalf_nonneg 1 hL₀_pos.le (shellMuSol M₀ L₀) hs_pos.le
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ s / s := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ s hs.le]
  positivity

/-- First radial Einstein equation in within-ray derivative form on `[R₀, ∞)` (including `R₀`). -/
theorem einsteinEq12_within_shellSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    Real.exp (-2 * shellLamSol M₀ L₀ r) *
        (2 * r * derivWithin (shellLamSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) r - 1) + 1 =
      8 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr]
  rw [(hasDerivWithinAt_shellLamSol hM₀ hL₀ hr).derivWithin
    (uniqueDiffOn_Ici (innerShellRadius M₀ L₀) r hr)]
  exact einstein12_alg hr_pos.ne' (exp_neg_two_mul_shellLamSol hM₀ hL₀ hr) hw_pos.ne'

/-- Second radial Einstein equation in within-ray derivative form on `[R₀, ∞)` (including `R₀`). -/
theorem einsteinEq22_within_shellSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    Real.exp (-2 * shellLamSol M₀ L₀ r) *
        (2 * r * derivWithin (shellMuSol M₀ L₀) (Ici (innerShellRadius M₀ L₀)) r + 1) - 1 =
      8 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr]
  rw [(hasDerivWithinAt_shellMuSol hM₀ hL₀ hr).derivWithin
    (uniqueDiffOn_Ici (innerShellRadius M₀ L₀) r hr)]
  exact einstein22_alg hr_pos.ne' (exp_neg_two_mul_shellLamSol hM₀ hL₀ hr) hw_pos.ne'

/-- First radial Einstein equation `einsteinEq12` for `(shellLamSol, ρ)` on `(R₀, ∞)`. -/
theorem einsteinEq12_shellSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : r ∈ Ioi (innerShellRadius M₀ L₀)) :
    einsteinEq12 (shellLamSol M₀ L₀) (polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀)) r := by
  have hr_pos : 0 < r := lt_trans (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr.le]
  rw [einsteinEq12_iff, (hasDerivAt_shellLamSol hM₀ hL₀ hr).deriv]
  exact einstein12_alg hr_pos.ne' (exp_neg_two_mul_shellLamSol hM₀ hL₀ hr.le) hw_pos.ne'

/-- Second radial Einstein equation `einsteinEq22` for `(shellMuSol, shellLamSol, p)` on
`(R₀, ∞)`. -/
theorem einsteinEq22_shellSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : r ∈ Ioi (innerShellRadius M₀ L₀)) :
    einsteinEq22 (shellMuSol M₀ L₀) (shellLamSol M₀ L₀)
      (polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀)) r := by
  have hr_pos : 0 < r := lt_trans (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr.le]
  rw [einsteinEq22_iff, (hasDerivAt_shellMuSol hM₀ hL₀ hr).deriv]
  exact einstein22_alg hr_pos.ne' (exp_neg_two_mul_shellLamSol hM₀ hL₀ hr.le) hw_pos.ne'

/-- Angular Einstein equation `einsteinEq4` for `(shellMuSol, shellLamSol, p_T)` on `(R₀, ∞)`. -/
theorem einsteinEq4_shellSol {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : r ∈ Ioi (innerShellRadius M₀ L₀)) :
    einsteinEq4 (shellMuSol M₀ L₀) (shellLamSol M₀ L₀)
      (polytropicTangPressZeroHalf 1 L₀ (shellMuSol M₀ L₀)) r := by
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hr_pos : 0 < r := lt_trans (innerShellRadius_pos hM₀ hL₀) hr
  have hw_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r / r := by
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr.le]
  have hμ_diff := (hasDerivAt_shellMuSol hM₀ hL₀ hr).differentiableAt
  have hm_diff := (hasDerivAt_shellMassSol hM₀ hL₀ hr).differentiableAt
  have hp_diff := differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos hr_pos hμ_diff
  have hw_diff : DifferentiableAt ℝ (fun s ↦ 1 - 2 * shellMassSol M₀ L₀ s / s) r :=
    (differentiableAt_const 1).sub ((hm_diff.const_mul 2).div differentiableAt_id hr_pos.ne')
  have hformula_diff : DifferentiableAt ℝ
      (fun s ↦ (shellMassSol M₀ L₀ s / s ^ 2 +
          4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) /
        (1 - 2 * shellMassSol M₀ L₀ s / s)) r :=
    ((hm_diff.div (differentiableAt_pow 2) (pow_ne_zero 2 hr_pos.ne')).add
      ((differentiableAt_id.const_mul (4 * Real.pi)).mul hp_diff)).div hw_diff hw_pos.ne'
  have hdμ_ev : deriv (shellMuSol M₀ L₀) =ᶠ[𝓝 r]
      fun s ↦ (shellMassSol M₀ L₀ s / s ^ 2 +
          4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) /
        (1 - 2 * shellMassSol M₀ L₀ s / s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hasDerivAt_shellMuSol hM₀ hL₀ hs).deriv
  have hee22_ev : ∀ᶠ s in 𝓝 r, einsteinEq22 (shellMuSol M₀ L₀) (shellLamSol M₀ L₀)
      (polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀)) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using einsteinEq22_shellSol hM₀ hL₀ hs
  exact einsteinEq4_of_reduced_and_tov hr_pos.ne' (hformula_diff.congr_of_eventuallyEq hdμ_ev)
    (hasDerivAt_shellLamSol hM₀ hL₀ hr).differentiableAt hp_diff
    (einsteinEq12_shellSol hM₀ hL₀ hr) hee22_ev
    (tov_polytropicZeroHalf zero_lt_one hL₀_pos hr_pos hμ_diff)

/-- **Uniqueness of the exterior Einstein–Vlasov shell solution**: any solution `(μ, m)` of the
untruncated `(k = 0, l = 1 / 2, E₀ = 1)` radial ODE system on `[R₀, Rmax]` matching the vacuum
initial data at `R₀` and satisfying `2 m(r) / r < 8 / 9` coincides identically with
`(shellMuSol M₀ L₀, shellMassSol M₀ L₀)`. -/
theorem shellSol_unique {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hRmax : innerShellRadius M₀ L₀ ≤ Rmax)
    {μ m : ℝ → ℝ}
    (hμ_cont : ContinuousOn μ (Icc (innerShellRadius M₀ L₀) Rmax))
    (hm_cont : ContinuousOn m (Icc (innerShellRadius M₀ L₀) Rmax))
    (hμ_init : μ (innerShellRadius M₀ L₀) =
      (1 / 2) * Real.log (1 - 2 * M₀ / innerShellRadius M₀ L₀))
    (hm_init : m (innerShellRadius M₀ L₀) = M₀)
    (hbnd : ∀ r ∈ Icc (innerShellRadius M₀ L₀) Rmax, 2 * m r / r < 8 / 9)
    (hμ_deriv : ∀ r ∈ Ioo (innerShellRadius M₀ L₀) Rmax,
      HasDerivAt μ
        ((m r / r ^ 2 + 4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ μ r) /
          (1 - 2 * m r / r)) r)
    (hm_deriv : ∀ r ∈ Ioo (innerShellRadius M₀ L₀) Rmax,
      HasDerivAt m (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ μ r) r) :
    ∀ r ∈ Icc (innerShellRadius M₀ L₀) Rmax,
      μ r = shellMuSol M₀ L₀ r ∧ m r = shellMassSol M₀ L₀ r := by
  set R₀ := innerShellRadius M₀ L₀
  set μ₀ := -(1 / 2) * Real.log (L₀ / R₀ ^ 2)
  have hL₀_pos : 0 < L₀ := pos_of_gt_criticalAngularMomentum hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hR₀_mem : R₀ ∈ Icc R₀ Rmax := left_mem_Icc.mpr hRmax
  have hF_cont := continuousOn_shellOdeField (Rmax := Rmax) hL₀_pos hR₀_pos
  obtain ⟨K, _, hF_lip⟩ := lipschitz_shellOdeField hL₀_pos hR₀_pos hRmax
  have hm_mono : MonotoneOn m (Icc R₀ Rmax) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hm_cont
      (fun s hs ↦ (hm_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
        have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le μ hs_pos.le
        positivity)
  have hm_nn : ∀ s ∈ Icc R₀ Rmax, 0 ≤ m s := fun s hs ↦
    le_trans hM₀ (hm_init ▸ hm_mono hR₀_mem hs hs.1)
  have hμ_mono : MonotoneOn μ (Icc R₀ Rmax) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc R₀ Rmax) hμ_cont
      (fun s hs ↦ (hμ_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hs_cc := Ioo_subset_Icc_self hs
        have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
        have hms_nn : 0 ≤ m s := hm_nn s hs_cc
        have hps_nn := polytropicPressZeroHalf_nonneg 1 hL₀_pos.le μ hs_pos.le
        have hws_pos : 0 < 1 - 2 * m s / s := by linarith [hbnd s hs_cc]
        positivity)
  have hμ_init' : μ R₀ = μ₀ := by rw [hμ_init, ← init_mu_eq_half_log hM₀ hL₀]
  have hμ_ge : ∀ s ∈ Icc R₀ Rmax, μ₀ ≤ μ s := fun s hs ↦
    hμ_init' ▸ hμ_mono hR₀_mem hs hs.1
  have heq_flow : EqOn (fun s ↦ (μ s, m s))
      (ODE.nonautFlow (shellOdeField L₀ R₀ Rmax) R₀ Rmax R₀ (μ₀, M₀)) (Icc R₀ Rmax) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt hR₀_mem hF_cont hF_lip
      (hμ_cont.prodMk hm_cont) (Prod.ext hμ_init' hm_init) (fun s hs ↦ ?_)
    have hs_cc := Ioo_subset_Icc_self hs
    have hcl := shellOdeField_eq_unclamped (u := (μ s, m s)) (lt_trans hR₀_pos hs.1) hs_cc.2
      (hμ_ge s hs_cc) (hm_nn s hs_cc) (by linarith [hbnd s hs_cc])
    rw [hcl]
    exact hasDerivAt_prodMk
      ((hμ_deriv s hs).congr_deriv (by
        rw [polytropicPressZeroHalf_congr_pt (μ₁ := μ) (μ₂ := fun _ ↦ μ s) rfl]))
      ((hm_deriv s hs).congr_deriv (by
        rw [polytropicRhoZeroHalf_congr_pt (μ₁ := μ) (μ₂ := fun _ ↦ μ s) rfl]))
  intro r hr
  have h1 := heq_flow hr
  obtain ⟨h2μ, h2m⟩ := shellSol_eq_local_flow hM₀ hL₀ hRmax r hr
  exact ⟨(congrArg Prod.fst h1).trans h2μ.symm, (congrArg Prod.snd h1).trans h2m.symm⟩

end GlobalShellSolution

end Papers.arxiv_2102_08170
