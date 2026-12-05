module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ben-Naim, P. L. Krapivsky, "Monotonicity
   in the averaging process", arXiv:2109.06984 (v1), https://arxiv.org/abs/2109.06984, DOI:
   https://doi.org/10.1088/1751-8121/ac354f. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06984.AveragingProcess
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dispersion Relations, Extremal Selection, and Subleading Asymptotics

Formalization of Section 3 (`\eqref{alpha}`, `\eqref{alpha-nu}`, `\eqref{nu-star}`,
`\eqref{MV-tails}`), Appendix A (`\eqref{alpha-nu-p}`, `\eqref{alpha-max}`), and Appendix B
(`\eqref{w-t}`, `\eqref{alpha-t}`) of E. Ben-Naim and P. L. Krapivsky, *Monotonicity in the
averaging process* (`arXiv:2109.06984v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_06984.dispersionAlpha`, `nuStar`, `alphaStar`,
  `rpow_neg_solves_tail_iff`, `strictConcaveOn_dispersionAlpha`,
  `dispersionAlpha_le_alphaStar`, `dispersionAlpha_eq_alphaStar_iff`: pure averaging dispersion
  relation and unique extremal selection.
- `Papers.arxiv_2109_06984.crossoverScalePos`, `crossoverScaleNeg`, and tail inequalities:
  asymmetry `ν_* < 5 - 4 α_* < 4` and tail-matching crossover scales `V_±(t)`.
- `Papers.arxiv_2109_06984.partialDispersionAlpha`, `partialNuStar`, `partialAlphaStar`:
  partial averaging dispersion relation, maximization for `p ∈ (0, 1)`, specialization at
  `p = 1/2`, monotonicity, and boundary limits `p → 0⁺`, `p → 1⁻`.
- `Papers.arxiv_2109_06984.subleadingAlpha`, `subleadingMonotonicAnsatz`,
  `neg_deriv_log_subleadingMonotonicAnsatz`: Bramson / Ebert–van Saarloos subleading correction.

## Source correspondence

- `\eqref{alpha}`, `\eqref{alpha-nu}`, `\eqref{nu-star}`, `\eqref{MV-tails}`
  (`monotonicity.tex:84, 291, 298, 355`), Appendix A (`646-676`), Appendix B (`690, 704`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06984

open Filter Topology

/-! ### Pure Averaging Dispersion Relation and Extremal Selection -/

/-- Dispersion relation `α(ν) = (5 - ν) / 4 - 2^{1 - ν}` governing algebraic tails
`𝒱(V) ~ V^{-ν}` of monotonic agents (`\eqref{alpha-nu}`). -/
@[expose] noncomputable def dispersionAlpha (ν : ℝ) : ℝ := (5 - ν) / 4 - (2 : ℝ) ^ (1 - ν)

/-- Pointwise evaluation of `dispersionAlpha`. -/
@[simp] theorem dispersionAlpha_apply (ν : ℝ) :
    dispersionAlpha ν = (5 - ν) / 4 - (2 : ℝ) ^ (1 - ν) := rfl

/-- An algebraic ansatz `𝒱(V) = V^{-ν}` satisfies the large-`V` asymptotic equation
`(V / 4) 𝒱'(V) + (5 / 4 - α) 𝒱(V) = 2 𝒱(2 V)` for `V > 0` if and only if
`α = dispersionAlpha ν` (`\eqref{MV-tail-eq}`, `\eqref{alpha-nu}`). -/
theorem rpow_neg_solves_tail_iff {V : ℝ} (hV : 0 < V) (ν α : ℝ) :
    (V / 4) * deriv (fun x : ℝ ↦ x ^ (-ν)) V + (5 / 4 - α) * V ^ (-ν) =
      2 * (2 * V) ^ (-ν) ↔ α = dispersionAlpha ν := by
  rw [(Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hV.ne')).deriv]
  have hVpow : V * V ^ (-ν - 1) = V ^ (-ν) := by
    calc V * V ^ (-ν - 1) = V ^ (1 : ℝ) * V ^ (-ν - 1) := by rw [Real.rpow_one]
      _ = V ^ (1 + (-ν - 1)) := (Real.rpow_add hV _ _).symm
      _ = V ^ (-ν) := by ring_nf
  have h2pow : (2 : ℝ) * (2 * V) ^ (-ν) = (2 : ℝ) ^ (1 - ν) * V ^ (-ν) := by
    rw [Real.mul_rpow (by norm_num) hV.le]
    calc (2 : ℝ) * ((2 : ℝ) ^ (-ν) * V ^ (-ν))
        = ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-ν)) * V ^ (-ν) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (1 - ν) * V ^ (-ν) := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
  have hlhs : (V / 4) * (-ν * V ^ (-ν - 1)) + (5 / 4 - α) * V ^ (-ν) =
      ((5 - ν) / 4 - α) * V ^ (-ν) := by
    calc (V / 4) * (-ν * V ^ (-ν - 1)) + (5 / 4 - α) * V ^ (-ν)
        = (-ν / 4) * (V * V ^ (-ν - 1)) + (5 / 4 - α) * V ^ (-ν) := by ring
      _ = ((5 - ν) / 4 - α) * V ^ (-ν) := by rw [hVpow]; ring
  rw [hlhs, h2pow]
  have hVne : V ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos hV (-ν)).ne'
  exact ⟨fun h ↦ by have := mul_right_cancel₀ hVne h; rw [dispersionAlpha_apply]; linarith,
    fun h ↦ by rw [h, dispersionAlpha_apply]; ring⟩

/-- Extremal right-tail decay exponent `ν_* = 3 + ln(ln 2) / ln 2` (`\eqref{nu-star}`). -/
@[expose] noncomputable def nuStar : ℝ := 3 + Real.log (Real.log 2) / Real.log 2

/-- Extremal survival exponent `α_* = 1 / 2 - (1 + ln(ln 2)) / (4 ln 2)` (`\eqref{alpha}`). -/
@[expose] noncomputable def alphaStar : ℝ :=
  1 / 2 - (1 + Real.log (Real.log 2)) / (4 * Real.log 2)

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma two_rpow_one_sub_nuStar : (2 : ℝ) ^ (1 - nuStar) = 1 / (4 * Real.log 2) := by
  have hL := log_two_pos
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hexp : Real.log 2 * (1 - nuStar) = -(2 * Real.log 2) - Real.log (Real.log 2) := by
    dsimp only [nuStar]; field_simp [hL.ne']; ring
  have h2L : Real.exp (2 * Real.log 2) = 4 := by
    have h : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h, Real.exp_log (by norm_num)]; norm_num
  rw [hexp, Real.exp_sub, Real.exp_neg, Real.exp_log hL, h2L]; field_simp [hL.ne']

/-- At `ν = nuStar`, the dispersion relation attains `alphaStar` (`\eqref{alpha}`). -/
theorem dispersionAlpha_nuStar : dispersionAlpha nuStar = alphaStar := by
  rw [dispersionAlpha_apply, two_rpow_one_sub_nuStar]
  dsimp only [nuStar, alphaStar]; field_simp [log_two_pos.ne']; ring

private lemma alphaStar_sub_dispersionAlpha (ν : ℝ) :
    alphaStar - dispersionAlpha ν = (1 / (4 * Real.log 2)) *
      (Real.exp (Real.log 2 * (nuStar - ν)) - (1 + Real.log 2 * (nuStar - ν))) := by
  have hexp : (2 : ℝ) ^ (1 - ν) =
      (1 / (4 * Real.log 2)) * Real.exp (Real.log 2 * (nuStar - ν)) := by
    calc (2 : ℝ) ^ (1 - ν) = (2 : ℝ) ^ ((1 - nuStar) + (nuStar - ν)) := by ring_nf
      _ = (2 : ℝ) ^ (1 - nuStar) * (2 : ℝ) ^ (nuStar - ν) := Real.rpow_add (by norm_num) _ _
      _ = (1 / (4 * Real.log 2)) * Real.exp (Real.log 2 * (nuStar - ν)) := by
        rw [two_rpow_one_sub_nuStar, Real.rpow_def_of_pos (by norm_num)]
  rw [← dispersionAlpha_nuStar, dispersionAlpha_apply, dispersionAlpha_apply,
    two_rpow_one_sub_nuStar, hexp]
  field_simp [log_two_pos.ne']; ring

/-- Global upper bound `dispersionAlpha ν ≤ alphaStar` for all `ν : ℝ` (`\eqref{alpha-nu}`). -/
theorem dispersionAlpha_le_alphaStar (ν : ℝ) : dispersionAlpha ν ≤ alphaStar := by
  have hL := log_two_pos
  have hb : 0 ≤ Real.exp (Real.log 2 * (nuStar - ν)) - (1 + Real.log 2 * (nuStar - ν)) := by
    linarith [Real.add_one_le_exp (Real.log 2 * (nuStar - ν))]
  have hnn : 0 ≤ alphaStar - dispersionAlpha ν := by
    rw [alphaStar_sub_dispersionAlpha]; exact mul_nonneg (by positivity) hb
  linarith

/-- Unique attainment of the global maximum: `dispersionAlpha ν = alphaStar ↔ ν = nuStar`. -/
theorem dispersionAlpha_eq_alphaStar_iff (ν : ℝ) :
    dispersionAlpha ν = alphaStar ↔ ν = nuStar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ dispersionAlpha_nuStar⟩
  have hL := log_two_pos; have hd := alphaStar_sub_dispersionAlpha ν; rw [heq, sub_self] at hd
  have hexp0 : Real.exp (Real.log 2 * (nuStar - ν)) - (1 + Real.log 2 * (nuStar - ν)) = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left (by positivity)
  have hu0 : Real.log 2 * (nuStar - ν) = 0 := by by_contra hu; linarith [Real.add_one_lt_exp hu]
  linarith [(mul_eq_zero.mp hu0).resolve_left hL.ne']

/-- The dispersion function `dispersionAlpha` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_dispersionAlpha : StrictConcaveOn ℝ Set.univ dispersionAlpha := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (Real.log 2 * (1 - y)))
      (Real.exp (Real.log 2 * (1 - x)) * (Real.log 2 * (-1))) x := fun x ↦
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv
      (by ring)).const_mul (Real.log 2)).exp
  have h1 : ∀ x : ℝ, HasDerivAt dispersionAlpha
      (-1 / 4 + Real.log 2 * Real.exp (Real.log 2 * (1 - x))) x := fun x ↦ by
    have hlin :=
      (((hasDerivAt_const x (5 : ℝ)).fun_sub (hasDerivAt_id x)).div_const (4 : ℝ)).fun_sub
        (hexp x)
    have hfn : dispersionAlpha = fun y : ℝ ↦ (5 - y) / 4 - Real.exp (Real.log 2 * (1 - y)) := by
      ext y; rw [dispersionAlpha_apply, Real.rpow_def_of_pos (by norm_num)]
    rw [hfn]; exact hlin.congr_deriv (by ring)
  have hd1 : deriv dispersionAlpha =
      fun x : ℝ ↦ -1 / 4 + Real.log 2 * Real.exp (Real.log 2 * (1 - x)) :=
    funext fun x ↦ (h1 x).deriv
  have h2 : ∀ x : ℝ, HasDerivAt (deriv dispersionAlpha)
      (-(Real.log 2) ^ 2 * Real.exp (Real.log 2 * (1 - x))) x := fun x ↦ by
    rw [hd1]
    exact ((hasDerivAt_const x (-1 / 4 : ℝ)).fun_add
      ((hexp x).const_mul (Real.log 2))).congr_deriv (by ring)
  refine strictConcaveOn_of_deriv2_neg' convex_univ
    (continuous_iff_continuousAt.mpr fun x ↦ (h1 x).differentiableAt.continuousAt).continuousOn
    fun x _ ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (h2 x).deriv]
  nlinarith [sq_pos_of_pos log_two_pos, Real.exp_pos (Real.log 2 * (1 - x))]

/-! ### Tail Exponent Inequalities and Crossover Scales -/

/-- Exact relation between the left-tail exponent `5 - 4 α_*` and the right-tail exponent `ν_*`:
`5 - 4 α_* = ν_* + 1 / ln 2` (`\eqref{MV-tails}`). -/
theorem leftTailExponent_eq : 5 - 4 * alphaStar = nuStar + 1 / Real.log 2 := by
  dsimp only [alphaStar, nuStar]; field_simp [log_two_pos.ne']; ring

/-- The right-tail exponent is strictly smaller than the left-tail exponent:
`ν_* < 5 - 4 α_*` (`\eqref{MV-tails}`). -/
theorem nuStar_lt_leftTailExponent : nuStar < 5 - 4 * alphaStar := by
  rw [leftTailExponent_eq]; linarith [one_div_pos.mpr log_two_pos]

/-- The left-tail exponent of `ℳ(V)` is shallower than the background `V^{-4}` tail:
`5 - 4 α_* < 4` (`\eqref{MV-tails}`). -/
theorem leftTailExponent_lt_four : 5 - 4 * alphaStar < 4 := by
  have hL := log_two_pos
  have hLlt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog := Real.log_lt_sub_one_of_pos hL hLlt1.ne
  dsimp only [alphaStar]
  have hdiv : (1 + Real.log (Real.log 2)) / Real.log 2 < 1 := by rw [div_lt_one hL]; linarith
  have hmul : 4 * (1 / 2 - (1 + Real.log (Real.log 2)) / (4 * Real.log 2)) =
      2 - (1 + Real.log (Real.log 2)) / Real.log 2 := by field_simp [hL.ne']; ring
  linarith

/-- The right-tail exponent of `ℳ(V)` is shallower than the background `V^{-4}` tail:
`ν_* < 4` (`\eqref{MV-tails}`). -/
theorem nuStar_lt_four : nuStar < 4 :=
  lt_trans nuStar_lt_leftTailExponent leftTailExponent_lt_four

/-- Positivity of `4 α_* - 1` (`1 < 4 α_*`), governing the growth of the left crossover scale. -/
theorem one_lt_four_mul_alphaStar : 1 < 4 * alphaStar := by linarith [leftTailExponent_lt_four]

/-- Positive crossover scale `V_+(t) = exp((α_* / (4 - ν_*)) t)` where `e^{-α_* t} V_+^{-ν_*}`
matches the background tail `V_+^{-4}` (`\eqref{MV-tails}`). -/
@[expose] noncomputable def crossoverScalePos (t : ℝ) : ℝ :=
  Real.exp (alphaStar / (4 - nuStar) * t)

/-- Pointwise evaluation of `crossoverScalePos`. -/
@[simp] theorem crossoverScalePos_apply (t : ℝ) :
    crossoverScalePos t = Real.exp (alphaStar / (4 - nuStar) * t) := rfl

/-- Negative crossover scale `V_-(t) = -exp((α_* / (4 α_* - 1)) t)` where
`e^{-α_* t} (-V_-)^{-(5 - 4 α_*)}` matches `(-V_-)^{-4}` (`\eqref{MV-tails}`). -/
@[expose] noncomputable def crossoverScaleNeg (t : ℝ) : ℝ :=
  -Real.exp (alphaStar / (4 * alphaStar - 1) * t)

/-- Pointwise evaluation of `crossoverScaleNeg`. -/
@[simp] theorem crossoverScaleNeg_apply (t : ℝ) :
    crossoverScaleNeg t = -Real.exp (alphaStar / (4 * alphaStar - 1) * t) := rfl

/-- Exact tail-matching identity at `V = V_+(t)`:
`e^{-α_* t} V_+(t)^{-ν_*} = V_+(t)^{-4}` (`\eqref{MV-tails}`). -/
theorem crossoverScalePos_balance (t : ℝ) :
    Real.exp (-alphaStar * t) * (crossoverScalePos t) ^ (-nuStar) =
      (crossoverScalePos t) ^ (-4 : ℝ) := by
  have hden : 4 - nuStar ≠ 0 := by linarith [nuStar_lt_four]
  rw [crossoverScalePos_apply, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  congr 1; field_simp [hden]; ring

/-- Exact tail-matching identity at `V = V_-(t)`:
`e^{-α_* t} (-V_-(t))^{-(5 - 4 α_*)} = (-V_-(t))^{-4}` (`\eqref{MV-tails}`). -/
theorem crossoverScaleNeg_balance (t : ℝ) :
    Real.exp (-alphaStar * t) * (-crossoverScaleNeg t) ^ (-(5 - 4 * alphaStar)) =
      (-crossoverScaleNeg t) ^ (-4 : ℝ) := by
  have hden : 4 * alphaStar - 1 ≠ 0 := by linarith [one_lt_four_mul_alphaStar]
  rw [crossoverScaleNeg_apply, neg_neg, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
  congr 1
  have hrat : -1 - (5 - 4 * alphaStar) / (4 * alphaStar - 1) = -4 / (4 * alphaStar - 1) := by
    field_simp [hden]; ring
  calc -alphaStar * t + alphaStar / (4 * alphaStar - 1) * t * -(5 - 4 * alphaStar)
      = alphaStar * t * (-1 - (5 - 4 * alphaStar) / (4 * alphaStar - 1)) := by ring
    _ = alphaStar * t * (-4 / (4 * alphaStar - 1)) := by rw [hrat]
    _ = alphaStar / (4 * alphaStar - 1) * t * -4 := by ring

/-! ### Partial Averaging Dispersion Relation and Extremal Selection -/

/-- Dispersion relation `α(p, ν) = 1 + p (1 - p) (1 - ν) - p^{ν - 1}` for partial averaging
with compromise parameter `p ∈ (0, 1)` (`\eqref{alpha-nu-p}`). -/
@[expose] noncomputable def partialDispersionAlpha (p ν : ℝ) : ℝ :=
  1 + p * (1 - p) * (1 - ν) - p ^ (ν - 1)

/-- Pointwise evaluation of `partialDispersionAlpha`. -/
@[simp] theorem partialDispersionAlpha_apply (p ν : ℝ) :
    partialDispersionAlpha p ν = 1 + p * (1 - p) * (1 - ν) - p ^ (ν - 1) := rfl

/-- An algebraic ansatz `𝒱(V) = V^{-ν}` satisfies the partial-averaging asymptotic tail equation
`p (1 - p) V 𝒱'(V) + (1 + p (1 - p) - α) 𝒱(V) = (1 / p) 𝒱(V / p)` for `V > 0` and `p > 0`
if and only if `α = partialDispersionAlpha p ν` (`\eqref{alpha-nu-p}`). -/
theorem rpow_neg_solves_partialTail_iff {p V : ℝ} (hp : 0 < p) (hV : 0 < V) (ν α : ℝ) :
    p * (1 - p) * V * deriv (fun x : ℝ ↦ x ^ (-ν)) V +
        (1 + p * (1 - p) - α) * V ^ (-ν) =
      (1 / p) * (V / p) ^ (-ν) ↔ α = partialDispersionAlpha p ν := by
  rw [(Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hV.ne')).deriv]
  have hVpow : V * V ^ (-ν - 1) = V ^ (-ν) := by
    calc V * V ^ (-ν - 1) = V ^ (1 : ℝ) * V ^ (-ν - 1) := by rw [Real.rpow_one]
      _ = V ^ (1 + (-ν - 1)) := (Real.rpow_add hV _ _).symm
      _ = V ^ (-ν) := by ring_nf
  have hppow : (1 / p) * (V / p) ^ (-ν) = p ^ (ν - 1) * V ^ (-ν) := by
    rw [Real.div_rpow hV.le hp.le, Real.rpow_neg hp.le, div_inv_eq_mul]
    have hp1 : (1 / p) * p ^ ν = p ^ (ν - 1) := by
      have h_inv : (1 / p) = p ^ (-1 : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one]
      rw [h_inv, ← Real.rpow_add hp]
      congr 1; ring
    calc (1 / p) * (V ^ (-ν) * p ^ ν) = ((1 / p) * p ^ ν) * V ^ (-ν) := by ring
      _ = p ^ (ν - 1) * V ^ (-ν) := by rw [hp1]
  have hlhs : p * (1 - p) * V * (-ν * V ^ (-ν - 1)) + (1 + p * (1 - p) - α) * V ^ (-ν) =
      (1 + p * (1 - p) * (1 - ν) - α) * V ^ (-ν) := by
    calc p * (1 - p) * V * (-ν * V ^ (-ν - 1)) + (1 + p * (1 - p) - α) * V ^ (-ν)
        = -p * (1 - p) * ν * (V * V ^ (-ν - 1)) + (1 + p * (1 - p) - α) * V ^ (-ν) := by ring
      _ = (1 + p * (1 - p) * (1 - ν) - α) * V ^ (-ν) := by rw [hVpow]; ring
  rw [hlhs, hppow]
  have hVne : V ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos hV (-ν)).ne'
  exact ⟨fun h ↦ by have := mul_right_cancel₀ hVne h; rw [partialDispersionAlpha_apply]; linarith,
    fun h ↦ by rw [h, partialDispersionAlpha_apply]; ring⟩

/-- Extremal right-tail decay exponent `ν_*(p) = 2 + ln(ln(1 / p) / (1 - p)) / ln(1 / p)`
for partial averaging (Appendix A). -/
@[expose] noncomputable def partialNuStar (p : ℝ) : ℝ :=
  2 + Real.log (Real.log (1 / p) / (1 - p)) / Real.log (1 / p)

/-- Pointwise evaluation of `partialNuStar`. -/
@[simp] theorem partialNuStar_apply (p : ℝ) :
    partialNuStar p = 2 + Real.log (Real.log (1 / p) / (1 - p)) / Real.log (1 / p) := rfl

/-- Extremal survival exponent
`α_*(p) = 1 - p (1 - p) (1 + ln(ln(1 / p) / (p (1 - p)))) / ln(1 / p)` (`\eqref{alpha-max}`). -/
@[expose] noncomputable def partialAlphaStar (p : ℝ) : ℝ :=
  1 - p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p)))) / Real.log (1 / p)

/-- Pointwise evaluation of `partialAlphaStar`. -/
@[simp] theorem partialAlphaStar_apply (p : ℝ) :
    partialAlphaStar p =
      1 - p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p)))) / Real.log (1 / p) :=
  rfl

private lemma log_inv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < Real.log (1 / p) :=
  Real.log_pos (one_lt_one_div hp0 hp1)

private lemma log_inv_eq_neg_log {p : ℝ} : Real.log (1 / p) = -Real.log p := by
  rw [one_div, Real.log_inv]

private lemma partialNuStar_sub_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    partialNuStar p - 1 = Real.log (Real.log (1 / p) / (p * (1 - p))) / Real.log (1 / p) := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1; have hlogp : Real.log p ≠ 0 := (Real.log_neg hp0 hp1).ne
  have hr : Real.log (1 / p) / (1 - p) = p * (Real.log (1 / p) / (p * (1 - p))) := by
    field_simp [hp0.ne', hq.ne']
  have hlog : Real.log (Real.log (1 / p) / (1 - p)) =
      Real.log p + Real.log (Real.log (1 / p) / (p * (1 - p))) := by
    rw [hr, Real.log_mul hp0.ne' (by positivity)]
  rw [partialNuStar_apply, hlog, log_inv_eq_neg_log]; field_simp [hlogp]; ring

private lemma p_rpow_partialNuStar_sub_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ (partialNuStar p - 1) = p * (1 - p) / Real.log (1 / p) := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1; have hlogp : Real.log p ≠ 0 := (Real.log_neg hp0 hp1).ne
  rw [Real.rpow_def_of_pos hp0, partialNuStar_sub_one hp0 hp1]
  have hexp : Real.log p * (Real.log (Real.log (1 / p) / (p * (1 - p))) / Real.log (1 / p)) =
      -Real.log (Real.log (1 / p) / (p * (1 - p))) := by
    rw [log_inv_eq_neg_log]; field_simp [hlogp]
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Evaluation of the partial averaging dispersion relation at `ν = partialNuStar p` yields
`partialAlphaStar p` (`\eqref{alpha-max}`). -/
theorem partialDispersionAlpha_partialNuStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    partialDispersionAlpha p (partialNuStar p) = partialAlphaStar p := by
  have hLne : Real.log (1 / p) ≠ 0 := (log_inv_pos hp0 hp1).ne'
  rw [partialDispersionAlpha_apply, p_rpow_partialNuStar_sub_one hp0 hp1, partialAlphaStar_apply]
  have h1 : 1 - partialNuStar p = -(partialNuStar p - 1) := by ring
  rw [h1, partialNuStar_sub_one hp0 hp1]; field_simp [hLne]; ring

private lemma partialAlphaStar_sub_partialDispersionAlpha {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : ℝ) :
    partialAlphaStar p - partialDispersionAlpha p ν = (p * (1 - p) / Real.log (1 / p)) *
      (Real.exp (Real.log (1 / p) * (partialNuStar p - ν)) -
        (1 + Real.log (1 / p) * (partialNuStar p - ν))) := by
  have hLne : Real.log (1 / p) ≠ 0 := (log_inv_pos hp0 hp1).ne'
  have hexp : p ^ (ν - 1) = (p * (1 - p) / Real.log (1 / p)) *
      Real.exp (Real.log (1 / p) * (partialNuStar p - ν)) := by
    calc p ^ (ν - 1) = p ^ ((partialNuStar p - 1) + (ν - partialNuStar p)) := by ring_nf
      _ = p ^ (partialNuStar p - 1) * p ^ (ν - partialNuStar p) := Real.rpow_add hp0 _ _
      _ = (p * (1 - p) / Real.log (1 / p)) *
            Real.exp (Real.log (1 / p) * (partialNuStar p - ν)) := by
        rw [p_rpow_partialNuStar_sub_one hp0 hp1, Real.rpow_def_of_pos hp0]
        congr 2; rw [log_inv_eq_neg_log]; ring
  rw [← partialDispersionAlpha_partialNuStar hp0 hp1, partialDispersionAlpha_apply,
    partialDispersionAlpha_apply, p_rpow_partialNuStar_sub_one hp0 hp1, hexp]
  field_simp [hLne]; ring

/-- Global upper bound `partialDispersionAlpha p ν ≤ partialAlphaStar p` for `0 < p < 1`
(`\eqref{alpha-nu-p}`, `\eqref{alpha-max}`). -/
theorem partialDispersionAlpha_le_partialAlphaStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : ℝ) : partialDispersionAlpha p ν ≤ partialAlphaStar p := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1
  have hb : 0 ≤ Real.exp (Real.log (1 / p) * (partialNuStar p - ν)) -
      (1 + Real.log (1 / p) * (partialNuStar p - ν)) := by
    linarith [Real.add_one_le_exp (Real.log (1 / p) * (partialNuStar p - ν))]
  have hnn : 0 ≤ partialAlphaStar p - partialDispersionAlpha p ν := by
    rw [partialAlphaStar_sub_partialDispersionAlpha hp0 hp1 ν]
    exact mul_nonneg (by positivity) hb
  linarith

/-- Unique attainment of `partialAlphaStar p` for `0 < p < 1`:
`partialDispersionAlpha p ν = partialAlphaStar p ↔ ν = partialNuStar p`. -/
theorem partialDispersionAlpha_eq_partialAlphaStar_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : ℝ) : partialDispersionAlpha p ν = partialAlphaStar p ↔ ν = partialNuStar p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ partialDispersionAlpha_partialNuStar hp0 hp1⟩
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1
  have hd := partialAlphaStar_sub_partialDispersionAlpha hp0 hp1 ν
  rw [heq, sub_self] at hd
  have hexp0 : Real.exp (Real.log (1 / p) * (partialNuStar p - ν)) -
      (1 + Real.log (1 / p) * (partialNuStar p - ν)) = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_left (by positivity)
  have hu0 : Real.log (1 / p) * (partialNuStar p - ν) = 0 := by
    by_contra hu; linarith [Real.add_one_lt_exp hu]
  linarith [(mul_eq_zero.mp hu0).resolve_left hL.ne']

/-- At the symmetric averaging parameter `p = 1 / 2`, `partialNuStar (1 / 2) = nuStar`. -/
theorem partialNuStar_half : partialNuStar (1 / 2) = nuStar := by
  have hLne := log_two_pos.ne'
  have harg : Real.log (1 / (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 2 * Real.log 2 := by norm_num; ring
  rw [partialNuStar_apply, harg, Real.log_mul (by norm_num) hLne]
  dsimp only [nuStar]; norm_num; field_simp [hLne]; ring

/-- At the symmetric averaging parameter `p = 1 / 2`, `partialAlphaStar (1 / 2) = alphaStar`. -/
theorem partialAlphaStar_half : partialAlphaStar (1 / 2) = alphaStar := by
  have hLne := log_two_pos.ne'
  have harg : Real.log (1 / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = 4 * Real.log 2 := by
    norm_num; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
  rw [partialAlphaStar_apply, harg, Real.log_mul (by norm_num) hLne, hlog4]
  dsimp only [alphaStar]; norm_num; field_simp [hLne]; ring

/-! ### Parameter Bounds, Monotonicity, and Boundary Limits in `p` -/

private lemma one_sub_le_log_inv {p : ℝ} (hp0 : 0 < p) : 1 - p ≤ Real.log (1 / p) := by
  have h := Real.log_le_sub_one_of_pos hp0; rw [log_inv_eq_neg_log]; linarith

private lemma log_inv_le_one_sub_div {p : ℝ} (hp0 : 0 < p) : Real.log (1 / p) ≤ (1 - p) / p := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp0)
  have hid : 1 / p - 1 = (1 - p) / p := by field_simp [hp0.ne']
  linarith

private lemma one_lt_log_inv_div_pq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < Real.log (1 / p) / (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  have h1 := one_sub_le_log_inv hp0
  have h2 : 1 / p ≤ Real.log (1 / p) / (p * (1 - p)) := by
    rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith
  linarith [one_lt_one_div hp0 hp1]

/-- Strict positivity `0 < partialAlphaStar p` for all `p ∈ (0, 1)` (Appendix A). -/
theorem partialAlphaStar_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < partialAlphaStar p := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1
  have hC1 := one_lt_log_inv_div_pq hp0 hp1
  have hlogC := Real.log_lt_sub_one_of_pos (by positivity) hC1.ne'
  rw [partialAlphaStar_apply]
  have hprod : p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p)))) <
      Real.log (1 / p) := by
    calc p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p))))
        < p * (1 - p) * (Real.log (1 / p) / (p * (1 - p))) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = Real.log (1 / p) := by field_simp [hp0.ne', hq.ne']
  have hdiv : p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p)))) /
      Real.log (1 / p) < 1 := by rwa [div_lt_one hL]
  linarith

/-- Strict upper bound `partialAlphaStar p < 1` for all `p ∈ (0, 1)` (Appendix A). -/
theorem partialAlphaStar_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : partialAlphaStar p < 1 := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1
  have hlogC := Real.log_pos (one_lt_log_inv_div_pq hp0 hp1)
  rw [partialAlphaStar_apply]
  have hpos : 0 < p * (1 - p) * (1 + Real.log (Real.log (1 / p) / (p * (1 - p)))) /
      Real.log (1 / p) := by positivity
  linarith

private lemma hasDerivAt_log_inv {p : ℝ} (hp0 : 0 < p) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-1 / p) p := by
  have hfn : (fun x : ℝ ↦ Real.log (1 / x)) = fun x : ℝ ↦ -Real.log x := funext fun _ ↦
    log_inv_eq_neg_log
  rw [hfn]; exact (Real.hasDerivAt_log hp0.ne').neg.congr_deriv (by ring)

private lemma hasDerivAt_partialAlphaStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt partialAlphaStar
      (-(((1 - 2 * p) * Real.log (1 / p) + (1 - p)) *
          Real.log (Real.log (1 / p) / (p * (1 - p)))) / (Real.log (1 / p)) ^ 2) p := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1; have hLne := hL.ne'
  have hpqne : p * (1 - p) ≠ 0 := by positivity
  have hL_d := hasDerivAt_log_inv hp0
  have hq_d : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hpq_d : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * p) p := by
    have h := (hasDerivAt_id p).fun_mul hq_d
    simpa [id] using h.congr_deriv (by simp [id]; ring)
  have hCne : Real.log (1 / p) / (p * (1 - p)) ≠ 0 := by positivity
  have hsub_d := (hasDerivAt_const p (1 : ℝ)).fun_sub
    ((hpq_d.fun_mul ((hasDerivAt_const p (1 : ℝ)).fun_add
      ((hL_d.fun_div hpq_d hpqne).log hCne))).fun_div hL_d hLne)
  exact hsub_d.congr_deriv (by field_simp [hp0.ne', hq.ne', hLne]; ring)

/-- The extremal exponent `partialAlphaStar p` is strictly decreasing on `(0, 1)` (Appendix A). -/
theorem partialAlphaStar_strictAntiOn : StrictAntiOn partialAlphaStar (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun p hp ↦ (hasDerivAt_partialAlphaStar hp.1 hp.2).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Ioo] at hp; rw [(hasDerivAt_partialAlphaStar hp.1 hp.2).deriv]
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hL := log_inv_pos hp.1 hp.2
  have hlogC := Real.log_pos (one_lt_log_inv_div_pq hp.1 hp.2)
  have hlin_pos : 0 < (1 - 2 * p) * Real.log (1 / p) + (1 - p) := by
    by_cases hp_half : p ≤ 1 / 2
    · nlinarith
    · push Not at hp_half
      have hbound : (2 * p - 1) * Real.log (1 / p) < 1 - p := by
        calc (2 * p - 1) * Real.log (1 / p) ≤ (2 * p - 1) * ((1 - p) / p) :=
          mul_le_mul_of_nonneg_left (log_inv_le_one_sub_div hp.1) (by linarith)
          _ < 1 - p := by rw [mul_div_assoc', div_lt_iff₀ hp.1]; nlinarith [hp.2]
      linarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hlin_pos hlogC)) (sq_pos_of_pos hL)

/-- As `p → 0⁺`, `partialAlphaStar p → 1` (strongest interaction limit, Appendix A). -/
theorem tendsto_partialAlphaStar_zero :
    Tendsto partialAlphaStar (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hL_atTop : Tendsto (fun p : ℝ ↦ Real.log (1 / p)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun x ↦ (one_div x).symm)
  have hlogL_div_L : Tendsto (fun p : ℝ ↦ Real.log (Real.log (1 / p)) / Real.log (1 / p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt : Tendsto (fun p : ℝ ↦ Real.sqrt (Real.log (1 / p)))
        (nhdsWithin 0 (Set.Ioi 0)) atTop := Filter.tendsto_atTop.mpr fun b ↦
      (Filter.tendsto_atTop.mp hL_atTop (max 0 b ^ 2)).mono fun p hp ↦
        le_trans (le_max_right 0 b) (Real.le_sqrt_of_sq_le hp)
    have hupper : Tendsto (fun p : ℝ ↦ 2 * (Real.sqrt (Real.log (1 / p)))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.tendsto_atTop.mp hL_atTop 1] with p hp
      exact div_nonneg (Real.log_nonneg hp) (le_trans zero_le_one hp)
    · filter_upwards [Filter.tendsto_atTop.mp hL_atTop 1] with p hp
      have hLp : 0 < Real.log (1 / p) := lt_of_lt_of_le zero_lt_one hp
      have hsp := Real.sqrt_pos.mpr hLp
      have hsq : Real.log (Real.log (1 / p)) = 2 * Real.log (Real.sqrt (Real.log (1 / p))) := by
        rw [← Real.sq_sqrt hLp.le, Real.log_pow]; norm_num
      have hle : Real.log (Real.sqrt (Real.log (1 / p))) ≤ Real.sqrt (Real.log (1 / p)) := by
        linarith [Real.log_le_sub_one_of_pos hsp]
      calc Real.log (Real.log (1 / p)) / Real.log (1 / p)
          ≤ (2 * Real.sqrt (Real.log (1 / p))) / Real.log (1 / p) := by
            rw [hsq]; exact div_le_div_of_nonneg_right (by linarith) hLp.le
        _ = (2 * Real.sqrt (Real.log (1 / p))) / (Real.sqrt (Real.log (1 / p)) ^ 2) := by
            rw [Real.sq_sqrt hLp.le]
        _ = 2 * (Real.sqrt (Real.log (1 / p)))⁻¹ := by field_simp [hsp.ne']
  have hp0 : Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1mp : Tendsto (fun p : ℝ ↦ 1 - p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp0
  have hlog1mp : Tendsto (fun p : ℝ ↦ Real.log (1 - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1mp
  have hrew : partialAlphaStar =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun p : ℝ ↦ 1 -
      (p * (1 - p) * (Real.log (1 / p))⁻¹ + p * (1 - p) *
        (Real.log (Real.log (1 / p)) / Real.log (1 / p)) +
      p * (1 - p) - p * (1 - p) * Real.log (1 - p) * (Real.log (1 / p))⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with
      p hp0' hp1'
    have hpos : 0 < p := hp0'; have hq : 0 < 1 - p := by linarith
    have hLne := (log_inv_pos hpos hp1').ne'
    have hlogC : Real.log (Real.log (1 / p) / (p * (1 - p))) =
        Real.log (Real.log (1 / p)) + Real.log (1 / p) - Real.log (1 - p) := by
      rw [Real.log_div hLne (by positivity), Real.log_mul hpos.ne' hq.ne', log_inv_eq_neg_log]
      ring
    rw [partialAlphaStar_apply, hlogC]; field_simp [hLne]; ring
  rw [tendsto_congr' hrew]
  have hLinv := tendsto_inv_atTop_zero.comp hL_atTop
  have hlim : Tendsto (fun p : ℝ ↦ 1 -
      (p * (1 - p) * (Real.log (1 / p))⁻¹ + p * (1 - p) *
        (Real.log (Real.log (1 / p)) / Real.log (1 / p)) +
      p * (1 - p) - p * (1 - p) * Real.log (1 - p) * (Real.log (1 / p))⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - ((0 * 1 * 0 + 0 * 1 * 0 + 0 * 1) - 0 * 1 * 0 * 0))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((((hp0.mul h1mp).mul hLinv).add ((hp0.mul h1mp).mul hlogL_div_L)).add
        (hp0.mul h1mp) |>.sub (((hp0.mul h1mp).mul hlog1mp).mul hLinv))
  simpa using hlim

/-- As `p → 1⁻`, `partialAlphaStar p → 0` (weakest interaction limit, Appendix A). -/
theorem tendsto_partialAlphaStar_one :
    Tendsto partialAlphaStar (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hp1 : Tendsto (fun p : ℝ ↦ p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq_div_L : Tendsto (fun p : ℝ ↦ (1 - p) / Real.log (1 / p))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp1 tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with
        p hp1' hp0'
      have hp1'' : p < 1 := hp1'; have hLub := log_inv_le_one_sub_div hp0'
      rw [le_div_iff₀ (log_inv_pos hp0' hp1'')]; rw [le_div_iff₀ hp0'] at hLub; linarith
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with
        p hp1' hp0'
      have hp1'' : p < 1 := hp1'
      rw [div_le_one (log_inv_pos hp0' hp1'')]; exact one_sub_le_log_inv hp0'
  have hL_div_q : Tendsto (fun p : ℝ ↦ Real.log (1 / p) / (1 - p))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hinv : Tendsto (fun p : ℝ ↦ ((1 - p) / Real.log (1 / p))⁻¹)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by simpa using hq_div_L.inv₀ one_ne_zero
    exact hinv.congr' (Eventually.of_forall fun p ↦ inv_div _ _)
  have hlog_Lq : Tendsto (fun p : ℝ ↦ Real.log (Real.log (1 / p) / (1 - p)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hL_div_q
  have hlog_p : Tendsto (fun p : ℝ ↦ Real.log p) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hp1
  have hrew : partialAlphaStar =ᶠ[nhdsWithin 1 (Set.Iio 1)] fun p : ℝ ↦ 1 -
      p * ((1 - p) / Real.log (1 / p)) *
        (1 + Real.log (Real.log (1 / p) / (1 - p)) - Real.log p) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with
      p hp1' hp0'
    have hp1'' : p < 1 := hp1'; have hq : 0 < 1 - p := by linarith
    have hL := log_inv_pos hp0' hp1''
    have hr : Real.log (1 / p) / (1 - p) = p * (Real.log (1 / p) / (p * (1 - p))) := by
      field_simp [hp0'.ne', hq.ne']
    have hlog : Real.log (Real.log (1 / p) / (1 - p)) =
        Real.log p + Real.log (Real.log (1 / p) / (p * (1 - p))) := by
      rw [hr, Real.log_mul hp0'.ne' (by positivity)]
    rw [partialAlphaStar_apply]
    have hlog' : Real.log (Real.log (1 / p) / (p * (1 - p))) =
        Real.log (Real.log (1 / p) / (1 - p)) - Real.log p := by linarith
    rw [hlog']; ring
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun p : ℝ ↦ 1 - p * ((1 - p) / Real.log (1 / p)) *
      (1 + Real.log (Real.log (1 / p) / (1 - p)) - Real.log p))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1 * 1 * (1 + 0 - 0))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hp1.mul hq_div_L).mul (((tendsto_const_nhds (x := (1 : ℝ))).add hlog_Lq).sub hlog_p))
  simpa using hlim

private noncomputable def nuStarNum (p : ℝ) : ℝ :=
  p * Real.log (1 / p) - (1 - p) + (1 - p) * Real.log (Real.log (1 / p) / (1 - p))

private lemma hasDerivAt_nuStarNum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt nuStarNum
      (-Real.log (p * Real.log (1 / p) / (1 - p)) + 1 - (1 - p) / (p * Real.log (1 / p))) p := by
  have hq : 0 < 1 - p := by linarith
  have hLne := (log_inv_pos hp0 hp1).ne'; have hL_d := hasDerivAt_log_inv hp0
  have hq_d : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hLqne : Real.log (1 / p) / (1 - p) ≠ 0 := by
    have hL := log_inv_pos hp0 hp1; positivity
  have hall_d := (((hasDerivAt_id p).fun_mul hL_d).fun_sub hq_d).fun_add
    (hq_d.fun_mul ((hL_d.fun_div hq_d hq.ne').log hLqne))
  have hlog_eq : -Real.log (p * Real.log (1 / p) / (1 - p)) =
      -Real.log p - Real.log (Real.log (1 / p) / (1 - p)) := by
    have hmul : p * Real.log (1 / p) / (1 - p) = p * (Real.log (1 / p) / (1 - p)) := by ring
    rw [hmul, Real.log_mul hp0.ne' hLqne]; ring
  rw [hlog_eq, ← log_inv_eq_neg_log]
  refine hall_d.congr_deriv ?_
  have hL_val : Real.log (1 / p) = -Real.log p := log_inv_eq_neg_log
  dsimp only [id]; field_simp [hp0.ne', hq.ne', hLne]; ring

private lemma nuStarNum_continuousOn_Ico {p : ℝ} (hp0 : 0 < p) :
    ContinuousOn nuStarNum (Set.Ico p 1) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hp0 hx.1; have hqx : 0 < 1 - x := by linarith [hx.2]
  have hLx := log_inv_pos hx0 hx.2
  have hL_c : ContinuousAt (fun y : ℝ ↦ Real.log (1 / y)) x := (hasDerivAt_log_inv hx0).continuousAt
  have hq_c : ContinuousAt (fun y : ℝ ↦ 1 - y) x := continuousAt_const.sub continuousAt_id
  have hLq_ne : Real.log (1 / x) / (1 - x) ≠ 0 := by positivity
  exact (((continuousAt_id.mul hL_c).sub hq_c).add
    (hq_c.mul ((hL_c.div hq_c hqx.ne').log hLq_ne))).continuousWithinAt

private lemma tendsto_nuStarNum_one : Tendsto nuStarNum (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hp1 : Tendsto (fun y : ℝ ↦ y) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq0 : Tendsto (fun y : ℝ ↦ 1 - y) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp1
  have hL0 : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      simpa only [one_div, inv_one] using hp1.inv₀ one_ne_zero
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
  have hterm3 : Tendsto (fun y : ℝ ↦ (1 - y) * Real.log (Real.log (1 / y) / (1 - y)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [Function.comp_def, zero_mul] using
        Real.continuous_mul_log.continuousAt.tendsto.comp hq0)
      (by simpa only [zero_mul] using hq0.mul hL0) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with y hy1 hy0
      have hqy : 0 < 1 - y := by linarith [Set.mem_Iio.mp hy1]
      have h1le : 1 ≤ Real.log (1 / y) / (1 - y) := by
        rw [le_div_iff₀ hqy]; simpa using one_sub_le_log_inv hy0
      have hlog : Real.log (1 - y) ≤ Real.log (Real.log (1 / y) / (1 - y)) := by
        linarith [Real.log_nonneg h1le, Real.log_nonpos hqy.le (by linarith)]
      exact mul_le_mul_of_nonneg_left hlog hqy.le
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with y hy1 hy0
      have hy1' : y < 1 := hy1; have hqy : 0 < 1 - y := by linarith
      have hLy := log_inv_pos hy0 hy1'; have hLub := log_inv_le_one_sub_div hy0
      have hdiv : Real.log (1 / y) / (1 - y) ≤ 1 / y := by
        rw [div_le_div_iff₀ hqy hy0]; rw [le_div_iff₀ hy0] at hLub; nlinarith
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) hqy.le
  have hlim : Tendsto nuStarNum (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 * 0 - 0) + 0)) :=
    ((hp1.mul hL0).sub hq0).add hterm3
  simpa only [mul_zero, sub_zero, add_zero] using hlim

private lemma nuStarNum_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < nuStarNum p := by
  have hneg : ∀ x ∈ interior (Set.Ico p 1), deriv nuStarNum x < 0 := fun x hx ↦ by
    rw [interior_Ico] at hx
    have hx0 : 0 < x := lt_trans hp0 hx.1; have hx1 : x < 1 := hx.2
    have hqx : 0 < 1 - x := by linarith
    have hLx := log_inv_pos hx0 hx1
    rw [(hasDerivAt_nuStarNum hx0 hx1).deriv]
    let w : ℝ := x * Real.log (1 / x) / (1 - x)
    have hw_pos : 0 < w := by dsimp only [w]; positivity
    have hw_lt : w < 1 := by
      dsimp only [w]; rw [div_lt_one hqx]
      have hlt := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hx0) (one_lt_one_div hx0 hx1).ne'
      have hrew : 1 / x - 1 = (1 - x) / x := by field_simp [hx0.ne']
      have hlt' : Real.log (1 / x) < (1 - x) / x := by linarith
      rw [lt_div_iff₀ hx0] at hlt'; linarith
    have hlog_inv := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hw_pos)
      (one_lt_one_div hw_pos hw_lt).ne'
    have hlog_w : -Real.log (x * Real.log (1 / x) / (1 - x)) = Real.log (1 / w) := by
      change -Real.log w = Real.log (1 / w); rw [one_div, Real.log_inv]
    have hinv_eq : (1 - x) / (x * Real.log (1 / x)) = 1 / w := by dsimp only [w]; rw [one_div_div]
    linarith
  have hanti : StrictAntiOn nuStarNum (Set.Ico p 1) :=
    strictAntiOn_of_deriv_neg (convex_Ico p 1) (nuStarNum_continuousOn_Ico hp0) hneg
  let m : ℝ := (p + 1) / 2
  have hpm : p < m := by dsimp only [m]; linarith
  have hm1 : m < 1 := by dsimp only [m]; linarith
  have hlt := hanti ⟨le_rfl, hp1⟩ ⟨hpm.le, hm1⟩ hpm
  have hle : 0 ≤ nuStarNum m := by
    refine le_of_tendsto_of_tendsto tendsto_nuStarNum_one tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hm1)] with
      z hz1 hzm
    exact (hanti ⟨hpm.le, hm1⟩ ⟨le_trans hpm.le hzm.le, Set.mem_Iio.mp hz1⟩ hzm).le
  linarith

private lemma hasDerivAt_partialNuStar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt partialNuStar (nuStarNum p / (p * (1 - p) * (Real.log (1 / p)) ^ 2)) p := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1; have hLne := hL.ne'; have hL_d := hasDerivAt_log_inv hp0
  have hq_d : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).congr_deriv (by ring)
  have hLqne : Real.log (1 / p) / (1 - p) ≠ 0 := by positivity
  exact ((hasDerivAt_const p (2 : ℝ)).fun_add
    (((hL_d.fun_div hq_d hq.ne').log hLqne).fun_div hL_d hLne)).congr_deriv
    (by dsimp only [nuStarNum]; field_simp [hp0.ne', hq.ne', hLne]; ring)

/-- The extremal tail exponent `partialNuStar p` is strictly increasing on `(0, 1)`
(Appendix A). -/
theorem partialNuStar_strictMonoOn : StrictMonoOn partialNuStar (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun p hp ↦ (hasDerivAt_partialNuStar hp.1 hp.2).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Ioo] at hp; rw [(hasDerivAt_partialNuStar hp.1 hp.2).deriv]
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hL := log_inv_pos hp.1 hp.2
  exact div_pos (nuStarNum_pos hp.1 hp.2) (mul_pos (mul_pos hp.1 hq) (sq_pos_of_pos hL))

/-- For every `p ∈ (0, 1)`, the extremal monotonic tail exponent satisfies `partialNuStar p < 4`,
so the monotonic tail remains shallower than the background `V^{-4}` tail (Appendix A). -/
theorem partialNuStar_lt_four {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : partialNuStar p < 4 := by
  have hq : 0 < 1 - p := by linarith
  have hL := log_inv_pos hp0 hp1
  have harg_lt : Real.log (1 / p) / (1 - p) < (1 / p) ^ 2 := by
    calc Real.log (1 / p) / (1 - p) ≤ ((1 - p) / p) / (1 - p) :=
      div_le_div_of_nonneg_right (log_inv_le_one_sub_div hp0) hq.le
      _ = 1 / p := by field_simp [hp0.ne', hq.ne']
      _ < (1 / p) ^ 2 := by nlinarith [one_lt_one_div hp0 hp1, one_div_pos.mpr hp0]
  have hlog_lt : Real.log (Real.log (1 / p) / (1 - p)) < 2 * Real.log (1 / p) := by
    calc Real.log (Real.log (1 / p) / (1 - p)) < Real.log ((1 / p) ^ 2) :=
      Real.log_lt_log (by positivity) harg_lt
      _ = 2 * Real.log (1 / p) := by rw [Real.log_pow]; norm_num
  rw [partialNuStar_apply]
  have hdiv : Real.log (Real.log (1 / p) / (1 - p)) / Real.log (1 / p) < 2 := by
    rwa [div_lt_iff₀ hL]
  linarith

/-! ### Subleading KPP / Bramson / Ebert–van Saarloos Asymptotic Correction -/

/-- Effective time-dependent decay exponent
`α(t) = α_* + (3 / (2 ν_*)) t^{-1} + B₂ t^{-3 / 2}` (`\eqref{alpha-t}`, `\eqref{w-t}`). -/
@[expose] noncomputable def subleadingAlpha (B₂ t : ℝ) : ℝ :=
  alphaStar + 3 / (2 * nuStar) * t⁻¹ + B₂ * t ^ (-(3 : ℝ) / 2)

/-- Pointwise evaluation of `subleadingAlpha`. -/
@[simp] theorem subleadingAlpha_apply (B₂ t : ℝ) :
    subleadingAlpha B₂ t = alphaStar + 3 / (2 * nuStar) * t⁻¹ + B₂ * t ^ (-(3 : ℝ) / 2) := rfl

/-- Subleading asymptotic ansatz
`M(t) = A t^{-3 / (2 ν_*)} exp(-α_* t + 2 B₂ t^{-1 / 2})` (Appendix B). -/
@[expose] noncomputable def subleadingMonotonicAnsatz (A B₂ t : ℝ) : ℝ :=
  A * t ^ (-(3 : ℝ) / (2 * nuStar)) * Real.exp (-alphaStar * t + 2 * B₂ * t ^ (-(1 : ℝ) / 2))

/-- Pointwise evaluation of `subleadingMonotonicAnsatz`. -/
@[simp] theorem subleadingMonotonicAnsatz_apply (A B₂ t : ℝ) :
    subleadingMonotonicAnsatz A B₂ t = A * t ^ (-(3 : ℝ) / (2 * nuStar)) *
      Real.exp (-alphaStar * t + 2 * B₂ * t ^ (-(1 : ℝ) / 2)) := rfl

/-- The logarithmic time derivative `-d/dt ln M(t)` of the subleading asymptotic ansatz
reproduces `subleadingAlpha B₂ t` (`\eqref{alpha-t}`, Appendix B). -/
theorem neg_deriv_log_subleadingMonotonicAnsatz {A : ℝ} (hA : 0 < A) (B₂ : ℝ) {t : ℝ}
    (ht : 0 < t) :
    -deriv (fun s : ℝ ↦ Real.log (subleadingMonotonicAnsatz A B₂ s)) t = subleadingAlpha B₂ t := by
  let g : ℝ → ℝ := fun s : ℝ ↦ Real.log A + (-(3 : ℝ) / (2 * nuStar)) * Real.log s +
    (-alphaStar * s + 2 * B₂ * s ^ (-(1 : ℝ) / 2))
  have hev : (fun s : ℝ ↦ Real.log (subleadingMonotonicAnsatz A B₂ s)) =ᶠ[nhds t] g := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hpow := (Real.rpow_pos_of_pos hs (-(3 : ℝ) / (2 * nuStar))).ne'
    simp only [subleadingMonotonicAnsatz_apply, g]
    rw [Real.log_mul (mul_ne_zero hA.ne' hpow) (Real.exp_pos _).ne', Real.log_mul hA.ne' hpow,
      Real.log_rpow hs, Real.log_exp]
  have hg_d : HasDerivAt g (0 + (-(3 : ℝ) / (2 * nuStar)) * t⁻¹ +
      (-alphaStar + 2 * B₂ * ((-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2 - 1)))) t :=
    ((hasDerivAt_const t (Real.log A)).fun_add
      ((Real.hasDerivAt_log ht.ne').const_mul (-(3 : ℝ) / (2 * nuStar)))).fun_add
      ((((hasDerivAt_id t).const_mul (-alphaStar)).congr_deriv (by ring)).fun_add
        ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).const_mul (2 * B₂)))
  have hpow_exp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
  rw [hev.deriv_eq, hg_d.deriv, subleadingAlpha_apply, hpow_exp]; ring

end Papers.arxiv_2109_06984
