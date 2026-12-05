module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2103_06699.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Asymmetric Cosine Function, Regularity, Energy, and Integral Bounds

Formalizes under standard Lean axioms the basic properties of the `(2π / n)`-periodic asymmetric
cosine `C_i`, derivative `S_i`, and primitive `K_i` from Sections 2.1–2.2 (`\label{subsec-ascos}`,
`\label{eq-defCi}`, `\label{eq-defalphai}`, `\label{eq-intCi}`, `\label{eq-polarmod}`,
`\eqref{proof1}`, `\eqref{proof3}`) of A. Boscaggin, W. Dambrosio, and D. Papini,
*Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
(`arXiv:2103.06699v1`).

## Main declarations

- **Resonance pairs**: `IsResonantPair.{symm,sq_n_div_four_lt_a,eq_resonantPartner,
  half_period_split,asymmetricAlpha_eq_zero_iff,asymmetricAlpha_sq}`,
  `isResonantPair_resonantPartner`, `isResonantPair_sq_self`, `asymmetricPeriod_pos`,
  `asymmetricPeriod_nsmul_eq`, `asymmetricGamma_pos`, `asymmetricGamma_sq`.
- **Modular representative and `C_i`**: `asymmetricModRep_{mem_Ico,eq_self,periodic}`,
  `asymmetricCosine_{periodic,periodic_two_pi,eq_base,even,zero,eq_cos,eq_neg_sin,half_period,
  symm_eq_cos}`.
- **`C^2` regularity, ODE, energy, Wronskian, and monotonicity**: `hasDerivAt_asymmetricCosine`,
  `asymmetricSine_{eq_on_Icc,periodic,odd,zero,half_period,neg_on_Ioo}`,
  `hasDerivAt_asymmetricSine`, `contDiff_asymmetricSine`, `contDiff_asymmetricCosine`,
  `lipschitzWith_asymmetricCosine`, `lipschitzWith_asymmetricSine`,
  `asymmetricCosine_energy_identity`, `asymmetricCosine_wronskian`,
  `strictAntiOn_asymmetricCosine_Icc`, `asymmetricCosine_{pos,neg,eq_zero}_iff_on_Icc`.
- **Primitive `K_i`, `[0, 2π]` integrals, and sublevel measure bound**:
  `hasDerivAt_asymmetricCosinePrim`, `contDiff_asymmetricCosinePrim`, `asymmetricCosinePrim_odd`,
  `asymmetricCosinePrim_{half_period,add_period,add_two_pi}`, `integral_asymmetricCosine_period`,
  `integral_asymmetricCosine_two_pi`, `integral_asymmetricSine_two_pi`,
  `exists_measure_sublevel_asymmetricCosine_le`.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Resonance pairs, period, normalization, and mean-value parameter -/

theorem IsResonantPair.n_pos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) : 0 < n :=
  (isResonantPair_iff.mp h).1

theorem IsResonantPair.a_pos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) : 0 < a :=
  (isResonantPair_iff.mp h).2.1

theorem IsResonantPair.b_pos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) : 0 < b :=
  (isResonantPair_iff.mp h).2.2.1

theorem IsResonantPair.sqrt_a_pos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    0 < Real.sqrt a := Real.sqrt_pos.mpr h.a_pos

theorem IsResonantPair.sqrt_b_pos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    0 < Real.sqrt b := Real.sqrt_pos.mpr h.b_pos

theorem IsResonantPair.inv_sqrt_add {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    1 / Real.sqrt a + 1 / Real.sqrt b = 2 / (n : ℝ) := (isResonantPair_iff.mp h).2.2.2

theorem IsResonantPair.symm {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    IsResonantPair n b a :=
  isResonantPair_iff.mpr ⟨h.n_pos, h.b_pos, h.a_pos, (add_comm _ _).trans h.inv_sqrt_add⟩

theorem IsResonantPair.half_n_lt_sqrt_a {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    (n : ℝ) / 2 < Real.sqrt a := by
  have hlt : 1 / Real.sqrt a < 2 / (n : ℝ) := by
    linarith [h.inv_sqrt_add, div_pos zero_lt_one h.sqrt_b_pos]
  rw [div_lt_div_iff₀ h.sqrt_a_pos (Nat.cast_pos.mpr h.n_pos)] at hlt; linarith

theorem IsResonantPair.half_n_lt_sqrt_b {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    (n : ℝ) / 2 < Real.sqrt b := h.symm.half_n_lt_sqrt_a

theorem IsResonantPair.sq_n_div_four_lt_a {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    (n : ℝ) ^ 2 / 4 < a := by
  have hsq := sq_lt_sq' (by linarith [h.half_n_lt_sqrt_a,
    show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity]) h.half_n_lt_sqrt_a
  rw [Real.sq_sqrt h.a_pos.le] at hsq; linarith

theorem IsResonantPair.sq_n_div_four_lt_b {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    (n : ℝ) ^ 2 / 4 < b := h.symm.sq_n_div_four_lt_a

theorem IsResonantPair.eq_resonantPartner {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    b = resonantPartner n a := by
  have hinv : 1 / Real.sqrt b = 2 / (n : ℝ) - 1 / Real.sqrt a := by linarith [h.inv_sqrt_add]
  rw [resonantPartner_def, ← show Real.sqrt b = (2 / (n : ℝ) - 1 / Real.sqrt a)⁻¹ by
    rw [← hinv, one_div, inv_inv], Real.sq_sqrt h.b_pos.le]

theorem isResonantPair_resonantPartner {n : ℕ} {a : ℝ} (hn : 0 < n)
    (ha : (n : ℝ) ^ 2 / 4 < a) : IsResonantPair n a (resonantPartner n a) := by
  have hsa : (n : ℝ) / 2 < Real.sqrt a := by rw [Real.lt_sqrt (by positivity)]; linarith
  have hlt : 1 / Real.sqrt a < 2 / (n : ℝ) :=
    (div_lt_div_iff₀ (lt_of_le_of_lt (by positivity) hsa) (Nat.cast_pos.mpr hn)).mpr (by linarith)
  refine isResonantPair_iff.mpr ⟨hn, lt_of_le_of_lt (by positivity) ha,
    by rw [resonantPartner_def]; positivity, ?_⟩
  rw [resonantPartner_def, Real.sqrt_sq (inv_pos.mpr (sub_pos.mpr hlt)).le]
  simp only [one_div, inv_inv]; ring

theorem isResonantPair_sq_self {n : ℕ} (hn : 0 < n) :
    IsResonantPair n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) := by
  refine isResonantPair_iff.mpr ⟨hn, by positivity, by positivity, ?_⟩
  rw [Real.sqrt_sq (Nat.cast_nonneg n)]; ring

theorem IsResonantPair.eq_of_eq_a {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (ha : 1 / Real.sqrt a = 1 / (n : ℝ)) : a = b := by
  have hb : 1 / Real.sqrt b = 1 / (n : ℝ) := by
    linarith [h.inv_sqrt_add, ha, show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
  rw [← Real.sq_sqrt h.a_pos.le, ← Real.sq_sqrt h.b_pos.le,
    show Real.sqrt a = (n : ℝ) by rwa [one_div, one_div, inv_inj] at ha,
    show Real.sqrt b = (n : ℝ) by rwa [one_div, one_div, inv_inj] at hb]

theorem IsResonantPair.eq_of_a_eq_sq {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (ha : a = (n : ℝ) ^ 2) : a = b :=
  h.eq_of_eq_a (by rw [ha, Real.sqrt_sq (Nat.cast_nonneg n)])

theorem IsResonantPair.a_eq_sq_of_eq {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (hab : a = b) : a = (n : ℝ) ^ 2 := by
  have h1 : 2 / Real.sqrt a = 2 / (n : ℝ) := by
    have := h.inv_sqrt_add; rw [← hab] at this
    linarith [show 1 / Real.sqrt a + 1 / Real.sqrt a = 2 / Real.sqrt a by ring]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  have hs : Real.sqrt a ≠ 0 := h.sqrt_a_pos.ne'
  rw [← Real.sq_sqrt h.a_pos.le, show Real.sqrt a = (n : ℝ) by field_simp at h1; linarith]

theorem asymmetricPeriod_pos {n : ℕ} (hn : 0 < n) : 0 < asymmetricPeriod n := by
  rw [asymmetricPeriod_def]; exact div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hn)

theorem asymmetricPeriod_nsmul_eq {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * asymmetricPeriod n = 2 * Real.pi := by
  rw [asymmetricPeriod_def]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp

theorem IsResonantPair.half_period_split {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Real.pi / (2 * Real.sqrt a) + Real.pi / (2 * Real.sqrt b) = asymmetricPeriod n / 2 := by
  rw [asymmetricPeriod_def]; have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  rw [show Real.pi / (2 * Real.sqrt a) + Real.pi / (2 * Real.sqrt b) =
    (Real.pi / 2) * (1 / Real.sqrt a + 1 / Real.sqrt b) by ring, h.inv_sqrt_add]; field_simp

theorem IsResonantPair.half_pos_lt_half_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Real.pi / (2 * Real.sqrt a) < asymmetricPeriod n / 2 := by
  linarith [h.half_period_split, div_pos Real.pi_pos (mul_pos two_pos h.sqrt_b_pos)]

theorem asymmetricGamma_pos {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 < a) :
    0 < asymmetricGamma n a := by
  rw [asymmetricGamma_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Nat.cast_pos.mpr hn)) ha)

theorem asymmetricGamma_sq {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (asymmetricGamma n a) ^ 2 = 2 * (n : ℝ) / a := by
  rw [asymmetricGamma_def, Real.sq_sqrt (div_nonneg (by positivity) ha)]

theorem asymmetricAlpha_self (a : ℝ) : asymmetricAlpha a a = 0 := by
  rw [asymmetricAlpha_def]; by_cases ha : 0 < a
  · have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsq := Real.mul_self_sqrt ha.le; field_simp [hsa]; linarith
  · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp ha)]

theorem IsResonantPair.asymmetricAlpha_eq_div {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricAlpha a b = (b - a) / (b * Real.sqrt a) := by
  rw [asymmetricAlpha_def]; have hsa : Real.sqrt a ≠ 0 := h.sqrt_a_pos.ne'
  have hsq := Real.mul_self_sqrt h.a_pos.le; field_simp [hsa, h.b_pos.ne']; linarith

theorem IsResonantPair.asymmetricAlpha_eq_zero_iff {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricAlpha a b = 0 ↔ a = b := by
  rw [h.asymmetricAlpha_eq_div, div_eq_zero_iff,
    or_iff_left (mul_ne_zero h.b_pos.ne' h.sqrt_a_pos.ne'), sub_eq_zero, eq_comm]

theorem IsResonantPair.asymmetricAlpha_sq {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (ha : a = (n : ℝ) ^ 2) : asymmetricAlpha a b = 0 := by
  rw [h.asymmetricAlpha_eq_zero_iff]; exact h.eq_of_a_eq_sq ha

/-! ### 2. Modular representative and `asymmetricCosine` -/

private theorem asymmetricModRep_eq_sub_floor (n : ℕ) (t : ℝ) :
    asymmetricModRep n t =
      t - (⌊(t + asymmetricPeriod n / 2) / asymmetricPeriod n⌋ : ℝ) * asymmetricPeriod n := by
  rw [asymmetricModRep_def]; ring

private theorem asymmetricModRep_half_period {n : ℕ} (hn : 0 < n) :
    asymmetricModRep n (asymmetricPeriod n / 2) = -(asymmetricPeriod n / 2) := by
  rw [asymmetricModRep_eq_sub_floor]
  have hτ : asymmetricPeriod n ≠ 0 := (asymmetricPeriod_pos hn).ne'
  rw [show (asymmetricPeriod n / 2 + asymmetricPeriod n / 2) / asymmetricPeriod n = 1 by
    field_simp [hτ]; ring, Int.floor_one]; push_cast; ring

theorem asymmetricModRep_mem_Ico {n : ℕ} (hn : 0 < n) (t : ℝ) :
    asymmetricModRep n t ∈ Set.Ico (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2) := by
  set τ := asymmetricPeriod n; have hτ : 0 < τ := asymmetricPeriod_pos hn
  have hmul : Int.fract ((t + τ / 2) / τ) * τ = t + τ / 2 - (⌊(t + τ / 2) / τ⌋ : ℝ) * τ := by
    rw [Int.fract, sub_mul, div_mul_cancel₀ _ hτ.ne']
  rw [Set.mem_Ico, asymmetricModRep_eq_sub_floor]
  exact ⟨by linarith [hmul ▸ mul_nonneg (Int.fract_nonneg ((t + τ / 2) / τ)) hτ.le],
    by linarith [hmul ▸ (mul_lt_iff_lt_one_left hτ).mpr (Int.fract_lt_one ((t + τ / 2) / τ))]⟩

theorem asymmetricModRep_eq_self {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ico (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    asymmetricModRep n t = t := by
  set τ := asymmetricPeriod n; have hτ : 0 < τ := asymmetricPeriod_pos hn
  rw [asymmetricModRep_eq_sub_floor, Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (by linarith [ht.1]) hτ.le, (div_lt_one hτ).mpr (by linarith [ht.2])⟩]; simp

theorem asymmetricModRep_periodic (n : ℕ) :
    Function.Periodic (asymmetricModRep n) (asymmetricPeriod n) := fun t ↦ by
  by_cases hn : n = 0
  · subst hn; simp [asymmetricPeriod_def, asymmetricModRep_def]
  · have hτ : asymmetricPeriod n ≠ 0 := (asymmetricPeriod_pos (Nat.pos_of_ne_zero hn)).ne'
    rw [asymmetricModRep_eq_sub_floor, asymmetricModRep_eq_sub_floor,
      show (t + asymmetricPeriod n + asymmetricPeriod n / 2) / asymmetricPeriod n =
        (t + asymmetricPeriod n / 2) / asymmetricPeriod n + 1 by field_simp [hτ]; ring,
      Int.floor_add_one]; push_cast; ring

private theorem asymmetricModRep_add_int_mul (n : ℕ) (k : ℤ) (t : ℝ) :
    asymmetricModRep n (t + (k : ℝ) * asymmetricPeriod n) = asymmetricModRep n t := by
  simpa [zsmul_eq_mul] using (asymmetricModRep_periodic n).int_mul k t

theorem asymmetricCosine_periodic (n : ℕ) (a b : ℝ) :
    Function.Periodic (asymmetricCosine n a b) (asymmetricPeriod n) := fun t ↦ by
  rw [asymmetricCosine_def, asymmetricCosine_def, asymmetricModRep_periodic n t]

theorem asymmetricCosine_periodic_two_pi (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    Function.Periodic (asymmetricCosine n a b) (2 * Real.pi) := by
  have h := (asymmetricCosine_periodic n a b).nat_mul n
  rwa [asymmetricPeriod_nsmul_eq hn] at h

theorem asymmetricCosineBase_even (a b t : ℝ) :
    asymmetricCosineBase a b (-t) = asymmetricCosineBase a b t := by
  rw [asymmetricCosineBase_def, asymmetricCosineBase_def, abs_neg]
  split_ifs <;> simp [Real.cos_neg]

theorem asymmetricCosine_eq_base {n : ℕ} (hn : 0 < n) (a b : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    asymmetricCosine n a b t = asymmetricCosineBase a b t := by
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · rw [asymmetricCosine_def, asymmetricModRep_eq_self hn ⟨ht.1, hlt⟩]
  · rw [heq, asymmetricCosine_def, asymmetricModRep_half_period hn, asymmetricCosineBase_even]

theorem asymmetricCosine_even {n : ℕ} (hn : 0 < n) (a b t : ℝ) :
    asymmetricCosine n a b (-t) = asymmetricCosine n a b t := by
  set τ := asymmetricPeriod n; set u := asymmetricModRep n t
  set k : ℤ := ⌊(t + τ / 2) / τ⌋; have hu := asymmetricModRep_mem_Ico hn t
  have ht_eq : t = u + (k : ℝ) * τ := by have := asymmetricModRep_eq_sub_floor n t; linarith
  rw [show -t = -u + (-k : ℤ) * τ by push_cast; linarith,
    asymmetricCosine_def, asymmetricModRep_add_int_mul, ← asymmetricCosine_def]
  conv_rhs =>
    rw [ht_eq, asymmetricCosine_def, asymmetricModRep_add_int_mul, ← asymmetricCosine_def]
  rw [asymmetricCosine_eq_base hn a b ⟨hu.1, hu.2.le⟩,
    asymmetricCosine_eq_base hn a b ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  exact asymmetricCosineBase_even a b u

theorem asymmetricCosine_zero {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    asymmetricCosine n a b 0 = 1 := by
  have hτ : 0 < asymmetricPeriod n := asymmetricPeriod_pos hn
  rw [asymmetricCosine_eq_base hn a b ⟨by linarith, by linarith⟩, asymmetricCosineBase_def,
    ite_eq_left_iff.mpr fun hn' ↦ (hn' (by rw [abs_zero]; positivity)).elim,
    mul_zero, Real.cos_zero]

private theorem sqrt_mul_half_pi_div {a : ℝ} (ha : 0 < Real.sqrt a) :
    Real.sqrt a * (Real.pi / (2 * Real.sqrt a)) = Real.pi / 2 := by field_simp [ha.ne']

theorem asymmetricCosine_eq_cos {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : |t| ≤ Real.pi / (2 * Real.sqrt a)) :
    asymmetricCosine n a b t = Real.cos (Real.sqrt a * t) := by
  have hIcc : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2) := by
    rw [Set.mem_Icc, ← abs_le]; exact ht.trans h.half_pos_lt_half_period.le
  rw [asymmetricCosine_eq_base h.n_pos a b hIcc, asymmetricCosineBase_def,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]

theorem asymmetricCosine_eq_neg_sin {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht₁ : Real.pi / (2 * Real.sqrt a) ≤ |t|) (ht₂ : |t| ≤ asymmetricPeriod n / 2) :
    asymmetricCosine n a b t =
      -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (|t| - Real.pi / (2 * Real.sqrt a))) := by
  rw [asymmetricCosine_eq_base h.n_pos a b (Set.mem_Icc.mpr (abs_le.mp ht₂)),
    asymmetricCosineBase_def]
  split_ifs with hle
  · have heq : |t| = Real.pi / (2 * Real.sqrt a) := le_antisymm hle ht₁
    rw [heq, sub_self, mul_zero, Real.sin_zero, mul_zero]
    rcases (abs_eq (div_nonneg Real.pi_pos.le (by positivity))).mp heq with hpos | hneg
    · rw [hpos, sqrt_mul_half_pi_div h.sqrt_a_pos, Real.cos_pi_div_two]
    · rw [hneg, mul_neg, sqrt_mul_half_pi_div h.sqrt_a_pos, Real.cos_neg, Real.cos_pi_div_two]
  · rfl

theorem asymmetricCosine_half_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosine n a b (asymmetricPeriod n / 2) = -Real.sqrt (a / b) := by
  have hτ : 0 < asymmetricPeriod n / 2 := half_pos (asymmetricPeriod_pos h.n_pos)
  rw [asymmetricCosine_eq_neg_sin h (by rw [abs_of_pos hτ]; exact h.half_pos_lt_half_period.le)
    (by rw [abs_of_pos hτ]), abs_of_pos hτ,
    show asymmetricPeriod n / 2 - Real.pi / (2 * Real.sqrt a) = Real.pi / (2 * Real.sqrt b) by
      linarith [h.half_period_split],
    sqrt_mul_half_pi_div h.sqrt_b_pos, Real.sin_pi_div_two, mul_one]

theorem asymmetricCosine_symm_eq_cos {n : ℕ} (hn : 0 < n) (t : ℝ) :
    asymmetricCosine n ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) t = Real.cos ((n : ℝ) * t) := by
  have hpair := isResonantPair_sq_self hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : Real.sqrt ((n : ℝ) ^ 2) = (n : ℝ) := Real.sqrt_sq hn_pos.le
  set u := asymmetricModRep n t
  set k : ℤ := ⌊(t + asymmetricPeriod n / 2) / asymmetricPeriod n⌋
  have hu := asymmetricModRep_mem_Ico hn t
  have ht_eq : t = u + (k : ℝ) * asymmetricPeriod n := by
    have := asymmetricModRep_eq_sub_floor n t; linarith
  rw [ht_eq, asymmetricCosine_def, asymmetricModRep_add_int_mul, ← asymmetricCosine_def,
    mul_add, mul_left_comm, asymmetricPeriod_nsmul_eq hn,
    Real.cos_add_int_mul_two_pi ((n : ℝ) * u) k]
  by_cases hle : |u| ≤ Real.pi / (2 * Real.sqrt ((n : ℝ) ^ 2))
  · rw [asymmetricCosine_eq_cos hpair hle, hsqrt]
  · rw [asymmetricCosine_eq_neg_sin hpair (le_of_not_ge hle) (abs_le.mpr ⟨hu.1, hu.2.le⟩), hsqrt,
      div_self (by positivity), Real.sqrt_one, neg_one_mul,
      show (n : ℝ) * (|u| - Real.pi / (2 * (n : ℝ))) = (n : ℝ) * |u| - Real.pi / 2 by
        field_simp [hn_pos.ne'], Real.sin_sub_pi_div_two, neg_neg]
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]

/-! ### 3. Regularity (`C^2`), `asymmetricSine`, ODE, energy, Wronskian, and monotonicity -/

private noncomputable def sinPosPiece (a b t : ℝ) : ℝ :=
  -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (t - Real.pi / (2 * Real.sqrt a)))

private noncomputable def asymmetricSinePiece (a b t : ℝ) : ℝ :=
  if t ≤ -(Real.pi / (2 * Real.sqrt a)) then
    Real.sqrt a * Real.cos (Real.sqrt b * (-t - Real.pi / (2 * Real.sqrt a)))
  else if t ≤ Real.pi / (2 * Real.sqrt a) then
    -Real.sqrt a * Real.sin (Real.sqrt a * t)
  else
    -Real.sqrt a * Real.cos (Real.sqrt b * (t - Real.pi / (2 * Real.sqrt a)))

private theorem period_eq_pi_div_sqrt_add {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricPeriod n = Real.pi / Real.sqrt a + Real.pi / Real.sqrt b := by
  linarith [h.half_period_split,
    show Real.pi / (2 * Real.sqrt a) * 2 = Real.pi / Real.sqrt a by ring,
    show Real.pi / (2 * Real.sqrt b) * 2 = Real.pi / Real.sqrt b by ring]

private theorem sinPosPiece_add_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    sinPosPiece a b (t + asymmetricPeriod n) = sinPosPiece a b (-t) := by
  rw [sinPosPiece, sinPosPiece]
  have harg : Real.sqrt b * (t + asymmetricPeriod n - Real.pi / (2 * Real.sqrt a)) =
      Real.pi - Real.sqrt b * (-t - Real.pi / (2 * Real.sqrt a)) := by
    rw [period_eq_pi_div_sqrt_add h]; field_simp [h.sqrt_b_pos.ne']; ring
  rw [harg, Real.sin_pi_sub]

private theorem asymmetricCosine_eq_sinPosPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {t : ℝ} (ht₁ : Real.pi / (2 * Real.sqrt a) ≤ t)
    (ht₂ : t < asymmetricPeriod n - Real.pi / (2 * Real.sqrt a)) :
    asymmetricCosine n a b t = sinPosPiece a b t := by
  set τ := asymmetricPeriod n; set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  have ht₀_lt : t₀ < τ / 2 := h.half_pos_lt_half_period
  by_cases hmid : t ≤ τ / 2
  · rw [asymmetricCosine_eq_base h.n_pos a b ⟨by linarith, hmid⟩, asymmetricCosineBase_def]
    have habs : |t| = t := abs_of_nonneg (ht₀_pos.le.trans ht₁)
    split_ifs with hle
    · rw [le_antisymm (by linarith [habs]) ht₁, sinPosPiece, sqrt_mul_half_pi_div h.sqrt_a_pos,
        Real.cos_pi_div_two, sub_self, mul_zero, Real.sin_zero, mul_zero]
    · rw [sinPosPiece, habs]
  · have hgt : τ / 2 < t := lt_of_not_ge hmid
    rw [← (asymmetricCosine_periodic n a b).sub_eq t,
      asymmetricCosine_eq_base h.n_pos a b ⟨by linarith, by linarith⟩, asymmetricCosineBase_def,
      ite_eq_right_iff.mpr fun hle ↦ by rw [abs_of_neg (by linarith)] at hle; linarith,
      abs_of_neg (by linarith)]
    exact (sinPosPiece_add_period h (t - τ)).symm.trans (by dsimp [τ]; rw [sub_add_cancel])

private theorem asymmetricCosine_eq_sinNegPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {t : ℝ} (ht₁ : -(asymmetricPeriod n - Real.pi / (2 * Real.sqrt a)) < t)
    (ht₂ : t ≤ -(Real.pi / (2 * Real.sqrt a))) :
    asymmetricCosine n a b t = sinPosPiece a b (-t) := by
  rw [← asymmetricCosine_even h.n_pos]
  exact asymmetricCosine_eq_sinPosPiece h (by linarith) (by linarith)

private theorem hasDerivAt_glue {f g₁ g₂ : ℝ → ℝ} {c d : ℝ}
    (h₁ : HasDerivAt g₁ d c) (h₂ : HasDerivAt g₂ d c)
    (heq₁ : f =ᶠ[nhdsWithin c (Set.Iic c)] g₁) (heq₂ : f =ᶠ[nhdsWithin c (Set.Ici c)] g₂)
    (hfc₁ : f c = g₁ c) (hfc₂ : f c = g₂ c) : HasDerivAt f d c := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := c)]
  exact (h₁.hasDerivWithinAt.congr_of_eventuallyEq heq₁ hfc₁).union
    (h₂.hasDerivWithinAt.congr_of_eventuallyEq heq₂ hfc₂)

private theorem hasDerivAt_three_piece {f f' gL gL' gM gM' gR gR' : ℝ → ℝ} {L c₁ c₂ R x : ℝ}
    (hL : L < c₁) (hM : c₁ < c₂) (hR : c₂ < R) (hx : x ∈ Set.Ioo L R)
    (eqL : ∀ s ∈ Set.Ioc L c₁, f s = gL s) (eqM : ∀ s ∈ Set.Icc c₁ c₂, f s = gM s)
    (eqR : ∀ s ∈ Set.Ico c₂ R, f s = gR s)
    (dL : ∀ s, HasDerivAt gL (gL' s) s) (dM : ∀ s, HasDerivAt gM (gM' s) s)
    (dR : ∀ s, HasDerivAt gR (gR' s) s)
    (eq'L : ∀ s ∈ Set.Ioc L c₁, f' s = gL' s) (eq'M : ∀ s ∈ Set.Icc c₁ c₂, f' s = gM' s)
    (eq'R : ∀ s ∈ Set.Ico c₂ R, f' s = gR' s)
    (jc₁ : gL' c₁ = gM' c₁) (jc₂ : gM' c₂ = gR' c₂) : HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x c₁ with h1 | rfl | h2
  · rw [eq'L x ⟨hx.1, h1.le⟩]
    exact (dL x).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx.1, h1⟩] with s hs; exact eqL s ⟨hs.1, hs.2.le⟩)
  · rw [eq'L x ⟨hL, le_refl _⟩]
    exact hasDerivAt_glue (dL x) (jc₁ ▸ dM x)
      (by filter_upwards [Ioc_mem_nhdsLE hL] with s hs; exact eqL s hs)
      (by filter_upwards [Icc_mem_nhdsGE hM] with s hs; exact eqM s hs)
      (eqL x ⟨hL, le_refl _⟩) (eqM x ⟨le_refl _, hM.le⟩)
  · rcases lt_trichotomy x c₂ with h3 | rfl | h4
    · rw [eq'M x ⟨h2.le, h3.le⟩]
      exact (dM x).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h2, h3⟩] with s hs; exact eqM s ⟨hs.1.le, hs.2.le⟩)
    · rw [eq'M x ⟨hM.le, le_refl _⟩]
      exact hasDerivAt_glue (dM x) (jc₂ ▸ dR x)
        (by filter_upwards [Icc_mem_nhdsLE hM] with s hs; exact eqM s hs)
        (by filter_upwards [Ico_mem_nhdsGE hR] with s hs; exact eqR s hs)
        (eqM x ⟨hM.le, le_refl _⟩) (eqR x ⟨le_refl _, hR⟩)
    · rw [eq'R x ⟨h4.le, hx.2⟩]
      exact (dR x).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h4, hx.2⟩] with s hs; exact eqR s ⟨hs.1.le, hs.2⟩)

private theorem hasDerivAt_of_periodic_Ico {f : ℝ → ℝ} (g : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (hf : Function.Periodic f (asymmetricPeriod n))
    (hg : Function.Periodic g (asymmetricPeriod n))
    (hIco : ∀ u ∈ Set.Ico (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2),
      HasDerivAt f (g u) u) (t : ℝ) : HasDerivAt f (g t) t := by
  set τ := asymmetricPeriod n; set u := asymmetricModRep n t; set k : ℤ := ⌊(t + τ / 2) / τ⌋
  have hu := asymmetricModRep_mem_Ico hn t
  have hu_eq : t - (k : ℝ) * τ = u := (asymmetricModRep_eq_sub_floor n t).symm
  have hgu : g u = g t := hu_eq ▸ hg.sub_int_mul_eq k
  have hderiv_u : HasDerivAt f (g t) (t - (k : ℝ) * τ) := by rw [hu_eq, ← hgu]; exact hIco u hu
  have hcomp := hderiv_u.comp t ((hasDerivAt_id t).sub_const _)
  change HasDerivAt (fun s ↦ f (s - (k : ℝ) * τ)) (g t * 1) t at hcomp
  rw [mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hf.sub_int_mul_eq k).symm)

private theorem hasDerivAt_sinPosPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    HasDerivAt (sinPosPiece a b)
      (-Real.sqrt a * Real.cos (Real.sqrt b * (t - Real.pi / (2 * Real.sqrt a)))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt b * (s - Real.pi / (2 * Real.sqrt a)))
      (Real.sqrt b) t := by simpa using ((hasDerivAt_id t).sub_const _).const_mul (Real.sqrt b)
  change HasDerivAt (fun s ↦ -Real.sqrt (a / b) *
    Real.sin (Real.sqrt b * (s - Real.pi / (2 * Real.sqrt a)))) _ t
  refine (harg.sin.const_mul (-Real.sqrt (a / b))).congr_deriv ?_
  have hcoef : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div h.a_pos.le]; field_simp [h.sqrt_b_pos.ne']
  rw [← hcoef]; ring

private theorem hasDerivAt_asymmetricCosine_piece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (t : ℝ) :
    HasDerivAt (asymmetricCosine n a b) (asymmetricSinePiece a b (asymmetricModRep n t)) t := by
  refine hasDerivAt_of_periodic_Ico (fun s ↦ asymmetricSinePiece a b (asymmetricModRep n s))
    h.n_pos (asymmetricCosine_periodic n a b)
    (fun s ↦ by dsimp only; rw [asymmetricModRep_periodic]) (fun u hu ↦ ?_) t
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  have ht₀_lt : t₀ < asymmetricPeriod n / 2 := h.half_pos_lt_half_period
  rw [asymmetricModRep_eq_self h.n_pos hu]
  refine hasDerivAt_three_piece
    (gL' := fun s ↦ Real.sqrt a * Real.cos (Real.sqrt b * (-s - t₀)))
    (gM' := fun s ↦ -Real.sqrt a * Real.sin (Real.sqrt a * s))
    (L := -(asymmetricPeriod n - t₀)) (c₁ := -t₀) (c₂ := t₀)
    (R := asymmetricPeriod n - t₀) (by linarith) (by linarith) (by linarith)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
    (fun s hs ↦ asymmetricCosine_eq_sinNegPiece h hs.1 hs.2)
    (fun s hs ↦ asymmetricCosine_eq_cos h (abs_le.mpr hs))
    (fun s hs ↦ asymmetricCosine_eq_sinPosPiece h hs.1 hs.2)
    (fun s ↦ ((hasDerivAt_sinPosPiece h (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by
      ring))
    (fun s ↦ by
      have harg : HasDerivAt (fun x : ℝ ↦ Real.sqrt a * x) (Real.sqrt a) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.sqrt a)
      exact harg.cos.congr_deriv (by ring))
    (hasDerivAt_sinPosPiece h)
    (fun s hs ↦ by rw [asymmetricSinePiece, ite_eq_left_iff.mpr fun hn ↦ (hn hs.2).elim])
    (fun s hs ↦ by
      rw [asymmetricSinePiece]; by_cases h1 : s ≤ -t₀
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim, le_antisymm h1 hs.1,
          show Real.sqrt b * (- -t₀ - t₀) = 0 by ring, Real.cos_zero, mul_neg,
          sqrt_mul_half_pi_div h.sqrt_a_pos, Real.sin_neg, Real.sin_pi_div_two]; ring
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn hs.2).elim])
    (fun s hs ↦ by
      rw [asymmetricSinePiece, ite_eq_right_iff.mpr fun hc ↦ by dsimp [t₀] at hs; linarith [hs.1]]
      by_cases h2 : s ≤ t₀
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim, le_antisymm h2 hs.1, sub_self, mul_zero,
          Real.cos_zero, sqrt_mul_half_pi_div h.sqrt_a_pos, Real.sin_pi_div_two]
      · rw [ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim])
    (by rw [show Real.sqrt b * (- -t₀ - t₀) = 0 by ring, Real.cos_zero, mul_neg,
      sqrt_mul_half_pi_div h.sqrt_a_pos, Real.sin_neg, Real.sin_pi_div_two]; ring)
    (by rw [sub_self, mul_zero, Real.cos_zero, sqrt_mul_half_pi_div h.sqrt_a_pos,
      Real.sin_pi_div_two])

theorem hasDerivAt_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    HasDerivAt (asymmetricCosine n a b) (asymmetricSine n a b t) t := by
  have hd := hasDerivAt_asymmetricCosine_piece h t
  rwa [show asymmetricSine n a b t = asymmetricSinePiece a b (asymmetricModRep n t) by
    rw [asymmetricSine_def]; exact hd.deriv]

theorem differentiable_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Differentiable ℝ (asymmetricCosine n a b) :=
  fun t ↦ (hasDerivAt_asymmetricCosine h t).differentiableAt

private theorem asymmetricSine_eq_piece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    asymmetricSine n a b t = asymmetricSinePiece a b (asymmetricModRep n t) := by
  rw [asymmetricSine_def]; exact (hasDerivAt_asymmetricCosine_piece h t).deriv

theorem asymmetricSine_eq_on_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    asymmetricSine n a b t =
      if t ≤ -Real.pi / (2 * Real.sqrt a) then
        Real.sqrt a * Real.cos (Real.sqrt b * (-t - Real.pi / (2 * Real.sqrt a)))
      else if t ≤ Real.pi / (2 * Real.sqrt a) then
        -Real.sqrt a * Real.sin (Real.sqrt a * t)
      else
        -Real.sqrt a * Real.cos (Real.sqrt b * (t - Real.pi / (2 * Real.sqrt a))) := by
  rw [asymmetricSine_eq_piece h t]
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · rw [asymmetricModRep_eq_self h.n_pos ⟨ht.1, hlt⟩, asymmetricSinePiece, neg_div]
  · rw [heq, asymmetricModRep_half_period h.n_pos, asymmetricSinePiece]
    have ht₀_pos : 0 < Real.pi / (2 * Real.sqrt a) :=
      div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
    have ht₀_lt := h.half_pos_lt_half_period
    have harg : Real.sqrt b * (asymmetricPeriod n / 2 - Real.pi / (2 * Real.sqrt a)) =
        Real.pi / 2 := by
      rw [show asymmetricPeriod n / 2 - Real.pi / (2 * Real.sqrt a) =
        Real.pi / (2 * Real.sqrt b) by linarith [h.half_period_split]]
      exact sqrt_mul_half_pi_div h.sqrt_b_pos
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith)).elim,
      ite_eq_right_iff.mpr fun hle ↦ by rw [neg_div] at hle; linarith,
      ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht₀_lt)]
    have harg' : Real.sqrt b * (- -(asymmetricPeriod n / 2) - Real.pi / (2 * Real.sqrt a)) =
        Real.pi / 2 := by simpa using harg
    rw [harg, harg', Real.cos_pi_div_two, mul_zero, mul_zero]

theorem asymmetricSine_periodic (n : ℕ) (a b : ℝ) :
    Function.Periodic (asymmetricSine n a b) (asymmetricPeriod n) := fun t ↦ by
  rw [asymmetricSine_def, asymmetricSine_def, ← deriv_comp_add_const]
  congr 1; ext s; exact asymmetricCosine_periodic n a b s

theorem asymmetricSine_periodic_two_pi (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    Function.Periodic (asymmetricSine n a b) (2 * Real.pi) := by
  have h := (asymmetricSine_periodic n a b).nat_mul n
  rwa [asymmetricPeriod_nsmul_eq hn] at h

theorem asymmetricSine_odd {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    asymmetricSine n a b (-t) = -asymmetricSine n a b t := by
  have hderiv := (hasDerivAt_asymmetricCosine h (-t)).comp t (hasDerivAt_id t).neg
  change HasDerivAt (fun s : ℝ ↦ asymmetricCosine n a b (-s))
    (asymmetricSine n a b (-t) * -1) t at hderiv
  rw [show (fun s : ℝ ↦ asymmetricCosine n a b (-s)) = asymmetricCosine n a b from
    funext (asymmetricCosine_even h.n_pos a b)] at hderiv
  linarith [(hasDerivAt_asymmetricCosine h t).unique hderiv]

theorem asymmetricSine_zero {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricSine n a b 0 = 0 := by
  have hodd := asymmetricSine_odd h 0; rw [neg_zero] at hodd; linarith

theorem asymmetricSine_half_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricSine n a b (asymmetricPeriod n / 2) = 0 := by
  have hper := (asymmetricSine_periodic n a b).sub_eq (asymmetricPeriod n / 2)
  rw [show asymmetricPeriod n / 2 - asymmetricPeriod n = -(asymmetricPeriod n / 2) by ring,
    asymmetricSine_odd h] at hper; linarith

private theorem asymmetricSine_eq_dcosPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-(Real.pi / (2 * Real.sqrt a))) (Real.pi / (2 * Real.sqrt a))) :
    asymmetricSine n a b t = -Real.sqrt a * Real.sin (Real.sqrt a * t) := by
  have ht₀_lt := h.half_pos_lt_half_period
  rw [asymmetricSine_eq_on_Icc h ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h1 h2
  · rw [le_antisymm (by rwa [neg_div] at h1) ht.1, mul_neg, sqrt_mul_half_pi_div h.sqrt_a_pos,
      Real.sin_neg, Real.sin_pi_div_two,
      show Real.sqrt b * (- -(Real.pi / (2 * Real.sqrt a)) - Real.pi / (2 * Real.sqrt a)) = 0
        by ring, Real.cos_zero]; ring
  · rfl
  · exact (h2 ht.2).elim

private theorem asymmetricSine_eq_dsinPosPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {t : ℝ} (ht₁ : Real.pi / (2 * Real.sqrt a) ≤ t)
    (ht₂ : t < asymmetricPeriod n - Real.pi / (2 * Real.sqrt a)) :
    asymmetricSine n a b t =
      -Real.sqrt a * Real.cos (Real.sqrt b * (t - Real.pi / (2 * Real.sqrt a))) := by
  set τ := asymmetricPeriod n; set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  by_cases hmid : t ≤ τ / 2
  · rw [asymmetricSine_eq_on_Icc h ⟨by linarith, hmid⟩]; split_ifs with h1 h2
    · rw [neg_div] at h1; linarith
    · rw [le_antisymm h2 ht₁, sub_self, mul_zero, Real.cos_zero,
        sqrt_mul_half_pi_div h.sqrt_a_pos, Real.sin_pi_div_two]
    · rfl
  · have hgt : τ / 2 < t := lt_of_not_ge hmid
    rw [← (asymmetricSine_periodic n a b).sub_eq t,
      asymmetricSine_eq_on_Icc h ⟨by linarith, by linarith⟩,
      ite_eq_left_iff.mpr fun hn ↦ (hn (by rw [neg_div]; linarith)).elim]
    have harg : Real.sqrt b * (-(t - τ) - Real.pi / (2 * Real.sqrt a)) =
        Real.pi - Real.sqrt b * (t - t₀) := by
      dsimp [τ, t₀]; rw [period_eq_pi_div_sqrt_add h]; field_simp [h.sqrt_b_pos.ne']; ring
    rw [harg, Real.cos_pi_sub]; ring

private theorem asymmetricSine_eq_dsinNegPiece {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {t : ℝ} (ht₁ : -(asymmetricPeriod n - Real.pi / (2 * Real.sqrt a)) < t)
    (ht₂ : t ≤ -(Real.pi / (2 * Real.sqrt a))) :
    asymmetricSine n a b t =
      Real.sqrt a * Real.cos (Real.sqrt b * (-t - Real.pi / (2 * Real.sqrt a))) := by
  have hneg := asymmetricSine_eq_dsinPosPiece h (t := -t) (by linarith) (by linarith)
  rw [asymmetricSine_odd h] at hneg; linarith

theorem hasDerivAt_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    HasDerivAt (asymmetricSine n a b)
      (-a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0) t := by
  refine hasDerivAt_of_periodic_Ico
    (fun s ↦ -a * max (asymmetricCosine n a b s) 0 + b * max (-asymmetricCosine n a b s) 0)
    h.n_pos (asymmetricSine_periodic n a b)
    (fun s ↦ by dsimp only; rw [asymmetricCosine_periodic]) (fun u hu ↦ ?_) t
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  have ht₀_lt := h.half_pos_lt_half_period
  have hper := period_eq_pi_div_sqrt_add h
  have h2t₀ : 2 * t₀ = Real.pi / Real.sqrt a := by dsimp [t₀]; ring
  have hsqrt_ab : b * Real.sqrt (a / b) = Real.sqrt a * Real.sqrt b := by
    rw [Real.sqrt_div h.a_pos.le]; nth_rw 1 [← Real.mul_self_sqrt h.b_pos.le]
    field_simp [h.sqrt_b_pos.ne']
  have hC_neg_rhs : ∀ {s θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi →
      asymmetricCosine n a b s = -Real.sqrt (a / b) * Real.sin θ →
      -a * max (asymmetricCosine n a b s) 0 + b * max (-asymmetricCosine n a b s) 0 =
        Real.sqrt a * Real.sqrt b * Real.sin θ := fun {s θ} hθ0 hθpi hC ↦ by
    have hle0 : asymmetricCosine n a b s ≤ 0 := hC ▸
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
    rw [max_eq_right hle0, max_eq_left (neg_nonneg.mpr hle0), hC,
      show -a * 0 + b * -(-Real.sqrt (a / b) * Real.sin θ) =
        (b * Real.sqrt (a / b)) * Real.sin θ by ring, hsqrt_ab]
  refine hasDerivAt_three_piece (L := -(asymmetricPeriod n - t₀)) (c₁ := -t₀) (c₂ := t₀)
    (R := asymmetricPeriod n - t₀) (by linarith) (by linarith) (by linarith)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
    (fun s hs ↦ asymmetricSine_eq_dsinNegPiece h hs.1 hs.2)
    (fun s hs ↦ asymmetricSine_eq_dcosPiece h hs)
    (fun s hs ↦ asymmetricSine_eq_dsinPosPiece h hs.1 hs.2)
    (fun x ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt b * (-s - t₀)) (-Real.sqrt b) x := by
        simpa using ((hasDerivAt_id x).neg.sub_const _).const_mul (Real.sqrt b)
      exact (harg.cos.const_mul (Real.sqrt a)).congr_deriv (by
        change _ = Real.sqrt a * Real.sqrt b * Real.sin (Real.sqrt b * (-x - t₀)); ring))
    (fun x ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.sqrt a)
      refine (harg.sin.const_mul (-Real.sqrt a)).congr_deriv ?_
      rw [show -Real.sqrt a * (Real.cos (Real.sqrt a * x) * Real.sqrt a) =
        -(Real.sqrt a * Real.sqrt a) * Real.cos (Real.sqrt a * x) by ring,
        Real.mul_self_sqrt h.a_pos.le])
    (fun x ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt b * (s - t₀)) (Real.sqrt b) x := by
        simpa using ((hasDerivAt_id x).sub_const _).const_mul (Real.sqrt b)
      exact (harg.cos.const_mul (-Real.sqrt a)).congr_deriv (by
        change _ = Real.sqrt a * Real.sqrt b * Real.sin (Real.sqrt b * (x - t₀)); ring))
    (fun s hs ↦ hC_neg_rhs (mul_nonneg h.sqrt_b_pos.le (by linarith [hs.2])) (by
      have hm := mul_le_mul_of_nonneg_left (show -s - t₀ ≤ Real.pi / Real.sqrt b by
        linarith [hs.1, hper, h2t₀]) h.sqrt_b_pos.le
      rwa [mul_div_cancel₀ _ h.sqrt_b_pos.ne'] at hm)
      (asymmetricCosine_eq_sinNegPiece h hs.1 hs.2))
    (fun s hs ↦ by
      have hC := asymmetricCosine_eq_cos h (abs_le.mpr hs)
      have hm := mul_le_mul_of_nonneg_left hs.1 h.sqrt_a_pos.le
      have hp := mul_le_mul_of_nonneg_left hs.2 h.sqrt_a_pos.le
      rw [mul_neg, sqrt_mul_half_pi_div h.sqrt_a_pos] at hm
      rw [sqrt_mul_half_pi_div h.sqrt_a_pos] at hp
      have hnn : 0 ≤ asymmetricCosine n a b s := hC ▸ Real.cos_nonneg_of_mem_Icc ⟨hm, hp⟩
      rw [max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn), hC]; ring)
    (fun s hs ↦ hC_neg_rhs (mul_nonneg h.sqrt_b_pos.le (by linarith [hs.1])) (by
      have hm := mul_le_mul_of_nonneg_left (show s - t₀ ≤ Real.pi / Real.sqrt b by
        linarith [hs.2, hper, h2t₀]) h.sqrt_b_pos.le
      rwa [mul_div_cancel₀ _ h.sqrt_b_pos.ne'] at hm)
      (asymmetricCosine_eq_sinPosPiece h hs.1 hs.2))
    (by rw [show Real.sqrt b * (- -t₀ - t₀) = 0 by ring, Real.sin_zero, mul_zero,
      mul_neg, sqrt_mul_half_pi_div h.sqrt_a_pos, Real.cos_neg, Real.cos_pi_div_two, mul_zero])
    (by rw [sub_self, mul_zero, Real.sin_zero, mul_zero, sqrt_mul_half_pi_div h.sqrt_a_pos,
      Real.cos_pi_div_two, mul_zero])

theorem deriv_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    deriv (asymmetricSine n a b) t =
      -a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0 :=
  (hasDerivAt_asymmetricSine h t).deriv

theorem differentiable_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Differentiable ℝ (asymmetricSine n a b) :=
  fun t ↦ (hasDerivAt_asymmetricSine h t).differentiableAt

theorem continuous_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Continuous (asymmetricCosine n a b) := (differentiable_asymmetricCosine h).continuous

theorem continuous_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Continuous (asymmetricSine n a b) := (differentiable_asymmetricSine h).continuous

theorem contDiff_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ContDiff ℝ 1 (asymmetricSine n a b) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_asymmetricSine h, by simp, ?_⟩
  rw [contDiff_zero, show deriv (asymmetricSine n a b) = fun t : ℝ ↦
      -a * max (asymmetricCosine n a b t) 0 + b * max (-asymmetricCosine n a b t) 0 from
    funext (deriv_asymmetricSine h)]
  have hc := continuous_asymmetricCosine h
  exact (continuous_const.mul (hc.max continuous_const)).add
    (continuous_const.mul (hc.neg.max continuous_const))

theorem contDiff_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ContDiff ℝ 2 (asymmetricCosine n a b) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_asymmetricCosine h, by simp, ?_⟩
  rw [show deriv (asymmetricCosine n a b) = asymmetricSine n a b from
    funext (fun t ↦ (asymmetricSine_def n a b t).symm)]
  exact contDiff_asymmetricSine h

private theorem hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with u hu; rw [max_eq_right (le_of_lt hu)]; ring)
  · rw [max_self, mul_zero]
    exact hasDerivAt_glue (hasDerivAt_const (0 : ℝ) 0)
      (by simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; rw [max_eq_right hu]; simp)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; rw [max_eq_left hu])
      (by simp) (by simp)
  · rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    exact hd.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with u hu; rw [max_eq_left (le_of_lt hu)])

theorem asymmetricCosine_energy_identity {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (t : ℝ) :
    (asymmetricSine n a b t) ^ 2 + a * (max (asymmetricCosine n a b t) 0) ^ 2 +
        b * (max (-asymmetricCosine n a b t) 0) ^ 2 = a := by
  let E : ℝ → ℝ := fun s ↦ (asymmetricSine n a b s) ^ 2 +
    a * (max (asymmetricCosine n a b s) 0) ^ 2 + b * (max (-asymmetricCosine n a b s) 0) ^ 2
  have hEdiff : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have h1 := (hasDerivAt_asymmetricSine h s).fun_pow 2
    have h2 := ((hasDerivAt_posPart_sq (asymmetricCosine n a b s)).comp s
      (hasDerivAt_asymmetricCosine h s)).const_mul a
    have h3 := ((hasDerivAt_posPart_sq (-asymmetricCosine n a b s)).comp s
      (hasDerivAt_asymmetricCosine h s).neg).const_mul b
    refine ((h1.add h2).add h3).congr_deriv ?_; ring
  have hconst : E t = E 0 := is_const_of_deriv_eq_zero (fun s ↦ (hEdiff s).differentiableAt)
    (fun s ↦ (hEdiff s).deriv) t 0
  change E t = a
  rw [hconst]; dsimp [E]; rw [asymmetricSine_zero h, asymmetricCosine_zero h.n_pos]; norm_num

theorem asymmetricCosine_wronskian {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    (asymmetricSine n a b t) ^ 2 -
        asymmetricCosine n a b t * deriv (asymmetricSine n a b) t = a := by
  rw [deriv_asymmetricSine h t]; have hE := asymmetricCosine_energy_identity h t
  by_cases hC : 0 ≤ asymmetricCosine n a b t
  · rw [max_eq_left hC, max_eq_right (neg_nonpos.mpr hC)] at hE ⊢
    linarith [show -asymmetricCosine n a b t * (-a * asymmetricCosine n a b t + b * 0) =
      a * asymmetricCosine n a b t ^ 2 by ring]
  · have hC_neg : asymmetricCosine n a b t ≤ 0 := (not_le.mp hC).le
    rw [max_eq_right hC_neg, max_eq_left (neg_nonneg.mpr hC_neg)] at hE ⊢
    linarith [show -asymmetricCosine n a b t * (-a * 0 + b * -asymmetricCosine n a b t) =
      b * (-asymmetricCosine n a b t) ^ 2 by ring]

theorem asymmetricCosine_le_one {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    asymmetricCosine n a b t ≤ 1 := by
  have hE := asymmetricCosine_energy_identity h t
  have hle : a * (max (asymmetricCosine n a b t) 0) ^ 2 ≤ a := by
    linarith [sq_nonneg (asymmetricSine n a b t),
      mul_nonneg h.b_pos.le (sq_nonneg (max (-asymmetricCosine n a b t) 0))]
  have hsq : (max (asymmetricCosine n a b t) 0) ^ 2 ≤ 1 ^ 2 := by nlinarith [h.a_pos]
  exact (le_max_left _ _).trans (by nlinarith [le_max_right (asymmetricCosine n a b t) 0])

theorem neg_sqrt_div_le_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (t : ℝ) : -Real.sqrt (a / b) ≤ asymmetricCosine n a b t := by
  have hE := asymmetricCosine_energy_identity h t
  have hle : b * (max (-asymmetricCosine n a b t) 0) ^ 2 ≤ a := by
    linarith [sq_nonneg (asymmetricSine n a b t),
      mul_nonneg h.a_pos.le (sq_nonneg (max (asymmetricCosine n a b t) 0))]
  have hdiv : (max (-asymmetricCosine n a b t) 0) ^ 2 ≤ Real.sqrt (a / b) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg h.a_pos.le h.b_pos.le)]; exact (le_div_iff₀' h.b_pos).mpr hle
  have hmax : max (-asymmetricCosine n a b t) 0 ≤ Real.sqrt (a / b) := by
    nlinarith [le_max_right (-asymmetricCosine n a b t) 0, Real.sqrt_nonneg (a / b)]
  linarith [le_max_left (-asymmetricCosine n a b t) 0]

theorem abs_asymmetricCosine_le {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    |asymmetricCosine n a b t| ≤ max 1 (Real.sqrt (a / b)) := by
  have hlo := neg_sqrt_div_le_asymmetricCosine h t
  exact abs_le.mpr ⟨by linarith [le_max_right 1 (Real.sqrt (a / b))],
    (asymmetricCosine_le_one h t).trans (le_max_left _ _)⟩

theorem abs_asymmetricSine_le {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    |asymmetricSine n a b t| ≤ Real.sqrt a := by
  have hE := asymmetricCosine_energy_identity h t
  have hsq : (asymmetricSine n a b t) ^ 2 ≤ Real.sqrt a ^ 2 := by
    rw [Real.sq_sqrt h.a_pos.le]
    linarith [mul_nonneg h.a_pos.le (sq_nonneg (max (asymmetricCosine n a b t) 0)),
      mul_nonneg h.b_pos.le (sq_nonneg (max (-asymmetricCosine n a b t) 0))]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg a))

theorem abs_deriv_asymmetricSine_le {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    |deriv (asymmetricSine n a b) t| ≤ max a (Real.sqrt (a * b)) := by
  rw [deriv_asymmetricSine h t]; by_cases hC : 0 ≤ asymmetricCosine n a b t
  · rw [max_eq_left hC, max_eq_right (neg_nonpos.mpr hC), mul_zero, add_zero, abs_mul,
      abs_neg, abs_of_pos h.a_pos, abs_of_nonneg hC]
    exact (mul_le_of_le_one_right h.a_pos.le (asymmetricCosine_le_one h t)).trans (le_max_left _ _)
  · have hC_neg : asymmetricCosine n a b t ≤ 0 := (not_le.mp hC).le
    rw [max_eq_right hC_neg, max_eq_left (neg_nonneg.mpr hC_neg), mul_zero, zero_add, abs_mul,
      abs_of_pos h.b_pos, abs_of_nonneg (neg_nonneg.mpr hC_neg)]
    have hmul := mul_le_mul_of_nonneg_left (show -asymmetricCosine n a b t ≤ Real.sqrt (a / b) by
      linarith [neg_sqrt_div_le_asymmetricCosine h t]) h.b_pos.le
    have hsqrt : b * Real.sqrt (a / b) = Real.sqrt (a * b) := by
      rw [Real.sqrt_div h.a_pos.le, Real.sqrt_mul h.a_pos.le]
      nth_rw 1 [← Real.mul_self_sqrt h.b_pos.le]; field_simp [h.sqrt_b_pos.ne']
    rw [hsqrt] at hmul; exact hmul.trans (le_max_right _ _)

theorem lipschitzWith_asymmetricCosine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    LipschitzWith ⟨Real.sqrt a, Real.sqrt_nonneg a⟩ (asymmetricCosine n a b) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_asymmetricCosine h) fun t ↦
    NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs, ← asymmetricSine_def]; exact abs_asymmetricSine_le h t

theorem lipschitzWith_asymmetricSine {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    LipschitzWith ⟨max a (Real.sqrt (a * b)), le_max_of_le_left h.a_pos.le⟩
      (asymmetricSine n a b) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_asymmetricSine h) fun t ↦
    NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs]; exact abs_deriv_asymmetricSine_le h t

theorem asymmetricSine_neg_on_Ioo {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (asymmetricPeriod n / 2)) : asymmetricSine n a b t < 0 := by
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  by_cases hle : t ≤ t₀
  · rw [asymmetricSine_eq_dcosPiece h ⟨by linarith [ht.1], hle⟩]
    have hm := mul_le_mul_of_nonneg_left hle h.sqrt_a_pos.le
    rw [sqrt_mul_half_pi_div h.sqrt_a_pos] at hm
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr h.sqrt_a_pos)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos h.sqrt_a_pos ht.1) (by linarith [Real.pi_pos]))
  · have hgt : t₀ < t := lt_of_not_ge hle
    rw [asymmetricSine_eq_dsinPosPiece h hgt.le (by linarith [ht.2, h.half_pos_lt_half_period])]
    have hhi := mul_lt_mul_of_pos_left (show t - t₀ < Real.pi / (2 * Real.sqrt b) by
      linarith [ht.2, h.half_period_split]) h.sqrt_b_pos
    rw [sqrt_mul_half_pi_div h.sqrt_b_pos] at hhi
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr h.sqrt_a_pos)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos h.sqrt_b_pos (sub_pos.mpr hgt),
        Real.pi_pos], hhi⟩)

theorem strictAntiOn_asymmetricCosine_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    StrictAntiOn (asymmetricCosine n a b) (Set.Icc 0 (asymmetricPeriod n / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_asymmetricCosine h).continuousOn
    fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [← asymmetricSine_def]; exact asymmetricSine_neg_on_Ioo h ht

private theorem asymmetricCosine_abs {n : ℕ} (hn : 0 < n) (a b t : ℝ) :
    asymmetricCosine n a b |t| = asymmetricCosine n a b t := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, asymmetricCosine_even hn]

private theorem asymmetricCosine_half_zero {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosine n a b (Real.pi / (2 * Real.sqrt a)) = 0 := by
  rw [asymmetricCosine_eq_cos h (by
    rw [abs_of_pos (div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos))]),
    sqrt_mul_half_pi_div h.sqrt_a_pos, Real.cos_pi_div_two]

theorem asymmetricCosine_pos_iff_on_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    0 < asymmetricCosine n a b t ↔ |t| < Real.pi / (2 * Real.sqrt a) := by
  rw [← asymmetricCosine_abs h.n_pos a b t, ← asymmetricCosine_half_zero h]
  exact (strictAntiOn_asymmetricCosine_Icc h).lt_iff_gt
    ⟨(div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)).le, h.half_pos_lt_half_period.le⟩
    ⟨abs_nonneg t, abs_le.mpr ht⟩

theorem asymmetricCosine_neg_iff_on_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    asymmetricCosine n a b t < 0 ↔ Real.pi / (2 * Real.sqrt a) < |t| := by
  rw [← asymmetricCosine_abs h.n_pos a b t, ← asymmetricCosine_half_zero h]
  exact (strictAntiOn_asymmetricCosine_Icc h).lt_iff_gt ⟨abs_nonneg t, abs_le.mpr ht⟩
    ⟨(div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)).le, h.half_pos_lt_half_period.le⟩

theorem asymmetricCosine_eq_zero_iff_on_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {t : ℝ}
    (ht : t ∈ Set.Icc (-(asymmetricPeriod n / 2)) (asymmetricPeriod n / 2)) :
    asymmetricCosine n a b t = 0 ↔ |t| = Real.pi / (2 * Real.sqrt a) := by
  rw [← asymmetricCosine_abs h.n_pos a b t, ← asymmetricCosine_half_zero h]
  exact (strictAntiOn_asymmetricCosine_Icc h).injOn.eq_iff ⟨abs_nonneg t, abs_le.mpr ht⟩
    ⟨(div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)).le, h.half_pos_lt_half_period.le⟩

/-! ### 4. Primitive `K_i`, `[0, 2π]` integrals, and sublevel measure bound -/

theorem hasDerivAt_asymmetricCosinePrim {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    HasDerivAt (asymmetricCosinePrim n a b) (asymmetricCosine n a b t) t := by
  rw [show asymmetricCosinePrim n a b = fun s ↦ ∫ x in (0 : ℝ)..s, asymmetricCosine n a b x from
    funext (asymmetricCosinePrim_def n a b)]
  exact ((continuous_asymmetricCosine h).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem differentiable_asymmetricCosinePrim {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    Differentiable ℝ (asymmetricCosinePrim n a b) :=
  fun t ↦ (hasDerivAt_asymmetricCosinePrim h t).differentiableAt

theorem contDiff_asymmetricCosinePrim {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ContDiff ℝ 3 (asymmetricCosinePrim n a b) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_asymmetricCosinePrim h, by simp, ?_⟩
  rw [show deriv (asymmetricCosinePrim n a b) = asymmetricCosine n a b from
    funext (fun t ↦ (hasDerivAt_asymmetricCosinePrim h t).deriv)]
  exact contDiff_asymmetricCosine h

theorem asymmetricCosinePrim_odd {n : ℕ} (hn : 0 < n) (a b t : ℝ) :
    asymmetricCosinePrim n a b (-t) = -asymmetricCosinePrim n a b t := by
  rw [asymmetricCosinePrim_def, asymmetricCosinePrim_def]
  have h1 : ∫ s in (0 : ℝ)..t, asymmetricCosine n a b s =
      ∫ s in (0 : ℝ)..t, asymmetricCosine n a b (-s) :=
    intervalIntegral.integral_congr fun s _ ↦ (asymmetricCosine_even hn a b s).symm
  rw [h1, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]

theorem integral_asymmetricCosine_eq_sub_prim {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (u v : ℝ) :
    ∫ t in u..v, asymmetricCosine n a b t =
      asymmetricCosinePrim n a b v - asymmetricCosinePrim n a b u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_asymmetricCosinePrim h t)
    ((continuous_asymmetricCosine h).intervalIntegrable (μ := MeasureTheory.volume) u v)

theorem asymmetricCosinePrim_half_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosinePrim n a b (asymmetricPeriod n / 2) = asymmetricAlpha a b := by
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have ht₀_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  have ht₀_lt : t₀ < asymmetricPeriod n / 2 := h.half_pos_lt_half_period
  rw [asymmetricCosinePrim_def, ← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_asymmetricCosine h).intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
    ((continuous_asymmetricCosine h).intervalIntegrable (μ := MeasureTheory.volume)
      t₀ (asymmetricPeriod n / 2))]
  have hI1 : ∫ t in (0 : ℝ)..t₀, asymmetricCosine n a b t = 1 / Real.sqrt a := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ Real.cos (Real.sqrt a * t)) fun t ht ↦ by
      rw [Set.uIcc_of_le ht₀_pos.le, Set.mem_Icc] at ht
      exact asymmetricCosine_eq_cos h (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ (1 / Real.sqrt a) * Real.sin (Real.sqrt a * s))
        (f' := fun s : ℝ ↦ Real.cos (Real.sqrt a * s)) (fun t _ ↦ by
          have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt a * s) (Real.sqrt a) t := by
            simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
          refine (harg.sin.const_mul (1 / Real.sqrt a)).congr_deriv ?_
          field_simp [h.sqrt_a_pos.ne'])
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rw [sqrt_mul_half_pi_div h.sqrt_a_pos, Real.sin_pi_div_two, mul_zero, Real.sin_zero]; ring
  have hI2 : ∫ t in t₀..(asymmetricPeriod n / 2), asymmetricCosine n a b t =
      -(Real.sqrt a / b) := by
    rw [intervalIntegral.integral_congr
      (g := fun t ↦ -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (t - t₀))) fun t ht ↦ by
        rw [Set.uIcc_of_le ht₀_lt.le, Set.mem_Icc] at ht
        have ht_nn : 0 ≤ t := ht₀_pos.le.trans ht.1
        rw [asymmetricCosine_eq_neg_sin h (by rw [abs_of_nonneg ht_nn]; exact ht.1)
          (by rw [abs_of_nonneg ht_nn]; exact ht.2), abs_of_nonneg ht_nn],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ (Real.sqrt a / b) * Real.cos (Real.sqrt b * (s - t₀)))
        (f' := fun s : ℝ ↦ -Real.sqrt (a / b) * Real.sin (Real.sqrt b * (s - t₀))) (fun t _ ↦ by
          have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt b * (s - t₀)) (Real.sqrt b) t := by
            simpa using ((hasDerivAt_id t).sub_const _).const_mul (Real.sqrt b)
          refine (harg.cos.const_mul (Real.sqrt a / b)).congr_deriv ?_
          rw [Real.sqrt_div h.a_pos.le]; nth_rw 1 [← Real.mul_self_sqrt h.b_pos.le]
          field_simp [h.sqrt_b_pos.ne'])
        ((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _)]
    rw [show asymmetricPeriod n / 2 - t₀ = Real.pi / (2 * Real.sqrt b) by
      linarith [h.half_period_split], sqrt_mul_half_pi_div h.sqrt_b_pos, Real.cos_pi_div_two]
    simp
  rw [hI1, hI2, asymmetricAlpha_def]; ring

theorem integral_asymmetricCosine_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ∫ t in (0 : ℝ)..(asymmetricPeriod n), asymmetricCosine n a b t =
      2 * asymmetricAlpha a b := by
  set τ := asymmetricPeriod n
  have hper := (asymmetricCosine_periodic n a b).intervalIntegral_add_eq 0 (-(τ / 2))
  rw [zero_add, show -(τ / 2) + τ = τ / 2 by ring] at hper
  rw [hper, integral_asymmetricCosine_eq_sub_prim h (-(τ / 2)) (τ / 2),
    asymmetricCosinePrim_odd h.n_pos, asymmetricCosinePrim_half_period h]; ring

theorem asymmetricCosinePrim_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    asymmetricCosinePrim n a b (asymmetricPeriod n) = 2 * asymmetricAlpha a b := by
  rw [asymmetricCosinePrim_def, integral_asymmetricCosine_period h]

private theorem asymmetricCosinePrim_add_of_periodic {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {T : ℝ} (hT : Function.Periodic (asymmetricCosine n a b) T) (t : ℝ) :
    asymmetricCosinePrim n a b (t + T) =
      asymmetricCosinePrim n a b t + ∫ s in (0 : ℝ)..T, asymmetricCosine n a b s := by
  have h1 := (continuous_asymmetricCosine h).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  have h2 := (continuous_asymmetricCosine h).intervalIntegrable (μ := MeasureTheory.volume)
    T (t + T)
  rw [asymmetricCosinePrim_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    show ∫ s in T..(t + T), asymmetricCosine n a b s =
      ∫ s in (0 : ℝ)..t, asymmetricCosine n a b (s + T) by
      simp [intervalIntegral.integral_comp_add_right],
    intervalIntegral.integral_congr (g := asymmetricCosine n a b) fun s _ ↦ hT s,
    ← asymmetricCosinePrim_def n a b t, add_comm]

theorem asymmetricCosinePrim_add_period {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    asymmetricCosinePrim n a b (t + asymmetricPeriod n) =
      asymmetricCosinePrim n a b t + 2 * asymmetricAlpha a b := by
  rw [asymmetricCosinePrim_add_of_periodic h (asymmetricCosine_periodic n a b),
    integral_asymmetricCosine_period h]

theorem integral_asymmetricCosine_two_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b t =
      2 * (n : ℝ) * asymmetricAlpha a b := by
  have hz := (asymmetricCosine_periodic n a b).intervalIntegral_add_zsmul_eq (n : ℤ) 0
    fun t₁ t₂ ↦ (continuous_asymmetricCosine h).intervalIntegrable t₁ t₂
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hz
  rw [asymmetricPeriod_nsmul_eq h.n_pos] at hz; rw [hz, integral_asymmetricCosine_period h]; ring

theorem asymmetricCosinePrim_add_two_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (t : ℝ) :
    asymmetricCosinePrim n a b (t + 2 * Real.pi) =
      asymmetricCosinePrim n a b t + 2 * (n : ℝ) * asymmetricAlpha a b := by
  rw [asymmetricCosinePrim_add_of_periodic h (asymmetricCosine_periodic_two_pi n h.n_pos a b),
    integral_asymmetricCosine_two_pi h]

theorem integral_asymmetricSine_two_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricSine n a b t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_asymmetricCosine h t)
    ((continuous_asymmetricSine h).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))]
  linarith [(asymmetricCosine_periodic_two_pi n h.n_pos a b).eq]

private theorem sublevel_subset_half_period_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (δ : ℝ) :
    {v ∈ Set.Icc (0 : ℝ) (asymmetricPeriod n / 2) | |asymmetricCosine n a b v| ≤ δ} ⊆
      Set.Icc (Real.pi / (2 * Real.sqrt a) - Real.pi / (2 * Real.sqrt a) * δ)
        (Real.pi / (2 * Real.sqrt a) + Real.pi / (2 * Real.sqrt a) * δ) := by
  intro v ⟨⟨hv0, hvτ⟩, hle⟩
  set t₀ := Real.pi / (2 * Real.sqrt a)
  have hc_pos : 0 < t₀ := div_pos Real.pi_pos (mul_pos two_pos h.sqrt_a_pos)
  by_cases hmid : v ≤ t₀
  · have hθ0 : 0 ≤ Real.sqrt a * (t₀ - v) := mul_nonneg h.sqrt_a_pos.le (sub_nonneg.mpr hmid)
    have hθpi : Real.sqrt a * (t₀ - v) ≤ Real.pi / 2 := by
      rw [mul_sub, sqrt_mul_half_pi_div h.sqrt_a_pos]; linarith [mul_nonneg h.sqrt_a_pos.le hv0]
    have hsin : Real.cos (Real.sqrt a * v) = Real.sin (Real.sqrt a * (t₀ - v)) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; rw [mul_sub, sqrt_mul_half_pi_div h.sqrt_a_pos]; ring
    have hJ := Real.mul_le_sin hθ0 hθpi
    have hsin_nn : 0 ≤ Real.sin (Real.sqrt a * (t₀ - v)) :=
      (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hθ0).trans hJ
    rw [asymmetricCosine_eq_cos h (by rw [abs_of_nonneg hv0]; exact hmid), hsin,
      abs_of_nonneg hsin_nn] at hle
    have hmul := mul_le_mul_of_nonneg_left (hJ.trans hle) hc_pos.le
    have hc_id : t₀ * (2 / Real.pi * (Real.sqrt a * (t₀ - v))) = t₀ - v := by
      dsimp [t₀]; field_simp [h.sqrt_a_pos.ne', Real.pi_pos.ne']
    exact ⟨by linarith, by linarith [mul_nonneg hc_pos.le (hsin_nn.trans hle)]⟩
  · have hgt : t₀ < v := lt_of_not_ge hmid
    have hC := asymmetricCosine_eq_neg_sin h (by rw [abs_of_nonneg hv0]; exact hgt.le)
      (by rw [abs_of_nonneg hv0]; exact hvτ)
    rw [abs_of_nonneg hv0] at hC
    have hθ0 : 0 ≤ Real.sqrt b * (v - t₀) := mul_nonneg h.sqrt_b_pos.le (sub_nonneg.mpr hgt.le)
    have hθpi : Real.sqrt b * (v - t₀) ≤ Real.pi / 2 := by
      have hm := mul_le_mul_of_nonneg_left (show v - t₀ ≤ Real.pi / (2 * Real.sqrt b) by
        linarith [h.half_period_split]) h.sqrt_b_pos.le
      rwa [sqrt_mul_half_pi_div h.sqrt_b_pos] at hm
    have hJ := Real.mul_le_sin hθ0 hθpi
    have hsin_nn : 0 ≤ Real.sin (Real.sqrt b * (v - t₀)) :=
      (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) hθ0).trans hJ
    rw [hC, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hsin_nn] at hle
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg _)).trans hle) hc_pos.le
    have hcoef : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
      rw [Real.sqrt_div h.a_pos.le]; field_simp [h.sqrt_b_pos.ne']
    have hc_id : t₀ * (Real.sqrt (a / b) * (2 / Real.pi * (Real.sqrt b * (v - t₀)))) =
        v - t₀ := by
      rw [show t₀ * (Real.sqrt (a / b) * (2 / Real.pi * (Real.sqrt b * (v - t₀)))) =
          t₀ * (2 / Real.pi) * (Real.sqrt (a / b) * Real.sqrt b) * (v - t₀) by ring, hcoef]
      dsimp [t₀]; field_simp [h.sqrt_a_pos.ne', Real.pi_pos.ne']
    exact ⟨by linarith [mul_nonneg hc_pos.le ((mul_nonneg (Real.sqrt_nonneg _) hsin_nn).trans hle)],
      by linarith⟩

theorem exists_measure_sublevel_asymmetricCosine_le {n : ℕ} {a b : ℝ}
    (h : IsResonantPair n a b) :
    ∃ C > 0, ∀ δ > 0, ∀ s : ℝ,
      MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        |asymmetricCosine n a b (s + t)| ≤ δ} ≤ ENNReal.ofReal (C * δ) := by
  set τ := asymmetricPeriod n; have hτ : 0 < τ := asymmetricPeriod_pos h.n_pos
  have hc_pos : 0 < Real.pi / Real.sqrt a := div_pos Real.pi_pos h.sqrt_a_pos
  refine ⟨2 * ((n : ℝ) + 1) * (Real.pi / Real.sqrt a), by positivity, fun δ hδ s ↦ ?_⟩
  set A₀ : Set ℝ := {v ∈ Set.Icc (0 : ℝ) (τ / 2) | |asymmetricCosine n a b v| ≤ δ}
  have hA₀_le : MeasureTheory.volume A₀ ≤ ENNReal.ofReal ((Real.pi / Real.sqrt a) * δ) :=
    (MeasureTheory.measure_mono (sublevel_subset_half_period_Icc h δ)).trans
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
  set A₁ : Set ℝ := {v ∈ Set.Icc (-(τ / 2)) (τ / 2) | |asymmetricCosine n a b v| ≤ δ}
  have hA₁_le : MeasureTheory.volume A₁ ≤ 2 * MeasureTheory.volume A₀ := by
    have hA₁_sub : A₁ ⊆ A₀ ∪ ((-1 : ℝ) * ·) ⁻¹' A₀ := fun v ⟨⟨hvlo, hvhi⟩, hle⟩ ↦ by
      by_cases hv0 : 0 ≤ v
      · exact Or.inl ⟨⟨hv0, hvhi⟩, hle⟩
      · refine Or.inr ⟨⟨by linarith, by linarith⟩, ?_⟩
        change |asymmetricCosine n a b ((-1 : ℝ) * v)| ≤ δ
        simpa [asymmetricCosine_even h.n_pos] using hle
    have hneg_vol : MeasureTheory.volume (((-1 : ℝ) * ·) ⁻¹' A₀) = MeasureTheory.volume A₀ := by
      rw [Real.volume_preimage_mul_left (by norm_num)]; norm_num
    exact (MeasureTheory.measure_mono hA₁_sub).trans
      ((MeasureTheory.measure_union_le _ _).trans (by rw [hneg_vol, two_mul]))
  set k₀ : ℤ := ⌊(s + τ / 2) / τ⌋
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | |asymmetricCosine n a b (s + t)| ≤ δ}
  have hS_sub : S ⊆ ⋃ i ∈ Finset.range (n + 1),
      (fun t : ℝ ↦ s + t - ((k₀ + (i : ℤ)) : ℝ) * τ) ⁻¹' A₁ := by
    intro t ⟨⟨ht0, ht2pi⟩, hle⟩
    set m : ℤ := ⌊(s + t + τ / 2) / τ⌋
    have hm_ge : k₀ ≤ m := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hτ.le)
    have hm_le : m ≤ k₀ + (n : ℤ) := by
      have harg : (s + t + τ / 2) / τ ≤ (s + τ / 2) / τ + (n : ℝ) := by
        rw [← show (s + 2 * Real.pi + τ / 2) / τ = (s + τ / 2) / τ + (n : ℝ) by
          rw [← asymmetricPeriod_nsmul_eq h.n_pos]; field_simp [hτ.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) hτ.le
      have := Int.floor_mono harg; rwa [Int.floor_add_natCast] at this
    set i : ℕ := (m - k₀).toNat; have hm_eq : m = k₀ + (i : ℤ) := by omega
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), Set.mem_preimage.mpr ⟨?_, ?_⟩⟩
    · have hu := asymmetricModRep_mem_Ico h.n_pos (s + t)
      have hdef := asymmetricModRep_eq_sub_floor n (s + t)
      have hm_cast : (m : ℝ) = (k₀ : ℝ) + ((i : ℤ) : ℝ) := by exact_mod_cast hm_eq
      rw [← hm_cast, ← hdef]; exact ⟨hu.1, hu.2.le⟩
    · have hper := (asymmetricCosine_periodic n a b).sub_int_mul_eq (k₀ + (i : ℤ)) (x := s + t)
      push_cast at hper ⊢; rwa [hper]
  have hmeas : MeasureTheory.volume S ≤
      ∑ i ∈ Finset.range (n + 1),
        MeasureTheory.volume ((fun t : ℝ ↦ s + t - ((k₀ + (i : ℤ)) : ℝ) * τ) ⁻¹' A₁) :=
    (MeasureTheory.measure_mono hS_sub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  have htrans : ∀ c : ℝ,
      MeasureTheory.volume ((fun t : ℝ ↦ s + t - c * τ) ⁻¹' A₁) = MeasureTheory.volume A₁ :=
    fun c ↦ by
      rw [show (fun t : ℝ ↦ s + t - c * τ) = (· + (s - c * τ)) by ext t; ring]
      exact (MeasureTheory.measurePreserving_add_right MeasureTheory.volume
        (s - c * τ)).measure_preimage_emb (MeasurableEquiv.addRight _).measurableEmbedding _
  simp_rw [htrans, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmeas
  calc
    MeasureTheory.volume S ≤ ((n + 1 : ℕ) : ENNReal) * MeasureTheory.volume A₁ := hmeas
    _ ≤ ((n + 1 : ℕ) : ENNReal) * (2 * MeasureTheory.volume A₀) := by gcongr
    _ ≤ ((n + 1 : ℕ) : ENNReal) * (2 * ENNReal.ofReal ((Real.pi / Real.sqrt a) * δ)) := by gcongr
    _ = ENNReal.ofReal (2 * ((n : ℝ) + 1) * (Real.pi / Real.sqrt a) * δ) := by
      rw [← ENNReal.ofReal_natCast (n + 1), show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      push_cast; ring_nf

end Papers.arxiv_2103_06699

end
