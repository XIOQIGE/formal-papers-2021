module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gerhard Ramharter and Luca Q. Zamboni, "Continuants with equal values, a combinatorial approach",
arXiv:2105.09000 (v1, 2021), https://arxiv.org/abs/2105.09000.
Original paper copyright (c) 2021 Gerhard Ramharter and Luca Q. Zamboni, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Explicit Stirling Bounds and Asymptotic Factorial-Ratio Estimates (`arXiv:2105.09000`)

Quantitative Stirling-type estimates for Ramharter and Zamboni (`arXiv:2105.09000`): explicit
`12 / 11` bounds from Robbins's inequality, threshold `m0Threshold s`, monotonicity and limit of
`fAux`, threshold `s0Threshold t l`, divergence of `HVal t l s`, and asymptotic factorial-ratio
lower bounds exceeding `(HVal t l s) ^ m`.

## Main declarations

- **Explicit `12 / 11` Stirling bounds**: `exp_one_div_twelve_lt`, `stirling_lt_factorial`,
  `factorial_lt_twelve_div_eleven_stirling`, `exists_lt_one_factorial_div_stirling`.
- **Threshold `m0Threshold`**: `exists_m0Threshold`, `m0Threshold`, `m0Threshold_def`,
  `one_le_m0Threshold`, `two_pow_mul_factorial_le_of_m0Threshold_le`, `m0Threshold_minimal`,
  `two_pow_mul_factorial_mul_succ_pow_le`, `lt_m0Threshold`, `div_twelve_mul_lt_of_m0Threshold_le`,
  `two_mul_factorial_pow_rpow_lt_of_lt`, `two_mul_factorial_pow_rpow_lt`.
- **Auxiliary function and growth factor**: `fAux`, `fAux_def`, `strictMonoOn_fAux`,
  `tendsto_fAux`, `exists_s0Threshold`, `s0Threshold`, `s0Threshold_def`,
  `sub_add_one_le_s0Threshold`, `half_exp_le_fAux_of_s0Threshold_le`, `s0Threshold_minimal`,
  `HVal`, `HVal_def`, `HVal_pos`, `tendsto_HVal_atTop`, `exists_HVal_gt_one`.
- **Asymptotic factorial-ratio bounds**: `stirling_lt_factorial_mul_rpow`,
  `rpow_stirling_lower_of_m0Threshold_le`, `eventually_HVal_pow_lt_factorial_ratio`,
  `eventually_HVal_lt_factorial_ratio_rpow`, `isCoboundedUnder_ge_factorial_ratio_rpow`,
  `HVal_le_liminf_factorial_ratio_rpow`.

## Source correspondence

- `main.tex` (lines 198–274): `m₀(s)` and ``
  (`m0Threshold`, `two_pow_mul_factorial_mul_succ_pow_le`); Stirling bounds for `(s + 1)!`,
  `((s - l + t) m)!`, `2 (m!)^(s - l + t)` (`factorial_lt_twelve_div_eleven_stirling`,
  `stirling_lt_factorial_mul_rpow`, `two_mul_factorial_pow_rpow_lt`,
  `rpow_stirling_lower_of_m0Threshold_le`); `f(t, l, s)` and `s₀` (`fAux`, `strictMonoOn_fAux`,
  `tendsto_fAux`, `s0Threshold`); `H(t, l, s)` and `` (`HVal`, `tendsto_HVal_atTop`,
  `exists_HVal_gt_one`); `` (`eventually_HVal_pow_lt_factorial_ratio`,
  `HVal_le_liminf_factorial_ratio_rpow`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_09000

open Filter Set
open scoped Topology

/-! ### 1. Explicit `12 / 11` Stirling bounds -/

private lemma exp_neg_mul_pow_eq (n : ℕ) :
    Real.exp (-(n : ℝ)) * (n : ℝ) ^ n = ((n : ℝ) / Real.exp 1) ^ n := by
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg, mul_comm]

private lemma rpow_nat_inv_cancel {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 1 ≤ m) :
    (x ^ m) ^ (1 / (m : ℝ)) = x := by
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx,
    mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]

private lemma div_lt_div_of_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (ha : 0 < a) (hc : 0 < c) : a / d < b / c :=
  (div_lt_div_iff₀ (hc.trans hcd) hc).mpr (by nlinarith)

/-- Explicit upper bound `exp (1 / 12) < 12 / 11` via the degree-3 Taylor remainder. -/
theorem exp_one_div_twelve_lt : Real.exp (1 / 12 : ℝ) < 12 / 11 := by
  have h := Real.exp_bound' (x := (1 / 12 : ℝ)) (by norm_num) (by norm_num) (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    at h
  norm_num at h; linarith

/-- Lower Stirling bound `exp (-n) * n ^ n * √(2 * π * n) < n!` for `1 ≤ n`. -/
theorem stirling_lt_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n) < (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt := lt_mul_of_one_lt_right
    (by positivity : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n)
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < 1 / (12 * (n : ℝ) + 1)))
  rw [exp_neg_mul_pow_eq, mul_comm _ (Real.sqrt _)]
  exact hlt.trans (Real.stirling_robbins_lt_factorial hn)

/-- Upper Stirling bound `n! < (12 / 11) * exp (-n) * n ^ n * √(2 * π * n)` for `1 ≤ n`. -/
theorem factorial_lt_twelve_div_eleven_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) <
      (12 / 11 : ℝ) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n) := by
  have hexp_lt := (Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num)
    (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn] : (12 : ℝ) ≤ 12 * n))).trans_lt
      exp_one_div_twelve_lt
  have hlt := mul_lt_mul_of_pos_left hexp_lt
    (by positivity : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n)
  exact (Real.factorial_lt_stirling_robbins hn).trans
    (hlt.trans_eq (by rw [← exp_neg_mul_pow_eq]; ring))

/-- Strict multiplicative gap between `n!` and `(12 / 11) * exp (-n) * n ^ n * √(2 * π * n)`. -/
theorem exists_lt_one_factorial_div_stirling (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (n.factorial : ℝ) <
      θ * ((12 / 11 : ℝ) * Real.exp (-(n : ℝ)) * (n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n)) := by
  refine ⟨Real.exp (1 / (12 * (n : ℝ))) / (12 / 11 : ℝ), by positivity,
    (div_lt_one (by norm_num)).mpr ((Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num)
      (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]))).trans_lt exp_one_div_twelve_lt), ?_⟩
  convert Real.factorial_lt_stirling_robbins hn using 1; rw [← exp_neg_mul_pow_eq]; ring

/-! ### 2. Threshold `m0Threshold` and factorial-power bounds -/

/-- Existence of a positive integer `m ≥ 1` with `2 ^ (2 * s) * s! ≤ (100 / 99) ^ m`. -/
theorem exists_m0Threshold (s : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) ≤ (100 / 99 : ℝ) ^ m := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 100 / 99)).eventually_ge_atTop
      ((2 : ℝ) ^ (2 * s) * s.factorial))
  exact ⟨max N 1, le_max_right N 1, hN _ (le_max_left N 1)⟩

/-- Smallest positive integer `m₀(s) ≥ 1` satisfying `2 ^ (2 * s) * s! ≤ (100 / 99) ^ m₀(s)`. -/
noncomputable def m0Threshold (s : ℕ) : ℕ :=
  @Nat.find (fun m ↦ 1 ≤ m ∧ (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) ≤ (100 / 99 : ℝ) ^ m)
    (Classical.decPred _) (exists_m0Threshold s)

/-- Definitional unfolding of `m0Threshold`. -/
theorem m0Threshold_def (s : ℕ) :
    m0Threshold s =
      @Nat.find (fun m ↦ 1 ≤ m ∧ (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) ≤ (100 / 99 : ℝ) ^ m)
        (Classical.decPred _) (exists_m0Threshold s) := by rfl

private lemma m0_spec (s : ℕ) :
    1 ≤ m0Threshold s ∧ (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) ≤ (100 / 99 : ℝ) ^ m0Threshold s :=
  @Nat.find_spec _ (Classical.decPred _) (exists_m0Threshold s)

/-- Positivity bound `1 ≤ m0Threshold s`. -/
theorem one_le_m0Threshold (s : ℕ) : 1 ≤ m0Threshold s := (m0_spec s).1

/-- Exponential dominance `2 ^ (2 * s) * s! ≤ (100 / 99) ^ m` for all `m ≥ m0Threshold s`. -/
theorem two_pow_mul_factorial_le_of_m0Threshold_le {s m : ℕ} (hm : m0Threshold s ≤ m) :
    (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) ≤ (100 / 99 : ℝ) ^ m :=
  (m0_spec s).2.trans (pow_le_pow_right₀ (by norm_num) hm)

/-- Minimality of `m0Threshold s`: every positive `m < m0Threshold s` violates the threshold. -/
theorem m0Threshold_minimal {s m : ℕ} (hm1 : 1 ≤ m) (hlt : m < m0Threshold s) :
    (100 / 99 : ℝ) ^ m < (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) := by
  by_contra hge; push Not at hge
  exact (@Nat.find_min _ (Classical.decPred _) (exists_m0Threshold s) m hlt) ⟨hm1, hge⟩

/-- Absorbed upper bound `2 ^ (2 * s) * s! * ((s + 1)!) ^ m ≤ ((100 / 99) * (s + 1)!) ^ m`
for `m ≥ m0Threshold s`. -/
theorem two_pow_mul_factorial_mul_succ_pow_le {s m : ℕ} (hm : m0Threshold s ≤ m) :
    (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) * ((s + 1).factorial : ℝ) ^ m ≤
      ((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (two_pow_mul_factorial_le_of_m0Threshold_le hm) (by positivity)

/-- Strict inequality `s < m0Threshold s` for every `s : ℕ`. -/
theorem lt_m0Threshold (s : ℕ) : s < m0Threshold s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact one_le_m0Threshold 0
  · have h1 := pow_lt_pow_left₀ (by norm_num : (100 / 99 : ℝ) < 2) (by norm_num) hs.ne'
    have h2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (2 * s) * (s.factorial : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos s)))
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 100 / 99)).mp
      ((h1.trans_le h2).trans_le (two_pow_mul_factorial_le_of_m0Threshold_le le_rfl))

/-- Exponent bound `d / (12 * m) < 1 / 12` when `d ≤ s` and `m0Threshold s ≤ m`. -/
theorem div_twelve_mul_lt_of_m0Threshold_le {s d m : ℕ} (hds : d ≤ s) (hm : m0Threshold s ≤ m) :
    (d : ℝ) / (12 * (m : ℝ)) < 1 / 12 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr ((lt_m0Threshold s).trans_le hm).bot_lt
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (d : ℝ) < (m : ℝ) from
    Nat.cast_lt.mpr (hds.trans_lt ((lt_m0Threshold s).trans_le hm))]

private lemma two_mul_factorial_pow_ub {d m : ℕ} (hd : 1 ≤ d) (hdm : d < m) :
    2 * ((m.factorial : ℝ) ^ d) < (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m *
      (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hpi := Real.pi_pos
  have hpow := pow_lt_pow_left₀ (Real.factorial_lt_stirling_robbins hm1) (Nat.cast_nonneg _)
    (by omega : d ≠ 0)
  have hpow_eq : (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m *
      Real.exp (1 / (12 * (m : ℝ)))) ^ d = (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m *
      ((Real.sqrt (2 * Real.pi * m)) ^ d * Real.exp ((d : ℝ) / (12 * (m : ℝ)))) := by
    rw [← exp_neg_mul_pow_eq m, mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm m d,
      show (d : ℝ) * -(m : ℝ) = (m : ℝ) * -(d : ℝ) by ring,
      show (d : ℝ) * (1 / (12 * (m : ℝ))) = (d : ℝ) / (12 * (m : ℝ)) by ring]; ring
  have hdm_div : (d : ℝ) / (12 * (m : ℝ)) < 1 / 12 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (d : ℝ) < (m : ℝ) from Nat.cast_lt.mpr hdm]
  have h2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    ((Real.exp_lt_exp.mpr hdm_div).trans exp_one_div_twelve_lt) (pow_pos (Real.sqrt_pos.mpr
    (by positivity : 0 < 2 * Real.pi * m)) d)) (pow_pos (by positivity :
    0 < Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) m)) (by norm_num : (0 : ℝ) < 2)
  rw [← hpow_eq] at h2
  exact (mul_lt_mul_of_pos_left hpow (by norm_num : (0 : ℝ) < 2)).trans (h2.trans_eq (by ring))

/-- Explicit `12 / 11` Stirling upper bound for `(2 * (m!) ^ d) ^ (1 / m)` whenever `1 ≤ d < m`. -/
theorem two_mul_factorial_pow_rpow_lt_of_lt {d m : ℕ} (hd : 1 ≤ d) (hdm : d < m) :
    (2 * ((m.factorial : ℝ) ^ d)) ^ (1 / (m : ℝ)) < Real.exp (-(d : ℝ)) * (m : ℝ) ^ d *
      (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ Real.exp (-(d : ℝ)) * (m : ℝ) ^ d := by positivity
  have hrpow := Real.rpow_lt_rpow (by positivity) (two_mul_factorial_pow_ub hd hdm)
    (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rwa [Real.mul_rpow (pow_nonneg hbase_nn _) (by positivity),
    rpow_nat_inv_cancel hbase_nn (by omega)] at hrpow

/-- Explicit `12 / 11` Stirling upper bound for `(2 * (m!) ^ d) ^ (1 / m)` in the regime
`1 ≤ d ≤ s` and `m0Threshold s ≤ m`. -/
theorem two_mul_factorial_pow_rpow_lt {s d m : ℕ} (hd : 1 ≤ d) (hds : d ≤ s)
    (hm : m0Threshold s ≤ m) :
    (2 * ((m.factorial : ℝ) ^ d)) ^ (1 / (m : ℝ)) < Real.exp (-(d : ℝ)) * (m : ℝ) ^ d *
      (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ)) :=
  two_mul_factorial_pow_rpow_lt_of_lt hd (hds.trans_lt ((lt_m0Threshold s).trans_le hm))

/-! ### 3. Auxiliary function `fAux`, threshold `s0Threshold`, and growth factor `HVal` -/

/-- Auxiliary sequence `(1 - (l - t + 1) / (s + 1)) ^ (s + 1)`. -/
noncomputable def fAux (t l s : ℕ) : ℝ := (1 - ((l : ℝ) - t + 1) / (s + 1)) ^ (s + 1)

/-- Definitional unfolding of `fAux`. -/
theorem fAux_def (t l s : ℕ) : fAux t l s = (1 - ((l : ℝ) - t + 1) / (s + 1)) ^ (s + 1) := by rfl

private lemma one_sub_div_succ_pos {t l s : ℕ} (htl : t ≤ l) (hs : l - t + 1 ≤ s) :
    0 < 1 - ((l : ℝ) - t + 1) / (s + 1) := by
  have hs_cast : ((l - t + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  rw [Nat.cast_add, Nat.cast_sub htl, Nat.cast_one] at hs_cast
  rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < (s : ℝ) + 1)]; linarith

/-- Strict monotonicity of `s ↦ fAux t l s` on `{s | l - t + 1 ≤ s}` when `t ≤ l`. -/
theorem strictMonoOn_fAux {t l : ℕ} (htl : t ≤ l) :
    StrictMonoOn (fun s : ℕ ↦ fAux t l s) {s : ℕ | l - t + 1 ≤ s} := by
  let c : ℝ := ((l - t : ℕ) : ℝ) + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) (l - t)]
  let h : ℝ → ℝ := fun x ↦ x * Real.log (1 - c / x)
  let h' : ℝ → ℝ := fun x ↦ Real.log (1 - c / x) + (c / x) / (1 - c / x)
  have hderiv : ∀ x ∈ Ioi c, HasDerivAt h (h' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hc_pos.trans hx
    have hsub_pos : 0 < 1 - c / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 - c / y) (c / x ^ 2) x :=
      ((hasDerivAt_const x 1).fun_sub ((hasDerivAt_const x c).fun_div (hasDerivAt_id x)
        hx_pos.ne')).congr_deriv (by dsimp only [id]; ring)
    refine ((hasDerivAt_id x).fun_mul (hinner.log hsub_pos.ne')).congr_deriv ?_
    dsimp only [h', id]; field_simp [hx_pos.ne', hsub_pos.ne']
  have hderiv_pos : ∀ x ∈ Ioi c, 0 < h' x := fun x hx ↦ by
    have hx_pos : 0 < x := hc_pos.trans hx
    have h1mu_pos : 0 < 1 - c / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
    have hlog_lt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1mu_pos)
      ((one_lt_inv₀ h1mu_pos).mpr (by linarith [div_pos hc_pos hx_pos])).ne'
    rw [Real.log_inv, inv_eq_one_div, div_sub_one h1mu_pos.ne', sub_sub_cancel] at hlog_lt
    dsimp only [h']; linarith
  have hexp_mono := Real.exp_strictMono.comp_strictMonoOn (strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Ioi c) (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hderiv x hx).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; exact hderiv_pos x hx))
  have hs_mem : ∀ {s : ℕ}, l - t + 1 ≤ s →
      (s : ℝ) + 1 ∈ Ioi c ∧ Real.exp (h ((s : ℝ) + 1)) = fAux t l s := fun {s} hs ↦ by
    have hs_cast : c ≤ (s : ℝ) := by dsimp [c]; exact_mod_cast (by omega : l - t + 1 ≤ s)
    have hc_eq : c = (l : ℝ) - t + 1 := by dsimp [c]; rw [Nat.cast_sub htl]
    have hsub_pos : 0 < 1 - c / ((s : ℝ) + 1) := by rw [hc_eq]; exact one_sub_div_succ_pos htl hs
    refine ⟨show c < (s : ℝ) + 1 by linarith, ?_⟩
    dsimp [h]; rw [show ((s : ℝ) + 1) * Real.log (1 - c / ((s : ℝ) + 1)) = (((s + 1 : ℕ) : ℝ) *
      Real.log (1 - c / ((s : ℝ) + 1))) by push_cast; ring, ← Real.log_pow,
      Real.exp_log (pow_pos hsub_pos _), fAux_def, hc_eq]
  intro s₁ hs₁ s₂ hs₂ hs_lt
  obtain ⟨hm₁, he₁⟩ := hs_mem hs₁; obtain ⟨hm₂, he₂⟩ := hs_mem hs₂
  dsimp only; rw [← he₁, ← he₂]; exact hexp_mono hm₁ hm₂ (by exact_mod_cast Nat.succ_lt_succ hs_lt)

/-- Limit `fAux t l s → exp (-(l - t) - 1)` as `s → ∞` when `t ≤ l`. -/
theorem tendsto_fAux {t l : ℕ} (htl : t ≤ l) :
    Tendsto (fun s : ℕ ↦ fAux t l s) atTop (nhds (Real.exp (-((l - t : ℕ) : ℝ) - 1))) := by
  refine ((Real.tendsto_one_add_div_pow_exp (-((l - t : ℕ) : ℝ) - 1)).comp
    (tendsto_add_atTop_nat 1)).congr fun s ↦ ?_
  simp only [Function.comp_apply, fAux_def, Nat.cast_add, Nat.cast_one, Nat.cast_sub htl]
  congr 2; ring

/-- Existence of an integer `s ≥ l - t + 1` with `(1 / 2) * exp (-(l - t) - 1) ≤ fAux t l s`. -/
theorem exists_s0Threshold {t l : ℕ} (htl : t ≤ l) :
    ∃ s : ℕ, l - t + 1 ≤ s ∧ (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) ≤ fAux t l s := by
  obtain ⟨s, hs1, hs2⟩ := ((tendsto_fAux htl).eventually (Ioi_mem_nhds
    (mul_lt_of_lt_one_left (Real.exp_pos _) (by norm_num : (1 / 2 : ℝ) < 1)))).and
    (eventually_ge_atTop (l - t + 1)) |>.exists
  exact ⟨s, hs2, hs1.le⟩

/-- Smallest integer `s₀(t, l) ≥ l - t + 1` satisfying
`(1 / 2) * exp (-(l - t) - 1) ≤ fAux t l s₀(t, l)` (defaulting to `0` when `l < t`). -/
noncomputable def s0Threshold (t l : ℕ) : ℕ :=
  if h : t ≤ l then @Nat.find (fun s ↦ l - t + 1 ≤ s ∧
    (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) ≤ fAux t l s)
    (Classical.decPred _) (exists_s0Threshold h) else 0

/-- Definitional unfolding of `s0Threshold`. -/
theorem s0Threshold_def (t l : ℕ) :
    s0Threshold t l = if h : t ≤ l then @Nat.find (fun s ↦ l - t + 1 ≤ s ∧
      (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) ≤ fAux t l s)
      (Classical.decPred _) (exists_s0Threshold h) else 0 := by rfl

private lemma s0_spec {t l : ℕ} (htl : t ≤ l) : l - t + 1 ≤ s0Threshold t l ∧
    (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) ≤ fAux t l (s0Threshold t l) := by
  rw [s0Threshold_def, dite_eq_left htl]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_s0Threshold htl)

/-- Lower bound `l - t + 1 ≤ s0Threshold t l` when `t ≤ l`. -/
theorem sub_add_one_le_s0Threshold {t l : ℕ} (htl : t ≤ l) : l - t + 1 ≤ s0Threshold t l :=
  (s0_spec htl).1

/-- Threshold bound `(1 / 2) * exp (-(l - t) - 1) ≤ fAux t l s` for all `s ≥ s0Threshold t l`. -/
theorem half_exp_le_fAux_of_s0Threshold_le {t l s : ℕ} (htl : t ≤ l) (hs : s0Threshold t l ≤ s) :
    (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) ≤ fAux t l s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact (s0_spec htl).2
  · exact (s0_spec htl).2.trans
      (strictMonoOn_fAux htl (s0_spec htl).1 ((s0_spec htl).1.trans hlt.le) hlt).le

/-- Minimality of `s0Threshold t l`: every `s` with `l - t + 1 ≤ s < s0Threshold t l` satisfies
`fAux t l s < (1 / 2) * exp (-(l - t) - 1)`. -/
theorem s0Threshold_minimal {t l s : ℕ} (htl : t ≤ l) (hs1 : l - t + 1 ≤ s)
    (hlt : s < s0Threshold t l) :
    fAux t l s < (1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1) := by
  rw [s0Threshold_def, dite_eq_left htl] at hlt
  by_contra hge; push Not at hge
  exact (@Nat.find_min _ (Classical.decPred _) (exists_s0Threshold htl) s hlt) ⟨hs1, hge⟩

/-- Exponential growth base `H(t, l, s)` in Ramharter–Zamboni's asymptotic ratio bound. -/
noncomputable def HVal (t l s : ℕ) : ℝ :=
  (363 / 400 : ℝ) * (Real.exp ((s : ℝ) + 1) /
    (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * ((s - l + t : ℕ) : ℝ) ^ (l - t + 1))) *
    ((1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1))

/-- Definitional unfolding of `HVal`. -/
theorem HVal_def (t l s : ℕ) :
    HVal t l s = (363 / 400 : ℝ) * (Real.exp ((s : ℝ) + 1) /
      (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * ((s - l + t : ℕ) : ℝ) ^ (l - t + 1))) *
      ((1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1)) := by rfl

/-- Positivity `0 < HVal t l s` whenever `l < s`. -/
theorem HVal_pos {t l s : ℕ} (hls : l < s) : 0 < HVal t l s := by
  have hd_pos : 0 < s - l + t := (by omega); have hpi := Real.pi_pos; rw [HVal_def]; positivity

/-- Divergence `HVal t l s → +∞` as `s → ∞` for fixed `t ≤ l`. -/
theorem tendsto_HVal_atTop (t l : ℕ) (htl : t ≤ l) :
    Tendsto (fun s : ℕ ↦ HVal t l s) atTop atTop := by
  let c₁ : ℝ := (363 / 400 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-((l - t : ℕ) : ℝ) - 1))
  have hc₁_pos : 0 < c₁ := (by positivity); have hpi_pos : 0 < 2 * Real.pi := by positivity
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop
    (div_pos hc₁_pos (Real.sqrt_pos.mpr hpi_pos))
    ((Real.tendsto_exp_div_pow_atTop (l - t + 2)).comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)))))
  filter_upwards [eventually_gt_atTop l] with s hs
  have hd_le : ((s - l + t : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast (by omega : s - l + t ≤ s + 1)
  have hden_le : Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * ((s - l + t : ℕ) : ℝ) ^ (l - t + 1) ≤
      Real.sqrt (2 * Real.pi) * ((s : ℝ) + 1) ^ (l - t + 2) := by
    rw [Real.sqrt_mul hpi_pos.le, mul_assoc, pow_succ' ((s : ℝ) + 1) (l - t + 1)]
    gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) s]⟩
  have hle := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos
    ((s : ℝ) + 1)).le (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (pow_pos (Nat.cast_pos.mpr (by omega)) _)) hden_le) hc₁_pos.le
  rw [show c₁ * (Real.exp ((s : ℝ) + 1) / (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) *
      ((s - l + t : ℕ) : ℝ) ^ (l - t + 1))) = HVal t l s by rw [HVal_def]; dsimp [c₁]; ring] at hle
  refine le_trans (le_of_eq ?_) hle
  dsimp only [Function.comp_def]; field_simp [(Real.sqrt_pos.mpr hpi_pos).ne']

/-- Existence of `S₀ > max l (s0Threshold t l)` such that `1 < HVal t l s` for all `s ≥ S₀`. -/
theorem exists_HVal_gt_one (t l : ℕ) (htl : t ≤ l) :
    ∃ S₀ : ℕ, max l (s0Threshold t l) < S₀ ∧ ∀ s ≥ S₀, 1 < HVal t l s := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_HVal_atTop t l htl).eventually_gt_atTop 1)
  exact ⟨max N (max l (s0Threshold t l) + 1), by omega, fun s hs ↦ hN s (by omega)⟩

/-! ### 4. Asymptotic factorial-ratio bounds and `liminf` estimate -/

private lemma factorial_mul_lb {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m * ((d : ℝ) ^ d) ^ m *
        Real.sqrt (2 * Real.pi * (d * m : ℝ)) < ((d * m).factorial : ℝ) := by
  have heq : (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m * ((d : ℝ) ^ d) ^ m *
      Real.sqrt (2 * Real.pi * (d * m : ℝ)) = Real.exp (-((d * m : ℕ) : ℝ)) *
        ((d * m : ℕ) : ℝ) ^ (d * m) * Real.sqrt (2 * Real.pi * ((d * m : ℕ) : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul]; push_cast
    rw [show (m : ℝ) * -(d : ℝ) = -((d : ℝ) * (m : ℝ)) by ring, mul_pow, mul_comm d m]; ring
  exact heq ▸ stirling_lt_factorial (by nlinarith : 1 ≤ d * m)

/-- Lower Stirling bound for `((d * m)!) ^ (1 / m)` when `1 ≤ d` and `1 ≤ m`. -/
theorem stirling_lt_factorial_mul_rpow {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Real.exp (-(d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ d *
        (Real.sqrt (2 * Real.pi * (d * m))) ^ (1 / (m : ℝ)) <
      (((d * m).factorial : ℝ)) ^ (1 / (m : ℝ)) := by
  have hlb := factorial_mul_lb hd hm
  rw [show (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m * ((d : ℝ) ^ d) ^ m =
      (Real.exp (-(d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ d) ^ m by rw [mul_pow, mul_pow]; ring] at hlb
  have hbase_nn : 0 ≤ Real.exp (-(d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ d := by positivity
  have hr := Real.rpow_lt_rpow (by positivity) hlb (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rwa [Real.mul_rpow (pow_nonneg hbase_nn _) (Real.sqrt_nonneg _),
    rpow_nat_inv_cancel hbase_nn hm] at hr

private noncomputable def stirlingUb (s : ℕ) : ℝ :=
  (100 / 99 : ℝ) * (12 / 11 : ℝ) * Real.exp (-((s : ℝ) + 1)) * ((s : ℝ) + 1) ^ (s + 1) *
    Real.sqrt (2 * Real.pi * ((s : ℝ) + 1))

private lemma stirlingUb_pos (s : ℕ) : 0 < stirlingUb s := by
  have := Real.pi_pos; dsimp [stirlingUb]; positivity

private lemma stirlingUb_inv_eq (s d : ℕ) :
    (d : ℝ) ^ d / stirlingUb s = (363 / 400 : ℝ) * Real.exp ((s : ℝ) + 1) * (d : ℝ) ^ d /
      (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * ((s : ℝ) + 1) ^ (s + 1)) := by
  have hpi := Real.pi_pos; dsimp [stirlingUb]; rw [Real.exp_neg]
  field_simp [(Real.exp_pos ((s : ℝ) + 1)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * ((s : ℝ) + 1))).ne']; ring

/-- Combined `12 / 11` Stirling lower bound for the `m`-th root of the factorial ratio for all
`m ≥ m0Threshold s`. -/
theorem rpow_stirling_lower_of_m0Threshold_le {t l s m : ℕ} (htl : t ≤ l) (hls : l < s)
    (hm : m0Threshold s ≤ m) :
    ((363 / 400 : ℝ) * Real.exp ((s : ℝ) + 1) * ((s - l + t : ℕ) : ℝ) ^ (s - l + t) /
        (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * ((s : ℝ) + 1) ^ (s + 1))) *
      ((Real.sqrt (2 * Real.pi * (((s - l + t : ℕ) : ℝ) * m))) ^ (1 / (m : ℝ)) /
        (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ (s - l + t)) ^ (1 / (m : ℝ))) <
      ((((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m))) ^ (1 / (m : ℝ)) := by
  let d : ℕ := s - l + t; have hd : 1 ≤ d := (by dsimp [d]; omega)
  have hm1 : 1 ≤ m := (one_le_m0Threshold s).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hpi := Real.pi_pos
  have h_s1 : (100 / 99 : ℝ) * ((s + 1).factorial : ℝ) < stirlingUb s := by
    simpa [stirlingUb, Nat.cast_add, Nat.cast_one, mul_assoc] using mul_lt_mul_of_pos_left
      (factorial_lt_twelve_div_eleven_stirling (by omega : 1 ≤ s + 1))
      (by norm_num : (0 : ℝ) < 100 / 99)
  have h_ratio_num : ((d : ℝ) ^ d * (Real.sqrt (2 * Real.pi * (d * m))) ^ (1 / (m : ℝ))) /
        (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ)) <
      (((d * m).factorial : ℝ)) ^ (1 / (m : ℝ)) /
        (2 * ((m.factorial : ℝ) ^ d)) ^ (1 / (m : ℝ)) := by
    rw [show ((d : ℝ) ^ d * (Real.sqrt (2 * Real.pi * (d * m))) ^ (1 / (m : ℝ))) /
          (2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ)) =
        (Real.exp (-(d : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ d * (Real.sqrt (2 * Real.pi * (d * m))) ^
          (1 / (m : ℝ))) / (Real.exp (-(d : ℝ)) * (m : ℝ) ^ d * (2 * (12 / 11 : ℝ) *
          (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ))) by
      rw [mul_pow]; field_simp [(Real.exp_pos _).ne', hm_pos.ne']]
    exact div_lt_div_of_lt (stirling_lt_factorial_mul_rpow hd hm1)
      (two_mul_factorial_pow_rpow_lt hd (by dsimp [d]; omega) hm) (by positivity) (by positivity)
  have h_full := div_lt_div_of_lt h_ratio_num h_s1 (by positivity) (by positivity)
  rw [← Real.div_rpow (by positivity) (by positivity),
    ← rpow_nat_inv_cancel (by positivity : 0 ≤ (100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) hm1,
    ← Real.div_rpow (by positivity) (by positivity), show (((d : ℝ) ^ d *
      (Real.sqrt (2 * Real.pi * (d * m))) ^ (1 / (m : ℝ))) / (2 * (12 / 11 : ℝ) *
      (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ))) / stirlingUb s = ((d : ℝ) ^ d /
      stirlingUb s) * ((Real.sqrt (2 * Real.pi * (d * m))) ^ (1 / (m : ℝ)) / (2 * (12 / 11 : ℝ) *
      (Real.sqrt (2 * Real.pi * m)) ^ d) ^ (1 / (m : ℝ))) by ring, stirlingUb_inv_eq] at h_full
  exact h_full

private lemma HVal_le_stirling_inv_ub {t l s : ℕ} (htl : t ≤ l) (hls : l < s)
    (hs0 : s0Threshold t l ≤ s) :
    HVal t l s ≤ ((s - l + t : ℕ) : ℝ) ^ (s - l + t) / stirlingUb s := by
  let d : ℕ := s - l + t; have hpi := Real.pi_pos; have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by dsimp [d]; omega)
  have h1 : 1 - ((l : ℝ) - t + 1) / ((s : ℝ) + 1) = (d : ℝ) / ((s : ℝ) + 1) := by
    rw [show (d : ℝ) = (s : ℝ) - l + t by dsimp [d]; rw [Nat.cast_add, Nat.cast_sub hls.le]]
    field_simp [hs1_ne]; ring
  have hf_eq : fAux t l s / (d : ℝ) ^ (l - t + 1) = (d : ℝ) ^ d / ((s : ℝ) + 1) ^ (s + 1) := by
    rw [fAux_def, h1, div_pow, show s + 1 = d + (l - t + 1) by dsimp [d]; omega, pow_add]
    field_simp [pow_ne_zero _ hd_pos.ne']
  have hle := mul_le_mul_of_nonneg_left (half_exp_le_fAux_of_s0Threshold_le htl hs0)
    (by positivity : 0 ≤ (363 / 400 : ℝ) * (Real.exp ((s : ℝ) + 1) /
      (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * (d : ℝ) ^ (l - t + 1))))
  rw [← HVal_def] at hle; refine hle.trans_eq ?_
  rw [show (363 / 400 : ℝ) * (Real.exp ((s : ℝ) + 1) /
        (Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) * (d : ℝ) ^ (l - t + 1))) * fAux t l s =
      (363 / 400 : ℝ) * Real.exp ((s : ℝ) + 1) * (fAux t l s / (d : ℝ) ^ (l - t + 1)) /
        Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) by ring, hf_eq]
  dsimp only [d]; rw [stirlingUb_inv_eq]
  field_simp [hs1_ne, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * ((s : ℝ) + 1))).ne']

/-- Ramharter–Zamboni asymptotic factorial-ratio lower bound: for `t ≤ l < s` and
`s ≥ s0Threshold t l`, the ratio strictly exceeds `(HVal t l s) ^ m` for all large `m`. -/
theorem eventually_HVal_pow_lt_factorial_ratio {t l s : ℕ} (htl : t ≤ l)
    (hls : l < s) (hs0 : s0Threshold t l ≤ s) :
    ∀ᶠ m : ℕ in atTop, (HVal t l s) ^ m <
      ((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m) := by
  let d : ℕ := s - l + t; have hd1 : 1 ≤ d := (by dsimp [d]; omega)
  have hpi := Real.pi_pos; have hUb := stirlingUb_pos s
  obtain ⟨θ, hθ0, hθ1, hθ_lt⟩ := exists_lt_one_factorial_div_stirling (s + 1) (by omega)
  have h_s1_lt : (100 / 99 : ℝ) * ((s + 1).factorial : ℝ) < θ * stirlingUb s := by
    simpa [stirlingUb, Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm] using
      mul_lt_mul_of_pos_left hθ_lt (by norm_num : (0 : ℝ) < 100 / 99)
  let C : ℝ := 2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi)) ^ d / Real.sqrt (2 * Real.pi * d)
  have h_lim : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) ^ d / (1 / θ) ^ m)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt d ((one_lt_div hθ0).mpr hθ1)).const_mul C
  filter_upwards [h_lim.eventually (gt_mem_nhds one_pos), eventually_gt_atTop d] with m hm_corr hdm
  have hm1 : 1 ≤ m := (by omega); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
  have hC_lt : C * (m : ℝ) ^ d < (1 / θ) ^ m := by
    rwa [mul_div_assoc', div_lt_one (by positivity)] at hm_corr
  have h2_le_C : 2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d ≤
      C * (m : ℝ) ^ d * Real.sqrt (2 * Real.pi * (d * m : ℝ)) := by
    have h1 : 2 * (12 / 11 : ℝ) * (Real.sqrt (2 * Real.pi * m)) ^ d ≤
        C * (m : ℝ) ^ d * Real.sqrt (2 * Real.pi * d) := by
      rw [Real.sqrt_mul (by positivity), mul_pow, show C * (m : ℝ) ^ d *
          Real.sqrt (2 * Real.pi * d) = 2 * (12 / 11 : ℝ) * ((Real.sqrt (2 * Real.pi)) ^ d *
          (m : ℝ) ^ d) by dsimp [C]; field_simp
          [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * d)).ne']]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩) d) (by positivity))
        (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ 2 * Real.pi * d by positivity])) (by positivity))
  have hratio_mid : ((d : ℝ) ^ d) ^ m / (C * (m : ℝ) ^ d) <
      ((d * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ d)) := by
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (d * m : ℝ)) := by positivity
    rw [show ((d : ℝ) ^ d) ^ m / (C * (m : ℝ) ^ d) = ((Real.exp (-(d : ℝ)) * (m : ℝ) ^ d) ^ m *
        ((d : ℝ) ^ d) ^ m * Real.sqrt (2 * Real.pi * (d * m : ℝ))) / ((Real.exp (-(d : ℝ)) *
        (m : ℝ) ^ d) ^ m * (C * (m : ℝ) ^ d * Real.sqrt (2 * Real.pi * (d * m : ℝ)))) by
      field_simp [(Real.exp_pos _).ne', hm_pos.ne', hsq_pos.ne']]
    exact div_lt_div_of_lt (factorial_mul_lb hd1 hm1) ((two_mul_factorial_pow_ub hd1 hdm).trans_le
      (mul_le_mul_of_nonneg_left h2_le_C (by positivity))) (by positivity) (by positivity)
  have hH_lt_lhs : ((d : ℝ) ^ d / stirlingUb s) ^ m <
      (((d : ℝ) ^ d) ^ m / (C * (m : ℝ) ^ d)) / (θ * stirlingUb s) ^ m := by
    rw [show (((d : ℝ) ^ d) ^ m / (C * (m : ℝ) ^ d)) / (θ * stirlingUb s) ^ m =
        ((d : ℝ) ^ d / stirlingUb s) ^ m * ((1 / θ) ^ m / (C * (m : ℝ) ^ d)) by
      rw [div_pow, mul_pow, one_div, inv_pow]; ring]
    exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div (by positivity)).mpr hC_lt)
  exact (pow_le_pow_left₀ (HVal_pos hls).le (HVal_le_stirling_inv_ub htl hls hs0) m).trans_lt
    (hH_lt_lhs.trans (div_lt_div_of_lt hratio_mid (pow_lt_pow_left₀ h_s1_lt (by positivity)
      (Nat.ne_of_gt hm1)) (by positivity) (by positivity)))

/-- Eventual `m`-th root lower bound `HVal t l s < (ratio m) ^ (1 / m)` for `t ≤ l < s` and
`s ≥ s0Threshold t l`. -/
theorem eventually_HVal_lt_factorial_ratio_rpow {t l s : ℕ} (htl : t ≤ l)
    (hls : l < s) (hs0 : s0Threshold t l ≤ s) :
    ∀ᶠ m : ℕ in atTop, HVal t l s <
      (((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m)) ^ (1 / (m : ℝ)) := by
  filter_upwards [eventually_HVal_pow_lt_factorial_ratio htl hls hs0,
    eventually_ge_atTop 1] with m hm hm1
  have hr := Real.rpow_lt_rpow (pow_nonneg (HVal_pos hls).le m) hm
    (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rwa [rpow_nat_inv_cancel (HVal_pos hls).le hm1] at hr

private lemma factorial_add_le_pow_mul_factorial (a k : ℕ) :
    (a + k).factorial ≤ (a + k) ^ k * a.factorial := by
  induction k with | zero => simp | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ]
    exact (Nat.mul_le_mul_left _ ih).trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by omega : a + k ≤ a + k + 1) k))).trans_eq
        (by rw [pow_succ', mul_assoc, show a + k + 1 = a + (k + 1) by omega]))

private lemma factorial_mul_le_pow_mul_factorial_pow (d m : ℕ) :
    (d * m).factorial ≤ d ^ (d * m) * m.factorial ^ d := by
  induction m with | zero => simp | succ m ih =>
    rw [mul_add, mul_one, Nat.factorial_succ]
    have h1 := factorial_add_le_pow_mul_factorial (d * m) d
    rw [show (d * m + d) ^ d = d ^ d * (m + 1) ^ d by rw [← mul_pow]; ring_nf] at h1
    exact h1.trans ((Nat.mul_le_mul_left _ ih).trans_eq (by rw [mul_pow, pow_add]; ring))

/-- Coboundedness guard ensuring `Filter.liminf` of the `m`-th root factorial ratio is finite
and well-behaved (bounded above for all `m ≥ 1`). -/
theorem isCoboundedUnder_ge_factorial_ratio_rpow (t l s : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun m : ℕ ↦
      (((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m)) ^ (1 / (m : ℝ))) := by
  let d : ℕ := s - l + t
  let B : ℝ := max 1 ((d : ℝ) ^ d) / ((100 / 99 : ℝ) * ((s + 1).factorial : ℝ))
  refine isCoboundedUnder_ge_of_eventually_le atTop (x := B) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  have hnum_le : ((d * m).factorial : ℝ) / (2 * (m.factorial : ℝ) ^ d) ≤
      (max 1 ((d : ℝ) ^ d)) ^ m := by
    calc ((d * m).factorial : ℝ) / (2 * (m.factorial : ℝ) ^ d)
        ≤ ((d : ℝ) ^ (d * m) * (m.factorial : ℝ) ^ d) / (2 * (m.factorial : ℝ) ^ d) := by
          gcongr; exact_mod_cast factorial_mul_le_pow_mul_factorial_pow d m
      _ = ((d : ℝ) ^ d) ^ m / 2 := by
          rw [← pow_mul]; field_simp [(by positivity : 0 < (m.factorial : ℝ) ^ d).ne']
      _ ≤ (max 1 ((d : ℝ) ^ d)) ^ m := (div_le_self (by positivity) (by norm_num)).trans
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) m)
  have hr := Real.rpow_le_rpow (by positivity) (show (((d * m).factorial : ℝ) /
      (2 * (m.factorial : ℝ) ^ d)) / (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m) ≤ B ^ m by
    dsimp [B]; rw [div_pow]; exact div_le_div_of_nonneg_right hnum_le (by positivity))
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rwa [rpow_nat_inv_cancel (by dsimp [B]; positivity) hm1] at hr

/-- `liminf` lower bound corresponding to the asymptotic Stirling estimate in Ramharter–Zamboni:
`HVal t l s ≤ Filter.liminf (fun m ↦ (ratio m) ^ (1 / m)) Filter.atTop`. -/
theorem HVal_le_liminf_factorial_ratio_rpow {t l s : ℕ} (htl : t ≤ l)
    (hls : l < s) (hs0 : s0Threshold t l ≤ s) :
    HVal t l s ≤ liminf (fun m : ℕ ↦
      (((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m)) ^ (1 / (m : ℝ))) atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_factorial_ratio_rpow t l s)
    ((eventually_HVal_lt_factorial_ratio_rpow htl hls hs0).mono fun _ hm ↦ hm.le)

end Papers.arxiv_2105_09000
