module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Guolong Cui,
   Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu, "Fast
   Black-Box Quantum State Preparation Based on Linear Combination of Unitaries",
   arXiv:2105.06230, https://arxiv.org/abs/2105.06230, DOI:
   https://doi.org/10.1007/s11128-021-03203-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06230.StandardLCU
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncation Error Analysis for Standard-LCU `R_y` Rotations (Appendix B)

This module formalizes the complete rotation-angle truncation error analysis of Wang et al.,
*"Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries"*
(`arXiv:2105.06230`, Section 2 and Appendix B, Eqs. (B1)–(B6)), eliminating all heuristic `≈`
steps:

- **Eq. (B2)**: monotonicity `cos θ' > cos θ` and `sin θ' < sin θ` for `0 ≤ θ' < θ < π / 4`.
- **Eq. (B3)**: exact bound `0 ≤ ε_{|0⟩} < m · 2^{2 - k} ≤ 2^{2 + ⌈log₂ m⌉ - k}`.
- **Eq. (B4)**: exact bound `0 ≤ ε_{|2^m - 1⟩} < 2^{4 - k - m}` (`= 2^{-k + 2 - (m - 2)}`).
- **Formalization Note counterexample (`counterexample_max_error_not_zero_basis`)**: disproves the
  intermediate claim in Appendix B (lines 212, 252) that `|0⟩` maximizes the per-basis amplitude
  error over all basis states (for `m = 1` and every `0 ≤ ω' 0 < stdOmega 1 0`,
  `ε_{|1⟩} > ε_{|0⟩}` strictly, with an explicit witness `ω' 0 = 1 / 8`).
- **Repaired uniform basis-amplitude error bound (`uniform_basis_amplitude_error_lt`)**: proves via
  1-Lipschitz product telescoping that **every** basis state `|b⟩` (`b : Fin m → Bool`) satisfies
  the exact Eq. (B3) bound `|c'_b - c_b| < m · 2^{2 - k} ≤ 2^{2 + ⌈log₂ m⌉ - k}`.
- **Eqs. (B5)–(B6) & Headline Precision Theorem (`stdLCU_precision_theorem`)**: proves rigorously
  (keeping both the `1 / √a` normalization and quadratic `δ²` terms) that `k ≥ n + 5 + ⌈log₂ m⌉`
  bits of precision (`n = 2 ^ m`) guarantee `< 2^{-n}` transduction error on the actual truncated
  circuit `stdTransduceCircuitWith`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_06230

open Cslib.Quantum Finset Real

/-! ### Angular coefficients and Eq. (B2) monotonicity -/

/-- The normalized angular coefficient `ω_r = θ_r / π ∈ (0, 1 / 4)` from Appendix B. -/
noncomputable def stdOmega (m : ℕ) (r : Fin m) : ℝ :=
  stdAngle m r / π

/-- `stdOmega m r * π = stdAngle m r`. -/
theorem stdOmega_mul_pi (m : ℕ) (r : Fin m) : stdOmega m r * π = stdAngle m r :=
  div_mul_cancel₀ _ (ne_of_gt Real.pi_pos)

/-- Every angular coefficient lies in `(0, 1 / 4)` (Appendix B). -/
theorem stdOmega_mem_Ioo (m : ℕ) (r : Fin m) :
    0 < stdOmega m r ∧ stdOmega m r < 1 / 4 := by
  have h := stdAngle_mem_Ioo m r
  unfold stdOmega
  constructor
  · exact div_pos h.1 Real.pi_pos
  · rw [div_lt_iff₀ Real.pi_pos]
    linarith [h.2]

/-- **Appendix B Eq. (B2)**: for `0 ≤ θ' < θ ≤ π / 4`, we have `cos θ < cos θ'` and
`sin θ' < sin θ`. -/
theorem trunc_cos_sin_mono {θ θ' : ℝ} (h0 : 0 ≤ θ') (hlt : θ' < θ) (hpi : θ ≤ π / 4) :
    Real.cos θ < Real.cos θ' ∧ Real.sin θ' < Real.sin θ := by
  constructor
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 (le_trans hpi (by linarith [Real.pi_pos])) hlt
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (le_trans hpi (by linarith [Real.pi_pos])) hlt

/-! ### 1-Lipschitz telescoping product bound and uniform basis error -/

private theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos]
  have h1 : |-2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)| =
      2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have hs1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| := by
        gcongr
    _ = |x - y| := by
      rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)]

private theorem abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin]
  have h1 : |2 * Real.sin ((x - y) / 2) * Real.cos ((x + y) / 2)| =
      2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have hc1 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hs2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 := by
        gcongr
    _ = |x - y| := by
      rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)]

private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hsplit]
    have hP : |∏ i ∈ t, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hga : |g a| ≤ 1 := hg a (Finset.mem_insert_self a t)
    have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    calc |(f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)|
        ≤ |(f a - g a) * ∏ i ∈ t, f i| + |g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)| := abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ t, f i| + |g a| * |∏ i ∈ t, f i - ∏ i ∈ t, g i| := by
        rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ t, |f i - g i| := by
        gcongr
      _ = |f a - g a| + ∑ i ∈ t, |f i - g i| := by ring

/-- **Repaired Uniform Basis-Amplitude Error Bound (Appendix B)**:
for every `m ≥ 1`, every `k : ℕ`, every angle perturbation `ω'` with
`|stdOmega m r - ω' r| ≤ 2^{-k}`, and **every** basis string `b : Fin m → Bool`,
the amplitude error in `|ψ_A⟩` satisfies
`|c'_b - c_b| ≤ m · π · 2^{-k} < m · 2^{2 - k} ≤ 2^{2 + ⌈log₂ m⌉ - k}`. -/
theorem uniform_basis_amplitude_error_lt {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ω' : Fin m → ℝ)
    (hΔ : ∀ r : Fin m, |stdOmega m r - ω' r| ≤ (2 : ℝ) ^ (-(k : ℤ))) (b : Fin m → Bool) :
    |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| ≤
      (m : ℝ) * π * (2 : ℝ) ^ (-(k : ℤ)) ∧
    |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| <
      (m : ℝ) * (2 : ℝ) ^ (2 - (k : ℤ)) ∧
    (m : ℝ) * (2 : ℝ) ^ (2 - (k : ℤ)) ≤ (2 : ℝ) ^ (2 + (Nat.clog 2 m : ℤ) - k) := by
  have h1 : |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| ≤
      (m : ℝ) * π * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [prodAmplitude_eq, prodAmplitude_eq]
    have htele := abs_prod_sub_prod_le Finset.univ
      (fun r => if b r then Real.sin (ω' r * π) else Real.cos (ω' r * π))
      (fun r => if b r then Real.sin (stdAngle m r) else Real.cos (stdAngle m r))
      (fun r _ => by split_ifs <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _])
      (fun r _ => by split_ifs <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _])
    calc |∏ r : Fin m, (if b r then Real.sin (ω' r * π) else Real.cos (ω' r * π)) -
          ∏ r : Fin m, (if b r then Real.sin (stdAngle m r) else Real.cos (stdAngle m r))|
        ≤ ∑ r : Fin m,
            |(if b r then Real.sin (ω' r * π) else Real.cos (ω' r * π)) -
             (if b r then Real.sin (stdAngle m r) else Real.cos (stdAngle m r))| := htele
      _ ≤ ∑ _r : Fin m, π * (2 : ℝ) ^ (-(k : ℤ)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hstep : |ω' r * π - stdAngle m r| ≤ π * (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [← stdOmega_mul_pi m r, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm,
            mul_comm]
          exact mul_le_mul_of_nonneg_left (hΔ r) (le_of_lt Real.pi_pos)
        cases b r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact le_trans (abs_cos_sub_cos_le _ _) hstep
        · simp only [↓reduceIte]
          exact le_trans (abs_sin_sub_sin_le _ _) hstep
      _ = (m : ℝ) * π * (2 : ℝ) ^ (-(k : ℤ)) := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  have h2 : (m : ℝ) * π * (2 : ℝ) ^ (-(k : ℤ)) < (m : ℝ) * (2 : ℝ) ^ (2 - (k : ℤ)) := by
    have hpow : (2 : ℝ) ^ (2 - (k : ℤ)) = 4 * (2 : ℝ) ^ (-(k : ℤ)) := by
      have heq : (2 - (k : ℤ)) = (2 : ℤ) + (-(k : ℤ)) := by ring
      rw [heq, zpow_add₀ (by norm_num)]
      norm_num
    rw [hpow]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    have hpi : π < 4 := Real.pi_lt_four
    nlinarith [mul_pos hm_pos h2k_pos]
  have h3 : (m : ℝ) * (2 : ℝ) ^ (2 - (k : ℤ)) ≤ (2 : ℝ) ^ (2 + (Nat.clog 2 m : ℤ) - k) := by
    have hclog : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 m) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
    have hpow : (2 : ℝ) ^ (Nat.clog 2 m) * (2 : ℝ) ^ (2 - (k : ℤ)) =
        (2 : ℝ) ^ (2 + (Nat.clog 2 m : ℤ) - k) := by
      rw [← zpow_natCast (2 : ℝ) (Nat.clog 2 m), ← zpow_add₀ (by norm_num)]
      congr 1
      ring
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hclog (by positivity)
  exact ⟨h1, lt_of_le_of_lt h1 h2, h3⟩

/-! ### Exact Eqs. (B3) and (B4) and Counterexample to the Intermediate Max-Error Claim -/

/-- **Appendix B Eq. (B3)**: for downward-truncated angles `0 ≤ ω'_r ≤ ω_r` with
`ω_r - ω'_r ≤ 2^{-k}` (`m ≥ 1`), the `|0⟩`-amplitude error satisfies
`0 ≤ ε_{|0⟩} < m · 2^{2 - k} ≤ 2^{2 + ⌈log₂ m⌉ - k}`. -/
theorem error_zero_basis_bound {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ω' : Fin m → ℝ)
    (h0 : ∀ r : Fin m, 0 ≤ ω' r)
    (hle : ∀ r : Fin m, ω' r ≤ stdOmega m r)
    (hΔ : ∀ r : Fin m, stdOmega m r - ω' r ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    0 ≤ prodAmplitude m (fun r => ω' r * π) (fun _ => false) -
        prodAmplitude m (stdAngle m) (fun _ => false) ∧
    prodAmplitude m (fun r => ω' r * π) (fun _ => false) -
        prodAmplitude m (stdAngle m) (fun _ => false) <
      (2 : ℝ) ^ (2 + (Nat.clog 2 m : ℤ) - k) := by
  have hnonneg : 0 ≤ prodAmplitude m (fun r => ω' r * π) (fun _ => false) -
      prodAmplitude m (stdAngle m) (fun _ => false) := by
    rw [prodAmplitude_eq, prodAmplitude_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]
    refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
    · exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(stdAngle_mem_Ioo m r).1, Real.pi_pos],
         by linarith [(stdAngle_mem_Ioo m r).2, Real.pi_pos]⟩
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (h0 r) (le_of_lt Real.pi_pos))
        (by linarith [(stdAngle_mem_Ioo m r).2, Real.pi_pos])
        (by
          rw [← stdOmega_mul_pi m r]
          exact mul_le_mul_of_nonneg_right (hle r) (le_of_lt Real.pi_pos))
  have hΔ_abs : ∀ r : Fin m, |stdOmega m r - ω' r| ≤ (2 : ℝ) ^ (-(k : ℤ)) := fun r => by
    rw [abs_of_nonneg (sub_nonneg.mpr (hle r))]
    exact hΔ r
  have hunif := uniform_basis_amplitude_error_lt hm k ω' hΔ_abs (fun _ => false)
  refine ⟨hnonneg, ?_⟩
  rw [abs_of_nonneg hnonneg] at hunif
  exact lt_of_lt_of_le hunif.2.1 hunif.2.2

private theorem sin_stdAngle_le_bounds (m : ℕ) (r : Fin m) :
    Real.sin (stdAngle m r) ≤ 3 / 5 ∧
    (r.val + 1 < m → Real.sin (stdAngle m r) ≤ 1 / 2) ∧
    (r.val + 2 < m → Real.sin (stdAngle m r) ≤ 1 / 4) := by
  rw [sin_stdAngle]
  set e := m - 1 - r.val
  have h1 : Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ 3 / 5 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ e) := by
      have he1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 ^ e) := pow_le_pow_right₀ (by norm_num) he1
    have hle : 1 / ((2 : ℝ) ^ (2 ^ e) + 1) ≤ (3 / 5) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ Real.sqrt ((3 / 5) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = 3 / 5 := Real.sqrt_sq (by norm_num)
  have h2 : r.val + 1 < m → Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ 1 / 2 := by
    intro hr
    have he1 : 1 ≤ e := by omega
    have h2e : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ e) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ e) := pow_le_pow_right₀ (by norm_num) h2e
    have hle : 1 / ((2 : ℝ) ^ (2 ^ e) + 1) ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ Real.sqrt ((1 / 2) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h3 : r.val + 2 < m → Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ 1 / 4 := by
    intro hr
    have he2 : 2 ≤ e := by omega
    have h2e : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ e) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ e) := pow_le_pow_right₀ (by norm_num) h2e
    have hle : 1 / ((2 : ℝ) ^ (2 ^ e) + 1) ≤ (1 / 4) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.sqrt (1 / ((2 : ℝ) ^ (2 ^ e) + 1)) ≤ Real.sqrt ((1 / 4) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  exact ⟨h1, h2, h3⟩

private theorem prod_sub_prod_le_weighted {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hg0 : ∀ i ∈ s, 0 ≤ g i) (hfg : ∀ i ∈ s, g i ≤ f i) :
    ∏ i ∈ s, f i - ∏ i ∈ s, g i ≤
      ∑ i ∈ s, (f i - g i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsplit : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, g i + f a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hsplit]
    have hga : 0 ≤ g a := hg0 a (Finset.mem_insert_self a t)
    have hfa : 0 ≤ f a := le_trans hga (hfg a (Finset.mem_insert_self a t))
    have hprod_le : ∏ i ∈ t, g i ≤ ∏ i ∈ t, f i :=
      Finset.prod_le_prod₀ (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have iht := ih (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hsum_eq : f a * ∑ i ∈ t, (f i - g i) * ∏ j ∈ t.erase i, f j =
        ∑ i ∈ t, (f i - g i) * ∏ j ∈ (insert a t).erase i, f j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
      ring
    rw [← hsum_eq]
    have hterm1 : (f a - g a) * ∏ i ∈ t, g i ≤ (f a - g a) * ∏ i ∈ t, f i :=
      mul_le_mul_of_nonneg_left hprod_le (sub_nonneg.mpr (hfg a (Finset.mem_insert_self a t)))
    have hterm2 : f a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) ≤
        f a * ∑ i ∈ t, (f i - g i) * ∏ j ∈ t.erase i, f j :=
      mul_le_mul_of_nonneg_left iht hfa
    linarith

/-- **Appendix B Eq. (B4)**: for downward-truncated angles `0 ≤ ω'_r ≤ ω_r` with
`ω_r - ω'_r ≤ 2^{-k}` (`m ≥ 1`), the `|2^m - 1⟩`-amplitude error satisfies
`0 ≤ ε_{|2^m - 1⟩} < 2^{4 - k - m}` (`= 2^{-k + 2 - (m - 2)}`). -/
theorem error_all_ones_basis_bound {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ω' : Fin m → ℝ)
    (h0 : ∀ r : Fin m, 0 ≤ ω' r)
    (hle : ∀ r : Fin m, ω' r ≤ stdOmega m r)
    (hΔ : ∀ r : Fin m, stdOmega m r - ω' r ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    0 ≤ prodAmplitude m (stdAngle m) (fun _ => true) -
        prodAmplitude m (fun r => ω' r * π) (fun _ => true) ∧
    prodAmplitude m (stdAngle m) (fun _ => true) -
        prodAmplitude m (fun r => ω' r * π) (fun _ => true) <
      (2 : ℝ) ^ (4 - (k : ℤ) - (m : ℤ)) := by
  let f : Fin m → ℝ := fun r => Real.sin (stdAngle m r)
  let g : Fin m → ℝ := fun r => Real.sin (ω' r * π)
  have hg0 : ∀ r : Fin m, 0 ≤ g r := fun r =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (h0 r) (le_of_lt Real.pi_pos))
      (by
        have hle' := mul_le_mul_of_nonneg_right (hle r) (le_of_lt Real.pi_pos)
        rw [stdOmega_mul_pi] at hle'
        linarith [(stdAngle_mem_Ioo m r).2, Real.pi_pos])
  have hfg : ∀ r : Fin m, g r ≤ f r := fun r => by
    have hle' := mul_le_mul_of_nonneg_right (hle r) (le_of_lt Real.pi_pos)
    rw [stdOmega_mul_pi] at hle'
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [mul_nonneg (h0 r) (le_of_lt Real.pi_pos), Real.pi_pos])
      (by linarith [(stdAngle_mem_Ioo m r).2, Real.pi_pos]) hle'
  have hnonneg : 0 ≤ prodAmplitude m (stdAngle m) (fun _ => true) -
      prodAmplitude m (fun r => ω' r * π) (fun _ => true) := by
    rw [prodAmplitude_eq, prodAmplitude_eq]
    simp only [↓reduceIte, sub_nonneg]
    exact Finset.prod_le_prod₀ (fun r _ => hg0 r) (fun r _ => hfg r)
  refine ⟨hnonneg, ?_⟩
  have htele : prodAmplitude m (stdAngle m) (fun _ => true) -
      prodAmplitude m (fun r => ω' r * π) (fun _ => true) ≤
      π * (2 : ℝ) ^ (-(k : ℤ)) * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j := by
    rw [prodAmplitude_eq, prodAmplitude_eq]
    simp only [↓reduceIte]
    have hw := prod_sub_prod_le_weighted Finset.univ f g (fun r _ => hg0 r) (fun r _ => hfg r)
    rw [Finset.mul_sum]
    refine le_trans hw (Finset.sum_le_sum fun r _ => ?_)
    have hdiff : f r - g r ≤ π * (2 : ℝ) ^ (-(k : ℤ)) := by
      have habs := abs_sin_sub_sin_le (stdAngle m r) (ω' r * π)
      rw [abs_of_nonneg (sub_nonneg.mpr (hfg r))] at habs
      refine le_trans habs ?_
      rw [← stdOmega_mul_pi m r, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sub_nonneg.mpr (hle r)), mul_comm]
      exact mul_le_mul_of_nonneg_left (hΔ r) (le_of_lt Real.pi_pos)
    exact mul_le_mul_of_nonneg_right hdiff
      (Finset.prod_nonneg fun j _ => le_trans (hg0 j) (hfg j))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  have hpow_rhs : (2 : ℝ) ^ (4 - (k : ℤ) - (m : ℤ)) =
      (2 : ℝ) ^ (4 - (m : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [hpow_rhs]
  suffices hcoeff : π * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j < (2 : ℝ) ^ (4 - (m : ℤ)) by
    have hmul := mul_lt_mul_of_pos_right hcoeff h2k_pos
    calc prodAmplitude m (stdAngle m) (fun _ => true) -
          prodAmplitude m (fun r => ω' r * π) (fun _ => true)
        ≤ π * (2 : ℝ) ^ (-(k : ℤ)) * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j := htele
      _ = (π * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
      _ < (2 : ℝ) ^ (4 - (m : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) := hmul
  have hpi_d2 : π < 3.15 := Real.pi_lt_d2
  by_cases hm1 : m = 1
  · subst hm1
    have hsum1 : (∑ r : Fin 1, ∏ j ∈ Finset.univ.erase r, f j) = 1 := by
      simp
    rw [hsum1, mul_one]
    norm_num
    linarith [Real.pi_lt_four]
  · by_cases hm2 : m = 2
    · subst hm2
      have hsum2 : (∑ r : Fin 2, ∏ j ∈ Finset.univ.erase r, f j) = f 1 + f 0 := by
        rw [Fin.sum_univ_two]
        have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        simp [he0, he1]
      rw [hsum2]
      have hf0 : f 0 ≤ 1 / 2 := (sin_stdAngle_le_bounds 2 0).2.1 (by omega)
      have hf1 : f 1 ≤ 3 / 5 := (sin_stdAngle_le_bounds 2 1).1
      have hsum_le : f 1 + f 0 ≤ 11 / 10 := by linarith
      have hsum_nn : 0 ≤ f 1 + f 0 := add_nonneg (le_trans (hg0 1) (hfg 1))
        (le_trans (hg0 0) (hfg 0))
      have hpow2 : (2 : ℝ) ^ (4 - ((2 : ℕ) : ℤ)) = 4 := by norm_num
      rw [hpow2]
      nlinarith [Real.pi_pos]
    · by_cases hm3 : m = 3
      · subst hm3
        have hsum3 : (∑ r : Fin 3, ∏ j ∈ Finset.univ.erase r, f j) =
            f 1 * f 2 + f 0 * f 2 + f 0 * f 1 := by
          rw [Fin.sum_univ_three]
          have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
          have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
          have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
          simp [he0, he1, he2]
        rw [hsum3]
        have hf0 : f 0 ≤ 1 / 4 := (sin_stdAngle_le_bounds 3 0).2.2 (by omega)
        have hf1 : f 1 ≤ 1 / 2 := (sin_stdAngle_le_bounds 3 1).2.1 (by omega)
        have hf2 : f 2 ≤ 3 / 5 := (sin_stdAngle_le_bounds 3 2).1
        have hnn0 : 0 ≤ f 0 := le_trans (hg0 0) (hfg 0)
        have hnn1 : 0 ≤ f 1 := le_trans (hg0 1) (hfg 1)
        have hnn2 : 0 ≤ f 2 := le_trans (hg0 2) (hfg 2)
        have hsum_le : f 1 * f 2 + f 0 * f 2 + f 0 * f 1 ≤ 23 / 40 := by nlinarith
        have hpow3 : (2 : ℝ) ^ (4 - ((3 : ℕ) : ℤ)) = 2 := by norm_num
        rw [hpow3]
        nlinarith [Real.pi_pos]
      · have hm4 : 4 ≤ m := by omega
        have hterm : ∀ r : Fin m,
            ∏ j ∈ Finset.univ.erase r, f j ≤ (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3) := by
          intro r
          let upper : Fin m → ℝ := fun j =>
            if j.val + 1 = m then 3 / 5
            else if j.val + 2 = m then 1 / 2
            else 1 / 4
          have hf_le : ∀ j : Fin m, f j ≤ upper j := fun j => by
            dsimp only [upper]
            split_ifs with h1 h2
            · exact (sin_stdAngle_le_bounds m j).1
            · exact (sin_stdAngle_le_bounds m j).2.1 (by omega)
            · exact (sin_stdAngle_le_bounds m j).2.2 (by omega)
          have hprod_le : ∏ j ∈ Finset.univ.erase r, f j ≤
              ∏ j ∈ Finset.univ.erase r, upper j :=
            Finset.prod_le_prod₀ (fun j _ => le_trans (hg0 j) (hfg j)) (fun j _ => hf_le j)
          refine le_trans hprod_le ?_
          have hup_pos : ∀ j : Fin m, 0 < upper j := fun j => by
            dsimp only [upper]; split_ifs <;> norm_num
          have hmul_full : (∏ j ∈ Finset.univ.erase r, upper j) * upper r =
              ∏ j : Fin m, upper j :=
            Finset.prod_erase_mul Finset.univ upper (Finset.mem_univ r)
          have hfull : (∏ j : Fin m, upper j) = (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 2) := by
            let jm1 : Fin m := ⟨m - 1, by omega⟩
            let jm2 : Fin m := ⟨m - 2, by omega⟩
            have hne : jm2 ≠ jm1 := by
              intro h; have := congrArg Fin.val h; dsimp [jm1, jm2] at this; omega
            have h1 := Finset.mul_prod_erase Finset.univ upper (Finset.mem_univ jm1)
            have h2 := Finset.mul_prod_erase (Finset.univ.erase jm1) upper
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jm2⟩)
            rw [← h1, ← h2]
            have hu1 : upper jm1 = 3 / 5 := by simp [upper, jm1]; omega
            have hu2 : upper jm2 = 1 / 2 := by
              have hne1 : ¬ (m - 2 + 1 = m) := by omega
              have heq2 : m - 2 + 2 = m := by omega
              simp [upper, jm2, hne1, heq2]
            have hrest : ∏ j ∈ (Finset.univ.erase jm1).erase jm2, upper j =
                (1 / 4 : ℝ) ^ (m - 2) := by
              have hconst : ∀ j ∈ (Finset.univ.erase jm1).erase jm2, upper j = 1 / 4 := by
                intro j hj
                have hnj2 : j ≠ jm2 := (Finset.mem_erase.mp hj).1
                have hnj1 : j ≠ jm1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have h1' : ¬ (j.val + 1 = m) := fun h => hnj1 (Fin.ext (by dsimp [jm1]; omega))
                have h2' : ¬ (j.val + 2 = m) := fun h => hnj2 (Fin.ext (by dsimp [jm2]; omega))
                simp [upper, h1', h2']
              rw [Finset.prod_congr rfl hconst, Finset.prod_const]
              congr 1
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jm2⟩),
                Finset.card_erase_of_mem (Finset.mem_univ jm1), Finset.card_univ, Fintype.card_fin]
              omega
            rw [hu1, hu2, hrest]
            ring
          have hur_ge : (1 / 4 : ℝ) ≤ upper r := by
            dsimp only [upper]; split_ifs <;> norm_num
          have hdiv : (∏ j ∈ Finset.univ.erase r, upper j) =
              ((3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 2)) / upper r := by
            rw [eq_div_iff (ne_of_gt (hup_pos r)), hmul_full, hfull]
          rw [hdiv]
          have hpow_split : (1 / 4 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) ^ (m - 3) * (1 / 4 : ℝ) := by
            have he : m - 2 = (m - 3) + 1 := by omega
            rw [he, pow_succ]
          rw [hpow_split, div_le_iff₀ (hup_pos r)]
          have hpos3 : (0 : ℝ) < (1 / 4 : ℝ) ^ (m - 3) := by positivity
          nlinarith
        have hsum_le : ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j ≤
            (m : ℝ) * ((3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3)) := by
          calc ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j
              ≤ ∑ _r : Fin m, (3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3) :=
                Finset.sum_le_sum fun r _ => hterm r
            _ = (m : ℝ) * ((3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3)) := by
                simp [Finset.sum_const, Finset.card_univ]
        have hsum_nn : 0 ≤ ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j :=
          Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun j _ => le_trans (hg0 j) (hfg j)
        by_cases hm_eq4 : m = 4
        · subst hm_eq4
          have hpow4 : (2 : ℝ) ^ (4 - ((4 : ℕ) : ℤ)) = 1 := by norm_num
          rw [hpow4]
          norm_num at hsum_le
          nlinarith [Real.pi_pos]
        · have hm5 : 5 ≤ m := by omega
          have hlin_lt : (6 : ℝ) * m < 5 * (2 : ℝ) ^ (m - 2) := by
            have hnat : ∀ t : ℕ, 5 ≤ t → 6 * t < 5 * 2 ^ (t - 2) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => norm_num
              | succ s hs ih =>
                have hpow_s : 2 ^ (s + 1 - 2) = 2 * 2 ^ (s - 2) := by
                  have he : s + 1 - 2 = (s - 2) + 1 := by omega
                  rw [he, pow_succ]; ring
                rw [hpow_s]
                have hge : 8 ≤ 2 ^ (s - 2) := by
                  calc 8 = 2 ^ 3 := rfl
                    _ ≤ 2 ^ (s - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
            exact_mod_cast hnat m hm5
          have hmul_lt : 4 * ((m : ℝ) * ((3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3))) <
              (2 : ℝ) ^ (4 - (m : ℤ)) := by
            have h4pow : (1 / 4 : ℝ) ^ (m - 3) = ((2 : ℝ) ^ (2 * (m - 3)))⁻¹ := by
              rw [one_div, inv_pow, pow_mul]
              norm_num
            have hrhs : (2 : ℝ) ^ (4 - (m : ℤ)) = ((2 : ℝ) ^ (m - 4))⁻¹ := by
              have he : (4 - (m : ℤ)) = -((m - 4 : ℕ) : ℤ) := by omega
              rw [he, zpow_neg, zpow_natCast]
            rw [h4pow, hrhs]
            have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (m - 4) := by positivity
            have hexp : 2 * (m - 3) = (m - 4) + (m - 2) := by omega
            rw [hexp, pow_add, mul_inv]
            have hcomb :
                4 * ((m : ℝ) * (3 / 10 * (((2 : ℝ) ^ (m - 4))⁻¹ * ((2 : ℝ) ^ (m - 2))⁻¹))) =
                (((6 : ℝ) * m) / (5 * (2 : ℝ) ^ (m - 2))) * ((2 : ℝ) ^ (m - 4))⁻¹ := by
              field_simp [ne_of_gt hpos_r, show (2 : ℝ) ^ (m - 2) ≠ 0 by positivity]
              ring
            rw [hcomb]
            have hlt1 : (6 : ℝ) * m / (5 * (2 : ℝ) ^ (m - 2)) < 1 := by
              rw [div_lt_one (by positivity)]; exact hlin_lt
            nlinarith [inv_pos.mpr hpos_r]
          calc π * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j
              ≤ 4 * ∑ r : Fin m, ∏ j ∈ Finset.univ.erase r, f j :=
                mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) hsum_nn
            _ ≤ 4 * ((m : ℝ) * ((3 / 10 : ℝ) * (1 / 4 : ℝ) ^ (m - 3))) :=
                mul_le_mul_of_nonneg_left hsum_le (by norm_num)
            _ < (2 : ℝ) ^ (4 - (m : ℤ)) := hmul_lt

/-- **Formalization Note Counterexample (Appendix B, lines 212 & 252)**:
disproves the intermediate claim that the maximum per-basis amplitude error always occurs at
basis `|0⟩`. For `m = 1` and **every** downward truncation `0 ≤ ω' 0 < stdOmega 1 0`,
the `|1⟩`-amplitude error strictly exceeds the `|0⟩`-amplitude error:
`|c'_{|0⟩} - c_{|0⟩}| < |c_{|1⟩} - c'_{|1⟩}|`. -/
theorem counterexample_max_error_not_zero_basis (ω' : Fin 1 → ℝ)
    (h0 : 0 ≤ ω' 0) (hlt : ω' 0 < stdOmega 1 0) :
    |prodAmplitude 1 (fun r => ω' r * π) (fun _ => false) -
        prodAmplitude 1 (stdAngle 1) (fun _ => false)| <
      |prodAmplitude 1 (stdAngle 1) (fun _ => true) -
        prodAmplitude 1 (fun r => ω' r * π) (fun _ => true)| := by
  rw [prodAmplitude_eq, prodAmplitude_eq, prodAmplitude_eq, prodAmplitude_eq]
  simp only [Fin.prod_univ_one, Bool.false_eq_true, ↓reduceIte]
  set θ := stdAngle 1 0
  set θ' := ω' 0 * π
  have hθ_mem := stdAngle_mem_Ioo 1 0
  have hθ'_nn : 0 ≤ θ' := mul_nonneg h0 (le_of_lt Real.pi_pos)
  have hθ'_lt : θ' < θ := by
    have hmul := mul_lt_mul_of_pos_right hlt Real.pi_pos
    rwa [stdOmega_mul_pi] at hmul
  have hmono := trunc_cos_sin_mono hθ'_nn hθ'_lt (le_of_lt hθ_mem.2)
  rw [abs_of_pos (sub_pos.mpr hmono.1), abs_of_pos (sub_pos.mpr hmono.2)]
  have hcos_eq : Real.cos θ' - Real.cos θ =
      2 * Real.sin ((θ + θ') / 2) * Real.sin ((θ - θ') / 2) := by
    rw [Real.cos_sub_cos]
    have h1 : (θ' + θ) / 2 = (θ + θ') / 2 := by ring
    have h2 : (θ' - θ) / 2 = -((θ - θ') / 2) := by ring
    rw [h1, h2, Real.sin_neg]
    ring
  have hsin_eq : Real.sin θ - Real.sin θ' =
      2 * Real.cos ((θ + θ') / 2) * Real.sin ((θ - θ') / 2) := by
    rw [Real.sin_sub_sin]
    ring
  rw [hcos_eq, hsin_eq]
  have hdiff_pos : 0 < Real.sin ((θ - θ') / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_mem.2, Real.pi_pos])
  have havg_lt : (θ + θ') / 2 < π / 4 := by linarith [hθ_mem.2]
  have havg_pos : 0 < (θ + θ') / 2 := by linarith [hθ_mem.1]
  have hsc : Real.sin ((θ + θ') / 2) < Real.cos ((θ + θ') / 2) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
  nlinarith

/-- Non-vacuity witness for `counterexample_max_error_not_zero_basis`: `ω' 0 = 1 / 8` satisfies
`0 ≤ 1 / 8 < stdOmega 1 0`. -/
theorem counterexample_max_error_witness :
    0 ≤ (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) < stdOmega 1 0 ∧
    |prodAmplitude 1 (fun _ => (1 / 8 : ℝ) * π) (fun _ => false) -
        prodAmplitude 1 (stdAngle 1) (fun _ => false)| <
      |prodAmplitude 1 (stdAngle 1) (fun _ => true) -
        prodAmplitude 1 (fun _ => (1 / 8 : ℝ) * π) (fun _ => true)| := by
  have h0 : 0 ≤ (1 / 8 : ℝ) := by norm_num
  have hlt : (1 / 8 : ℝ) < stdOmega 1 0 := by
    unfold stdOmega
    rw [lt_div_iff₀ Real.pi_pos]
    have hcos_gt : Real.cos (stdAngle 1 0) < Real.cos (1 / 8 * π) := by
      have hc1 : Real.cos (stdAngle 1 0) = Real.sqrt (2 / 3) :=
        (cos_sin_stdAngle_last (le_refl 1)).1
      rw [hc1]
      have harg : (1 / 8 : ℝ) * π = π / 8 := by ring
      rw [harg]
      have hcos_sq : Real.cos (π / 8) ^ 2 = (1 + Real.sqrt 2 / 2) / 2 := by
        have h2 : 2 * (π / 8) = π / 4 := by ring
        have hd := Real.cos_two_mul (π / 8)
        rw [h2, Real.cos_pi_div_four] at hd
        linarith
      have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by
        have hsq : (1.4 : ℝ) ^ 2 < 2 := by norm_num
        calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) hsq
      have hsq_lt : (2 / 3 : ℝ) < Real.cos (π / 8) ^ 2 := by linarith
      have hcos_nn : 0 ≤ Real.cos (π / 8) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      calc Real.sqrt (2 / 3) < Real.sqrt (Real.cos (π / 8) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) hsq_lt
        _ = Real.cos (π / 8) := Real.sqrt_sq hcos_nn
    have hθ_mem := stdAngle_mem_Ioo 1 0
    have hpi8_mem : 0 ≤ (1 / 8 : ℝ) * π ∧ (1 / 8 : ℝ) * π ≤ π :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    by_contra hge
    push Not at hge
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ_mem.1) hpi8_mem.2 hge
    linarith
  exact ⟨h0, hlt, counterexample_max_error_not_zero_basis (fun _ => 1 / 8) h0 hlt⟩

/-! ### Exact Geometric Sum & Rigorous Eq. (B6) Precision Theorem -/

private theorem sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (pow_nonneg hx n), ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx]

/-- **Exact geometric sum identity in Appendix B Eq. (B6)**:
`∑_{i=0}^{n-1} 2^{-(i+1)/2} = (1 - 1 / √(2^n)) / (√2 - 1)`. -/
theorem sum_inv_sqrt_two_pow (n : ℕ) :
    (∑ i ∈ Finset.range n, (Real.sqrt 2)⁻¹ ^ (i + 1)) =
      (1 - 1 / Real.sqrt ((2 : ℝ) ^ n)) / (Real.sqrt 2 - 1) := by
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : Real.sqrt 2 - 1 ≠ 0 := by linarith
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow_sqrt : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k :=
      sqrt_pow_nonneg (by norm_num) k
    have hpow_succ : Real.sqrt ((2 : ℝ) ^ (k + 1)) = Real.sqrt 2 ^ (k + 1) :=
      sqrt_pow_nonneg (by norm_num) (k + 1)
    rw [hpow_sqrt, hpow_succ, inv_pow, pow_succ]
    have hpk_ne : Real.sqrt 2 ^ k ≠ 0 := by positivity
    field_simp [hden, hs2_ne, hpk_ne]
    ring

/-- **Rigorous Appendix B Eq. (B6) (no `≈` approximation)**:
for any `m ≥ 1` (`n = 2 ^ m`), any precision `k ≥ m + 3 + ⌈log₂ m⌉`, and any truncated angular
coefficients `ω'` with `|ω_r - ω'_r| ≤ 2^{-k}`, the total squared-amplitude error satisfies
`∑_{i=0}^{n-1} |c_i² - (c'_i)²| < 2^{5 + ⌈log₂ m⌉ - k}`. -/
theorem stdLCU_sq_amplitude_error_lt {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : m + 3 + Nat.clog 2 m ≤ k) (ω' : Fin m → ℝ)
    (hΔ : ∀ r : Fin m, |stdOmega m r - ω' r| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    (∑ b : Fin m → Bool,
      |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2|) <
      (2 : ℝ) ^ (5 + (Nat.clog 2 m : ℤ) - k) := by
  set δ : ℝ := (2 : ℝ) ^ (2 + (Nat.clog 2 m : ℤ) - k)
  have hδ_pos : 0 < δ := by positivity
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have ha_ge : (3 / 4 : ℝ) ≤ lcuNormConst (2 ^ m) := by
    rw [lcuNormConst_eq_one_sub]
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ m) := pow_le_pow_right₀ (by norm_num) h2m_ge2
    have hinv : ((2 : ℝ) ^ (2 ^ m))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hpow4
    linarith
  have hsqrt_a_inv : (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ ≤ Real.sqrt (4 / 3) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div]
    have h1 : 1 / lcuNormConst (2 ^ m) ≤ 1 / (3 / 4) :=
      one_div_le_one_div_of_le (by norm_num) ha_ge
    linarith
  have hsum_c : (∑ b : Fin m → Bool, prodAmplitude m (stdAngle m) b) < 3 := by
    have hbij : (∑ b : Fin m → Bool, prodAmplitude m (stdAngle m) b) =
        (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ *
          ∑ i ∈ Finset.range (2 ^ m), (Real.sqrt 2)⁻¹ ^ (i + 1) := by
      have h1 : (∑ b : Fin m → Bool, prodAmplitude m (stdAngle m) b) =
          ∑ i : Fin (2 ^ m),
            (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ * Real.sqrt (bitWeight i.val) := by
        refine Fintype.sum_equiv (bigEndianEquiv m) _ _ fun b => ?_
        exact prodAmplitude_stdAngle m b
      rw [h1, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (bitWeight i)) (2 ^ m)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bitWeight_eq, sqrt_pow_nonneg (by norm_num), Real.sqrt_inv]
    rw [hbij, sum_inv_sqrt_two_pow]
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgeom_lt : (1 - 1 / Real.sqrt ((2 : ℝ) ^ (2 ^ m))) / (Real.sqrt 2 - 1) <
        Real.sqrt 2 + 1 := by
      have h1_lt : 1 - 1 / Real.sqrt ((2 : ℝ) ^ (2 ^ m)) < 1 := by
        have hpos : 0 < 1 / Real.sqrt ((2 : ℝ) ^ (2 ^ m)) := by positivity
        linarith
      have hdiv_lt : (1 - 1 / Real.sqrt ((2 : ℝ) ^ (2 ^ m))) / (Real.sqrt 2 - 1) <
          1 / (Real.sqrt 2 - 1) := div_lt_div_of_pos_right h1_lt (by linarith)
      have hrat : 1 / (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
        rw [div_eq_iff (by linarith)]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      linarith
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      calc Real.sqrt 2 < Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hprod_lt3 : Real.sqrt (4 / 3) * (Real.sqrt 2 + 1) < 3 := by
      have hsq_lt : (Real.sqrt (4 / 3) * (Real.sqrt 2 + 1)) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hnn : 0 ≤ Real.sqrt (4 / 3) * (Real.sqrt 2 + 1) := by positivity
      by_contra hge
      push Not at hge
      have : (3 : ℝ) ^ 2 ≤ (Real.sqrt (4 / 3) * (Real.sqrt 2 + 1)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      linarith
    have ha_inv_pos : 0 < (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ := by
      have := lcuNormConst_pos (show 1 ≤ 2 ^ m by omega)
      positivity
    calc (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ *
            ((1 - 1 / Real.sqrt ((2 : ℝ) ^ (2 ^ m))) / (Real.sqrt 2 - 1))
        < (Real.sqrt (lcuNormConst (2 ^ m)))⁻¹ * (Real.sqrt 2 + 1) :=
          mul_lt_mul_of_pos_left hgeom_lt ha_inv_pos
      _ ≤ Real.sqrt (4 / 3) * (Real.sqrt 2 + 1) :=
          mul_le_mul_of_nonneg_right hsqrt_a_inv (by positivity)
      _ < 3 := hprod_lt3
  have hterm : ∀ b : Fin m → Bool,
      |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2| <
        (2 * prodAmplitude m (stdAngle m) b + δ) * δ := by
    intro b
    have hunif := uniform_basis_amplitude_error_lt hm k ω' hΔ b
    have hdiff_lt : |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| < δ :=
      lt_of_lt_of_le hunif.2.1 hunif.2.2
    have hc_nn : 0 ≤ prodAmplitude m (stdAngle m) b := by
      rw [prodAmplitude_stdAngle]
      positivity
    have hsum_le : |prodAmplitude m (fun r => ω' r * π) b + prodAmplitude m (stdAngle m) b| ≤
        2 * prodAmplitude m (stdAngle m) b + δ := by
      have htri : prodAmplitude m (fun r => ω' r * π) b + prodAmplitude m (stdAngle m) b =
          2 * prodAmplitude m (stdAngle m) b +
            (prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b) := by ring
      rw [htri]
      calc |2 * prodAmplitude m (stdAngle m) b +
              (prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b)|
          ≤ |2 * prodAmplitude m (stdAngle m) b| +
              |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| :=
            abs_add_le _ _
        _ = 2 * prodAmplitude m (stdAngle m) b +
              |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| := by
            rw [abs_of_nonneg (by linarith)]
        _ ≤ 2 * prodAmplitude m (stdAngle m) b + δ := by linarith
    have hfactor : prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2 =
        (prodAmplitude m (fun r => ω' r * π) b + prodAmplitude m (stdAngle m) b) *
          (prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b) := by ring
    rw [hfactor, abs_mul]
    calc |prodAmplitude m (fun r => ω' r * π) b + prodAmplitude m (stdAngle m) b| *
            |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b|
        ≤ (2 * prodAmplitude m (stdAngle m) b + δ) *
            |prodAmplitude m (fun r => ω' r * π) b - prodAmplitude m (stdAngle m) b| :=
          mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      _ < (2 * prodAmplitude m (stdAngle m) b + δ) * δ :=
          mul_lt_mul_of_pos_left hdiff_lt (by linarith)
  have hsum_lt : (∑ b : Fin m → Bool,
      |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2|) <
      2 * (∑ b : Fin m → Bool, prodAmplitude m (stdAngle m) b) * δ + (2 : ℝ) ^ m * δ ^ 2 := by
    have hnonempty : (Finset.univ : Finset (Fin m → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hnonempty fun b _ => hterm b
    have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
      simp [Finset.card_univ]
    calc ∑ b : Fin m → Bool,
            |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2|
        < ∑ b : Fin m → Bool, (2 * prodAmplitude m (stdAngle m) b + δ) * δ := hlt
      _ = ∑ b : Fin m → Bool, (2 * prodAmplitude m (stdAngle m) b * δ + δ ^ 2) := by
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = 2 * (∑ b : Fin m → Bool, prodAmplitude m (stdAngle m) b) * δ + (2 : ℝ) ^ m * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, hcard]
  have hquad : (2 : ℝ) ^ m * δ ≤ 1 / 2 := by
    have hexp : (m : ℤ) + (2 + (Nat.clog 2 m : ℤ) - k) ≤ -1 := by omega
    calc (2 : ℝ) ^ m * δ
        = (2 : ℝ) ^ ((m : ℤ) + (2 + (Nat.clog 2 m : ℤ) - k)) := by
          rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  have h8δ : 8 * δ = (2 : ℝ) ^ (5 + (Nat.clog 2 m : ℤ) - k) := by
    have he : (5 + (Nat.clog 2 m : ℤ) - k) = 3 + (2 + (Nat.clog 2 m : ℤ) - k) := by ring
    rw [he, zpow_add₀ (by norm_num)]
    dsimp only [δ]
    norm_num
  rw [← h8δ]
  have hq2 : (2 : ℝ) ^ m * δ ^ 2 ≤ (1 / 2) * δ := by
    have : (2 : ℝ) ^ m * δ ^ 2 = ((2 : ℝ) ^ m * δ) * δ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hquad (le_of_lt hδ_pos)
  nlinarith

/-- **Headline Precision Theorem (Appendix B, line 266)**:
for `n = 2 ^ m` (`m ≥ 1`), if each `R_y` rotation angle coefficient `ω_r` is truncated to
`k ≥ n + 5 + ⌈log₂ m⌉` bits (`|ω_r - ω'_r| ≤ 2^{-k}`), then for every `n`-bit input `d`,
the Flag-`1` amplitude produced by the actual truncated Standard-LCU circuit
`stdTransduceCircuitWith (2 ^ m) m (le_refl _) (fun r => ω' r * π)` approximates the ideal
amplitude `x / a` (and `a` times it approximates `x`) to strictly better than `n`-bit precision
(`< 2^{-n}`). -/
theorem stdLCU_precision_theorem {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : 2 ^ m + 5 + Nat.clog 2 m ≤ k) (ω' : Fin m → ℝ)
    (hΔ : ∀ r : Fin m, |stdOmega m r - ω' r| ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (d : Fin (2 ^ m) → Bool) :
    let actualAmp :=
      (Circuit.eval (stdTransduceCircuitWith (2 ^ m) m (le_refl _) (fun r => ω' r * π))
        (ket ((stdRegEquiv (2 ^ m) m).symm (d, fun _ => false, false)))).ofLp
        ((stdRegEquiv (2 ^ m) m).symm (d, fun _ => false, true))
    ‖actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)‖ <
      (2 : ℝ) ^ (-(2 ^ m : ℤ)) ∧
    ‖((lcuNormConst (2 ^ m) : ℝ) : ℂ) * actualAmp - (binaryValue d : ℂ)‖ <
      (2 : ℝ) ^ (-(2 ^ m : ℤ)) := by
  intro actualAmp
  have hm_lt_pow : m < 2 ^ m := Nat.lt_two_pow_self
  have hk_sq : m + 3 + Nat.clog 2 m ≤ k := by omega
  have hact_eq : actualAmp =
      ((∑ i : Fin (2 ^ m),
        if d i then prodAmplitude m (fun r => ω' r * π) ((bigEndianEquiv m).symm i) ^ 2
        else 0 : ℝ) : ℂ) := by
    dsimp only [actualAmp]
    rw [eval_stdTransduceCircuitWith_flag_apply]
    simp
  have hideal_eq : binaryValue d / lcuNormConst (2 ^ m) =
      ∑ i : Fin (2 ^ m),
        if d i then prodAmplitude m (stdAngle m) ((bigEndianEquiv m).symm i) ^ 2 else 0 := by
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
    rw [binaryValue_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [prodAmplitude_stdAngle, Equiv.apply_symm_apply, mul_pow, inv_pow,
        Real.sq_sqrt (le_of_lt ha_pos), Real.sq_sqrt (le_of_lt (bitWeight_pos _)),
        inv_mul_eq_div]
    · simp
  have herr_lt : ‖actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)‖ <
      (2 : ℝ) ^ (-(2 ^ m : ℤ)) := by
    rw [hact_eq, hideal_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← Finset.sum_sub_distrib]
    have hle_sum : |∑ i : Fin (2 ^ m),
        ((if d i then prodAmplitude m (fun r => ω' r * π) ((bigEndianEquiv m).symm i) ^ 2 else 0) -
         (if d i then prodAmplitude m (stdAngle m) ((bigEndianEquiv m).symm i) ^ 2 else 0))| ≤
        ∑ b : Fin m → Bool,
          |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hbij : (∑ b : Fin m → Bool,
          |prodAmplitude m (fun r => ω' r * π) b ^ 2 - prodAmplitude m (stdAngle m) b ^ 2|) =
          ∑ i : Fin (2 ^ m),
            |prodAmplitude m (fun r => ω' r * π) ((bigEndianEquiv m).symm i) ^ 2 -
             prodAmplitude m (stdAngle m) ((bigEndianEquiv m).symm i) ^ 2| := by
        refine Fintype.sum_equiv (bigEndianEquiv m) _ _ fun b => ?_
        simp
      rw [hbij]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_refl _
      · simp [abs_nonneg]
    have hlt_b6 := stdLCU_sq_amplitude_error_lt hm hk_sq ω' hΔ
    have hexp : 5 + (Nat.clog 2 m : ℤ) - (k : ℤ) ≤ -(2 ^ m : ℤ) := by
      have hcast : ((2 ^ m : ℕ) : ℤ) = (2 ^ m : ℤ) := by push_cast; rfl
      omega
    have hpow_le : (2 : ℝ) ^ (5 + (Nat.clog 2 m : ℤ) - k) ≤ (2 : ℝ) ^ (-(2 ^ m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    exact lt_of_le_of_lt hle_sum (lt_of_lt_of_le hlt_b6 hpow_le)
  refine ⟨herr_lt, ?_⟩
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have ha_pos : 0 < lcuNormConst (2 ^ m) := lcuNormConst_pos h2m_pos
  have ha_lt1 : lcuNormConst (2 ^ m) < 1 := lcuNormConst_lt_one (2 ^ m)
  have hfac : ((lcuNormConst (2 ^ m) : ℝ) : ℂ) * actualAmp - (binaryValue d : ℂ) =
      ((lcuNormConst (2 ^ m) : ℝ) : ℂ) *
        (actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)) := by
    rw [mul_sub, ← Complex.ofReal_mul, mul_div_cancel₀ _ (ne_of_gt ha_pos)]
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
  calc lcuNormConst (2 ^ m) * ‖actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)‖
      ≤ 1 * ‖actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt ha_lt1) (norm_nonneg _)
    _ = ‖actualAmp - ((binaryValue d / lcuNormConst (2 ^ m) : ℝ) : ℂ)‖ := one_mul _
    _ < (2 : ℝ) ^ (-(2 ^ m : ℤ)) := herr_lt

end Papers.arxiv_2105_06230
