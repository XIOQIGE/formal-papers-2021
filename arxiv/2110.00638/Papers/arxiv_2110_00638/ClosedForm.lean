module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.Combinatorics
public import Mathlib.Topology.Filter

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Expression and Remark 2.1 Parity Formulas for Generalized Dirichlet Integrals

This module defines the closed-form expression `dirichletClosedForm` in Eqs. `(3)` and `(4)` of
Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered distributions*,
`arXiv:2110.00638`, and establishes all structural properties from Section 1 and Remark 2.1:

1. **Definition & specialization lemmas**: `dirichletClosedForm`, `dirichletClosedForm_one_of_odd`,
   `dirichletClosedForm_one_of_even`, `dirichletClosedForm_of_two_le`.
2. **Remark 2.1 unified summation formula** (`dirichletClosedForm_eq_unified_sum`) and limiting
   justification $\lim_{x \to 0^+} x^{m-1}\ln(ix) = 0$ for $m \ge 2$ and $|\ln(ix)| \to \infty$
   for $m = 1$ (`tendsto_pow_mul_log_I_mul_zero`, `tendsto_norm_log_I_mul_atTop`).
3. **Remark 2.1 parity formulas** (`dirichletClosedForm_eq_even_parity`,
   `dirichletClosedForm_eq_odd_parity`) and reality (`dirichletClosedForm_im_eq_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Finset BigOperators Filter Topology

/-! ### 1. Closed-Form Expression -/

/-- Closed-form expression for the generalized Dirichlet integral $I(m, n)$
(`arXiv:2110.00638`, Eqs. `(3)` and `(4)`):
- For $m = 1$ and $n$ odd:
  $$-\frac{1}{(2i)^n} \sum_{l=0}^{n} (-1)^l \binom{n}{l} \ln[i(2l - n)].$$
- For $m \ge 2$:
  $$\frac{i^{m - n + 1}}{2^n (m - 1)!} \sideset{}{'}\sum_{l=0}^{n}
    (-1)^l \binom{n}{l} (n - 2l)^{m-1} \ln[i(2l - n)],$$
  where the prime omits $2l = n$.
- Otherwise $0$. -/
@[expose] noncomputable def dirichletClosedForm (m n : ℕ) : ℂ :=
  if m = 1 then
    if Odd n then
      (-1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
    else 0
  else if 2 ≤ m then
    (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
      ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
  else 0

/-- Unapplied definitional equation for `dirichletClosedForm`. -/
theorem dirichletClosedForm_def :
    dirichletClosedForm = fun (m n : ℕ) ↦
      if m = 1 then
        if Odd n then
          (-1 / (2 * Complex.I) ^ n) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
        else 0
      else if 2 ≤ m then
        (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
      else 0 := rfl

@[simp]
theorem dirichletClosedForm_zero (n : ℕ) : dirichletClosedForm 0 n = 0 := by
  simp [dirichletClosedForm]

@[simp]
theorem dirichletClosedForm_one_of_odd {n : ℕ} (hn : Odd n) :
    dirichletClosedForm 1 n =
      (-1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  simp [dirichletClosedForm, hn]

@[simp]
theorem dirichletClosedForm_one_of_even {n : ℕ} (hn : Even n) :
    dirichletClosedForm 1 n = 0 := by
  have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  simp [dirichletClosedForm, hnot]

@[simp]
theorem dirichletClosedForm_of_two_le {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    dirichletClosedForm m n =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  have hm1 : m ≠ 1 := by omega
  simp [dirichletClosedForm, hm1, hm]

/-! ### 2. Remark 2.1 Unified Formula and $x \to 0$ Limits -/

/-- Remark 2.1 unified summation formula for $m \ge 2$ (`arXiv:2110.00638`, lines 273–280):
under the convention $0^{m-1} \ln(i \cdot 0) = 0$ (automatic in Lean because $0^{m-1} = 0$ for
$m \ge 2$), the filtered sum equals the full sum over $0 \le l \le n$. -/
theorem dirichletClosedForm_eq_unified_sum {m n : ℕ} (hm : 2 ≤ m) :
    dirichletClosedForm m n =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  rw [dirichletClosedForm_of_two_le hm]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_
  have heq : 2 * l = n := by
    simp only [Finset.mem_filter, hl, true_and, not_not] at hnot
    exact hnot
  have hsub : (n : ℂ) - 2 * (l : ℂ) = 0 := by
    have : (n : ℂ) = 2 * (l : ℂ) := by exact_mod_cast heq.symm
    rw [this, sub_self]
  have hm1 : m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hm
  rw [hsub, zero_pow hm1]
  ring

/-- Remark 2.1 unified summation formula for $m = 1$ and odd $n$ (`arXiv:2110.00638`, line 279):
since $2l \ne n$ for all $l$ when $n$ is odd, the unified formula holds directly in $\mathbb{C}$
without encountering the $0^0 \ln(i \cdot 0)$ singularity. -/
theorem dirichletClosedForm_one_eq_unified_sum {n : ℕ} (hn : Odd n) :
    dirichletClosedForm 1 n =
      (Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((1 - 1).factorial : ℂ))) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (1 - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) := by
  rw [dirichletClosedForm_one_of_odd hn]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
  have hpref :
      (-1 / (2 * Complex.I) ^ n) =
        Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) / (2 : ℂ) ^ n := by
    have hpow2I : (2 * Complex.I) ^ n = (2 : ℂ) ^ n * Complex.I ^ n := mul_pow 2 Complex.I n
    have hI2 : Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) = -((Complex.I ^ n)⁻¹) := by
      have hexp : ((1 : ℤ) - (n : ℤ) + 1) = (2 : ℤ) + (-(n : ℤ)) := by ring
      rw [hexp, zpow_add₀ Complex.I_ne_zero, zpow_two, Complex.I_mul_I, zpow_neg, zpow_natCast]
      ring
    rw [hpow2I, hI2]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hIn : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
    field_simp [h2, hIn]
  rw [hpref]

private lemma tendsto_self_mul_log_abs_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hpos : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp :
        Tendsto (fun x : ℝ ↦ Real.log (x⁻¹) ^ 1 / (1 * x⁻¹ + 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      hlim.comp tendsto_inv_nhdsGT_zero
    have hneg :
        Tendsto (fun x : ℝ ↦ -(Real.log (x⁻¹) ^ 1 / (1 * x⁻¹ + 0))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hcomp.neg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hxne : x ≠ 0 := hx.ne'
    rw [pow_one, Real.log_inv, one_mul, add_zero, div_eq_mul_inv, inv_inv]
    ring
  rw [← nhdsLT_sup_nhdsGT, Filter.tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hneg_map : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
        exact neg_pos.mpr hx
    have hcomp := (hpos.comp hneg_map).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp only [Function.comp_apply, abs_of_neg hx]
    ring
  · refine hpos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [abs_of_pos hx]

/-- Remark 2.1 justification limit for $m \ge 2$ (`arXiv:2110.00638`, line 284):
$$\lim_{x \to 0} x^{m-1} \ln(ix) = 0 \quad (m = 2, 3, \dots).$$ -/
theorem tendsto_pow_mul_log_I_mul_zero {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (m - 1) * Complex.log (Complex.I * (x : ℂ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hreal :
      Tendsto (fun x : ℝ ↦ x ^ (m - 1) * Real.log |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hpow_rem :
        Tendsto (fun x : ℝ ↦ x ^ (m - 2)) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (m - 2))) :=
      ((continuous_pow (m - 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hmul :
        Tendsto (fun x : ℝ ↦ (x * Real.log |x|) * x ^ (m - 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 (0 * (0 : ℝ) ^ (m - 2))) :=
      tendsto_self_mul_log_abs_nhdsNE_zero.mul hpow_rem
    rw [zero_mul] at hmul
    refine hmul.congr fun x ↦ ?_
    have hm_eq : m - 1 = (m - 2) + 1 := by omega
    rw [hm_eq, pow_succ']
    ring
  have hpow0 :
      Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (m - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ (m - 1)) :=
      Complex.continuous_ofReal.pow (m - 1)
    have hm1 : m - 1 ≠ 0 := by omega
    simpa [zero_pow hm1] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpart1 :
      Tendsto (fun x : ℝ ↦ ((x ^ (m - 1) * Real.log |x| : ℝ) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ fun x : ℝ ↦ x ^ (m - 1) * Real.log |x|)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.ofReal 0))
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hpart2 :
      Tendsto
        (fun x : ℝ ↦
          (x : ℂ) ^ (m - 1) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign x : ℂ)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hbound :
        Tendsto (fun x : ℝ ↦ ‖(x : ℂ) ^ (m - 1)‖ * (Real.pi / 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_norm.comp hpow0).mul_const (Real.pi / 2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.pi / 2), Complex.norm_real,
      Real.norm_eq_abs]
    have hsign : |Real.sign x| ≤ 1 := by
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · simp [Real.sign_of_neg hneg]
      · exact (hx rfl).elim
      · simp [Real.sign_of_pos hpos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hsign) (norm_nonneg _)
  have hsum :
      Tendsto
        (fun x : ℝ ↦
          ((x ^ (m - 1) * Real.log |x| : ℝ) : ℂ) +
            (x : ℂ) ^ (m - 1) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign x : ℂ)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 + 0)) := hpart1.add hpart2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [complex_log_I_mul_real hx]
  push_cast
  ring

/-- Right-hand specialization of `tendsto_pow_mul_log_I_mul_zero` along `𝓝[>] 0`. -/
theorem tendsto_pow_mul_log_I_mul_zero_nhdsGT {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (m - 1) * Complex.log (Complex.I * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_pow_mul_log_I_mul_zero hm).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Remark 2.1 justification limit for $m = 1$ (`arXiv:2110.00638`, line 285):
$\|\ln(ix)\| \to +\infty$ as $x \to 0$. -/
theorem tendsto_norm_log_I_mul_atTop :
    Tendsto (fun x : ℝ ↦ ‖Complex.log (Complex.I * (x : ℂ))‖) (𝓝[≠] (0 : ℝ)) atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ abs (Real.log |x|)) (𝓝[≠] (0 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero)
  refine tendsto_atTop_mono' (𝓝[≠] (0 : ℝ)) ?_ hlog
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [complex_log_I_mul_real hx]
  have hre :
      ((Real.log |x| : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign x : ℂ)).re =
        Real.log |x| := by
    simp
  calc
    abs (Real.log |x|) =
        |((Real.log |x| : ℂ) +
          Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign x : ℂ)).re| := by
      rw [hre]
    _ ≤ ‖(Real.log |x| : ℂ) +
          Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Real.sign x : ℂ)‖ :=
      Complex.abs_re_le_norm _

/-- Real part of $\ln(ix)$ tends to $-\infty$ as $x \to 0$ (`arXiv:2110.00638`, Remark 2.1,
line 274). -/
theorem tendsto_re_log_I_mul_atBot :
    Tendsto (fun x : ℝ ↦ (Complex.log (Complex.I * (x : ℂ))).re) (𝓝[≠] (0 : ℝ)) atBot := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log |x|) (𝓝[≠] (0 : ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [complex_log_I_mul_real hx]
  simp

/-! ### 3. Remark 2.1 Parity Formulas and Reality -/

private lemma sum_reflect_neg_one_pow_choose_mul_sub_pow_mul_log_abs {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (heven : Even (n - m)) :
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
        (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) = 0 := by
  set S := (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n)
  set f : ℕ → ℂ := fun l ↦
    (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
      (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)
  have hsymm : ∀ l ∈ S, f (n - l) = -f l := by
    intro l hl
    have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    dsimp only [f]
    rw [Nat.choose_symm hle, Nat.cast_sub hle]
    have hsub_cast : (n : ℂ) - 2 * ((n : ℂ) - (l : ℂ)) = -((n : ℂ) - 2 * (l : ℂ)) := by ring
    have habs :
        |2 * (((n - l : ℕ) : ℝ)) - (n : ℝ)| = |2 * (l : ℝ) - (n : ℝ)| := by
      rw [Nat.cast_sub hle, ← abs_neg]
      congr 1
      ring
    rw [hsub_cast, habs]
    have hpow_sign :
        (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ l) := by
      obtain ⟨k, hk⟩ := heven
      have hnl_eq : n - l + (m - 1) + l = 2 * (k + m) - 1 := by omega
      have h1 :
          (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ l =
            (-1 : ℂ) ^ (n - l + (m - 1) + l) := by
        rw [← pow_add, ← pow_add]
      have h2 : (-1 : ℂ) ^ (2 * (k + m) - 1) = -1 := by
        have hpos : 1 ≤ 2 * (k + m) := by omega
        have hsplit : 2 * (k + m) = (2 * (k + m) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        have hev : (-1 : ℂ) ^ (2 * (k + m)) = 1 := by
          rw [pow_mul]
          norm_num
        rw [hsplit, pow_succ] at hev
        linear_combination -hev
      rw [hnl_eq, h2] at h1
      have hll : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1)
          = ((-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ l) * (-1 : ℂ) ^ l := by
              rw [mul_assoc, hll, mul_one]
        _ = (-1) * (-1 : ℂ) ^ l := by rw [h1]
        _ = -((-1 : ℂ) ^ l) := by ring
    calc
      (-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) *
          (-((n : ℂ) - 2 * (l : ℂ))) ^ (m - 1) *
          (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)
        = (-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) *
            ((-1 : ℂ) ^ (m - 1) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1)) *
            (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) := by
            rw [neg_eq_neg_one_mul ((n : ℂ) - 2 * (l : ℂ)), mul_pow]
      _ = ((-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1)) * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) := by ring
      _ = -((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)) := by
            rw [hpow_sign]
            ring
  have hbij : ∑ l ∈ S, f (n - l) = ∑ l ∈ S, f l := by
    refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro l hl
      simp only [S, Finset.mem_filter, Finset.mem_range] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
      omega
    · intro l hl
      refine ⟨n - l, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hl ⊢
        omega
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hl
        omega
  have hsum_neg : ∑ l ∈ S, f l = -(∑ l ∈ S, f l) := by
    calc
      ∑ l ∈ S, f l = ∑ l ∈ S, f (n - l) := hbij.symm
      _ = ∑ l ∈ S, -f l := Finset.sum_congr rfl hsymm
      _ = -(∑ l ∈ S, f l) := Finset.sum_neg_distrib (f := f)
  linear_combination (1 / 2 : ℂ) * hsum_neg

private lemma sum_reflect_neg_one_pow_choose_mul_sub_pow_mul_sign {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hodd : Odd (n - m)) :
    ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
        (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) = 0 := by
  set S := (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n)
  set f : ℕ → ℂ := fun l ↦
    (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
      (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ)
  have hsymm : ∀ l ∈ S, f (n - l) = -f l := by
    intro l hl
    have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    dsimp only [f]
    rw [Nat.choose_symm hle, Nat.cast_sub hle]
    have hsub_cast : (n : ℂ) - 2 * ((n : ℂ) - (l : ℂ)) = -((n : ℂ) - 2 * (l : ℂ)) := by ring
    have hsign_neg :
        Real.sign (2 * (((n - l : ℕ) : ℝ)) - (n : ℝ)) = -Real.sign (2 * (l : ℝ) - (n : ℝ)) := by
      have harg : 2 * (((n - l : ℕ) : ℝ)) - (n : ℝ) = -(2 * (l : ℝ) - (n : ℝ)) := by
        rw [Nat.cast_sub hle]
        ring
      rw [harg]
      rcases lt_trichotomy (2 * (l : ℝ) - (n : ℝ)) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, Real.sign_of_pos (neg_pos.mpr hlt), neg_neg]
      · simp [heq]
      · rw [Real.sign_of_pos hgt, Real.sign_of_neg (neg_lt_zero.mpr hgt)]
    rw [hsub_cast, hsign_neg]
    push_cast
    have hpow_sign :
        (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) = (-1 : ℂ) ^ l := by
      obtain ⟨k, hk⟩ := hodd
      have hnl_eq : n - l + (m - 1) + l = 2 * (k + m) := by omega
      have h1 :
          (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ l =
            (-1 : ℂ) ^ (n - l + (m - 1) + l) := by
        rw [← pow_add, ← pow_add]
      have h2 : (-1 : ℂ) ^ (2 * (k + m)) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hnl_eq, h2] at h1
      have hll : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1)
          = ((-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ l) * (-1 : ℂ) ^ l := by
              rw [mul_assoc, hll, mul_one]
        _ = 1 * (-1 : ℂ) ^ l := by rw [h1]
        _ = (-1 : ℂ) ^ l := one_mul _
    calc
      (-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) *
          (-((n : ℂ) - 2 * (l : ℂ))) ^ (m - 1) *
          -(Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ)
        = (-1 : ℂ) ^ (n - l) * (Nat.choose n l : ℂ) *
            ((-1 : ℂ) ^ (m - 1) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1)) *
            -(Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
            rw [neg_eq_neg_one_mul ((n : ℂ) - 2 * (l : ℂ)), mul_pow]
      _ = -(((-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1)) * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ)) := by ring
      _ = -((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ)) := by rw [hpow_sign]
  have hbij : ∑ l ∈ S, f (n - l) = ∑ l ∈ S, f l := by
    refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro l hl
      simp only [S, Finset.mem_filter, Finset.mem_range] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hl₁ hl₂
      omega
    · intro l hl
      refine ⟨n - l, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hl ⊢
        omega
      · simp only [S, Finset.mem_filter, Finset.mem_range] at hl
        omega
  have hsum_neg : ∑ l ∈ S, f l = -(∑ l ∈ S, f l) := by
    calc
      ∑ l ∈ S, f l = ∑ l ∈ S, f (n - l) := hbij.symm
      _ = ∑ l ∈ S, -f l := Finset.sum_congr rfl hsymm
      _ = -(∑ l ∈ S, f l) := Finset.sum_neg_distrib (f := f)
  linear_combination (1 / 2 : ℂ) * hsum_neg

private lemma I_zpow_even_parity {m n : ℕ} (hmn : m ≤ n) (heven : Even (n - m)) :
    Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) = ((-1 : ℝ) ^ ((n - m) / 2 + 1) : ℂ) := by
  obtain ⟨k, hk⟩ := heven
  have hdiv : (n - m) / 2 = k := by omega
  have hexp : (m : ℤ) - (n : ℤ) + 2 = 2 * (1 - (k : ℤ)) := by omega
  rw [hdiv, hexp, zpow_mul, zpow_two, Complex.I_mul_I]
  have hpow : (-1 : ℂ) ^ (1 - (k : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
    have hk_eq : (1 - (k : ℤ)) + ((k : ℤ) + 1) = 2 * 1 := by ring
    have hprod : (-1 : ℂ) ^ (1 - (k : ℤ)) * (-1 : ℂ) ^ ((k : ℤ) + 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hk_eq, zpow_mul]
      norm_num
    have hnat : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ (k + 1) := by
      norm_cast
    rw [hnat] at hprod
    have hsq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℂ) ^ (1 - (k : ℤ))
        = ((-1 : ℂ) ^ (1 - (k : ℤ)) * (-1 : ℂ) ^ (k + 1)) * (-1 : ℂ) ^ (k + 1) := by
            rw [mul_assoc, hsq, mul_one]
      _ = 1 * (-1 : ℂ) ^ (k + 1) := by rw [hprod]
      _ = (-1 : ℂ) ^ (k + 1) := one_mul _
  rw [hpow]
  push_cast
  rfl

private lemma I_zpow_odd_parity {m n : ℕ} (hmn : m ≤ n) (hodd : Odd (n - m)) :
    Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) = ((-1 : ℝ) ^ ((n - m) / 2) : ℂ) := by
  obtain ⟨k, hk⟩ := hodd
  have hdiv : (n - m) / 2 = k := by omega
  have hexp : (m : ℤ) - (n : ℤ) + 1 = 2 * (-(k : ℤ)) := by omega
  rw [hdiv, hexp, zpow_mul, zpow_two, Complex.I_mul_I]
  have hpow : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, zpow_natCast]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      ((-1 : ℂ) ^ k)⁻¹ = ((-1 : ℂ) ^ k)⁻¹ * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
        rw [hsq, mul_one]
      _ = (((-1 : ℂ) ^ k)⁻¹ * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by rw [mul_assoc]
      _ = 1 * (-1 : ℂ) ^ k := by rw [inv_mul_cancel₀ (pow_ne_zero k (by norm_num))]
      _ = (-1 : ℂ) ^ k := one_mul _
  rw [hpow]
  push_cast
  rfl

/-- Remark 2.1 parity formula for $n \ge m \ge 2$ when $n - m$ is even (`arXiv:2110.00638`,
line 263):
$$I(m, n) = \frac{i^{m - n + 2}}{2^n (m - 1)!} \frac{\pi}{2} \sideset{}{'}\sum_{l=0}^{n}
  (-1)^l \binom{n}{l} (n - 2l)^{m-1} \mathrm{sign}(2l - n).$$ -/
theorem dirichletClosedForm_eq_even_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (heven : Even (n - m)) :
    dirichletClosedForm m n =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ((Real.pi / 2 : ℝ) : ℂ) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
  rw [dirichletClosedForm_of_two_le hm]
  set S := (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n)
  have hsplit :
      ∑ l ∈ S,
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) =
      (∑ l ∈ S,
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
          (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)) +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ∑ l ∈ S,
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : 2 * l ≠ n := (Finset.mem_filter.mp hl).2
    rw [complex_log_I_mul_two_mul_sub hne]
    ring
  rw [hsplit, sum_reflect_neg_one_pow_choose_mul_sub_pow_mul_log_abs hm hmn heven, zero_add]
  have hIpow :
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I =
        Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) := by
    have hexp : (m : ℤ) - (n : ℤ) + 2 = ((m : ℤ) - (n : ℤ) + 1) + 1 := by ring
    calc
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I
        = Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I ^ (1 : ℤ) := by rw [zpow_one]
      _ = Complex.I ^ (((m : ℤ) - (n : ℤ) + 1) + 1) :=
          (zpow_add₀ Complex.I_ne_zero _ _).symm
      _ = Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) := by rw [← hexp]
  calc
    (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ∑ l ∈ S,
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ))
      = ((Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I) /
            ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
          ((Real.pi / 2 : ℝ) : ℂ) *
          ∑ l ∈ S,
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by ring
    _ = (Complex.I ^ ((m : ℤ) - (n : ℤ) + 2) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
          ((Real.pi / 2 : ℝ) : ℂ) *
          ∑ l ∈ S,
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by rw [hIpow]

/-- Real-valued version of `dirichletClosedForm_eq_even_parity` for $n \ge m \ge 2$ and
$n - m$ even. -/
theorem dirichletClosedForm_eq_ofReal_even_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (heven : Even (n - m)) :
    dirichletClosedForm m n =
      ((((-1 : ℝ) ^ ((n - m) / 2 + 1) / ((2 : ℝ) ^ n * ((m - 1).factorial : ℝ))) *
          (Real.pi / 2) *
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
            (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) * ((n : ℝ) - 2 * (l : ℝ)) ^ (m - 1) *
              Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_even_parity hm hmn heven, I_zpow_even_parity hmn heven]
  push_cast
  rfl

/-- Remark 2.1 parity formula for $n \ge m \ge 2$ when $n - m$ is odd (`arXiv:2110.00638`,
line 265):
$$I(m, n) = \frac{i^{m - n + 1}}{2^n (m - 1)!} \sideset{}{'}\sum_{l=0}^{n}
  (-1)^l \binom{n}{l} (n - 2l)^{m-1} \ln|2l - n|.$$ -/
theorem dirichletClosedForm_eq_odd_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n - m)) :
    dirichletClosedForm m n =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) := by
  rw [dirichletClosedForm_of_two_le hm]
  set S := (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n)
  have hsplit :
      ∑ l ∈ S,
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) =
      (∑ l ∈ S,
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
          (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)) +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ∑ l ∈ S,
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : 2 * l ≠ n := (Finset.mem_filter.mp hl).2
    rw [complex_log_I_mul_two_mul_sub hne]
    ring
  rw [hsplit, sum_reflect_neg_one_pow_choose_mul_sub_pow_mul_sign hm hmn hodd, mul_zero, add_zero]

/-- Real-valued version of `dirichletClosedForm_eq_odd_parity` for $n \ge m \ge 2$ and
$n - m$ odd. -/
theorem dirichletClosedForm_eq_ofReal_odd_parity {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n - m)) :
    dirichletClosedForm m n =
      ((((-1 : ℝ) ^ ((n - m) / 2) / ((2 : ℝ) ^ n * ((m - 1).factorial : ℝ))) *
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
            (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) * ((n : ℝ) - 2 * (l : ℝ)) ^ (m - 1) *
              Real.log |2 * (l : ℝ) - (n : ℝ)| : ℝ) : ℂ) := by
  rw [dirichletClosedForm_eq_odd_parity hm hmn hodd, I_zpow_odd_parity hmn hodd]
  push_cast
  rfl

private lemma sum_reflect_neg_one_pow_choose_mul_log_abs_of_odd {n : ℕ} (hn : Odd n) :
    ∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ) = 0 := by
  set f : ℕ → ℂ := fun l ↦
    (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)
  have hsymm : ∀ l ∈ Finset.range (n + 1), f (n - l) = -f l := by
    intro l hl
    have hle : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp only [f]
    rw [Nat.choose_symm hle]
    have habs :
        |2 * (((n - l : ℕ) : ℝ)) - (n : ℝ)| = |2 * (l : ℝ) - (n : ℝ)| := by
      rw [Nat.cast_sub hle, ← abs_neg]
      congr 1
      ring
    rw [habs]
    obtain ⟨k, hk⟩ := hn
    have hpow : (-1 : ℂ) ^ (n - l) = -((-1 : ℂ) ^ l) := by
      have hnl_eq : n - l + l = 2 * k + 1 := by omega
      have h1 : (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ l = (-1 : ℂ) ^ (n - l + l) := by rw [← pow_add]
      have h2 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hnl_eq, h2] at h1
      have hll : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℂ) ^ (n - l)
          = ((-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ l) * (-1 : ℂ) ^ l := by rw [mul_assoc, hll, mul_one]
        _ = (-1) * (-1 : ℂ) ^ l := by rw [h1]
        _ = -((-1 : ℂ) ^ l) := by ring
    rw [hpow]
    ring
  have hbij : ∑ l ∈ Finset.range (n + 1), f (n - l) = ∑ l ∈ Finset.range (n + 1), f l := by
    refine Finset.sum_bij (fun l _ ↦ n - l) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro l hl
      simp only [Finset.mem_range] at hl ⊢
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_range] at hl₁ hl₂
      omega
    · intro l hl
      refine ⟨n - l, ?_, ?_⟩
      · simp only [Finset.mem_range] at hl ⊢
        omega
      · simp only [Finset.mem_range] at hl
        omega
  have hsum_neg : ∑ l ∈ Finset.range (n + 1), f l = -(∑ l ∈ Finset.range (n + 1), f l) := by
    calc
      ∑ l ∈ Finset.range (n + 1), f l = ∑ l ∈ Finset.range (n + 1), f (n - l) := hbij.symm
      _ = ∑ l ∈ Finset.range (n + 1), -f l := Finset.sum_congr rfl hsymm
      _ = -(∑ l ∈ Finset.range (n + 1), f l) := Finset.sum_neg_distrib (f := f)
  linear_combination (1 / 2 : ℂ) * hsum_neg

/-- Real-valued closed-form expression for `dirichletClosedForm 1 n` when $n$ is odd. -/
theorem dirichletClosedForm_one_eq_ofReal_of_odd {n : ℕ} (hn : Odd n) :
    dirichletClosedForm 1 n =
      ((((-1 : ℝ) ^ (n / 2 + 1) / (2 : ℝ) ^ n) * (Real.pi / 2) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) * Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℝ) : ℂ) := by
  rw [dirichletClosedForm_one_of_odd hn]
  have hsplit :
      ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))) =
      (∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (Real.log |2 * (l : ℝ) - (n : ℝ)| : ℂ)) +
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hne : 2 * l ≠ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    rw [complex_log_I_mul_two_mul_sub hne]
    ring
  rw [hsplit, sum_reflect_neg_one_pow_choose_mul_log_abs_of_odd hn, zero_add]
  obtain ⟨k, hk⟩ := hn
  have hdiv : n / 2 = k := by omega
  have hpow2I : (2 * Complex.I) ^ n = (2 : ℂ) ^ n * ((-1 : ℂ) ^ k * Complex.I) := by
    rw [mul_pow, hk, pow_add Complex.I (2 * k) 1, pow_one, pow_mul, Complex.I_sq]
  rw [hdiv, hpow2I]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hpref :
      (-1 / ((2 : ℂ) ^ n * ((-1 : ℂ) ^ k * Complex.I))) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
        (((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ n) * (Real.pi / 2) : ℝ) := by
    push_cast
    rw [pow_succ']
    field_simp [hI, h2, hm1]
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  calc
    (-1 / ((2 : ℂ) ^ n * ((-1 : ℂ) ^ k * Complex.I))) *
        (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ))
      = ((-1 / ((2 : ℂ) ^ n * ((-1 : ℂ) ^ k * Complex.I))) *
            (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by ring
    _ = ((((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ n) * (Real.pi / 2) : ℝ) : ℂ) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              (Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℂ) := by rw [hpref]
    _ = ((((-1 : ℝ) ^ (k + 1) / (2 : ℝ) ^ n) * (Real.pi / 2) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ l * (Nat.choose n l : ℝ) *
                Real.sign (2 * (l : ℝ) - (n : ℝ)) : ℝ) : ℂ) := by
          push_cast
          rfl

/-- `dirichletClosedForm m n` is purely real whenever $n \ge m \ge 2$ or $m = 1$. -/
theorem dirichletClosedForm_im_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (dirichletClosedForm m n).im = 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    rcases Nat.even_or_odd n with hev | hodd
    · rw [dirichletClosedForm_one_of_even hev, Complex.zero_im]
    · rw [dirichletClosedForm_one_eq_ofReal_of_odd hodd, Complex.ofReal_im]
  · have hm2 : 2 ≤ m := by omega
    rcases Nat.even_or_odd (n - m) with hev | hodd
    · rw [dirichletClosedForm_eq_ofReal_even_parity hm2 hmn hev, Complex.ofReal_im]
    · rw [dirichletClosedForm_eq_ofReal_odd_parity hm2 hmn hodd, Complex.ofReal_im]

end Papers.arxiv_2110_00638
