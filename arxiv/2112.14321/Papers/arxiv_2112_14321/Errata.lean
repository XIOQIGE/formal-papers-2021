module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Faithful
public import PaperLib.NumericalAnalysis.FloatingPoint.Binary64

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses and Sharp Faithfulness Criteria (`arXiv:2112.14321v1`)

Formal counterexamples and sharp repaired faithfulness criteria addressing the prose claim in
Section 2 (`line 151` following Equation (2.8)) of Carlos F. Borges,
*A Correctly Rounded Newton Step for the Reciprocal Square Root* (`arXiv:2112.14321v1`), which
states that the relative-error bound
$|y_C - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u} + O(\mathbf{u}^2)$ implies that $y_C$ is faithful
and that the true value cannot be much further than halfway across the gap to the neighboring
floating-point number.

At the top of a binade $[2^e, 2^{e+1})$, $\mathbf{u} \cdot 2^{e+1} = \mathrm{ulp}_p$ equals a full
unit in the last place rather than half a unit in the last place, so a precision-$p$ float $f$
satisfying $|f - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u} + 3 \mathbf{u}^2$ need not be faithful
(even when $\sqrt{1/x} \notin \mathbb{F}_p$, and even at $\mathbf{u}$ itself when $x = 1$). The
sharp criterion guaranteeing faithfulness is instead closeness within half a ULP (or pre-rounding
closeness within half a ULP followed by `rnBinade`), which Algorithm 2 satisfies directly.

## Main declarations

- `Papers.arxiv_2112_14321.not_isFaithfulRound_of_relErr_eq_unitRoundoff`: counterexample at
  $x = 1$ with $f = 1 - \mathbf{u} \in \mathbb{F}_p$ achieving relative error exactly $\mathbf{u}$.
- `Papers.arxiv_2112_14321.exists_relErr_le_unitRoundoff_add_sq_not_isFaithfulRound`: for every
  $p \ge 2$, non-grid witness $x = (1 + 2 \mathbf{u}) / 4 \in \mathbb{F}_p$ and
  $f = 2 - 4 \mathbf{u} \in \mathbb{F}_p$ with
  $|f - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u} + 3 \mathbf{u}^2$ and
  $|f - \sqrt{1/x}| > \mathrm{ulp}_p(\sqrt{1/x})$, yet $\neg \mathrm{IsFaithfulRound}\;p\;
  (\sqrt{1/x})\;f$.
- `Papers.arxiv_2112_14321.binary64_relErr_not_isFaithfulRound`: IEEE-754 `Binary64` ($p = 53$)
  witness on positive normal `Binary64` words.
- `Papers.arxiv_2112_14321.isFaithfulRound_of_abs_sub_lt_half_ulp`: sharp repaired sufficient
  condition showing that $|f - z| < \frac{1}{2} \mathrm{ulp}_p(z)$ for $f \in \mathbb{F}_p$ and
  $z \ne 0$ does imply `IsFaithfulRound p z f`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`, Section 2, `line 151`):
  counterexamples `not_isFaithfulRound_of_relErr_eq_unitRoundoff`,
  `exists_relErr_le_unitRoundoff_add_sq_not_isFaithfulRound`,
  `binary64_relErr_not_isFaithfulRound`; sharp repaired criterion
  `isFaithfulRound_of_abs_sub_lt_half_ulp`.

## Formalization notes

- Section 2, `line 151` (Eq. `(2.8)`): the relative error bound
  $\le \mathbf{u} + O(\mathbf{u}^2)$ alone does not imply faithfulness or half-ULP proximity.
  See `Papers/arxiv_2112_14321/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2112_14321

open FloatingPoint

private lemma isBinaryFloat_two_sub_mul_unitRoundoff {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    IsBinaryFloat p (2 - (2 * k : ℝ) * unitRoundoff p) := by
  have hpow : (2 : ℝ) ^ p * unitRoundoff p = 1 := by
    rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  have hval : ((2 ^ p - (k : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) =
      2 - (2 * k : ℝ) * unitRoundoff p := by
    rw [show (1 - (p : ℤ)) = -(p : ℤ) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_one, ← unitRoundoff_def]
    push_cast
    linear_combination 2 * hpow
  have h4 : 4 ≤ 2 ^ p := le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) hp)
  have hnonneg : (0 : ℤ) ≤ (2 ^ p : ℤ) - (k : ℤ) := by
    have h4z : (4 : ℤ) ≤ (2 ^ p : ℤ) := by exact_mod_cast h4
    omega
  have hlt : (2 ^ p : ℤ) - (k : ℤ) < (2 ^ p : ℤ) := by omega
  have hnat : ((2 ^ p : ℤ) - (k : ℤ)).natAbs < 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hnonneg] : (((2 ^ p : ℤ) - k).natAbs : ℤ) < 2 ^ p)
  rw [← hval]
  exact isBinaryFloat_int_mul_zpow (by omega) (M := (2 ^ p : ℤ) - (k : ℤ)) (1 - (p : ℤ)) hnat

private lemma isBinaryFloat_one_sub_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    IsBinaryFloat p (1 - unitRoundoff p) := by
  have hpow : (2 : ℝ) ^ p * unitRoundoff p = 1 := by
    rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  have hval : ((2 ^ p - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) = 1 - unitRoundoff p := by
    rw [← unitRoundoff_def]
    push_cast
    linarith
  have h2 : 2 ≤ 2 ^ p := le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hp)
  have hnonneg : (0 : ℤ) ≤ (2 ^ p : ℤ) - 1 := by
    have h2z : (2 : ℤ) ≤ (2 ^ p : ℤ) := by exact_mod_cast h2
    omega
  have hlt : (2 ^ p : ℤ) - 1 < (2 ^ p : ℤ) := by omega
  have hnat : ((2 ^ p : ℤ) - 1).natAbs < 2 ^ p := by
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hnonneg] : (((2 ^ p : ℤ) - 1).natAbs : ℤ) < 2 ^ p)
  rw [← hval]
  exact isBinaryFloat_int_mul_zpow hp (M := (2 ^ p : ℤ) - 1) (-(p : ℤ)) hnat

private lemma counterexample_bounds_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    let x : ℝ := (1 + machineEps p) / 4
    let f : ℝ := 2 - 4 * unitRoundoff p
    ¬ IsBinaryFloat p (Real.sqrt (1 / x)) ∧
      |f - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
        unitRoundoff p + 3 * (unitRoundoff p) ^ 2 ∧
      binadeUlp p (Real.sqrt (1 / x)) < |f - Real.sqrt (1 / x)| ∧
      ¬ IsFaithfulRound p (Real.sqrt (1 / x)) f := by
  intro x f
  set u : ℝ := unitRoundoff p
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 4 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 4 := by norm_num
  set m : ℝ := 2 - 2 * u
  have heps : machineEps p = 2 * u := machineEps_eq_two_mul_unitRoundoff p
  have hx_eq : x = (1 + 2 * u) / 4 := by dsimp [x]; rw [heps]
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hm_bin : IsBinaryFloat p m := by
    simpa [m, u, Nat.cast_one, mul_one] using
      isBinaryFloat_two_sub_mul_unitRoundoff hp (k := 1) le_rfl (by omega)
  set z : ℝ := Real.sqrt (1 / x)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (one_div_pos.mpr hx_pos)
  have hz_sq : z ^ 2 = 4 / (1 + 2 * u) := by
    rw [show z = Real.sqrt (1 / x) by rfl, Real.sq_sqrt (one_div_nonneg.mpr hx_pos.le), hx_eq]
    field_simp
  have hm_lt_z : m < z := by
    have hsq : m ^ 2 < z ^ 2 := by
      rw [hz_sq, lt_div_iff₀ (by linarith)]
      have hdiff : 4 - (2 - 2 * u) ^ 2 * (1 + 2 * u) = 4 * u ^ 2 * (3 - 2 * u) := by ring
      have hpos : 0 < 4 * u ^ 2 * (3 - 2 * u) := by
        refine mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hu_pos)) (by linarith)
      linarith
    have hm_pos : 0 ≤ m := by linarith
    nlinarith [sq_nonneg (z - m)]
  have hz_lt_two : z < 2 := by
    rw [show z = Real.sqrt (1 / x) by rfl, Real.sqrt_lt' (by norm_num), hx_eq]
    have hinv : 1 / ((1 + 2 * u) / 4) = 4 / (1 + 2 * u) := by field_simp
    rw [hinv, div_lt_iff₀ (by positivity)]
    linarith
  have hf_lt_m : f < m := by dsimp [f, m]; linarith
  have hexp_z : binadeExponent z = 0 := by
    rw [binadeExponent_eq_iff hz_pos.ne', abs_of_pos hz_pos, zpow_zero, zero_add, zpow_one]
    exact ⟨by linarith, hz_lt_two⟩
  have hulp_z : binadeUlp p z = 2 * u := by
    rw [binadeUlp_of_ne_zero p hz_pos.ne', hexp_z, zero_add, ← machineEps_def, heps]
  have hpow_u : (2 : ℝ) ^ p * u = 1 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def, ← zpow_natCast,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hz_not_bin : ¬ IsBinaryFloat p z := by
    intro hbin
    have hfix := rnBinade_eq_self_of_isBinaryFloat (by omega) hbin
    rw [rnBinade_of_ne_zero p hz_pos.ne', hulp_z] at hfix
    have hpow2 : 4 ≤ 2 ^ p := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by norm_num) hp)
    set n : ℤ := (2 ^ p : ℤ) - 1
    have hn_real : (n : ℝ) = (2 : ℝ) ^ p - 1 := by push_cast [n]; rfl
    have hm_div : m / (2 * u) = (n : ℝ) := by
      rw [div_eq_iff (by positivity), hn_real]; dsimp [m]; linarith
    have hz_div_gt : (n : ℝ) < z / (2 * u) := by
      rw [← hm_div]; exact div_lt_div_of_pos_right hm_lt_z (by positivity)
    have hz_div_lt : z / (2 * u) < (n : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity), hn_real]; linarith
    have hfl : ⌊z / (2 * u)⌋ = n := Int.floor_eq_iff.mpr ⟨hz_div_gt.le, hz_div_lt⟩
    have hfr1 : 0 < Int.fract (z / (2 * u)) := by rw [Int.fract, hfl]; linarith
    have hfr2 : Int.fract (z / (2 * u)) < 1 := Int.fract_lt_one _
    have hk_bounds : n ≤ roundEven (z / (2 * u)) ∧ roundEven (z / (2 * u)) ≤ n + 1 := by
      rw [roundEven_def, hfl]; split_ifs <;> omega
    have hnz : roundEven (z / (2 * u)) = n ∨ roundEven (z / (2 * u)) = n + 1 := by omega
    rcases hnz with heq | heq
    · have hz_eq : z = m := by
        calc z = (roundEven (z / (2 * u)) : ℝ) * (2 * u) := hfix.symm
          _ = (n : ℝ) * (2 * u) := by rw [heq]
          _ = m := by rw [← hm_div, div_mul_cancel₀ _ (by positivity)]
      linarith
    · have hz_eq : z = 2 := by
        calc z = (roundEven (z / (2 * u)) : ℝ) * (2 * u) := hfix.symm
          _ = ((n + 1 : ℤ) : ℝ) * (2 * u) := by rw [heq]
          _ = 2 := by push_cast [n]; linarith
      linarith
  refine ⟨hz_not_bin, ?_, ?_, ?_⟩
  · have hfz_neg : f - z < 0 := by linarith
    rw [abs_of_neg hfz_neg, div_le_iff₀ hz_pos]
    have hgoal : z * (1 - u - 3 * u ^ 2) ≤ f := by
      have h9 : 9 * u ^ 2 ≤ 9 / 16 := by nlinarith
      have h1u : 0 ≤ 1 - u - 3 * u ^ 2 := by nlinarith
      have hf0 : 0 ≤ f := by dsimp [f]; linarith
      have hsq : (z * (1 - u - 3 * u ^ 2)) ^ 2 ≤ f ^ 2 := by
        rw [mul_pow, hz_sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hdiff : f ^ 2 * (1 + 2 * u) - 4 * (1 - u - 3 * u ^ 2) ^ 2 =
            4 * u ^ 2 * (1 + 2 * u - 9 * u ^ 2) := by
          dsimp [f]; ring
        have hpos : 0 ≤ 4 * u ^ 2 * (1 + 2 * u - 9 * u ^ 2) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      nlinarith [sq_nonneg (f - z * (1 - u - 3 * u ^ 2))]
    linarith
  · rw [hulp_z, abs_of_neg (by linarith : f - z < 0)]
    dsimp [f]; linarith
  · intro hf_faith
    rw [isFaithfulRound_iff] at hf_faith
    exact hf_faith.2 ⟨m, hm_bin, Or.inr ⟨hf_lt_m, hm_lt_z.le⟩⟩

/-- Counterexample at $x = 1$: for every precision $p \ge 1$, the precision-$p$ floating-point
number $f = 1 - \mathbf{u}$ has relative error exactly $\mathbf{u}$ relative to
$\sqrt{1/1} = 1$, yet $f$ is not a faithful rounding of $1$. -/
theorem not_isFaithfulRound_of_relErr_eq_unitRoundoff {p : ℕ} (hp : 1 ≤ p) :
    let x : ℝ := 1
    let f : ℝ := 1 - unitRoundoff p
    IsBinaryFloat p x ∧ 0 < x ∧ IsBinaryFloat p f ∧
      |f - Real.sqrt (1 / x)| / Real.sqrt (1 / x) = unitRoundoff p ∧
      ¬ IsFaithfulRound p (Real.sqrt (1 / x)) f := by
  dsimp only
  have hu : 0 < unitRoundoff p := unitRoundoff_pos p
  refine ⟨isBinaryFloat_one hp, by norm_num, isBinaryFloat_one_sub_unitRoundoff hp, ?_, ?_⟩
  · simp [abs_of_pos hu]
  · intro hf
    have heq : 1 - unitRoundoff p = Real.sqrt (1 / (1 : ℝ)) :=
      hf.eq_of_isBinaryFloat (by simpa using isBinaryFloat_one hp)
    norm_num at heq
    linarith

/-- Non-grid counterexample showing that relative error `≤ u + O(u ^ 2)` alone does not imply
faithfulness: for every $p \ge 2$, taking $x = (1 + 2\mathbf{u})/4 \in \mathbb{F}_p$ and
$f = 2 - 4\mathbf{u} \in \mathbb{F}_p$ gives $\sqrt{1/x} \notin \mathbb{F}_p$, relative error
$|f - \sqrt{1/x}| / \sqrt{1/x} \le \mathbf{u} + 3 \mathbf{u}^2$, and
$|f - \sqrt{1/x}| > \mathrm{ulp}_p(\sqrt{1/x})$ (more than a full ULP, not half a ULP), yet $f$
is not a faithful rounding of $\sqrt{1/x}$. -/
theorem exists_relErr_le_unitRoundoff_add_sq_not_isFaithfulRound {p : ℕ} (hp : 2 ≤ p) :
    ∃ x f : ℝ, IsBinaryFloat p x ∧ 0 < x ∧ IsBinaryFloat p f ∧
      ¬ IsBinaryFloat p (Real.sqrt (1 / x)) ∧
      |f - Real.sqrt (1 / x)| / Real.sqrt (1 / x) ≤
        unitRoundoff p + 3 * (unitRoundoff p) ^ 2 ∧
      binadeUlp p (Real.sqrt (1 / x)) < |f - Real.sqrt (1 / x)| ∧
      ¬ IsFaithfulRound p (Real.sqrt (1 / x)) f := by
  set x : ℝ := (1 + machineEps p) / 4
  set f : ℝ := 2 - 4 * unitRoundoff p
  have hx_bin : IsBinaryFloat p x := by
    have h1 := (isBinaryFloat_one_add_machineEps (by omega : 1 ≤ p)).mul_zpow_two (by omega) (-2)
    rwa [show (1 + machineEps p) * (2 : ℝ) ^ (-2 : ℤ) = x by norm_num; ring] at h1
  have hx_pos : 0 < x := by dsimp [x]; have := machineEps_pos p; positivity
  have hf_bin : IsBinaryFloat p f := by
    have h := isBinaryFloat_two_sub_mul_unitRoundoff hp (k := 2) (by omega) le_rfl
    rwa [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num] at h
  exact ⟨x, f, hx_bin, hx_pos, hf_bin, counterexample_bounds_of_two_le hp⟩

/-- Concrete IEEE-754 `Binary64` ($p = 53$) counterexample on positive normal `Binary64` words:
for `x = (1 + 2 ^ (-52)) / 4` and `f = 2 - 4 * 2 ^ (-53)`, both are positive normal `Binary64`
numbers satisfying `|f.toReal - √(1/x.toReal)| / √(1/x.toReal) ≤ 2 ^ (-53) + 3 * 2 ^ (-106)`,
yet `f.toReal` is not a faithful `Binary64` rounding of `√(1/x.toReal)`. -/
theorem binary64_relErr_not_isFaithfulRound :
    ∃ x f : Binary64, x.isPosNormal ∧ f.isPosNormal ∧
      |f.toReal - Real.sqrt (1 / x.toReal)| / Real.sqrt (1 / x.toReal) ≤
        binary64UnitRoundoff + 3 * binary64UnitRoundoff ^ 2 ∧
      binadeUlp 53 (Real.sqrt (1 / x.toReal)) < |f.toReal - Real.sqrt (1 / x.toReal)| ∧
      ¬ IsFaithfulRound 53 (Real.sqrt (1 / x.toReal)) f.toReal := by
  have he1 : (-1022 : ℤ) ≤ -2 ∧ (-2 : ℤ) ≤ 1023 := by omega
  have hm1 : 2 ^ 52 ≤ 2 ^ 52 + 1 ∧ 2 ^ 52 + 1 < 2 ^ 53 := by omega
  have he2 : (-1022 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1023 := by omega
  have hm2 : 2 ^ 52 ≤ 2 ^ 53 - 2 ∧ 2 ^ 53 - 2 < 2 ^ 53 := by omega
  set x : Binary64 := Binary64.ofPosNormal (-2) (2 ^ 52 + 1) he1 hm1
  set f : Binary64 := Binary64.ofPosNormal 0 (2 ^ 53 - 2) he2 hm2
  have hx_val : x.toReal = (1 + binary64MachineEps) / 4 := by
    rw [Binary64.toReal_ofPosNormal, binary64MachineEps_eq]
    push_cast
    norm_num
  have hf_val : f.toReal = 2 - 4 * binary64UnitRoundoff := by
    rw [Binary64.toReal_ofPosNormal, binary64UnitRoundoff_eq,
      Nat.cast_sub (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  have hc := counterexample_bounds_of_two_le (p := 53) (by omega)
  rw [← binary64MachineEps_def, ← binary64UnitRoundoff_def] at hc
  exact ⟨x, f, Binary64.isPosNormal_ofPosNormal _ _ he1 hm1,
    Binary64.isPosNormal_ofPosNormal _ _ he2 hm2,
    by rw [hx_val, hf_val]; exact hc.2⟩

private lemma isBinaryFloat_grid_gap_pos {p : ℕ} (hp : 1 ≤ p) (e : ℤ) {w : ℝ}
    (hw : IsBinaryFloat p w) (hw_lo : (2 : ℝ) ^ e - (2 : ℝ) ^ (e - (p : ℤ)) < w)
    (hw_hi : w < (2 : ℝ) ^ (e + 1) + (2 : ℝ) ^ (e + 1 - (p : ℤ))) :
    (2 : ℝ) ^ e ≤ w ∧ w ≤ (2 : ℝ) ^ (e + 1) ∧
      ∃ k : ℤ, w = (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hw_pos : 0 < w := by
    have hle : (2 : ℝ) ^ (e - (p : ℤ)) ≤ (2 : ℝ) ^ (e - 1) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hhalf : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    linarith
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hw_repr⟩ := isBinaryFloat_pos_repr hp hw hw_pos
  set ew : ℤ := binadeExponent w
  have hew_lo : e - 1 ≤ ew := by
    by_contra hnot; push Not at hnot
    have hlt := abs_lt_zpow_binadeExponent_add_one hw_pos.ne'
    rw [abs_of_pos hw_pos] at hlt
    have hle : (2 : ℝ) ^ (ew + 1) ≤ (2 : ℝ) ^ (e - 1) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hle2 : (2 : ℝ) ^ (e - (p : ℤ)) ≤ (2 : ℝ) ^ (e - 1) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hhalf : (2 : ℝ) ^ (e - 1) = (2 : ℝ) ^ e / 2 := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    linarith
  have hew_hi : ew ≤ e + 1 := by
    by_contra hnot; push Not at hnot
    have hle := zpow_binadeExponent_le_abs hw_pos.ne'
    rw [abs_of_pos hw_pos] at hle
    have hge : (2 : ℝ) ^ (e + 2) ≤ (2 : ℝ) ^ ew :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2e2 : (2 : ℝ) ^ (e + 2) = 2 * (2 : ℝ) ^ (e + 1) := by
      rw [show e + 2 = (e + 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hle_h : (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2e1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    linarith
  have hm_lt_z : m < (2 ^ p : ℤ) := by
    have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    have : (m.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hm_hi
    omega
  rcases (show ew = e - 1 ∨ ew = e ∨ ew = e + 1 by omega) with hew | hew | hew
  · exfalso
    have hm_le : m ≤ (2 ^ p : ℤ) - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le : (m : ℝ) ≤ (2 : ℝ) ^ p - 1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ew + 1 - (p : ℤ)))
    rw [← hw_repr, hew, sub_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (p : ℤ) + (e - 1 + 1 - (p : ℤ)) = e by ring,
      show e - 1 + 1 - (p : ℤ) = e - (p : ℤ) by ring, one_mul] at hmul
    linarith
  · refine ⟨?_, le_of_lt ?_, m, by rw [hew] at hw_repr; exact hw_repr⟩
    · simpa [abs_of_pos hw_pos, ew, hew] using zpow_binadeExponent_le_abs hw_pos.ne'
    · simpa [abs_of_pos hw_pos, ew, hew] using abs_lt_zpow_binadeExponent_add_one hw_pos.ne'
  · have hm_ge : (2 ^ (p - 1) : ℤ) ≤ m := by
      have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
      have : (2 ^ (p - 1) : ℤ) ≤ (m.natAbs : ℤ) := by exact_mod_cast hm_lo
      omega
    have hm_eq : m = (2 ^ (p - 1) : ℤ) := by
      by_contra hne
      have hm_gt : (2 ^ (p - 1) : ℤ) + 1 ≤ m := by omega
      have hmul := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hm_gt : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ (m : ℝ))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ew + 1 - (p : ℤ)))
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have h2_1 : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (e + 1 + 1 - (p : ℤ)) =
          (2 : ℝ) ^ (e + 1) := by
        push_cast; rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have h2_2 : (2 : ℝ) ^ (e + 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (e + 1 + 1 - (p : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [← hw_repr, hew, add_mul, one_mul, h2_1] at hmul
      linarith
    have hw_eq : w = (2 : ℝ) ^ (e + 1) := by
      rw [hw_repr, hew, hm_eq]; push_cast
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    refine ⟨?_, hw_eq.le, (2 ^ p : ℤ), ?_⟩
    · rw [hw_eq]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    · rw [hw_eq]; push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

/-- Repaired sharp sufficient condition for faithfulness of a precision-$p$ floating-point number
$f \in \mathbb{F}_p$: if $p \ge 1$, $z \ne 0$, and $|f - z| < \frac{1}{2}\mathrm{ulp}_p(z)$
(half a ULP rather than relative error $\mathbf{u} + O(\mathbf{u}^2)$), then $f$ is a faithful
rounding of $z$. -/
theorem isFaithfulRound_of_abs_sub_lt_half_ulp {p : ℕ} (hp : 1 ≤ p) {z f : ℝ}
    (hf : IsBinaryFloat p f) (hz : z ≠ 0) (hdist : |f - z| < binadeUlp p z / 2) :
    IsFaithfulRound p z f := by
  suffices hpos : ∀ {z₀ f₀ : ℝ}, 0 < z₀ → IsBinaryFloat p f₀ →
      |f₀ - z₀| < binadeUlp p z₀ / 2 → IsFaithfulRound p z₀ f₀ by
    rcases lt_or_gt_of_ne hz with hneg | hpos_z
    · have hf_neg : IsBinaryFloat p (-f) := hf.neg
      have hdist_neg : |-f - -z| < binadeUlp p (-z) / 2 := by
        rw [binadeUlp_neg, show -f - -z = -(f - z) by ring, abs_neg]; exact hdist
      have h := hpos (neg_pos.mpr hneg) hf_neg hdist_neg
      rw [isFaithfulRound_iff] at h ⊢
      refine ⟨hf, fun ⟨u, hu, hbet⟩ ↦ h.2 ⟨-u, hu.neg, ?_⟩⟩
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨neg_lt_neg h2, neg_le_neg h1⟩
      · exact Or.inl ⟨neg_le_neg h2, neg_lt_neg h1⟩
    · exact hpos hpos_z hf hdist
  intro z₀ f₀ hz₀ hf₀ hdist₀
  set e : ℤ := binadeExponent z₀
  set h : ℝ := (2 : ℝ) ^ (e + 1 - (p : ℤ))
  have hh_pos : 0 < h := by positivity
  have hulp_eq : binadeUlp p z₀ = h := binadeUlp_of_ne_zero p hz₀.ne'
  have hhalf : h / 2 = (2 : ℝ) ^ (e - (p : ℤ)) := by
    rw [show h = (2 : ℝ) ^ (e + 1 - (p : ℤ)) by rfl,
      show e + 1 - (p : ℤ) = (e - (p : ℤ)) + 1 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  rw [hulp_eq] at hdist₀
  have hz_lo : (2 : ℝ) ^ e ≤ z₀ := by
    simpa [abs_of_pos hz₀] using zpow_binadeExponent_le_abs hz₀.ne'
  have hz_hi : z₀ < (2 : ℝ) ^ (e + 1) := by
    simpa [abs_of_pos hz₀] using abs_lt_zpow_binadeExponent_add_one hz₀.ne'
  have hf_abs := abs_lt.mp hdist₀
  obtain ⟨_, _, kf, hf_repr⟩ := isBinaryFloat_grid_gap_pos hp e hf₀
    (by linarith [hhalf]) (by linarith)
  rw [isFaithfulRound_iff]
  refine ⟨hf₀, ?_⟩
  rintro ⟨y, hy, hbet⟩
  have hy_dist : |y - z₀| < h / 2 := by
    rcases hbet with ⟨hzy, hyf⟩ | ⟨hfy, hyz⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hy_abs := abs_lt.mp hy_dist
  obtain ⟨_, _, ky, hy_repr⟩ := isBinaryFloat_grid_gap_pos hp e hy
    (by linarith [hhalf]) (by linarith)
  have hne : y ≠ f₀ := by
    rcases hbet with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have hkne : ky ≠ kf := fun heq ↦ hne (by rw [hy_repr, hf_repr, heq])
  have hgap : h ≤ |y - f₀| := by
    have hdiff : y - f₀ = ((ky - kf : ℤ) : ℝ) * h := by
      rw [hy_repr, hf_repr]; push_cast; ring
    have h1 : (1 : ℝ) ≤ |((ky - kf : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
    have hmul := mul_le_mul_of_nonneg_right h1 hh_pos.le
    rw [hdiff, abs_mul, abs_of_pos hh_pos]
    linarith
  have hyf_le : |y - f₀| < h / 2 := by
    rcases hbet with ⟨hzy, hyf⟩ | ⟨hfy, hyz⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  linarith

end Papers.arxiv_2112_14321
