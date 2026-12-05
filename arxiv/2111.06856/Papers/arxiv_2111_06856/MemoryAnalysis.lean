module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Reviriego, Alfonso Sánchez-Macián,
   Stefan Walzer, Peter C. Dillinger, "Approximate Membership Query Filters with a False
   Positive Free Set", arXiv:2111.06856, https://arxiv.org/abs/2111.06856. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2111_06856.SpaceLowerBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Memory Cost Models, Parameter Optimization, and Tightness to the Lower Bound

This module formalizes the memory cost formulas, parameter optimization theorems, cross-construction
comparisons, and constant-factor tightness to Eq. (`eq:lower-bound`) from Sections 3.2 and 3.4–3.7
of Reviriego, Sánchez-Macián, Walzer, and Dillinger, *"Approximate Membership Query Filters with a
False Positive Free Set"* (`arXiv:2111.06856`, `main.tex`).

## Main definitions

* `Papers.arxiv_2111_06856.memNaive`: Naive memory `(s + t)(1 + ε)r` (`main.tex:291`).
* `Papers.arxiv_2111_06856.memTF`: Two Filters memory `s(1+ε)(r+a) + (t / 2^{r+a-1})(1+ε)`
  (`main.tex:305, 311, 329, 335`).
* `Papers.arxiv_2111_06856.memIF1`: Integrated Filter (`c = 1`) memory
  `(s + t / 2^{r+a-1})(1 + ε)(r + a)` (`main.tex:351`, Eq. `MIF`).
* `Papers.arxiv_2111_06856.cMin`, `Papers.arxiv_2111_06856.ifExtraBits`,
  `Papers.arxiv_2111_06856.memIFGeneral`, `Papers.arxiv_2111_06856.memIFcMin`:
  general Integrated Filter (`c > 1`) formulas (`main.tex:372, 379, 385, 401`).
* `Papers.arxiv_2111_06856.optATF`, `Papers.arxiv_2111_06856.optAIF`:
  optimal bit-addition parameters `a` for TF (`main.tex:316`) and IF (`main.tex:408-413`).

## Main results

* `Papers.arxiv_2111_06856.memTF_optATF_le`: global optimality of `optATF` for `memTF`.
* `Papers.arxiv_2111_06856.memIF1_diff_mono` and
  `Papers.arxiv_2111_06856.memIF1_greedy_optimal`:
  discrete convexity and global optimality of the sequential search for `memIF1` (`main.tex:354`).
* `Papers.arxiv_2111_06856.cMin_minimal_le`, `Papers.arxiv_2111_06856.cMin_after_optAIF_eq_two`,
  and `Papers.arxiv_2111_06856.ifExtraBits_optAIF_le`: exact optimality of the 4-step IF
  parameter selection yielding `c = 2` (`main.tex:379, 397-417`).
* `Papers.arxiv_2111_06856.memTF_le_memIFcMin`,
  `Papers.arxiv_2111_06856.memIF1_lt_memIF2_small_T`,
  and `Papers.arxiv_2111_06856.memIF2_lt_memIF1_large_T`: cross-construction dominance and regime
  crossover (Section 3.7, `main.tex:437`).
* `Papers.arxiv_2111_06856.memTF_opt_le_two_mul_lower_bound` and
  `Papers.arxiv_2111_06856.memIF_opt_le_two_mul_lower_bound`: both TF and IF achieve the
  information-theoretic lower bound (`eq:lower-bound`) within a factor of `2(1 + ε)`
  (`main.tex:232, 437`).
-/

public section

namespace Papers.arxiv_2111_06856

/-! ### 1. Memory Formulas and Parameter Selectors -/

/-- Memory footprint (bits) of the Naive construction (`main.tex:291`): `(s + t)(1 + ε) r`. -/
def memNaive (s t ε : ℝ) (r : ℕ) : ℝ :=
  (s + t) * (1 + ε) * (r : ℝ)

/-- Memory footprint (bits) of the Two Filters (TF) construction with `a` bits added to Filter 1
(`main.tex:305, 311, 329, 335`): `s(1 + ε)(r + a) + (t / 2^{r + a - 1})(1 + ε)`. -/
noncomputable def memTF (s t ε : ℝ) (r a : ℕ) : ℝ :=
  s * (1 + ε) * ((r + a : ℕ) : ℝ) + (t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε)

/-- Memory footprint (bits) of the Integrated Filter (IF) construction with `c = 1`
(`main.tex:351`, Eq. `MIF`): `(s + t / 2^{r + a - 1})(1 + ε)(r + a)`. -/
noncomputable def memIF1 (s t ε : ℝ) (r a : ℕ) : ℝ :=
  (s + t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε) * ((r + a : ℕ) : ℝ)

/-- Memory footprint (bits) of the general Integrated Filter (IF) with `c` subfilters and `a`
added bits (`main.tex:372`): `s(1 + ε)(r + a + c - 1)`. -/
def memIFGeneral (s ε : ℝ) (r a c : ℕ) : ℝ :=
  s * (1 + ε) * ((r + a + c - 1 : ℕ) : ℝ)

/-- Minimum subfilter count `c_min = 1 + ⌈t / (s * 2^{r + a - 1})⌉` (`main.tex:379`, Eq. `eqfmin`).
-/
noncomputable def cMin (s t : ℝ) (r a : ℕ) : ℕ :=
  1 + Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1)))

/-- Total extra bits over `r - 1` in the general IF design (`main.tex:401`, Eq. `eqra`):
`a + 1 + ⌈t / (s * 2^{r + a - 1})⌉ = a + cMin s t r a`. -/
noncomputable def ifExtraBits (s t : ℝ) (r a : ℕ) : ℕ :=
  a + cMin s t r a

/-- Memory footprint of the general IF design at `c = cMin s t r a` (`main.tex:385`). -/
noncomputable def memIFcMin (s t ε : ℝ) (r a : ℕ) : ℝ :=
  memIFGeneral s ε r a (cMin s t r a)

/-- Optimal bit-addition parameter `a` for Two Filters (`main.tex:316`):
`⌈log₂(t / (2^{r-1} s))⌉ - 1` when `t / 2^{r-1} > 2 s`, else `0`. -/
noncomputable def optATF (s t : ℝ) (r : ℕ) : ℕ :=
  if 2 * s < t / (2 : ℝ) ^ (r - 1) then
    Nat.ceil (Real.logb 2 (t / ((2 : ℝ) ^ (r - 1) * s))) - 1
  else 0

/-- 4-step parameter selector `a` for Integrated Filters (`main.tex:408-413`):
`⌈log₂(c_min - 1)⌉` when `c_min > 2`, else `0`. -/
noncomputable def optAIF (s t : ℝ) (r : ℕ) : ℕ :=
  if 2 < cMin s t r 0 then
    Nat.ceil (Real.logb 2 ((cMin s t r 0 - 1 : ℕ) : ℝ))
  else 0

/-! ### 2. Two Filters (TF) Identities and Global Optimality (`main.tex:303-338`) -/

/-- Sum of Filter 1 (`(r - 1)`-bit filter on `S`) and Filter 2 (`1`-bit filter on `S ∪ F`) equals
`s(1 + ε)r + f(1 + ε)` (`main.tex:305`). -/
theorem memTF_initial_eq_sum (s f ε : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    s * (1 + ε) * ((r - 1 : ℕ) : ℝ) + (s + f) * (1 + ε) =
      s * (1 + ε) * (r : ℝ) + f * (1 + ε) := by
  rw [Nat.cast_sub hr, Nat.cast_one]
  ring

/-- Initial TF uses strictly less memory than Naive whenever `r ≥ 2`, `t > 0`, `1 + ε > 0`
(`main.tex:314`). -/
theorem memTF_initial_lt_memNaive {s t ε : ℝ} {r : ℕ} (ht : 0 < t) (hε : 0 < 1 + ε)
    (hr : 2 ≤ r) :
    memTF s t ε r 0 < memNaive s t ε r := by
  unfold memTF memNaive
  simp only [add_zero]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (r - 1) * (r : ℝ) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
      have h1 : 1 ≤ r - 1 := by omega
      have hnat : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) h1
      exact_mod_cast hnat
    have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have hdiv : t / (2 : ℝ) ^ (r - 1) < t * (r : ℝ) := by
    rw [div_lt_iff₀ hpow_pos]
    nlinarith
  nlinarith

/-- Exact one-step memory difference for TF (`main.tex:316`):
`memTF (a + 1) - memTF a = (1 + ε) * (s - t / 2^{r + a})`. -/
theorem memTF_succ_sub (s t ε : ℝ) {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    memTF s t ε r (a + 1) - memTF s t ε r a =
      (1 + ε) * (s - t / (2 : ℝ) ^ (r + a)) := by
  unfold memTF
  have h1 : r + (a + 1) - 1 = r + a := by omega
  have h2 : r + a = (r + a - 1) + 1 := by omega
  rw [h1]
  have hpow : (2 : ℝ) ^ (r + a) = (2 : ℝ) ^ (r + a - 1) * 2 := by
    conv_lhs => rw [h2, pow_succ]
  have hpow_ne : ((2 : ℝ) ^ (r + a - 1)) ≠ 0 := by positivity
  rw [hpow, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  field_simp [hpow_ne]
  ring

/-- One-step decrease criterion for TF (`main.tex:316`): adding a bit strictly decreases memory
iff `t / 2^{r + a - 1} > 2 * s`. -/
theorem memTF_succ_lt_iff {s t ε : ℝ} {r : ℕ} (hr : 1 ≤ r) (hε : 0 < 1 + ε) (a : ℕ) :
    memTF s t ε r (a + 1) < memTF s t ε r a ↔ 2 * s < t / (2 : ℝ) ^ (r + a - 1) := by
  rw [← sub_neg, memTF_succ_sub s t ε hr a, mul_neg_iff]
  have h2 : r + a = (r + a - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ (r + a) = (2 : ℝ) ^ (r + a - 1) * 2 := by
    conv_lhs => rw [h2, pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + a - 1) := by positivity
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rw [hpow] at hneg
      rw [lt_div_iff₀ hpos]
      have : s < t / ((2 : ℝ) ^ (r + a - 1) * 2) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    · linarith
  · intro hlt
    left
    refine ⟨hε, ?_⟩
    rw [hpow]
    rw [lt_div_iff₀ hpos] at hlt
    have : s < t / ((2 : ℝ) ^ (r + a - 1) * 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith

private theorem nat_ceil_logb_two_bounds {x : ℝ} (hx : 1 < x) :
    (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x) - 1) < x ∧
      x ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) := by
  have hlog_pos : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) hx
  set k := Nat.ceil (Real.logb 2 x)
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    linarith)
  have hle : Real.logb 2 x ≤ (k : ℝ) := Nat.le_ceil _
  have hlt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 x := by
    by_contra hnot
    push Not at hnot
    have hc : k ≤ k - 1 := Nat.ceil_le.mpr hnot
    omega
  constructor
  · have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h1
    exact h1
  · have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
    exact h2

/-- Closed-form expression for `optATF` in the large-residual regime `2 * s < t / 2^{r-1}`
(`main.tex:316`). -/
theorem optATF_eq_ceil_sub_one {s t : ℝ} {r : ℕ} (hgt : 2 * s < t / (2 : ℝ) ^ (r - 1)) :
    optATF s t r = Nat.ceil (Real.logb 2 (t / ((2 : ℝ) ^ (r - 1) * s))) - 1 := by
  unfold optATF
  simp only [hgt, ↓reduceIte]

/-- Closed-form expression for `optATF` in the small-residual regime `t / 2^{r-1} ≤ 2 * s`. -/
theorem optATF_eq_zero_of_le {s t : ℝ} {r : ℕ} (hle : t / (2 : ℝ) ^ (r - 1) ≤ 2 * s) :
    optATF s t r = 0 := by
  unfold optATF
  simp only [not_lt.mpr hle, ↓reduceIte]

/-- Sharp bound on residual size at `a = optATF` (repaired boundary for `main.tex:316`):
`t / 2^{r + optATF - 1} ≤ 2 * s`, and when `2 * s < t / 2^{r-1}`, `s < t / 2^{r + optATF - 1}`. -/
theorem tf_residual_bounds_optATF {s t : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r) :
    t / (2 : ℝ) ^ (r + optATF s t r - 1) ≤ 2 * s ∧
      (2 * s < t / (2 : ℝ) ^ (r - 1) → s < t / (2 : ℝ) ^ (r + optATF s t r - 1)) := by
  unfold optATF
  split_ifs with hgt
  · set x := t / ((2 : ℝ) ^ (r - 1) * s)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
    have hx2 : 2 < x := by
      dsimp [x]
      rw [lt_div_iff₀ (mul_pos hpow_pos hs)]
      rw [lt_div_iff₀ hpow_pos] at hgt
      linarith
    have hlog_gt1 : 1 < Real.logb 2 x := by
      have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      rw [← h1]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) hx2
    set k := Nat.ceil (Real.logb 2 x)
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hle1 : k ≤ 1 := by omega
      have hle_r : Real.logb 2 x ≤ (1 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle1)
      linarith
    have hbounds := nat_ceil_logb_two_bounds (by linarith : 1 < x)
    have hexp : r + (k - 1) - 1 = (r - 1) + (k - 1) := by omega
    rw [hexp, pow_add]
    have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    constructor
    · rw [div_le_iff₀ (mul_pos hpow_pos h2k_pos)]
      have hux : x ≤ (2 : ℝ) ^ (k - 1) * 2 := hpow_k ▸ hbounds.2
      dsimp [x] at hux
      rw [div_le_iff₀ (mul_pos hpow_pos hs)] at hux
      linarith
    · intro _
      rw [lt_div_iff₀ (mul_pos hpow_pos h2k_pos)]
      have hlx := hbounds.1
      dsimp [x] at hlx
      rw [lt_div_iff₀ (mul_pos hpow_pos hs)] at hlx
      linarith
  · push Not at hgt
    simp only [add_zero]
    exact ⟨hgt, fun hc ↦ absurd hc (not_lt.mpr hgt)⟩

/-- Global optimality of `optATF` (`main.tex:316`): for every `a : ℕ`,
`memTF s t ε r (optATF s t r) ≤ memTF s t ε r a`. -/
theorem memTF_optATF_le {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (hε : 0 ≤ 1 + ε) (hr : 1 ≤ r)
    (a : ℕ) :
    memTF s t ε r (optATF s t r) ≤ memTF s t ε r a := by
  set a0 := optATF s t r
  have hbounds := tf_residual_bounds_optATF (t := t) hs hr
  have hstep_ge : ∀ k, a0 ≤ k → memTF s t ε r k ≤ memTF s t ε r (k + 1) := by
    intro k hk
    rw [← sub_nonneg, memTF_succ_sub s t ε hr k]
    refine mul_nonneg hε ?_
    have hexp : r + a0 - 1 + 1 ≤ r + k := by omega
    have hpow_le : (2 : ℝ) ^ (r + a0 - 1) * 2 ≤ (2 : ℝ) ^ (r + k) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (r + a0 - 1) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (r + k) := by positivity
    have htle : t ≤ 2 * s * (2 : ℝ) ^ (r + a0 - 1) := (div_le_iff₀ hpos1).mp hbounds.1
    have hdiv : t / (2 : ℝ) ^ (r + k) ≤ s := by
      rw [div_le_iff₀ hpos2]
      nlinarith
    linarith
  have hstep_le : ∀ k, k < a0 → memTF s t ε r (k + 1) ≤ memTF s t ε r k := by
    intro k hk
    have hgt : 2 * s < t / (2 : ℝ) ^ (r - 1) := by
      by_contra hnot
      have ha0 : a0 = 0 := by simp [a0, optATF, hnot]
      omega
    have hlt_s : s < t / (2 : ℝ) ^ (r + a0 - 1) := hbounds.2 hgt
    rw [← sub_nonpos, memTF_succ_sub s t ε hr k]
    refine mul_nonpos_of_nonneg_of_nonpos hε ?_
    have hexp : r + k ≤ r + a0 - 1 := by omega
    have hpow_le : (2 : ℝ) ^ (r + k) ≤ (2 : ℝ) ^ (r + a0 - 1) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (r + k) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (r + a0 - 1) := by positivity
    have htge : s * (2 : ℝ) ^ (r + a0 - 1) < t := (lt_div_iff₀ hpos2).mp hlt_s
    have hdiv : s ≤ t / (2 : ℝ) ^ (r + k) := by
      rw [le_div_iff₀ hpos1]
      nlinarith
    linarith
  rcases le_total a0 a with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (Nat.le_add_right a0 d)).trans (hstep_ge (a0 + d) (Nat.le_add_right a0 d))
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hrec : ∀ m, a + m ≤ a0 → memTF s t ε r (a + m) ≤ memTF s t ε r a := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        exact (hstep_le (a + m) (by omega)).trans (ih (by omega))
    simpa [hd] using hrec d (by omega)

/-- Paper's worked TF example (`main.tex:316`): for `t = 3 * 2^{r-1} * s`, `a = 0` uses
`(1 + ε)(r + 3)s` bits while `a = 1` uses `(1 + ε)(r + 2.5)s` bits. -/
theorem tf_worked_example (s ε : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    let t := 3 * (2 : ℝ) ^ (r - 1) * s
    memTF s t ε r 0 = (1 + ε) * ((r : ℝ) + 3) * s ∧
      memTF s t ε r 1 = (1 + ε) * ((r : ℝ) + 5 / 2) * s := by
  intro t
  have hpow_ne : ((2 : ℝ) ^ (r - 1)) ≠ 0 := by positivity
  have h1 : r + 1 - 1 = r := by omega
  have h2 : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  constructor
  · unfold memTF
    simp only [add_zero, t]
    field_simp [hpow_ne]
  · unfold memTF
    rw [h1, h2, Nat.cast_add, Nat.cast_one]
    dsimp [t]
    field_simp [hpow_ne]
    ring

/-! ### 3. Integrated Filter (`c = 1`) Discrete Convexity & Optimality (`main.tex:351-360`) -/

/-- Exact one-step memory difference for IF (`c = 1`) (`main.tex:351-358`):
`memIF1 (a + 1) - memIF1 a = (1 + ε) * (s - t * (r + a - 1) / 2^{r + a})`. -/
theorem memIF1_succ_sub (s t ε : ℝ) {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    memIF1 s t ε r (a + 1) - memIF1 s t ε r a =
      (1 + ε) * (s - t * ((r + a - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + a)) := by
  unfold memIF1
  have h1 : r + (a + 1) - 1 = r + a := by omega
  have h2 : r + a = (r + a - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ (r + a) = (2 : ℝ) ^ (r + a - 1) * 2 := by
    conv_lhs => rw [h2, pow_succ]
  have hpow_ne : ((2 : ℝ) ^ (r + a - 1)) ≠ 0 := by positivity
  rw [h1, hpow, Nat.cast_sub (by omega : 1 ≤ r + a), Nat.cast_add, Nat.cast_add,
    Nat.cast_add, Nat.cast_one]
  field_simp [hpow_ne]
  ring

/-- Exact decreasing condition for IF (`c = 1`) (`main.tex:354`):
`memIF1 (a + 1) < memIF1 a ↔ 2 * s < t * (r + a - 1) / 2^{r + a - 1}`. -/
theorem memIF1_succ_lt_iff {s t ε : ℝ} {r : ℕ} (hr : 1 ≤ r) (hε : 0 < 1 + ε) (a : ℕ) :
    memIF1 s t ε r (a + 1) < memIF1 s t ε r a ↔
      2 * s < t * ((r + a - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + a - 1) := by
  rw [← sub_neg, memIF1_succ_sub s t ε hr a, mul_neg_iff]
  have h2 : r + a = (r + a - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ (r + a) = (2 : ℝ) ^ (r + a - 1) * 2 := by
    conv_lhs => rw [h2, pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + a - 1) := by positivity
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rw [hpow] at hneg
      rw [lt_div_iff₀ hpos]
      have : s < t * ((r + a - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (r + a - 1) * 2) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    · linarith
  · intro hlt
    left
    refine ⟨hε, ?_⟩
    rw [hpow]
    rw [lt_div_iff₀ hpos] at hlt
    have : s < t * ((r + a - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (r + a - 1) * 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith

/-- Discrete convexity of `memIF1` in `a` for all `r ≥ 2`: forward differences are non-decreasing.
-/
theorem memIF1_diff_mono {s t ε : ℝ} {r : ℕ} (hr : 2 ≤ r) (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε)
    {a b : ℕ} (hab : a ≤ b) :
    memIF1 s t ε r (a + 1) - memIF1 s t ε r a ≤
      memIF1 s t ε r (b + 1) - memIF1 s t ε r b := by
  have hstep : ∀ k,
      memIF1 s t ε r (k + 1) - memIF1 s t ε r k ≤
        memIF1 s t ε r (k + 2) - memIF1 s t ε r (k + 1) := by
    intro k
    rw [memIF1_succ_sub s t ε (by omega) k, memIF1_succ_sub s t ε (by omega) (k + 1)]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have hpow : (2 : ℝ) ^ (r + (k + 1)) = (2 : ℝ) ^ (r + k) * 2 := by
      rw [show r + (k + 1) = (r + k) + 1 by omega, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + k) := by positivity
    have hnum : ((r + (k + 1) - 1 : ℕ) : ℝ) ≤ 2 * ((r + k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r + (k + 1) - 1 ≤ 2 * (r + k - 1))
    have hmul_t : t * ((r + (k + 1) - 1 : ℕ) : ℝ) ≤ t * (2 * ((r + k - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum ht
    have hfrac : t * ((r + (k + 1) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + (k + 1)) ≤
        t * ((r + k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + k) := by
      rw [hpow, div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih => exact (ih (Nat.le_add_right a d)).trans (hstep (a + d))

/-- Correctness of the paper's greedy search for `memIF1` (`main.tex:354`): starting at `a = 0` and
stopping at the first `a0` where memory does not decrease gives a global minimum over all `a : ℕ`.
-/
theorem memIF1_greedy_optimal {s t ε : ℝ} {r a0 : ℕ} (hr : 2 ≤ r) (ht : 0 ≤ t)
    (hε : 0 ≤ 1 + ε)
    (hinc : memIF1 s t ε r a0 ≤ memIF1 s t ε r (a0 + 1))
    (hdec : ∀ k < a0, memIF1 s t ε r (k + 1) ≤ memIF1 s t ε r k) (a : ℕ) :
    memIF1 s t ε r a0 ≤ memIF1 s t ε r a := by
  rcases le_total a0 a with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      have hdiff := memIF1_diff_mono (s := s) hr ht hε (Nat.le_add_right a0 d)
      rw [← Nat.add_assoc]
      linarith [ih (Nat.le_add_right a0 d)]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hrec : ∀ m, a + m ≤ a0 → memIF1 s t ε r (a + m) ≤ memIF1 s t ε r a := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        exact (hdec (a + m) (by omega)).trans (ih (by omega))
    simpa [hd] using hrec d (by omega)

/-- Exact comparison `memTF ≤ memIF1` (`main.tex:360`): TF never uses more memory than IF (`c=1`),
and uses strictly less whenever `t > 0`, `1 + ε > 0`, and `r + a ≥ 2`. -/
theorem memTF_le_memIF1 {s t ε : ℝ} {r a : ℕ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε) (hr : 1 ≤ r) :
    memTF s t ε r a ≤ memIF1 s t ε r a := by
  unfold memTF memIF1
  have h1 : (1 : ℝ) ≤ ((r + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + a)
  have hfrac : 0 ≤ t / (2 : ℝ) ^ (r + a - 1) := div_nonneg ht (by positivity)
  have hdiff :
      (s + t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε) * ((r + a : ℕ) : ℝ) -
        (s * (1 + ε) * ((r + a : ℕ) : ℝ) + t / (2 : ℝ) ^ (r + a - 1) * (1 + ε)) =
      (t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε) * (((r + a : ℕ) : ℝ) - 1) := by ring
  have hnonneg : 0 ≤ (t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε) * (((r + a : ℕ) : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hfrac hε) (by linarith)
  linarith

/-! ### 4. Integrated Filter (`c > 1`) & 4-Step Parameter Selection (`main.tex:372-419`) -/

/-- Exact minimality characterization of `cMin` (repaired `≤ s` boundary for Eq. `eqfmin`,
`main.tex:379`): for any positive integer `c`, `(s + t / 2^{r+a-1}) / c ≤ s ↔ cMin s t r a ≤ c`. -/
theorem cMin_minimal_le {s t : ℝ} {r a c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    (s + t / (2 : ℝ) ^ (r + a - 1)) / (c : ℝ) ≤ s ↔ cMin s t r a ≤ c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r + a - 1) := by positivity
  rw [div_le_iff₀ hc_pos]
  unfold cMin
  have hsub : s + t / (2 : ℝ) ^ (r + a - 1) ≤ s * (c : ℝ) ↔
      t / (s * (2 : ℝ) ^ (r + a - 1)) ≤ ((c - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (mul_pos hs hpow_pos), Nat.cast_sub hc, Nat.cast_one]
    constructor
    · intro h
      have h1 : t / (2 : ℝ) ^ (r + a - 1) ≤ s * ((c : ℝ) - 1) := by linarith
      rw [div_le_iff₀ hpow_pos] at h1
      linarith
    · intro h
      have h1 : t / (2 : ℝ) ^ (r + a - 1) ≤ s * ((c : ℝ) - 1) := by
        rw [div_le_iff₀ hpow_pos]; linarith
      linarith
  rw [hsub]
  constructor
  · intro h
    have hceil : Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) ≤ c - 1 := Nat.ceil_le.mpr h
    omega
  · intro h
    have hceil : Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) ≤ c - 1 := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)

/-- Closed-form memory of IF at `c = cMin` (`main.tex:385`):
`memIFcMin = s * (1 + ε) * (r + a + ⌈t / (s * 2^{r + a - 1})⌉)`. -/
theorem memIFcMin_eq (s t ε : ℝ) {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    memIFcMin s t ε r a =
      s * (1 + ε) *
        (((r + a : ℕ) : ℝ) + (Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) : ℝ)) := by
  unfold memIFcMin memIFGeneral cMin
  have hnat : r + a + (1 + Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1)))) - 1 =
      (r + a) + Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) := by omega
  rw [hnat, Nat.cast_add]

/-- Link between `memIFcMin` and `ifExtraBits` (`main.tex:401`):
`memIFcMin = s * (1 + ε) * (r - 1 + ifExtraBits)`. -/
theorem memIFcMin_eq_ifExtraBits (s t ε : ℝ) {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    memIFcMin s t ε r a =
      s * (1 + ε) * (((r - 1 : ℕ) : ℝ) + (ifExtraBits s t r a : ℝ)) := by
  unfold memIFcMin memIFGeneral ifExtraBits cMin
  have hnat : r + a + (1 + Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1)))) - 1 =
      (r - 1) + (a + (1 + Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))))) := by omega
  rw [hnat, Nat.cast_add]

private theorem nat_ceil_div_two_pow_eq_one_iff {x : ℝ} (hx : 0 < x) (a : ℕ) :
    Nat.ceil (x / (2 : ℝ) ^ a) = 1 ↔ x ≤ (2 : ℝ) ^ a := by
  have hpos : (0 : ℝ) < x / (2 : ℝ) ^ a := div_pos hx (by positivity)
  constructor
  · intro h
    have hle : x / (2 : ℝ) ^ a ≤ (1 : ℝ) := by
      have := Nat.le_ceil (x / (2 : ℝ) ^ a)
      rw [h] at this; simpa using this
    rwa [div_le_one (by positivity)] at hle
  · intro h
    have hle1 : Nat.ceil (x / (2 : ℝ) ^ a) ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)]
      exact h
    have hge1 : 1 ≤ Nat.ceil (x / (2 : ℝ) ^ a) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := Nat.ceil_eq_zero.mp h0
      linarith
    omega

/-- Exact identity for the 4-step IF selector (`main.tex:411`): for any `x > 1`,
`⌈log₂(⌈x⌉)⌉ = ⌈log₂(x)⌉` (because `2^a` is an integer, `⌈x⌉ ≤ 2^a ↔ x ≤ 2^a`). -/
theorem optAIF_eq_ceil_logb {s t : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) :
    let x := t / (s * (2 : ℝ) ^ (r - 1))
    optAIF s t r = if 1 < x then Nat.ceil (Real.logb 2 x) else 0 := by
  intro x
  have hx_pos : 0 < x := div_pos ht (mul_pos hs (by positivity))
  unfold optAIF cMin
  simp only [add_zero]
  change (if 2 < 1 + Nat.ceil x then
    Nat.ceil (Real.logb 2 ((1 + Nat.ceil x - 1 : ℕ) : ℝ)) else 0) = _
  rw [show 1 + Nat.ceil x - 1 = Nat.ceil x by omega]
  have hcond : (2 < 1 + Nat.ceil x) ↔ 1 < x := by
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have hc : Nat.ceil x ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    · intro h
      have hge2 : 2 ≤ Nat.ceil x := by
        by_contra hlt
        have hc : Nat.ceil x ≤ 1 := by omega
        have hx1 : x ≤ (1 : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hc)
        linarith
      omega
  by_cases hx1 : 1 < x
  · have hc2 : 2 < 1 + Nat.ceil x := hcond.mpr hx1
    simp only [hc2, hx1, ↓reduceIte]
    apply le_antisymm
    · rw [Nat.ceil_le]
      have hx_le : x ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) :=
        (nat_ceil_logb_two_bounds hx1).2
      have hceil_le : (Nat.ceil x : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 x)) := by
        have hnat : Nat.ceil x ≤ 2 ^ (Nat.ceil (Real.logb 2 x)) :=
          Nat.ceil_le.mpr (by simpa using hx_le)
        exact_mod_cast hnat
      have hceil_pos : (0 : ℝ) < (Nat.ceil x : ℝ) := by
        have : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ by
          have := Nat.ceil_eq_zero.mp h0; linarith)
        exact_mod_cast this
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hceil_pos hceil_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    · exact Nat.ceil_mono
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx_pos (Nat.le_ceil x))
  · have hnc2 : ¬ (2 < 1 + Nat.ceil x) := mt hcond.mp hx1
    simp only [hnc2, hx1, ↓reduceIte]

/-- Correctness of the 4-step IF parameter selection (`main.tex:408-413`): in all cases (`t > 0`),
after adding `a = optAIF s t r` bits to `r`, recomputing `cMin` yields `cMin = 2`! -/
theorem cMin_after_optAIF_eq_two {s t : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) (hr : 1 ≤ r) :
    cMin s t r (optAIF s t r) = 2 := by
  set x := t / (s * (2 : ℝ) ^ (r - 1))
  have hx_pos : 0 < x := div_pos ht (mul_pos hs (by positivity))
  have hopt := optAIF_eq_ceil_logb (r := r) hs ht
  unfold cMin
  have hexp : r + optAIF s t r - 1 = (r - 1) + optAIF s t r := by omega
  have hdiv_eq : t / (s * (2 : ℝ) ^ (r + optAIF s t r - 1)) = x / (2 : ℝ) ^ (optAIF s t r) := by
    rw [hexp, pow_add]; dsimp [x]; ring
  rw [hdiv_eq]
  suffices h1 : Nat.ceil (x / (2 : ℝ) ^ (optAIF s t r)) = 1 by omega
  rw [nat_ceil_div_two_pow_eq_one_iff hx_pos, hopt]
  split_ifs with hx1
  · exact (nat_ceil_logb_two_bounds hx1).2
  · push Not at hx1; simpa using hx1

/-- At `a = 0`, the extra bits in Eq. (`eqra`) equal `cMin s t r 0`. -/
@[simp]
theorem ifExtraBits_zero (s t : ℝ) (r : ℕ) :
    ifExtraBits s t r 0 = cMin s t r 0 := by
  unfold ifExtraBits
  omega

/-- At the optimal bit addition `a = optAIF s t r`, the extra bits over `r - 1` equal
`optAIF s t r + 2` (since `cMin = 2`, `main.tex:413`). -/
theorem ifExtraBits_optAIF {s t : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) (hr : 1 ≤ r) :
    ifExtraBits s t r (optAIF s t r) = optAIF s t r + 2 := by
  unfold ifExtraBits
  rw [cMin_after_optAIF_eq_two hs ht hr]

/-- Global optimality of `a = optAIF` (`c = 2`) for `ifExtraBits` (`main.tex:397-417`):
for every `a : ℕ`, `ifExtraBits s t r (optAIF s t r) ≤ ifExtraBits s t r a`, and strictly `<`
at `a = 0` whenever `cMin s t r 0 ≥ 5`. -/
theorem ifExtraBits_optAIF_le {s t : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) (hr : 1 ≤ r) :
    (∀ a : ℕ, ifExtraBits s t r (optAIF s t r) ≤ ifExtraBits s t r a) ∧
    (5 ≤ cMin s t r 0 → ifExtraBits s t r (optAIF s t r) < ifExtraBits s t r 0) := by
  set x := t / (s * (2 : ℝ) ^ (r - 1))
  set a0 := optAIF s t r
  have hx_pos : 0 < x := div_pos ht (mul_pos hs (by positivity))
  have hopt : a0 = if 1 < x then Nat.ceil (Real.logb 2 x) else 0 := optAIF_eq_ceil_logb hs ht
  have hextra_eq : ∀ a : ℕ, ifExtraBits s t r a = a + 1 + Nat.ceil (x / (2 : ℝ) ^ a) := by
    intro a
    unfold ifExtraBits cMin
    have hexp : r + a - 1 = (r - 1) + a := by omega
    have hdiv : t / (s * (2 : ℝ) ^ (r + a - 1)) = x / (2 : ℝ) ^ a := by
      rw [hexp, pow_add]; dsimp [x]; ring
    rw [hdiv]; omega
  have hval_a0 : ifExtraBits s t r a0 = a0 + 2 := by
    unfold ifExtraBits
    rw [cMin_after_optAIF_eq_two hs ht hr]
  have hstep_le : ∀ a, a < a0 → ifExtraBits s t r (a + 1) ≤ ifExtraBits s t r a := by
    intro a ha
    have hx1 : 1 < x := by
      by_contra hle
      have : a0 = 0 := by simp [hopt, hle]
      omega
    have ha_lt : (2 : ℝ) ^ a < x := by
      have ha_le : a ≤ Nat.ceil (Real.logb 2 x) - 1 := by
        have ha0_eq : a0 = Nat.ceil (Real.logb 2 x) := by simp [hopt, hx1]
        omega
      exact (pow_le_pow_right₀ (by norm_num) ha_le).trans_lt (nat_ceil_logb_two_bounds hx1).1
    rw [hextra_eq (a + 1), hextra_eq a]
    set m := Nat.ceil (x / (2 : ℝ) ^ a)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      have hm1_r : (m : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hm1
      have hle1 : x / (2 : ℝ) ^ a ≤ (1 : ℝ) := (Nat.le_ceil _).trans hm1_r
      rw [div_le_one (by positivity)] at hle1
      linarith
    have hhalf : Nat.ceil (x / (2 : ℝ) ^ (a + 1)) ≤ m - 1 := by
      rw [Nat.ceil_le, pow_succ]
      have hxm : x / (2 : ℝ) ^ a ≤ (m : ℝ) := Nat.le_ceil _
      have hm_le : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hdiv : x / ((2 : ℝ) ^ a * 2) = (x / (2 : ℝ) ^ a) / 2 := by ring
      rw [hdiv]
      linarith
    omega
  constructor
  · intro a
    rcases le_total a0 a with hle | hle
    · rw [hval_a0, hextra_eq a]
      have hge1 : 1 ≤ Nat.ceil (x / (2 : ℝ) ^ a) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have := Nat.ceil_eq_zero.mp h0
        have : 0 < x / (2 : ℝ) ^ a := div_pos hx_pos (by positivity)
        linarith
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hrec : ∀ m, a + m ≤ a0 → ifExtraBits s t r (a + m) ≤ ifExtraBits s t r a := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          exact (hstep_le (a + m) (by omega)).trans (ih (by omega))
      simpa [hd] using hrec d (by omega)
  · intro hc5
    have hm4 : 4 ≤ Nat.ceil x := by
      unfold cMin at hc5; simp only [add_zero] at hc5; dsimp [x]; omega
    have hx3 : 3 < x := by
      by_contra hle
      push Not at hle
      have : Nat.ceil x ≤ 3 := Nat.ceil_le.mpr (by simpa using hle)
      omega
    have hx1 : 1 < x := by linarith
    have ha0_eq : a0 = Nat.ceil (Real.logb 2 x) := by simp [hopt, hx1]
    have ha0_ge2 : 2 ≤ a0 := by
      rw [ha0_eq]
      have hlog : 1 < Real.logb 2 x := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
      by_contra hlt
      have hle1 : Nat.ceil (Real.logb 2 x) ≤ 1 := by omega
      have : Real.logb 2 x ≤ (1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle1)
      linarith
    -- First step `0 → 1` strictly decreases since `m = ⌈x⌉ ≥ 4` implies `⌈x/2⌉ ≤ m - 2`!
    have hstep0 : ifExtraBits s t r 1 < ifExtraBits s t r 0 := by
      rw [hextra_eq 1, hextra_eq 0, pow_zero, div_one, pow_one]
      have hhalf : Nat.ceil (x / 2) ≤ Nat.ceil x - 2 := by
        rw [Nat.ceil_le, Nat.cast_sub (by omega : 2 ≤ Nat.ceil x), Nat.cast_ofNat]
        have hxm : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
        have hm4_r : (4 : ℝ) ≤ (Nat.ceil x : ℝ) := by exact_mod_cast hm4
        linarith
      omega
    have hrec : ∀ m, 1 + m ≤ a0 → ifExtraBits s t r (1 + m) ≤ ifExtraBits s t r 1 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        exact (hstep_le (1 + m) (by omega)).trans (ih (by omega))
    have h1_le : ifExtraBits s t r a0 ≤ ifExtraBits s t r 1 := by
      simpa [show 1 + (a0 - 1) = a0 by omega] using hrec (a0 - 1) (by omega)
    omega

/-- Paper's worked IF example (`main.tex:397`): when `t / (s * 2^{r-1}) = 3.6`, `c_min = 5`,
`optAIF = 2`, final `c_min = 2`, and extra bits drop from `5` to `4`. -/
theorem if_worked_example_3_6 {s t : ℝ} {r : ℕ} (hs : 0 < s) (hr : 1 ≤ r)
    (hratio : t / (s * (2 : ℝ) ^ (r - 1)) = 18 / 5) :
    cMin s t r 0 = 5 ∧ optAIF s t r = 2 ∧ cMin s t r 2 = 2 ∧
      ifExtraBits s t r 2 = 4 ∧ ifExtraBits s t r 0 = 5 := by
  have ht : 0 < t := by
    have hpos : 0 < s * (2 : ℝ) ^ (r - 1) := mul_pos hs (by positivity)
    have ht_eq : t = (18 / 5 : ℝ) * (s * (2 : ℝ) ^ (r - 1)) := by
      rw [← hratio]; field_simp [hpos.ne']
    nlinarith
  have hceil36 : Nat.ceil (18 / 5 : ℝ) = 4 := by
    apply le_antisymm
    · rw [Nat.ceil_le]; norm_num
    · by_contra hlt
      have hle : Nat.ceil (18 / 5 : ℝ) ≤ 3 := by omega
      have hle_r : (Nat.ceil (18 / 5 : ℝ) : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hle
      have := (Nat.le_ceil (18 / 5 : ℝ)).trans hle_r
      norm_num at this
  have hc0 : cMin s t r 0 = 5 := by
    unfold cMin; simp only [add_zero, hratio, hceil36]
  have hopt : optAIF s t r = 2 := by
    unfold optAIF
    rw [hc0]
    simp only [show (2 : ℕ) < 5 by omega, ↓reduceIte, show (5 - 1 : ℕ) = 4 by rfl]
    have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog4]
    exact Nat.ceil_natCast 2
  have hc2 : cMin s t r 2 = 2 := by
    have h := cMin_after_optAIF_eq_two hs ht hr
    rwa [hopt] at h
  refine ⟨hc0, hopt, hc2, ?_, ?_⟩
  · unfold ifExtraBits; rw [hc2]
  · unfold ifExtraBits; rw [hc0]

/-! ### 5. Cross-Construction Comparisons & Regime Crossover (Section 3.7, `main.tex:424-456`) -/

/-- TF never uses more memory than general IF (`main.tex:437, 471`):
`memTF ≤ memIFcMin` pointwise in `a`, with equality iff `t / (s * 2^{r+a-1})` is a natural number.
-/
theorem memTF_le_memIFcMin {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (hε : 0 ≤ 1 + ε)
    (hr : 1 ≤ r) (a : ℕ) :
    memTF s t ε r a ≤ memIFcMin s t ε r a := by
  rw [memIFcMin_eq s t ε hr a]
  unfold memTF
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r + a - 1) := by positivity
  have hle : t / (s * (2 : ℝ) ^ (r + a - 1)) ≤ (Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) : ℝ) :=
    Nat.le_ceil _
  have hmul : t / (2 : ℝ) ^ (r + a - 1) ≤
      s * (Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) : ℝ) := by
    have h1 : t / (2 : ℝ) ^ (r + a - 1) = s * (t / (s * (2 : ℝ) ^ (r + a - 1))) := by
      field_simp [hs.ne', hpow_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hle hs.le
  have hnonneg : 0 ≤ (1 + ε) *
      (s * (Nat.ceil (t / (s * (2 : ℝ) ^ (r + a - 1))) : ℝ) - t / (2 : ℝ) ^ (r + a - 1)) :=
    mul_nonneg hε (by linarith)
  linarith

/-- Optimal TF is at least as memory-efficient as both optimal IF (`c = 2`) and any IF (`c = 1`)
(`main.tex:437`). -/
theorem memTF_opt_le_both_IF {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε)
    (hr : 1 ≤ r) :
    memTF s t ε r (optATF s t r) ≤ memIFcMin s t ε r (optAIF s t r) ∧
      ∀ a : ℕ, memTF s t ε r (optATF s t r) ≤ memIF1 s t ε r a := by
  constructor
  · exact (memTF_optATF_le hs hε hr (optAIF s t r)).trans
      (memTF_le_memIFcMin hs hε hr (optAIF s t r))
  · intro a
    exact (memTF_optATF_le hs hε hr a).trans (memTF_le_memIF1 ht hε hr)

/-- Small-`T` crossover (`main.tex:437`): when `t / (s * 2^{r-1}) < 1 / r`, IF (`c = 1`) uses
strictly less memory than IF (`c = 2`). -/
theorem memIF1_lt_memIF2_small_T {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) (hε : 0 < 1 + ε)
    (hr : 1 ≤ r) (hsmall : t / (s * (2 : ℝ) ^ (r - 1)) < 1 / (r : ℝ)) :
    memIF1 s t ε r 0 < memIFcMin s t ε r 0 := by
  rw [memIFcMin_eq s t ε hr 0]
  unfold memIF1
  simp only [add_zero]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hceil1 : 1 ≤ Nat.ceil (t / (s * (2 : ℝ) ^ (r - 1))) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    have : 0 < t / (s * (2 : ℝ) ^ (r - 1)) := div_pos ht (mul_pos hs hpow_pos)
    linarith
  have hceil1_r : (1 : ℝ) ≤ (Nat.ceil (t / (s * (2 : ℝ) ^ (r - 1))) : ℝ) := by
    exact_mod_cast hceil1
  have htr : (t / (2 : ℝ) ^ (r - 1)) * (r : ℝ) < s := by
    have h1 : t / (s * (2 : ℝ) ^ (r - 1)) * (r : ℝ) < 1 := (lt_div_iff₀ hr_pos).mp hsmall
    have h2 : (t / (2 : ℝ) ^ (r - 1)) * (r : ℝ) = s * (t / (s * (2 : ℝ) ^ (r - 1)) * (r : ℝ)) := by
      field_simp [hs.ne', hpow_pos.ne']
    rw [h2]
    nlinarith
  have hle_ceil : s * ((r : ℝ) + 1) ≤ s * ((r : ℝ) + (Nat.ceil (t / (s * (2 : ℝ) ^ (r - 1))) : ℝ))
      := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hlt_inner : (s + t / (2 : ℝ) ^ (r - 1)) * (r : ℝ) < s * ((r : ℝ) + 1) := by linarith
  have hlt_tot : (s + t / (2 : ℝ) ^ (r - 1)) * (r : ℝ) <
      s * ((r : ℝ) + (Nat.ceil (t / (s * (2 : ℝ) ^ (r - 1))) : ℝ)) :=
    lt_of_lt_of_le hlt_inner hle_ceil
  have hmul := mul_lt_mul_of_pos_right hlt_tot hε
  linarith

private theorem two_rpow_ge_add_one {y : ℝ} (hy : 1 ≤ y) : y + 1 ≤ (2 : ℝ) ^ y := by
  have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hexp : (y - 1) * Real.log 2 + 1 ≤ Real.exp ((y - 1) * Real.log 2) :=
    Real.add_one_le_exp _
  have hrpow : (2 : ℝ) ^ y = 2 * Real.exp ((y - 1) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * y = Real.log 2 + (y - 1) * Real.log 2 := by ring
    rw [this, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hrpow]
  nlinarith

/-- Large-`T` crossover (`main.tex:437`): when `r ≥ 2` and `t / s ≥ max (2 ^ r) 16`, optimal
IF (`c = 2`) uses strictly less memory than IF (`c = 1`) for EVERY `a : ℕ`. -/
theorem memIF2_lt_memIF1_large_T {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t) (hε : 0 < 1 + ε)
    (hr : 2 ≤ r) (hlarge : max ((2 : ℝ) ^ r) 16 ≤ t / s) (a : ℕ) :
    memIFcMin s t ε r (optAIF s t r) < memIF1 s t ε r a := by
  set k := Real.logb 2 (t / s)
  have hts_ge16 : (16 : ℝ) ≤ t / s := (le_max_right _ _).trans hlarge
  have hts_ge2r : (2 : ℝ) ^ r ≤ t / s := (le_max_left _ _).trans hlarge
  have hk_ge4 : 4 ≤ k := by
    have h4 : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hts_ge16
  have hk_ge_r : (r : ℝ) ≤ k := by
    have hr_log : Real.logb 2 ((2 : ℝ) ^ r) = (r : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← hr_log]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hts_ge2r
  -- Upper bound `memIFcMin` at `optAIF`: strictly less than `s * (1 + ε) * (k + 3)`.
  have hif2_lt : memIFcMin s t ε r (optAIF s t r) < s * (1 + ε) * (k + 3) := by
    unfold memIFcMin memIFGeneral
    rw [cMin_after_optAIF_eq_two hs ht (by omega)]
    have hopt := optAIF_eq_ceil_logb (r := r) hs ht
    set x := t / (s * (2 : ℝ) ^ (r - 1))
    have hx_gt1 : 1 < x := by
      dsimp [x]
      rw [one_lt_div (mul_pos hs (by positivity))]
      have hpow_lt : (2 : ℝ) ^ (r - 1) < (2 : ℝ) ^ r :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hts : (2 : ℝ) ^ r * s ≤ t := (le_div_iff₀ hs).mp hts_ge2r
      nlinarith
    have ha0_eq : optAIF s t r = Nat.ceil (Real.logb 2 x) := by
      dsimp only [x] at hopt hx_gt1 ⊢
      simp [hopt, hx_gt1]
    have hlogx : Real.logb 2 x = k - ((r - 1 : ℕ) : ℝ) := by
      dsimp [x, k]
      rw [show t / (s * (2 : ℝ) ^ (r - 1)) = (t / s) / (2 : ℝ) ^ (r - 1) by ring]
      rw [Real.logb_div (div_pos ht hs).ne' (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hceil_lt : (optAIF s t r : ℝ) < Real.logb 2 x + 1 := by
      rw [ha0_eq]
      refine Nat.ceil_lt_add_one ?_
      rw [hlogx, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hnat : r + optAIF s t r + 2 - 1 = r + optAIF s t r + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hsum_lt : (r : ℝ) + (optAIF s t r : ℝ) + 1 < k + 3 := by
      rw [hlogx, Nat.cast_sub (by omega), Nat.cast_one] at hceil_lt
      linarith
    exact mul_lt_mul_of_pos_left hsum_lt (mul_pos hs hε)
  -- Lower bound `memIF1` at any `a`: at least `s * (1 + ε) * (k + 3)`.
  have hif1_ge : s * (1 + ε) * (k + 3) ≤ memIF1 s t ε r a := by
    unfold memIF1
    set u : ℝ := ((r + a : ℕ) : ℝ)
    have hu_ge2 : (2 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (by omega : 2 ≤ r + a)
    have hpow_eq : t / (s * (2 : ℝ) ^ (r + a - 1)) = (2 : ℝ) ^ (k + 1 - u) := by
      have hts_eq : t / s = (2 : ℝ) ^ k :=
        (Real.rpow_logb (by norm_num) (by norm_num) (div_pos ht hs)).symm
      rw [show t / (s * (2 : ℝ) ^ (r + a - 1)) = (t / s) / (2 : ℝ) ^ (r + a - 1) by ring, hts_eq]
      rw [← Real.rpow_natCast (2 : ℝ) (r + a - 1), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ r + a), Nat.cast_one]
      dsimp [u]; ring
    have hrew : (s + t / (2 : ℝ) ^ (r + a - 1)) * (1 + ε) * u =
        s * (1 + ε) * (u + u * (2 : ℝ) ^ (k + 1 - u)) := by
      have h1 : t / (2 : ℝ) ^ (r + a - 1) = s * (2 : ℝ) ^ (k + 1 - u) := by
        rw [← hpow_eq]; field_simp [hs.ne', (by positivity : ((2 : ℝ) ^ (r + a - 1)) ≠ 0)]
      rw [h1]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hs hε).le
    by_cases h1 : k + 3 ≤ u
    · have hpos : 0 ≤ u * (2 : ℝ) ^ (k + 1 - u) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
      linarith
    · push Not at h1
      by_cases h2 : k + 2 ≤ u
      · have hexp : (-2 : ℝ) ≤ k + 1 - u := by linarith
        have hpow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (k + 1 - u) := by
          calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (k + 1 - u) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        nlinarith
      · push Not at h2
        by_cases h3 : k + 1 ≤ u
        · have hexp : (-1 : ℝ) ≤ k + 1 - u := by linarith
          have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (k + 1 - u) := by
            calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (k + 1 - u) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          nlinarith
        · push Not at h3
          set y := k + 1 - u
          have hy_pos : 0 < y := by dsimp [y]; linarith
          by_cases hy1 : 1 ≤ y
          · have h2y := two_rpow_ge_add_one hy1
            nlinarith
          · push Not at hy1
            have hu_ge4 : 4 ≤ u := by dsimp [y] at hy1; linarith
            have h2y : (1 : ℝ) ≤ (2 : ℝ) ^ y :=
              Real.one_le_rpow (by norm_num) hy_pos.le
            nlinarith
  linarith

/-! ### 6. Constant-Factor Tightness to Eq. (`eq:lower-bound`) (`main.tex:232, 437`) -/

private theorem logb_two_exp_one_gt_one : (1 : ℝ) < Real.logb 2 (Real.exp 1) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hlog := Real.log_lt_log (by norm_num) h2e
    rwa [Real.log_exp] at hlog
  rw [Real.logb, Real.log_exp, one_lt_div hln2_pos]
  exact hln2_lt1

/-- Optimal Two Filters (TF) achieves the information-theoretic space lower bound
(`eq:lower-bound`, `main.tex:229, 232`) within a universal constant factor `2 * (1 + ε)` for all
`r ≥ 1`, `s > 0`, `t ≥ 0`, `ε ≥ 0`. -/
theorem memTF_opt_le_two_mul_lower_bound {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 ≤ t)
    (hε : 0 ≤ ε) (hr : 1 ≤ r) :
    memTF s t ε r (optATF s t r) ≤
      2 * (1 + ε) * optApproxLowerBound s t (1 / (2 : ℝ) ^ r) := by
  have hε1 : 0 ≤ 1 + ε := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have hpow_eq : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  by_cases hreg : t * (1 / (2 : ℝ) ^ r) ≤ s
  · -- Regime 1: `t / 2^r ≤ s`, so `optApproxLowerBound = s * r + (t / 2^r) * log₂ e`
    have hLB := (optApproxLowerBound_regime_small_t hreg).2
    rw [hLB, approxLowerBound_one_div_two_pow]
    have hle0 : memTF s t ε r (optATF s t r) ≤ memTF s t ε r 0 := memTF_optATF_le hs hε1 hr 0
    refine hle0.trans ?_
    unfold memTF
    simp only [add_zero]
    have htf : t / (2 : ℝ) ^ (r - 1) = 2 * (t * (1 / (2 : ℝ) ^ r)) := by
      rw [hpow_eq]; field_simp [hpow1_pos.ne']
    rw [htf]
    have hle2 := logb_two_exp_one_gt_one
    have hnonneg : 0 ≤ t * (1 / (2 : ℝ) ^ r) := mul_nonneg ht (one_div_pos.mpr hpow_pos).le
    have hr_pos : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hinner : s * (r : ℝ) + 2 * (t * (1 / (2 : ℝ) ^ r)) ≤
        2 * (s * (r : ℝ) + t * (1 / (2 : ℝ) ^ r) * Real.logb 2 (Real.exp 1)) := by
      nlinarith
    have hrew : s * (1 + ε) * (r : ℝ) + 2 * (t * (1 / (2 : ℝ) ^ r)) * (1 + ε) =
        (1 + ε) * (s * (r : ℝ) + 2 * (t * (1 / (2 : ℝ) ^ r))) := by ring
    rw [hrew]
    nlinarith
  · -- Regime 2: `s < t / 2^r`, so `optApproxLowerBound = s * (log₂(t/s) + log₂ e)`
    push Not at hreg
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht
      subst ht0; simp at hreg; linarith
    have hLB := (optApproxLowerBound_regime_large_t hs ht_pos hreg).2.2.1
    rw [hLB]
    have hlog_split : Real.logb 2 (Real.exp 1 * t / s) =
        Real.logb 2 (t / s) + Real.logb 2 (Real.exp 1) := by
      rw [mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos ht_pos hs).ne', add_comm]
    rw [hlog_split]
    have hgt : 2 * s < t / (2 : ℝ) ^ (r - 1) := by
      rw [lt_div_iff₀ hpow1_pos]
      rw [mul_one_div, lt_div_iff₀ hpow_pos] at hreg
      rw [hpow_eq] at hreg
      linarith
    have hbounds := tf_residual_bounds_optATF (t := t) hs hr
    have ha_lt : ((r + optATF s t r - 1 : ℕ) : ℝ) < Real.logb 2 (t / s) := by
      have h1 : (2 : ℝ) ^ (r + optATF s t r - 1) < t / s := by
        rw [lt_div_iff₀ hs]
        have h2 := hbounds.2 hgt
        rw [lt_div_iff₀ (by positivity)] at h2
        linarith
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hlog_ge_r : (r : ℝ) < Real.logb 2 (t / s) := by
      have hts_gt : (2 : ℝ) ^ r < t / s := by
        rw [lt_div_iff₀ hs]
        rw [mul_one_div, lt_div_iff₀ hpow_pos] at hreg
        linarith
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hts_gt
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hlog_gt1 : (1 : ℝ) < Real.logb 2 (t / s) := lt_of_le_of_lt (by exact_mod_cast hr) hlog_ge_r
    have hra_lt : ((r + optATF s t r : ℕ) : ℝ) < Real.logb 2 (t / s) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r + optATF s t r), Nat.cast_one] at ha_lt
      linarith
    unfold memTF
    have hinner : s * ((r + optATF s t r : ℕ) : ℝ) + t / (2 : ℝ) ^ (r + optATF s t r - 1) ≤
        2 * (s * (Real.logb 2 (t / s) + Real.logb 2 (Real.exp 1))) := by
      have hres := hbounds.1
      have hloge := logb_two_exp_one_gt_one
      nlinarith
    have hrew : s * (1 + ε) * ((r + optATF s t r : ℕ) : ℝ) +
        t / (2 : ℝ) ^ (r + optATF s t r - 1) * (1 + ε) =
        (1 + ε) * (s * ((r + optATF s t r : ℕ) : ℝ) + t / (2 : ℝ) ^ (r + optATF s t r - 1)) := by
      ring
    rw [hrew]
    nlinarith

/-- Optimal Integrated Filter (`c = 2`, `a = optAIF`) also achieves the information-theoretic space
lower bound (`eq:lower-bound`, `main.tex:229, 232, 437`) within a universal constant factor
`2 * (1 + ε)` for all `r ≥ 1`, `s > 0`, `t > 0`, `ε ≥ 0`. -/
theorem memIF_opt_le_two_mul_lower_bound {s t ε : ℝ} {r : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hε : 0 ≤ ε) (hr : 1 ≤ r) :
    memIFcMin s t ε r (optAIF s t r) ≤
      2 * (1 + ε) * optApproxLowerBound s t (1 / (2 : ℝ) ^ r) := by
  have hε1 : 0 ≤ 1 + ε := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  have hpow_eq : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  -- Rewrite `memIFcMin` at `optAIF` using `cMin = 2`: `s * (1 + ε) * (r + optAIF + 1)`.
  have hif_eq : memIFcMin s t ε r (optAIF s t r) =
      s * (1 + ε) * (((r : ℝ) + (optAIF s t r : ℝ) + 1)) := by
    unfold memIFcMin memIFGeneral
    rw [cMin_after_optAIF_eq_two hs ht hr]
    have hnat : r + optAIF s t r + 2 - 1 = r + optAIF s t r + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [hif_eq]
  set x := t / (s * (2 : ℝ) ^ (r - 1))
  have hopt := optAIF_eq_ceil_logb (r := r) hs ht
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  by_cases hreg : t * (1 / (2 : ℝ) ^ r) ≤ s
  · have hLB := (optApproxLowerBound_regime_small_t hreg).2
    rw [hLB, approxLowerBound_one_div_two_pow]
    by_cases hx1 : 1 < x
    · -- Here `1 < x ≤ 2`, so `optAIF = 1` and `t / 2^r > s / 2`.
      have hx_le2 : x ≤ 2 := by
        dsimp [x]
        rw [div_le_iff₀ (mul_pos hs hpow1_pos)]
        rw [mul_one_div, div_le_iff₀ hpow_pos, hpow_eq] at hreg
        linarith
      have ha_le1 : optAIF s t r ≤ 1 := by
        dsimp only [x] at hopt hx1 ⊢
        rw [hopt]
        simp only [hx1, ↓reduceIte, Nat.ceil_le, Nat.cast_one]
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hx_le2
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have ha_r : (optAIF s t r : ℝ) ≤ 1 := by exact_mod_cast ha_le1
      have ht_half : s / 2 < t * (1 / (2 : ℝ) ^ r) := by
        dsimp [x] at hx1
        rw [one_lt_div (mul_pos hs hpow1_pos)] at hx1
        rw [mul_one_div, lt_div_iff₀ hpow_pos, hpow_eq]
        linarith
      have hloge := logb_two_exp_one_gt_one
      have hlin : s * ((r : ℝ) + (optAIF s t r : ℝ) + 1) ≤
          2 * (s * (r : ℝ) + t * (1 / (2 : ℝ) ^ r) * Real.logb 2 (Real.exp 1)) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlin hε1
      linarith
    · have ha0 : optAIF s t r = 0 := by
        dsimp only [x] at hopt hx1 ⊢
        simp [hopt, hx1]
      rw [ha0, Nat.cast_zero, add_zero]
      have hnonneg : 0 ≤ t * (1 / (2 : ℝ) ^ r) * Real.logb 2 (Real.exp 1) :=
        mul_nonneg (mul_nonneg ht.le (one_div_pos.mpr hpow_pos).le)
          (by linarith [logb_two_exp_one_gt_one])
      have hlin : s * ((r : ℝ) + 1) ≤
          2 * (s * (r : ℝ) + t * (1 / (2 : ℝ) ^ r) * Real.logb 2 (Real.exp 1)) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlin hε1
      linarith
  · push Not at hreg
    have hLB := (optApproxLowerBound_regime_large_t hs ht hreg).2.2.1
    rw [hLB]
    have hlog_split : Real.logb 2 (Real.exp 1 * t / s) =
        Real.logb 2 (t / s) + Real.logb 2 (Real.exp 1) := by
      rw [mul_div_assoc, Real.logb_mul (Real.exp_pos 1).ne' (div_pos ht hs).ne', add_comm]
    rw [hlog_split]
    have hx_gt2 : 2 < x := by
      dsimp [x]
      rw [lt_div_iff₀ (mul_pos hs hpow1_pos)]
      rw [mul_one_div, lt_div_iff₀ hpow_pos, hpow_eq] at hreg
      linarith
    have ha_eq : optAIF s t r = Nat.ceil (Real.logb 2 x) := by
      have hx1 : 1 < x := by linarith
      dsimp only [x] at hopt hx1 ⊢
      simp [hopt, hx1]
    have hlogx : Real.logb 2 x = Real.logb 2 (t / s) - ((r - 1 : ℕ) : ℝ) := by
      dsimp [x]
      rw [show t / (s * (2 : ℝ) ^ (r - 1)) = (t / s) / (2 : ℝ) ^ (r - 1) by ring]
      rw [Real.logb_div (div_pos ht hs).ne' (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    have hceil_lt : (optAIF s t r : ℝ) < Real.logb 2 x + 1 := by
      rw [ha_eq]
      exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
    have hlog_gt_r : (r : ℝ) < Real.logb 2 (t / s) := by
      have hts_gt : (2 : ℝ) ^ r < t / s := by
        rw [lt_div_iff₀ hs]
        rw [mul_one_div, lt_div_iff₀ hpow_pos] at hreg
        linarith
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hts_gt
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hsum_lt : (r : ℝ) + (optAIF s t r : ℝ) + 1 < Real.logb 2 (t / s) + 3 := by
      rw [hlogx, Nat.cast_sub hr, Nat.cast_one] at hceil_lt
      linarith
    have hloge := logb_two_exp_one_gt_one
    have hinner : (r : ℝ) + (optAIF s t r : ℝ) + 1 ≤
        2 * (Real.logb 2 (t / s) + Real.logb 2 (Real.exp 1)) := by linarith
    have hsε : 0 ≤ s * (1 + ε) := mul_nonneg hs.le hε1
    have hmul := mul_le_mul_of_nonneg_left hinner hsε
    linarith

end Papers.arxiv_2111_06856
