module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "The gamma function and a
   certain sequence of differences", arXiv:2106.01983 (v1), https://arxiv.org/abs/2106.01983.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Harmonic-Root Sums, Gordon's Trigamma Bounds, and Concavity Threshold Estimates

This module establishes the finite-sum and harmonic/Euler–Mascheroni identities from Section 2 of
David E. Radford, *"The gamma function and a certain sequence of differences"*
(`arXiv:2106.01983v1`), Gordon's two-sided rational inequalities for the trigamma function
$\psi'(x)$ and the resulting asymptotic behavior of $x^2 \psi'(x) - x$ from Section 3, the
turning-point and root localization of the auxiliary concavity function
$D(x) = \frac{3x - 1}{6} - (\ln(1 + x))^2$ from Section 4, and a continuous analytical
Stirling–digamma bound proving
$x(\psi'(x) - 1/x^2) + (1 - \psi(x + 1) + \ln \Gamma(x + 1) / x)^2 < 1$ across $[1, 18]$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_01983.sum_Icc_add_sub_eq`: finite-difference summation identity converting
  $\sum_{n=1}^N (a_{m+n} - a_n)$ into $\sum_{\ell=1}^m (a_{N+\ell} - a_\ell)$.
* `Papers.arxiv_2106_01983.eulerUpperSeq`, `Papers.arxiv_2106_01983.sum_Icc_eulerUpperSeq_eq`:
  the descending Euler–Mascheroni upper sequence $C_n = \sum_{j=1}^n \frac{1}{j} - \ln n$, its
  strict antitonicity and convergence to $\gamma$, and its prefix-sum formula in terms of
  $\ln(m!)$.
* `Papers.arxiv_2106_01983.harmonicRootDiff`,
  `Papers.arxiv_2106_01983.div_sum_Icc_eulerUpperSeq_sub_log_eq`,
  `Papers.arxiv_2106_01983.harmonicRootDiff_eq_eulerUpperSeq_add`,
  `Papers.arxiv_2106_01983.harmonicRootDiff_succ`: the sequence
  $D_m = \sum_{j=1}^m \frac{1}{j} - \ln((m!)^{1/m})$ and its algebraic and recurrence formulas.
* `Papers.arxiv_2106_01983.gordon_trigamma_lower`,
  `Papers.arxiv_2106_01983.gordon_trigamma_upper`,
  `Papers.arxiv_2106_01983.half_add_lt_sq_mul_deriv_digamma_sub`,
  `Papers.arxiv_2106_01983.sq_mul_deriv_digamma_sub_lt_half_add`,
  `Papers.arxiv_2106_01983.tendsto_sq_mul_deriv_digamma_sub`: Gordon's trigamma bounds on
  $(0, \infty)$ and the resulting sandwich and limit $\lim_{x \to \infty} (x^2 \psi'(x) - x) = 1/2$.
* `Papers.arxiv_2106_01983.concavityAux`, `Papers.arxiv_2106_01983.concavityTurningPoint`,
  `Papers.arxiv_2106_01983.concavityThreshold`,
  `Papers.arxiv_2106_01983.concavityTurningPoint_bounds_five_dec`,
  `Papers.arxiv_2106_01983.concavityThreshold_bounds_five_dec`,
  `Papers.arxiv_2106_01983.concavityAux_pos_of_gt`: derivatives, unique turning point
  $a \in (7.61316, 7.61317)$, and unique root $c \in (17.11650, 17.11651)$ of
  $D(x) = \frac{3x - 1}{6} - (\ln(1 + x))^2$.
* `Papers.arxiv_2106_01983.log_sub_lt_digamma`,
  `Papers.arxiv_2106_01983.trigamma_digamma_deficit_lt_one`: continuous Stirling–digamma lower
  bound for $\psi(y)$ and the strict inequality
  $x(\psi'(x) - 1/x^2) + (1 - \psi(x + 1) + \ln \Gamma(x + 1) / x)^2 < 1$ on $[1, 18]$.

## Source correspondence

* Section 2, `` (lines 182–188): `sum_Icc_add_sub_eq`.
* Section 2 (lines 200–208): `eulerUpperSeq`, `strictAntiOn_eulerUpperSeq`, `eulerUpperSeq_pos`,
  `tendsto_eulerUpperSeq`, `sum_Icc_sum_Icc_inv_eq`, `sum_Icc_sum_Icc_inv_eq_sub_eulerUpperSeq`.
* Section 2, `` (lines 217–227): `sum_Icc_sum_Icc_le_inv_eq`,
  `sum_Icc_eulerUpperSeq_eq`.
* Section 2 (lines 230–239): `harmonicRootDiff`, `harmonicRootDiff_eq_sub_div`,
  `div_sum_Icc_eulerUpperSeq_sub_log_eq`, `harmonicRootDiff_eq_eulerUpperSeq_add`,
  `harmonicRootDiff_succ`.
* Section 3, `` and Gordon's trigamma bounds (lines 266–280):
  `gordon_trigamma_lower`, `gordon_trigamma_upper`, `half_add_lt_sq_mul_deriv_digamma_sub`,
  `sq_mul_deriv_digamma_sub_lt_half_add`, `tendsto_sq_mul_deriv_digamma_sub`.
* Section 4 (lines 313, 326): `concavityAux`, `deriv_concavityAux`, `deriv2_concavityAux`,
  `strictAntiOn_deriv_concavityAux`, `strictMonoOn_deriv_concavityAux`,
  `existsUnique_turningPoint_concavityAux`, `concavityTurningPoint`,
  `seven_lt_concavityTurningPoint_lt_eight`, `concavityTurningPoint_bounds_five_dec`,
  `concavityAux_seventeen_neg`, `concavityAux_eighteen_pos`, `existsUnique_root_concavityAux`,
  `concavityThreshold`, `seventeen_lt_concavityThreshold_lt_eighteen`,
  `concavityThreshold_bounds_five_dec`, `concavityAux_pos_of_gt`.
* Section 4 / Section 5 analytical bridge on $[1, 18]$ (lines 331–333, 350–352):
  `log_sub_lt_digamma`, `trigamma_digamma_deficit_lt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2106_01983

/-! ### Section 2: Finite-sum identities and Euler–Mascheroni / harmonic-root sequences -/

/-- For any real sequence `a` and integers `1 ≤ m ≤ N`, the sum of shifted differences
`∑_{n=1}^N (a_{m+n} - a_n)` equals `∑_{l=1}^m (a_{N+l} - a_l)`. -/
theorem sum_Icc_add_sub_eq (a : ℕ → ℝ) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (a (m + n) - a n) = ∑ l ∈ Finset.Icc 1 m, (a (N + l) - a l) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmN
  clear hm hmN
  induction d with
  | zero => simp
  | succ d ih =>
    have htop : 1 ≤ k + 1 + d + 1 := by omega
    rw [show k + 1 + (d + 1) = k + 1 + d + 1 by omega, Finset.sum_Icc_succ_top htop, ih]
    have hstep (c r : ℕ) :
        (∑ l ∈ Finset.Icc 1 (r + 1), a (c + 1 + l)) - ∑ l ∈ Finset.Icc 1 (r + 1), a (c + l) =
          a (c + 1 + (r + 1)) - a (c + 1) := by
      induction r with
      | zero => simp
      | succ r ihr =>
        have hr : 1 ≤ r + 1 + 1 := by omega
        rw [Finset.sum_Icc_succ_top hr, Finset.sum_Icc_succ_top hr,
          show c + (r + 1 + 1) = c + 1 + (r + 1) by omega]
        linarith [ihr]
    have hk := hstep (k + 1 + d) k
    rw [show k + 1 + d + 1 + (k + 1) = k + 1 + (k + 1 + d + 1) by omega] at hk
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at *; linarith

/-- The finite sum `∑_{j=1}^n 1 / j` over `Finset.Icc 1 n` equals `(harmonic n : ℝ)`. -/
theorem sum_Icc_one_div_eq_harmonic (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, one_div]

/-- The finite sum of logarithms `∑_{l=1}^m log l` equals `log (m!)` for every `m : ℕ`. -/
theorem sum_Icc_log_eq_log_factorial (m : ℕ) :
    (∑ l ∈ Finset.Icc 1 m, Real.log (l : ℝ)) = Real.log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]; ring

/-- The upper Euler–Mascheroni approximation sequence `C_n = ∑_{j=1}^n (1 / j) - log n`. -/
def eulerUpperSeq (n : ℕ) : ℝ := (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) - Real.log (n : ℝ)

/-- Definitional unfolding of `eulerUpperSeq`. -/
theorem eulerUpperSeq_def (n : ℕ) :
    eulerUpperSeq n = (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) - Real.log (n : ℝ) := by rfl

/-- At `n = 1`, `eulerUpperSeq 1 = 1`. -/
@[simp, grind =]
theorem eulerUpperSeq_one : eulerUpperSeq 1 = 1 := by simp [eulerUpperSeq_def]

/-- Expression of `eulerUpperSeq n` in terms of `harmonic n` and `Real.log n`. -/
theorem eulerUpperSeq_eq_harmonic_sub_log (n : ℕ) :
    eulerUpperSeq n = (harmonic n : ℝ) - Real.log (n : ℝ) := by
  rw [eulerUpperSeq_def, sum_Icc_one_div_eq_harmonic]

/-- For `1 ≤ n`, `eulerUpperSeq n` agrees with `Real.eulerMascheroniSeq' n`. -/
theorem eulerUpperSeq_eq_eulerMascheroniSeq' {n : ℕ} (hn : 1 ≤ n) :
    eulerUpperSeq n = Real.eulerMascheroniSeq' n := by
  rw [eulerUpperSeq_eq_harmonic_sub_log, Real.eulerMascheroniSeq']
  split_ifs with h
  · exact absurd h (Nat.one_le_iff_ne_zero.mp hn)
  · rfl

/-- `eulerUpperSeq` is strictly decreasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_eulerUpperSeq : StrictAntiOn eulerUpperSeq (Set.Ici 1) := fun _ ha _ hb hab ↦
  eulerUpperSeq_eq_eulerMascheroniSeq' ha ▸ eulerUpperSeq_eq_eulerMascheroniSeq' hb ▸
    Real.strictAnti_eulerMascheroniSeq' hab

/-- Every term `eulerUpperSeq n` with `1 ≤ n` strictly exceeds the Euler–Mascheroni constant `γ`. -/
theorem eulerUpperSeq_gt_eulerMascheroniConstant {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant < eulerUpperSeq n :=
  eulerUpperSeq_eq_eulerMascheroniSeq' hn ▸ Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n

/-- Every term `eulerUpperSeq n` with `1 ≤ n` is strictly positive. -/
theorem eulerUpperSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < eulerUpperSeq n :=
  lt_trans (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) Real.one_half_lt_eulerMascheroniConstant)
    (eulerUpperSeq_gt_eulerMascheroniConstant hn)

/-- `eulerUpperSeq n` converges to `Real.eulerMascheroniConstant` as `n → ∞`. -/
theorem tendsto_eulerUpperSeq :
    Filter.Tendsto eulerUpperSeq Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [← eulerUpperSeq_eq_harmonic_sub_log] using Real.tendsto_harmonic_sub_log

/-- Upper-triangular reciprocal double-sum identity:
`∑_{l=1}^m ∑_{j=l+1}^m (1 / j) = m - ∑_{j=1}^m (1 / j)`. -/
theorem sum_Icc_sum_Icc_inv_eq (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ)) =
      (m : ℝ) - ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
      Finset.Icc_eq_empty (by omega : ¬ m + 1 + 1 ≤ m + 1), Finset.sum_empty, add_zero]
    have hinner : ∑ l ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc (l + 1) (m + 1), 1 / (j : ℝ)) =
        (∑ l ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ)) +
          (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
      calc ∑ l ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc (l + 1) (m + 1), 1 / (j : ℝ))
          = ∑ l ∈ Finset.Icc 1 m,
              ((∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun l hl ↦
              Finset.sum_Icc_succ_top (Nat.succ_le_succ (Finset.mem_Icc.mp hl).2) _
        _ = (∑ l ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ)) +
              (m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hinner, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1 ⊢; field_simp [hm1]; ring

/-- Rewriting `∑_{l=1}^m ∑_{j=l+1}^m (1 / j)` in terms of `eulerUpperSeq m` and `log m`. -/
theorem sum_Icc_sum_Icc_inv_eq_sub_eulerUpperSeq (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ)) =
      (m : ℝ) - eulerUpperSeq m - Real.log (m : ℝ) := by
  rw [sum_Icc_sum_Icc_inv_eq, eulerUpperSeq_def]; ring

/-- Lower-triangular reciprocal double-sum identity:
`∑_{l=1}^m ∑_{j=1}^l (1 / j) = (m + 1) * ∑_{j=1}^m (1 / j) - m`. -/
theorem sum_Icc_sum_Icc_le_inv_eq (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc 1 l, 1 / (j : ℝ)) =
      ((m : ℝ) + 1) * (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ)) - (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hm1]; ring

/-- Prefix-sum identity for `eulerUpperSeq`:
`∑_{l=1}^m C_l = (m + 1) * (C_{m+1} + log (m + 1) - 1) - log (m!)` for all `m : ℕ`. -/
theorem sum_Icc_eulerUpperSeq_eq (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, eulerUpperSeq l =
      ((m : ℝ) + 1) * (eulerUpperSeq (m + 1) + Real.log ((m : ℝ) + 1) - 1) -
        Real.log (m.factorial : ℝ) := by
  simp only [eulerUpperSeq_def]
  rw [Finset.sum_sub_distrib, sum_Icc_sum_Icc_le_inv_eq, sum_Icc_log_eq_log_factorial,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.cast_add, Nat.cast_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]; ring

/-- The sequence `D_m = ∑_{j=1}^m (1 / j) - log ((m!) ^ (1 / m))`. -/
def harmonicRootDiff (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ)) - Real.log ((m.factorial : ℝ) ^ (1 / (m : ℝ)))

/-- Definitional unfolding of `harmonicRootDiff`. -/
theorem harmonicRootDiff_def (m : ℕ) :
    harmonicRootDiff m =
      (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ)) - Real.log ((m.factorial : ℝ) ^ (1 / (m : ℝ))) := by
  rfl

/-- At `m = 1`, `harmonicRootDiff 1 = 1`. -/
@[simp, grind =]
theorem harmonicRootDiff_one : harmonicRootDiff 1 = 1 := by simp [harmonicRootDiff_def]

/-- For `1 ≤ m`, `harmonicRootDiff m = ∑_{j=1}^m (1 / j) - log (m!) / m`. -/
theorem harmonicRootDiff_eq_sub_div {m : ℕ} (hm : 1 ≤ m) :
    harmonicRootDiff m =
      (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ)) - Real.log (m.factorial : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hlog :
      Real.log ((m.factorial : ℝ) ^ (1 / (m : ℝ))) = Real.log (m.factorial : ℝ) / (m : ℝ) := by
    rw [eq_div_iff hm_ne, Real.log_rpow (Nat.cast_pos.mpr m.factorial_pos)]; field_simp [hm_ne]
  rw [harmonicRootDiff_def, hlog]

/-- Algebraic identity relating `(∑_{l=1}^{m-1} C_l - log m) / m` to `harmonicRootDiff m - 1`
for `1 ≤ m`. -/
theorem div_sum_Icc_eulerUpperSeq_sub_log_eq {m : ℕ} (hm : 1 ≤ m) :
    ((∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) - Real.log (m : ℝ)) / (m : ℝ) =
      harmonicRootDiff m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, sum_Icc_eulerUpperSeq_eq k, harmonicRootDiff_eq_sub_div (by omega),
    eulerUpperSeq_def, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have hfac : Real.log ((k + 1).factorial : ℝ) =
      Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul hk_ne (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
  rw [hfac, div_eq_iff hk_ne]; field_simp [hk_ne]; ring

/-- Identity `D_m = C_m + log (m / (m!)^(1/m))` for `1 ≤ m`. -/
theorem harmonicRootDiff_eq_eulerUpperSeq_add {m : ℕ} (hm : 1 ≤ m) :
    harmonicRootDiff m =
      eulerUpperSeq m + Real.log ((m : ℝ) / (m.factorial : ℝ) ^ (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrpow_pos : 0 < (m.factorial : ℝ) ^ (1 / (m : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr m.factorial_pos) _
  rw [harmonicRootDiff_def, eulerUpperSeq_def, Real.log_div hm_pos.ne' hrpow_pos.ne']; ring

/-- Step recurrence `D_{m+1} = D_m + (1 / (m + 1)) * (1 + log ((m!)^(1/m) / (m + 1)))` for
`1 ≤ m`. -/
theorem harmonicRootDiff_succ {m : ℕ} (hm : 1 ≤ m) :
    harmonicRootDiff (m + 1) =
      harmonicRootDiff m +
        1 / ((m : ℝ) + 1) * (1 + Real.log ((m.factorial : ℝ) ^ (1 / (m : ℝ)) / ((m : ℝ) + 1))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hf_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hr_pos : 0 < (m.factorial : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hf_pos _
  rw [harmonicRootDiff_eq_sub_div (by omega), harmonicRootDiff_eq_sub_div hm,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Real.log_div hr_pos.ne' hm1_pos.ne',
    Real.log_rpow hf_pos, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul hm1_pos.ne' hf_pos.ne']
  field_simp [hm_ne, hm1_pos.ne']; ring

/-! ### Section 3: Gordon's trigamma inequalities and asymptotics of `x² ψ'(x) - x` -/

private theorem hasSum_trigamma_inv_sq {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 1 / (x + k) ^ 2) (deriv Real.digamma x) := by
  have hs := Real.hasSum_polygamma_of_pos (le_refl 1) hx
  rw [Real.polygamma_one] at hs
  exact hs.congr_fun fun k ↦ by norm_num

private theorem sum_range_sub_right (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f k - f (k + 1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private theorem hasSum_telescope_of_tendsto_zero {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k - f (k + 1))
    (hf_lim : Tendsto f atTop (𝓝 0)) :
    HasSum (fun k : ℕ ↦ f k - f (k + 1)) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg]
  have hlim : Tendsto (fun N : ℕ ↦ f 0 - f N) atTop (𝓝 (f 0 - 0)) :=
    tendsto_const_nhds.sub hf_lim
  rw [sub_zero] at hlim
  exact hlim.congr fun N ↦ (sum_range_sub_right f N).symm

/-- **Gordon's upper bound for the trigamma function** (`0 < x`):
`deriv Real.digamma x < 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)`. -/
theorem gordon_trigamma_upper {x : ℝ} (hx : 0 < x) :
    deriv Real.digamma x < 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
  let B : ℝ → ℝ := fun y ↦ 1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3)
  have hdiff_pos {y : ℝ} (hy : 0 < y) : 1 / y ^ 2 < B y - B (y + 1) := by
    have hy1 : 0 < y + 1 := by linarith
    have hid : (B y - B (y + 1)) - 1 / y ^ 2 = 1 / (6 * y ^ 3 * (y + 1) ^ 3) := by
      dsimp only [B]; field_simp [hy.ne', hy1.ne']; ring
    linarith [show 0 < 1 / (6 * y ^ 3 * (y + 1) ^ 3) by positivity]
  let f : ℕ → ℝ := fun k ↦ B (x + k)
  have hf_step (k : ℕ) : 1 / (x + k) ^ 2 < f k - f (k + 1) := by
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc] using hdiff_pos hxk
  have hf_nonneg (k : ℕ) : 0 ≤ f k - f (k + 1) :=
    le_of_lt (lt_trans (by positivity) (hf_step k))
  have h1 : Tendsto (fun k : ℕ ↦ 1 / (x + (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun k : ℕ ↦ 1 / (2 * (x + (k : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using ((h1.pow 2).const_mul (1 / 2 : ℝ)).congr fun _ ↦ by
      simp only [one_div, inv_pow]; ring
  have h3 : Tendsto (fun k : ℕ ↦ 1 / (6 * (x + (k : ℝ)) ^ 3)) atTop (𝓝 0) := by
    simpa using ((h1.pow 3).const_mul (1 / 6 : ℝ)).congr fun _ ↦ by
      simp only [one_div, inv_pow]; ring
  have hf_lim : Tendsto f atTop (𝓝 0) := by simpa [f, B] using (h1.add h2).add h3
  have hB_sum : HasSum (fun k : ℕ ↦ f k - f (k + 1)) (B x) := by
    simpa [f] using hasSum_telescope_of_tendsto_zero hf_nonneg hf_lim
  exact hasSum_lt (i := 0) (fun k ↦ (hf_step k).le) (hf_step 0) (hasSum_trigamma_inv_sq hx) hB_sum

private theorem gordon_lower_poly_pos {y : ℝ} (hy : 0 < y) :
    0 < 10125 + 453600 * y - 2087596 * y ^ 2 + 1240288 * y ^ 3 +
      10218656 * y ^ 4 + 6453888 * y ^ 5 := by
  by_cases hy5 : y ≤ 1 / 5
  · have hquad : 0 ≤ y * (453600 - 2087596 * y) := mul_nonneg hy.le (by linarith)
    linarith [show 0 ≤ 1240288 * y ^ 3 + 10218656 * y ^ 4 + 6453888 * y ^ 5 by positivity]
  · push Not at hy5
    let u : ℝ := y - 1 / 5
    have hu : 0 < u := by dsimp [u]; linarith
    have hexp : 10125 + 453600 * y - 2087596 * y ^ 2 + 1240288 * y ^ 3 +
          10218656 * y ^ 4 + 6453888 * y ^ 5 =
        142745493 / 3125 + 18253032 / 125 * u + 40634132 / 25 * u ^ 2 +
          11996768 * u ^ 3 + 16672544 * u ^ 4 + 6453888 * u ^ 5 := by dsimp [u]; ring
    rw [hexp]; positivity

/-- **Gordon's lower bound for the trigamma function** (`0 < x`):
`1 / x + 1 / (2 * x ^ 2) + 1 / (6 * (x + 1 / 14) ^ 3) < deriv Real.digamma x`. -/
theorem gordon_trigamma_lower {x : ℝ} (hx : 0 < x) :
    1 / x + 1 / (2 * x ^ 2) + 1 / (6 * (x + 1 / 14) ^ 3) < deriv Real.digamma x := by
  let B : ℝ → ℝ := fun y ↦ 1 / y + 1 / (2 * y ^ 2) + 1 / (6 * (y + 1 / 14) ^ 3)
  have hdiff_lt {y : ℝ} (hy : 0 < y) : B y - B (y + 1) < 1 / y ^ 2 := by
    have hy1 : 0 < y + 1 := by linarith
    have hy14 : 0 < y + 1 / 14 := by linarith
    have hy15 : 0 < y + 1 + 1 / 14 := by linarith
    have hid : 1 / y ^ 2 - (B y - B (y + 1)) =
        (10125 + 453600 * y - 2087596 * y ^ 2 + 1240288 * y ^ 3 +
            10218656 * y ^ 4 + 6453888 * y ^ 5) /
          (6 * 14 ^ 6 * y ^ 2 * (y + 1) ^ 2 * (y + 1 / 14) ^ 3 * (y + 1 + 1 / 14) ^ 3) := by
      dsimp only [B]; field_simp [hy.ne', hy1.ne', hy14.ne', hy15.ne']; ring
    linarith [div_pos (gordon_lower_poly_pos hy)
      (by positivity : 0 < 6 * 14 ^ 6 * y ^ 2 * (y + 1) ^ 2 * (y + 1 / 14) ^ 3 *
        (y + 1 + 1 / 14) ^ 3)]
  let f : ℕ → ℝ := fun k ↦ B (x + k)
  have hf_step (k : ℕ) : f k - f (k + 1) < 1 / (x + k) ^ 2 := by
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc] using hdiff_lt hxk
  have hf_nonneg (k : ℕ) : 0 ≤ f k - f (k + 1) := by
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [f, B]; rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    have h1 : 1 / (x + (k : ℝ) + 1) ≤ 1 / (x + (k : ℝ)) :=
      one_div_le_one_div_of_le hxk (by linarith)
    have h2 : 1 / (2 * (x + (k : ℝ) + 1) ^ 2) ≤ 1 / (2 * (x + (k : ℝ)) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h3 : 1 / (6 * (x + (k : ℝ) + 1 + 1 / 14) ^ 3) ≤
        1 / (6 * (x + (k : ℝ) + 1 / 14) ^ 3) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num))
    linarith
  have htend : Tendsto (fun k : ℕ ↦ x + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ ↦ 1 / (x + (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htend
  have h2 : Tendsto (fun k : ℕ ↦ 1 / (2 * (x + (k : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using ((h1.pow 2).const_mul (1 / 2 : ℝ)).congr fun _ ↦ by
      simp only [one_div, inv_pow]; ring
  have h14 : Tendsto (fun k : ℕ ↦ 1 / (x + (k : ℝ) + 1 / 14)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 / 14) htend)
  have h3 : Tendsto (fun k : ℕ ↦ 1 / (6 * (x + (k : ℝ) + 1 / 14) ^ 3)) atTop (𝓝 0) := by
    simpa using ((h14.pow 3).const_mul (1 / 6 : ℝ)).congr fun _ ↦ by
      simp only [one_div, inv_pow]; ring
  have hf_lim : Tendsto f atTop (𝓝 0) := by simpa [f, B] using (h1.add h2).add h3
  have hB_sum : HasSum (fun k : ℕ ↦ f k - f (k + 1)) (B x) := by
    simpa [f] using hasSum_telescope_of_tendsto_zero hf_nonneg hf_lim
  exact hasSum_lt (i := 0) (fun k ↦ (hf_step k).le) (hf_step 0) hB_sum (hasSum_trigamma_inv_sq hx)

/-- Lower estimate `1 / 2 + x² / (6 * (x + 1 / 14)³) < x² * ψ'(x) - x` for `0 < x`. -/
theorem half_add_lt_sq_mul_deriv_digamma_sub {x : ℝ} (hx : 0 < x) :
    1 / 2 + x ^ 2 / (6 * (x + 1 / 14) ^ 3) < x ^ 2 * deriv Real.digamma x - x := by
  have hmul := mul_lt_mul_of_pos_left (gordon_trigamma_lower hx) (sq_pos_of_pos hx)
  have hx14 : x + 1 / 14 ≠ 0 := by linarith
  have hlhs : x ^ 2 * (1 / x + 1 / (2 * x ^ 2) + 1 / (6 * (x + 1 / 14) ^ 3)) =
      x + 1 / 2 + x ^ 2 / (6 * (x + 1 / 14) ^ 3) := by field_simp [hx.ne', hx14]
  linarith

/-- Upper estimate `x² * ψ'(x) - x < 1 / 2 + 1 / (6 * x)` for `0 < x`. -/
theorem sq_mul_deriv_digamma_sub_lt_half_add {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv Real.digamma x - x < 1 / 2 + 1 / (6 * x) := by
  have hmul := mul_lt_mul_of_pos_left (gordon_trigamma_upper hx) (sq_pos_of_pos hx)
  have hrhs : x ^ 2 * (1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3)) = x + 1 / 2 + 1 / (6 * x) := by
    field_simp [hx.ne']
  linarith

/-- Asymptotic limit `lim_{x → ∞} (x² * ψ'(x) - x) = 1 / 2`. -/
theorem tendsto_sq_mul_deriv_digamma_sub :
    Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * deriv Real.digamma x - x) Filter.atTop (nhds (1 / 2)) := by
  have h0 : Tendsto (fun x : ℝ ↦ 1 / (6 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
  have hhi : Tendsto (fun x : ℝ ↦ 1 / 2 + 1 / (6 * x)) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [half_add_lt_sq_mul_deriv_digamma_sub hx,
      show 0 ≤ x ^ 2 / (6 * (x + 1 / 14) ^ 3) by positivity]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using
      (sq_mul_deriv_digamma_sub_lt_half_add hx).le

/-! ### Section 4: Auxiliary function `concavityAux`, turning point, and root localization -/

/-- Auxiliary concavity comparison function `D(x) = (3 * x - 1) / 6 - (log (1 + x)) ^ 2`. -/
def concavityAux (x : ℝ) : ℝ := (3 * x - 1) / 6 - (Real.log (1 + x)) ^ 2

/-- Definitional unfolding of `concavityAux`. -/
theorem concavityAux_def (x : ℝ) :
    concavityAux x = (3 * x - 1) / 6 - (Real.log (1 + x)) ^ 2 := by rfl

private theorem hasDerivAt_concavityAux_of_gt_neg_one {x : ℝ} (hx : -1 < x) :
    HasDerivAt concavityAux (1 / 2 - 2 * (Real.log (1 + x) / (1 + x))) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hlin : HasDerivAt (fun y : ℝ ↦ (3 * y - 1) / 6) (1 / 2) x :=
    ((((hasDerivAt_id x).const_mul 3).sub_const 1).div_const 6).congr_deriv (by ring)
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa [one_div] using ((hasDerivAt_id x).const_add 1).log h1x
  exact (hlin.sub ((hlog.pow 2).congr_deriv (by ring))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- First derivative of `concavityAux` on `(0, ∞)`:
`deriv concavityAux x = 1 / 2 - 2 * (log (1 + x) / (1 + x))`. -/
theorem deriv_concavityAux {x : ℝ} (hx : 0 < x) :
    deriv concavityAux x = 1 / 2 - 2 * (Real.log (1 + x) / (1 + x)) :=
  (hasDerivAt_concavityAux_of_gt_neg_one (by linarith [hx])).deriv

private theorem hasDerivAt_deriv_concavityAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv concavityAux) (-2 * ((1 - Real.log (1 + x)) / (1 + x) ^ 2)) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hid : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa [one_div] using hid.log h1x
  have hquot : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y) / (1 + y))
      ((1 - Real.log (1 + x)) / (1 + x) ^ 2) x :=
    (hlog.div hid h1x).congr_deriv (by field_simp [h1x])
  have hform : HasDerivAt (fun y : ℝ ↦ 1 / 2 - 2 * (Real.log (1 + y) / (1 + y)))
      (-2 * ((1 - Real.log (1 + x)) / (1 + x) ^ 2)) x :=
    ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hquot.const_mul 2)).congr_deriv (by ring)
  have hev : deriv concavityAux =ᶠ[𝓝 x]
      fun y : ℝ ↦ 1 / 2 - 2 * (Real.log (1 + y) / (1 + y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using deriv_concavityAux hy
  exact hform.congr_of_eventuallyEq hev

/-- Second derivative of `concavityAux` on `(0, ∞)`:
`deriv (deriv concavityAux) x = -2 * ((1 - log (1 + x)) / (1 + x) ^ 2)`. -/
theorem deriv2_concavityAux {x : ℝ} (hx : 0 < x) :
    deriv (deriv concavityAux) x = -2 * ((1 - Real.log (1 + x)) / (1 + x) ^ 2) :=
  (hasDerivAt_deriv_concavityAux hx).deriv

/-- `deriv concavityAux` is strictly decreasing on `(0, e - 1]`. -/
theorem strictAntiOn_deriv_concavityAux :
    StrictAntiOn (deriv concavityAux) (Set.Ioc 0 (Real.exp 1 - 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.exp 1 - 1))
    (fun x hx ↦ (hasDerivAt_deriv_concavityAux hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; rw [deriv2_concavityAux hx.1]
  have hlog_lt : Real.log (1 + x) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by linarith [hx.1])]; linarith [hx.2]
  linarith [div_pos (by linarith : 0 < 1 - Real.log (1 + x))
    (sq_pos_of_pos (by linarith [hx.1] : 0 < 1 + x))]

/-- `deriv concavityAux` is strictly increasing on `[e - 1, ∞)`. -/
theorem strictMonoOn_deriv_concavityAux :
    StrictMonoOn (deriv concavityAux) (Set.Ici (Real.exp 1 - 1)) := by
  have he_gt : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  refine strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 1 - 1)) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_deriv_concavityAux (lt_of_lt_of_le he_gt hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hx; rw [deriv2_concavityAux (lt_trans he_gt hx)]
    have hlog_gt : 1 < Real.log (1 + x) := by rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith
    linarith [div_neg_of_neg_of_pos (by linarith : 1 - Real.log (1 + x) < 0)
      (sq_pos_of_pos (by linarith : 0 < 1 + x))]

private theorem quarter_lt_log_eight_div_eight : 1 / 4 < Real.log 8 / 8 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_two_gt_d9]

private theorem log_nine_div_nine_lt_quarter : Real.log 9 / 9 < 1 / 4 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_three_lt_d9]

private theorem deriv_concavityAux_seven_neg : deriv concavityAux 7 < 0 := by
  rw [deriv_concavityAux (by norm_num : (0 : ℝ) < 7), show (1 : ℝ) + 7 = 8 by norm_num]
  linarith [quarter_lt_log_eight_div_eight]

private theorem deriv_concavityAux_eight_pos : 0 < deriv concavityAux 8 := by
  rw [deriv_concavityAux (by norm_num : (0 : ℝ) < 8), show (1 : ℝ) + 8 = 9 by norm_num]
  linarith [log_nine_div_nine_lt_quarter]

/-- There exists a unique `a > e - 1` such that `log (1 + a) / (1 + a) = 1 / 4` (equivalently
`deriv concavityAux a = 0`). -/
theorem existsUnique_turningPoint_concavityAux :
    ∃! a : ℝ, Real.exp 1 - 1 < a ∧ Real.log (1 + a) / (1 + a) = 1 / 4 := by
  have he_lt_seven : Real.exp 1 - 1 < 7 := by linarith [Real.exp_one_lt_three]
  have hcont : ContinuousOn (deriv concavityAux) (Set.Icc 7 8) := fun x hx ↦
    (hasDerivAt_deriv_concavityAux (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨a, ha_Icc, ha_zero⟩ := intermediate_value_Icc (by norm_num : (7 : ℝ) ≤ 8) hcont
    ⟨deriv_concavityAux_seven_neg.le, deriv_concavityAux_eight_pos.le⟩
  have ha_gt_e : Real.exp 1 - 1 < a := lt_of_lt_of_le he_lt_seven ha_Icc.1
  have ha_pos : 0 < a := by linarith [ha_Icc.1]
  have ha_eq : Real.log (1 + a) / (1 + a) = 1 / 4 := by
    rw [deriv_concavityAux ha_pos] at ha_zero; linarith
  refine ⟨a, ⟨ha_gt_e, ha_eq⟩, fun b ⟨hb_gt_e, hb_eq⟩ ↦ ?_⟩
  have hb_pos : 0 < b := by linarith [Real.exp_one_gt_two, hb_gt_e]
  have hb_zero : deriv concavityAux b = 0 := by rw [deriv_concavityAux hb_pos, hb_eq]; norm_num
  exact strictMonoOn_deriv_concavityAux.injOn hb_gt_e.le ha_gt_e.le
    (hb_zero.trans (deriv_concavityAux ha_pos ▸ by linarith))

/-- The unique turning point `a > e - 1` of `concavityAux` where `deriv concavityAux a = 0`. -/
def concavityTurningPoint : ℝ := Classical.choose existsUnique_turningPoint_concavityAux.exists

/-- Definitional unfolding of `concavityTurningPoint`. -/
theorem concavityTurningPoint_def :
    concavityTurningPoint = Classical.choose existsUnique_turningPoint_concavityAux.exists := by
  rfl

/-- Defining specification of `concavityTurningPoint`:
`e - 1 < concavityTurningPoint` and
`log (1 + concavityTurningPoint) / (1 + concavityTurningPoint) = 1 / 4`. -/
theorem concavityTurningPoint_spec :
    Real.exp 1 - 1 < concavityTurningPoint ∧
      Real.log (1 + concavityTurningPoint) / (1 + concavityTurningPoint) = 1 / 4 :=
  Classical.choose_spec existsUnique_turningPoint_concavityAux.exists

/-- `concavityTurningPoint` lies strictly above `e - 1`. -/
theorem exp_one_sub_one_lt_concavityTurningPoint : Real.exp 1 - 1 < concavityTurningPoint :=
  concavityTurningPoint_spec.1

/-- `deriv concavityAux` vanishes at `concavityTurningPoint`. -/
theorem deriv_concavityAux_turningPoint : deriv concavityAux concavityTurningPoint = 0 := by
  have ha_pos : 0 < concavityTurningPoint := by
    linarith [Real.exp_one_gt_two, exp_one_sub_one_lt_concavityTurningPoint]
  rw [deriv_concavityAux ha_pos, concavityTurningPoint_spec.2]; norm_num

/-- `concavityAux` is strictly increasing on `[concavityTurningPoint, ∞)`. -/
theorem strictMonoOn_concavityAux_Ici :
    StrictMonoOn concavityAux (Set.Ici concavityTurningPoint) := by
  have ha_gt := exp_one_sub_one_lt_concavityTurningPoint
  have ha_pos : 0 < concavityTurningPoint := by linarith [Real.exp_one_gt_two, ha_gt]
  refine strictMonoOn_of_deriv_pos (convex_Ici concavityTurningPoint) ?_ ?_
  · intro x hx
    have hx_gt : -1 < x := by linarith [ha_pos, Set.mem_Ici.mp hx]
    exact (hasDerivAt_concavityAux_of_gt_neg_one hx_gt).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ici] at hx
    have hmono := strictMonoOn_deriv_concavityAux ha_gt.le (le_of_lt (lt_trans ha_gt hx)) hx
    rwa [deriv_concavityAux_turningPoint] at hmono

private theorem lt_concavityTurningPoint_of_deriv_neg {x : ℝ} (hx_e : Real.exp 1 - 1 ≤ x)
    (hneg : deriv concavityAux x < 0) : x < concavityTurningPoint := by
  by_contra hge; push Not at hge
  have hle := strictMonoOn_deriv_concavityAux.monotoneOn
    exp_one_sub_one_lt_concavityTurningPoint.le hx_e hge
  rw [deriv_concavityAux_turningPoint] at hle; linarith

private theorem concavityTurningPoint_lt_of_deriv_pos {x : ℝ} (hx_e : Real.exp 1 - 1 ≤ x)
    (hpos : 0 < deriv concavityAux x) : concavityTurningPoint < x := by
  by_contra hle; push Not at hle
  have hge := strictMonoOn_deriv_concavityAux.monotoneOn hx_e
    exp_one_sub_one_lt_concavityTurningPoint.le hle
  rw [deriv_concavityAux_turningPoint] at hge; linarith

/-- Integer localization `7 < concavityTurningPoint < 8`. -/
theorem seven_lt_concavityTurningPoint_lt_eight :
    7 < concavityTurningPoint ∧ concavityTurningPoint < 8 := by
  have he : Real.exp 1 - 1 < 7 := by linarith [Real.exp_one_lt_three]
  exact ⟨lt_concavityTurningPoint_of_deriv_neg he.le deriv_concavityAux_seven_neg,
    concavityTurningPoint_lt_of_deriv_pos (by linarith) deriv_concavityAux_eight_pos⟩

/-- Five-decimal localization `7.61316 < concavityTurningPoint < 7.61317`. -/
theorem concavityTurningPoint_bounds_five_dec :
    7.61316 < concavityTurningPoint ∧ concavityTurningPoint < 7.61317 := by
  have he1 : Real.exp 1 - 1 ≤ 7.61316 := by linarith [Real.exp_one_lt_three]
  have he2 : Real.exp 1 - 1 ≤ 7.61317 := by linarith [Real.exp_one_lt_three]
  constructor
  · refine lt_concavityTurningPoint_of_deriv_neg he1 ?_
    rw [deriv_concavityAux (by norm_num : (0 : ℝ) < 7.61316)]
    have hexp_lt : Real.exp ((1 + 7.61316) / 4) < 1 + 7.61316 := by
      rw [show ((1 : ℝ) + 7.61316) / 4 = 1 + 1 + 0.15329 by norm_num, Real.exp_add, Real.exp_add]
      have hub := Real.exp_bound' (x := (0.15329 : ℝ)) (by norm_num) (by norm_num)
        (n := 7) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hub
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos 0.15329]
    have hlog_gt := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
    have hdiv_gt : 1 / 4 < Real.log (1 + 7.61316) / (1 + 7.61316) := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    linarith
  · refine concavityTurningPoint_lt_of_deriv_pos he2 ?_
    rw [deriv_concavityAux (by norm_num : (0 : ℝ) < 7.61317)]
    have hexp_gt : 1 + 7.61317 < Real.exp ((1 + 7.61317) / 4) := by
      rw [show ((1 : ℝ) + 7.61317) / 4 = 1 + 1 + 0.1532925 by norm_num, Real.exp_add, Real.exp_add]
      have hlb := Real.sum_le_exp_of_nonneg (x := (0.1532925 : ℝ)) (by norm_num) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlb
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1, Real.exp_pos 0.1532925]
    have hlog_lt := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
    have hdiv_lt : Real.log (1 + 7.61317) / (1 + 7.61317) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    linarith

/-- Five-decimal lower-endpoint sign `concavityAux 17.11650 < 0`. -/
theorem concavityAux_five_dec_neg : concavityAux 17.11650 < 0 := by
  rw [concavityAux_def]
  have hexp_lt : Real.exp 2.89682305 < 1 + 17.11650 := by
    have hrel : Real.exp 2.89682305 * Real.exp 0.10317695 =
        Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have hlb := Real.sum_le_exp_of_nonneg (x := (0.10317695 : ℝ)) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlb
    have he_ub := Real.exp_one_lt_d9; have he_pos := Real.exp_pos 1
    have hcube : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.7182818286 ^ 3 := by nlinarith
    nlinarith [Real.exp_pos 2.89682305, Real.exp_pos 0.10317695]
  nlinarith [(Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 1 + 17.11650)).mpr hexp_lt]

/-- Five-decimal upper-endpoint sign `0 < concavityAux 17.11651`. -/
theorem concavityAux_five_dec_pos : 0 < concavityAux 17.11651 := by
  rw [concavityAux_def]
  have hexp_gt : 1 + 17.11651 < Real.exp 2.89682375 := by
    have hrel : Real.exp 2.89682375 * Real.exp 0.10317625 =
        Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have hub := Real.exp_bound' (x := (0.10317625 : ℝ)) (by norm_num) (by norm_num)
      (n := 7) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hub
    have he_lb := Real.exp_one_gt_d9; have he_pos := Real.exp_pos 1
    have hcube : 2.7182818283 ^ 3 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith [Real.exp_pos 2.89682375, Real.exp_pos 0.10317625]
  have hlog_lt := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 1 + 17.11651)]

/-- Integer sign `concavityAux 17 < 0`. -/
theorem concavityAux_seventeen_neg : concavityAux 17 < 0 := by
  have ha17 : concavityTurningPoint ≤ 17 :=
    le_trans seven_lt_concavityTurningPoint_lt_eight.2.le (by norm_num)
  exact lt_trans (strictMonoOn_concavityAux_Ici ha17 (le_trans ha17 (by norm_num)) (by norm_num))
    concavityAux_five_dec_neg

/-- Integer sign `0 < concavityAux 18`. -/
theorem concavityAux_eighteen_pos : 0 < concavityAux 18 := by
  have ha171 : concavityTurningPoint ≤ 17.11651 :=
    le_trans seven_lt_concavityTurningPoint_lt_eight.2.le (by norm_num)
  exact lt_trans concavityAux_five_dec_pos
    (strictMonoOn_concavityAux_Ici ha171 (le_trans ha171 (by norm_num)) (by norm_num))

/-- There exists a unique root `c ≥ concavityTurningPoint` with `concavityAux c = 0`. -/
theorem existsUnique_root_concavityAux :
    ∃! c : ℝ, concavityTurningPoint ≤ c ∧ concavityAux c = 0 := by
  have hcont : ContinuousOn concavityAux (Set.Icc 17 18) := fun x hx ↦
    (hasDerivAt_concavityAux_of_gt_neg_one (by linarith [hx.1])).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (concavityAux 17) (concavityAux 18) :=
    ⟨concavityAux_seventeen_neg.le, concavityAux_eighteen_pos.le⟩
  obtain ⟨c, hc_Icc, hc_zero⟩ :=
    intermediate_value_Icc (by norm_num : (17 : ℝ) ≤ 18) hcont h0_mem
  have hc_ge : concavityTurningPoint ≤ c :=
    le_trans seven_lt_concavityTurningPoint_lt_eight.2.le (le_trans (by norm_num) hc_Icc.1)
  exact ⟨c, ⟨hc_ge, hc_zero⟩, fun d ⟨hd_ge, hd_zero⟩ ↦
    strictMonoOn_concavityAux_Ici.injOn hd_ge hc_ge (hd_zero.trans hc_zero.symm)⟩

/-- The unique threshold `c ≥ concavityTurningPoint` satisfying `concavityAux c = 0`. -/
def concavityThreshold : ℝ := Classical.choose existsUnique_root_concavityAux.exists

/-- Definitional unfolding of `concavityThreshold`. -/
theorem concavityThreshold_def :
    concavityThreshold = Classical.choose existsUnique_root_concavityAux.exists := by rfl

/-- Defining specification of `concavityThreshold`:
`concavityTurningPoint ≤ concavityThreshold` and `concavityAux concavityThreshold = 0`. -/
theorem concavityThreshold_spec :
    concavityTurningPoint ≤ concavityThreshold ∧ concavityAux concavityThreshold = 0 :=
  Classical.choose_spec existsUnique_root_concavityAux.exists

/-- `concavityTurningPoint ≤ concavityThreshold`. -/
theorem concavityTurningPoint_le_concavityThreshold :
    concavityTurningPoint ≤ concavityThreshold := concavityThreshold_spec.1

/-- `concavityAux` vanishes at `concavityThreshold`. -/
theorem concavityAux_concavityThreshold : concavityAux concavityThreshold = 0 :=
  concavityThreshold_spec.2

private theorem lt_concavityThreshold_of_neg {x : ℝ} (hx : concavityTurningPoint ≤ x)
    (hneg : concavityAux x < 0) : x < concavityThreshold := by
  by_contra hge; push Not at hge
  have hle := strictMonoOn_concavityAux_Ici.monotoneOn
    concavityTurningPoint_le_concavityThreshold hx hge
  rw [concavityAux_concavityThreshold] at hle; linarith

private theorem concavityThreshold_lt_of_pos {x : ℝ} (hx : concavityTurningPoint ≤ x)
    (hpos : 0 < concavityAux x) : concavityThreshold < x := by
  by_contra hle; push Not at hle
  have hge := strictMonoOn_concavityAux_Ici.monotoneOn hx
    concavityTurningPoint_le_concavityThreshold hle
  rw [concavityAux_concavityThreshold] at hge; linarith

/-- Integer localization `17 < concavityThreshold < 18`. -/
theorem seventeen_lt_concavityThreshold_lt_eighteen :
    17 < concavityThreshold ∧ concavityThreshold < 18 := by
  have ha8 := seven_lt_concavityTurningPoint_lt_eight.2.le
  exact ⟨lt_concavityThreshold_of_neg (le_trans ha8 (by norm_num)) concavityAux_seventeen_neg,
    concavityThreshold_lt_of_pos (le_trans ha8 (by norm_num)) concavityAux_eighteen_pos⟩

/-- Five-decimal localization `17.11650 < concavityThreshold < 17.11651`. -/
theorem concavityThreshold_bounds_five_dec :
    17.11650 < concavityThreshold ∧ concavityThreshold < 17.11651 := by
  have ha8 := seven_lt_concavityTurningPoint_lt_eight.2.le
  exact ⟨lt_concavityThreshold_of_neg (le_trans ha8 (by norm_num)) concavityAux_five_dec_neg,
    concavityThreshold_lt_of_pos (le_trans ha8 (by norm_num)) concavityAux_five_dec_pos⟩

/-- For every `x > concavityThreshold`, `0 < concavityAux x`. -/
theorem concavityAux_pos_of_gt {x : ℝ} (hx : concavityThreshold < x) : 0 < concavityAux x := by
  have hlt := strictMonoOn_concavityAux_Ici concavityTurningPoint_le_concavityThreshold
    (le_trans concavityTurningPoint_le_concavityThreshold hx.le) hx
  rwa [concavityAux_concavityThreshold] at hlt

/-! ### Analytical Stirling–digamma bound on `[1, 18]` -/

/-- Strict Stirling lower bound for the digamma function (`0 < y`):
`log y - 1 / (2 * y) - 1 / (12 * y ^ 2) < Real.digamma y`. -/
theorem log_sub_lt_digamma {y : ℝ} (hy : 0 < y) :
    Real.log y - 1 / (2 * y) - 1 / (12 * y ^ 2) < Real.digamma y := by
  let F : ℝ → ℝ := fun u ↦ Real.digamma u - (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2))
  have hderiv {u : ℝ} (hu : 0 < u) :
      HasDerivAt F (deriv Real.digamma u - (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3))) u := by
    have hd_dig : HasDerivAt Real.digamma (deriv Real.digamma u) u := by
      have hdiff : DifferentiableAt ℝ Real.digamma u := by
        simpa [funext Real.polygamma_zero] using
          Real.differentiableAt_polygamma 0 fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hdiff.hasDerivAt
    have hd_log : HasDerivAt Real.log (1 / u) u := by
      simpa [one_div] using Real.hasDerivAt_log hu.ne'
    have hd_inv1 : HasDerivAt (fun v : ℝ ↦ 1 / (2 * v)) (-1 / (2 * u ^ 2)) u := by
      have h := ((hasDerivAt_id u).const_mul 2).inv (by positivity : 2 * u ≠ 0)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
      · simp [one_div]
      · dsimp only [id]; field_simp [hu.ne']
    have hd_inv2 : HasDerivAt (fun v : ℝ ↦ 1 / (12 * v ^ 2)) (-1 / (6 * u ^ 3)) u := by
      have h := (((hasDerivAt_id u).pow 2).const_mul 12).inv (by positivity : 12 * u ^ 2 ≠ 0)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
      · simp [one_div]
      · dsimp only [id, Pi.pow_apply]; field_simp [hu.ne']; ring
    exact (hd_dig.sub ((hd_log.sub hd_inv1).sub hd_inv2)).congr_deriv (by ring)
  have hanti : StrictAntiOn F (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · intro u hu; exact (hderiv hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu; rw [(hderiv hu).deriv]; linarith [gordon_trigamma_upper hu]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun u : ℝ ↦ Real.digamma u - Real.log u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs]; exact Real.abs_digamma_sub_log_le hu
    have h2 : Tendsto (fun u : ℝ ↦ 1 / (2 * u)) atTop (𝓝 0) := by
      simpa using (h0.const_mul (1 / 2 : ℝ)).congr fun _ ↦ by ring
    have h3 : Tendsto (fun u : ℝ ↦ 1 / (12 * u ^ 2)) atTop (𝓝 0) := by
      simpa using ((h0.pow 2).const_mul (1 / 12 : ℝ)).congr fun _ ↦ by ring
    have hsum := (h1.add h2).add h3
    simp only [add_zero] at hsum
    exact hsum.congr fun u ↦ by dsimp [F]; ring
  have hy1 : 0 < y + 1 := by linarith
  have hlt : F (y + 1) < F y := hanti hy hy1 (by linarith)
  have hnonneg : 0 ≤ F (y + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (y + 1)] with u hu
    exact hanti.antitoneOn hy1 (lt_of_lt_of_le hy1 hu) hu
  dsimp only [F] at hlt hnonneg
  linarith

/-- Shift identity `deriv Real.digamma x - 1 / x ^ 2 = deriv Real.digamma (x + 1)` for `0 < x`. -/
theorem deriv_digamma_sub_inv_sq_eq {x : ℝ} (hx : 0 < x) :
    deriv Real.digamma x - 1 / x ^ 2 = deriv Real.digamma (x + 1) := by
  have h := Real.polygamma_add_one_of_pos (le_refl 1) hx
  rw [Real.polygamma_one, Real.polygamma_one] at h
  linear_combination -h

/-- Strict positivity `0 < 1 - Real.digamma (x + 1) + log (Gamma (x + 1)) / x` for `1 ≤ x`. -/
theorem digamma_log_Gamma_deficit_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < 1 - Real.digamma (x + 1) + Real.log (Real.Gamma (x + 1)) / x := by
  have hx_pos : 0 < x := by linarith
  have hu_pos : 0 < x + 1 := by linarith
  have hdig : Real.digamma (x + 1) ≤ Real.log (x + 1) := (Real.digamma_le_log_le hu_pos).1
  have hgam : (x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2 <
      Real.log (Real.Gamma (x + 1)) := by
    rw [Real.log_Gamma_eq_binetMu hu_pos]; linarith [Real.binetMu_pos hu_pos]
  have hlog2pi : 2 < Real.log (x + 1) + Real.log (2 * Real.pi) := by
    rw [← Real.log_mul hu_pos.ne' (by positivity)]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hexp2 : Real.exp 2 < (x + 1) * (2 * Real.pi) := by
      nlinarith [Real.exp_one_lt_three, Real.pi_gt_three, Real.exp_pos 1]
    rwa [Real.lt_log_iff_exp_lt (by positivity)]
  have hdiv : (Real.log (x + 1) + Real.log (2 * Real.pi) - 2) / (2 * x) <
      1 - Real.digamma (x + 1) + Real.log (Real.Gamma (x + 1)) / x := by
    have h1 := div_lt_div_of_pos_right hgam hx_pos
    have h2 : (Real.log (x + 1) + Real.log (2 * Real.pi) - 2) / (2 * x) =
        1 - Real.log (x + 1) +
          ((x + 1 - 1 / 2) * Real.log (x + 1) - (x + 1) + Real.log (2 * Real.pi) / 2) / x := by
      field_simp [hx_pos.ne']; ring
    linarith
  exact lt_trans (div_pos (by linarith) (by positivity)) hdiv

private theorem concave_aux_tangent_le {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) :
    Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2) ≤
      (Real.log u₀ / 2 - 1 / (3 * u₀) - 1 / (12 * u₀ ^ 2)) +
        (1 / (2 * u₀) + 1 / (3 * u₀ ^ 2) + 1 / (6 * u₀ ^ 3)) * (u - u₀) := by
  have hlog : Real.log u ≤ Real.log u₀ + (u - u₀) / u₀ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hu₀)
    rw [Real.log_div hu.ne' hu₀.ne'] at h1
    linarith [show u / u₀ - 1 = (u - u₀) / u₀ by field_simp [hu₀.ne']]
  have hinv1 : -(1 / (3 * u)) ≤ -(1 / (3 * u₀)) + (u - u₀) / (3 * u₀ ^ 2) := by
    have hd : (-(1 / (3 * u₀)) + (u - u₀) / (3 * u₀ ^ 2)) - (-(1 / (3 * u))) =
        (u - u₀) ^ 2 / (3 * u * u₀ ^ 2) := by field_simp [hu.ne', hu₀.ne']; ring
    linarith [show 0 ≤ (u - u₀) ^ 2 / (3 * u * u₀ ^ 2) by positivity]
  have hinv2 : -(1 / (12 * u ^ 2)) ≤ -(1 / (12 * u₀ ^ 2)) + (u - u₀) / (6 * u₀ ^ 3) := by
    have hd : (-(1 / (12 * u₀ ^ 2)) + (u - u₀) / (6 * u₀ ^ 3)) - (-(1 / (12 * u ^ 2))) =
        (u - u₀) ^ 2 * (2 * u + u₀) / (12 * u ^ 2 * u₀ ^ 3) := by
      field_simp [hu.ne', hu₀.ne']; ring
    linarith [show 0 ≤ (u - u₀) ^ 2 * (2 * u + u₀) / (12 * u ^ 2 * u₀ ^ 3) by positivity]
  have hrhs : (Real.log u₀ + (u - u₀) / u₀) / 2 + (-(1 / (3 * u₀)) + (u - u₀) / (3 * u₀ ^ 2)) +
        (-(1 / (12 * u₀ ^ 2)) + (u - u₀) / (6 * u₀ ^ 3)) =
      (Real.log u₀ / 2 - 1 / (3 * u₀) - 1 / (12 * u₀ ^ 2)) +
        (1 / (2 * u₀) + 1 / (3 * u₀ ^ 2) + 1 / (6 * u₀ ^ 3)) * (u - u₀) := by ring
  linarith

private theorem log_two_pi_sub_one_div_two_lt :
    (Real.log (2 * Real.pi) - 1) / 2 < 4195 / 10000 := by
  have hpi_pos := Real.pi_pos
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero hpi_pos.ne'
  have hlog_pi : Real.log Real.pi ≤ Real.log 3 + (Real.pi - 3) / 3 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpi_pos zero_lt_three)
    rw [Real.log_div hpi_pos.ne' (by norm_num)] at h1
    linarith [show Real.pi / 3 - 1 = (Real.pi - 3) / 3 by ring]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.pi_lt_d6]

private theorem bernstein_deg5_pos {s t c₀ c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) (hc₅ : 0 < c₅) :
    0 < c₀ * s ^ 5 + c₁ * s ^ 4 * t + c₂ * s ^ 3 * t ^ 2 +
      c₃ * s ^ 2 * t ^ 3 + c₄ * s * t ^ 4 + c₅ * t ^ 5 := by
  by_cases hs0 : 0 < s
  · have h0 : 0 < c₀ * s ^ 5 := by positivity
    have hr : 0 ≤ c₁ * s ^ 4 * t + c₂ * s ^ 3 * t ^ 2 + c₃ * s ^ 2 * t ^ 3 +
        c₄ * s * t ^ 4 + c₅ * t ^ 5 := by positivity
    linarith
  · have ht0 : 0 < t := by linarith
    have h5 : 0 < c₅ * t ^ 5 := by positivity
    have hr : 0 ≤ c₀ * s ^ 5 + c₁ * s ^ 4 * t + c₂ * s ^ 3 * t ^ 2 +
        c₃ * s ^ 2 * t ^ 3 + c₄ * s * t ^ 4 := by positivity
    linarith

private theorem deficit_poly_pos_of_two_le_nineteen {u : ℝ} (hu2 : 2 ≤ u) (hu19 : u ≤ 19) :
    ∃ A B : ℝ, 0 < A + B * u ∧
      4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2) ≤ A + B * u ∧
      0 < (u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) - 6 * u ^ 3 * (A + B * u) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hlog2_lt := Real.log_two_lt_d9; have hlog2_gt := Real.log_two_gt_d9
  have hlog3_lt := Real.log_three_lt_d9
  by_cases h1 : u ≤ 5 / 2
  · refine ⟨-1 / 50, 303 / 1000, by linarith, ?_, ?_⟩
    · have htan := concave_aux_tangent_le hu_pos (by norm_num : (0 : ℝ) < 9 / 4)
      have hlog_u0 : Real.log (9 / 4 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
      calc 4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2)
          ≤ 4195 / 10000 + ((Real.log (9 / 4 : ℝ) / 2 - 1 / (3 * (9 / 4)) -
              1 / (12 * (9 / 4) ^ 2)) + (1 / (2 * (9 / 4)) + 1 / (3 * (9 / 4) ^ 2) +
              1 / (6 * (9 / 4) ^ 3)) * (u - 9 / 4)) := by linarith [htan]
        _ ≤ -1 / 50 + 303 / 1000 * u := by rw [hlog_u0]; norm_num; linarith
    · have hbern : (5 / 2 - 2 : ℝ) ^ 5 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
            6 * u ^ 3 * (-1 / 50 + 303 / 1000 * u) ^ 2) =
          8078 / 15625 * (5 / 2 - u) ^ 5 + 71249 / 12500 * (5 / 2 - u) ^ 4 * (u - 2) +
            95227 / 5000 * (5 / 2 - u) ^ 3 * (u - 2) ^ 2 +
            111699 / 4000 * (5 / 2 - u) ^ 2 * (u - 2) ^ 3 +
            24033 / 1280 * (5 / 2 - u) * (u - 2) ^ 4 + 4809 / 1024 * (u - 2) ^ 5 := by ring
      have hp := bernstein_deg5_pos (s := 5 / 2 - u) (t := u - 2)
        (by linarith) (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 8078 / 15625)
        (by norm_num : (0 : ℝ) ≤ 71249 / 12500) (by norm_num : (0 : ℝ) ≤ 95227 / 5000)
        (by norm_num : (0 : ℝ) ≤ 111699 / 4000) (by norm_num : (0 : ℝ) ≤ 24033 / 1280)
        (by norm_num : (0 : ℝ) < 4809 / 1024)
      linarith
  · push Not at h1; by_cases h2 : u ≤ 4
    · refine ⟨11 / 50, 17 / 80, by linarith, ?_, ?_⟩
      · have htan := concave_aux_tangent_le hu_pos (by norm_num : (0 : ℝ) < 3)
        calc 4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2)
            ≤ 4195 / 10000 + ((Real.log 3 / 2 - 1 / (3 * 3) - 1 / (12 * (3 : ℝ) ^ 2)) +
                (1 / (2 * 3) + 1 / (3 * (3 : ℝ) ^ 2) + 1 / (6 * (3 : ℝ) ^ 3)) * (u - 3)) := by
              linarith [htan]
          _ ≤ 11 / 50 + 17 / 80 * u := by norm_num; linarith
      · have hbern : (4 - 5 / 2 : ℝ) ^ 5 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
              6 * u ^ 3 * (11 / 50 + 17 / 80 * u) ^ 2) =
            56877 / 20480 * (4 - u) ^ 5 + 543981 / 12800 * (4 - u) ^ 4 * (u - 5 / 2) +
              721443 / 4000 * (4 - u) ^ 3 * (u - 5 / 2) ^ 2 +
              811371 / 2500 * (4 - u) ^ 2 * (u - 5 / 2) ^ 3 +
              162078 / 625 * (4 - u) * (u - 5 / 2) ^ 4 + 45849 / 625 * (u - 5 / 2) ^ 5 := by ring
        have hp := bernstein_deg5_pos (s := 4 - u) (t := u - 5 / 2)
          (by linarith) (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 56877 / 20480)
          (by norm_num : (0 : ℝ) ≤ 543981 / 12800) (by norm_num : (0 : ℝ) ≤ 721443 / 4000)
          (by norm_num : (0 : ℝ) ≤ 811371 / 2500) (by norm_num : (0 : ℝ) ≤ 162078 / 625)
          (by norm_num : (0 : ℝ) < 45849 / 625)
        linarith
    · push Not at h2; by_cases h3 : u ≤ 8
      · refine ⟨7 / 10, 19 / 200, by linarith, ?_, ?_⟩
        · have htan := concave_aux_tangent_le hu_pos (by norm_num : (0 : ℝ) < 6)
          have hlog_u0 : Real.log 6 = Real.log 2 + Real.log 3 := by
            rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          calc 4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2)
              ≤ 4195 / 10000 + ((Real.log 6 / 2 - 1 / (3 * 6) - 1 / (12 * (6 : ℝ) ^ 2)) +
                  (1 / (2 * 6) + 1 / (3 * (6 : ℝ) ^ 2) + 1 / (6 * (6 : ℝ) ^ 3)) * (u - 6)) := by
                linarith [htan]
            _ ≤ 7 / 10 + 19 / 200 * u := by rw [hlog_u0]; norm_num; linarith
        · have hbern : (8 - 4 : ℝ) ^ 5 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
                6 * u ^ 3 * (7 / 10 + 19 / 200 * u) ^ 2) =
              40689 / 625 * (8 - u) ^ 5 + 121329 / 125 * (8 - u) ^ 4 * (u - 4) +
                23634 / 5 * (8 - u) ^ 3 * (u - 4) ^ 2 +
                1282978 / 125 * (8 - u) ^ 2 * (u - 4) ^ 3 +
                1273841 / 125 * (8 - u) * (u - 4) ^ 4 + 2307953 / 625 * (u - 4) ^ 5 := by ring
          have hp := bernstein_deg5_pos (s := 8 - u) (t := u - 4)
            (by linarith) (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 40689 / 625)
            (by norm_num : (0 : ℝ) ≤ 121329 / 125) (by norm_num : (0 : ℝ) ≤ 23634 / 5)
            (by norm_num : (0 : ℝ) ≤ 1282978 / 125) (by norm_num : (0 : ℝ) ≤ 1273841 / 125)
            (by norm_num : (0 : ℝ) < 2307953 / 625)
          linarith
      · push Not at h3; refine ⟨111 / 100, 9 / 200, by linarith, ?_, ?_⟩
        · have htan := concave_aux_tangent_le hu_pos (by norm_num : (0 : ℝ) < 12)
          have hlog_u0 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
            rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
              Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
          calc 4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2)
              ≤ 4195 / 10000 + ((Real.log 12 / 2 - 1 / (3 * 12) - 1 / (12 * (12 : ℝ) ^ 2)) +
                  (1 / (2 * 12) + 1 / (3 * (12 : ℝ) ^ 2) +
                  1 / (6 * (12 : ℝ) ^ 3)) * (u - 12)) := by linarith [htan]
            _ ≤ 111 / 100 + 9 / 200 * u := by rw [hlog_u0]; norm_num; linarith
        · have hbern : (19 - 8 : ℝ) ^ 5 * ((u - 1) ^ 2 * (3 * u ^ 2 + 2 * u + 1) -
                6 * u ^ 3 * (111 / 100 + 9 / 200 * u) ^ 2) =
              2251697 / 625 * (19 - u) ^ 5 + 28309981 / 625 * (19 - u) ^ 4 * (u - 8) +
                135054329 / 625 * (19 - u) ^ 3 * (u - 8) ^ 2 +
                2446225311 / 5000 * (19 - u) ^ 2 * (u - 8) ^ 3 +
                2607156531 / 5000 * (19 - u) * (u - 8) ^ 4 +
                4092462927 / 20000 * (u - 8) ^ 5 := by ring
          have hp := bernstein_deg5_pos (s := 19 - u) (t := u - 8)
            (by linarith) (by linarith) (by linarith) (by norm_num : (0 : ℝ) < 2251697 / 625)
            (by norm_num : (0 : ℝ) ≤ 28309981 / 625) (by norm_num : (0 : ℝ) ≤ 135054329 / 625)
            (by norm_num : (0 : ℝ) ≤ 2446225311 / 5000)
            (by norm_num : (0 : ℝ) ≤ 2607156531 / 5000)
            (by norm_num : (0 : ℝ) < 4092462927 / 20000)
          linarith

/-- Continuous Stirling–digamma estimate on `[1, 18]`:
`x * (deriv Real.digamma x - 1 / x ^ 2) +`
`(1 - Real.digamma (x + 1) + log (Gamma (x + 1)) / x) ^ 2 < 1`. -/
theorem trigamma_digamma_deficit_lt_one {x : ℝ} (hx : 1 ≤ x) (hx18 : x ≤ 18) :
    x * (deriv Real.digamma x - 1 / x ^ 2) +
      (1 - Real.digamma (x + 1) + Real.log (Real.Gamma (x + 1)) / x) ^ 2 < 1 := by
  have hx_pos : 0 < x := by linarith
  let u : ℝ := x + 1
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu2 : 2 ≤ u := by dsimp [u]; linarith
  have hu19 : u ≤ 19 := by dsimp [u]; linarith
  have hg_lt : x * (deriv Real.digamma x - 1 / x ^ 2) <
      1 - (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3) := by
    rw [deriv_digamma_sub_inv_sq_eq hx_pos]
    have hg := mul_lt_mul_of_pos_left (gordon_trigamma_upper hu_pos) hx_pos
    have hid : x * (1 / u + 1 / (2 * u ^ 2) + 1 / (6 * u ^ 3)) =
        1 - (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3) := by
      rw [show x = u - 1 by dsimp [u]; ring]; field_simp [hu_pos.ne']; ring
    rwa [hid] at hg
  have hd_pos : 0 < 1 - Real.digamma u + Real.log (Real.Gamma u) / x :=
    digamma_log_Gamma_deficit_pos hx
  have hxd_lt : x * (1 - Real.digamma u + Real.log (Real.Gamma u) / x) <
      4195 / 10000 + Real.log u / 2 - 1 / (3 * u) - 1 / (12 * u ^ 2) := by
    have hmul_dig := mul_lt_mul_of_pos_left (log_sub_lt_digamma hu_pos) hx_pos
    have hgam : Real.log (Real.Gamma u) <
        (u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u) := by
      rw [Real.log_Gamma_eq_binetMu hu_pos]
      simpa [one_div] using Real.binetMu_lt_inv_twelve_mul hu_pos
    have hexpand : x * (1 - Real.digamma u + Real.log (Real.Gamma u) / x) =
        x - x * Real.digamma u + Real.log (Real.Gamma u) := by field_simp [hx_pos.ne']
    have halg : x - x * (Real.log u - 1 / (2 * u) - 1 / (12 * u ^ 2)) +
          ((u - 1 / 2) * Real.log u - u + Real.log (2 * Real.pi) / 2 + 1 / (12 * u)) =
        (Real.log (2 * Real.pi) - 1) / 2 + Real.log u / 2 - 1 / (3 * u) -
          1 / (12 * u ^ 2) := by
      rw [show x = u - 1 by dsimp [u]; ring]; field_simp [hu_pos.ne']; ring
    linarith [log_two_pi_sub_one_div_two_lt]
  obtain ⟨A, B, hAB_pos, hAB_ge, hQ_pos⟩ := deficit_poly_pos_of_two_le_nineteen hu2 hu19
  have hd_lt : 1 - Real.digamma u + Real.log (Real.Gamma u) / x < (A + B * u) / x := by
    rw [lt_div_iff₀ hx_pos, mul_comm]; linarith
  have hd_sq_lt : (1 - Real.digamma u + Real.log (Real.Gamma u) / x) ^ 2 < ((A + B * u) / x) ^ 2 :=
    pow_lt_pow_left₀ hd_lt hd_pos.le (by decide)
  have hrat_lt : ((A + B * u) / x) ^ 2 < (3 * u ^ 2 + 2 * u + 1) / (6 * u ^ 3) := by
    rw [show x = u - 1 by dsimp [u]; ring, div_pow,
      div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)]
    linarith
  linarith

end Papers.arxiv_2106_01983
