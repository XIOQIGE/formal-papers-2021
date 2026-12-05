module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_09983.Basic

import PaperLib.Dynamics.DifferenceEquation.Clark

/-!
# Boundedness and Fourier Mode Upper Bounds (`arXiv:2112.09983`)

Boundedness theory and discrete Fourier mode comparison bounds for positive solutions of the
quadratic-rational delay difference equation $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$,
$B < A^2$, $m \ge 1$) and its rescaled normal form $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$
($0 < p < 1$, $m \ge 1$):

1. **Linear delay comparison sequence (`linearDelayUpperSeq`)**: exact solution on `ℤ` of
   $u_{k+1} = 1 + p u_{k-m}$ matching $y$ on $[1 - m, 1]$, monotonic lag comparison bound
   $y_k \le u_k$ for all $k \ge 1 - m$, and geometric convergence $u_n \to \frac{1}{1 - p}$.
2. **Discrete Fourier mode representation (`fourierComparisonSum`)**: closed-form expansion
   over $(m + 1)$-th roots of unity with explicit DFT coefficients
   `fourierComparisonCoeff` satisfying `fourierComparisonSum p m c n = u_n` for all
   $n \in \mathbb{N}$.
3. **Existential and universal boundedness**: non-equilibrium positive solutions bounded on all
   $n \ge 0$ (`exists_bounded_isReducedRatDelaySol`), universal repaired Fourier bounds for
   every positive solution (`IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound`),
   uniform persistence $\liminf_{n \to \infty} y_n > 1$ and $\limsup_{n \to \infty} y_n \le
   \frac{1}{1 - p}$ (`IsReducedRatDelaySol.bddAbove_and_liminf_gt_one`), and rescaled
   bounds for `IsQuadRatDelaySol` (`IsQuadRatDelaySol.exists_bounds`).
4. **Sharpness counterexamples**: explicit positive trajectory with $y_0 = \frac{1}{2} \le 1$
   (`exists_isReducedRatDelaySol_not_one_lt_zero`) and explicit real-valued Fourier mode
   choice violating $y_0 \le u_0$ for every positive solution
   (`exists_coeff_not_fourier_upper_bound`).

## Main declarations

- `IsReducedRatDelaySol.step_int_le_one_add_mul`,
  `IsReducedRatDelaySol.step_le_one_add_mul`: linear upper step inequality
  $y_{n+1} \le 1 + p y_{n-m}$ for $n \ge 1$.
- `linearDelayUpperSeq`, `linearDelayUpperSeq_of_mem_Icc`,
  `linearDelayUpperSeq_step`, `tendsto_linearDelayUpperSeq`,
  `IsReducedRatDelaySol.le_linearDelayUpperSeq`,
  `IsReducedRatDelaySol.le_linearDelayUpperSeq_nat`: linear delay comparison sequence and
  monotone lag comparison bounds.
- `fourierComparisonSum`, `fourierComparisonCoeff`,
  `fourierComparisonSum_fourierComparisonCoeff`,
  `IsReducedRatDelaySol.exists_fourierComparisonSum`: $(m + 1)$-th root-of-unity Fourier
  sum and DFT inversion on $\mathbb{Z}/(m + 1)\mathbb{Z}$.
- `exists_bounded_isReducedRatDelaySol`,
  `IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound`,
  `IsReducedRatDelaySol.bddAbove_and_liminf_gt_one`,
  `IsQuadRatDelaySol.exists_bounds`: existential and universal boundedness theorems.
- `exists_isReducedRatDelaySol_not_one_lt_zero`,
  `exists_coeff_not_fourier_upper_bound`: sharpness counterexamples at $n = 0$ and for
  arbitrary mode coefficients.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 1
(lines 271–288) and Section 2 (lines 307–379):
- `\label{thebound}` (lines 271–288): `Dynamics.le_of_monotone_twoStep_comparison` and
  `Dynamics.le_of_monotone_int_lag_comparison` (from
  `PaperLib.Dynamics.DifferenceEquation.Clark`), applied in
  `IsReducedRatDelaySol.le_linearDelayUpperSeq`.
- `\label{unequat84ng}`, `\label{abdtrne4c2}` (lines 339–346): `linearDelayUpperSeq`,
  `linearDelayUpperSeq_of_mem_Icc`, `linearDelayUpperSeq_step`,
  `IsReducedRatDelaySol.le_linearDelayUpperSeq`.
- `\label{solu7vnt}` (lines 347–372): `fourierComparisonSum`,
  `fourierComparisonCoeff`, `fourierComparisonSum_fourierComparisonCoeff`,
  `IsReducedRatDelaySol.exists_fourierComparisonSum`.
- `\label{boundedsol712}` (lines 312–379): `exists_bounded_isReducedRatDelaySol`,
  `IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound`,
  `IsReducedRatDelaySol.bddAbove_and_liminf_gt_one`,
  `IsQuadRatDelaySol.exists_bounds`.

## Formalization Notes

In `main.tex` (`arXiv:2112.09983v1`,
lines 313–321), the inequality $1 < y_n \le \frac{1}{1 - p} + \sqrt[m+1]{p^n} \sum_{j=1}^{m+1} c_j
(e^{\frac{2\pi i}{m+1}(j-1)})^n$ is stated for $n \in \{0, 1, 2, \dots\}$ with $c_j$ described as
arbitrary constants:
1. For general positive initial conditions on $[-m, 0]$, $y_0$ can lie in $(0, 1]$, so $1 < y_n$
   holds universally for $n \ge 1$ rather than at $n = 0$
   (`exists_isReducedRatDelaySol_not_one_lt_zero`), while existential non-equilibrium
   positive solutions satisfying $1 < y_n$ for all $n \ge 0$ do exist
   (`exists_bounded_isReducedRatDelaySol`).
2. The Fourier coefficients $c_j$ are uniquely determined by the initial values of the linear
   comparison sequence via DFT inversion (`fourierComparisonCoeff`) rather than arbitrary
   constants independent of the trajectory (`exists_coeff_not_fourier_upper_bound`).
-/

@[expose] public section

open scoped Topology
open Dynamics

namespace Papers.arxiv_2112_09983

/-! ### 1. Linear delay comparison sequence and monotone lag comparison -/

section LinearComparison

/-- For $p > 0$ and any positive solution `y` of $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$, every
integer step $k \ge 1$ satisfies $y_{k+1} \le 1 + p y_{k-m}$ since $y_k > 1$. -/
theorem IsReducedRatDelaySol.step_int_le_one_add_mul {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {k : ℤ} (hk : 1 ≤ k) :
    y (k + 1) ≤ 1 + p * y (k - (m : ℤ)) := by
  rw [hy.step_int (by omega)]
  have hlag : 0 ≤ y (k - (m : ℤ)) := (hy.pos_of_ge hp (by omega)).le
  have hsq : 1 ≤ (y k) ^ 2 := one_le_pow₀ (hy.one_lt_of_pos_int hp hk).le
  have hdiv : y (k - (m : ℤ)) / (y k) ^ 2 ≤ y (k - (m : ℤ)) := div_le_self hlag hsq
  linarith [mul_le_mul_of_nonneg_left hdiv hp.le]

/-- Natural-index specialization of `step_int_le_one_add_mul`: for $p > 0$ and $n \ge 1$,
$y_{n+1} \le 1 + p y_{n-m}$. -/
theorem IsReducedRatDelaySol.step_le_one_add_mul {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) {n : ℕ} (hn : 1 ≤ n) :
    y ((n : ℤ) + 1) ≤ 1 + p * y ((n : ℤ) - (m : ℤ)) :=
  hy.step_int_le_one_add_mul hp (by exact_mod_cast hn)

/-- Canonical `ℤ → ℝ` solution of the linear delay recurrence $u_{k+1} = 1 + p u_{k-m}$ matching
`y` on the $(m + 1)$-point initial window $[1 - m, 1]$, defined via Euclidean division of
$k - (1 - m)$ by $m + 1$. -/
noncomputable def linearDelayUpperSeq (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (k : ℤ) : ℝ :=
  1 / (1 - p) +
    p ^ ((k - (1 - (m : ℤ))) / ((m : ℤ) + 1)) *
      (y (1 - (m : ℤ) + (k - (1 - (m : ℤ))) % ((m : ℤ) + 1)) - 1 / (1 - p))

/-- Definitional unfolding of `linearDelayUpperSeq`. -/
theorem linearDelayUpperSeq_def (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (k : ℤ) :
    linearDelayUpperSeq p m y k =
      1 / (1 - p) +
        p ^ ((k - (1 - (m : ℤ))) / ((m : ℤ) + 1)) *
          (y (1 - (m : ℤ) + (k - (1 - (m : ℤ))) % ((m : ℤ) + 1)) - 1 / (1 - p)) := rfl

/-- On the initial window $1 - m \le k \le 1$, `linearDelayUpperSeq p m y` agrees with `y`. -/
theorem linearDelayUpperSeq_of_mem_Icc (p : ℝ) (m : ℕ) (y : ℤ → ℝ) {k : ℤ}
    (hk₁ : 1 - (m : ℤ) ≤ k) (hk₂ : k ≤ 1) :
    linearDelayUpperSeq p m y k = y k := by
  rw [linearDelayUpperSeq_def]
  have hnn : 0 ≤ k - (1 - (m : ℤ)) := by omega
  have hlt : k - (1 - (m : ℤ)) < (m : ℤ) + 1 := by omega
  rw [Int.ediv_eq_zero_of_lt hnn hlt, Int.emod_eq_of_lt hnn hlt, zpow_zero, one_mul,
    show 1 - (m : ℤ) + (k - (1 - (m : ℤ))) = k by omega]
  ring

@[simp, grind =]
theorem linearDelayUpperSeq_init (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (i : Fin (m + 1)) :
    linearDelayUpperSeq p m y (1 - (m : ℤ) + i.val) = y (1 - (m : ℤ) + i.val) :=
  linearDelayUpperSeq_of_mem_Icc p m y (by omega) (by omega)

/-- Shifting `k` by $m + 1$ multiplies the deviation of `linearDelayUpperSeq` from
$\frac{1}{1 - p}$ by $p$, yielding $u_{k+m+1} = 1 + p u_k$ for every $k \in \mathbb{Z}$. -/
theorem linearDelayUpperSeq_add_period {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ)
    (y : ℤ → ℝ) (k : ℤ) :
    linearDelayUpperSeq p m y (k + ((m : ℤ) + 1)) = 1 + p * linearDelayUpperSeq p m y k := by
  have hL : ((m : ℤ) + 1) ≠ 0 := by omega
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hshift : k + ((m : ℤ) + 1) - (1 - (m : ℤ)) =
      (k - (1 - (m : ℤ))) + ((m : ℤ) + 1) * 1 := by omega
  rw [linearDelayUpperSeq_def, linearDelayUpperSeq_def, hshift,
    Int.add_mul_ediv_left _ 1 hL, Int.add_mul_emod_self_left, zpow_add_one₀ hp]
  have heq : 1 + p * (1 / (1 - p)) = 1 / (1 - p) := by field_simp [h1p]; ring
  set a := p ^ ((k - (1 - (m : ℤ))) / ((m : ℤ) + 1))
  set b := y (1 - (m : ℤ) + (k - (1 - (m : ℤ))) % ((m : ℤ) + 1)) - 1 / (1 - p)
  linear_combination -heq

/-- Exact linear delay recurrence $u_{k+1} = 1 + p u_{k-m}$ on all of `ℤ` when $p \notin \{0, 1\}$.
-/
theorem linearDelayUpperSeq_step {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ)
    (y : ℤ → ℝ) (k : ℤ) :
    linearDelayUpperSeq p m y (k + 1) = 1 + p * linearDelayUpperSeq p m y (k - (m : ℤ)) := by
  simpa only [show k - (m : ℤ) + ((m : ℤ) + 1) = k + 1 by omega] using
    linearDelayUpperSeq_add_period hp hp1 m y (k - (m : ℤ))

/-- Euclidean decomposition of `linearDelayUpperSeq` along `ℕ`: for $n \in \mathbb{N}$,
$u_n - \frac{1}{1 - p} = p^{\lfloor n / (m + 1) \rfloor} (u_{n \bmod (m + 1)} - \frac{1}{1 - p})$.
-/
theorem linearDelayUpperSeq_sub_eq_pow_mul {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (m : ℕ)
    (y : ℤ → ℝ) (n : ℕ) :
    linearDelayUpperSeq p m y (n : ℤ) - 1 / (1 - p) =
      p ^ (n / (m + 1)) *
        (linearDelayUpperSeq p m y ((n % (m + 1) : ℕ) : ℤ) - 1 / (1 - p)) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hmul : ∀ q r : ℕ,
      linearDelayUpperSeq p m y (((m + 1) * q + r : ℕ) : ℤ) - 1 / (1 - p) =
        p ^ q * (linearDelayUpperSeq p m y (r : ℤ) - 1 / (1 - p)) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : (((m + 1) * (q + 1) + r : ℕ) : ℤ) =
          (((m + 1) * q + r : ℕ) : ℤ) + ((m : ℤ) + 1) := by push_cast; ring
      rw [hidx, linearDelayUpperSeq_add_period hp hp1 m y]
      have hsub : 1 + p * linearDelayUpperSeq p m y (((m + 1) * q + r : ℕ) : ℤ) - 1 / (1 - p) =
          p * (linearDelayUpperSeq p m y (((m + 1) * q + r : ℕ) : ℤ) - 1 / (1 - p)) := by
        field_simp [h1p]; ring
      rw [hsub, ih, pow_succ']; ring
  simpa only [Nat.div_add_mod n (m + 1)] using hmul (n / (m + 1)) (n % (m + 1))

/-- For $0 < p < 1$, `linearDelayUpperSeq p m y n` converges to $\frac{1}{1 - p}$ as $n \to \infty$.
-/
theorem tendsto_linearDelayUpperSeq {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (m : ℕ) (y : ℤ → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ linearDelayUpperSeq p m y n) Filter.atTop (𝓝 (1 / (1 - p))) := by
  let g : Fin (m + 1) → ℝ := fun r ↦ linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / (m + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun R ↦
      ⟨R * (m + 1), fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hn⟩
  have hpow : Filter.Tendsto (fun n : ℕ ↦ p ^ (n / (m + 1)) * ‖g‖) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp1).comp hdiv).mul_const ‖g‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
  rw [Real.norm_eq_abs, linearDelayUpperSeq_sub_eq_pow_mul hp.ne' hp1.ne m y n, abs_mul,
    abs_of_nonneg (pow_nonneg hp.le _)]
  let r₀ : Fin (m + 1) := ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩
  have hr₀ : |linearDelayUpperSeq p m y ((n % (m + 1) : ℕ) : ℤ) - 1 / (1 - p)| ≤ ‖g‖ := by
    simpa only [g, r₀, Real.norm_eq_abs] using norm_le_pi_norm g r₀
  exact mul_le_mul_of_nonneg_left hr₀ (pow_nonneg hp.le _)

/-- Monotone lag comparison bound: for $0 < p < 1$, every positive solution `y` of
`IsReducedRatDelaySol p m` satisfies $y_k \le \mathrm{linearDelayUpperSeq}\ p\ m\ y\ k$ for all
$k \ge 1 - m$. -/
theorem IsReducedRatDelaySol.le_linearDelayUpperSeq {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hy : IsReducedRatDelaySol p m y) {k : ℤ}
    (hk : 1 - (m : ℤ) ≤ k) :
    y k ≤ linearDelayUpperSeq p m y k := by
  refine le_of_monotone_int_lag_comparison (k := m) (n₀ := 1)
    (g := fun _ (v : Fin (m + 1) → ℝ) ↦ 1 + p * v (Fin.last m))
    (y := y) (u := linearDelayUpperSeq p m y)
    (fun _ _ v₁ v₂ hv ↦ by linarith [mul_le_mul_of_nonneg_left (hv (Fin.last m)) hp.le])
    (fun j hj ↦ by simpa [Fin.val_last] using hy.step_int_le_one_add_mul hp hj)
    (fun j _ ↦ by
      simpa [Fin.val_last] using (linearDelayUpperSeq_step hp.ne' hp1.ne m y j).ge)
    (fun j hj₁ hj₂ ↦ (linearDelayUpperSeq_of_mem_Icc p m y hj₁ hj₂).ge)
    k hk

/-- Natural-index comparison bound: for $0 < p < 1$ and $m \ge 1$, every positive solution `y` of
`IsReducedRatDelaySol p m` satisfies $y_n \le \mathrm{linearDelayUpperSeq}\ p\ m\ y\ n$ for all
$n \in \mathbb{N}$ (including $n = 0$). -/
theorem IsReducedRatDelaySol.le_linearDelayUpperSeq_nat {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) (n : ℕ) :
    y n ≤ linearDelayUpperSeq p m y n :=
  hy.le_linearDelayUpperSeq hp hp1 (by omega)

end LinearComparison

/-! ### 2. Complex root-of-unity Fourier mode representation and DFT inversion -/

section FourierComparison

/-- Complex $(m + 1)$-th root-of-unity Fourier mode comparison sum
$\frac{1}{1 - p} + (p^{1/(m+1)})^n \sum_{j=0}^{m} c_j \bigl(e^{\frac{2\pi i j}{m+1}}\bigr)^n$. -/
noncomputable def fourierComparisonSum (p : ℝ) (m : ℕ) (c : Fin (m + 1) → ℂ) (n : ℕ) : ℂ :=
  1 / (1 - (p : ℂ)) +
    (((p : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ n *
      ∑ j : Fin (m + 1),
        c j * (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n

/-- Definitional unfolding of `fourierComparisonSum`. -/
theorem fourierComparisonSum_def (p : ℝ) (m : ℕ) (c : Fin (m + 1) → ℂ) (n : ℕ) :
    fourierComparisonSum p m c n =
      1 / (1 - (p : ℂ)) +
        (((p : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ n *
          ∑ j : Fin (m + 1),
            c j * (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n :=
  rfl

@[simp, grind =]
theorem fourierComparisonSum_apply (p : ℝ) (m : ℕ) (c : Fin (m + 1) → ℂ) (n : ℕ) :
    fourierComparisonSum p m c n =
      1 / (1 - (p : ℂ)) +
        (((p : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ n *
          ∑ j : Fin (m + 1),
            c j * (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n :=
  rfl

/-- Discrete Fourier transform coefficients on `Fin (m + 1)` recovering the normalized initial
values $(u_r - \frac{1}{1 - p}) / (p^{1/(m+1)})^r$ of `linearDelayUpperSeq p m y`. -/
noncomputable def fourierComparisonCoeff (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (j : Fin (m + 1)) : ℂ :=
  (1 / ((m : ℂ) + 1)) *
    ∑ r : Fin (m + 1),
      (((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) /
          ((p ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ r.val) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1))

/-- Definitional unfolding of `fourierComparisonCoeff`. -/
theorem fourierComparisonCoeff_def (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (j : Fin (m + 1)) :
    fourierComparisonCoeff p m y j =
      (1 / ((m : ℂ) + 1)) *
        ∑ r : Fin (m + 1),
          (((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) /
              ((p ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ r.val) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1)) :=
  rfl

@[simp, grind =]
theorem fourierComparisonCoeff_apply (p : ℝ) (m : ℕ) (y : ℤ → ℝ) (j : Fin (m + 1)) :
    fourierComparisonCoeff p m y j =
      (1 / ((m : ℂ) + 1)) *
        ∑ r : Fin (m + 1),
          (((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) /
              ((p ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ r.val) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1)) :=
  rfl

private lemma sum_roots_of_unity_orthog (m n : ℕ) (r : Fin (m + 1)) :
    (∑ j : Fin (m + 1),
      Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1)) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n) =
      if r.val = n % (m + 1) then ((m : ℂ) + 1) else 0 := by
  have hm_ne : ((m : ℂ) + 1) ≠ 0 := by norm_cast
  let w : ℂ := 2 * Real.pi * Complex.I * ((n : ℂ) - (r.val : ℂ)) / ((m : ℂ) + 1)
  let ζ : ℂ := Complex.exp w
  have hterm : ∀ j : Fin (m + 1),
      Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1)) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n =
        ζ ^ j.val := fun j ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : -2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1) +
        (n : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1)) =
        (j.val : ℂ) * w := by dsimp only [w]; ring
    rw [hexp, Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) (m + 1)]
  split_ifs with hmod
  · have hdiv : ((n : ℂ) - (r.val : ℂ)) = (((n / (m + 1) : ℕ) : ℂ)) * ((m : ℂ) + 1) := by
      have hnat : (m + 1) * (n / (m + 1)) + r.val = n := by rw [hmod, Nat.div_add_mod]
      have hcast : (((m + 1) * (n / (m + 1)) + r.val : ℕ) : ℂ) = (n : ℂ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      linear_combination -hcast
    have hζ1 : ζ = 1 := by
      dsimp only [ζ, w]
      rw [hdiv, show 2 * Real.pi * Complex.I * (((n / (m + 1) : ℕ) : ℂ) * ((m : ℂ) + 1)) /
          ((m : ℂ) + 1) = ((n / (m + 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm_ne],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1]
  · have hζ_pow : ζ ^ (m + 1) = 1 := by
      dsimp only [ζ, w]
      rw [← Complex.exp_nat_mul, Nat.cast_add, Nat.cast_one,
        show ((m : ℂ) + 1) * (2 * Real.pi * Complex.I * ((n : ℂ) - (r.val : ℂ)) / ((m : ℂ) + 1)) =
          (((n : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hm_ne],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((n : ℂ) - (r.val : ℂ))) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * ((m : ℂ) + 1)) := by
        dsimp only [w] at hk
        have hk' := congrArg (· * ((m : ℂ) + 1)) hk
        rw [div_mul_cancel₀ _ hm_ne] at hk'
        linear_combination hk'
      have hint : (n : ℤ) - (r.val : ℤ) = k * ((m : ℤ) + 1) := by
        exact_mod_cast mul_left_cancel₀ hpi_ne hmul
      have hrem : ((n : ℤ) % ((m : ℤ) + 1)) = (r.val : ℤ) := by
        rw [show (n : ℤ) = (r.val : ℤ) + ((m : ℤ) + 1) * k by linarith,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)]
      exact hmod (by exact_mod_cast hrem.symm)
    have hgeom := geom_sum_mul ζ (m + 1)
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Exact DFT inversion identity: for $0 < p < 1$, evaluating `fourierComparisonSum` at
`fourierComparisonCoeff p m y` yields `linearDelayUpperSeq p m y n` as a complex number for all
$n \in \mathbb{N}$. -/
theorem fourierComparisonSum_fourierComparisonCoeff {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (m : ℕ) (y : ℤ → ℝ) (n : ℕ) :
    fourierComparisonSum p m (fourierComparisonCoeff p m y) n =
      (linearDelayUpperSeq p m y n : ℂ) := by
  have hm_ne : ((m : ℂ) + 1) ≠ 0 := by norm_cast
  have hm_real_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  let ρ : ℝ := p ^ ((1 : ℝ) / ((m : ℝ) + 1))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp _
  have hρ_pow : ρ ^ (m + 1) = p := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel hm_real_ne, Real.rpow_one]
  let r₀ : Fin (m + 1) := ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩
  have hinner :
      (∑ j : Fin (m + 1), fourierComparisonCoeff p m y j *
        (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n) =
        (((linearDelayUpperSeq p m y (r₀.val : ℤ) - 1 / (1 - p)) / (ρ ^ r₀.val) : ℝ) : ℂ) := by
    simp_rw [fourierComparisonCoeff_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcongr : ∀ r : Fin (m + 1),
        (∑ j : Fin (m + 1), 1 / ((m : ℂ) + 1) *
          ((((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) / (ρ ^ r.val) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1))) *
            (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n) =
        if r = r₀ then
          (((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) / (ρ ^ r.val) : ℝ) : ℂ)
        else 0 := fun r ↦ by
      have hfactor :
          (∑ j : Fin (m + 1), 1 / ((m : ℂ) + 1) *
            ((((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) / (ρ ^ r.val) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1))) *
              (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n) =
          (1 / ((m : ℂ) + 1) *
            (((linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)) / (ρ ^ r.val) : ℝ) : ℂ)) *
            ∑ j : Fin (m + 1),
              Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / ((m : ℂ) + 1)) *
                (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / ((m : ℂ) + 1))) ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, sum_roots_of_unity_orthog m n r]
      have hr_iff : (r.val = n % (m + 1)) ↔ r = r₀ := (Fin.ext_iff (a := r) (b := r₀)).symm
      rw [if_congr hr_iff rfl rfl]
      split_ifs with hrr
      · field_simp [hm_ne]
      · simp
    rw [Finset.sum_congr rfl fun r _ ↦ hcongr r, Fintype.sum_ite_eq']
  rw [fourierComparisonSum_apply, hinner]
  have hreal : 1 / (1 - p) + ρ ^ n *
      ((linearDelayUpperSeq p m y (r₀.val : ℤ) - 1 / (1 - p)) / (ρ ^ r₀.val)) =
      linearDelayUpperSeq p m y n := by
    have hρn : ρ ^ n = p ^ (n / (m + 1)) * ρ ^ r₀.val := by
      conv_lhs => rw [← Nat.div_add_mod n (m + 1), pow_add, pow_mul, hρ_pow]
    have hρ_r_ne : ρ ^ r₀.val ≠ 0 := pow_ne_zero _ hρ_pos.ne'
    have hsub := linearDelayUpperSeq_sub_eq_pow_mul hp.ne' hp1.ne m y n
    have hprod : ρ ^ n * ((linearDelayUpperSeq p m y (r₀.val : ℤ) - 1 / (1 - p)) / (ρ ^ r₀.val)) =
        p ^ (n / (m + 1)) * (linearDelayUpperSeq p m y ((n % (m + 1) : ℕ) : ℤ) - 1 / (1 - p)) := by
      rw [hρn]; dsimp only [r₀]; field_simp [hρ_r_ne]
    linarith
  rw [← hreal]; push_cast; rfl

/-- At `fourierComparisonCoeff p m y`, `fourierComparisonSum` has zero imaginary part for all
$n \in \mathbb{N}$ when $0 < p < 1$. -/
theorem fourierComparisonSum_fourierComparisonCoeff_im {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (m : ℕ) (y : ℤ → ℝ) (n : ℕ) :
    (fourierComparisonSum p m (fourierComparisonCoeff p m y) n).im = 0 := by
  rw [fourierComparisonSum_fourierComparisonCoeff hp hp1 m y n, Complex.ofReal_im]

/-- At `fourierComparisonCoeff p m y`, the real part of `fourierComparisonSum` equals
`linearDelayUpperSeq p m y n` for all $n \in \mathbb{N}$ when $0 < p < 1$. -/
theorem fourierComparisonSum_fourierComparisonCoeff_re {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (m : ℕ) (y : ℤ → ℝ) (n : ℕ) :
    (fourierComparisonSum p m (fourierComparisonCoeff p m y) n).re =
      linearDelayUpperSeq p m y n := by
  rw [fourierComparisonSum_fourierComparisonCoeff hp hp1 m y n, Complex.ofReal_re]

/-- For $0 < p < 1$, $m \ge 1$, and any positive solution `y` of `IsReducedRatDelaySol p m`, there
exist Fourier mode coefficients `c : Fin (m + 1) → ℂ` such that `fourierComparisonSum p m c n` is
real, equals `linearDelayUpperSeq p m y n`, and upper-bounds `y n` for all $n \in \mathbb{N}$. -/
theorem IsReducedRatDelaySol.exists_fourierComparisonSum {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    ∃ c : Fin (m + 1) → ℂ, ∀ n : ℕ,
      (fourierComparisonSum p m c n).im = 0 ∧
      linearDelayUpperSeq p m y n = (fourierComparisonSum p m c n).re ∧
      y n ≤ (fourierComparisonSum p m c n).re := by
  refine ⟨fourierComparisonCoeff p m y, fun n ↦ ?_⟩
  have hre := fourierComparisonSum_fourierComparisonCoeff_re hp hp1 m y n
  exact ⟨fourierComparisonSum_fourierComparisonCoeff_im hp hp1 m y n, hre.symm,
    hre ▸ hy.le_linearDelayUpperSeq_nat hp hp1 hm n⟩

end FourierComparison

/-! ### 3. Existential and universal boundedness theorems -/

section Boundedness

/-- Universal repaired Fourier bound: for $0 < p < 1$ and $m \ge 1$, every positive solution `y` of
`IsReducedRatDelaySol p m` satisfies $1 < y_n$ for all $n \ge 1$ together with a real-valued
root-of-unity Fourier upper bound $y_n \le (\mathrm{fourierComparisonSum}\ p\ m\ c\ n).\mathrm{re}$
for all $n \in \mathbb{N}$. -/
theorem IsReducedRatDelaySol.one_lt_and_exists_fourier_upper_bound {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    (∀ n : ℕ, 1 ≤ n → 1 < y n) ∧
      ∃ c : Fin (m + 1) → ℂ, ∀ n : ℕ,
        (fourierComparisonSum p m c n).im = 0 ∧ y n ≤ (fourierComparisonSum p m c n).re := by
  rcases hy.exists_fourierComparisonSum hp hp1 hm with ⟨c, hc⟩
  exact ⟨fun n hn ↦ hy.one_lt_nat hp hn, c, fun n ↦ ⟨(hc n).1, (hc n).2.2⟩⟩

/-- Universal boundedness, uniform persistence, and guarded asymptotic extrema for
`IsReducedRatDelaySol p m` ($0 < p < 1$, $m \ge 1$):
- `linearDelayUpperSeq p m y n` converges to $\frac{1}{1 - p}$;
- there exists $M > 1$ with $y_n \le M$ for all $n \in \mathbb{N}$ and
  $1 + p / M^2 \le y_n$ for all $n \ge m + 2$;
- `y` is bounded above and below along `Filter.atTop` (guarding both `liminf` and `limsup`), with
  $1 < \liminf_{n \to \infty} y_n$ and $\limsup_{n \to \infty} y_n \le \frac{1}{1 - p}$. -/
theorem IsReducedRatDelaySol.bddAbove_and_liminf_gt_one {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    Filter.Tendsto (fun n : ℕ ↦ linearDelayUpperSeq p m y n) Filter.atTop (𝓝 (1 / (1 - p))) ∧
      (∃ M > 1, (∀ n : ℕ, y n ≤ M) ∧ ∀ n : ℕ, m + 2 ≤ n → 1 + p / M ^ 2 ≤ y n) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
      1 < Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop ≤ 1 / (1 - p) := by
  have htend := tendsto_linearDelayUpperSeq hp hp1 m y
  let g : Fin (m + 1) → ℝ := fun r ↦ linearDelayUpperSeq p m y (r.val : ℤ) - 1 / (1 - p)
  let M : ℝ := 1 / (1 - p) + ‖g‖
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1_lt_div : 1 < 1 / (1 - p) := (one_lt_div h1p_pos).mpr (by linarith)
  have hM_gt : 1 < M := lt_of_lt_of_le h1_lt_div (le_add_of_nonneg_right (norm_nonneg g))
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt
  have hy_le_M : ∀ n : ℕ, y n ≤ M := fun n ↦ by
    have hyn := hy.le_linearDelayUpperSeq_nat hp hp1 hm n
    have hsub := linearDelayUpperSeq_sub_eq_pow_mul hp.ne' hp1.ne m y n
    let r₀ : Fin (m + 1) := ⟨n % (m + 1), Nat.mod_lt n (Nat.succ_pos m)⟩
    have hr₀ : linearDelayUpperSeq p m y ((n % (m + 1) : ℕ) : ℤ) - 1 / (1 - p) ≤ ‖g‖ :=
      (le_abs_self _).trans (by simpa only [g, r₀, Real.norm_eq_abs] using norm_le_pi_norm g r₀)
    have hmul : p ^ (n / (m + 1)) *
        (linearDelayUpperSeq p m y ((n % (m + 1) : ℕ) : ℤ) - 1 / (1 - p)) ≤ ‖g‖ :=
      (mul_le_mul_of_nonneg_left hr₀ (pow_nonneg hp.le _)).trans
        (mul_le_of_le_one_left (norm_nonneg g) (pow_le_one₀ hp.le hp1.le))
    exact hyn.trans (by dsimp only [M]; linarith)
  have hy_persist : ∀ n : ℕ, m + 2 ≤ n → 1 + p / M ^ 2 ≤ y n := fun n hn ↦ by
    let k : ℕ := n - 1
    rw [show (n : ℤ) = (k : ℤ) + 1 by omega, hy.step k]
    have hlag_ge : 1 ≤ y ((k : ℤ) - (m : ℤ)) := by
      rw [show (k : ℤ) - (m : ℤ) = ((k - m : ℕ) : ℤ) by omega]
      exact (hy.one_lt_nat hp (by omega)).le
    have hyk_pos : 0 < y (k : ℤ) := hy.pos_nat hp k
    have hyk_sq_pos : 0 < (y (k : ℤ)) ^ 2 := pow_pos hyk_pos 2
    have hdiv_le : 1 / M ^ 2 ≤ y ((k : ℤ) - (m : ℤ)) / (y (k : ℤ)) ^ 2 :=
      ((one_div_le_one_div (pow_pos hM_pos 2) hyk_sq_pos).mpr
        (pow_le_pow_left₀ hyk_pos.le (hy_le_M k) 2)).trans
        (div_le_div_of_nonneg_right hlag_ge hyk_sq_pos.le)
    linarith [mul_le_mul_of_nonneg_left hdiv_le hp.le, show p * (1 / M ^ 2) = p / M ^ 2 by ring]
  have hev_upper : ∀ᶠ n : ℕ in Filter.atTop, y n ≤ M := Filter.Eventually.of_forall hy_le_M
  have hev_lower : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ y n :=
    Filter.Eventually.of_forall fun n ↦ (hy.pos_nat hp n).le
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) := ⟨M, hev_upper⟩
  have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop hev_lower
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) := ⟨0, hev_lower⟩
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) :=
    Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop hev_upper
  have hliminf : 1 < Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop := by
    have hev_p : ∀ᶠ n : ℕ in Filter.atTop, 1 + p / M ^ 2 ≤ y n :=
      Filter.eventually_atTop.mpr ⟨m + 2, hy_persist⟩
    have hle := Filter.le_liminf_of_le hcobdd_ge hev_p
    have hpM : 0 < p / M ^ 2 := div_pos hp (pow_pos hM_pos 2)
    linarith
  have hlimsup : Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop ≤ 1 / (1 - p) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_u : ∀ᶠ n : ℕ in Filter.atTop, linearDelayUpperSeq p m y n < 1 / (1 - p) + ε :=
      htend.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    exact Filter.limsup_le_of_le hcobdd_le
      (hev_u.mono fun n hn ↦ (hy.le_linearDelayUpperSeq_nat hp hp1 hm n).trans hn.le)
  exact ⟨htend, ⟨M, hM_gt, hy_le_M, hy_persist⟩, hbdd_le, hcobdd_le, hbdd_ge, hcobdd_ge,
    hliminf, hlimsup⟩

/-- Existential boundedness on all $n \ge 0$: for $0 < p < 1$ and $m \ge 1$, there exist a
non-equilibrium positive solution `y` of `IsReducedRatDelaySol p m` and Fourier coefficients
`c : Fin (m + 1) → ℂ` such that `fourierComparisonSum p m c n` is real,
$1 < y_n \le (\mathrm{fourierComparisonSum}\ p\ m\ c\ n).\mathrm{re}$ holds for every
$n \in \mathbb{N}$ (including $n = 0$), and `{y n | n : ℕ}` is bounded above. -/
theorem exists_bounded_isReducedRatDelaySol {p : ℝ} {m : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) :
    ∃ (y : ℤ → ℝ) (c : Fin (m + 1) → ℂ),
      IsReducedRatDelaySol p m y ∧
      (∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) ∧
      (∀ n : ℕ, (fourierComparisonSum p m c n).im = 0 ∧
        1 < y n ∧ y n ≤ (fourierComparisonSum p m c n).re) ∧
      BddAbove (Set.range fun n : ℕ ↦ y n) := by
  let init : Fin (m + 1) → ℝ := fun _ ↦ reducedRatEq p + 1
  let y : ℤ → ℝ := reducedRatOrbit p m init
  have heq_gt : 1 < reducedRatEq p := one_lt_reducedRatEq hp
  have hy : IsReducedRatDelaySol p m y :=
    isReducedRatDelaySol_reducedRatOrbit fun _ ↦ by dsimp only [init]; linarith
  have hy0 : y 0 = reducedRatEq p + 1 := by
    simpa [y, init] using reducedRatOrbit_of_mem_Icc p m init (by omega) le_rfl
  rcases hy.exists_fourierComparisonSum hp hp1 hm with ⟨c, hc⟩
  rcases (hy.bddAbove_and_liminf_gt_one hp hp1 hm).2.1 with ⟨M, _, hM, _⟩
  refine ⟨y, c, hy, ⟨0, by omega, by rw [hy0]; linarith⟩, fun n ↦ ?_, ⟨M, ?_⟩⟩
  · refine ⟨(hc n).1, ?_, (hc n).2.2⟩
    rcases n with _ | n'
    · simp only [Nat.cast_zero, hy0]; linarith
    · exact hy.one_lt_nat hp (Nat.succ_le_succ (Nat.zero_le n'))
  · rintro _ ⟨n, rfl⟩; exact hM n

/-- Transfer of boundedness to `IsQuadRatDelaySol A B m`: when $A > 0$, $B > 0$, $B < A^2$, and
$m \ge 1$, every positive solution `x` admits $M > A$ such that $x_n \le M$ for all
$n \in \mathbb{N}$ and $A < x_n \le M$ for all $n \ge 1$. -/
theorem IsQuadRatDelaySol.exists_bounds {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hBA : B < A ^ 2) (hm : 1 ≤ m)
    (hx : IsQuadRatDelaySol A B m x) :
    ∃ M > A, (∀ n : ℕ, x n ≤ M) ∧ ∀ n : ℕ, 1 ≤ n → A < x n ∧ x n ≤ M := by
  have hp : 0 < B / A ^ 2 := div_pos hB (pow_pos hA 2)
  have hp1 : B / A ^ 2 < 1 := (div_lt_one (pow_pos hA 2)).mpr hBA
  have hy : IsReducedRatDelaySol (B / A ^ 2) m (fun k ↦ x k / A) :=
    (isReducedRatDelaySol_div_iff hA).mpr hx
  rcases (hy.bddAbove_and_liminf_gt_one hp hp1 hm).2.1 with ⟨M₀, hM₀_gt, hM₀, _⟩
  refine ⟨M₀ * A, by simpa using mul_lt_mul_of_pos_right hM₀_gt hA, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · exact (div_le_iff₀ hA).mp (hM₀ n)
  · exact ⟨hx.lt_nat hA hB hn, (div_le_iff₀ hA).mp (hM₀ n)⟩

end Boundedness

/-! ### 4. Sharpness counterexamples for $n = 0$ and arbitrary Fourier coefficients -/

section Counterexamples

/-- Explicit counterexample at $p = \frac{1}{2}$ ($0 < p < 1$) and $m = 1$: the positive trajectory
`reducedRatOrbit (1 / 2) 1 ![1, 1 / 2]` satisfies `IsReducedRatDelaySol (1 / 2) 1 y` with
$y_0 = \frac{1}{2} \le 1$, showing that $1 < y_n$ holds universally for $n \ge 1$ rather than at
$n = 0$. -/
theorem exists_isReducedRatDelaySol_not_one_lt_zero :
    ∃ y : ℤ → ℝ, IsReducedRatDelaySol (1 / 2) 1 y ∧ y 0 ≤ 1 ∧ ¬ 1 < y 0 := by
  let init : Fin 2 → ℝ := ![1, 1 / 2]
  have hinit : ∀ i : Fin 2, 0 < init i := fun i ↦ by fin_cases i <;> simp [init]
  let y : ℤ → ℝ := reducedRatOrbit (1 / 2) 1 init
  have hy0 : y 0 = 1 / 2 := by
    simpa [y, init] using reducedRatOrbit_init (1 / 2) 1 init (1 : Fin 2)
  refine ⟨y, isReducedRatDelaySol_reducedRatOrbit hinit, by linarith, by linarith⟩

/-- For any $0 < p < 1$ and $m \in \mathbb{N}$, choosing $c_0 = -2 / (1 - p)$ and $c_j = 0$ for
$j \ne 0$ yields a real-valued `fourierComparisonSum` whose value at $n = 0$ is strictly negative,
so no positive solution `IsReducedRatDelaySol p m y` satisfies
$y_0 \le (\mathrm{fourierComparisonSum}\ p\ m\ c\ 0).\mathrm{re}$. -/
theorem exists_coeff_not_fourier_upper_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ∃ c : Fin (m + 1) → ℂ,
      (∀ n : ℕ, (fourierComparisonSum p m c n).im = 0) ∧
      (fourierComparisonSum p m c 0).re < 0 ∧
      ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
        ¬ y 0 ≤ (fourierComparisonSum p m c 0).re := by
  let c : Fin (m + 1) → ℂ := Pi.single 0 (((-2 / (1 - p) : ℝ) : ℂ))
  have hsum : ∀ n : ℕ,
      fourierComparisonSum p m c n =
        ((1 / (1 - p) + (p ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ n * (-2 / (1 - p)) : ℝ) : ℂ) := by
    intro n
    rw [fourierComparisonSum_apply, Fintype.sum_eq_single (0 : Fin (m + 1))
      (fun j hj ↦ by simp [c, hj])]
    simp [c]
  have hre0 : (fourierComparisonSum p m c 0).re = -1 / (1 - p) := by
    rw [hsum 0, Complex.ofReal_re, pow_zero, one_mul]
    have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp [h1p]; ring
  have hneg : (fourierComparisonSum p m c 0).re < 0 := by
    rw [hre0]; exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hp1)
  refine ⟨c, fun n ↦ by rw [hsum n, Complex.ofReal_im], hneg, fun y hy hle ↦ ?_⟩
  have hy0_pos : 0 < y 0 := hy.pos_of_ge hp (by omega)
  linarith

end Counterexamples

end Papers.arxiv_2112_09983
