module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.Clark
public import Papers.arxiv_2112_09983.Boundedness

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Local and Global Asymptotic Stability (`arXiv:2112.09983`)

Local and global asymptotic stability analysis around the unique positive equilibrium
$\bar{y} = \frac{1 + \sqrt{1 + 4p}}{2}$ of $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ ($p > 0$,
$m \ge 1$) and its unscaled form $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$):

1. **Linearization about $\bar{y}$**: partial-derivative coefficients `reducedRatLinCoeff`,
   Fréchet differentiability `hasFDerivAt_reducedRatStep_eq` of `reducedRatStep p m` at
   `fun _ ↦ reducedRatEq p`, and the characteristic polynomial identity
   `charpoly_clarkCompanion_reducedRatLinCoeff` ($\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m -
   \frac{p}{\bar{y}^2} = 0$).
2. **Local asymptotic stability for $0 < p < 3/4$ (Theorem 10)**: exact $\ell^1$ coefficient sum
   `sum_abs_reducedRatLinCoeff_eq`, radical simplification `div_sq_reducedRatEq_eq_sub_sqrt`,
   equivalence `sum_abs_reducedRatLinCoeff_lt_one_iff`, state-space local asymptotic stability
   `isDiscreteLocallyAsymptoticallyStable_lagShiftMap_reducedRatStep`, scalar trajectory local
   asymptotic stability `isLocallyAsymptoticallyStable_reducedRatEq`, and rescaled transfer
   `isLocallyAsymptoticallyStable_quadRatEq` ($0 < B < \frac{3}{4} A^2$).
3. **Global asymptotic stability for $0 < p \le 1/2$ (Theorem 11)**: asymptotic extrema bounds
   $I \ge 1 + p I / S^2$ (`IsReducedRatDelaySol.liminf_ge_one_add_mul_div_sq`) and
   $S \le 1 + p S / I^2$ (`IsReducedRatDelaySol.limsup_le_one_add_mul_div_sq`), the inequality
   $(S - I)(1 - p(1/S + 1/I)) \le 0$ (`IsReducedRatDelaySol.limsup_sub_liminf_mul_le_zero`),
   global convergence `IsReducedRatDelaySol.tendsto_reducedRatEq_of_le_half`, and global
   asymptotic stability (`isGloballyAsymptoticallyStable_reducedRatEq_of_le_half`,
   `isGloballyAsymptoticallyStable_reducedRatEq`, `isGloballyAsymptoticallyStable_quadRatEq`).
4. **Conjecture 12**: formal statement `TasdemirGocenSoykanConjecture` for $p \in [1/2, 3/4)$
   and conditional global asymptotic stability on $0 < p < 3/4$
   (`isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture`).

## Main declarations

- `reducedRatLinCoeff`, `hasFDerivAt_reducedRatStep_eq`,
  `charpoly_clarkCompanion_reducedRatLinCoeff`: linearization and characteristic polynomial at
  $\bar{y}$.
- `sum_abs_reducedRatLinCoeff_eq`, `div_sq_reducedRatEq_eq_sub_sqrt`,
  `sum_abs_reducedRatLinCoeff_lt_one_iff`,
  `isDiscreteLocallyAsymptoticallyStable_lagShiftMap_reducedRatStep`,
  `isLocallyAsymptoticallyStable_reducedRatEq`, `isLocallyAsymptoticallyStable_quadRatEq`:
  Theorem 10 local asymptotic stability.
- `IsReducedRatDelaySol.liminf_ge_one_add_mul_div_sq`,
  `IsReducedRatDelaySol.limsup_le_one_add_mul_div_sq`,
  `IsReducedRatDelaySol.limsup_sub_liminf_mul_le_zero`,
  `IsReducedRatDelaySol.tendsto_reducedRatEq_of_le_half`,
  `isGloballyAsymptoticallyStable_reducedRatEq_of_le_half`,
  `isGloballyAsymptoticallyStable_reducedRatEq`, `isGloballyAsymptoticallyStable_quadRatEq`:
  Theorem 11 global asymptotic stability.
- `TasdemirGocenSoykanConjecture`, `tasdemirGocenSoykanConjecture_iff`,
  `isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture`: Conjecture 12.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 5
(lines 483–598):
- Linearization and `\label{linearizedeqlastngy4}`, `\label{characteris5mby68d}` (lines 489–520):
  `reducedRatLinCoeff`, `hasFDerivAt_reducedRatStep_eq`,
  `charpoly_clarkCompanion_reducedRatLinCoeff`.
- `\label{localstablethe}` (Theorem 10, lines 522–558): `sum_abs_reducedRatLinCoeff_eq`,
  `div_sq_reducedRatEq_eq_sub_sqrt`, `sum_abs_reducedRatLinCoeff_lt_one_iff`,
  `isDiscreteLocallyAsymptoticallyStable_lagShiftMap_reducedRatStep`,
  `isLocallyAsymptoticallyStable_reducedRatEq`, `isLocallyAsymptoticallyStable_quadRatEq`.
- Theorem 11 (lines 560–592): `IsReducedRatDelaySol.liminf_ge_one_add_mul_div_sq`,
  `IsReducedRatDelaySol.limsup_le_one_add_mul_div_sq`,
  `IsReducedRatDelaySol.limsup_sub_liminf_mul_le_zero`,
  `IsReducedRatDelaySol.tendsto_reducedRatEq_of_le_half`,
  `isGloballyAsymptoticallyStable_reducedRatEq_of_le_half`,
  `isGloballyAsymptoticallyStable_reducedRatEq`, `isGloballyAsymptoticallyStable_quadRatEq`.
- Conjecture 12 (lines 594–598): `TasdemirGocenSoykanConjecture`,
  `tasdemirGocenSoykanConjecture_iff`, `isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Dynamics
open scoped Topology Matrix Polynomial

namespace Papers.arxiv_2112_09983

/-! ### 1. Linearization and characteristic polynomial about $\bar{y}$ -/

section Linearization

/-- Partial-derivative coefficients $q_0 = -2p/\bar{y}^2$, $q_m = p/\bar{y}^2$ (for $m \ge 1$),
and $q_i = 0$ otherwise, of `reducedRatStep p m` at the equilibrium `fun _ ↦ reducedRatEq p`. -/
noncomputable def reducedRatLinCoeff (p : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then -2 * p / (reducedRatEq p) ^ 2
  else if i = Fin.last m then p / (reducedRatEq p) ^ 2
  else 0

/-- Definitional unfolding of `reducedRatLinCoeff`. -/
theorem reducedRatLinCoeff_def (p : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    reducedRatLinCoeff p m i =
      if i = 0 then -2 * p / (reducedRatEq p) ^ 2
      else if i = Fin.last m then p / (reducedRatEq p) ^ 2
      else 0 := rfl

@[simp, grind =]
theorem reducedRatLinCoeff_zero (p : ℝ) (m : ℕ) :
    reducedRatLinCoeff p m 0 = -2 * p / (reducedRatEq p) ^ 2 := rfl

@[simp, grind =]
theorem reducedRatLinCoeff_last {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    reducedRatLinCoeff p m (Fin.last m) = p / (reducedRatEq p) ^ 2 := by
  have hne : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  simp [reducedRatLinCoeff_def, hne]

/-- Off-endpoint entries of `reducedRatLinCoeff p m` vanish. -/
theorem reducedRatLinCoeff_of_ne {p : ℝ} {m : ℕ} {i : Fin (m + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last m) :
    reducedRatLinCoeff p m i = 0 := by
  simp [reducedRatLinCoeff_def, hi0, hil]

private lemma fin_last_mem_univ_erase_zero {m : ℕ} (hm : 1 ≤ m) :
    (Fin.last m : Fin (m + 1)) ∈ Finset.univ.erase (0 : Fin (m + 1)) := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

/-- Fréchet derivative of `reducedRatStep p m` at `fun _ : Fin (m + 1) ↦ reducedRatEq p` for
$p > 0$ and $m \ge 1$. -/
theorem hasFDerivAt_reducedRatStep_eq {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    HasFDerivAt (reducedRatStep p m)
      (∑ i : Fin (m + 1),
        (reducedRatLinCoeff p m i • ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ))
      (fun _ : Fin (m + 1) ↦ reducedRatEq p) := by
  let u₀ : Fin (m + 1) → ℝ := fun _ ↦ reducedRatEq p
  let ybar : ℝ := reducedRatEq p
  have hybar_ne : ybar ≠ 0 := reducedRatEq_ne_zero hp
  have hsq_ne : ((u₀ 0) ^ 2) ≠ 0 := pow_ne_zero 2 hybar_ne
  have hnum : HasFDerivAt (fun u : Fin (m + 1) → ℝ ↦ u (Fin.last m))
      (ContinuousLinearMap.proj (Fin.last m)) u₀ :=
    hasFDerivAt_apply (𝕜 := ℝ) (Fin.last m) u₀
  have hden0 : HasFDerivAt (fun u : Fin (m + 1) → ℝ ↦ u 0)
      (ContinuousLinearMap.proj (0 : Fin (m + 1))) u₀ :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (m + 1)) u₀
  have hden : HasFDerivAt (fun u : Fin (m + 1) → ℝ ↦ (u 0) ^ 2)
      (((2 : ℕ) • (u₀ 0) ^ (2 - 1)) • ContinuousLinearMap.proj (0 : Fin (m + 1))) u₀ :=
    hden0.pow 2
  have hquot := hnum.mul ((hasFDerivAt_inv hsq_ne).comp u₀ hden)
  have hstep := (hasFDerivAt_const (1 : ℝ) u₀).add (hquot.const_mul p)
  have hstep' : HasFDerivAt (reducedRatStep p m)
      (p • ((u₀ (Fin.last m)) •
          ((ContinuousLinearMap.toSpanSingleton ℝ (-(((u₀ 0) ^ 2) ^ 2)⁻¹)).comp
            (((2 : ℕ) • (u₀ 0) ^ (2 - 1)) • ContinuousLinearMap.proj (0 : Fin (m + 1)))) +
        ((u₀ 0) ^ 2)⁻¹ • ContinuousLinearMap.proj (Fin.last m))) u₀ := by
    convert hstep using 2
    · ext u
      simp [div_eq_mul_inv]
    · simp
  refine hasFDerivAt_sum_smul_proj_of_eq hstep' fun v ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
    Finset.sum_eq_single (Fin.last m)]
  · simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, reducedRatLinCoeff_zero,
      reducedRatLinCoeff_last hm, u₀]
    dsimp only [ybar] at hybar_ne
    rw [← inv_pow, ← inv_pow]
    field_simp [hybar_ne]
    ring
  · intro i hi hne
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    rw [reducedRatLinCoeff_of_ne hi0 hne, zero_mul]
  · intro hnot
    exact absurd (fin_last_mem_univ_erase_zero hm) hnot

/-- Characteristic polynomial of `Matrix.clarkCompanion (reducedRatLinCoeff p m)` (Eq. (22)):
$\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2}$ for $m \ge 1$. -/
theorem charpoly_clarkCompanion_reducedRatLinCoeff (p : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly =
      Polynomial.X ^ (m + 1) +
        Polynomial.C (2 * p / (reducedRatEq p) ^ 2) * Polynomial.X ^ m -
        Polynomial.C (p / (reducedRatEq p) ^ 2) := by
  rw [Matrix.charpoly_clarkCompanion,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
    Finset.sum_eq_single (Fin.last m)]
  · simp only [Fin.val_zero, Nat.sub_zero, reducedRatLinCoeff_zero, Fin.val_last, Nat.sub_self,
      pow_zero, mul_one, reducedRatLinCoeff_last hm]
    have hneg : Polynomial.C (-2 * p / (reducedRatEq p) ^ 2) =
        -Polynomial.C (2 * p / (reducedRatEq p) ^ 2) := by
      rw [← map_neg]; congr 1; ring
    rw [hneg]
    ring
  · intro i hi hne
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [reducedRatLinCoeff_of_ne hi0 hne]
  · intro hnot
    exact absurd (fin_last_mem_univ_erase_zero hm) hnot

end Linearization

/-! ### 2. Theorem 10 — Local asymptotic stability for $0 < p < 3/4$ -/

section LocalStability

/-- Exact $\ell^1$ sum of the linearization coefficients:
$\sum_{i=0}^{m} |q_i| = \frac{3p}{\bar{y}^2}$ for $p > 0$ and $m \ge 1$. -/
theorem sum_abs_reducedRatLinCoeff_eq {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin (m + 1), |reducedRatLinCoeff p m i| = 3 * p / (reducedRatEq p) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
    Finset.sum_eq_single (Fin.last m)]
  · simp only [reducedRatLinCoeff_zero, reducedRatLinCoeff_last hm]
    have hybar_sq_pos : 0 < (reducedRatEq p) ^ 2 := pow_pos (reducedRatEq_pos hp) 2
    have h0 : |-2 * p / (reducedRatEq p) ^ 2| = 2 * p / (reducedRatEq p) ^ 2 := by
      rw [show -2 * p / (reducedRatEq p) ^ 2 = -(2 * p / (reducedRatEq p) ^ 2) by ring, abs_neg,
        abs_of_pos (div_pos (by linarith) hybar_sq_pos)]
    have hl : |p / (reducedRatEq p) ^ 2| = p / (reducedRatEq p) ^ 2 :=
      abs_of_pos (div_pos hp hybar_sq_pos)
    rw [h0, hl]
    ring
  · intro i hi hne
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simp [reducedRatLinCoeff_of_ne hi0 hne]
  · intro hnot
    exact absurd (fin_last_mem_univ_erase_zero hm) hnot

/-- Radical identity $\frac{p}{\bar{y}^2} = \frac{2p + 1 - \sqrt{4p + 1}}{2p}$ for $p > 0$. -/
theorem div_sq_reducedRatEq_eq_sub_sqrt {p : ℝ} (hp : 0 < p) :
    p / (reducedRatEq p) ^ 2 = (2 * p + 1 - √(4 * p + 1)) / (2 * p) := by
  have hybar_ne : reducedRatEq p ≠ 0 := reducedRatEq_ne_zero hp
  have hsq : √(p * 4 + 1) ^ 2 = p * 4 + 1 := Real.sq_sqrt (by linarith)
  have hybar_eq : reducedRatEq p = (1 + √(4 * p + 1)) / 2 := by
    rw [reducedRatEq_def, add_comm 1 (4 * p)]
  rw [hybar_eq]
  field_simp [hp.ne', hybar_ne]
  nlinarith [hsq, Real.sqrt_nonneg (p * 4 + 1)]

/-- Clark's $\ell^1$ condition $\sum_{i=0}^{m} |q_i| < 1$ holds iff $p < 3/4$ (for $p > 0$,
$m \ge 1$). -/
theorem sum_abs_reducedRatLinCoeff_lt_one_iff {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i : Fin (m + 1), |reducedRatLinCoeff p m i| < 1 ↔ p < 3 / 4 := by
  rw [sum_abs_reducedRatLinCoeff_eq hp hm,
    show 3 * p / (reducedRatEq p) ^ 2 = 3 * (p / (reducedRatEq p) ^ 2) by ring,
    div_sq_reducedRatEq_eq_sub_sqrt hp]
  set s : ℝ := √(4 * p + 1)
  have hs_sq : s ^ 2 = 4 * p + 1 := Real.sq_sqrt (by linarith)
  have hs_gt_one : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have h2p_pos : 0 < 2 * p := by linarith
  have hfac : (s - 1) * (s - 2) = 4 * p + 3 - 3 * s := by nlinarith
  constructor
  · intro hlt
    have hdiv_lt : (6 * p + 3 - 3 * s) / (2 * p) < 1 := by
      have : 3 * ((2 * p + 1 - s) / (2 * p)) = (6 * p + 3 - 3 * s) / (2 * p) := by ring
      linarith
    have hmul := (div_lt_one h2p_pos).mp hdiv_lt
    have hnum : 4 * p + 3 - 3 * s < 0 := by linarith
    have hs_lt_two : s < 2 := by
      have hprod : (s - 1) * (s - 2) < 0 := by linarith
      nlinarith
    have hsq_lt : s ^ 2 < 4 := by nlinarith
    linarith
  · intro hp34
    have hsq_lt : s ^ 2 < 4 := by linarith
    have hs_lt_two : s < 2 := by nlinarith [Real.sqrt_nonneg (4 * p + 1)]
    have hnum : 4 * p + 3 - 3 * s < 0 := by nlinarith
    have hdiv_lt : (6 * p + 3 - 3 * s) / (2 * p) < 1 :=
      (div_lt_one h2p_pos).mpr (by linarith)
    have : 3 * ((2 * p + 1 - s) / (2 * p)) = (6 * p + 3 - 3 * s) / (2 * p) := by ring
    linarith

/-- **Theorem 10 (state-space form)**: for $0 < p < 3/4$ and $m \ge 1$, the equilibrium vector
`fun _ ↦ reducedRatEq p` is discrete-time locally asymptotically stable under
`lagShiftMap (reducedRatStep p m)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lagShiftMap_reducedRatStep
    {p : ℝ} (hp : 0 < p) (hp34 : p < 3 / 4) {m : ℕ} (hm : 1 ≤ m) :
    IsDiscreteLocallyAsymptoticallyStable (lagShiftMap (reducedRatStep p m))
      (fun _ : Fin (m + 1) ↦ reducedRatEq p) :=
  isDiscreteLocallyAsymptoticallyStable_lagShiftMap_of_sum_abs_lt_one
    (one_add_mul_div_sq_reducedRatEq hp)
    (hasFDerivAt_reducedRatStep_eq hp hm)
    ((sum_abs_reducedRatLinCoeff_lt_one_iff hp hm).mpr hp34)

private lemma isLagSolution_shift_reducedRatStep {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y) :
    IsLagSolution (reducedRatStep p m) (fun r : ℕ ↦ y ((r : ℤ) - (m : ℤ))) := fun n ↦ by
  dsimp only
  have h1 : ((n + m + 1 : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) + 1 := by omega
  rw [h1, hy.step_eq_reducedRatStep n]
  congr 1
  ext i
  congr 1
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  omega

/-- **Theorem 10**: for $0 < p < 3/4$ and $m \ge 1$, the unique
positive equilibrium `reducedRatEq p` is locally asymptotically stable (both Lyapunov stable and
locally attracting) among all positive solutions `IsReducedRatDelaySol p m y`. -/
theorem isLocallyAsymptoticallyStable_reducedRatEq
    {p : ℝ} (hp : 0 < p) (hp34 : p < 3 / 4) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |y k - reducedRatEq p| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |y k - reducedRatEq p| < ε) ∧
    (∃ δ > 0, ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |y k - reducedRatEq p| < δ) →
      Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))) := by
  obtain ⟨hlyap, δ₀, hδ₀, hattr⟩ :=
    isLocallyAsymptoticallyStable_isLagSolution_of_sum_abs_lt_one
      (one_add_mul_div_sq_reducedRatEq hp)
      (hasFDerivAt_reducedRatStep_eq hp hm)
      ((sum_abs_reducedRatLinCoeff_lt_one_iff hp hm).mpr hp34)
  refine ⟨fun ε hε ↦ ?_, ⟨δ₀, hδ₀, fun y hy hinit ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hbound⟩ := hlyap ε hε
    refine ⟨δ, hδ, fun y hy hinit k hk ↦ ?_⟩
    have hinit' : ∀ j ≤ m, |y ((j : ℤ) - (m : ℤ)) - reducedRatEq p| < δ :=
      fun j hj ↦ hinit ((j : ℤ) - (m : ℤ)) (by omega) (by omega)
    have hval := hbound (fun r : ℕ ↦ y ((r : ℤ) - (m : ℤ)))
      (isLagSolution_shift_reducedRatStep hy) hinit' (k + (m : ℤ)).toNat
    simpa only [show (((k + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = k by omega] using hval
  · have hinit' : ∀ j ≤ m, |y ((j : ℤ) - (m : ℤ)) - reducedRatEq p| < δ₀ :=
      fun j hj ↦ hinit ((j : ℤ) - (m : ℤ)) (by omega) (by omega)
    have hlim := hattr (fun r : ℕ ↦ y ((r : ℤ) - (m : ℤ)))
      (isLagSolution_shift_reducedRatStep hy) hinit'
    exact (hlim.comp (tendsto_add_atTop_nat m)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; congr 1; omega

/-- Transfer of Theorem 10 to the unscaled equation $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$:
when $A > 0$, $B > 0$, $B < \frac{3}{4} A^2$, and $m \ge 1$, the equilibrium `quadRatEq A B` is
locally asymptotically stable among all `IsQuadRatDelaySol A B m x`. -/
theorem isLocallyAsymptoticallyStable_quadRatEq
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hBA : B < (3 / 4) * A ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → ℝ, IsQuadRatDelaySol A B m x →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |x k - quadRatEq A B| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |x k - quadRatEq A B| < ε) ∧
    (∃ δ > 0, ∀ x : ℤ → ℝ, IsQuadRatDelaySol A B m x →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |x k - quadRatEq A B| < δ) →
      Filter.Tendsto (fun n : ℕ ↦ x n) Filter.atTop (𝓝 (quadRatEq A B))) := by
  have hp : 0 < B / A ^ 2 := div_pos hB (pow_pos hA 2)
  have hp34 : B / A ^ 2 < 3 / 4 := (div_lt_iff₀ (pow_pos hA 2)).mpr hBA
  have hxeq : quadRatEq A B = A * reducedRatEq (B / A ^ 2) := quadRatEq_eq_mul_reducedRatEq hA hB
  have hdiff_eq : ∀ z : ℝ, |z / A - reducedRatEq (B / A ^ 2)| = |z - quadRatEq A B| / A := by
    intro z
    rw [hxeq, show z / A - reducedRatEq (B / A ^ 2) =
      (z - A * reducedRatEq (B / A ^ 2)) / A by field_simp [hA.ne'], abs_div, abs_of_pos hA]
  obtain ⟨hlyap, δ₀, hδ₀, hattr⟩ := isLocallyAsymptoticallyStable_reducedRatEq hp hp34 hm
  refine ⟨fun ε hε ↦ ?_, ⟨δ₀ * A, mul_pos hδ₀ hA, fun x hx hinit ↦ ?_⟩⟩
  · obtain ⟨δ₀', hδ₀', hbound⟩ := hlyap (ε / A) (div_pos hε hA)
    refine ⟨δ₀' * A, mul_pos hδ₀' hA, fun x hx hinit k hk ↦ ?_⟩
    have hy : IsReducedRatDelaySol (B / A ^ 2) m (fun j ↦ x j / A) :=
      (isReducedRatDelaySol_div_iff hA).mpr hx
    have hinit' : ∀ j : ℤ, -(m : ℤ) ≤ j → j ≤ 0 →
        |x j / A - reducedRatEq (B / A ^ 2)| < δ₀' := fun j hj₁ hj₂ ↦ by
      rw [hdiff_eq]
      exact (div_lt_iff₀ hA).mpr (hinit j hj₁ hj₂)
    have hres := hbound (fun j ↦ x j / A) hy hinit' k hk
    rw [hdiff_eq] at hres
    exact (div_lt_div_iff_of_pos_right hA).mp hres
  · have hy : IsReducedRatDelaySol (B / A ^ 2) m (fun j ↦ x j / A) :=
      (isReducedRatDelaySol_div_iff hA).mpr hx
    have hinit' : ∀ j : ℤ, -(m : ℤ) ≤ j → j ≤ 0 →
        |x j / A - reducedRatEq (B / A ^ 2)| < δ₀ := fun j hj₁ hj₂ ↦ by
      rw [hdiff_eq]
      exact (div_lt_iff₀ hA).mpr (hinit j hj₁ hj₂)
    have hlim := (hattr (fun j ↦ x j / A) hy hinit').const_mul A
    rw [← hxeq] at hlim
    simpa only [mul_div_cancel₀ _ hA.ne'] using hlim

end LocalStability

/-! ### 3. Theorem 11 — Global asymptotic stability for $0 < p \le 1/2$ -/

section GlobalStability

private lemma eventually_Ioo_of_liminf_limsup {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y)
    {a b : ℝ} (ha : a < Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop)
    (hb : Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop < b) :
    ∀ᶠ k : ℕ in Filter.atTop,
      a < y ((k : ℤ) - (m : ℤ)) ∧ y ((k : ℤ) - (m : ℤ)) < b ∧
      a < y (k : ℤ) ∧ y (k : ℤ) < b := by
  obtain ⟨_, _, hbdd_le, _, hbdd_ge, _, _, _⟩ :=
    hy.bddAbove_and_liminf_gt_one hp hp1 hm
  have hev_a : ∀ᶠ n : ℕ in Filter.atTop, a < y n :=
    Filter.eventually_lt_of_lt_liminf ha
  have hev_b : ∀ᶠ n : ℕ in Filter.atTop, y n < b :=
    Filter.eventually_lt_of_limsup_lt hb
  rcases Filter.eventually_atTop.mp (hev_a.and hev_b) with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N + m, fun k hk ↦ ?_⟩
  have hkm : ((k : ℤ) - (m : ℤ)) = ((k - m : ℕ) : ℤ) := by omega
  rw [hkm]
  exact ⟨(hN (k - m) (by omega)).1, (hN (k - m) (by omega)).2,
    (hN k (by omega)).1, (hN k (by omega)).2⟩

private lemma liminf_limsup_bounds {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    let I : ℝ := Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop
    let S : ℝ := Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ y n) ∧
    I ≤ S ∧ 0 < I ∧ 0 < S ∧ 1 < I := by
  obtain ⟨_, _, hbdd_le, hcobdd_le, hbdd_ge, hcobdd_ge, hI_gt, _⟩ :=
    hy.bddAbove_and_liminf_gt_one hp hp1 hm
  have hIS : Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop :=
    Filter.liminf_le_limsup hbdd_le hbdd_ge
  have hI_pos : 0 < Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop := zero_lt_one.trans hI_gt
  exact ⟨hbdd_le, hcobdd_le, hbdd_ge, hcobdd_ge, hIS, hI_pos, hI_pos.trans_le hIS, hI_gt⟩

/-- Asymptotic lower bound $I \ge 1 + p \frac{I}{S^2}$ between $I = \liminf_{n \to \infty} y_n$ and
$S = \limsup_{n \to \infty} y_n$ for $0 < p < 1$ and $m \ge 1$. -/
theorem IsReducedRatDelaySol.liminf_ge_one_add_mul_div_sq
    {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    1 + p * (Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop /
      (Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop) ^ 2) ≤
      Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop := by
  obtain ⟨_, _, _, hcobdd_ge, _, hI_pos, hS_pos, _⟩ := liminf_limsup_bounds hp hp1 hm hy
  set I : ℝ := Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop
  set S : ℝ := Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop
  have hab : ∀ {a b : ℝ}, 0 < a → a < I → S < b → 1 + p * (a / b ^ 2) ≤ I := by
    intro a b ha0 haI hSb
    have hev := eventually_Ioo_of_liminf_limsup hp hp1 hm hy haI hSb
    have hev_step : ∀ᶠ n : ℕ in Filter.atTop, 1 + p * (a / b ^ 2) ≤ y n := by
      rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
      refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      let k : ℕ := n - 1
      obtain ⟨h1, _, _, h4⟩ := hN k (by omega)
      have hyk_pos : 0 < y (k : ℤ) := hy.pos_nat hp k
      have hdiv : a / b ^ 2 ≤ y ((k : ℤ) - (m : ℤ)) / (y (k : ℤ)) ^ 2 :=
        div_le_div₀ (by linarith) h1.le (sq_pos_of_pos hyk_pos)
          (pow_le_pow_left₀ hyk_pos.le h4.le 2)
      rw [show (n : ℤ) = (k : ℤ) + 1 by omega, hy.step k]
      linarith [mul_le_mul_of_nonneg_left hdiv hp.le]
    exact Filter.le_liminf_of_le hcobdd_ge hev_step
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + p * (q.1 / q.2 ^ 2)) (I, S) :=
    continuousAt_const.add (continuousAt_const.mul
      (continuousAt_fst.div (continuousAt_snd.pow 2) (pow_ne_zero 2 hS_pos.ne')))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (hcont.tendsto (lt_mem_nhds (sub_lt_self (1 + p * (I / S ^ 2)) hε)))
  let η : ℝ := min (δ / 2) (I / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hdist : dist (I - η, S + η) (I, S) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩ <;>
      · simp only [Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg,
          abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
  have hlt : 1 + p * (I / S ^ 2) - ε < 1 + p * ((I - η) / (S + η) ^ 2) :=
    hball (Metric.mem_ball.mpr hdist)
  have hle : 1 + p * ((I - η) / (S + η) ^ 2) ≤ I :=
    hab (by have := min_le_right (δ / 2) (I / 2); linarith) (by linarith) (by linarith)
  linarith

/-- Asymptotic upper bound $S \le 1 + p \frac{S}{I^2}$ between $I = \liminf_{n \to \infty} y_n$ and
$S = \limsup_{n \to \infty} y_n$ for $0 < p < 1$ and $m \ge 1$. -/
theorem IsReducedRatDelaySol.limsup_le_one_add_mul_div_sq
    {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop ≤
      1 + p * (Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop /
        (Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop) ^ 2) := by
  obtain ⟨_, hcobdd_le, _, _, _, hI_pos, _, _⟩ := liminf_limsup_bounds hp hp1 hm hy
  set I : ℝ := Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop
  set S : ℝ := Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop
  have hab : ∀ {a b : ℝ}, 0 < a → a < I → S < b → S ≤ 1 + p * (b / a ^ 2) := by
    intro a b ha0 haI hSb
    have hev := eventually_Ioo_of_liminf_limsup hp hp1 hm hy haI hSb
    have hev_step : ∀ᶠ n : ℕ in Filter.atTop, y n ≤ 1 + p * (b / a ^ 2) := by
      rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
      refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      let k : ℕ := n - 1
      obtain ⟨_, h2, h3, _⟩ := hN k (by omega)
      have hb_nn : 0 ≤ b := le_trans (by positivity) hSb.le
      have hdiv : y ((k : ℤ) - (m : ℤ)) / (y (k : ℤ)) ^ 2 ≤ b / a ^ 2 :=
        div_le_div₀ hb_nn h2.le (sq_pos_of_pos ha0) (pow_le_pow_left₀ ha0.le h3.le 2)
      rw [show (n : ℤ) = (k : ℤ) + 1 by omega, hy.step k]
      linarith [mul_le_mul_of_nonneg_left hdiv hp.le]
    exact Filter.limsup_le_of_le hcobdd_le hev_step
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + p * (q.2 / q.1 ^ 2)) (I, S) :=
    continuousAt_const.add (continuousAt_const.mul
      (continuousAt_snd.div (continuousAt_fst.pow 2) (pow_ne_zero 2 hI_pos.ne')))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.tendsto (gt_mem_nhds (lt_add_of_pos_right (1 + p * (S / I ^ 2)) hε)))
  let η : ℝ := min (δ / 2) (I / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hdist : dist (I - η, S + η) (I, S) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩ <;>
      · simp only [Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg,
          abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (by linarith)
  have hlt : 1 + p * ((S + η) / (I - η) ^ 2) < 1 + p * (S / I ^ 2) + ε :=
    hball (Metric.mem_ball.mpr hdist)
  have hle : S ≤ 1 + p * ((S + η) / (I - η) ^ 2) :=
    hab (by have := min_le_right (δ / 2) (I / 2); linarith) (by linarith) (by linarith)
  linarith

/-- Key inequality $(S - I)\bigl(1 - p(1/S + 1/I)\bigr) \le 0$ for $0 < p < 1$ and $m \ge 1$. -/
theorem IsReducedRatDelaySol.limsup_sub_liminf_mul_le_zero
    {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    (Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop -
      Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop) *
      (1 - p * (1 / Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop +
        1 / Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop)) ≤ 0 := by
  obtain ⟨_, _, _, _, _, hI_pos, hS_pos, _⟩ := liminf_limsup_bounds hp hp1 hm hy
  set I : ℝ := Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop
  set S : ℝ := Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop
  have h1 := hy.liminf_ge_one_add_mul_div_sq hp hp1 hm
  have h2 := hy.limsup_le_one_add_mul_div_sq hp hp1 hm
  have hm1 : S * (1 + p * (I / S ^ 2)) ≤ S * I :=
    mul_le_mul_of_nonneg_left h1 hS_pos.le
  have hm2 : I * S ≤ I * (1 + p * (S / I ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 hI_pos.le
  have hid1 : S * (1 + p * (I / S ^ 2)) = S + p * (I / S) := by
    field_simp [hS_pos.ne']
  have hid2 : I * (1 + p * (S / I ^ 2)) = I + p * (S / I) := by
    field_simp [hI_pos.ne']
  rw [hid1] at hm1
  rw [hid2] at hm2
  have hdiff : S - I ≤ p * (S / I - I / S) := by linarith
  have hfac : (S - I) * (1 - p * (1 / S + 1 / I)) = (S - I) - p * (S / I - I / S) := by
    field_simp [hI_pos.ne', hS_pos.ne']
    ring
  linarith

/-- Global convergence $y_n \to \bar{y}$ as $n \to \infty$ for every positive solution
`IsReducedRatDelaySol p m y` whenever $0 < p \le 1/2$ and $m \ge 1$. -/
theorem IsReducedRatDelaySol.tendsto_reducedRatEq_of_le_half
    {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hp12 : p ≤ 1 / 2) (hm : 1 ≤ m) (hy : IsReducedRatDelaySol p m y) :
    Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p)) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨_, _, _, _, hIS, hI_pos, _, hI_gt⟩ := liminf_limsup_bounds hp hp1 hm hy
  set I : ℝ := Filter.liminf (fun n : ℕ ↦ y n) Filter.atTop
  set S : ℝ := Filter.limsup (fun n : ℕ ↦ y n) Filter.atTop
  have hS_gt : 1 < S := hI_gt.trans_le hIS
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt
  have hinvI : 1 / I < 1 := (div_lt_one hI_pos).mpr hI_gt
  have hinvS : 1 / S < 1 := (div_lt_one hS_pos).mpr hS_gt
  have hpos_fac : 0 < 1 - p * (1 / S + 1 / I) := by
    have hsum_nn : 0 ≤ 1 / S + 1 / I := by positivity
    nlinarith
  have hprod := hy.limsup_sub_liminf_mul_le_zero hp hp1 hm
  have hSI : S ≤ I := by
    have hsub : S - I ≤ 0 := nonpos_of_mul_nonpos_left hprod hpos_fac
    linarith
  have hSeqI : S = I := le_antisymm hSI hIS
  have hlim : Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 I) :=
    tendsto_of_liminf_eq_limsup rfl hSeqI
  have h1 := hy.liminf_ge_one_add_mul_div_sq hp hp1 hm
  have h2 := hy.limsup_le_one_add_mul_div_sq hp hp1 hm
  change 1 + p * (I / S ^ 2) ≤ I at h1
  change S ≤ 1 + p * (S / I ^ 2) at h2
  rw [hSeqI] at h1 h2
  have hdivI : p * (I / I ^ 2) = p / I := by field_simp [hI_pos.ne']
  rw [hdivI] at h1 h2
  have hIeq : I = reducedRatEq p := (eq_reducedRatEq_iff hp hI_pos).mp (le_antisymm h2 h1)
  rwa [hIeq] at hlim

/-- **Global asymptotic stability on the closed interval $0 < p \le 1/2$**: for $0 < p \le 1/2$ and
$m \ge 1$, the equilibrium `reducedRatEq p` is Lyapunov stable and globally attracting among all
`IsReducedRatDelaySol p m y`. -/
theorem isGloballyAsymptoticallyStable_reducedRatEq_of_le_half
    {p : ℝ} (hp : 0 < p) (hp12 : p ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |y k - reducedRatEq p| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |y k - reducedRatEq p| < ε) ∧
    (∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))) :=
  ⟨(isLocallyAsymptoticallyStable_reducedRatEq hp (by linarith) hm).1,
    fun _ hy ↦ hy.tendsto_reducedRatEq_of_le_half hp hp12 hm⟩

/-- **Theorem 11**: for $0 < p < 1/2$ and $m \ge 1$, the equilibrium `reducedRatEq p` is
globally asymptotically stable among all positive solutions `IsReducedRatDelaySol p m y`. -/
theorem isGloballyAsymptoticallyStable_reducedRatEq
    {p : ℝ} (hp : 0 < p) (hp12 : p < 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |y k - reducedRatEq p| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |y k - reducedRatEq p| < ε) ∧
    (∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))) :=
  isGloballyAsymptoticallyStable_reducedRatEq_of_le_half hp hp12.le hm

/-- Transfer of Theorem 11 to the unscaled equation $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$:
when $A > 0$, $B > 0$, $B < \frac{1}{2} A^2$, and $m \ge 1$, the equilibrium `quadRatEq A B` is
globally asymptotically stable among all `IsQuadRatDelaySol A B m x`. -/
theorem isGloballyAsymptoticallyStable_quadRatEq
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hBA : B < (1 / 2) * A ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℤ → ℝ, IsQuadRatDelaySol A B m x →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |x k - quadRatEq A B| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |x k - quadRatEq A B| < ε) ∧
    (∀ x : ℤ → ℝ, IsQuadRatDelaySol A B m x →
      Filter.Tendsto (fun n : ℕ ↦ x n) Filter.atTop (𝓝 (quadRatEq A B))) := by
  have hp : 0 < B / A ^ 2 := div_pos hB (pow_pos hA 2)
  have hp12 : B / A ^ 2 < 1 / 2 := (div_lt_iff₀ (pow_pos hA 2)).mpr hBA
  have hxeq : quadRatEq A B = A * reducedRatEq (B / A ^ 2) := quadRatEq_eq_mul_reducedRatEq hA hB
  refine ⟨(isLocallyAsymptoticallyStable_quadRatEq hA hB (by nlinarith [pow_pos hA 2]) hm).1,
    fun x hx ↦ ?_⟩
  have hy : IsReducedRatDelaySol (B / A ^ 2) m (fun j ↦ x j / A) :=
    (isReducedRatDelaySol_div_iff hA).mpr hx
  have hlim := (hy.tendsto_reducedRatEq_of_le_half hp hp12.le hm).const_mul A
  rw [← hxeq] at hlim
  simpa only [mul_div_cancel₀ _ hA.ne'] using hlim

end GlobalStability

/-! ### 4. Conjecture 12 -/

section Conjecture12

/-- **Conjecture 12** (Taşdemir–Göcen–Soykan, `arXiv:2112.09983`, Section 5): for every delay
$m \ge 1$ and parameter $p \in [1/2, 3/4)$, every positive solution `IsReducedRatDelaySol p m y`
converges to the equilibrium `reducedRatEq p` as $n \to \infty$. -/
def TasdemirGocenSoykanConjecture : Prop :=
  ∀ (m : ℕ) (p : ℝ), 1 ≤ m → 1 / 2 ≤ p → p < 3 / 4 →
    ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))

/-- Definitional unfolding of `TasdemirGocenSoykanConjecture`. -/
theorem tasdemirGocenSoykanConjecture_def :
    TasdemirGocenSoykanConjecture =
      (∀ (m : ℕ) (p : ℝ), 1 ≤ m → 1 / 2 ≤ p → p < 3 / 4 →
        ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
          Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))) := rfl

@[simp]
theorem tasdemirGocenSoykanConjecture_iff :
    TasdemirGocenSoykanConjecture ↔
      ∀ (m : ℕ) (p : ℝ), 1 ≤ m → 1 / 2 ≤ p → p < 3 / 4 →
        ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
          Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p)) := Iff.rfl

/-- Conditional global asymptotic stability on the full local-stability range $0 < p < 3/4$
assuming `TasdemirGocenSoykanConjecture` (combining Theorem 11 on $(0, 1/2]$ with Conjecture 12 on
$[1/2, 3/4)$). -/
theorem isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture
    (hconj : TasdemirGocenSoykanConjecture)
    {p : ℝ} (hp : 0 < p) (hp34 : p < 3 / 4) {m : ℕ} (hm : 1 ≤ m) :
    (∀ ε > 0, ∃ δ > 0, ∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      (∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → |y k - reducedRatEq p| < δ) →
      ∀ k : ℤ, -(m : ℤ) ≤ k → |y k - reducedRatEq p| < ε) ∧
    (∀ y : ℤ → ℝ, IsReducedRatDelaySol p m y →
      Filter.Tendsto (fun n : ℕ ↦ y n) Filter.atTop (𝓝 (reducedRatEq p))) := by
  refine ⟨(isLocallyAsymptoticallyStable_reducedRatEq hp hp34 hm).1, fun y hy ↦ ?_⟩
  rcases le_or_gt p (1 / 2) with hp12 | hp12
  · exact hy.tendsto_reducedRatEq_of_le_half hp hp12 hm
  · exact hconj m p hm hp12.le hp34 y hy

end Conjecture12

end Papers.arxiv_2112_09983
