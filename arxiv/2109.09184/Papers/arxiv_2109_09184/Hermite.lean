module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridha Moussa, James Tipton, "A Unified
   Approach to Computing the Zeros of Classical Orthogonal Polynomials", arXiv:2109.09184 (v1),
   https://arxiv.org/abs/2109.09184. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Papers.arxiv_2109_09184.Concavity
public import Papers.arxiv_2109_09184.Method

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Hermite Polynomials: Variational Characterization, Uniqueness, and Newton Jacobian

Formalizes the Hermite polynomial section of Moussa and Tipton (arXiv:2109.09184v1), together with
the invertibility of the Hermite Newton-system Jacobian from Section 4:

1. **Ordered domain and objectives** (`hermiteEnergyObj`, `hermiteLogObj`,
   `hermiteElectrostaticEnergy`, `hermiteEquilibriumSystem`): the Vandermonde–Gaussian objective
   `f(x) = (∏_{i < j} (x_j - x_i)) * exp (-1/2 * ∑_k x_k^2)` on `strictMonoSet n`, its
   logarithmic counterpart `ln f`, its electrostatic energy `-ln f`, and the nonlinear equilibrium
   system `F_k(x) = ∑_{j ≠ k} 1 / (x_k - x_j) - x_k`.
2. **Sturm–Liouville equilibrium equation**: specialization of Proposition 1 (`Method.lean`) to the
   physicists' Hermite differential equation `H''_n - 2X H'_n + 2n H_n = 0`, establishing Eq. `(5)`
   at any injective tuple of real roots and in particular at `Polynomial.hermiteZero n`.
3. **Positivity, smoothness, coercivity at infinity, and global maximum attainment**: continuity and
   `C²` smoothness of `hermiteEnergyObj n`, `C²` smoothness and positivity on `strictMonoSet n`,
   vanishing on `frontier (strictMonoSet n)`, the Gaussian norm decay bound on
   `closure (strictMonoSet n)`, boundedness above, and existence of a global maximizer in
   `strictMonoSet n` via closed-ball cutoff.
4. **Critical-point equivalence (`Lemma 1`, lines 129–139)**: a point in `strictMonoSet n` is a
   critical point of `hermiteEnergyObj n` (equivalently of `hermiteLogObj n`) if and only if
   `hermiteEquilibriumSystem n x = 0`.
5. **Strict concavity, uniqueness, optimization, and Newton Jacobian (`Lemma 2`, lines 141–151,
   and Section 4, line 213)**: strict concavity of `hermiteLogObj n` and strict convexity of
   `hermiteElectrostaticEnergy n` on `strictMonoSet n` via `separatedLogRepulsion_strictConvexOn`,
   uniqueness of the critical point, identification of `Polynomial.hermiteZero n` as the unique
   critical point, equilibrium solution, strict global maximizer of `hermiteLogObj n` and
   `hermiteEnergyObj n`, and strict global minimizer of `hermiteElectrostaticEnergy n`, and
   invertibility of the Jacobian `-separatedHessian x (fun _ ↦ 1)` of `hermiteEquilibriumSystem n`
   at every `x ∈ strictMonoSet n`.

## Source correspondence

* `body.tex`, `Hermite Polynomials` (lines 115–151) and
  `Section 4` (line 213):
  - Eq. `(5)` and Proposition 1 specialization (lines 117–122): `hermite_equilibrium_iff`,
    `physicistsHermiteR_roots_satisfy_equilibrium`, `hermiteZero_satisfies_equilibrium`.
  - Objective and domain properties (lines 124–127): `nonempty_strictMonoSet`,
    `hermiteEnergyObj_pos_of_mem`, `hermiteEnergyObj_eq_exp_hermiteLogObj`,
    `log_hermiteEnergyObj_eq`, `continuous_hermiteEnergyObj`, `contDiffOn_hermiteLogObj`,
    `contDiffOn_hermiteEnergyObj`, `hermiteEnergyObj_le_norm_bound`,
    `bddAbove_hermiteEnergyObj_on_closure`, `hermiteEnergyObj_eq_zero_on_frontier`,
    `exists_isMaxOn_hermiteEnergyObj`.
  - First Hermite `Lemma` (lines 129–139): `fderiv_hermiteLogObj`, `fderiv_hermiteEnergyObj`,
    `fderiv_hermiteLogObj_eq_zero_iff`, `fderiv_hermiteEnergyObj_eq_zero_iff`.
  - Second Hermite `Lemma` (lines 141–151): `hermiteSlicePotential`,
    `strictConcaveOn_hermiteLogObj`, `strictConvexOn_hermiteElectrostaticEnergy`,
    `fderiv_fderiv_hermiteLogObj_apply`, `hermiteLogObj_critical_unique`,
    `hermiteZero_unique_critical_and_maximizer`.
  - Newton system Jacobian (`Section 4`, line 213): `hasFDerivAt_hermiteEquilibriumSystem`,
    `hermiteEquilibriumSystem_jacobian_invertible`.

## Formalization Notes

* `body.tex:146–150` (Hermite second `Lemma` proof): the compiled paper states
  `∂²(ln f) / (∂x_i ∂x_j) = -∑_{j ∈ J_k} (x_i - x_j)⁻² < 0` for `i ≠ j` (containing both a wrong
  minus sign and a spurious summation over `j ∈ J_k` with a dangling index `k`) and asserts that
  negative definiteness follows from diagonal dominance together with all entries being negative.
  In fact, the true off-diagonal Hessian entry of `hermiteLogObj n` is `+(x_i - x_j)⁻² > 0` for
  `i ≠ j` (formalized in `fderiv_fderiv_hermiteLogObj_apply` and witnessed at `hermiteZero 2` in
  `hermite_hessian_offDiag_pos_witness`), and negative definiteness holds because
  `-∇²(hermiteLogObj n) = separatedHessian x (fun _ ↦ 1)` is symmetric, strictly row diagonally
  dominant, and has positive diagonal entries `1 + ∑_{m ≠ i} (x_i - x_m)⁻²`.
* Minor cross-reference typos in `body.tex`: line 130 cites `(2)` instead of Eq. `(5)`, and
  line 213 swaps `(5)` and `(6)` between generalized Laguerre and Hermite polynomials.
-/

public section

open Filter Finset Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2109_09184

section DomainAndObjectives

/-- The ordered domain `strictMonoSet n` is nonempty for every `n : ℕ`. -/
theorem nonempty_strictMonoSet (n : ℕ) : (strictMonoSet n).Nonempty :=
  ⟨fun k : Fin n ↦ (k : ℝ), mem_strictMonoSet.mpr fun _ _ hij ↦ Nat.cast_lt.mpr hij⟩

/-- The Hermite Vandermonde–Gaussian objective
`f(x) = (∏_{i < j} (x j - x i)) * exp (-(1 / 2) * ∑ k, x k ^ 2)` on `Fin n → ℝ`. -/
noncomputable def hermiteEnergyObj (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
    Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2)

/-- Definitional expansion of `hermiteEnergyObj`. -/
theorem hermiteEnergyObj_def (n : ℕ) (x : Fin n → ℝ) :
    hermiteEnergyObj n x =
      (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2) := by
  rw [hermiteEnergyObj]

/-- The logarithmic Hermite objective
`ln f(x) = ∑_{i < j} log (x j - x i) - (1 / 2) * ∑ k, x k ^ 2`. -/
noncomputable def hermiteLogObj (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  logRepulsionSum x - (1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2

/-- Definitional expansion of `hermiteLogObj`. -/
theorem hermiteLogObj_def (n : ℕ) (x : Fin n → ℝ) :
    hermiteLogObj n x = logRepulsionSum x - (1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2 := by
  rw [hermiteLogObj]

/-- The Hermite electrostatic energy `-hermiteLogObj n x`. -/
noncomputable def hermiteElectrostaticEnergy (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  -hermiteLogObj n x

/-- Definitional expansion of `hermiteElectrostaticEnergy`. -/
theorem hermiteElectrostaticEnergy_def (n : ℕ) (x : Fin n → ℝ) :
    hermiteElectrostaticEnergy n x = -hermiteLogObj n x := by
  rw [hermiteElectrostaticEnergy]

/-- The Hermite equilibrium nonlinear system whose `k`-th component is
`∑_{j ≠ k} 1 / (x k - x j) - x k`. -/
noncomputable def hermiteEquilibriumSystem (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ j ∈ univ.erase k, 1 / (x k - x j)) - x k

/-- Definitional expansion of `hermiteEquilibriumSystem`. -/
theorem hermiteEquilibriumSystem_def (n : ℕ) (x : Fin n → ℝ) :
    hermiteEquilibriumSystem n x = fun k ↦ (∑ j ∈ univ.erase k, 1 / (x k - x j)) - x k := by
  funext k
  rw [hermiteEquilibriumSystem]

/-- Coordinate evaluation of `hermiteEquilibriumSystem`. -/
@[simp, grind =]
theorem hermiteEquilibriumSystem_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    hermiteEquilibriumSystem n x k = (∑ j ∈ univ.erase k, 1 / (x k - x j)) - x k := by
  rw [hermiteEquilibriumSystem]

end DomainAndObjectives

section EquilibriumEquation

/-- Clearing the factor `2` in the Hermite Sturm–Liouville equilibrium equation yields the
normalized equilibrium condition `hermiteEquilibriumSystem n x k = 0`. -/
theorem hermite_equilibrium_iff {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    2 * ∑ j ∈ univ.erase k, 1 / (x k - x j) - 2 * x k = 0 ↔
      hermiteEquilibriumSystem n x k = 0 := by
  rw [hermiteEquilibriumSystem_apply]
  constructor <;> intro h <;> linarith

/-- The ordered roots `Polynomial.hermiteZero n` lie in `strictMonoSet n`. -/
theorem hermiteZero_mem_strictMonoSet (n : ℕ) : hermiteZero n ∈ strictMonoSet n :=
  mem_strictMonoSet.mpr (strictMono_hermiteZero n)

/-- Any `n` distinct real zeros `x : Fin n → ℝ` of `Polynomial.physicistsHermiteR n` solve the
Hermite equilibrium system `hermiteEquilibriumSystem n x k = 0` at every coordinate `k`. -/
theorem physicistsHermiteR_roots_satisfy_equilibrium_at {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, (physicistsHermiteR n).eval (x i) = 0)
    (k : Fin n) : hermiteEquilibriumSystem n x k = 0 := by
  have hode : (C 0 * X ^ 2 + C 0 * X + C 1) * (physicistsHermiteR n).derivative.derivative +
      (C (-2) * X + C 0) * (physicistsHermiteR n).derivative +
      C (2 * (n : ℝ)) * physicistsHermiteR n = 0 := by
    have h := physicistsHermiteR_ode n
    simp only [C_0, zero_mul, add_zero, zero_add, C_1, one_mul, C_neg, C_ofNat]
    linear_combination h
  have hst := sturmLiouville_zeros_eq_of_roots (natDegree_physicistsHermiteR n) hx hroot
    0 0 1 (-2) 0 (2 * (n : ℝ)) hode k
  simp only [zero_mul, zero_add, add_zero] at hst
  exact (hermite_equilibrium_iff x k).mp (by linear_combination hst)

/-- Any `n` distinct real zeros `x : Fin n → ℝ` of `Polynomial.physicistsHermiteR n` satisfy
`hermiteEquilibriumSystem n x = 0`. -/
theorem physicistsHermiteR_roots_satisfy_equilibrium {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, (physicistsHermiteR n).eval (x i) = 0) :
    hermiteEquilibriumSystem n x = 0 :=
  funext fun k ↦ physicistsHermiteR_roots_satisfy_equilibrium_at hx hroot k

/-- The ordered zeros `Polynomial.hermiteZero n` of `physicistsHermiteR n` satisfy
`hermiteEquilibriumSystem n (hermiteZero n) = 0`. -/
theorem hermiteZero_satisfies_equilibrium (n : ℕ) :
    hermiteEquilibriumSystem n (hermiteZero n) = 0 :=
  physicistsHermiteR_roots_satisfy_equilibrium (strictMono_hermiteZero n).injective
    (eval_hermiteZero n)

end EquilibriumEquation

section RegularityAndMaximumAttainment

/-- Positivity of `hermiteEnergyObj n` on the open ordered domain `strictMonoSet n`. -/
theorem hermiteEnergyObj_pos_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    0 < hermiteEnergyObj n x := by
  rw [mem_strictMonoSet] at hx
  rw [hermiteEnergyObj_def]
  refine mul_pos (prod_pos fun i _ ↦ prod_pos fun j hj ↦ ?_) (Real.exp_pos _)
  exact sub_pos.mpr (hx (mem_filter.mp hj).2)

/-- Exponential relation `hermiteEnergyObj n x = Real.exp (hermiteLogObj n x)` on
`strictMonoSet n`. -/
theorem hermiteEnergyObj_eq_exp_hermiteLogObj {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) :
    hermiteEnergyObj n x = Real.exp (hermiteLogObj n x) := by
  rw [mem_strictMonoSet] at hx
  rw [hermiteEnergyObj_def, hermiteLogObj_def, logRepulsionSum_def, sub_eq_add_neg,
    Real.exp_add, Real.exp_sum]
  congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum]
    refine prod_congr rfl fun j hj ↦ ?_
    exact (Real.exp_log (sub_pos.mpr (hx (mem_filter.mp hj).2))).symm
  · rw [neg_mul]

/-- Logarithmic identity `Real.log (hermiteEnergyObj n x) = hermiteLogObj n x` on
`strictMonoSet n`. -/
theorem log_hermiteEnergyObj_eq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    Real.log (hermiteEnergyObj n x) = hermiteLogObj n x := by
  rw [hermiteEnergyObj_eq_exp_hermiteLogObj hx, Real.log_exp]

/-- Global `C²` smoothness of `hermiteEnergyObj n` on `Fin n → ℝ`. -/
theorem contDiff_hermiteEnergyObj (n : ℕ) : ContDiff ℝ 2 (hermiteEnergyObj n) := by
  have hprod : ContDiff ℝ 2
      (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) :=
    contDiff_prod fun i _ ↦ contDiff_prod fun j _ ↦
      ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).contDiff
  have hexp : ContDiff ℝ 2
      (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2)) :=
    (contDiff_const.mul (ContDiff.sum fun k _ ↦
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff).pow 2)).exp
  rw [show hermiteEnergyObj n = fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2) from
    funext fun x ↦ hermiteEnergyObj_def n x]
  exact hprod.mul hexp

/-- Global continuity of `hermiteEnergyObj n` on `Fin n → ℝ`. -/
theorem continuous_hermiteEnergyObj (n : ℕ) : Continuous (hermiteEnergyObj n) :=
  (contDiff_hermiteEnergyObj n).continuous

/-- `C²` smoothness of `hermiteEnergyObj n` on `strictMonoSet n`. -/
theorem contDiffOn_hermiteEnergyObj (n : ℕ) :
    ContDiffOn ℝ 2 (hermiteEnergyObj n) (strictMonoSet n) :=
  (contDiff_hermiteEnergyObj n).contDiffOn

/-- `C²` smoothness of `hermiteLogObj n` on `strictMonoSet n`. -/
theorem contDiffOn_hermiteLogObj (n : ℕ) :
    ContDiffOn ℝ 2 (hermiteLogObj n) (strictMonoSet n) := by
  have hquad : ContDiffOn ℝ 2
      (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2) (strictMonoSet n) :=
    (contDiff_const.mul (ContDiff.sum fun k _ ↦
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff).pow 2)).contDiffOn
  rw [show hermiteLogObj n = fun x : Fin n → ℝ ↦
      logRepulsionSum x - (1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2 from
    funext fun x ↦ hermiteLogObj_def n x]
  exact (contDiffOn_logRepulsionSum n).sub hquad

private lemma sum_card_filter_lt (n : ℕ) :
    ∑ i : Fin n, (univ.filter (i < ·)).card = n * (n - 1) / 2 := by
  have hdouble : 2 * ∑ i : Fin n, (univ.filter (i < ·)).card = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 : (univ.filter ((0 : Fin (m + 1)) < ·)).card = m := by
        have hbij : (univ.filter ((0 : Fin (m + 1)) < ·)).card = (univ : Finset (Fin m)).card :=
          card_bij (fun j hj ↦ j.pred (Fin.ne_of_gt (mem_filter.mp hj).2))
            (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
            (fun j _ ↦ ⟨j.succ, mem_filter.mpr ⟨mem_univ _, Fin.succ_pos j⟩, Fin.pred_succ j⟩)
        rw [hbij, card_fin]
      have hrest : ∑ i : Fin m, (univ.filter (i.succ < ·)).card =
          ∑ i : Fin m, (univ.filter (i < ·)).card := by
        refine sum_congr rfl fun i _ ↦ ?_
        refine card_bij
          (fun j hj ↦ j.pred (Fin.ne_of_gt (lt_trans (Fin.succ_pos i) (mem_filter.mp hj).2)))
          (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, by
            have := (mem_filter.mp hj).2
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact this⟩)
          (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
          (fun j hj ↦ ⟨j.succ, mem_filter.mpr ⟨mem_univ _,
            Fin.succ_lt_succ_iff.mpr (mem_filter.mp hj).2⟩, Fin.pred_succ j⟩)
      rw [h0, hrest, mul_add, ih, Nat.add_sub_cancel]
      cases m with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        ring
  omega

private lemma tendsto_norm_bound_atTop (d : ℕ) :
    Tendsto (fun r : ℝ ↦ (2 * r) ^ d * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ (2 : ℝ) ^ d * (r ^ (d : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * r))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) d)
      (Real.exp_pos _).le), mul_pow, mul_assoc, ← Real.rpow_natCast r d]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg hr0 _)) (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith)
  · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (1 / 2 : ℝ)
      (by norm_num)).const_mul ((2 : ℝ) ^ d)

/-- Nonnegativity and Gaussian-polynomial norm decay bound for `hermiteEnergyObj n` on
`closure (strictMonoSet n)`. -/
theorem hermiteEnergyObj_le_norm_bound {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closure (strictMonoSet n)) :
    0 ≤ hermiteEnergyObj n x ∧
      hermiteEnergyObj n x ≤
        (2 * ‖x‖) ^ (n * (n - 1) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  rw [closure_strictMonoSet] at hx
  have hfac_nonneg : ∀ i j : Fin n, i < j → 0 ≤ x j - x i := fun i j hij ↦
    sub_nonneg.mpr (hx hij.le)
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i) :=
    prod_nonneg fun i _ ↦ prod_nonneg fun j hj ↦ hfac_nonneg i j (mem_filter.mp hj).2
  have hnonneg : 0 ≤ hermiteEnergyObj n x :=
    mul_nonneg hprod_nonneg (Real.exp_pos _).le
  refine ⟨hnonneg, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    rw [hermiteEnergyObj_def, norm_zero]
    simp
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨⟨k₀, hk₀⟩, -⟩ := IsGreatest.pi_norm x
    dsimp only at hk₀
    have hk₀_sq : ‖x‖ ^ 2 ≤ ∑ k : Fin n, x k ^ 2 := by
      have hsq : ‖x‖ ^ 2 = x k₀ ^ 2 := by rw [← hk₀, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      exact single_le_sum (fun k _ ↦ sq_nonneg (x k)) (mem_univ k₀)
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k ^ 2) ≤
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac_le : ∀ i j : Fin n, i < j → x j - x i ≤ 2 * ‖x‖ := fun i j _ ↦ by
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      linarith [(le_abs_self (x j)).trans hj, (neg_le_abs (x i)).trans hi]
    have hprod_le : (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) ≤
        (2 * ‖x‖) ^ (n * (n - 1) / 2) := by
      calc
        ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)
            ≤ ∏ i : Fin n, ∏ _j ∈ univ.filter (i < ·), (2 * ‖x‖) :=
              Finset.prod_le_prod₀
                (fun i _ ↦ prod_nonneg fun j hj ↦ hfac_nonneg i j (mem_filter.mp hj).2)
                fun i _ ↦ Finset.prod_le_prod₀
                  (fun j hj ↦ hfac_nonneg i j (mem_filter.mp hj).2)
                  fun j hj ↦ hfac_le i j (mem_filter.mp hj).2
        _ = ∏ i : Fin n, (2 * ‖x‖) ^ (univ.filter (i < ·)).card := by
              simp [prod_const]
        _ = (2 * ‖x‖) ^ ∑ i : Fin n, (univ.filter (i < ·)).card := by
              rw [prod_pow_eq_pow_sum]
        _ = (2 * ‖x‖) ^ (n * (n - 1) / 2) := by rw [sum_card_filter_lt]
    rw [hermiteEnergyObj_def]
    exact mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (pow_nonneg (by positivity) _)

/-- Upper boundedness of `hermiteEnergyObj n` on `closure (strictMonoSet n)`. -/
theorem bddAbove_hermiteEnergyObj_on_closure (n : ℕ) :
    BddAbove (hermiteEnergyObj n '' closure (strictMonoSet n)) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_norm_bound_atTop (n * (n - 1) / 2)).eventually (gt_mem_nhds one_pos))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (max R 0)).bddAbove_image
    (continuous_hermiteEnergyObj n).continuousOn
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hball : x ∈ Metric.closedBall (0 : Fin n → ℝ) (max R 0)
  · exact (hM ⟨x, hball, rfl⟩).trans (le_max_left _ _)
  · have hgt : R ≤ ‖x‖ := by
      have : max R 0 < dist x 0 := by simpa [Metric.mem_closedBall] using hball
      rw [dist_zero_right] at this
      exact (le_max_left R 0).trans this.le
    exact ((hermiteEnergyObj_le_norm_bound hx).2.trans (hR ‖x‖ hgt).le).trans (le_max_right _ _)

/-- Vanishing of `hermiteEnergyObj n` on the boundary `frontier (strictMonoSet n)`. -/
theorem hermiteEnergyObj_eq_zero_on_frontier {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ frontier (strictMonoSet n)) : hermiteEnergyObj n x = 0 := by
  rw [(isOpen_strictMonoSet n).frontier_eq, Set.mem_sdiff, closure_strictMonoSet] at hx
  rcases hx with ⟨hmono, hnot⟩
  rw [mem_strictMonoSet] at hnot
  simp only [StrictMono, not_forall, not_lt] at hnot
  obtain ⟨i₀, j₀, hij, hji⟩ := hnot
  have heq : x j₀ - x i₀ = 0 := sub_eq_zero.mpr (le_antisymm hji (hmono hij.le))
  have hprod : (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) = 0 :=
    prod_eq_zero (mem_univ i₀) (prod_eq_zero (mem_filter.mpr ⟨mem_univ j₀, hij⟩) heq)
  rw [hermiteEnergyObj_def, hprod, zero_mul]

/-- Existence of a global maximizer of `hermiteEnergyObj n` on `closure (strictMonoSet n)` lying
in the open interior `strictMonoSet n`, where its Fréchet derivative vanishes. -/
theorem exists_isMaxOn_hermiteEnergyObj (n : ℕ) :
    ∃ x ∈ strictMonoSet n,
      IsMaxOn (hermiteEnergyObj n) (closure (strictMonoSet n)) x ∧
        fderiv ℝ (hermiteEnergyObj n) x = 0 := by
  obtain ⟨x₀, hx₀⟩ := nonempty_strictMonoSet n
  have hpos₀ : 0 < hermiteEnergyObj n x₀ := hermiteEnergyObj_pos_of_mem hx₀
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((tendsto_norm_bound_atTop (n * (n - 1) / 2)).eventually (gt_mem_nhds hpos₀))
  let R : ℝ := max R₁ ‖x₀‖
  let K : Set (Fin n → ℝ) := closure (strictMonoSet n) ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 R).of_isClosed_subset
      (isClosed_closure.inter Metric.isClosed_closedBall) inter_subset_right
  have hx₀K : x₀ ∈ K := ⟨subset_closure hx₀, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right R₁ ‖x₀‖⟩
  obtain ⟨x, hxK, hx_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀K⟩
    (continuous_hermiteEnergyObj n).continuousOn
  have hmax_closure : IsMaxOn (hermiteEnergyObj n) (closure (strictMonoSet n)) x := by
    intro y hy
    by_cases hyK : y ∈ Metric.closedBall (0 : Fin n → ℝ) R
    · exact hx_max ⟨hy, hyK⟩
    · have hgt : R₁ ≤ ‖y‖ := by
        have hlt : R < dist y 0 := by simpa [Metric.mem_closedBall] using hyK
        rw [dist_zero_right] at hlt
        exact (le_max_left R₁ ‖x₀‖).trans hlt.le
      have hlt₀ : hermiteEnergyObj n y < hermiteEnergyObj n x₀ :=
        (hermiteEnergyObj_le_norm_bound hy).2.trans_lt (hR₁ ‖y‖ hgt)
      exact hlt₀.le.trans (hx_max hx₀K)
  have hx_mem : x ∈ strictMonoSet n := by
    by_contra hx_not
    have hx_fr : x ∈ frontier (strictMonoSet n) := by
      rw [(isOpen_strictMonoSet n).frontier_eq]
      exact ⟨hxK.1, hx_not⟩
    have hx0 : hermiteEnergyObj n x = 0 := hermiteEnergyObj_eq_zero_on_frontier hx_fr
    have hge : hermiteEnergyObj n x₀ ≤ hermiteEnergyObj n x := hmax_closure (subset_closure hx₀)
    linarith
  have hloc : IsLocalMax (hermiteEnergyObj n) x :=
    hmax_closure.isLocalMax
      (mem_of_superset ((isOpen_strictMonoSet n).mem_nhds hx_mem) subset_closure)
  exact ⟨x, hx_mem, hmax_closure, hloc.fderiv_eq_zero⟩

end RegularityAndMaximumAttainment

section CriticalPointEquivalence

/-- First Fréchet derivative of `hermiteLogObj n` at any `x ∈ strictMonoSet n`. -/
theorem hasFDerivAt_hermiteLogObj {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    HasFDerivAt (hermiteLogObj n)
      (∑ k : Fin n, hermiteEquilibriumSystem n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have hlog := hasFDerivAt_logRepulsionSum hx
  have hquad : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ k : Fin n, (1 / 2 : ℝ) * y k ^ 2)
      (∑ k : Fin n, x k • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    TauCeti.hasFDerivAt_sum_comp_eval (𝕜 := ℝ) fun k ↦
      ((hasDerivAt_pow 2 (x k)).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hquad' : HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, y k ^ 2)
      (∑ k : Fin n, x k • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    hquad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [mul_sum])
  have hsub := hlog.fun_sub hquad'
  rw [show hermiteLogObj n = fun y : Fin n → ℝ ↦
      logRepulsionSum y - (1 / 2 : ℝ) * ∑ k : Fin n, y k ^ 2 from
    funext fun y ↦ hermiteLogObj_def n y]
  refine hsub.congr_fderiv ?_
  rw [repulsionGrad_def, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul]
  congr 1
  simp [hermiteEquilibriumSystem_apply, one_div]

/-- Explicit formula for `fderiv ℝ (hermiteLogObj n)` at any `x ∈ strictMonoSet n`. -/
theorem fderiv_hermiteLogObj {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ (hermiteLogObj n) x =
      ∑ k : Fin n, hermiteEquilibriumSystem n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) :=
  (hasFDerivAt_hermiteLogObj hx).fderiv

/-- Coordinate evaluation of `fderiv ℝ (hermiteLogObj n) x v` for `x ∈ strictMonoSet n`. -/
@[simp, grind =]
theorem fderiv_hermiteLogObj_apply {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n)
    (v : Fin n → ℝ) :
    fderiv ℝ (hermiteLogObj n) x v = ∑ k : Fin n, hermiteEquilibriumSystem n x k * v k := by
  rw [fderiv_hermiteLogObj hx]
  simp [smul_eq_mul]

/-- Fréchet derivative relation `∇f = f • ∇(ln f)` on `strictMonoSet n`. -/
theorem hasFDerivAt_hermiteEnergyObj {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    HasFDerivAt (hermiteEnergyObj n)
      (hermiteEnergyObj n x • fderiv ℝ (hermiteLogObj n) x) x := by
  have hev : hermiteEnergyObj n =ᶠ[𝓝 x] fun y ↦ Real.exp (hermiteLogObj n y) := by
    filter_upwards [(isOpen_strictMonoSet n).mem_nhds hx] with y hy
    exact hermiteEnergyObj_eq_exp_hermiteLogObj hy
  have hlog : HasFDerivAt (hermiteLogObj n) (fderiv ℝ (hermiteLogObj n) x) x :=
    (hasFDerivAt_hermiteLogObj hx).fderiv ▸ hasFDerivAt_hermiteLogObj hx
  have hexp : HasFDerivAt (fun y ↦ Real.exp (hermiteLogObj n y))
      (Real.exp (hermiteLogObj n x) • fderiv ℝ (hermiteLogObj n) x) x := hlog.exp
  rw [← hermiteEnergyObj_eq_exp_hermiteLogObj hx] at hexp
  exact hexp.congr_of_eventuallyEq hev

/-- Explicit formula for `fderiv ℝ (hermiteEnergyObj n)` at `x ∈ strictMonoSet n`. -/
theorem fderiv_hermiteEnergyObj {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ (hermiteEnergyObj n) x =
      hermiteEnergyObj n x •
        ∑ k : Fin n, hermiteEquilibriumSystem n x k •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
  rw [(hasFDerivAt_hermiteEnergyObj hx).fderiv, fderiv_hermiteLogObj hx]

/-- Relation `fderiv ℝ (hermiteEnergyObj n) x = hermiteEnergyObj n x • fderiv ℝ (hermiteLogObj n) x`
on `strictMonoSet n`. -/
theorem fderiv_hermiteEnergyObj_eq_smul_fderiv_logObj {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) :
    fderiv ℝ (hermiteEnergyObj n) x = hermiteEnergyObj n x • fderiv ℝ (hermiteLogObj n) x :=
  (hasFDerivAt_hermiteEnergyObj hx).fderiv

/-- Critical-point equivalence for `hermiteLogObj n`: `fderiv ℝ (hermiteLogObj n) x = 0` on
`strictMonoSet n` if and only if `hermiteEquilibriumSystem n x = 0`. -/
theorem fderiv_hermiteLogObj_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ (hermiteLogObj n) x = 0 ↔ hermiteEquilibriumSystem n x = 0 := by
  classical
  constructor
  · intro h
    ext k
    have hk := congrArg (· (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ))) h
    rw [fderiv_hermiteLogObj_apply hx, zero_apply] at hk
    simpa [Pi.single_apply] using hk
  · intro h
    rw [fderiv_hermiteLogObj hx, h]
    simp

/-- Critical-point equivalence for `hermiteEnergyObj n`: `fderiv ℝ (hermiteEnergyObj n) x = 0` on
`strictMonoSet n` if and only if `hermiteEquilibriumSystem n x = 0`. -/
theorem fderiv_hermiteEnergyObj_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    fderiv ℝ (hermiteEnergyObj n) x = 0 ↔ hermiteEquilibriumSystem n x = 0 := by
  rw [fderiv_hermiteEnergyObj_eq_smul_fderiv_logObj hx, smul_eq_zero,
    or_iff_right (hermiteEnergyObj_pos_of_mem hx).ne', fderiv_hermiteLogObj_eq_zero_iff hx]

end CriticalPointEquivalence

section ConcavityUniquenessAndJacobian

/-- Coordinate slice quadratic potential `t ↦ (1 / 2) * t ^ 2` for the Hermite electrostatic
energy. -/
noncomputable def hermiteSlicePotential (t : ℝ) : ℝ := (1 / 2 : ℝ) * t ^ 2

/-- Definitional expansion of `hermiteSlicePotential`. -/
theorem hermiteSlicePotential_def (t : ℝ) : hermiteSlicePotential t = (1 / 2 : ℝ) * t ^ 2 := by
  rw [hermiteSlicePotential]

/-- First derivative of `hermiteSlicePotential` at `t : ℝ` is `t`. -/
@[simp, grind =]
theorem deriv_hermiteSlicePotential (t : ℝ) : deriv hermiteSlicePotential t = t := by
  have hd : HasDerivAt hermiteSlicePotential t t := by
    rw [show hermiteSlicePotential = fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 from
      funext hermiteSlicePotential_def]
    exact ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  exact hd.deriv

/-- Second derivative of `hermiteSlicePotential` at `t : ℝ` is `1`. -/
@[simp, grind =]
theorem secondDeriv_hermiteSlicePotential (t : ℝ) :
    deriv (deriv hermiteSlicePotential) t = 1 := by
  rw [show deriv hermiteSlicePotential = id from funext deriv_hermiteSlicePotential]
  simp

private lemma hermiteElectrostaticEnergy_eq_separated (n : ℕ) (x : Fin n → ℝ) :
    hermiteElectrostaticEnergy n x =
      -logRepulsionSum x + ∑ k : Fin n, hermiteSlicePotential (x k) := by
  rw [hermiteElectrostaticEnergy_def, hermiteLogObj_def]
  simp only [hermiteSlicePotential_def, mul_sum]
  ring

private lemma hermite_separated_package (n : ℕ) :
    ContDiffOn ℝ 2 (hermiteElectrostaticEnergy n) (strictMonoSet n) ∧
    (∀ x ∈ strictMonoSet n, fderiv ℝ (hermiteElectrostaticEnergy n) x =
      ∑ k : Fin n, (x k - ∑ j ∈ univ.erase k, (x k - x j)⁻¹) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) ∧
    (∀ x ∈ strictMonoSet n, ∀ v w : Fin n → ℝ,
      fderiv ℝ (fderiv ℝ (hermiteElectrostaticEnergy n)) x v w =
        w ⬝ᵥ (separatedHessian x (fun _ ↦ 1) *ᵥ v)) ∧
    StrictConvexOn ℝ (strictMonoSet n) (hermiteElectrostaticEnergy n) ∧
    StrictConcaveOn ℝ (strictMonoSet n) (hermiteLogObj n) := by
  have hpkg := separatedLogRepulsion_strictConvexOn (isOpen_strictMonoSet n)
    (convex_strictMonoSet n) Subset.rfl (fun _ : Fin n ↦ hermiteSlicePotential)
    (fun _ _ _ ↦ by
      rw [show hermiteSlicePotential = fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 from
        funext hermiteSlicePotential_def]
      exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt)
    (fun x _ k ↦ by rw [secondDeriv_hermiteSlicePotential]; exact zero_lt_one)
  have hE : (fun x : Fin n → ℝ ↦
      -logRepulsionSum x + ∑ k : Fin n, hermiteSlicePotential (x k)) =
      hermiteElectrostaticEnergy n :=
    funext fun x ↦ (hermiteElectrostaticEnergy_eq_separated n x).symm
  rw [hE] at hpkg
  rcases hpkg with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, fun x hx ↦ ?_, fun x hx v w ↦ ?_, h4, ?_⟩
  · simpa [deriv_hermiteSlicePotential] using h2 x hx
  · simpa [secondDeriv_hermiteSlicePotential] using h3 x hx v w
  · simpa [hermiteElectrostaticEnergy_def, neg_neg] using h5

/-- Strict concavity of `hermiteLogObj n` on `strictMonoSet n`. -/
theorem strictConcaveOn_hermiteLogObj (n : ℕ) :
    StrictConcaveOn ℝ (strictMonoSet n) (hermiteLogObj n) :=
  (hermite_separated_package n).2.2.2.2

/-- Strict convexity of `hermiteElectrostaticEnergy n` on `strictMonoSet n`. -/
theorem strictConvexOn_hermiteElectrostaticEnergy (n : ℕ) :
    StrictConvexOn ℝ (strictMonoSet n) (hermiteElectrostaticEnergy n) :=
  (hermite_separated_package n).2.2.2.1

/-- Second Fréchet derivative of `hermiteElectrostaticEnergy n` on `strictMonoSet n` matches
`separatedHessian x (fun _ ↦ 1)`. -/
theorem fderiv_fderiv_hermiteElectrostaticEnergy_apply {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (hermiteElectrostaticEnergy n)) x v w =
      w ⬝ᵥ (separatedHessian x (fun _ ↦ 1) *ᵥ v) :=
  (hermite_separated_package n).2.2.1 x hx v w

/-- Second Fréchet derivative of `hermiteLogObj n` on `strictMonoSet n` is
`-separatedHessian x (fun _ ↦ 1)`, with diagonal entries `-(1 + ∑_{m ≠ i} (x_i - x_m)⁻²)` and
strictly positive off-diagonal entries `+(x_i - x_j)⁻²` for `i ≠ j`. -/
theorem fderiv_fderiv_hermiteLogObj_apply {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (hermiteLogObj n)) x v w =
      w ⬝ᵥ ((-separatedHessian x (fun _ ↦ 1)) *ᵥ v) := by
  have hneg : hermiteLogObj n = fun y ↦ -hermiteElectrostaticEnergy n y := by
    ext y; rw [hermiteElectrostaticEnergy_def, neg_neg]
  have hf : fderiv ℝ (hermiteLogObj n) = fun y ↦ -fderiv ℝ (hermiteElectrostaticEnergy n) y := by
    ext y u
    rw [hneg, fderiv_fun_neg, neg_apply]
  rw [hf, fderiv_fun_neg, neg_apply, neg_apply,
    fderiv_fderiv_hermiteElectrostaticEnergy_apply hx v w, neg_mulVec, dotProduct_neg]

/-- Any two critical points of `hermiteLogObj n` in `strictMonoSet n` coincide. -/
theorem hermiteLogObj_critical_unique {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) (hy : y ∈ strictMonoSet n)
    (hxf : fderiv ℝ (hermiteLogObj n) x = 0) (hyf : fderiv ℝ (hermiteLogObj n) y = 0) :
    x = y := by
  have hdiff : ∀ z ∈ strictMonoSet n, DifferentiableAt ℝ (hermiteLogObj n) z := fun z hz ↦
    (hasFDerivAt_hermiteLogObj hz).differentiableAt
  exact ((unique_max_of_strictConcaveOn (convex_strictMonoSet n)
    (strictConcaveOn_hermiteLogObj n) hdiff hx hxf).2 y hy hyf).symm

/-- Existence and uniqueness of the critical point of `hermiteLogObj n` in `strictMonoSet n`. -/
theorem existsUnique_critical_hermiteLogObj (n : ℕ) :
    ∃! x : Fin n → ℝ, x ∈ strictMonoSet n ∧ fderiv ℝ (hermiteLogObj n) x = 0 := by
  obtain ⟨x, hx, -, hcrit⟩ := exists_isMaxOn_hermiteEnergyObj n
  have hlog : fderiv ℝ (hermiteLogObj n) x = 0 :=
    (fderiv_hermiteLogObj_eq_zero_iff hx).mpr ((fderiv_hermiteEnergyObj_eq_zero_iff hx).mp hcrit)
  exact ⟨x, ⟨hx, hlog⟩, fun y ⟨hy, hyc⟩ ↦ (hermiteLogObj_critical_unique hx hy hlog hyc).symm⟩

/-- `Polynomial.hermiteZero n` is simultaneously the unique critical point of `hermiteEnergyObj n`
and `hermiteLogObj n` in `strictMonoSet n`, the unique solution in `strictMonoSet n` to
`hermiteEquilibriumSystem n x = 0`, the unique strict global maximizer of both `hermiteLogObj n`
and `hermiteEnergyObj n` on `strictMonoSet n`, and the unique strict global minimizer of
`hermiteElectrostaticEnergy n` on `strictMonoSet n`. -/
theorem hermiteZero_unique_critical_and_maximizer (n : ℕ) :
    let z := hermiteZero n
    z ∈ strictMonoSet n ∧
    (∀ y ∈ strictMonoSet n, fderiv ℝ (hermiteEnergyObj n) y = 0 ↔ y = z) ∧
    (∀ y ∈ strictMonoSet n, fderiv ℝ (hermiteLogObj n) y = 0 ↔ y = z) ∧
    (∀ y ∈ strictMonoSet n, hermiteEquilibriumSystem n y = 0 ↔ y = z) ∧
    (∀ y ∈ strictMonoSet n, y ≠ z → hermiteLogObj n y < hermiteLogObj n z) ∧
    (∀ y ∈ strictMonoSet n, y ≠ z → hermiteEnergyObj n y < hermiteEnergyObj n z) ∧
    (∀ y ∈ strictMonoSet n, y ≠ z →
      hermiteElectrostaticEnergy n z < hermiteElectrostaticEnergy n y) := by
  intro z
  have hz_mem : z ∈ strictMonoSet n := hermiteZero_mem_strictMonoSet n
  have hz_eq : hermiteEquilibriumSystem n z = 0 := hermiteZero_satisfies_equilibrium n
  have hz_log : fderiv ℝ (hermiteLogObj n) z = 0 :=
    (fderiv_hermiteLogObj_eq_zero_iff hz_mem).mpr hz_eq
  have hdiff : ∀ y ∈ strictMonoSet n, DifferentiableAt ℝ (hermiteLogObj n) y := fun y hy ↦
    (hasFDerivAt_hermiteLogObj hy).differentiableAt
  have hmax := unique_max_of_strictConcaveOn (convex_strictMonoSet n)
    (strictConcaveOn_hermiteLogObj n) hdiff hz_mem hz_log
  have huniq_log : ∀ y ∈ strictMonoSet n, fderiv ℝ (hermiteLogObj n) y = 0 ↔ y = z := fun y hy ↦
    ⟨hmax.2 y hy, fun hyz ↦ hyz ▸ hz_log⟩
  have huniq_eq : ∀ y ∈ strictMonoSet n, hermiteEquilibriumSystem n y = 0 ↔ y = z := fun y hy ↦
    (fderiv_hermiteLogObj_eq_zero_iff hy).symm.trans (huniq_log y hy)
  have huniq_en : ∀ y ∈ strictMonoSet n, fderiv ℝ (hermiteEnergyObj n) y = 0 ↔ y = z := fun y hy ↦
    (fderiv_hermiteEnergyObj_eq_zero_iff hy).trans (huniq_eq y hy)
  refine ⟨hz_mem, huniq_en, huniq_log, huniq_eq, hmax.1, fun y hy hne ↦ ?_, fun y hy hne ↦ ?_⟩
  · rw [hermiteEnergyObj_eq_exp_hermiteLogObj hy, hermiteEnergyObj_eq_exp_hermiteLogObj hz_mem]
    exact Real.exp_lt_exp.mpr (hmax.1 y hy hne)
  · rw [hermiteElectrostaticEnergy_def, hermiteElectrostaticEnergy_def]
    exact neg_lt_neg (hmax.1 y hy hne)

/-- `Polynomial.hermiteZero n` maximizes `hermiteEnergyObj n` globally on
`closure (strictMonoSet n)`. -/
theorem isMaxOn_hermiteEnergyObj_hermiteZero (n : ℕ) :
    IsMaxOn (hermiteEnergyObj n) (closure (strictMonoSet n)) (hermiteZero n) := by
  intro y hy
  change hermiteEnergyObj n y ≤ hermiteEnergyObj n (hermiteZero n)
  rcases eq_or_ne y (hermiteZero n) with rfl | hne
  · exact le_rfl
  · by_cases hy_mem : y ∈ strictMonoSet n
    · exact ((hermiteZero_unique_critical_and_maximizer n).2.2.2.2.2.1 y hy_mem hne).le
    · have hy_fr : y ∈ frontier (strictMonoSet n) := by
        rw [(isOpen_strictMonoSet n).frontier_eq]
        exact ⟨hy, hy_mem⟩
      rw [hermiteEnergyObj_eq_zero_on_frontier hy_fr]
      exact (hermiteEnergyObj_pos_of_mem (hermiteZero_mem_strictMonoSet n)).le

/-- Exact Fréchet derivative of the Hermite equilibrium system `hermiteEquilibriumSystem n` at
any `x ∈ strictMonoSet n`, given by the matrix `-separatedHessian x (fun _ ↦ 1)`. -/
theorem hasFDerivAt_hermiteEquilibriumSystem {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) :
    HasFDerivAt (hermiteEquilibriumSystem n)
      ((-separatedHessian x (fun _ ↦ 1)).mulVecLin.toContinuousLinearMap) x := by
  have hx_inj : Function.Injective x := (mem_strictMonoSet.mp hx).injective
  refine hasFDerivAt_pi'' fun k ↦ ?_
  let Dk : (Fin n → ℝ) →L[ℝ] ℝ :=
    (∑ j ∈ univ.erase k, -(((x k - x j) ^ 2)⁻¹) •
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))) -
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)
  have hcoord : HasFDerivAt (fun y : Fin n → ℝ ↦ hermiteEquilibriumSystem n y k) Dk x := by
    simp only [hermiteEquilibriumSystem_apply, one_div]
    refine (HasFDerivAt.fun_sum fun j hj ↦ ?_).sub (hasFDerivAt_apply k x)
    have hkj : x k - x j ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (mem_erase.mp hj).1.symm)
    have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y k - y j)
        ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
          (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
      (hasFDerivAt_apply k x).sub (hasFDerivAt_apply j x)
    exact ((hasDerivAt_inv hkj).comp_hasFDerivAt x hsub).congr_fderiv (by simp)
  have hcomp :
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
        ((-separatedHessian x (fun _ ↦ 1)).mulVecLin.toContinuousLinearMap) = Dk := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecLin_apply]
    change ((-separatedHessian x (fun _ ↦ 1)) *ᵥ v) k = Dk v
    rw [neg_mulVec, Pi.neg_apply, mulVec, dotProduct,
      ← add_sum_erase univ (fun j ↦ separatedHessian x (fun _ ↦ 1) k j * v j) (mem_univ k),
      separatedHessian_diag]
    have hsum : (∑ j ∈ univ.erase k, separatedHessian x (fun _ ↦ 1) k j * v j) =
        ∑ j ∈ univ.erase k, -(((x k - x j) ^ 2)⁻¹) * v j :=
      sum_congr rfl fun j hj ↦ by rw [separatedHessian_of_ne x _ (mem_erase.mp hj).1.symm]
    rw [hsum]
    dsimp only [Dk]
    simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [add_mul, one_mul, neg_add, neg_add, add_assoc, add_comm (-v k), sum_mul,
      ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcomp]
  exact hcoord

/-- Evaluation of the Fréchet derivative of `hermiteEquilibriumSystem n` at `x ∈ strictMonoSet n`
via `-separatedHessian x (fun _ ↦ 1)`. -/
theorem fderiv_hermiteEquilibriumSystem_apply {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) (v : Fin n → ℝ) :
    fderiv ℝ (hermiteEquilibriumSystem n) x v = (-separatedHessian x (fun _ ↦ 1)) *ᵥ v := by
  rw [(hasFDerivAt_hermiteEquilibriumSystem hx).fderiv]
  rfl

/-- Invertibility of the Hermite Newton-system Jacobian at every `x ∈ strictMonoSet n`: its
Fréchet derivative is `-separatedHessian x (fun _ ↦ 1)`, which is a unit, has nonzero determinant,
and acts bijectively by matrix-vector multiplication. -/
theorem hermiteEquilibriumSystem_jacobian_invertible {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) :
    (∀ v : Fin n → ℝ,
      fderiv ℝ (hermiteEquilibriumSystem n) x v = (-separatedHessian x (fun _ ↦ 1)) *ᵥ v) ∧
    IsUnit (-separatedHessian x (fun _ ↦ 1)) ∧
    (-separatedHessian x (fun _ ↦ 1)).det ≠ 0 ∧
    Function.Bijective (-separatedHessian x (fun _ ↦ 1)).mulVec := by
  have hinv := separatedHessian_invertible x (fun _ : Fin n ↦ zero_lt_one)
  refine ⟨fderiv_hermiteEquilibriumSystem_apply hx, hinv.1.neg, ?_, ?_⟩
  · rw [det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hinv.2.1
  · have hneg : (-separatedHessian x (fun _ ↦ 1)).mulVec =
        fun v ↦ -(separatedHessian x (fun _ ↦ 1) *ᵥ v) := funext fun v ↦ neg_mulVec v _
    rw [hneg]
    exact Function.Bijective.comp ⟨neg_injective, neg_surjective⟩ hinv.2.2

/-- Concrete degree `n = 2` witness that the `(0, 1)` mixed second partial derivative of
`hermiteLogObj 2` at `hermiteZero 2` is strictly positive. -/
theorem hermite_hessian_offDiag_pos_witness :
    0 < fderiv ℝ (fderiv ℝ (hermiteLogObj 2)) (hermiteZero 2)
      (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1) := by
  classical
  have hx := hermiteZero_mem_strictMonoSet 2
  rw [fderiv_fderiv_hermiteLogObj_apply hx, single_dotProduct, one_mul, neg_mulVec, Pi.neg_apply,
    mulVec, dotProduct_single, mul_one,
    separatedHessian_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0), neg_neg]
  exact inv_pos.mpr (sq_pos_of_ne_zero
    (sub_ne_zero.mpr ((mem_strictMonoSet.mp hx) (by decide : (0 : Fin 2) < 1)).ne'))

end ConcavityUniquenessAndJacobian

end Papers.arxiv_2109_09184

end
