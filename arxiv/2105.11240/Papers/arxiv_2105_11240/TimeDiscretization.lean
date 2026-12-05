module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saeed Bajalan, Nastaran Bajalan, "Novel ANN method for solving ordinary and fractional
Black-Scholes equation", arXiv:2105.11240 (v1), https://arxiv.org/abs/2105.11240
(DOI: 10.1155/2021/5511396). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Time Discretization: Ordinary Theta-Scheme and Fractional L1 Approximation

Formalizes Section 3.1 (lines 197–250) of Bajalan and Bajalan
(`arXiv:2105.11240v1`):

1. **Ordinary time discretization**: uniform temporal mesh $t_i = i\,\Delta t$
   ($\Delta t = T / N$), the $\theta$-weighted semi-discrete operator
   (`Papers.arxiv_2105_11240.thetaTimeDiscretizationRhs`) bridged to `NumericalAnalysis.thetaWeight`
   (covering implicit $\theta = 1$, explicit $\theta = 0$, and Crank–Nicolson $\theta = 1/2$),
   and the Backward Euler first-order truncation bound.
2. **Fractional $L^1$ Caputo time discretization (Sun–Wu 2006)**: defines the $L^1$ quadrature
   weights $b_m = (m + 1)^{1 - \alpha} - m^{1 - \alpha}$ (`l1CaputoWeight`), the
   discrete $L^1$ Caputo derivative (`Papers.arxiv_2105_11240.l1CaputoDeriv`) and its algebraic
   summation-by-parts bracket (`l1CaputoBracket`), proves the summation-by-parts
   identity (`l1CaputoDeriv_eq_bracket`), and proves the repaired $L^1$ Caputo
   discretization error bound (`Papers.arxiv_2105_11240.sunWu_caputo_discretization_error`) for all
   $0 < \alpha < 1$, $1 \le k \le N$, $T > 0$, and $q \in C^2([0, t_k])$, together with a
   compiling counterexample to the literal integrand in Theorem 3.1 / Eq. (8)
   (`Papers.arxiv_2105_11240.sunWu_literal_integrand_counterexample`).
3. **Fractional time-stepping least-squares cost functional**: defines the nonlinear least-squares
   objective (`Papers.arxiv_2105_11240.fractionalTimeCost`) and proves nonnegativity and exact-zero
   characterization on nonempty grids.

## Main declarations

- `Papers.arxiv_2105_11240.timeStepSize`, `Papers.arxiv_2105_11240.timeNode`,
  `Papers.arxiv_2105_11240.thetaTimeDiscretizationRhs`,
  `Papers.arxiv_2105_11240.thetaTimeDiscretizationRhs_eq_thetaWeight`,
  `backwardEuler_temporal_truncation_le`: ordinary $\theta$-discretization and
  Backward Euler truncation error.
- `Papers.arxiv_2105_11240.l1CaputoWeight`, `Papers.arxiv_2105_11240.l1CaputoDeriv`,
  `Papers.arxiv_2105_11240.l1CaputoBracket`, `Papers.arxiv_2105_11240.l1CaputoDeriv_eq_bracket`,
  `Papers.arxiv_2105_11240.l1CaputoDeriv_literal_eq_235_counterexample`: $L^1$ Caputo
  weights, operator, summation-by-parts identity, and Eq. (9) counterexample.
- `Papers.arxiv_2105_11240.sunWu_caputo_discretization_error`,
  `Papers.arxiv_2105_11240.sunWu_caputo_discretization_error_bracket`,
  `Papers.arxiv_2105_11240.sunWu_caputo_discretization_error_of_contDiff`,
  `sunWu_literal_integrand_counterexample`: repaired Sun–Wu $L^1$ error theorem
  and counterexample to literal Eq. (8).
- `Papers.arxiv_2105_11240.fractionalTimeCost`, `Papers.arxiv_2105_11240.fractionalTimeCost_nonneg`,
  `Papers.arxiv_2105_11240.fractionalTimeCost_eq_zero_iff`,
  `fractionalTimeCost_literal_eq_243_counterexample`: time-stepping least-squares
  cost functional and Eqs. (10)–(11) counterexample.

## Source correspondence

- Compiled source `elsarticle-template.tex`, Section 3.1
  (lines 197–250):
  - Eq. (6) (lines 211–213): `thetaTimeDiscretizationRhs`,
    `thetaTimeDiscretizationRhs_eq_thetaWeight`.
  - Theorem 3.1 & Eq. (8) (Sun & Wu 2006, lines 222–230): `sunWu_caputo_discretization_error`,
    `sunWu_caputo_discretization_error_bracket`, `sunWu_literal_integrand_counterexample`.
  - Eq. (9) (lines 234–236): `l1CaputoDeriv`, `l1CaputoDeriv_eq_bracket`,
    `l1CaputoDeriv_literal_eq_235_counterexample`.
  - Eqs. (10)–(11) (lines 242–248): `fractionalTimeCost`, `fractionalTimeCost_nonneg`,
    `fractionalTimeCost_eq_zero_iff`, `fractionalTimeCost_literal_eq_243_counterexample`.

## Formalization Notes

- **Theorem 3.1 / Eq. (8) (lines 225–228)**: the integrand denominator is written $(t -
  t_k)^\alpha$ instead of
  $(t_k - t)^\alpha$ (for $t \in (0, t_k)$, $t - t_k < 0$, so $(t - t_k)^{1/2}$ is undefined in
  $\mathbb{R}$ and evaluates to $0$ under real power totalization, violating the bound on
  $q(t) = t$); the differential is written $\Delta t$ instead of $\mathrm{d}t$; $q(t_k)$ is
  written $q(x, t_k)$; and $1 \le k \le N$ is omitted. Formalized in repaired form and refuted in
  literal form by `sunWu_literal_integrand_counterexample`.
- **Eq. (9) (line 235)**: the summand numerator writes $\hat{U}_{n+1-j}(S) - \hat{U}_{n-j}(S)$
  using dummy index $j$ instead of the summation variable $m$. Repaired in `l1CaputoDeriv` and
  refuted in literal form for every $j \in \mathbb{N}$ by
  `l1CaputoDeriv_literal_eq_235_counterexample`.
- **Eqs. (10)–(11) (lines 243, 247)**: the second term in the numerator evaluates
  $\hat{U}$ at $S_m$ (indexed by time index $m$) rather than $S_i$. Repaired in
  `fractionalTimeCost` and refuted in literal form by
  `fractionalTimeCost_literal_eq_243_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory NumericalAnalysis Real Set
open scoped Topology

namespace Papers.arxiv_2105_11240

/-! ### Ordinary Time Discretization -/

section OrdinaryTimeDiscretization

/-- Uniform temporal step size $\Delta t = T / N$. -/
noncomputable def timeStepSize (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)

/-- Definitional unfolding of `timeStepSize`. -/
theorem timeStepSize_def (T : ℝ) (N : ℕ) : timeStepSize T N = T / (N : ℝ) := rfl

/-- Temporal grid node $t_i = i\,\Delta t$ on $[0, T]$. -/
noncomputable def timeNode (T : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * timeStepSize T N

/-- Definitional unfolding of `timeNode`. -/
theorem timeNode_def (T : ℝ) (N i : ℕ) : timeNode T N i = (i : ℝ) * timeStepSize T N := rfl

/-- $\theta$-weighted semi-discrete right-hand side at step $i$:
$\theta\,\Omega(\partial_S U_i, \partial_{SS} U_i, U_i, S, i\,\Delta t) +
(1 - \theta)\,\Omega(\partial_S U_{i-1}, \partial_{SS} U_{i-1}, U_{i-1}, S, (i-1)\,\Delta t)$. -/
noncomputable def thetaTimeDiscretizationRhs
    (θ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) : ℝ :=
  θ * Ω (deriv (U i) S) (deriv (deriv (U i)) S) (U i S) S ((i : ℝ) * Δt) +
    (1 - θ) * Ω (deriv (U (i - 1)) S) (deriv (deriv (U (i - 1))) S)
      (U (i - 1) S) S (((i - 1 : ℕ) : ℝ) * Δt)

/-- Definitional unfolding of `thetaTimeDiscretizationRhs`. -/
theorem thetaTimeDiscretizationRhs_def
    (θ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) :
    thetaTimeDiscretizationRhs θ Ω U S Δt i =
      θ * Ω (deriv (U i) S) (deriv (deriv (U i)) S) (U i S) S ((i : ℝ) * Δt) +
        (1 - θ) * Ω (deriv (U (i - 1)) S) (deriv (deriv (U (i - 1))) S)
          (U (i - 1) S) S (((i - 1 : ℕ) : ℝ) * Δt) := rfl

/-- Identification of `thetaTimeDiscretizationRhs` with `NumericalAnalysis.thetaWeight` under the
affine weight reparametrization $\vartheta = 2\theta - 1$. -/
theorem thetaTimeDiscretizationRhs_eq_thetaWeight
    (θ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) :
    thetaTimeDiscretizationRhs θ Ω U S Δt i =
      thetaWeight (2 * θ - 1)
        (Ω (deriv (U (i - 1)) S) (deriv (deriv (U (i - 1))) S)
          (U (i - 1) S) S (((i - 1 : ℕ) : ℝ) * Δt))
        (Ω (deriv (U i) S) (deriv (deriv (U i)) S) (U i S) S ((i : ℝ) * Δt)) := by
  rw [thetaTimeDiscretizationRhs_def, thetaWeight_def, smul_eq_mul, smul_eq_mul]
  ring

/-- Implicit scheme ($\theta = 1$): uses only the posterior time-step $i$. -/
@[simp]
theorem thetaTimeDiscretizationRhs_one
    (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) :
    thetaTimeDiscretizationRhs 1 Ω U S Δt i =
      Ω (deriv (U i) S) (deriv (deriv (U i)) S) (U i S) S ((i : ℝ) * Δt) := by
  rw [thetaTimeDiscretizationRhs_def]
  ring

/-- Explicit scheme ($\theta = 0$): uses only the computing time-step $i - 1$. -/
@[simp]
theorem thetaTimeDiscretizationRhs_zero
    (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) :
    thetaTimeDiscretizationRhs 0 Ω U S Δt i =
      Ω (deriv (U (i - 1)) S) (deriv (deriv (U (i - 1))) S)
        (U (i - 1) S) S (((i - 1 : ℕ) : ℝ) * Δt) := by
  rw [thetaTimeDiscretizationRhs_def]
  ring

/-- Crank–Nicolson scheme ($\theta = 1/2$): averages the two adjacent time levels equally. -/
theorem thetaTimeDiscretizationRhs_half
    (Ω : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) (S Δt : ℝ) (i : ℕ) :
    thetaTimeDiscretizationRhs (1 / 2) Ω U S Δt i =
      (1 / 2 : ℝ) *
        (Ω (deriv (U i) S) (deriv (deriv (U i)) S) (U i S) S ((i : ℝ) * Δt) +
          Ω (deriv (U (i - 1)) S) (deriv (deriv (U (i - 1))) S)
            (U (i - 1) S) S (((i - 1 : ℕ) : ℝ) * Δt)) := by
  rw [thetaTimeDiscretizationRhs_def]
  ring

/-- First-order Backward Euler temporal truncation error bound on $[t, t + \Delta t]$:
$|(f(t + \Delta t) - f(t)) / \Delta t - f'(t + \Delta t)| \le \frac{1}{2} M_2 \Delta t$. -/
theorem backwardEuler_temporal_truncation_le {f : ℝ → ℝ} {t Δt M₂ : ℝ} (hΔt : 0 < Δt)
    (hf : ContDiffOn ℝ 2 f (Icc t (t + Δt))) (hd : DifferentiableAt ℝ f (t + Δt))
    (hM₂ : ∀ s ∈ Icc t (t + Δt), |iteratedDeriv 2 f s| ≤ M₂) :
    |(f (t + Δt) - f t) / Δt - deriv f (t + Δt)| ≤ (1 / 2) * M₂ * Δt :=
  abs_diffQuot_sub_deriv_backwardEuler_le hΔt hf hd hM₂

end OrdinaryTimeDiscretization

/-! ### Fractional L1 Caputo Time Discretization and Summation by Parts -/

section FractionalL1Scheme

/-- $L^1$ Caputo quadrature weight $b_m = (m + 1)^{1 - \alpha} - m^{1 - \alpha}$. -/
noncomputable def l1CaputoWeight (α : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ (1 - α) - (m : ℝ) ^ (1 - α)

/-- Definitional unfolding of `l1CaputoWeight`. -/
theorem l1CaputoWeight_def (α : ℝ) (m : ℕ) :
    l1CaputoWeight α m = ((m : ℝ) + 1) ^ (1 - α) - (m : ℝ) ^ (1 - α) := rfl

/-- For $\alpha < 1$, the initial weight is $b_0 = 1$. -/
@[simp]
theorem l1CaputoWeight_zero {α : ℝ} (hα : α < 1) : l1CaputoWeight α 0 = 1 := by
  rw [l1CaputoWeight_def, Nat.cast_zero, zero_add, Real.one_rpow,
    Real.zero_rpow (sub_ne_zero.mpr hα.ne'), sub_zero]

/-- For $0 < \alpha < 1$, every $L^1$ weight $b_m$ is strictly positive. -/
theorem l1CaputoWeight_pos {α : ℝ} (hα1 : α < 1) (m : ℕ) :
    0 < l1CaputoWeight α m := by
  rw [l1CaputoWeight_def, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg m) (by linarith) (sub_pos.mpr hα1)

/-- Telescoping sum of the first $k$ weights: $\sum_{m=0}^{k-1} b_m = k^{1 - \alpha}$ for
$\alpha < 1$. -/
theorem sum_l1CaputoWeight {α : ℝ} (hα : α < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, l1CaputoWeight α m = (k : ℝ) ^ (1 - α) := by
  have hcongr : ∑ m ∈ Finset.range k, l1CaputoWeight α m =
      ∑ m ∈ Finset.range k, (((m + 1 : ℕ) : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [l1CaputoWeight_def, Nat.cast_add, Nat.cast_one]
  rw [hcongr, Finset.sum_range_sub (fun m ↦ (m : ℝ) ^ (1 - α)) k, Nat.cast_zero,
    Real.zero_rpow (sub_ne_zero.mpr hα.ne'), sub_zero]

/-- Discrete $L^1$ Caputo time derivative of order $\alpha$ with step $\Delta t$ at grid index $k$:
$\frac{\Delta t^{-\alpha}}{\Gamma(2 - \alpha)} \sum_{m=0}^{k-1} b_m (q_{k - m} - q_{k - 1 - m})$. -/
noncomputable def l1CaputoDeriv (α Δt : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Δt ^ (-α) / Real.Gamma (2 - α)) *
    ∑ m ∈ Finset.range k, l1CaputoWeight α m * (q (k - m) - q (k - 1 - m))

/-- Definitional unfolding of `l1CaputoDeriv`. -/
theorem l1CaputoDeriv_def (α Δt : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    l1CaputoDeriv α Δt q k =
      (Δt ^ (-α) / Real.Gamma (2 - α)) *
        ∑ m ∈ Finset.range k, l1CaputoWeight α m * (q (k - m) - q (k - 1 - m)) := rfl

/-- Summation-by-parts algebraic bracket in the $L^1$ Caputo discretization:
$b_0 q_k - \sum_{m=1}^{k-1} (b_{k - m - 1} - b_{k - m}) q_m - b_{k - 1} q_0$. -/
noncomputable def l1CaputoBracket (α : ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  l1CaputoWeight α 0 * q k -
    ∑ m ∈ Finset.Ico 1 k, (l1CaputoWeight α (k - m - 1) - l1CaputoWeight α (k - m)) * q m -
    l1CaputoWeight α (k - 1) * q 0

/-- Definitional unfolding of `l1CaputoBracket`. -/
theorem l1CaputoBracket_def (α : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    l1CaputoBracket α q k =
      l1CaputoWeight α 0 * q k -
        ∑ m ∈ Finset.Ico 1 k, (l1CaputoWeight α (k - m - 1) - l1CaputoWeight α (k - m)) * q m -
        l1CaputoWeight α (k - 1) * q 0 := rfl

/-- Algebraic summation-by-parts identity relating the difference form `l1CaputoDeriv` and the
point-value form `l1CaputoBracket` for all $1 \le k$. -/
theorem l1CaputoDeriv_eq_bracket {k : ℕ} (hk : 1 ≤ k) (α Δt : ℝ) (q : ℕ → ℝ) :
    l1CaputoDeriv α Δt q k =
      (Δt ^ (-α) / Real.Gamma (2 - α)) * l1CaputoBracket α q k := by
  rw [l1CaputoDeriv_def, l1CaputoBracket_def]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  simp only [Nat.succ_eq_add_one]
  rw [← Finset.sum_range_reflect
    (fun m ↦ l1CaputoWeight α m * (q (n + 1 - m) - q (n + 1 - 1 - m))) (n + 1)]
  have hrefl : ∑ m ∈ Finset.range (n + 1),
      l1CaputoWeight α (n + 1 - 1 - m) *
        (q (n + 1 - (n + 1 - 1 - m)) - q (n + 1 - 1 - (n + 1 - 1 - m))) =
      ∑ m ∈ Finset.range (n + 1), l1CaputoWeight α (n - m) * (q (m + 1) - q m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h1 : n + 1 - 1 - m = n - m := by omega
    have h2 : n + 1 - (n - m) = m + 1 := by omega
    have h3 : n + 1 - 1 - (n - m) = m := by omega
    rw [h1, h2, h3]
  rw [hrefl]
  have hsplit : ∑ m ∈ Finset.range (n + 1), l1CaputoWeight α (n - m) * (q (m + 1) - q m) =
      (∑ m ∈ Finset.range (n + 1), l1CaputoWeight α (n - m) * q (m + 1)) -
        ∑ m ∈ Finset.range (n + 1), l1CaputoWeight α (n - m) * q m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ',
    Nat.sub_zero, Nat.add_sub_cancel]
  have hico : Finset.Ico 1 (n + 1) =
      (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩,
      fun ⟨a, ha, h⟩ ↦ by subst h; exact ⟨by omega, by omega⟩⟩
  rw [hico, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  have hmid : ∑ m ∈ Finset.range n,
      (l1CaputoWeight α (n + 1 - (m + 1) - 1) - l1CaputoWeight α (n + 1 - (m + 1))) *
        q (m + 1) =
      (∑ m ∈ Finset.range n, l1CaputoWeight α (n - 1 - m) * q (m + 1)) -
        ∑ m ∈ Finset.range n, l1CaputoWeight α (n - m) * q (m + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have ha : n + 1 - (m + 1) - 1 = n - 1 - m := by omega
    have hb : n + 1 - (m + 1) = n - m := by omega
    rw [ha, hb]
    ring
  rw [hmid]
  have hshift : ∑ m ∈ Finset.range n, l1CaputoWeight α (n - (m + 1)) * q (m + 1) =
      ∑ m ∈ Finset.range n, l1CaputoWeight α (n - 1 - m) * q (m + 1) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show n - (m + 1) = n - 1 - m by omega]
  rw [hshift]
  ring

/-- **Counterexample to the literal summation index in Eq. (9) (line 235)**:
Eq. (9) writes $\hat{U}_{n+1-j}(S) - \hat{U}_{n-j}(S)$ with unquantified subscript $j$
instead of the summation variable $m$. On the quadratic grid sequence $q(k) = k^2$ with
$\alpha = 1/2$, $\Delta t = 1$, and $n = 1$, for every choice of $j \in \mathbb{N}$ the
literal sum differs strictly from `l1CaputoDeriv (1 / 2) 1 (fun k ↦ (k : ℝ) ^ 2) 2`. -/
theorem l1CaputoDeriv_literal_eq_235_counterexample (j : ℕ) :
    (1 / Real.Gamma (2 - (1 / 2 : ℝ))) *
        ∑ m ∈ Finset.range 2,
          ((((1 + 1 - j : ℕ) : ℝ) ^ 2 - ((1 - j : ℕ) : ℝ) ^ 2) / (1 : ℝ) ^ (1 / 2 : ℝ)) *
            l1CaputoWeight (1 / 2) m ≠
      l1CaputoDeriv (1 / 2) 1 (fun k : ℕ ↦ (k : ℝ) ^ 2) 2 := by
  have hw_sum : ∑ m ∈ Finset.range 2, l1CaputoWeight (1 / 2) m = √2 := by
    rw [sum_l1CaputoWeight (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have hw0 : l1CaputoWeight (1 / 2) 0 = 1 := l1CaputoWeight_zero (by norm_num)
  have hw1 : l1CaputoWeight (1 / 2) 1 = √2 - 1 := by
    rw [l1CaputoWeight_def, Real.sqrt_eq_rpow]
    norm_num
  have hrep : l1CaputoDeriv (1 / 2) 1 (fun k : ℕ ↦ (k : ℝ) ^ 2) 2 =
      (1 / Real.Gamma (3 / 2)) * (2 + √2) := by
    have h1r : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := Real.one_rpow _
    rw [l1CaputoDeriv_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hw0, hw1,
      show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, h1r]
    ring
  rw [← Finset.mul_sum, hw_sum, show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, hrep, ne_eq]
  have hG : (1 / Real.Gamma (3 / 2) : ℝ) ≠ 0 :=
    one_div_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [mul_right_inj' hG]
  rcases j with _ | _ | j
  · norm_num
    intro h
    nlinarith [Real.sq_sqrt zero_le_two]
  · norm_num
  · simp only [show 1 + 1 - (j + 2) = 0 by omega, show 1 - (j + 2) = 0 by omega]
    norm_num
    linarith [Real.sqrt_nonneg 2]

end FractionalL1Scheme

/-! ### Sun–Wu L1 Caputo Discretization Error Theorem and Eq. (226) Counterexample -/

section SunWuTheorem

/-- Pointwise quadratic linear-interpolation remainder bound on $[a, b]$: if $f \in C^2$ on
$[a, b]$ with $|f''| \le M$ on $(a, b)$, then
$|f(t) - f(a) - \frac{f(b) - f(a)}{b - a}(t - a)| \le \frac{1}{2} M (t - a)(b - t)$ for all
$t \in [a, b]$. -/
private lemma abs_linear_interp_remainder_le {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (h1 : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s)
    (hM : ∀ s ∈ Ioo a b, |f'' s| ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - f a - ((f b - f a) / (b - a)) * (t - a)| ≤
      (1 / 2) * M * (t - a) * (b - t) := by
  let R : ℝ → ℝ := fun s ↦ f s - f a - ((f b - f a) / (b - a)) * (s - a)
  change |R t| ≤ (1 / 2) * M * (t - a) * (b - t)
  have hRa : R a = 0 := by simp [R]
  have hRb : R b = 0 := by dsimp [R]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]; ring
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [hRa]
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · simp [hRb]
  have hden_pos : 0 < (t - a) * (b - t) := mul_pos (sub_pos.mpr hat) (sub_pos.mpr htb)
  let c : ℝ := R t / ((t - a) * (b - t))
  let ψ : ℝ → ℝ := fun s ↦ R s - c * ((s - a) * (b - s))
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    ((hf.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id)))
  have hψ_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt ψ (f' s - (f b - f a) / (b - a) - c * (a + b - 2 * s)) s := by
    intro s hs
    have hR' : HasDerivAt R (f' s - (f b - f a) / (b - a)) s := by
      have hlin := ((hasDerivAt_id' s).sub_const a).const_mul ((f b - f a) / (b - a))
      convert ((h1 s hs).sub_const (f a)).sub hlin using 1; ring
    have hquad : HasDerivAt (fun u ↦ c * ((u - a) * (b - u))) (c * (a + b - 2 * s)) s := by
      have hp := ((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).const_sub b)
      convert hp.const_mul c using 1; ring
    exact hR'.sub hquad
  have hψa : ψ a = 0 := by simp [ψ, hRa]
  have hψb : ψ b = 0 := by simp [ψ, hRb]
  have hψt : ψ t = 0 := by dsimp [ψ, c]; rw [div_mul_cancel₀ _ hden_pos.ne', sub_self]
  obtain ⟨ξ₁, hξ₁, hder₁⟩ := exists_deriv_eq_zero hat
    (hψ_cont.mono (Icc_subset_Icc_right htb.le)) (hψa.trans hψt.symm)
  obtain ⟨ξ₂, hξ₂, hder₂⟩ := exists_deriv_eq_zero htb
    (hψ_cont.mono (Icc_subset_Icc_left hat.le)) (hψt.trans hψb.symm)
  have hξ₁_mem : ξ₁ ∈ Ioo a b := ⟨hξ₁.1, hξ₁.2.trans htb⟩
  have hξ₂_mem : ξ₂ ∈ Ioo a b := ⟨hat.trans hξ₂.1, hξ₂.2⟩
  let ψ' : ℝ → ℝ := fun s ↦ f' s - (f b - f a) / (b - a) - c * (a + b - 2 * s)
  have hsub12 : Icc ξ₁ ξ₂ ⊆ Ioo a b := fun s ⟨hs1, hs2⟩ ↦
    ⟨hξ₁_mem.1.trans_le hs1, lt_of_le_of_lt hs2 hξ₂_mem.2⟩
  have hψ'_cont : ContinuousOn ψ' (Icc ξ₁ ξ₂) :=
    ((hf'.mono (hsub12.trans Ioo_subset_Icc_self)).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
  have hψ'_eq : ψ' ξ₁ = ψ' ξ₂ := by
    dsimp only [ψ', c]
    rw [← (hψ_deriv ξ₁ hξ₁_mem).deriv, hder₁, ← (hψ_deriv ξ₂ hξ₂_mem).deriv, hder₂]
  obtain ⟨ξ, hξ, hder_ξ⟩ := exists_deriv_eq_zero (hξ₁.2.trans hξ₂.1) hψ'_cont hψ'_eq
  have hξ_mem : ξ ∈ Ioo a b := hsub12 (Ioo_subset_Icc_self hξ)
  have hψ'' : HasDerivAt ψ' (f'' ξ + 2 * c) ξ := by
    have hlin := (((hasDerivAt_id' ξ).const_mul 2).const_sub (a + b)).const_mul c
    convert ((h2 ξ hξ_mem).sub_const _).sub hlin using 1; ring
  have hc_eq : c = -f'' ξ / 2 := by linarith [hψ''.deriv.symm.trans hder_ξ]
  have hc_abs : |c| ≤ (1 / 2) * M := by
    rw [hc_eq, abs_div, abs_neg, abs_two]; linarith [hM ξ hξ_mem]
  have hRt : R t = c * ((t - a) * (b - t)) := by
    dsimp [c]; rw [div_mul_cancel₀ _ hden_pos.ne']
  rw [hRt, abs_mul, abs_of_pos hden_pos]
  calc |c| * ((t - a) * (b - t))
      ≤ ((1 / 2) * M) * ((t - a) * (b - t)) := mul_le_mul_of_nonneg_right hc_abs hden_pos.le
    _ = (1 / 2) * M * (t - a) * (b - t) := by ring

/-- Interval integrability of `(t_k - t) ^ p` on `[a, b]` when `a ≤ b ≤ t_k` and `-1 < p`. -/
private lemma intervalIntegrable_sub_rpow_Icc {a b t_k p : ℝ} (hab : a ≤ b) (hbt : b ≤ t_k)
    (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ ↦ (t_k - t) ^ p) volume a b := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (t_k - a) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hsub : Set.uIcc (t_k - b) (t_k - a) ⊆ Set.uIcc 0 (t_k - a) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  simpa using ((h0.mono_set hsub).comp_sub_left t_k).symm

/-- Convergence of shrinking-interval integrals `∫ (a + δ)..(b - δ) f` to `∫ a..b f` as `δ → 0⁺`. -/
private lemma tendsto_intervalIntegral_shrink {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in (a + δ)..(b - δ), f t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in a..b, f t)) := by
  have hint_icc : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hf
  have hcont : ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
    simpa [Set.uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hint_icc
  have hb_tend : Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc a b] b) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) :
        Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] 0) (𝓝 (b - 0)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with δ hδ
    exact ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1]⟩
  have ha_tend : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc a b] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) :
        Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] 0) (𝓝 (a + 0)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with δ hδ
    exact ⟨by linarith [hδ.1], by linarith [hδ.1, hδ.2]⟩
  have hdiff : Tendsto (fun δ : ℝ ↦ (∫ t in a..(b - δ), f t) - ∫ t in a..(a + δ), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ t in a..b, f t) - ∫ t in a..a, f t)) :=
    (hcont.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp hb_tend |>.sub
      ((hcont.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ha_tend)
  rw [intervalIntegral.integral_same, sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with δ hδ
  have hsub1 : Set.uIcc a (a + δ) ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le (by linarith [hδ.1]), Set.uIcc_of_le hab.le]
    exact Icc_subset_Icc le_rfl (by linarith [hδ.1, hδ.2])
  have hsub2 : Set.uIcc (a + δ) (b - δ) ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le (by linarith [hδ.1, hδ.2]), Set.uIcc_of_le hab.le]
    exact Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1])
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set hsub1) (hf.mono_set hsub2)]

/-- Subinterval $L^1$ Caputo error bound on $[a, b] \subseteq [0, t_k]$:
$\left|\int_a^b (t_k - t)^{-\alpha}
\left(q_1(t) - \frac{q(b) - q(a)}{b - a}\right)\mathrm{d}t\right|
\le \frac{\alpha M}{2} \int_a^b (t_k - t)^{-\alpha - 1} (t - a)(b - t)\,\mathrm{d}t$. -/
private lemma abs_subinterval_l1_error_le {q q₁ q₂ : ℝ → ℝ} {a b t_k α M : ℝ}
    (hab : a < b) (hbt : b ≤ t_k) (hα0 : 0 < α) (hα1 : α < 1)
    (hq : ContinuousOn q (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (h1 : ∀ s ∈ Ioo a b, HasDerivAt q (q₁ s) s)
    (h2 : ∀ s ∈ Ioo a b, HasDerivAt q₁ (q₂ s) s)
    (hM : ∀ s ∈ Ioo a b, |q₂ s| ≤ M) :
    |∫ t in a..b, (t_k - t) ^ (-α) * (q₁ t - (q b - q a) / (b - a))| ≤
      (α * M / 2) * ∫ t in a..b, (t_k - t) ^ (-α - 1) * ((t - a) * (b - t)) := by
  have hM_nn : 0 ≤ M := by
    obtain ⟨m, hm⟩ := exists_between hab
    exact (abs_nonneg (q₂ m)).trans (hM m hm)
  let R : ℝ → ℝ := fun t ↦ q t - q a - ((q b - q a) / (b - a)) * (t - a)
  let R' : ℝ → ℝ := fun t ↦ q₁ t - (q b - q a) / (b - a)
  have hR_bound : ∀ t ∈ Icc a b, |R t| ≤ (1 / 2) * M * (t - a) * (b - t) :=
    fun t ht ↦ abs_linear_interp_remainder_le hab hq hq₁ h1 h2 hM ht
  have hR_cont : ContinuousOn R (Icc a b) :=
    (hq.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hR'_cont : ContinuousOn R' (Icc a b) := hq₁.sub continuousOn_const
  have hR_deriv : ∀ t ∈ Ioo a b, HasDerivAt R (R' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun u ↦ ((q b - q a) / (b - a)) * (u - a))
        ((q b - q a) / (b - a) * 1) t :=
      ((hasDerivAt_id' t).sub_const a).const_mul _
    convert ((h1 t ht).sub_const (q a)).sub hlin using 1
    ring
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (t_k - t) ^ (-α) * R' t) volume a b := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR'_cont
    have hC_nn : 0 ≤ C := (norm_nonneg (R' a)).trans (hC a (left_mem_Icc.mpr hab.le))
    have hdom : IntervalIntegrable (fun t : ℝ ↦ C * (t_k - t) ^ (-α)) volume a b :=
      (intervalIntegrable_sub_rpow_Icc hab.le hbt (by linarith)).const_mul C
    refine hdom.mono_fun (g := fun t : ℝ ↦ (t_k - t) ^ (-α) * R' t) ?_ ?_
    · rw [Set.uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          Or.inl (sub_ne_zero.mpr (lt_of_lt_of_le ht.2 hbt).ne'))
        (hR'_cont.mono Ioo_subset_Icc_self)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hab.le] at ht
      have htk : 0 ≤ t_k - t := sub_nonneg.mpr (ht.2.trans hbt)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg htk _),
        abs_of_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg htk _)), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (Real.rpow_nonneg htk _)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) volume a b := by
    have hdom : IntervalIntegrable (fun t : ℝ ↦ (b - a) * (t_k - t) ^ (-α)) volume a b :=
      (intervalIntegrable_sub_rpow_Icc hab.le hbt (by linarith)).const_mul (b - a)
    refine hdom.mono_fun (g := fun t : ℝ ↦ (t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) ?_ ?_
    · rw [Set.uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          Or.inl (sub_ne_zero.mpr (lt_of_lt_of_le ht.2 hbt).ne'))
        ((continuousOn_id.sub continuousOn_const).mul
          (continuousOn_const.sub continuousOn_id))
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hab.le] at ht
      have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
      have htb : 0 ≤ b - t := sub_nonneg.mpr ht.2
      have htk : 0 ≤ t_k - t := sub_nonneg.mpr (ht.2.trans hbt)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htk _) (mul_nonneg hta htb)),
        abs_of_nonneg (mul_nonneg (sub_pos.mpr hab).le (Real.rpow_nonneg htk _))]
      have hpow_le : (t_k - t) ^ (-α - 1) * (b - t) ≤ (t_k - t) ^ (-α) := by
        rcases eq_or_lt_of_le ht.2 with rfl | htb_lt
        · simp [Real.rpow_nonneg htk]
        · have htk_pos : 0 < t_k - t := lt_of_lt_of_le (sub_pos.mpr htb_lt) (sub_le_sub_right hbt t)
          calc (t_k - t) ^ (-α - 1) * (b - t)
              ≤ (t_k - t) ^ (-α - 1) * (t_k - t) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hbt t) (Real.rpow_nonneg htk _)
            _ = (t_k - t) ^ (-α - 1) * (t_k - t) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (t_k - t) ^ (-α) := by rw [← Real.rpow_add htk_pos]; ring_nf
      calc (t_k - t) ^ (-α - 1) * ((t - a) * (b - t))
          = (t - a) * ((t_k - t) ^ (-α - 1) * (b - t)) := by ring
        _ ≤ (b - a) * (t_k - t) ^ (-α) :=
            mul_le_mul (sub_le_sub_right ht.2 a) hpow_le
              (mul_nonneg (Real.rpow_nonneg htk _) htb) (sub_pos.mpr hab).le
  have hint_mid : IntervalIntegrable (fun t : ℝ ↦ (t_k - t) ^ (-α - 1) * R t) volume a b := by
    have hdom : IntervalIntegrable
        (fun t : ℝ ↦ (1 / 2 * M) * ((t_k - t) ^ (-α - 1) * ((t - a) * (b - t)))) volume a b :=
      hint_rhs.const_mul (1 / 2 * M)
    refine hdom.mono_fun (g := fun t : ℝ ↦ (t_k - t) ^ (-α - 1) * R t) ?_ ?_
    · rw [Set.uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          Or.inl (sub_ne_zero.mpr (lt_of_lt_of_le ht.2 hbt).ne'))
        (hR_cont.mono Ioo_subset_Icc_self)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hab.le] at ht
      have htk : 0 ≤ t_k - t := sub_nonneg.mpr (ht.2.trans hbt)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg htk _),
        abs_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg htk _)
            (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2))))]
      calc (t_k - t) ^ (-α - 1) * |R t|
          ≤ (t_k - t) ^ (-α - 1) * ((1 / 2) * M * (t - a) * (b - t)) :=
            mul_le_mul_of_nonneg_left (hR_bound t (Ioc_subset_Icc_self ht))
              (Real.rpow_nonneg htk _)
        _ = (1 / 2) * M * ((t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) := by ring
  let F : ℝ → ℝ := fun δ ↦
    (t_k - (b - δ)) ^ (-α) * R (b - δ) - (t_k - (a + δ)) ^ (-α) * R (a + δ) -
      α * ∫ t in (a + δ)..(b - δ), (t_k - t) ^ (-α - 1) * R t
  have hev : (fun δ ↦ ∫ t in (a + δ)..(b - δ), (t_k - t) ^ (-α) * R' t) =ᶠ[𝓝[>] (0 : ℝ)] F := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with δ hδ
    have had : a + δ ≤ b - δ := by linarith [hδ.1, hδ.2]
    have hu_deriv : ∀ t ∈ Set.uIcc (a + δ) (b - δ),
        HasDerivAt (fun s ↦ (t_k - s) ^ (-α)) (α * (t_k - t) ^ (-α - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le had] at ht
      have htk : t_k - t ≠ 0 := by linarith [ht.2, hδ.1, hbt]
      have hd := ((hasDerivAt_id' t).const_sub t_k).rpow_const (p := -α) (Or.inl htk)
      convert hd using 1
      ring
    have hv_deriv : ∀ t ∈ Set.uIcc (a + δ) (b - δ), HasDerivAt R (R' t) t := by
      intro t ht
      rw [Set.uIcc_of_le had] at ht
      exact hR_deriv t ⟨by linarith [ht.1, hδ.1], by linarith [ht.2, hδ.1]⟩
    have hu'_int : IntervalIntegrable (fun t : ℝ ↦ α * (t_k - t) ^ (-α - 1))
        volume (a + δ) (b - δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le had]
      exact continuousOn_const.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          Or.inl (by linarith [ht.2, hδ.1, hbt]))
    have hv'_int : IntervalIntegrable R' volume (a + δ) (b - δ) := by
      refine (hR'_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le had]
      exact Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1])
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    dsimp [F]
    simp_rw [mul_assoc] at hibp
    rw [hibp, intervalIntegral.integral_const_mul]
  have ha_lim : Tendsto (fun δ : ℝ ↦ (t_k - (a + δ)) ^ (-α) * R (a + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1_lim : Tendsto (fun δ : ℝ ↦ (t_k - (a + δ)) ^ (-α))
        (𝓝[>] (0 : ℝ)) (𝓝 ((t_k - a) ^ (-α))) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (t_k - (a + δ)) ^ (-α)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith : t_k - (a + 0) ≠ 0))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2_lim : Tendsto (fun δ : ℝ ↦ R (a + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (R a)) := by
      have ha_t : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc a b] a) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) :
            Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] 0) (𝓝 (a + 0)))) ?_
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < b - a)] with δ hδ
        exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      exact (hR_cont.continuousWithinAt (left_mem_Icc.mpr hab.le)).tendsto.comp ha_t
    simpa [show R a = 0 by simp [R]] using h1_lim.mul h2_lim
  have hb_lim : Tendsto (fun δ : ℝ ↦ (t_k - (b - δ)) ^ (-α) * R (b - δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rcases lt_or_eq_of_le hbt with hlt | rfl
    · have h1_lim : Tendsto (fun δ : ℝ ↦ (t_k - (b - δ)) ^ (-α))
          (𝓝[>] (0 : ℝ)) (𝓝 ((t_k - b) ^ (-α))) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ (t_k - (b - δ)) ^ (-α)) 0 :=
          ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith : t_k - (b - 0) ≠ 0))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2_lim : Tendsto (fun δ : ℝ ↦ R (b - δ)) (𝓝[>] (0 : ℝ)) (𝓝 (R b)) := by
        have hb_t : Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc a b] b) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using
              (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) :
                Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] 0) (𝓝 (b - 0)))) ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < b - a)] with δ hδ
          exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        exact (hR_cont.continuousWithinAt (right_mem_Icc.mpr hab.le)).tendsto.comp hb_t
      have hRb : R b = 0 := by
        dsimp [R]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
        ring
      simpa [hRb] using h1_lim.mul h2_lim
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom_lim : Tendsto (fun δ : ℝ ↦ ((1 / 2) * M * (b - a)) * δ ^ (1 - α))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hrpow : Tendsto (fun δ : ℝ ↦ δ ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun δ : ℝ ↦ δ ^ (1 - α)) 0 :=
            continuousAt_rpow_const 0 (1 - α) (Or.inr (sub_pos.mpr hα1).le)
          simpa [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] using
            hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hrpow.const_mul ((1 / 2) * M * (b - a))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < b - a)] with δ hδ
      have hmem : b - δ ∈ Icc a b := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
      have hbd := hR_bound (b - δ) hmem
      have hsub_eq : b - (b - δ) = δ := by ring
      rw [Real.norm_eq_abs, abs_mul, hsub_eq, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _)]
      have hrpow_eq : δ ^ (-α) * δ = δ ^ (1 - α) := by
        calc δ ^ (-α) * δ = δ ^ (-α) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = δ ^ (1 - α) := by rw [← Real.rpow_add hδ.1]; ring_nf
      have hbd_le : b - δ - a ≤ b - a := by linarith [hδ.1]
      rw [hsub_eq] at hbd
      calc δ ^ (-α) * |R (b - δ)|
          ≤ δ ^ (-α) * ((1 / 2) * M * (b - δ - a) * δ) :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hδ.1.le _)
        _ ≤ δ ^ (-α) * ((1 / 2) * M * (b - a) * δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbd_le (by positivity)) hδ.1.le)
              (Real.rpow_nonneg hδ.1.le _)
        _ = ((1 / 2) * M * (b - a)) * (δ ^ (-α) * δ) := by ring
        _ = ((1 / 2) * M * (b - a)) * δ ^ (1 - α) := by rw [hrpow_eq]
  have hF_lim : Tendsto F (𝓝[>] (0 : ℝ))
      (𝓝 (-α * ∫ t in a..b, (t_k - t) ^ (-α - 1) * R t)) := by
    have hmid_lim := (tendsto_intervalIntegral_shrink hab hint_mid).const_mul α
    simpa using (hb_lim.sub ha_lim).sub hmid_lim
  have heq : ∫ t in a..b, (t_k - t) ^ (-α) * R' t =
      -α * ∫ t in a..b, (t_k - t) ^ (-α - 1) * R t :=
    tendsto_nhds_unique (tendsto_intervalIntegral_shrink hab hint_lhs) (hF_lim.congr' hev.symm)
  rw [heq, abs_mul, abs_neg, abs_of_pos hα0]
  have habs_int : |∫ t in a..b, (t_k - t) ^ (-α - 1) * R t| ≤
      ∫ t in a..b, |(t_k - t) ^ (-α - 1) * R t| :=
    intervalIntegral.abs_integral_le_integral_abs hab.le
  have hmono : ∫ t in a..b, |(t_k - t) ^ (-α - 1) * R t| ≤
      ∫ t in a..b, ((1 / 2) * M) * ((t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) := by
    refine intervalIntegral.integral_mono_on hab.le hint_mid.abs
      (hint_rhs.const_mul ((1 / 2) * M)) fun t ht ↦ ?_
    have htk : 0 ≤ t_k - t := sub_nonneg.mpr (ht.2.trans hbt)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg htk _)]
    calc (t_k - t) ^ (-α - 1) * |R t|
        ≤ (t_k - t) ^ (-α - 1) * ((1 / 2) * M * (t - a) * (b - t)) :=
          mul_le_mul_of_nonneg_left (hR_bound t ht) (Real.rpow_nonneg htk _)
      _ = ((1 / 2) * M) * ((t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  calc α * |∫ t in a..b, (t_k - t) ^ (-α - 1) * R t|
      ≤ α * ((1 / 2) * M * ∫ t in a..b, (t_k - t) ^ (-α - 1) * ((t - a) * (b - t))) :=
        mul_le_mul_of_nonneg_left (habs_int.trans hmono) hα0.le
    _ = (α * M / 2) * ∫ t in a..b, (t_k - t) ^ (-α - 1) * ((t - a) * (b - t)) := by ring

/-- Exact quadrature weight integral on a grid interval $[a, b]$:
$\int_a^b (t_k - t)^{-\alpha}\,\mathrm{d}t =
\frac{(t_k - a)^{1 - \alpha} - (t_k - b)^{1 - \alpha}}{1 - \alpha}$. -/
private lemma integral_sub_rpow_neg (a b t_k : ℝ) {α : ℝ} (hα1 : α < 1) :
    ∫ t in a..b, (t_k - t) ^ (-α) =
      ((t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α)) / (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) t_k,
    integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]

/-- Exact evaluation of the $j = 1$ Peano kernel integral on $[t_k - \Delta t, t_k]$:
$\int_{t_k - \Delta t}^{t_k} (t_k - t)^{-\alpha - 1} (t - (t_k - \Delta t))(t_k - t)\,\mathrm{d}t
= \frac{\Delta t^{2 - \alpha}}{(1 - \alpha)(2 - \alpha)}$. -/
private lemma peano_integral_j1 {t_k Δt α : ℝ} (hΔt : 0 < Δt) (hα1 : α < 1) :
    ∫ t in (t_k - Δt)..t_k, (t_k - t) ^ (-α - 1) * ((t - (t_k - Δt)) * (t_k - t)) =
      Δt ^ (2 - α) / ((1 - α) * (2 - α)) := by
  have hcongr : ∫ t in (t_k - Δt)..t_k, (t_k - t) ^ (-α - 1) * ((t - (t_k - Δt)) * (t_k - t)) =
      ∫ t in (t_k - Δt)..t_k, (Δt * (t_k - t) ^ (-α) - (t_k - t) ^ (1 - α)) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htk : 0 < t_k - t := sub_pos.mpr ht.2
    have h1 : (t_k - t) ^ (-α - 1) * (t_k - t) = (t_k - t) ^ (-α) := by
      nth_rw 2 [← Real.rpow_one (t_k - t)]; rw [← Real.rpow_add htk]; ring_nf
    have h2 : (t_k - t) ^ (-α) * (t_k - t) = (t_k - t) ^ (1 - α) := by
      nth_rw 2 [← Real.rpow_one (t_k - t)]; rw [← Real.rpow_add htk]; ring_nf
    calc (t_k - t) ^ (-α - 1) * ((t - (t_k - Δt)) * (t_k - t))
        = (t_k - t) ^ (-α - 1) * (t_k - t) * (Δt - (t_k - t)) := by ring
      _ = Δt * (t_k - t) ^ (-α) - (t_k - t) ^ (-α) * (t_k - t) := by rw [h1]; ring
      _ = Δt * (t_k - t) ^ (-α) - (t_k - t) ^ (1 - α) := by rw [h2]
  have h1a_int : ∫ t in (t_k - Δt)..t_k, (t_k - t) ^ (1 - α) = Δt ^ (2 - α) / (2 - α) := by
    have hpow_rw : ∫ t in (t_k - Δt)..t_k, (t_k - t) ^ (1 - α) =
        ∫ t in (t_k - Δt)..t_k, (t_k - t) ^ (-(α - 1)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf
    rw [hpow_rw, integral_sub_rpow_neg (t_k - Δt) t_k t_k (α := α - 1) (by linarith)]
    simp only [sub_sub_cancel, sub_self, show 1 - (α - 1) = 2 - α by ring,
      Real.zero_rpow (by linarith : 2 - α ≠ 0), sub_zero]
  rw [hcongr, intervalIntegral.integral_sub
    ((intervalIntegrable_sub_rpow_Icc (by linarith) le_rfl (by linarith)).const_mul Δt)
    (intervalIntegrable_sub_rpow_Icc (by linarith) le_rfl (by linarith)),
    intervalIntegral.integral_const_mul, integral_sub_rpow_neg (t_k - Δt) t_k t_k hα1, h1a_int]
  simp only [sub_sub_cancel, sub_self, Real.zero_rpow (sub_ne_zero.mpr hα1.ne'), sub_zero]
  have hrpow : Δt * Δt ^ (1 - α) = Δt ^ (2 - α) := by
    nth_rw 1 [← Real.rpow_one Δt]; rw [← Real.rpow_add hΔt]; ring_nf
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have h2a : 2 - α ≠ 0 := by linarith
  rw [mul_div_assoc', hrpow]
  field_simp [h1a, h2a]
  ring

/-- Nonnegativity of the $j = 2$ Peano integral expression
$\frac{2^{2 - \alpha}}{2 - \alpha} - (1 + 2^{-\alpha}) - (\frac{1}{2 - \alpha} - \frac{1}{2})$
for $0 < \alpha < 1$. -/
private lemma peano_integral_j2 {t_k Δt α : ℝ} (hΔt : 0 < Δt) (hα0 : 0 < α) (hα1 : α < 1) :
    (α * (1 - α) / 2) *
      ∫ t in (t_k - 2 * Δt)..(t_k - Δt),
        (t_k - t) ^ (-α - 1) * ((t - (t_k - 2 * Δt)) * ((t_k - Δt) - t)) =
      (2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α)) - (1 / (2 - α) - 1 / 2)) *
        Δt ^ (2 - α) := by
  have hcongr : ∫ t in (t_k - 2 * Δt)..(t_k - Δt),
      (t_k - t) ^ (-α - 1) * ((t - (t_k - 2 * Δt)) * ((t_k - Δt) - t)) =
      ∫ t in (t_k - 2 * Δt)..(t_k - Δt),
        (-(t_k - t) ^ (1 - α) + 3 * Δt * (t_k - t) ^ (-α) -
          2 * Δt ^ 2 * (t_k - t) ^ (-α - 1)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at ht
    have htk : 0 < t_k - t := by linarith [ht.2]
    have h1 : (t_k - t) ^ (-α - 1) * (t_k - t) ^ 2 = (t_k - t) ^ (1 - α) := by
      calc (t_k - t) ^ (-α - 1) * (t_k - t) ^ 2
          = (t_k - t) ^ (-α - 1) * (t_k - t) ^ (2 : ℝ) := by norm_cast
        _ = (t_k - t) ^ (1 - α) := by rw [← Real.rpow_add htk]; ring_nf
    have h2 : (t_k - t) ^ (-α - 1) * (t_k - t) = (t_k - t) ^ (-α) := by
      calc (t_k - t) ^ (-α - 1) * (t_k - t)
          = (t_k - t) ^ (-α - 1) * (t_k - t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (t_k - t) ^ (-α) := by rw [← Real.rpow_add htk]; ring_nf
    calc (t_k - t) ^ (-α - 1) * ((t - (t_k - 2 * Δt)) * ((t_k - Δt) - t))
        = -((t_k - t) ^ (-α - 1) * (t_k - t) ^ 2) +
            3 * Δt * ((t_k - t) ^ (-α - 1) * (t_k - t)) -
            2 * Δt ^ 2 * (t_k - t) ^ (-α - 1) := by ring
      _ = -(t_k - t) ^ (1 - α) + 3 * Δt * (t_k - t) ^ (-α) -
            2 * Δt ^ 2 * (t_k - t) ^ (-α - 1) := by rw [h1, h2]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ -(t_k - t) ^ (1 - α))
      volume (t_k - 2 * Δt) (t_k - Δt) :=
    (intervalIntegrable_sub_rpow_Icc (by linarith) (by linarith) (by linarith)).neg
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 3 * Δt * (t_k - t) ^ (-α))
      volume (t_k - 2 * Δt) (t_k - Δt) :=
    (intervalIntegrable_sub_rpow_Icc (by linarith) (by linarith) (by linarith)).const_mul _
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ 2 * Δt ^ 2 * (t_k - t) ^ (-α - 1))
      volume (t_k - 2 * Δt) (t_k - Δt) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ Or.inl (by linarith [ht.2]))
  rw [hcongr, intervalIntegral.integral_sub (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ev1 : ∫ t in (t_k - 2 * Δt)..(t_k - Δt), (t_k - t) ^ (1 - α) =
      (2 ^ (2 - α) - 1) / (2 - α) * Δt ^ (2 - α) := by
    have hpow_rw : ∫ t in (t_k - 2 * Δt)..(t_k - Δt), (t_k - t) ^ (1 - α) =
        ∫ t in (t_k - 2 * Δt)..(t_k - Δt), (t_k - t) ^ (-(α - 1)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf
    rw [hpow_rw,
      integral_sub_rpow_neg (t_k - 2 * Δt) (t_k - Δt) t_k (α := α - 1) (by linarith)]
    simp only [show t_k - (t_k - 2 * Δt) = 2 * Δt by ring,
      show t_k - (t_k - Δt) = Δt by ring, show 1 - (α - 1) = 2 - α by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hΔt.le]
    ring
  have ev2 : ∫ t in (t_k - 2 * Δt)..(t_k - Δt), (t_k - t) ^ (-α) =
      (2 ^ (1 - α) - 1) / (1 - α) * Δt ^ (1 - α) := by
    rw [integral_sub_rpow_neg (t_k - 2 * Δt) (t_k - Δt) t_k hα1]
    simp only [show t_k - (t_k - 2 * Δt) = 2 * Δt by ring,
      show t_k - (t_k - Δt) = Δt by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hΔt.le]
    ring
  have ev3 : ∫ t in (t_k - 2 * Δt)..(t_k - Δt), (t_k - t) ^ (-α - 1) =
      (1 - (2 : ℝ) ^ (-α)) / α * Δt ^ (-α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α - 1)) t_k]
    simp only [show t_k - (t_k - Δt) = Δt by ring, show t_k - (t_k - 2 * Δt) = 2 * Δt by ring]
    have hnotmem : (0 : ℝ) ∉ Set.uIcc Δt (2 * Δt) := fun hmem ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hmem
      linarith [hmem.1]
    rw [integral_rpow (Or.inr ⟨by linarith, hnotmem⟩),
      show -α - 1 + 1 = -α by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hΔt.le]
    have hα_ne : α ≠ 0 := hα0.ne'
    field_simp [hα_ne]
    ring
  rw [ev1, ev2, ev3]
  have hp1 : Δt * Δt ^ (1 - α) = Δt ^ (2 - α) := by
    calc Δt * Δt ^ (1 - α) = Δt ^ (1 : ℝ) * Δt ^ (1 - α) := by rw [Real.rpow_one]
      _ = Δt ^ (2 - α) := by rw [← Real.rpow_add hΔt]; ring_nf
  have hp2 : Δt ^ 2 * Δt ^ (-α) = Δt ^ (2 - α) := by
    calc Δt ^ 2 * Δt ^ (-α) = Δt ^ (2 : ℝ) * Δt ^ (-α) := by norm_cast
      _ = Δt ^ (2 - α) := by rw [← Real.rpow_add hΔt]; ring_nf
  have h2a_pow : (2 : ℝ) ^ (2 - α) = 4 * (2 : ℝ) ^ (-α) := by
    calc (2 : ℝ) ^ (2 - α) = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-α) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ = 4 * (2 : ℝ) ^ (-α) := by norm_num
  have h1a_pow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    calc (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-α) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ = 2 * (2 : ℝ) ^ (-α) := by norm_num
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1a_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have h2a_ne : 2 - α ≠ 0 := by linarith
  calc (α * (1 - α) / 2) *
        (-((2 ^ (2 - α) - 1) / (2 - α) * Δt ^ (2 - α)) +
          3 * Δt * ((2 ^ (1 - α) - 1) / (1 - α) * Δt ^ (1 - α)) -
          2 * Δt ^ 2 * ((1 - (2 : ℝ) ^ (-α)) / α * Δt ^ (-α)))
      = ((α * (1 - α) / 2) *
          (-((2 ^ (2 - α) - 1) / (2 - α)) + 3 * ((2 ^ (1 - α) - 1) / (1 - α)) -
            2 * ((1 - (2 : ℝ) ^ (-α)) / α))) * Δt ^ (2 - α) := by
          linear_combination ((α * (1 - α) / 2) * 3 * ((2 ^ (1 - α) - 1) / (1 - α))) * hp1 -
            ((α * (1 - α) / 2) * 2 * ((1 - (2 : ℝ) ^ (-α)) / α)) * hp2
    _ = (2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α)) - (1 / (2 - α) - 1 / 2)) *
          Δt ^ (2 - α) := by
          rw [h2a_pow, h1a_pow]; congr 1; field_simp [hα_ne, h1a_ne, h2a_ne]; ring

/-- Tail bound for the $j = k - m \ge 3$ Peano kernel integrals:
$\sum_{m=0}^{k-3} \int_{t_m}^{t_{m+1}} (t_k - t)^{-\alpha - 1} (t - t_m)(t_{m+1} - t)\,\mathrm{d}t
\le \frac{\Delta t^{2 - \alpha}}{6 \alpha}$. -/
private lemma peano_tail_sum_le {k : ℕ} (hk : 3 ≤ k) {Δt α : ℝ}
    (hΔt : 0 < Δt) (hα0 : 0 < α) :
    ∑ m ∈ Finset.range (k - 2),
      ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) ≤
      Δt ^ (2 - α) / (6 * α) := by
  have hsingle : ∀ m ∈ Finset.range (k - 2),
      ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) ≤
      (Δt ^ (2 - α) / 6) * (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1)) := by
    intro m hm
    have hm_lt : m < k - 2 := Finset.mem_range.mp hm
    let a : ℝ := (m : ℝ) * Δt
    let b : ℝ := ((m + 1 : ℕ) : ℝ) * Δt
    have hab : a ≤ b := by dsimp [a, b]; gcongr; omega
    have hba : b - a = Δt := by dsimp [a, b]; push_cast; ring
    have hkm1_pos : (0 : ℝ) < ((k - 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow : (k : ℝ) * Δt - b = ((k - 1 - m : ℕ) : ℝ) * Δt := by
      dsimp [b]
      rw [show k - 1 - m = k - (m + 1) by omega,
        Nat.cast_sub (by omega : m + 1 ≤ k), Nat.cast_add, Nat.cast_one]
      ring
    have hlow_pos : 0 < (k : ℝ) * Δt - b := by rw [hlow]; exact mul_pos hkm1_pos hΔt
    have hintL : IntervalIntegrable (fun t : ℝ ↦
        ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - a) * (b - t))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ Or.inl (fun h ↦ by dsimp at h; linarith [ht.2, hlow_pos])).mul
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
    have hintR : IntervalIntegrable (fun t : ℝ ↦
        ((k : ℝ) * Δt - b) ^ (-α - 1) * ((t - a) * (b - t))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
    have hmono : ∫ t in a..b, ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - a) * (b - t)) ≤
        ∫ t in a..b, ((k : ℝ) * Δt - b) ^ (-α - 1) * ((t - a) * (b - t)) := by
      refine intervalIntegral.integral_mono_on hab hintL hintR fun t ht ↦
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hlow_pos (sub_le_sub_left ht.2 _) (by linarith))
          (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
    have hpoly : ∫ t in a..b, (t - a) * (b - t) = Δt ^ 3 / 6 := by
      have hrew : ∫ t in a..b, (t - a) * (b - t) =
          ∫ t in a..b, (t - a) * (b - a - (t - a)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hrew, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u * (b - a - u)) a]
      simp only [sub_self, hba]
      have hsub_eq : ∫ u in (0 : ℝ)..Δt, u * (Δt - u) =
          ∫ u in (0 : ℝ)..Δt, (Δt * u - u ^ 2) :=
        intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hsub_eq, intervalIntegral.integral_sub
        (ContinuousOn.intervalIntegrable (by fun_prop))
        (ContinuousOn.intervalIntegrable (by fun_prop)),
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      ring
    rw [intervalIntegral.integral_const_mul, hpoly, hlow,
      Real.mul_rpow hkm1_pos.le hΔt.le] at hmono
    have hrpow_eq : Δt ^ (-α - 1) * Δt ^ 3 = Δt ^ (2 - α) := by
      calc Δt ^ (-α - 1) * Δt ^ 3 = Δt ^ (-α - 1) * Δt ^ (3 : ℝ) := by norm_cast
        _ = Δt ^ (2 - α) := by rw [← Real.rpow_add hΔt]; ring_nf
    calc ∫ t in a..b, ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - a) * (b - t))
        ≤ (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1) * Δt ^ (-α - 1)) * (Δt ^ 3 / 6) := hmono
      _ = (Δt ^ (2 - α) / 6) * ((k - 1 - m : ℕ) : ℝ) ^ (-α - 1) := by
          linear_combination (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1) / 6) * hrpow_eq
  have hsum_le : ∑ m ∈ Finset.range (k - 2),
      ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        ((k : ℝ) * Δt - t) ^ (-α - 1) *
          ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) ≤
      (Δt ^ (2 - α) / 6) *
        ∑ m ∈ Finset.range (k - 2), (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hsingle
  have hterm_le : ∀ m ∈ Finset.range (k - 2),
      (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1)) ≤
        (((k - 2 - m : ℕ) : ℝ) ^ (-α) - ((k - 1 - m : ℕ) : ℝ) ^ (-α)) / α := by
    intro m hm
    have hm_lt : m < k - 2 := Finset.mem_range.mp hm
    let p : ℝ := ((k - 2 - m : ℕ) : ℝ)
    have hp_pos : 0 < p := Nat.cast_pos.mpr (by omega)
    have hq_eq : (((k - 1 - m : ℕ) : ℝ)) = p + 1 := by
      dsimp [p]; rw [show k - 1 - m = (k - 2 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hpq : p ≤ p + 1 := by linarith
    have hnotmem : (0 : ℝ) ∉ Set.uIcc p (p + 1) := fun hmem ↦ by
      rw [Set.uIcc_of_le hpq] at hmem; linarith [hmem.1]
    have hmono_int : (p + 1) ^ (-α - 1) ≤ ∫ x in p..(p + 1), x ^ (-α - 1) := by
      have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (p + 1) ^ (-α - 1)) volume p (p + 1) :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α - 1)) volume p (p + 1) :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr hnotmem)
      simpa using intervalIntegral.integral_mono_on hpq hint1 hint2 fun x hx ↦
        Real.rpow_le_rpow_of_nonpos (hp_pos.trans_le hx.1) hx.2 (by linarith)
    have hint_eval : ∫ x in p..(p + 1), x ^ (-α - 1) = (p ^ (-α) - (p + 1) ^ (-α)) / α := by
      rw [integral_rpow (Or.inr ⟨by linarith, hnotmem⟩), show -α - 1 + 1 = -α by ring]
      have hα_ne : α ≠ 0 := hα0.ne'; field_simp [hα_ne]; ring
    rw [hq_eq]; change (p + 1) ^ (-α - 1) ≤ (p ^ (-α) - (p + 1) ^ (-α)) / α
    rwa [hint_eval] at hmono_int
  have hsum_rpow : ∑ m ∈ Finset.range (k - 2), (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1)) ≤ 1 / α := by
    calc ∑ m ∈ Finset.range (k - 2), (((k - 1 - m : ℕ) : ℝ) ^ (-α - 1))
        ≤ ∑ m ∈ Finset.range (k - 2),
            (((k - 2 - m : ℕ) : ℝ) ^ (-α) - ((k - 1 - m : ℕ) : ℝ) ^ (-α)) / α :=
          Finset.sum_le_sum hterm_le
      _ = (∑ m ∈ Finset.range (k - 2),
            (((k - 2 - m : ℕ) : ℝ) ^ (-α) - ((k - 1 - m : ℕ) : ℝ) ^ (-α))) / α :=
          (Finset.sum_div _ _ _).symm
      _ = (1 - (((k - 1 : ℕ) : ℝ) ^ (-α))) / α := by
          rw [← Finset.sum_range_reflect
            (fun m ↦ ((k - 2 - m : ℕ) : ℝ) ^ (-α) - ((k - 1 - m : ℕ) : ℝ) ^ (-α)) (k - 2)]
          have hrefl : ∑ m ∈ Finset.range (k - 2),
              (((k - 2 - (k - 2 - 1 - m) : ℕ) : ℝ) ^ (-α) -
                ((k - 1 - (k - 2 - 1 - m) : ℕ) : ℝ) ^ (-α)) =
              ∑ m ∈ Finset.range (k - 2),
                (((m + 1 : ℕ) : ℝ) ^ (-α) - (((m + 1) + 1 : ℕ) : ℝ) ^ (-α)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm_lt : m < k - 2 := Finset.mem_range.mp hm
            rw [show k - 2 - (k - 2 - 1 - m) = m + 1 by omega,
              show k - 1 - (k - 2 - 1 - m) = (m + 1) + 1 by omega]
          rw [hrefl, Finset.sum_range_sub' (fun m ↦ ((m + 1 : ℕ) : ℝ) ^ (-α)) (k - 2),
            zero_add, Nat.cast_one, Real.one_rpow, show k - 2 + 1 = k - 1 by omega]
      _ ≤ 1 / α := by
          gcongr; linarith [Real.rpow_nonneg (Nat.cast_nonneg (k - 1)) (-α)]
  calc ∑ m ∈ Finset.range (k - 2),
        ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
          ((k : ℝ) * Δt - t) ^ (-α - 1) *
            ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t))
      ≤ (Δt ^ (2 - α) / 6) * (1 / α) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hsum_rpow (by positivity))
    _ = Δt ^ (2 - α) / (6 * α) := by ring

/-- Total Peano kernel error sum bound across all $k$ grid intervals $[t_m, t_{m+1}]$:
$\frac{\alpha(1 - \alpha)}{2} \sum_{m=0}^{k-1} \int_{t_m}^{t_{m+1}}
(t_k - t)^{-\alpha - 1} (t - t_m)(t_{m+1} - t)\,\mathrm{d}t
\le \left[\frac{1 - \alpha}{12} + \frac{2^{2 - \alpha}}{2 - \alpha} - (1 + 2^{-\alpha})\right]
\Delta t^{2 - \alpha}$. -/
private lemma peano_total_sum_le {k : ℕ} (hk : 1 ≤ k) {Δt α : ℝ}
    (hΔt : 0 < Δt) (hα0 : 0 < α) (hα1 : α < 1) :
    (α * (1 - α) / 2) * ∑ m ∈ Finset.range k,
      ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) ≤
      ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) * Δt ^ (2 - α) := by
  let Q : ℕ → ℝ := fun m ↦
    ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
      ((k : ℝ) * Δt - t) ^ (-α - 1) * ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t))
  have hQ1 : Q (k - 1) = Δt ^ (2 - α) / ((1 - α) * (2 - α)) := by
    dsimp [Q]
    rw [show ((k - 1 + 1 : ℕ) : ℝ) * Δt = (k : ℝ) * Δt by rw [Nat.sub_add_cancel hk],
      show ((k - 1 : ℕ) : ℝ) * Δt = (k : ℝ) * Δt - Δt by rw [Nat.cast_sub hk, Nat.cast_one]; ring]
    exact peano_integral_j1 hΔt hα1
  have hQ1_scaled : (α * (1 - α) / 2) * Q (k - 1) = (1 / (2 - α) - 1 / 2) * Δt ^ (2 - α) := by
    rw [hQ1]
    have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have h2a : 2 - α ≠ 0 := by linarith
    field_simp [h1a, h2a]; ring
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.range_one, Finset.sum_singleton]
    rw [show (1 - 1 : ℕ) = 0 from rfl] at hQ1_scaled
    rw [hQ1_scaled]
    have hj2_nonneg : 0 ≤ (α * (1 - α) / 2) *
        ∫ t in ((1 : ℝ) * Δt - 2 * Δt)..((1 : ℝ) * Δt - Δt),
          ((1 : ℝ) * Δt - t) ^ (-α - 1) *
            ((t - ((1 : ℝ) * Δt - 2 * Δt)) * (((1 : ℝ) * Δt - Δt) - t)) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _)
          (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)))
    rw [peano_integral_j2 hΔt hα0 hα1] at hj2_nonneg
    have htail_nonneg : 0 ≤ ((1 - α) / 12) * Δt ^ (2 - α) := by positivity
    linarith
  · have hk_split1 : ∑ m ∈ Finset.range k, Q m = (∑ m ∈ Finset.range (k - 1), Q m) + Q (k - 1) := by
      rw [← Finset.sum_range_succ Q (k - 1), Nat.sub_add_cancel hk]
    have hk_split2 : ∑ m ∈ Finset.range (k - 1), Q m =
        (∑ m ∈ Finset.range (k - 2), Q m) + Q (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, ← Finset.sum_range_succ Q (k - 2)]
    have hQ2 : (α * (1 - α) / 2) * Q (k - 2) =
        (2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α)) - (1 / (2 - α) - 1 / 2)) *
          Δt ^ (2 - α) := by
      dsimp [Q]
      rw [show ((k - 2 : ℕ) : ℝ) * Δt = (k : ℝ) * Δt - 2 * Δt by
          rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring,
        show ((k - 2 + 1 : ℕ) : ℝ) * Δt = (k : ℝ) * Δt - Δt by
          rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub hk, Nat.cast_one]; ring]
      exact peano_integral_j2 hΔt hα0 hα1
    have htail : (α * (1 - α) / 2) * ∑ m ∈ Finset.range (k - 2), Q m ≤
        ((1 - α) / 12) * Δt ^ (2 - α) := by
      rcases eq_or_lt_of_le (by omega : 2 ≤ k) with hk_eq2 | hk3
      · rw [← hk_eq2, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
      · have hle := mul_le_mul_of_nonneg_left (peano_tail_sum_le hk3 hΔt hα0)
          (by positivity : 0 ≤ α * (1 - α) / 2)
        have hα_ne : α ≠ 0 := hα0.ne'
        calc (α * (1 - α) / 2) * ∑ m ∈ Finset.range (k - 2), Q m
            ≤ (α * (1 - α) / 2) * (Δt ^ (2 - α) / (6 * α)) := hle
          _ = ((1 - α) / 12) * Δt ^ (2 - α) := by field_simp [hα_ne]; ring
    rw [hk_split1, hk_split2, mul_add, mul_add, hQ1_scaled, hQ2]; linarith

/-- **Sun & Wu (2006) $L^1$ Caputo Time-Discretization Error Theorem** (Section 3.1.2,
lines 222–230, repaired form): for $N \ge 1$, $1 \le k \le N$, $T > 0$, $\Delta t = T / N$,
$0 < \alpha < 1$, and $q \in C^2([0, t_k])$ where $t_k = k\,\Delta t$,
$$\left|\frac{1}{\Gamma(1 - \alpha)} \int_0^{t_k} \frac{q'(t)}{(t_k - t)^\alpha}\,\mathrm{d}t -
\mathrm{l1CaputoDeriv}\;\alpha\;\Delta t\;(m \mapsto q(m\,\Delta t))\;k\right|
\le \frac{1}{\Gamma(2 - \alpha)}\left[\frac{1 - \alpha}{12} + \frac{2^{2 - \alpha}}{2 - \alpha} -
(1 + 2^{-\alpha})\right] M\,\Delta t^{2 - \alpha}$$
whenever $|q''(t)| \le M$ on $[0, t_k]$. -/
theorem sunWu_caputo_discretization_error {N k : ℕ} {T Δt α M : ℝ} {q : ℝ → ℝ}
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hT : 0 < T) (hΔt : Δt = T / (N : ℝ))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hq : ContDiffOn ℝ 2 q (Icc 0 (k * Δt)))
    (hM : ∀ t ∈ Icc 0 (k * Δt), |iteratedDerivWithin 2 q (Icc 0 (k * Δt)) t| ≤ M) :
    |caputoDeriv α 0 q (k * Δt) -
        l1CaputoDeriv α Δt (fun m ↦ q (m * Δt)) k| ≤
      (1 / Real.Gamma (2 - α)) *
        ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
        M * Δt ^ (2 - α) := by
  have hΔt_pos : 0 < Δt := by rw [hΔt]; exact div_pos hT (Nat.cast_pos.mpr hN)
  set t_k : ℝ := (k : ℝ) * Δt
  have ht_k_pos : 0 < t_k := mul_pos (Nat.cast_pos.mpr hk1) hΔt_pos
  set I : Set ℝ := Icc 0 t_k
  set q₁ : ℝ → ℝ := derivWithin q I
  set q₂ : ℝ → ℝ := iteratedDerivWithin 2 q I
  have hq₁_cont : ContinuousOn q₁ I :=
    hq.continuousOn_derivWithin (uniqueDiffOn_Icc ht_k_pos) (by norm_num)
  have hq_deriv : ∀ s ∈ Ioo 0 t_k, HasDerivAt q (q₁ s) s := fun s hs ↦ by
    have hnhds : I ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    dsimp only [q₁]; rw [derivWithin_of_mem_nhds hnhds]
    exact ((hq.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
  have hq₁_deriv : ∀ s ∈ Ioo 0 t_k, HasDerivAt q₁ (q₂ s) s := fun s hs ↦ by
    have hnhds : I ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hev : q₁ =ᶠ[𝓝 s] deriv q := Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
      fun u hu ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
    have hd_eq : deriv (deriv q) s = q₂ s := by
      dsimp only [q₂]
      rw [show deriv (deriv q) s = deriv (iteratedDeriv 1 q) s by rw [iteratedDeriv_one],
        ← iteratedDeriv_succ, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_k_pos)
          (hq.contDiffAt hnhds) (Ioo_subset_Icc_self hs)]
    rw [← hd_eq]
    exact (hq.contDiffAt hnhds).differentiableAt_deriv_two.hasDerivAt.congr_of_eventuallyEq hev
  have hcap_eq : caputoDeriv α 0 q t_k =
      (Real.Gamma (1 - α))⁻¹ * ∫ t in (0 : ℝ)..t_k, (t_k - t) ^ (-α) * q₁ t := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht_k_pos.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le ht_k_pos.le] at ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [Real.zero_rpow (neg_ne_zero.mpr hα0.ne')]
    · have hdeq : deriv q t = q₁ t := (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 hlt)).symm
      rw [smul_eq_mul, hdeq, show 1 - α - 1 = -α by ring]; ring
  have hint_full : IntervalIntegrable (fun t : ℝ ↦ (t_k - t) ^ (-α) * q₁ t) volume 0 t_k := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq₁_cont
    have hC_nn : 0 ≤ C := (norm_nonneg (q₁ 0)).trans (hC 0 (left_mem_Icc.mpr ht_k_pos.le))
    have hdom : IntervalIntegrable (fun t : ℝ ↦ C * (t_k - t) ^ (-α)) volume 0 t_k :=
      (intervalIntegrable_sub_rpow_Icc ht_k_pos.le le_rfl (by linarith)).const_mul C
    refine hdom.mono_fun (g := fun t : ℝ ↦ (t_k - t) ^ (-α) * q₁ t) ?_ ?_
    · rw [Set.uIoc_of_le ht_k_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ContinuousOn.mul (ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun t ht ↦
          Or.inl (sub_ne_zero.mpr ht.2.ne')) (hq₁_cont.mono Ioo_subset_Icc_self)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le ht_k_pos.le] at ht
      have htk : 0 ≤ t_k - t := sub_nonneg.mpr ht.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg htk _),
        abs_of_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg htk _)), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (Real.rpow_nonneg htk _)
  have hsplit_int : ∫ t in (0 : ℝ)..t_k, (t_k - t) ^ (-α) * q₁ t =
      ∑ m ∈ Finset.range k,
        ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), (t_k - t) ^ (-α) * q₁ t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ ↦ (m : ℝ) * Δt)
      (n := k) (f := fun t : ℝ ↦ (t_k - t) ^ (-α) * q₁ t) fun m hm ↦ by
        have hsub : Set.uIcc ((m : ℝ) * Δt) (((m + 1 : ℕ) : ℝ) * Δt) ⊆ Set.uIcc 0 t_k := by
          rw [Set.uIcc_of_le (by gcongr; omega), Set.uIcc_of_le ht_k_pos.le]
          exact Icc_subset_Icc (by positivity) (by dsimp [t_k]; gcongr; omega)
        exact hint_full.mono_set hsub
    simpa [t_k] using hadj.symm
  have hsub_piece : ∀ m ∈ Finset.range k,
      (∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt), (t_k - t) ^ (-α) * q₁ t) -
        (Δt ^ (-α) / (1 - α)) * l1CaputoWeight α (k - 1 - m) *
          (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) =
      ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        (t_k - t) ^ (-α) *
          (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
            ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt)) := by
    intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    let a : ℝ := (m : ℝ) * Δt
    let b : ℝ := ((m + 1 : ℕ) : ℝ) * Δt
    have hab : a < b := mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hΔt_pos
    have hbt : b ≤ t_k := by dsimp [b, t_k]; gcongr; omega
    have hba : b - a = Δt := by dsimp [a, b]; push_cast; ring
    have hint_m : IntervalIntegrable (fun t : ℝ ↦ (t_k - t) ^ (-α) * q₁ t) volume a b := by
      have hsub : Set.uIcc a b ⊆ Set.uIcc 0 t_k := by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le ht_k_pos.le]
        exact Icc_subset_Icc (by dsimp [a]; positivity) hbt
      exact hint_full.mono_set hsub
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ (t_k - t) ^ (-α) * ((q b - q a) / (b - a))) volume a b :=
      (intervalIntegrable_sub_rpow_Icc hab.le hbt (by linarith)).mul_const _
    have hrew : (fun t : ℝ ↦ (t_k - t) ^ (-α) * (q₁ t - (q b - q a) / (b - a))) =
        fun t : ℝ ↦ (t_k - t) ^ (-α) * q₁ t - (t_k - t) ^ (-α) * ((q b - q a) / (b - a)) :=
      funext fun t ↦ by ring
    have hw_eq : (t_k - a) ^ (1 - α) - (t_k - b) ^ (1 - α) =
        Δt ^ (1 - α) * l1CaputoWeight α (k - 1 - m) := by
      have ha_eq : t_k - a = (((k - 1 - m : ℕ) : ℝ) + 1) * Δt := by
        dsimp [a, t_k]
        rw [Nat.cast_sub (by omega : m ≤ k - 1), Nat.cast_sub hk1, Nat.cast_one]; ring
      have hb_eq : t_k - b = ((k - 1 - m : ℕ) : ℝ) * Δt := by
        dsimp [b, t_k]
        rw [show k - 1 - m = k - (m + 1) by omega,
          Nat.cast_sub (by omega : m + 1 ≤ k), Nat.cast_add, Nat.cast_one]; ring
      rw [ha_eq, hb_eq, Real.mul_rpow (by positivity) hΔt_pos.le,
        Real.mul_rpow (Nat.cast_nonneg _) hΔt_pos.le, l1CaputoWeight_def]; ring
    have hrpow : Δt ^ (1 - α) = Δt ^ (-α) * Δt := by
      calc Δt ^ (1 - α) = Δt ^ (-α + 1) := by ring_nf
        _ = Δt ^ (-α) * Δt ^ (1 : ℝ) := Real.rpow_add hΔt_pos (-α) 1
        _ = Δt ^ (-α) * Δt := by rw [Real.rpow_one]
    have hΔt_ne : Δt ≠ 0 := hΔt_pos.ne'
    have h1a_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    change (∫ t in a..b, (t_k - t) ^ (-α) * q₁ t) -
        (Δt ^ (-α) / (1 - α)) * l1CaputoWeight α (k - 1 - m) * (q b - q a) =
      ∫ t in a..b, (t_k - t) ^ (-α) * (q₁ t - (q b - q a) / (b - a))
    rw [hrew, intervalIntegral.integral_sub hint_m hint_c, intervalIntegral.integral_mul_const,
      integral_sub_rpow_neg a b t_k hα1, hba, hw_eq, hrpow]
    field_simp [hΔt_ne, h1a_ne]
  have hdisc_eq : l1CaputoDeriv α Δt (fun m ↦ q ((m : ℝ) * Δt)) k =
      (Real.Gamma (1 - α))⁻¹ *
        ∑ m ∈ Finset.range k,
          (Δt ^ (-α) / (1 - α)) * l1CaputoWeight α (k - 1 - m) *
            (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) := by
    rw [l1CaputoDeriv_def, ← Finset.sum_range_reflect
      (fun m ↦ l1CaputoWeight α m * (q (((k - m : ℕ) : ℝ) * Δt) -
        q (((k - 1 - m : ℕ) : ℝ) * Δt))) k]
    have hrefl : ∑ m ∈ Finset.range k,
        l1CaputoWeight α (k - 1 - m) *
          (q (((k - (k - 1 - m) : ℕ) : ℝ) * Δt) - q (((k - 1 - (k - 1 - m) : ℕ) : ℝ) * Δt)) =
        ∑ m ∈ Finset.range k,
          l1CaputoWeight α (k - 1 - m) * (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < k := Finset.mem_range.mp hm
      rw [show k - (k - 1 - m) = m + 1 by omega, show k - 1 - (k - 1 - m) = m by omega]
    have hrhs : ∑ m ∈ Finset.range k,
        (Δt ^ (-α) / (1 - α)) * l1CaputoWeight α (k - 1 - m) *
          (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) =
        (Δt ^ (-α) / (1 - α)) * ∑ m ∈ Finset.range k,
          l1CaputoWeight α (k - 1 - m) * (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hrefl, hrhs, show 2 - α = (1 - α) + 1 by ring,
      Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
    set S : ℝ := ∑ m ∈ Finset.range k,
      l1CaputoWeight α (k - 1 - m) * (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt))
    have h1a_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    have hG_ne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    field_simp [h1a_ne, hG_ne]
  have hdiff_eq : caputoDeriv α 0 q t_k - l1CaputoDeriv α Δt (fun m ↦ q ((m : ℝ) * Δt)) k =
      (Real.Gamma (1 - α))⁻¹ *
        ∑ m ∈ Finset.range k,
          ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
            (t_k - t) ^ (-α) *
              (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
                ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt)) := by
    rw [hcap_eq, hsplit_int, hdisc_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl hsub_piece)
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hpiece_bound : ∀ m ∈ Finset.range k,
      |∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
        (t_k - t) ^ (-α) *
          (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
            ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt))| ≤
      (α * M / 2) *
        ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
          (t_k - t) ^ (-α - 1) *
            ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) := by
    intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    let a : ℝ := (m : ℝ) * Δt
    let b : ℝ := ((m + 1 : ℕ) : ℝ) * Δt
    have hab : a < b := mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hΔt_pos
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hbt : b ≤ t_k := by dsimp [b, t_k]; gcongr; omega
    have hsubI : Icc a b ⊆ I := Icc_subset_Icc ha0 hbt
    have hsubIoo : Ioo a b ⊆ Ioo 0 t_k := fun s hs ↦ ⟨ha0.trans_lt hs.1, hs.2.trans_le hbt⟩
    exact abs_subinterval_l1_error_le hab hbt hα0 hα1 (hq.continuousOn.mono hsubI)
      (hq₁_cont.mono hsubI) (fun s hs ↦ hq_deriv s (hsubIoo hs))
      (fun s hs ↦ hq₁_deriv s (hsubIoo hs)) (fun s hs ↦ hM s (hsubI (Ioo_subset_Icc_self hs)))
  have hM_nn : 0 ≤ M := (abs_nonneg (q₂ 0)).trans (hM 0 (left_mem_Icc.mpr ht_k_pos.le))
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hG_pos)]
  have hsum_abs :
      |∑ m ∈ Finset.range k,
        ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
          (t_k - t) ^ (-α) *
            (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
              ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt))| ≤
      (α * M / 2) * ∑ m ∈ Finset.range k,
        ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
          (t_k - t) ^ (-α - 1) *
            ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) := by
    calc _ ≤ ∑ m ∈ Finset.range k,
          |∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
            (t_k - t) ^ (-α) *
              (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
                ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range k,
          (α * M / 2) *
            ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
              (t_k - t) ^ (-α - 1) *
                ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)) :=
          Finset.sum_le_sum hpiece_bound
      _ = _ := (Finset.mul_sum _ _ _).symm
  have htot := mul_le_mul_of_nonneg_left (peano_total_sum_le hk1 hΔt_pos hα0 hα1) hM_nn
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne')]
  have hG_ne : Real.Gamma (1 - α) ≠ 0 := hG_pos.ne'
  have h1a_ne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  calc (Real.Gamma (1 - α))⁻¹ *
        |∑ m ∈ Finset.range k,
          ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
            (t_k - t) ^ (-α) *
              (q₁ t - (q (((m + 1 : ℕ) : ℝ) * Δt) - q ((m : ℝ) * Δt)) /
                ((((m + 1 : ℕ) : ℝ) * Δt) - (m : ℝ) * Δt))|
      ≤ (Real.Gamma (1 - α))⁻¹ *
          ((α * M / 2) * ∑ m ∈ Finset.range k,
            ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
              (t_k - t) ^ (-α - 1) *
                ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t))) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hG_pos.le)
    _ = ((1 - α) * Real.Gamma (1 - α))⁻¹ *
          (M * ((α * (1 - α) / 2) * ∑ m ∈ Finset.range k,
            ∫ t in ((m : ℝ) * Δt)..(((m + 1 : ℕ) : ℝ) * Δt),
              (t_k - t) ^ (-α - 1) *
                ((t - (m : ℝ) * Δt) * (((m + 1 : ℕ) : ℝ) * Δt - t)))) := by
          dsimp [t_k]; field_simp [hG_ne, h1a_ne]
    _ ≤ ((1 - α) * Real.Gamma (1 - α))⁻¹ *
          (M * (((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
            Δt ^ (2 - α))) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (1 / Real.Gamma (2 - α)) *
          ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
          M * Δt ^ (2 - α) := by rw [hG2]; ring

/-- Algebraic bracket version of `sunWu_caputo_discretization_error`, matching the explicit
summation-by-parts bracket of Eq. (8) (lines 225–228). -/
theorem sunWu_caputo_discretization_error_bracket {N k : ℕ} {T Δt α M : ℝ} {q : ℝ → ℝ}
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hT : 0 < T) (hΔt : Δt = T / (N : ℝ))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hq : ContDiffOn ℝ 2 q (Icc 0 (k * Δt)))
    (hM : ∀ t ∈ Icc 0 (k * Δt), |iteratedDerivWithin 2 q (Icc 0 (k * Δt)) t| ≤ M) :
    |caputoDeriv α 0 q (k * Δt) -
        (Δt ^ (-α) / Real.Gamma (2 - α)) * l1CaputoBracket α (fun m ↦ q (m * Δt)) k| ≤
      (1 / Real.Gamma (2 - α)) *
        ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
        M * Δt ^ (2 - α) := by
  rw [← l1CaputoDeriv_eq_bracket hk1]
  exact sunWu_caputo_discretization_error hN hk1 hT hΔt hα0 hα1 hq hM

/-- Globally smooth $C^2(\mathbb{R})$ specialization of `sunWu_caputo_discretization_error`. -/
theorem sunWu_caputo_discretization_error_of_contDiff {N k : ℕ} {T Δt α M : ℝ} {q : ℝ → ℝ}
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hT : 0 < T) (hΔt : Δt = T / (N : ℝ))
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ContDiff ℝ 2 q)
    (hM : ∀ t ∈ Icc 0 (k * Δt), |deriv (deriv q) t| ≤ M) :
    |caputoDeriv α 0 q (k * Δt) -
        l1CaputoDeriv α Δt (fun m ↦ q (m * Δt)) k| ≤
      (1 / Real.Gamma (2 - α)) *
        ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
        M * Δt ^ (2 - α) := by
  have hΔt_pos : 0 < Δt := by rw [hΔt]; exact div_pos hT (Nat.cast_pos.mpr hN)
  have htk_pos : (0 : ℝ) < (k : ℝ) * Δt := mul_pos (Nat.cast_pos.mpr hk1) hΔt_pos
  refine sunWu_caputo_discretization_error hN hk1 hT hΔt hα0 hα1 hq.contDiffOn
    fun t ht ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc htk_pos) hq.contDiffAt ht,
    iteratedDeriv_succ, iteratedDeriv_one]
  exact hM t ht

/-- **Counterexample to the literal integrand in Eq. (8) (lines 225–228)**:
in the compiled source, the integral denominator is written $(t - t_k)^\alpha$ rather than
$(t_k - t)^\alpha$. For every $t \in (0, t_k)$, $t - t_k < 0$, so $(t - t_k)^{1/2}$ has no
real square root ($\neg \exists y : \mathbb{R},\; y^2 = t - t_k$). Moreover, under real-valued
`Real.rpow` totalization at $\alpha = 1/2$, $T = 1$, $N = 1$, $k = 1$, and $q(t) = t$
(where $q'' = 0$ and the right-hand side is $0$), the literal left-hand side evaluates to
$(\Gamma(3/2))^{-1} > 0$, refuting the literal inequality. -/
theorem sunWu_literal_integrand_counterexample :
    (∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∃ y : ℝ, y ^ 2 = t - 1) ∧
      let α : ℝ := 1 / 2
      let Δt : ℝ := 1
      let q : ℝ → ℝ := fun t ↦ t
      |(1 / Real.Gamma (1 - α)) * (∫ t in Ioo 0 (1 * Δt), deriv q t / (t - 1 * Δt) ^ α) -
          l1CaputoDeriv α Δt (fun m ↦ q (m * Δt)) 1| =
        (Real.Gamma (3 / 2))⁻¹ ∧
      (1 / Real.Gamma (2 - α)) *
          ((1 - α) / 12 + 2 ^ (2 - α) / (2 - α) - (1 + (2 : ℝ) ^ (-α))) *
          0 * Δt ^ (2 - α) <
        |(1 / Real.Gamma (1 - α)) * (∫ t in Ioo 0 (1 * Δt), deriv q t / (t - 1 * Δt) ^ α) -
          l1CaputoDeriv α Δt (fun m ↦ q (m * Δt)) 1| := by
  refine ⟨fun t ht ⟨y, hy⟩ ↦ ?_, ?_⟩
  · have h1 : t - 1 < 0 := sub_neg.mpr ht.2
    linarith [sq_nonneg y]
  · intro α Δt q
    have hzero : ∫ t in Ioo (0 : ℝ) (1 * Δt), deriv q t / (t - 1 * Δt) ^ α = 0 := by
      have hcongr : EqOn (fun t : ℝ ↦ deriv q t / (t - 1 * Δt) ^ α)
          (fun _ ↦ 0) (Ioo (0 : ℝ) (1 * Δt)) := by
        intro t ht
        dsimp only [α, Δt, q] at ht ⊢
        have hneg : t - 1 * 1 < 0 := by linarith [ht.2]
        rw [deriv_id'', Real.rpow_def_of_neg hneg, show (1 / 2 : ℝ) * π = π / 2 by ring,
          Real.cos_pi_div_two, mul_zero, div_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
    rw [hzero]
    dsimp only [α, Δt, q]
    have hdisc : l1CaputoDeriv (1 / 2 : ℝ) 1 (fun m : ℕ ↦ (m : ℝ) * 1) 1 =
        (Real.Gamma (3 / 2))⁻¹ := by
      rw [l1CaputoDeriv_def, Finset.range_one, Finset.sum_singleton,
        l1CaputoWeight_zero (by norm_num)]
      norm_num
    rw [hdisc, mul_zero, zero_sub, abs_neg]
    have hpos : 0 < (Real.Gamma (3 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
    exact ⟨abs_of_pos hpos, by simpa [abs_of_pos hpos] using hpos⟩

end SunWuTheorem

/-! ### Fractional Time-Stepping Nonlinear Least-Squares Cost Functional -/

section FractionalCostFunctional

/-- Nonlinear least-squares cost functional (Eqs. 10–11, repaired spatial index $S_i$):
$\mathrm{Cost}(S, \hat{U}) = \frac{1}{2 N r} \sum_{i=1}^r \sum_{n=0}^{N-1}
\bigl[\mathrm{l1CaputoDeriv}\;\alpha\;\Delta t\;(k \mapsto \hat{U}(S_i, k\,\Delta t))\;(n + 1) -
H(\hat{U}, S_i, n + 1)\bigr]^2$. -/
noncomputable def fractionalTimeCost (N r : ℕ) (α Δt : ℝ)
    (S : Fin r → ℝ) (Uhat : ℝ → ℝ → ℝ) (H : (ℝ → ℝ → ℝ) → ℝ → ℕ → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ) * (r : ℝ))) *
    ∑ i : Fin r, ∑ n ∈ Finset.range N,
      (l1CaputoDeriv α Δt (fun k ↦ Uhat (S i) ((k : ℝ) * Δt)) (n + 1) -
        H Uhat (S i) (n + 1)) ^ 2

/-- Definitional unfolding of `fractionalTimeCost`. -/
theorem fractionalTimeCost_def (N r : ℕ) (α Δt : ℝ)
    (S : Fin r → ℝ) (Uhat : ℝ → ℝ → ℝ) (H : (ℝ → ℝ → ℝ) → ℝ → ℕ → ℝ) :
    fractionalTimeCost N r α Δt S Uhat H =
      (1 / (2 * (N : ℝ) * (r : ℝ))) *
        ∑ i : Fin r, ∑ n ∈ Finset.range N,
          (l1CaputoDeriv α Δt (fun k ↦ Uhat (S i) ((k : ℝ) * Δt)) (n + 1) -
            H Uhat (S i) (n + 1)) ^ 2 := rfl

/-- Nonnegativity of `fractionalTimeCost`. -/
theorem fractionalTimeCost_nonneg (N r : ℕ) (α Δt : ℝ)
    (S : Fin r → ℝ) (Uhat : ℝ → ℝ → ℝ) (H : (ℝ → ℝ → ℝ) → ℝ → ℕ → ℝ) :
    0 ≤ fractionalTimeCost N r α Δt S Uhat H :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On nonempty spatial and temporal grids ($N \ge 1, r \ge 1$), `fractionalTimeCost` vanishes
if and only if the discretized $L^1$ Caputo residual vanishes at every collocation point $S_i$ and
every time step $n + 1$. -/
theorem fractionalTimeCost_eq_zero_iff {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (α Δt : ℝ)
    (S : Fin r → ℝ) (Uhat : ℝ → ℝ → ℝ) (H : (ℝ → ℝ → ℝ) → ℝ → ℕ → ℝ) :
    fractionalTimeCost N r α Δt S Uhat H = 0 ↔
      ∀ (i : Fin r) (n : ℕ), n < N →
        l1CaputoDeriv α Δt (fun k ↦ Uhat (S i) ((k : ℝ) * Δt)) (n + 1) =
          H Uhat (S i) (n + 1) := by
  rw [fractionalTimeCost_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hpref_ne : (1 / (2 * (N : ℝ) * (r : ℝ))) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpref_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.mem_range, sq_eq_zero_iff,
    sub_eq_zero]

/-- **Counterexample to the literal spatial node $S_m$ in Eqs. (10) and (11) (lines 243, 247)**:
Eqs. (10) and (11) evaluate the subtracted term at spatial node $S_m$ rather than $S_i$.
On $\hat{U}(x, t) = x (t + 1)$ over $N = 2$ steps ($\Delta t = 1, \alpha = 1/2$) and $r = 2$
distinct spatial points $S = ![1, 2]$ with exact discrete operator $H$, `fractionalTimeCost`
vanishes whereas the literal cost functional using $S_m$ is strictly positive. -/
theorem fractionalTimeCost_literal_eq_243_counterexample :
    let S : Fin 2 → ℝ := ![1, 2]
    let Uhat : ℝ → ℝ → ℝ := fun x t ↦ x * (t + 1)
    let H : (ℝ → ℝ → ℝ) → ℝ → ℕ → ℝ :=
      fun u x k ↦ l1CaputoDeriv (1 / 2) 1 (fun m ↦ u x (m : ℝ)) k
    let literalCost : ℝ :=
      (1 / (2 * (2 : ℝ) * (2 : ℝ))) *
        ∑ i : Fin 2, ∑ n ∈ Finset.range 2,
          ((1 / Real.Gamma (2 - (1 / 2 : ℝ))) *
            ∑ m ∈ Finset.range (n + 1),
              ((Uhat (S i) (((n + 1 - m : ℕ) : ℝ) * 1) -
                Uhat (S (Fin.ofNat 2 m)) (((n - m : ℕ) : ℝ) * 1)) /
                (1 : ℝ) ^ (1 / 2 : ℝ)) * l1CaputoWeight (1 / 2) m -
            H Uhat (S i) (n + 1)) ^ 2
    fractionalTimeCost 2 2 (1 / 2) 1 S Uhat H = 0 ∧ 0 < literalCost := by
  intro S Uhat H literalCost
  refine ⟨(fractionalTimeCost_eq_zero_iff (by norm_num) (by norm_num) (1 / 2) 1 S Uhat H).mpr
    fun _ _ _ ↦ by dsimp only [H]; simp only [mul_one], ?_⟩
  let term : Fin 2 → ℕ → ℝ := fun i n ↦
    ((1 / Real.Gamma (2 - (1 / 2 : ℝ))) *
      ∑ m ∈ Finset.range (n + 1),
        ((Uhat (S i) (((n + 1 - m : ℕ) : ℝ) * 1) -
          Uhat (S (Fin.ofNat 2 m)) (((n - m : ℕ) : ℝ) * 1)) /
          (1 : ℝ) ^ (1 / 2 : ℝ)) * l1CaputoWeight (1 / 2) m -
      H Uhat (S i) (n + 1)) ^ 2
  have hterm01 : 0 < term 0 1 := by
    have hdiff : ((1 / Real.Gamma (2 - (1 / 2 : ℝ))) *
        ∑ m ∈ Finset.range (1 + 1),
          ((Uhat (S 0) (((1 + 1 - m : ℕ) : ℝ) * 1) -
            Uhat (S (Fin.ofNat 2 m)) (((1 - m : ℕ) : ℝ) * 1)) /
            (1 : ℝ) ^ (1 / 2 : ℝ)) * l1CaputoWeight (1 / 2) m -
        H Uhat (S 0) (1 + 1)) =
        -(l1CaputoWeight (1 / 2) 1 / Real.Gamma (3 / 2)) := by
      dsimp only [S, Uhat, H]
      rw [l1CaputoDeriv_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      have hf0 : (Fin.ofNat 2 0 : Fin 2) = 0 := rfl
      have hf1 : (Fin.ofNat 2 1 : Fin 2) = 1 := rfl
      rw [hf0, hf1]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
        Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, zero_add, Nat.cast_one, mul_one,
        Real.one_rpow, div_one, show (2 - (1 / 2 : ℝ)) = 3 / 2 by norm_num, one_mul]
      ring
    dsimp only [term]
    rw [hdiff, neg_sq]
    have hw1 : 0 < l1CaputoWeight (1 / 2) 1 := l1CaputoWeight_pos (by norm_num) 1
    have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hinner : term 0 1 ≤ ∑ n ∈ Finset.range 2, term 0 n :=
    Finset.single_le_sum (f := term 0) (fun n _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by norm_num))
  have houter : ∑ n ∈ Finset.range 2, term 0 n ≤ ∑ i : Fin 2, ∑ n ∈ Finset.range 2, term i n :=
    Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ n ∈ Finset.range 2, term i n)
      (fun i _ ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  change 0 < (1 / (2 * (2 : ℝ) * (2 : ℝ))) * ∑ i : Fin 2, ∑ n ∈ Finset.range 2, term i n
  exact mul_pos (by positivity) (lt_of_lt_of_le hterm01 (hinner.trans houter))

end FractionalCostFunctional

end Papers.arxiv_2105_11240
