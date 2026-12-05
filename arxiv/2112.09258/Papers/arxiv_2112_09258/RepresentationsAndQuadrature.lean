module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.CaputoRepresentations
public import Papers.arxiv_2112_09258.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# Desingularized Representations, Quadrature Approximations, and Taylor Series

Formalizes the analytical representations and trapezoidal quadrature schemes for left-sided
Caputo fractional derivatives $D^\alpha f(t)$ from Sections 2, 3, and 4.3 of Pavel B. Dubovski and
Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional Differential Equations*
(`arXiv:2112.09258v1`):

- **Method of substitution**: the substitution exponent parameter
  $b = (\alpha - n + 1) / (n - \alpha)$, the desingularized power-substitution integral
  representation under $u = (t - x)^{n - \alpha}$, uniform spatial grid nodes $x_k = k t / m$
  and transformed nodes $u_k = (t - x_k)^{n - \alpha}$, the substitution trapezoidal quadrature
  approximation, exactness for constant $f^{(n)}$, the explicit $O(m^{-1})$ Lipschitz error
  bound, and convergence as $m \to \infty$ for continuous $f^{(n)}$ on $[0, t]$;
- **Method of integration by parts**: the integration-by-parts decomposition separating the
  initial derivative boundary term $f^{(n)}(0) t^{n - \alpha} / \Gamma(n + 1 - \alpha)$ from the
  nonsingular integral $\int_0^t (t - x)^{n - \alpha} f^{(n + 1)}(x)\,\mathrm{d}x$, the
  composite trapezoidal quadrature approximation (retaining the boundary term and exhibiting the
  exact counterexample for $f = \mathrm{id}$, $\alpha = 1/2$, $t = 1$ when the boundary term is
  omitted), and convergence as $m \to \infty$ for continuous $f^{(n + 1)}$ on $[0, t]$;
- **Fractional Taylor series**: the term-by-term analytic power-series expansion of
  $D^\alpha f(x)$ on $[0, R)$ for functions admitting a power series centered at $0$.

## Main declarations

- `Papers.arxiv_2112_09258.substExponentParam`: substitution exponent parameter
  $b = (\alpha - n + 1) / (n - \alpha)$ with positivity and algebraic identities.
- `Papers.arxiv_2112_09258.caputoDerivPaper_eq_noSingForm`,
  `Papers.arxiv_2112_09258.caputoDerivPaper_eq_noSingForm_gamma_add_one`: desingularized
  power-substitution integral representations of `caputoDerivPaper`.
- `Papers.arxiv_2112_09258.uniformGridNode`, `Papers.arxiv_2112_09258.substGridNode`:
  uniform spatial grid nodes $x_k = k t / m$ and transformed nodes $u_k = (t - x_k)^{n - \alpha}$.
- `Papers.arxiv_2112_09258.substCaputoApprox`,
  `Papers.arxiv_2112_09258.substCaputoApprox_eq_caputoDerivPaper_of_const_iteratedDeriv`,
  `Papers.arxiv_2112_09258.abs_substCaputoApprox_sub_le_of_lipschitz`,
  `Papers.arxiv_2112_09258.tendsto_substCaputoApprox`: substitution trapezoidal quadrature,
  constant-derivative exactness, Lipschitz error bound, and convergence.
- `Papers.arxiv_2112_09258.caputoDerivPaper_eq_ibp`,
  `Papers.arxiv_2112_09258.ibpIntegralTrapApprox`,
  `Papers.arxiv_2112_09258.ibpCaputoApprox`,
  `Papers.arxiv_2112_09258.ibpCaputoApprox_eq_zero_boundary`,
  `Papers.arxiv_2112_09258.ibpCaputoApprox_missing_boundary_counterexample`,
  `Papers.arxiv_2112_09258.tendsto_ibpCaputoApprox`: integration-by-parts representation,
  trapezoidal quadrature with boundary term, omitted-boundary counterexample, and convergence.
- `Papers.arxiv_2112_09258.caputoDerivPaper_eq_tsum`: fractional Taylor series expansion of
  `caputoDerivPaper` on $[0, R)$.

## Source correspondence

* `Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`):
  - Section 2 (`\label{SectSubst}`, eqs. (3)–(6), lines 109–155):
    `substExponentParam`, `substExponentParam_pos`, `substExponentParam_add_one`,
    `substExponentParam_div_add_one`, `one_div_substExponentParam_add_one`,
    `caputoDerivPaper_eq_noSingForm`, `caputoDerivPaper_eq_noSingForm_gamma_add_one`,
    `uniformGridNode`, `substGridNode`, `substGridNode_strictAnti`, `sum_substGridNode_sub`,
    `substCaputoApprox`, `substCaputoApprox_eq_caputoDerivPaper_of_const_iteratedDeriv`,
    `abs_substCaputoApprox_sub_le_of_lipschitz`, `tendsto_substCaputoApprox`.
  - Section 3 (`\label{SectByParts}`, eqs. (7)–(9), lines 159–181):
    `caputoDerivPaper_eq_ibp`, `ibpIntegralTrapApprox`, `ibpCaputoApprox`,
    `ibpCaputoApprox_eq_zero_boundary`, `ibpCaputoApprox_missing_boundary_counterexample`,
    `tendsto_ibpCaputoApprox`.
  - Section 4.3 (`\label{FDasRowFinal}`, eq. (11), lines 225–233):
    `caputoDerivPaper_eq_tsum`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_09258

/-! ### Private Quadrature and Partition Helpers -/

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ← Order.succ_eq_add_one,
    Finset.Ico_succ_right_eq_Icc]

private lemma sum_intervalIntegral_eq {g : ℝ → ℝ} {z : ℕ → ℝ} {m : ℕ}
    (hz : ∀ i j : ℕ, i ≤ j → j ≤ m → z i ≤ z j)
    (hg : IntervalIntegrable g volume (z 0) (z m)) :
    ∑ k ∈ Finset.Icc 1 m, ∫ u in z (k - 1)..z k, g u = ∫ u in z 0..z m, g u := by
  have hint_sub : ∀ a b : ℕ, a ≤ b → b ≤ m → IntervalIntegrable g volume (z a) (z b) := by
    intro a b hab hbm
    refine hg.mono_set ?_
    rw [uIcc_of_le (hz a b hab hbm), uIcc_of_le (hz 0 m (Nat.zero_le m) le_rfl)]
    exact Icc_subset_Icc (hz 0 a (Nat.zero_le a) (hab.trans hbm)) (hz b m hbm le_rfl)
  have hrec : ∀ r : ℕ, r ≤ m →
      ∑ k ∈ Finset.Icc 1 r, ∫ u in z (k - 1)..z k, g u = ∫ u in z 0..z r, g u := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hrm
      rw [sum_Icc_one_succ, ih (Nat.le_of_succ_le hrm), Nat.add_sub_cancel]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 r (Nat.zero_le r) (Nat.le_of_succ_le hrm))
        (hint_sub r (r + 1) (Nat.le_succ r) hrm)
  exact hrec m le_rfl

private lemma abs_const_mul_sub_integral_le {g : ℝ → ℝ} {a b c M : ℝ}
    (hab : a ≤ b) (_hM : 0 ≤ M) (hg : IntervalIntegrable g volume a b)
    (hbound : ∀ u ∈ Icc a b, |c - g u| ≤ M) :
    |c * (b - a) - ∫ u in a..b, g u| ≤ M * (b - a) := by
  have hconst : c * (b - a) = ∫ _ in a..b, c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsub : (∫ _ in a..b, c) - ∫ u in a..b, g u = ∫ u in a..b, (c - g u) :=
    (intervalIntegral.integral_sub intervalIntegrable_const hg).symm
  have habs_int : IntervalIntegrable (fun u ↦ |c - g u|) volume a b :=
    (IntervalIntegrable.sub intervalIntegrable_const hg).abs
  have hconst_M : (∫ _ in a..b, M) = M * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hconst, hsub]
  calc |∫ u in a..b, (c - g u)|
      ≤ ∫ u in a..b, |c - g u| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab habs_int intervalIntegrable_const hbound
    _ = M * (b - a) := hconst_M

private lemma sum_Icc_pair_eq {ψ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (ψ (k - 1) + ψ k) =
      ψ 0 + 2 * (∑ j ∈ Finset.Icc 1 (m - 1), ψ j) + ψ m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_one_succ, ih (by omega : 1 ≤ r + 1), Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Nat.add_sub_cancel, sum_Icc_one_succ]
    ring

private lemma abs_midpoint_sub_le {a b y ε₁ ε₂ : ℝ} (ha : |a - y| ≤ ε₁) (hb : |b - y| ≤ ε₂) :
    |(a + b) / 2 - y| ≤ (ε₁ + ε₂) / 2 := by
  have hmid : (a + b) / 2 - y = ((a - y) + (b - y)) / 2 := by ring
  rw [hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs := abs_add_le (a - y) (b - y)
  linarith

private lemma exists_nat_div_lt {t δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → t / (m : ℝ) < δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hm)
  rw [div_lt_iff₀ hm_pos]
  have hN_lt : t / δ < (m : ℝ) := hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hm))
  rw [div_lt_iff₀ hδ] at hN_lt
  linarith

/-! ### Section 2: Method of Substitution -/

/-- Substitution exponent parameter $b = (\alpha - n + 1) / (n - \alpha)$ transforming the
singular Caputo kernel $(t - x)^{-(\alpha - n + 1)}$ via $u = (t - x)^{1 / (b + 1)}$. -/
noncomputable def substExponentParam (n : ℕ) (α : ℝ) : ℝ :=
  (α - (n : ℝ) + 1) / ((n : ℝ) - α)

/-- Definitional unfolding of `Papers.arxiv_2112_09258.substExponentParam`. -/
lemma substExponentParam_def (n : ℕ) (α : ℝ) :
    substExponentParam n α = (α - (n : ℝ) + 1) / ((n : ℝ) - α) := rfl

/-- On the open band $n - 1 < \alpha < n$, the substitution exponent parameter
`substExponentParam n α` is strictly positive. -/
theorem substExponentParam_pos {n : ℕ} {α : ℝ}
    (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ)) :
    0 < substExponentParam n α := by
  rw [substExponentParam_def]
  exact div_pos (by linarith) (by linarith)

/-- For $\alpha < n$, $b + 1 = (n - \alpha)^{-1}$ where
$b = \mathrm{substExponentParam}\ n\ \alpha$. -/
theorem substExponentParam_add_one {n : ℕ} {α : ℝ} (hhi : α < (n : ℝ)) :
    substExponentParam n α + 1 = ((n : ℝ) - α)⁻¹ := by
  rw [substExponentParam_def]
  have hne : (n : ℝ) - α ≠ 0 := sub_ne_zero.mpr hhi.ne'
  field_simp [hne]
  ring

/-- For $\alpha < n$, $b / (b + 1) = \alpha - n + 1$ where
$b = \mathrm{substExponentParam}\ n\ \alpha$. -/
theorem substExponentParam_div_add_one {n : ℕ} {α : ℝ} (hhi : α < (n : ℝ)) :
    substExponentParam n α / (substExponentParam n α + 1) = α - (n : ℝ) + 1 := by
  rw [substExponentParam_add_one hhi, substExponentParam_def]
  have hne : (n : ℝ) - α ≠ 0 := sub_ne_zero.mpr hhi.ne'
  field_simp [hne]

/-- For $\alpha < n$, $1 / (b + 1) = n - \alpha$ where
$b = \mathrm{substExponentParam}\ n\ \alpha$. -/
theorem one_div_substExponentParam_add_one {n : ℕ} {α : ℝ} (hhi : α < (n : ℝ)) :
    1 / (substExponentParam n α + 1) = (n : ℝ) - α := by
  rw [substExponentParam_add_one hhi, one_div, inv_inv]

/-- **Desingularized power-substitution representation of `caputoDerivPaper`**
($\Gamma(n + 1 - \alpha)$ form): for $n \ge 1$, $n - 1 \le \alpha < n$, $t \ge 0$, and $f^{(n)}$
continuous on $[0, t]$,
$$D^\alpha f(t) = \frac{1}{\Gamma(n + 1 - \alpha)} \int_0^{t^{n - \alpha}}
  f^{(n)}\bigl(t - u^{(n - \alpha)^{-1}}\bigr)\,\mathrm{d}u.$$ -/
theorem caputoDerivPaper_eq_noSingForm_gamma_add_one {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    caputoDerivPaper α f t =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        ∫ u in (0 : ℝ)..(t ^ ((n : ℝ) - α)),
          iteratedDeriv n f (t - u ^ (((n : ℝ) - α)⁻¹)) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder hn hlo hhi,
    caputoDerivOrder_eq_power_subst ht hhi hf, sub_zero]

/-- **Desingularized power-substitution representation of `caputoDerivPaper`** (factored
$\Gamma(n - \alpha)^{-1}(n - \alpha)^{-1}$ form): for $n \ge 1$, $n - 1 \le \alpha < n$,
$t \ge 0$, and $f^{(n)}$ continuous on $[0, t]$,
$$D^\alpha f(t) = \frac{1}{\Gamma(n - \alpha)} \cdot \frac{1}{n - \alpha}
  \int_0^{t^{n - \alpha}} f^{(n)}\bigl(t - u^{(n - \alpha)^{-1}}\bigr)\,\mathrm{d}u.$$ -/
theorem caputoDerivPaper_eq_noSingForm {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    caputoDerivPaper α f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ * ((n : ℝ) - α)⁻¹ *
        ∫ u in (0 : ℝ)..(t ^ ((n : ℝ) - α)),
          iteratedDeriv n f (t - u ^ (((n : ℝ) - α)⁻¹)) := by
  have hμ : 0 < (n : ℝ) - α := sub_pos.mpr hhi
  rw [caputoDerivPaper_eq_noSingForm_gamma_add_one hn hlo hhi ht hf,
    show (n : ℝ) + 1 - α = ((n : ℝ) - α) + 1 by ring, Real.Gamma_add_one hμ.ne',
    mul_inv, mul_comm ((n : ℝ) - α)⁻¹]

/-! ### Uniform Spatial Grid and Transformed Substitution Nodes -/

/-- Uniform spatial grid node $x_k = k (t / m)$ partitioning $[0, t]$ into $m$ equal subintervals
of step $h = t / m$. -/
noncomputable def uniformGridNode (t : ℝ) (m k : ℕ) : ℝ :=
  (k : ℝ) * (t / (m : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.uniformGridNode`. -/
lemma uniformGridNode_def (t : ℝ) (m k : ℕ) :
    uniformGridNode t m k = (k : ℝ) * (t / (m : ℝ)) := rfl

/-- The initial uniform grid node $x_0$ is $0$. -/
@[simp] theorem uniformGridNode_zero (t : ℝ) (m : ℕ) :
    uniformGridNode t m 0 = 0 := by
  simp [uniformGridNode_def]

/-- For $m \ne 0$, the terminal uniform grid node $x_m$ equals $t$. -/
theorem uniformGridNode_self {t : ℝ} {m : ℕ} (hm : m ≠ 0) :
    uniformGridNode t m m = t := by
  rw [uniformGridNode_def]
  exact mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hm)

/-- For $t \ge 0$ and $k \le m$, the uniform grid node $x_k$ lies in $[0, t]$. -/
theorem uniformGridNode_mem_Icc {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (hkm : k ≤ m) :
    uniformGridNode t m k ∈ Icc 0 t := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    simp [ht]
  · rw [uniformGridNode_def]
    refine ⟨by positivity, ?_⟩
    calc (k : ℝ) * (t / (m : ℝ))
        ≤ (m : ℝ) * (t / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) (div_nonneg ht (Nat.cast_nonneg m))
      _ = t := mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hm)

private lemma uniformGridNode_le_of_le {t : ℝ} (ht : 0 ≤ t) {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    uniformGridNode t m k₁ ≤ uniformGridNode t m k₂ := by
  rw [uniformGridNode_def, uniformGridNode_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (div_nonneg ht (Nat.cast_nonneg m))

private lemma uniformGridNode_lt_of_lt {t : ℝ} (ht : 0 < t) {m k₁ k₂ : ℕ}
    (hm : m ≠ 0) (hk : k₁ < k₂) :
    uniformGridNode t m k₁ < uniformGridNode t m k₂ := by
  rw [uniformGridNode_def, uniformGridNode_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (div_pos ht hm_pos)

private lemma uniformGridNode_sub_prev (t : ℝ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    uniformGridNode t m k - uniformGridNode t m (k - 1) = t / (m : ℝ) := by
  rw [uniformGridNode_def, uniformGridNode_def, Nat.cast_sub hk, Nat.cast_one]
  ring

/-- Transformed substitution grid node $u_k = (t - x_k)^{n - \alpha}$ associated to the uniform
spatial grid $x_k = k t / m$. -/
noncomputable def substGridNode (n : ℕ) (α t : ℝ) (m k : ℕ) : ℝ :=
  (t - uniformGridNode t m k) ^ ((n : ℝ) - α)

/-- Definitional unfolding of `Papers.arxiv_2112_09258.substGridNode`. -/
lemma substGridNode_def (n : ℕ) (α t : ℝ) (m k : ℕ) :
    substGridNode n α t m k = (t - uniformGridNode t m k) ^ ((n : ℝ) - α) := rfl

/-- For $m \ne 0$, the initial transformed node $u_0$ equals $t^{n - \alpha}$. -/
theorem substGridNode_zero (n : ℕ) (α t : ℝ) {m : ℕ} (_hm : m ≠ 0) :
    substGridNode n α t m 0 = t ^ ((n : ℝ) - α) := by
  rw [substGridNode_def, uniformGridNode_zero, sub_zero]

/-- For $m \ne 0$ and $\alpha < n$, the terminal transformed node $u_m$ equals $0$. -/
theorem substGridNode_self {n : ℕ} {α t : ℝ} {m : ℕ} (hm : m ≠ 0) (hα : α < (n : ℝ)) :
    substGridNode n α t m m = 0 := by
  rw [substGridNode_def, uniformGridNode_self hm, sub_self,
    Real.zero_rpow (sub_pos.mpr hα).ne']

/-- Strict antitonicity of transformed nodes: for $t > 0$, $\alpha < n$, and $1 \le k \le m$,
$u_k < u_{k - 1}$. -/
theorem substGridNode_strictAnti {n : ℕ} {α t : ℝ} {m k : ℕ}
    (ht : 0 < t) (hα : α < (n : ℝ)) (hkm : k ≤ m) (hk : 1 ≤ k) :
    substGridNode n α t m k < substGridNode n α t m (k - 1) := by
  have hm : m ≠ 0 := by omega
  have hmem := uniformGridNode_mem_Icc ht.le hkm
  have hlt_x : uniformGridNode t m (k - 1) < uniformGridNode t m k :=
    uniformGridNode_lt_of_lt ht hm (by omega)
  rw [substGridNode_def, substGridNode_def]
  exact Real.rpow_lt_rpow (sub_nonneg.mpr hmem.2) (by linarith) (sub_pos.mpr hα)

private lemma substGridNode_anti_of_le {n : ℕ} {α t : ℝ} (ht : 0 ≤ t) (hα : α < (n : ℝ))
    {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂m : k₂ ≤ m) :
    substGridNode n α t m k₂ ≤ substGridNode n α t m k₁ := by
  have hmem := uniformGridNode_mem_Icc ht hk₂m
  have hle_x := uniformGridNode_le_of_le ht (m := m) hk
  rw [substGridNode_def, substGridNode_def]
  exact Real.rpow_le_rpow (sub_nonneg.mpr hmem.2) (by linarith) (sub_pos.mpr hα).le

private lemma dist_uniformGridNode_lt_of_mem_Icc {t y δ : ℝ} {m k : ℕ} (hk : 1 ≤ k)
    (hstep : t / (m : ℝ) < δ)
    (hy : y ∈ Icc (uniformGridNode t m (k - 1)) (uniformGridNode t m k)) :
    dist (uniformGridNode t m (k - 1)) y < δ ∧ dist (uniformGridNode t m k) y < δ := by
  have hlen : uniformGridNode t m k - uniformGridNode t m (k - 1) = t / (m : ℝ) :=
    uniformGridNode_sub_prev t m hk
  refine ⟨?_, ?_⟩
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    linarith [hy.1]

/-- Telescoping sum of transformed grid increments: for $m \ne 0$ and $\alpha < n$,
$\sum_{k = 1}^m (u_{k - 1} - u_k) = t^{n - \alpha}$. -/
theorem sum_substGridNode_sub {n : ℕ} {α t : ℝ} {m : ℕ} (hm : m ≠ 0) (hα : α < (n : ℝ)) :
    ∑ k ∈ Finset.Icc 1 m, (substGridNode n α t m (k - 1) - substGridNode n α t m k) =
      t ^ ((n : ℝ) - α) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨r, rfl⟩
  have htele : ∀ s : ℕ,
      ∑ k ∈ Finset.Icc 1 (s + 1),
        (substGridNode n α t (r + 1) (k - 1) - substGridNode n α t (r + 1) k) =
      substGridNode n α t (r + 1) 0 - substGridNode n α t (r + 1) (s + 1) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_Icc_one_succ, ih, Nat.add_sub_cancel]
      ring
  rw [htele r, substGridNode_zero n α t hm, substGridNode_self hm hα, sub_zero]

/-! ### Substitution Trapezoidal Quadrature and Convergence -/

/-- Substitution trapezoidal quadrature approximation
$$\frac{1}{\Gamma(n + 1 - \alpha)} \sum_{k = 1}^m
  \frac{f^{(n)}(x_k) + f^{(n)}(x_{k - 1})}{2}\,(u_{k - 1} - u_k)$$
to $D^\alpha f(t)$ on the $m$-subinterval uniform grid $x_k = k t / m$. -/
noncomputable def substCaputoApprox (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
    ∑ k ∈ Finset.Icc 1 m,
      ((iteratedDeriv n f (uniformGridNode t m k) +
        iteratedDeriv n f (uniformGridNode t m (k - 1))) / 2) *
        (substGridNode n α t m (k - 1) - substGridNode n α t m k)

/-- Definitional unfolding of `Papers.arxiv_2112_09258.substCaputoApprox`. -/
lemma substCaputoApprox_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) :
    substCaputoApprox n α f t m =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        ∑ k ∈ Finset.Icc 1 m,
          ((iteratedDeriv n f (uniformGridNode t m k) +
            iteratedDeriv n f (uniformGridNode t m (k - 1))) / 2) *
            (substGridNode n α t m (k - 1) - substGridNode n α t m k) := rfl

private lemma subst_integral_eq_sum {n : ℕ} {α t : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (hm : m ≠ 0)
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    (∫ u in (0 : ℝ)..(t ^ ((n : ℝ) - α)), iteratedDeriv n f (t - u ^ (((n : ℝ) - α)⁻¹))) =
      ∑ k ∈ Finset.Icc 1 m,
        ∫ u in substGridNode n α t m k..substGridNode n α t m (k - 1),
          iteratedDeriv n f (t - u ^ (((n : ℝ) - α)⁻¹)) := by
  set μ : ℝ := (n : ℝ) - α
  have hμ : 0 < μ := sub_pos.mpr hhi
  set L : ℝ := t ^ μ
  let g : ℝ → ℝ := fun u ↦ iteratedDeriv n f (t - u ^ (μ⁻¹))
  let z : ℕ → ℝ := fun r ↦ substGridNode n α t m (m - r)
  have hz0 : z 0 = 0 := by
    change substGridNode n α t m (m - 0) = 0
    rw [Nat.sub_zero]
    exact substGridNode_self hm hhi
  have hzm : z m = L := by
    change substGridNode n α t m (m - m) = t ^ μ
    rw [Nat.sub_self]
    exact substGridNode_zero n α t hm
  have hz_mono : ∀ i j : ℕ, i ≤ j → j ≤ m → z i ≤ z j := fun i j hij hjm ↦
    substGridNode_anti_of_le ht hhi (by omega) (by omega)
  have hg_cont : ContinuousOn g (Icc 0 L) := by
    refine hf.comp
      (continuousOn_const.sub (Real.continuous_rpow_const (inv_pos.mpr hμ).le).continuousOn)
      fun u hu ↦ ?_
    have hu_hi : u ^ (μ⁻¹) ≤ t := by
      calc u ^ (μ⁻¹) ≤ L ^ (μ⁻¹) := Real.rpow_le_rpow hu.1 hu.2 (inv_pos.mpr hμ).le
        _ = t := by
          dsimp [L]
          rw [← Real.rpow_mul ht, mul_inv_cancel₀ hμ.ne', Real.rpow_one]
    exact ⟨by linarith, by linarith [Real.rpow_nonneg hu.1 (μ⁻¹)]⟩
  have hg_int : IntervalIntegrable g volume (z 0) (z m) := by
    rw [hz0, hzm]
    exact hg_cont.intervalIntegrable_of_Icc (Real.rpow_nonneg ht μ)
  have hsplit := sum_intervalIntegral_eq hz_mono hg_int
  rw [hz0, hzm] at hsplit
  rw [← hsplit]
  refine Finset.sum_bij (fun r _ ↦ m + 1 - r) ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨m + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    dsimp [z, g, μ]
    have h1 : m - (r - 1) = m + 1 - r := by omega
    have h2 : m - r = m + 1 - r - 1 := by omega
    rw [h1, h2]

private lemma inv_rpow_mem_Icc_grid {n : ℕ} {α t u : ℝ} {m k : ℕ}
    (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (hkm : k ≤ m)
    (hu_lo : substGridNode n α t m k ≤ u) (hu_hi : u ≤ substGridNode n α t m (k - 1)) :
    t - u ^ (((n : ℝ) - α)⁻¹) ∈ Icc (uniformGridNode t m (k - 1)) (uniformGridNode t m k) := by
  set μ : ℝ := (n : ℝ) - α
  have hμ : 0 < μ := sub_pos.mpr hhi
  have hxk : uniformGridNode t m k ∈ Icc 0 t := uniformGridNode_mem_Icc ht hkm
  have hxkm1 : uniformGridNode t m (k - 1) ∈ Icc 0 t :=
    uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hkm)
  have hu_nn : 0 ≤ u :=
    (Real.rpow_nonneg (sub_nonneg.mpr hxk.2) μ).trans (by simpa [substGridNode_def] using hu_lo)
  have hlo_pow : t - uniformGridNode t m k ≤ u ^ (μ⁻¹) := by
    calc t - uniformGridNode t m k
        = ((t - uniformGridNode t m k) ^ μ) ^ (μ⁻¹) := by
          rw [← Real.rpow_mul (sub_nonneg.mpr hxk.2), mul_inv_cancel₀ hμ.ne', Real.rpow_one]
      _ ≤ u ^ (μ⁻¹) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hxk.2) μ)
            (by simpa [substGridNode_def] using hu_lo) (inv_pos.mpr hμ).le
  have hhi_pow : u ^ (μ⁻¹) ≤ t - uniformGridNode t m (k - 1) := by
    calc u ^ (μ⁻¹)
        ≤ ((t - uniformGridNode t m (k - 1)) ^ μ) ^ (μ⁻¹) :=
          Real.rpow_le_rpow hu_nn (by simpa [substGridNode_def] using hu_hi) (inv_pos.mpr hμ).le
      _ = t - uniformGridNode t m (k - 1) := by
          rw [← Real.rpow_mul (sub_nonneg.mpr hxkm1.2), mul_inv_cancel₀ hμ.ne', Real.rpow_one]
  exact ⟨by linarith, by linarith⟩

private lemma abs_substCaputoApprox_sub_le {n : ℕ} {α t M : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hm : m ≠ 0) (hM : 0 ≤ M) (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t))
    (hbound : ∀ k ∈ Finset.Icc 1 m,
      ∀ y ∈ Icc (uniformGridNode t m (k - 1)) (uniformGridNode t m k),
        |((iteratedDeriv n f (uniformGridNode t m k) +
          iteratedDeriv n f (uniformGridNode t m (k - 1))) / 2) - iteratedDeriv n f y| ≤ M) :
    |substCaputoApprox n α f t m - caputoDerivPaper α f t| ≤
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ * (M * t ^ ((n : ℝ) - α)) := by
  set μ : ℝ := (n : ℝ) - α
  have hμ : 0 < μ := sub_pos.mpr hhi
  have hG_pos : 0 < Real.Gamma ((n : ℝ) + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [substCaputoApprox_def, caputoDerivPaper_eq_noSingForm_gamma_add_one hn hlo hhi ht hf,
    subst_integral_eq_sum hhi ht hm hf, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hG_pos),
    ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG_pos.le)
  have hsub_le :
      |∑ k ∈ Finset.Icc 1 m,
        (((iteratedDeriv n f (uniformGridNode t m k) +
            iteratedDeriv n f (uniformGridNode t m (k - 1))) / 2) *
          (substGridNode n α t m (k - 1) - substGridNode n α t m k) -
          ∫ u in substGridNode n α t m k..substGridNode n α t m (k - 1),
            iteratedDeriv n f (t - u ^ (μ⁻¹)))| ≤
      ∑ k ∈ Finset.Icc 1 m,
        M * (substGridNode n α t m (k - 1) - substGridNode n α t m k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hu_le : substGridNode n α t m k ≤ substGridNode n α t m (k - 1) :=
      substGridNode_anti_of_le ht hhi (Nat.sub_le k 1) hk.2
    have hg_int : IntervalIntegrable (fun u ↦ iteratedDeriv n f (t - u ^ (μ⁻¹))) volume
        (substGridNode n α t m k) (substGridNode n α t m (k - 1)) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hu_le ?_
      refine hf.comp
        (continuousOn_const.sub (Real.continuous_rpow_const (inv_pos.mpr hμ).le).continuousOn)
        fun u hu ↦ ?_
      have hy := inv_rpow_mem_Icc_grid hhi ht hk.2 hu.1 hu.2
      have hxkm1 := uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hk.2)
      have hxk := uniformGridNode_mem_Icc ht hk.2
      exact ⟨hxkm1.1.trans hy.1, hy.2.trans hxk.2⟩
    refine abs_const_mul_sub_integral_le hu_le hM hg_int fun u hu ↦ ?_
    exact hbound k (Finset.mem_Icc.mpr hk) _ (inv_rpow_mem_Icc_grid hhi ht hk.2 hu.1 hu.2)
  refine hsub_le.trans_eq ?_
  rw [← Finset.mul_sum, sum_substGridNode_sub hm hhi]

/-- Exactness of the substitution trapezoidal rule on constant-$n$-th-derivative functions:
if $f^{(n)}(x) = c$ everywhere on $[0, t]$ and $m \ne 0$, then
`substCaputoApprox n α f t m = caputoDerivPaper α f t`. -/
theorem substCaputoApprox_eq_caputoDerivPaper_of_const_iteratedDeriv
    {n : ℕ} {α t c : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (hm : m ≠ 0)
    (hf : ∀ x ∈ Icc 0 t, iteratedDeriv n f x = c) :
    substCaputoApprox n α f t m = caputoDerivPaper α f t := by
  have hf_cont : ContinuousOn (iteratedDeriv n f) (Icc 0 t) :=
    continuousOn_const.congr fun x hx ↦ hf x hx
  have h0 := abs_substCaputoApprox_sub_le (M := 0) hn hlo hhi ht hm le_rfl hf_cont
    fun k hk y hy ↦ by
      rw [Finset.mem_Icc] at hk
      have hxkm1 := uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hk.2)
      have hxk := uniformGridNode_mem_Icc ht hk.2
      rw [hf _ hxk, hf _ hxkm1, hf _ ⟨hxkm1.1.trans hy.1, hy.2.trans hxk.2⟩]
      norm_num
  rw [zero_mul, mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
  exact h0

/-- Explicit $O(m^{-1})$ error bound for the substitution quadrature rule when $f^{(n)}$ is
$L$-Lipschitz on $[0, t]$:
$$\bigl|\mathrm{substCaputoApprox}\ n\ \alpha\ f\ t\ m - D^\alpha f(t)\bigr| \le
  \frac{L\,t^{n + 1 - \alpha}}{2\,\Gamma(n + 1 - \alpha)\,m}.$$ -/
theorem abs_substCaputoApprox_sub_le_of_lipschitz
    {n : ℕ} {α t L : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (hm : m ≠ 0)
    (hLip : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t,
      |iteratedDeriv n f x - iteratedDeriv n f y| ≤ L * |x - y|) :
    |substCaputoApprox n α f t m - caputoDerivPaper α f t| ≤
      L * t ^ ((n : ℝ) + 1 - α) / (2 * Real.Gamma ((n : ℝ) + 1 - α) * (m : ℝ)) := by
  have hμ : 0 < (n : ℝ) - α := sub_pos.mpr hhi
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have happrox0 : substCaputoApprox n α f 0 m = 0 := by
      simp [substCaputoApprox_def, substGridNode_def, uniformGridNode_def, Real.zero_rpow hμ.ne']
    rw [happrox0, caputoDerivPaper_at_zero, sub_self, abs_zero,
      Real.zero_rpow (by linarith : (n : ℝ) + 1 - α ≠ 0), mul_zero, zero_div]
  · have hL_nn : 0 ≤ L := by
      have h0t := hLip t ⟨ht, le_rfl⟩ 0 ⟨le_rfl, ht⟩
      rw [sub_zero, abs_of_pos hpos] at h0t
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0t) hpos
    have hf_cont : ContinuousOn (iteratedDeriv n f) (Icc 0 t) := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |iteratedDeriv n f y - iteratedDeriv n f x|
          ≤ L * |y - x| := hLip y hy x hx
        _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    set M : ℝ := L * (t / (m : ℝ)) / 2
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hmain := abs_substCaputoApprox_sub_le (M := M) hn hlo hhi ht hm hM_nn hf_cont
      fun k hk y hy ↦ by
        rw [Finset.mem_Icc] at hk
        have hxkm1 := uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hk.2)
        have hxk := uniformGridNode_mem_Icc ht hk.2
        have hy0t : y ∈ Icc 0 t := ⟨hxkm1.1.trans hy.1, hy.2.trans hxk.2⟩
        have h1 : |iteratedDeriv n f (uniformGridNode t m k) - iteratedDeriv n f y| ≤
            L * (uniformGridNode t m k - y) := by
          calc |iteratedDeriv n f (uniformGridNode t m k) - iteratedDeriv n f y|
              ≤ L * |uniformGridNode t m k - y| := hLip _ hxk y hy0t
            _ = L * (uniformGridNode t m k - y) := by rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
        have h2 : |iteratedDeriv n f (uniformGridNode t m (k - 1)) - iteratedDeriv n f y| ≤
            L * (y - uniformGridNode t m (k - 1)) := by
          calc |iteratedDeriv n f (uniformGridNode t m (k - 1)) - iteratedDeriv n f y|
              ≤ L * |uniformGridNode t m (k - 1) - y| := hLip _ hxkm1 y hy0t
            _ = L * (y - uniformGridNode t m (k - 1)) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        refine (abs_midpoint_sub_le h1 h2).trans_eq ?_
        dsimp [M]; rw [← uniformGridNode_sub_prev t m hk.1]; ring
    refine hmain.trans_eq ?_
    have hrpow : t ^ ((n : ℝ) + 1 - α) = t * t ^ ((n : ℝ) - α) := by
      rw [show (n : ℝ) + 1 - α = 1 + ((n : ℝ) - α) by ring, Real.rpow_add hpos, Real.rpow_one]
    dsimp [M]; rw [hrpow]; ring

/-- **Convergence of the substitution quadrature approximation**: for $n \ge 1$,
$n - 1 \le \alpha < n$, $t \ge 0$, and $f^{(n)}$ continuous on $[0, t]$,
$$\lim_{m \to \infty} \mathrm{substCaputoApprox}\ n\ \alpha\ f\ t\ m = D^\alpha f(t).$$ -/
theorem tendsto_substCaputoApprox {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    Tendsto (substCaputoApprox n α f t) atTop (𝓝 (caputoDerivPaper α f t)) := by
  have hμ : 0 < (n : ℝ) - α := sub_pos.mpr hhi
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [caputoDerivPaper_at_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    simp [substCaputoApprox_def, substGridNode_def, uniformGridNode_def, Real.zero_rpow hμ.ne']
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hG_pos : 0 < Real.Gamma ((n : ℝ) + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hT_pos : 0 < t ^ ((n : ℝ) - α) := Real.rpow_pos_of_pos hpos _
    set ε' : ℝ := ε * Real.Gamma ((n : ℝ) + 1 - α) / (2 * t ^ ((n : ℝ) - α))
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    have hunif : UniformContinuousOn (iteratedDeriv n f) (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
    obtain ⟨N, hN1, hN_step⟩ := exists_nat_div_lt (t := t) hδ_pos
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm0 : m ≠ 0 := by omega
    have herr := abs_substCaputoApprox_sub_le (M := ε') hn hlo hhi ht hm0 hε'.le hf
      fun k hk y hy ↦ by
        rw [Finset.mem_Icc] at hk
        have hxkm1 := uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hk.2)
        have hxk := uniformGridNode_mem_Icc ht hk.2
        have hy0t : y ∈ Icc 0 t := ⟨hxkm1.1.trans hy.1, hy.2.trans hxk.2⟩
        obtain ⟨hdist2, hdist1⟩ := dist_uniformGridNode_lt_of_mem_Icc hk.1 (hN_step m hm) hy
        have hd1 := hδ _ hxk y hy0t hdist1
        have hd2 := hδ _ hxkm1 y hy0t hdist2
        rw [Real.dist_eq] at hd1 hd2
        exact (abs_midpoint_sub_le hd1.le hd2.le).trans_eq (by ring)
    rw [Real.dist_eq]
    refine herr.trans_lt ?_
    dsimp [ε']
    have hsimp : (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        (ε * Real.Gamma ((n : ℝ) + 1 - α) / (2 * t ^ ((n : ℝ) - α)) * t ^ ((n : ℝ) - α)) =
        ε / 2 := by field_simp [hG_pos.ne', hT_pos.ne']
    linarith

/-! ### Section 3: Integration by Parts -/

/-- **Integration-by-parts representation of `caputoDerivPaper`**: for $n \ge 1$,
$n - 1 \le \alpha < n$, $t \ge 0$, $f^{(n)}$ differentiable on $[0, t]$ with derivative
$f^{(n + 1)}$, and $f^{(n + 1)}$ interval integrable on $[0, t]$,
$$D^\alpha f(t) = \frac{1}{\Gamma(n + 1 - \alpha)}
  \left(f^{(n)}(0)\,t^{n - \alpha} +
    \int_0^t (t - x)^{n - \alpha} f^{(n + 1)}(x)\,\mathrm{d}x\right).$$ -/
theorem caputoDerivPaper_eq_ibp {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x)
    (hf' : IntervalIntegrable (iteratedDeriv (n + 1) f) volume 0 t) :
    caputoDerivPaper α f t =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        (iteratedDeriv n f 0 * t ^ ((n : ℝ) - α) +
          ∫ x in (0 : ℝ)..t, (t - x) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f x) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder hn hlo hhi,
    caputoDerivOrder_eq_ibp ht hhi hf hf', sub_zero]

/-- Composite trapezoidal quadrature approximation
$$\frac{h}{2}\left[t^{n - \alpha} f^{(n + 1)}(0) +
  2 \sum_{j = 1}^{m - 1} (t - x_j)^{n - \alpha} f^{(n + 1)}(x_j)\right]$$
to $\int_0^t (t - x)^{n - \alpha} f^{(n + 1)}(x)\,\mathrm{d}x$ on the $m$-subinterval uniform
grid $x_j = j t / m$ ($h = t / m$), using the endpoint vanishing $(t - x_m)^{n - \alpha} = 0$. -/
noncomputable def ibpIntegralTrapApprox (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ((t / (m : ℝ)) / 2) *
    (t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f 0 +
      2 * ∑ j ∈ Finset.Icc 1 (m - 1),
        (t - uniformGridNode t m j) ^ ((n : ℝ) - α) *
          iteratedDeriv (n + 1) f (uniformGridNode t m j))

/-- Definitional unfolding of `Papers.arxiv_2112_09258.ibpIntegralTrapApprox`. -/
lemma ibpIntegralTrapApprox_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) :
    ibpIntegralTrapApprox n α f t m =
      ((t / (m : ℝ)) / 2) *
        (t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f 0 +
          2 * ∑ j ∈ Finset.Icc 1 (m - 1),
            (t - uniformGridNode t m j) ^ ((n : ℝ) - α) *
              iteratedDeriv (n + 1) f (uniformGridNode t m j)) := rfl

/-- Integration-by-parts trapezoidal quadrature approximation to $D^\alpha f(t)$, retaining the
initial boundary contribution $f^{(n)}(0)\,t^{n - \alpha}$ alongside the composite trapezoidal
integral approximation `ibpIntegralTrapApprox n α f t m`. -/
noncomputable def ibpCaputoApprox (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
    (iteratedDeriv n f 0 * t ^ ((n : ℝ) - α) + ibpIntegralTrapApprox n α f t m)

/-- Definitional unfolding of `Papers.arxiv_2112_09258.ibpCaputoApprox`. -/
lemma ibpCaputoApprox_def (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) (m : ℕ) :
    ibpCaputoApprox n α f t m =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ *
        (iteratedDeriv n f 0 * t ^ ((n : ℝ) - α) + ibpIntegralTrapApprox n α f t m) := rfl

/-- When $f^{(n)}(0) = 0$, `ibpCaputoApprox n α f t m` reduces purely to
$\Gamma(n + 1 - \alpha)^{-1}\,\mathrm{ibpIntegralTrapApprox}\ n\ \alpha\ f\ t\ m$. -/
theorem ibpCaputoApprox_eq_zero_boundary (n : ℕ) (α : ℝ) {f : ℝ → ℝ}
    (hf0 : iteratedDeriv n f 0 = 0) (t : ℝ) (m : ℕ) :
    ibpCaputoApprox n α f t m =
      (Real.Gamma ((n : ℝ) + 1 - α))⁻¹ * ibpIntegralTrapApprox n α f t m := by
  rw [ibpCaputoApprox_def, hf0, zero_mul, zero_add]

/-- Counterexample showing that omitting the initial boundary term $f^{(n)}(0)\,t^{n - \alpha}$ in
the integration-by-parts quadrature formula fails whenever $f^{(n)}(0) \ne 0$: for
$f = \mathrm{id}$, $n = 1$, $\alpha = 1/2$, $t = 1$, and every $m \ge 1$, the omitted-boundary
formula evaluates to $0$, whereas $D^{1/2}\mathrm{id}(1) = 2 / \sqrt{\pi} \ne 0$. -/
theorem ibpCaputoApprox_missing_boundary_counterexample {m : ℕ} (_hm : 1 ≤ m) :
    (Real.Gamma ((1 : ℝ) + 1 - 1 / 2))⁻¹ *
        ibpIntegralTrapApprox 1 (1 / 2) id 1 m = 0 ∧
      caputoDerivPaper (1 / 2) id 1 = 2 / Real.sqrt Real.pi ∧
      caputoDerivPaper (1 / 2) id 1 ≠ 0 := by
  have hiter2 : iteratedDeriv (1 + 1) (id : ℝ → ℝ) = 0 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hid : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext y; exact deriv_id y
    rw [hid, deriv_const', Pi.zero_apply]
  have htrap : ibpIntegralTrapApprox 1 (1 / 2) id 1 m = 0 := by
    simp [ibpIntegralTrapApprox_def, hiter2]
  have hval : caputoDerivPaper (1 / 2) id 1 = 2 / Real.sqrt Real.pi := by
    rw [caputoDerivPaper_one_half_id zero_le_one, Real.sqrt_one, mul_one]
  refine ⟨by rw [htrap, mul_zero], hval, ?_⟩
  rw [hval]
  exact (div_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)).ne'

private lemma ibpIntegralTrapApprox_eq_trap_sum {n : ℕ} {α t : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hhi : α < (n : ℝ)) (hm : 1 ≤ m) :
    ibpIntegralTrapApprox n α f t m =
      ∑ k ∈ Finset.Icc 1 m,
        (((t - uniformGridNode t m (k - 1)) ^ ((n : ℝ) - α) *
            iteratedDeriv (n + 1) f (uniformGridNode t m (k - 1)) +
          (t - uniformGridNode t m k) ^ ((n : ℝ) - α) *
            iteratedDeriv (n + 1) f (uniformGridNode t m k)) / 2) *
          (t / (m : ℝ)) := by
  have hμ : 0 < (n : ℝ) - α := sub_pos.mpr hhi
  have hm0 : m ≠ 0 := by omega
  let ψ : ℕ → ℝ := fun k ↦
    (t - uniformGridNode t m k) ^ ((n : ℝ) - α) *
      iteratedDeriv (n + 1) f (uniformGridNode t m k)
  have hψ0 : ψ 0 = t ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f 0 := by simp [ψ]
  have hψm : ψ m = 0 := by simp [ψ, uniformGridNode_self hm0, Real.zero_rpow hμ.ne']
  calc ibpIntegralTrapApprox n α f t m
      = ((t / (m : ℝ)) / 2) *
          (ψ 0 + 2 * (∑ j ∈ Finset.Icc 1 (m - 1), ψ j) + ψ m) := by
        rw [ibpIntegralTrapApprox_def, hψ0, hψm, add_zero]
    _ = ((t / (m : ℝ)) / 2) * ∑ k ∈ Finset.Icc 1 m, (ψ (k - 1) + ψ k) := by
        rw [sum_Icc_pair_eq hm]
    _ = ∑ k ∈ Finset.Icc 1 m, ((ψ (k - 1) + ψ k) / 2) * (t / (m : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma tendsto_ibpIntegralTrapApprox {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (hf' : ContinuousOn (iteratedDeriv (n + 1) f) (Icc 0 t)) :
    Tendsto (ibpIntegralTrapApprox n α f t) atTop
      (𝓝 (∫ x in (0 : ℝ)..t, (t - x) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f x)) := by
  have hμ : 0 < (n : ℝ) - α := sub_pos.mpr hhi
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [intervalIntegral.integral_same]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [ibpIntegralTrapApprox_eq_trap_sum hhi hm]
    simp
  · let φ : ℝ → ℝ := fun x ↦ (t - x) ^ ((n : ℝ) - α) * iteratedDeriv (n + 1) f x
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr hμ.le).continuousOn).mul hf'
    have hφ_int : IntervalIntegrable φ volume 0 t := hφ_cont.intervalIntegrable_of_Icc ht
    have hunif : UniformContinuousOn φ (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' : ℝ := ε / (2 * t)
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
    obtain ⟨N, hN1, hN_step⟩ := exists_nat_div_lt (t := t) hδ_pos
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := hN1.trans hm
    have hm0 : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hstep_lt : t / (m : ℝ) < δ := hN_step m hm
    have hz_mono : ∀ i j : ℕ, i ≤ j → j ≤ m →
        uniformGridNode t m i ≤ uniformGridNode t m j :=
      fun i j hij _ ↦ uniformGridNode_le_of_le ht hij
    have hz_int : IntervalIntegrable φ volume
        (uniformGridNode t m 0) (uniformGridNode t m m) := by
      rw [uniformGridNode_zero, uniformGridNode_self hm0]
      exact hφ_int
    have hsplit := sum_intervalIntegral_eq hz_mono hz_int
    rw [uniformGridNode_zero, uniformGridNode_self hm0] at hsplit
    rw [Real.dist_eq, ibpIntegralTrapApprox_eq_trap_sum hhi hm1, ← hsplit,
      ← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ k ∈ Finset.Icc 1 m,
          (((φ (uniformGridNode t m (k - 1)) + φ (uniformGridNode t m k)) / 2) * (t / (m : ℝ)) -
            ∫ x in uniformGridNode t m (k - 1)..uniformGridNode t m k, φ x)| ≤
        ∑ k ∈ Finset.Icc 1 m, ε' * (t / (m : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      have hx_le : uniformGridNode t m (k - 1) ≤ uniformGridNode t m k :=
        uniformGridNode_le_of_le ht (Nat.sub_le k 1)
      rw [← uniformGridNode_sub_prev t m hk.1]
      have hsub_int : IntervalIntegrable φ volume
          (uniformGridNode t m (k - 1)) (uniformGridNode t m k) := by
        refine hz_int.mono_set ?_
        rw [uIcc_of_le hx_le, uIcc_of_le (hz_mono 0 m (Nat.zero_le m) le_rfl)]
        exact Icc_subset_Icc (hz_mono 0 (k - 1) (Nat.zero_le _) ((Nat.sub_le k 1).trans hk.2))
          (hz_mono k m hk.2 le_rfl)
      refine abs_const_mul_sub_integral_le hx_le hε'.le hsub_int fun x hx ↦ ?_
      have hxkm1 := uniformGridNode_mem_Icc ht ((Nat.sub_le k 1).trans hk.2)
      have hxk := uniformGridNode_mem_Icc ht hk.2
      have hx0t : x ∈ Icc 0 t := ⟨hxkm1.1.trans hx.1, hx.2.trans hxk.2⟩
      obtain ⟨hd1, hd2⟩ := dist_uniformGridNode_lt_of_mem_Icc hk.1 hstep_lt hx
      have he1 := hδ _ hxkm1 x hx0t hd1
      have he2 := hδ _ hxk x hx0t hd2
      rw [Real.dist_eq] at he1 he2
      refine (abs_midpoint_sub_le he1.le he2.le).trans_eq ?_
      ring
    refine hsum_le.trans_lt ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    dsimp [ε']
    have hsimp : (m : ℝ) * (ε / (2 * t) * (t / (m : ℝ))) = ε / 2 := by
      field_simp [hm_pos.ne', hpos.ne']
    rw [hsimp]
    linarith

/-- **Convergence of the integration-by-parts quadrature approximation**: for $n \ge 1$,
$n - 1 < \alpha < n$, $t \ge 0$, $f^{(n)}$ differentiable on $[0, t]$ with derivative
$f^{(n + 1)}$, and $f^{(n + 1)}$ continuous on $[0, t]$,
$$\lim_{m \to \infty} \mathrm{ibpCaputoApprox}\ n\ \alpha\ f\ t\ m = D^\alpha f(t).$$ -/
theorem tendsto_ibpCaputoApprox {n : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x)
    (hf' : ContinuousOn (iteratedDeriv (n + 1) f) (Icc 0 t)) :
    Tendsto (ibpCaputoApprox n α f t) atTop (𝓝 (caputoDerivPaper α f t)) := by
  rw [caputoDerivPaper_eq_ibp hn hlo.le hhi ht hf (hf'.intervalIntegrable_of_Icc ht)]
  unfold ibpCaputoApprox
  exact ((tendsto_ibpIntegralTrapApprox hhi ht hf').const_add
    (iteratedDeriv n f 0 * t ^ ((n : ℝ) - α))).const_mul (Real.Gamma ((n : ℝ) + 1 - α))⁻¹

/-! ### Section 4.3: Fractional Taylor Series Expansion -/

/-- **Fractional Taylor series representation of `caputoDerivPaper`**: if $f : \mathbb{R} \to
\mathbb{R}$ admits a formal power series $p$ on $B(0, R)$, $n \ge 1$, $n - 1 \le \alpha < n$,
$x \ge 0$, and $\mathrm{ofReal}(x) < R$, then
$$D^\alpha f(x) = \sum_{j = 0}^\infty
  \frac{f^{(n + j)}(0)\,x^{n + j - \alpha}}{\Gamma(n + j + 1 - \alpha)}.$$ -/
theorem caputoDerivPaper_eq_tsum {n : ℕ} {α x : ℝ} {R : ENNReal}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ))
    (hx : 0 ≤ x) (hxR : ENNReal.ofReal x < R) (hf : HasFPowerSeriesOnBall f p 0 R) :
    caputoDerivPaper α f x =
      ∑' j : ℕ,
        iteratedDeriv (n + j) f 0 * x ^ (((n + j : ℕ) : ℝ) - α) /
          Real.Gamma (((n + j : ℕ) : ℝ) + 1 - α) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder hn hlo hhi,
    caputoDerivOrder_eq_tsum_of_hasFPowerSeriesOnBall hf hhi hx
      (by simpa only [sub_zero] using hxR)]
  simp only [sub_zero]

end Papers.arxiv_2112_09258
