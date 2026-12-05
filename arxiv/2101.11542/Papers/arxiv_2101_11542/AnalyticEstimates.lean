module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "On
   Erd\H{o}s's Method for Bounding the Partition Function", arXiv:2101.11542,
   https://arxiv.org/abs/2101.11542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues

/-!
# Analytic Generating-Series Estimates and Sharpness

This module establishes, under standard Lean axioms, the analytic identities, hyperbolic and
exponential kernel bounds, derivative monotonicity estimates, concavity and series evaluations,
and the concluding sharpness counterexample underlying the proof of the upper bound on partitions
into shifted unions of residue classes in Asaf Cohen Antonir and Asaf Shapira, *On Erdős's Method
for Bounding the Partition Function* (`arXiv:2101.11542`).

## Main declarations

* `Papers.arxiv_2101_11542.hasSum_shiftedSingleResidue_term`: exact rational closed form for the
  weighted geometric series $\sum_{k=0}^{\infty} (r + (k+1)m) t^{r + (k+1)m}$ on $(0, 1)$.
* `Papers.arxiv_2101_11542.summable_shiftedSingleResidue_term`: summability of the single-residue
  shifted generating-series terms on $(0, 1)$.
* `Papers.arxiv_2101_11542.tsum_shiftedSingleResidue_term`: `tsum` evaluation of the
  single-residue shifted generating series on $(0, 1)$.
* `Papers.arxiv_2101_11542.lt_exp_half_sub_exp_neg_half`: strict hyperbolic sine bound
  $x < e^{x/2} - e^{-x/2}$ for $x > 0$.
* `Papers.arxiv_2101_11542.exp_neg_div_one_sub_exp_neg_sq_eq`: algebraic identity rewriting
  $e^{-x} / (1 - e^{-x})^2$ as $1 / (e^{x/2} - e^{-x/2})^2$.
* `Papers.arxiv_2101_11542.exp_neg_div_one_sub_exp_neg_sq_lt`: strict exponential kernel bound
  $e^{-x} / (1 - e^{-x})^2 < 1 / x^2$ for $x > 0$.
* `Papers.arxiv_2101_11542.hasDerivAt_shiftedResidueNum`: derivative of the auxiliary numerator
  factor $y \mapsto (r + m) e^{-r y} - r e^{-(m + r) y}$.
* `Papers.arxiv_2101_11542.shiftedResidueNum_deriv_nonpos`: nonpositivity of the derivative
  $r (r + m) (e^{-(m + r) x} - e^{-r x})$ for $x \ge 0$.
* `Papers.arxiv_2101_11542.shiftedResidueNum_nonneg`: nonnegativity of
  $(r + m) e^{-r x} - r e^{-(m + r) x}$ for $x \ge 0$.
* `Papers.arxiv_2101_11542.shiftedResidueNum_le`: upper bound
  $(r + m) e^{-r x} - r e^{-(m + r) x} \le m$ for $x \ge 0$.
* `Papers.arxiv_2101_11542.shiftedResidueKernel_le`: main single-residue kernel bound
  $((r + m) e^{-(r + m) x} - r e^{-(2m + r) x}) / (1 - e^{-m x})^2 \le 1 / (m x^2)$ for
  $r < m$ and $x > 0$.
* `Papers.arxiv_2101_11542.oddResidueKernel_one_gt`: explicit witness at $x = 1$ showing
  $1 / 2 < (e^{-1} + e^{-3}) / (1 - e^{-2})^2$.
* `Papers.arxiv_2101_11542.exists_oddResidueKernel_gt`: existence of $x > 0$ violating the
  unshifted odd-parts bound $(e^{-x} + e^{-3x}) / (1 - e^{-2x})^2 \le 1 / (2 x^2)$.
* `Papers.arxiv_2101_11542.not_forall_oddResidueKernel_le`: refutation of the uniform upper bound
  $(e^{-x} + e^{-3x}) / (1 - e^{-2x})^2 \le 1 / (2 x^2)$ over all $x > 0$.
* `Papers.arxiv_2101_11542.sqrt_sub_le`: concave tangent inequality
  $\sqrt{n - u} \le \sqrt{n} - u / (2 \sqrt{n})$ for $0 \le u \le n$ and $n > 0$.
* `Papers.arxiv_2101_11542.summable_succ_inv_sq`: summability of $\sum_{k=0}^{\infty} 1/(k+1)^2$.
* `Papers.arxiv_2101_11542.tsum_succ_inv_sq`: Basel evaluation
  $\sum_{k=0}^{\infty} 1/(k+1)^2 = \pi^2 / 6$.
* `Papers.arxiv_2101_11542.tendsto_log_add_one_div_sqrt_atTop`: asymptotic vanishing
  $\log(n + 1) / \sqrt{n} \to 0$ as $n \to \infty$.

## Source correspondence

* Section 1, asymptotic deduction of Equation `(2)` from Theorem 1 (`main.tex`, lines 172–176):
  `tendsto_log_add_one_div_sqrt_atTop`.
* Section 2, Equation `(3)` (``, `main.tex`, lines 186–194), single-progression
  generating-series evaluation on $A_r^+ = \{r + m, r + 2m, \dots\}$:
  `hasSum_shiftedSingleResidue_term`, `summable_shiftedSingleResidue_term`,
  `tsum_shiftedSingleResidue_term`.
* Section 2, Equation `(4)` (``, `main.tex`, lines 195–214), hyperbolic kernel inequality
  and derivative-monotonicity bound on $(r + m) e^{-r x} - r e^{-(m + r) x}$:
  `lt_exp_half_sub_exp_neg_half`, `exp_neg_div_one_sub_exp_neg_sq_eq`,
  `exp_neg_div_one_sub_exp_neg_sq_lt`, `hasDerivAt_shiftedResidueNum`,
  `shiftedResidueNum_deriv_nonpos`, `shiftedResidueNum_nonneg`, `shiftedResidueNum_le`,
  `shiftedResidueKernel_le`.
* Section 2, inductive completion of the proof of Theorem 1 (`main.tex`, lines 234–241),
  square-root linear upper bound and Basel series identity:
  `sqrt_sub_le`, `summable_succ_inv_sq`, `tsum_succ_inv_sq`.
* Section 2, concluding paragraph *Bounding $p_{A^+}(n)$ vs. bounding $p_A(n)$* (`main.tex`,
  lines 243–248), failure of $(e^{-x} + e^{-3x}) / (1 - e^{-2x})^2 \le 1 / (2 x^2)$ for unshifted
  odd integers: `oddResidueKernel_one_gt`, `exists_oddResidueKernel_gt`,
  `not_forall_oddResidueKernel_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11542

/-! ### Single-Progression Geometric-Derivative Series -/

/-- Closed-form `HasSum` evaluation of the weighted progression series
$\sum_{k=0}^{\infty} (r + (k + 1)m) t^{r + (k + 1)m}$ for $m \ge 1$ and $0 < t < 1$. -/
theorem hasSum_shiftedSingleResidue_term {m r : ℕ} {t : ℝ} (hm : 1 ≤ m) (ht0 : 0 < t)
    (ht1 : t < 1) :
    HasSum (fun k : ℕ ↦ ((r + (k + 1) * m : ℕ) : ℝ) * t ^ (r + (k + 1) * m))
      (((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2) := by
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let u : ℝ := t ^ m
  have hu0 : 0 < u := pow_pos ht0 m
  have hu1 : u < 1 := pow_lt_one₀ ht0.le ht1 hm_ne
  have hu_norm : ‖u‖ < 1 := by rwa [Real.norm_of_nonneg hu0.le]
  have h_sub_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  have h_geom : HasSum (fun k : ℕ ↦ u ^ k) (1 - u)⁻¹ :=
    hasSum_geometric_of_lt_one hu0.le hu1
  have h_deriv : HasSum (fun k : ℕ ↦ (k : ℝ) * u ^ k) (u / (1 - u) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hu_norm
  have h_comb :=
    (h_geom.mul_left ((r + m : ℝ) * t ^ (r + m))).add
      (h_deriv.mul_left ((m : ℝ) * t ^ (r + m)))
  have hval :
      (r + m : ℝ) * t ^ (r + m) * (1 - u)⁻¹ + (m : ℝ) * t ^ (r + m) * (u / (1 - u) ^ 2) =
        ((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2 := by
    have hexp2 : t ^ (2 * m + r) = t ^ (r + m) * u := by
      dsimp [u]
      rw [← pow_add]
      exact congrArg (t ^ ·) (by ring)
    rw [hexp2]
    change (r + m : ℝ) * t ^ (r + m) * (1 - u)⁻¹ + (m : ℝ) * t ^ (r + m) * (u / (1 - u) ^ 2) =
      ((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * (t ^ (r + m) * u)) / (1 - u) ^ 2
    field_simp [h_sub_ne]
    ring
  rw [hval] at h_comb
  refine h_comb.congr_fun fun k ↦ ?_
  dsimp [u]
  have hexp : r + (k + 1) * m = (r + m) + m * k := by ring
  rw [hexp, pow_add, pow_mul]
  push_cast
  ring

/-- Summability of $\sum_{k=0}^{\infty} (r + (k + 1)m) t^{r + (k + 1)m}$ for $m \ge 1$ and
$0 < t < 1$. -/
theorem summable_shiftedSingleResidue_term {m r : ℕ} {t : ℝ} (hm : 1 ≤ m) (ht0 : 0 < t)
    (ht1 : t < 1) :
    Summable (fun k : ℕ ↦ ((r + (k + 1) * m : ℕ) : ℝ) * t ^ (r + (k + 1) * m)) :=
  (hasSum_shiftedSingleResidue_term hm ht0 ht1).summable

/-- Exact `tsum` formula for $\sum_{k=0}^{\infty} (r + (k + 1)m) t^{r + (k + 1)m}$ when $m \ge 1$
and $0 < t < 1$. -/
theorem tsum_shiftedSingleResidue_term {m r : ℕ} {t : ℝ} (hm : 1 ≤ m) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (∑' k : ℕ, ((r + (k + 1) * m : ℕ) : ℝ) * t ^ (r + (k + 1) * m)) =
      ((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2 :=
  (hasSum_shiftedSingleResidue_term hm ht0 ht1).tsum_eq

/-! ### Hyperbolic and Exponential Kernel Bounds -/

/-- For every $x > 0$, $x < e^{x/2} - e^{-x/2}$. -/
theorem lt_exp_half_sub_exp_neg_half {x : ℝ} (hx : 0 < x) :
    x < Real.exp (x / 2) - Real.exp (-(x / 2)) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (Real.exp y + Real.exp (-y) - 2) y := by
    intro y
    have h1 : HasDerivAt Real.exp (Real.exp y) y := Real.hasDerivAt_exp y
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (Real.exp (-y) * (-1)) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have h3 : HasDerivAt (fun z : ℝ ↦ 2 * z) (2 * 1) y := (hasDerivAt_id y).const_mul 2
    exact (h1.sub h2 |>.sub h3).congr_deriv (by ring)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun y ↦ (hf_deriv y).continuousAt).continuousOn
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hf_cont
      (fun y _ ↦ (hf_deriv y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    have hprod : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : Real.exp y + Real.exp (-y) - 2 = Real.exp (-y) * (Real.exp y - 1) ^ 2 := by
      linear_combination -(Real.exp y - 2) * hprod
    rw [hsq]
    have hexp_gt : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
    exact mul_pos (Real.exp_pos (-y)) (sq_pos_of_pos (sub_pos.mpr hexp_gt))
  have h0_lt : f 0 < f (x / 2) :=
    hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (half_pos hx).le) (half_pos hx)
  dsimp [f] at h0_lt
  linarith [Real.exp_zero]

/-- Algebraic identity rewriting $e^{-x} / (1 - e^{-x})^2$ as $1 / (e^{x/2} - e^{-x/2})^2$ for
every real $x$. -/
theorem exp_neg_div_one_sub_exp_neg_sq_eq (x : ℝ) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 =
      1 / (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
  have h1 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hsub : 1 - Real.exp (-x) =
      Real.exp (-(x / 2)) * (Real.exp (x / 2) - Real.exp (-(x / 2))) := by
    linear_combination -h1 + h2
  have hsq : (1 - Real.exp (-x)) ^ 2 =
      Real.exp (-x) * (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
    rw [hsub, mul_pow, sq, h2]
  rw [hsq]
  simpa using mul_div_mul_left (1 : ℝ) ((Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2)
    (Real.exp_ne_zero (-x))

/-- For every $x > 0$, $e^{-x} / (1 - e^{-x})^2 < 1 / x^2$. -/
theorem exp_neg_div_one_sub_exp_neg_sq_lt {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 < 1 / x ^ 2 := by
  rw [exp_neg_div_one_sub_exp_neg_sq_eq x]
  have hlt : x < Real.exp (x / 2) - Real.exp (-(x / 2)) := lt_exp_half_sub_exp_neg_half hx
  have hsq : x ^ 2 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 :=
    pow_lt_pow_left₀ hlt hx.le two_ne_zero
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hx) hsq

/-! ### Derivative Monotonicity and Shifted-Residue Kernel Bound -/

/-- Derivative formula for $y \mapsto (r + m) e^{-r y} - r e^{-(m + r) y}$. -/
theorem hasDerivAt_shiftedResidueNum (m r : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦
        (r + m : ℝ) * Real.exp (-(r : ℝ) * y) - (r : ℝ) * Real.exp (-((m + r : ℝ) * y)))
      ((r : ℝ) * (r + m : ℝ) * (Real.exp (-((m + r : ℝ) * x)) - Real.exp (-(r : ℝ) * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(r : ℝ) * y) (-(r : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (-(r : ℝ))
  have h2 : HasDerivAt (fun y : ℝ ↦ -((m + r : ℝ) * y)) (-((m + r : ℝ) * 1)) x :=
    ((hasDerivAt_id x).const_mul (m + r : ℝ)).neg
  have he1 : HasDerivAt (fun y : ℝ ↦ (r + m : ℝ) * Real.exp (-(r : ℝ) * y))
      ((r + m : ℝ) * (Real.exp (-(r : ℝ) * x) * (-(r : ℝ) * 1))) x :=
    ((Real.hasDerivAt_exp _).comp x h1).const_mul (r + m : ℝ)
  have he2 : HasDerivAt (fun y : ℝ ↦ (r : ℝ) * Real.exp (-((m + r : ℝ) * y)))
      ((r : ℝ) * (Real.exp (-((m + r : ℝ) * x)) * (-((m + r : ℝ) * 1)))) x :=
    ((Real.hasDerivAt_exp _).comp x h2).const_mul (r : ℝ)
  exact (he1.sub he2).congr_deriv (by ring)

/-- For all natural numbers $m, r$ and $x \ge 0$, the derivative
$r (r + m) (e^{-(m + r) x} - e^{-r x})$ is nonpositive. -/
theorem shiftedResidueNum_deriv_nonpos (m r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (r : ℝ) * (r + m : ℝ) * (Real.exp (-((m + r : ℝ) * x)) - Real.exp (-(r : ℝ) * x)) ≤ 0 := by
  have hexp : Real.exp (-((m + r : ℝ) * x)) ≤ Real.exp (-(r : ℝ) * x) := by
    apply Real.exp_le_exp.mpr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hexp)

/-- For all natural numbers $m, r$ and $x \ge 0$,
$0 \le (r + m) e^{-r x} - r e^{-(m + r) x}$. -/
theorem shiftedResidueNum_nonneg (m r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (r + m : ℝ) * Real.exp (-(r : ℝ) * x) - (r : ℝ) * Real.exp (-((m + r : ℝ) * x)) := by
  have hexp : Real.exp (-((m + r : ℝ) * x)) ≤ Real.exp (-(r : ℝ) * x) := by
    apply Real.exp_le_exp.mpr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hcoef : (r : ℝ) ≤ (r + m : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hmul : (r : ℝ) * Real.exp (-((m + r : ℝ) * x)) ≤ (r + m : ℝ) * Real.exp (-(r : ℝ) * x) :=
    mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
  exact sub_nonneg.mpr hmul

/-- For all natural numbers $m, r$ and $x \ge 0$,
$(r + m) e^{-r x} - r e^{-(m + r) x} \le m$. -/
theorem shiftedResidueNum_le (m r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (r + m : ℝ) * Real.exp (-(r : ℝ) * x) - (r : ℝ) * Real.exp (-((m + r : ℝ) * x)) ≤ (m : ℝ) := by
  let g : ℝ → ℝ := fun y ↦
    (r + m : ℝ) * Real.exp (-(r : ℝ) * y) - (r : ℝ) * Real.exp (-((m + r : ℝ) * y))
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_shiftedResidueNum m r y).continuousAt).continuousOn
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont
      (fun y _ ↦ (hasDerivAt_shiftedResidueNum m r y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    exact shiftedResidueNum_deriv_nonpos m r hy.le
  have hle : g x ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at hle
  simpa using hle

/-- Single-residue shifted exponential kernel bound: for $r < m$ and $x > 0$,
$((r + m) e^{-(r + m) x} - r e^{-(2m + r) x}) / (1 - e^{-m x})^2 \le 1 / (m x^2)$. -/
theorem shiftedResidueKernel_le {m r : ℕ} (hr : r < m) {x : ℝ} (hx : 0 < x) :
    ((r + m : ℝ) * Real.exp (-((r + m : ℝ) * x)) -
        (r : ℝ) * Real.exp (-((2 * m + r : ℝ) * x))) /
        (1 - Real.exp (-((m : ℝ) * x))) ^ 2 ≤
      1 / ((m : ℝ) * x ^ 2) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hmx : 0 < (m : ℝ) * x := mul_pos hm_pos hx
  have he1 :
      Real.exp (-((r + m : ℝ) * x)) = Real.exp (-(r : ℝ) * x) * Real.exp (-((m : ℝ) * x)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have he2 :
      Real.exp (-((2 * m + r : ℝ) * x)) =
        Real.exp (-((m + r : ℝ) * x)) * Real.exp (-((m : ℝ) * x)) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hfactor :
      ((r + m : ℝ) * Real.exp (-((r + m : ℝ) * x)) -
          (r : ℝ) * Real.exp (-((2 * m + r : ℝ) * x))) /
          (1 - Real.exp (-((m : ℝ) * x))) ^ 2 =
        ((r + m : ℝ) * Real.exp (-(r : ℝ) * x) - (r : ℝ) * Real.exp (-((m + r : ℝ) * x))) *
          (Real.exp (-((m : ℝ) * x)) / (1 - Real.exp (-((m : ℝ) * x))) ^ 2) := by
    rw [he1, he2]
    ring
  rw [hfactor]
  have hnum_le :
      (r + m : ℝ) * Real.exp (-(r : ℝ) * x) -
        (r : ℝ) * Real.exp (-((m + r : ℝ) * x)) ≤ (m : ℝ) :=
    shiftedResidueNum_le m r hx.le
  have hker_le :
      Real.exp (-((m : ℝ) * x)) / (1 - Real.exp (-((m : ℝ) * x))) ^ 2 ≤ 1 / ((m : ℝ) * x) ^ 2 :=
    (exp_neg_div_one_sub_exp_neg_sq_lt hmx).le
  have hker_nonneg : 0 ≤ Real.exp (-((m : ℝ) * x)) / (1 - Real.exp (-((m : ℝ) * x))) ^ 2 := by
    positivity
  calc
    ((r + m : ℝ) * Real.exp (-(r : ℝ) * x) - (r : ℝ) * Real.exp (-((m + r : ℝ) * x))) *
        (Real.exp (-((m : ℝ) * x)) / (1 - Real.exp (-((m : ℝ) * x))) ^ 2) ≤
        (m : ℝ) * (1 / ((m : ℝ) * x) ^ 2) :=
      mul_le_mul hnum_le hker_le hker_nonneg (by positivity)
    _ = 1 / ((m : ℝ) * x ^ 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hx_ne : x ≠ 0 := hx.ne'
      field_simp [hm_ne, hx_ne]

/-! ### Sharpness Counterexample for Unshifted Odd Parts -/

/-- Explicit evaluation at $x = 1$ showing that the unshifted odd-residue kernel exceeds
$1 / (2 \cdot 1^2) = 1 / 2$. -/
theorem oddResidueKernel_one_gt :
    1 / (2 * (1 : ℝ) ^ 2) < (Real.exp (-1) + Real.exp (-3)) / (1 - Real.exp (-2)) ^ 2 := by
  let e : ℝ := Real.exp 1
  have he_gt : 2.718 < e := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : e < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_eq : Real.exp 2 = e ^ 2 := by
    dsimp [e]
    rw [sq, ← Real.exp_add]
    norm_num
  have he3_eq : Real.exp 3 = e ^ 3 := by
    dsimp [e]
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have he4_eq : (Real.exp 2) ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hnum : (Real.exp (-1) + Real.exp (-3)) * (Real.exp 2) ^ 2 = e ^ 3 + e := by
    rw [he4_eq, add_mul, ← Real.exp_add, ← Real.exp_add]
    norm_num
    rw [he3_eq]
  have hden_sub : (1 - Real.exp (-2)) * Real.exp 2 = e ^ 2 - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    norm_num
    rw [he2_eq]
  have hden : (1 - Real.exp (-2)) ^ 2 * (Real.exp 2) ^ 2 = (e ^ 2 - 1) ^ 2 := by
    rw [← mul_pow, hden_sub]
  have hfrac : (Real.exp (-1) + Real.exp (-3)) / (1 - Real.exp (-2)) ^ 2 =
      (e ^ 3 + e) / (e ^ 2 - 1) ^ 2 := by
    have h4_ne : (Real.exp 2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_ne_zero 2)
    rw [← mul_div_mul_right (Real.exp (-1) + Real.exp (-3)) ((1 - Real.exp (-2)) ^ 2) h4_ne,
      hnum, hden]
  rw [hfrac]
  have hs_gt : 7.38 < e ^ 2 := by nlinarith
  have hs_lt : e ^ 2 < 7.40 := by nlinarith
  have hden_pos : 0 < (e ^ 2 - 1) ^ 2 := by
    have : 0 < e ^ 2 - 1 := by linarith
    exact sq_pos_of_pos this
  rw [div_lt_div_iff₀ (by positivity) hden_pos]
  let s : ℝ := e ^ 2
  have hs_def : s = e ^ 2 := rfl
  have hpoly : (s - 1) ^ 2 < (e * s + e) * 2 := by nlinarith
  calc
    1 * (e ^ 2 - 1) ^ 2 = (s - 1) ^ 2 := by rw [one_mul, hs_def]
    _ < (e * s + e) * 2 := hpoly
    _ = (e ^ 3 + e) * (2 * (1 : ℝ) ^ 2) := by
      rw [hs_def]
      ring

/-- There exists $x > 0$ for which the unshifted odd-residue kernel exceeds $1 / (2 x^2)$. -/
theorem exists_oddResidueKernel_gt :
    ∃ x : ℝ, 0 < x ∧
      1 / (2 * x ^ 2) < (Real.exp (-x) + Real.exp (-3 * x)) / (1 - Real.exp (-2 * x)) ^ 2 := by
  refine ⟨1, one_pos, ?_⟩
  simpa using oddResidueKernel_one_gt

/-- The inequality $(e^{-x} + e^{-3x}) / (1 - e^{-2x})^2 \le 1 / (2 x^2)$ does not hold for all
$x > 0$. -/
theorem not_forall_oddResidueKernel_le :
    ¬ ∀ x : ℝ, 0 < x →
      (Real.exp (-x) + Real.exp (-3 * x)) / (1 - Real.exp (-2 * x)) ^ 2 ≤ 1 / (2 * x ^ 2) := by
  intro h
  obtain ⟨x, hx, hgt⟩ := exists_oddResidueKernel_gt
  exact (h x hx).not_gt hgt

/-! ### Square-Root Concavity, Basel Tail Sum, and Asymptotic Ratio -/

/-- Concave tangent-line upper bound $\sqrt{n - u} \le \sqrt{n} - u / (2 \sqrt{n})$ for $n > 0$ and
$0 \le u \le n$. -/
theorem sqrt_sub_le {n u : ℝ} (hn : 0 < n) (hu0 : 0 ≤ u) (hun : u ≤ n) :
    Real.sqrt (n - u) ≤ Real.sqrt n - u / (2 * Real.sqrt n) := by
  let s : ℝ := Real.sqrt n
  let t : ℝ := Real.sqrt (n - u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn
  have ht_le_s : t ≤ s := Real.sqrt_le_sqrt (sub_le_self n hu0)
  have hu_eq : u = (s - t) * (s + t) := by
    have hs2 : s ^ 2 = n := Real.sq_sqrt hn.le
    have ht2 : t ^ 2 = n - u := Real.sq_sqrt (sub_nonneg.mpr hun)
    linear_combination -hs2 + ht2
  have hu_le : u ≤ (s - t) * (2 * s) := by
    rw [hu_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht_le_s)
  have hdiv : u / (2 * s) ≤ s - t := (div_le_iff₀ (mul_pos two_pos hs_pos)).mpr hu_le
  dsimp [s, t] at hdiv
  linarith

/-- Summability of the shifted reciprocal-square series $\sum_{k=0}^{\infty} 1 / (k + 1)^2$. -/
theorem summable_succ_inv_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  hasSum_zeta_two.summable.comp_injective (add_left_injective 1)

/-- Basel series evaluation $\sum_{k=0}^{\infty} 1 / (k + 1)^2 = \pi^2 / 6$. -/
theorem tsum_succ_inv_sq : (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have hsum : (∑' n : ℕ, 1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at hsum
  simpa using hsum

/-- The ratio $\log(n + 1) / \sqrt{n}$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_log_add_one_div_sqrt_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ)) Filter.atTop
      (nhds 0) := by
  have h_rpow :
      Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h_sqrt : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using h_rpow
  have h_shift :
      Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1))
        Filter.atTop (nhds 0) :=
    h_sqrt.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have h_upper :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt 2 * (Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
    simpa using h_shift.const_mul (Real.sqrt 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hsq_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ hsq_pos hsq1_pos).mpr (by nlinarith [hlog, hsq_le])

end Papers.arxiv_2101_11542
