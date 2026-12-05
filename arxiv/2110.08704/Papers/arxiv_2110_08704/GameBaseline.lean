module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Zhang, Shamik Sarkar, Arupjyoti
   Bhuyan, Sneha Kumar Kasera, Mingyue Ji, "A Q-Learning-based Approach for Distributed Beam
   Scheduling in mmWave Networks", arXiv:2110.08704 (v1), https://arxiv.org/abs/2110.08704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2110_08704.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Game-Theoretic Baseline Power Allocation, Nash Convergence, and Overlapping-Beam Suboptimality

This module formalizes under standard Lean axioms the non-cooperative game-theoretic (GT)
baseline power allocation scheme for distributed millimeter-wave (mmWave) beam scheduling, its
best-response and pure Nash equilibrium theory, Banach contraction convergence of parallel
water-filling updates under weak inter-cell interference, and the greedy full-power social
suboptimality phenomenon under strong overlapping beams.

## Main declarations

* `Papers.arxiv_2110_08704.euclidProj`, `Papers.arxiv_2110_08704.gtBestResponsePower`, and
  `Papers.arxiv_2110_08704.gtParallelStep`: Euclidean interval projection $[x]_a^b$, piecewise
  and variational characterizations, non-expansiveness (`abs_euclidProj_sub_le`), per-base-station
  clamped water-filling best-response power update, and parallel synchronous adaptation operator.
* `Papers.arxiv_2110_08704.strictConcaveOn_bsPayoff_slice`,
  `Papers.arxiv_2110_08704.isUniqueMaxOn_gtBestResponsePower`,
  `Papers.arxiv_2110_08704.isBestResponseOn_bsPayoff_iff_eq_gtBestResponsePower`, and
  `Papers.arxiv_2110_08704.isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq`: strict concavity
  of unilateral base-station payoff slices, unique constrained optimality of
  `gtBestResponsePower`, and exact fixed-point characterization of `GameTheory.IsNashEquilibriumOn`.
* `Papers.arxiv_2110_08704.abs_gtBestResponsePower_sub_le` and
  `Papers.arxiv_2110_08704.existsUnique_nashEquilibrium_and_tendsto_gtParallelStep`: coordinate
  affine-reciprocal Lipschitz bound and existence, uniqueness, and geometric supremum-norm
  convergence of parallel GT iterates to the pure Nash equilibrium under weak cross-link
  interference.
* `Papers.arxiv_2110_08704.isNashEquilibriumOn_pMax_of_beta_eq_zero`,
  `Papers.arxiv_2110_08704.gtBestResponsePower_eq_pMax_of_small_beta`,
  `Papers.arxiv_2110_08704.isNashEquilibriumOn_pMax_of_small_beta`,
  `Papers.arxiv_2110_08704.networkPayoff_fullPower_lt_two_log_two_sub`,
  `Papers.arxiv_2110_08704.unique_nashEquilibrium_and_suboptimal_iff_of_beta_eq_zero_colocated`,
  and `Papers.arxiv_2110_08704.unique_nashEquilibrium_and_suboptimal_of_small_beta_overlapping`:
  greedy full-power dominance at zero or small power penalty, network-payoff ceiling under
  overlapping beams, and strict superiority of quantized boundary single-BS transmission above the
  golden-ratio SNR threshold $(1 + \sqrt{5}) / 2$.

## Source correspondence

* `arXiv:2110.08704v1`, Section IV-B (`Baseline Scheme`),
  `\label{eq: GT update}`: Euclidean interval projection (`euclidProj`, `euclidProj_of_lt_left`,
  `euclidProj_of_gt_right`, `euclidProj_of_mem_Icc`), clamped best-response power update
  (`gtBestResponsePower`, `gtParallelStep`, `isUniqueMaxOn_gtBestResponsePower`,
  `isBestResponseOn_bsPayoff_iff_eq_gtBestResponsePower`), Nash equilibrium fixed-point theorem
  (`isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq`), and parallel iteration convergence to a
  unique Nash equilibrium (`abs_gtBestResponsePower_sub_le`,
  `existsUnique_nashEquilibrium_and_tendsto_gtParallelStep`).
* `arXiv:2110.08704v1`, Section III-B (`Why Q-learning?`) and
  Section IV-B (`Drawback of the GT power allocation`): greedy
  maximum-power equilibrium at $\beta_i = 0$ and small $\beta_i > 0$
  (`strictlyDominatesOn_pMax_of_beta_eq_zero`, `isNashEquilibriumOn_pMax_of_beta_eq_zero`,
  `gtBestResponsePower_eq_pMax_of_small_beta`, `isNashEquilibriumOn_pMax_of_small_beta`) and
  overlapping-beam social suboptimality relative to quantized $\{0, p^{\max}\}$ power selection
  (`networkPayoff_fullPower_lt_two_log_two_sub`,
  `unique_nashEquilibrium_and_suboptimal_iff_of_beta_eq_zero_colocated`,
  `networkPayoff_fullPower_lt_singleBS_of_two_le_snr`,
  `unique_nashEquilibrium_and_suboptimal_of_small_beta_overlapping`,
  `avgNetworkPayoff_const_fullPower_lt_singleBS`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08704

open Filter Real Set

/-! ### Euclidean Interval Projection and Parallel Best-Response Power Update -/

section EuclidProjAndGTUpdate

/-- Euclidean projection $[x]_a^b = \max(a, \min(b, x))$ clamping a real scalar `x` onto the
interval $[a, b]$. -/
def euclidProj (a b x : ℝ) : ℝ :=
  max a (min b x)

/-- Unfolding equation for `euclidProj`. -/
theorem euclidProj_def (a b x : ℝ) :
    euclidProj a b x = max a (min b x) := by
  rfl

/-- Lower-clamping branch of `euclidProj`: when $a \le b$ and $x < a$, $[x]_a^b = a$. -/
@[simp, grind =]
theorem euclidProj_of_lt_left {a b x : ℝ} (hab : a ≤ b) (hx : x < a) :
    euclidProj a b x = a := by
  rw [euclidProj_def, min_eq_right (hx.le.trans hab), max_eq_left hx.le]

/-- Non-strict lower-clamping rule for `euclidProj`: when $a \le b$ and $x \le a$, $[x]_a^b = a$. -/
theorem euclidProj_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    euclidProj a b x = a := by
  rw [euclidProj_def, min_eq_right (hx.trans hab), max_eq_left hx]

/-- Upper-clamping branch of `euclidProj`: when $a \le b$ and $b < x$, $[x]_a^b = b$. -/
@[simp, grind =]
theorem euclidProj_of_gt_right {a b x : ℝ} (hab : a ≤ b) (hx : b < x) :
    euclidProj a b x = b := by
  rw [euclidProj_def, min_eq_left hx.le, max_eq_right hab]

/-- Non-strict upper-clamping rule for `euclidProj`: when $a \le b$ and $b \le x$, $[x]_a^b = b$. -/
theorem euclidProj_of_ge_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    euclidProj a b x = b := by
  rw [euclidProj_def, min_eq_left hx, max_eq_right hab]

/-- Interior fixed-point branch of `euclidProj`: when $x \in [a, b]$, $[x]_a^b = x$. -/
@[simp, grind =]
theorem euclidProj_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    euclidProj a b x = x := by
  rw [euclidProj_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Three-branch piecewise representation of `euclidProj` when $a \le b$. -/
theorem euclidProj_eq_ite {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    euclidProj a b x = if x < a then a else if b < x then b else x := by
  split_ifs with hxa hbx
  · exact euclidProj_of_lt_left hab hxa
  · exact euclidProj_of_gt_right hab hbx
  · exact euclidProj_of_mem_Icc ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩

/-- Whenever $a \le b$, the Euclidean projection $[x]_a^b$ lies in $[a, b]$. -/
theorem euclidProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    euclidProj a b x ∈ Set.Icc a b := by
  rw [euclidProj_def]
  exact ⟨le_max_left a (min b x), max_le hab (min_le_left b x)⟩

/-- Whenever the lower bound `a` is nonnegative, `euclidProj a b x` is nonnegative. -/
theorem euclidProj_nonneg {a : ℝ} (ha : 0 ≤ a) (b x : ℝ) :
    0 ≤ euclidProj a b x :=
  ha.trans (le_max_left a (min b x))

/-- Idempotence of `euclidProj` on any valid interval $a \le b$. -/
theorem euclidProj_idem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    euclidProj a b (euclidProj a b x) = euclidProj a b x :=
  euclidProj_of_mem_Icc (euclidProj_mem_Icc hab x)

/-- Monotonicity of `euclidProj a b` with respect to its scalar argument. -/
theorem monotone_euclidProj (a b : ℝ) :
    Monotone (euclidProj a b) := by
  intro x y hxy
  rw [euclidProj_def, euclidProj_def]
  exact max_le_max_left a (min_le_min_left b hxy)

/-- Variational inequality for one-dimensional interval projection: for $a \le b$ and every
$y \in [a, b]$, $(x - [x]_a^b)(y - [x]_a^b) \le 0$. -/
theorem mul_sub_euclidProj_nonpos {a b : ℝ} (hab : a ≤ b) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc a b) :
    (x - euclidProj a b x) * (y - euclidProj a b x) ≤ 0 := by
  by_cases hxa : x < a
  · rw [euclidProj_of_lt_left hab hxa]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa.le) (sub_nonneg.mpr hy.1)
  · by_cases hbx : b < x
    · rw [euclidProj_of_gt_right hab hbx]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbx.le) (sub_nonpos.mpr hy.2)
    · rw [euclidProj_of_mem_Icc ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩, sub_self, zero_mul]

/-- Euclidean metric optimality of `euclidProj`: $[x]_a^b$ minimizes $|x - y|$ over
$y \in [a, b]$. -/
theorem abs_sub_euclidProj_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |x - euclidProj a b x| ≤ |x - y| := by
  have hab : a ≤ b := hy.1.trans hy.2
  have hvar := mul_sub_euclidProj_nonpos hab x hy
  have hsq : |x - euclidProj a b x| ^ 2 ≤ |x - y| ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (euclidProj a b x - y)]
  exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2

/-- Non-expansiveness ($1$-Lipschitz continuity) of `euclidProj a b`. -/
theorem abs_euclidProj_sub_le (a b x y : ℝ) :
    |euclidProj a b x - euclidProj a b y| ≤ |x - y| := by
  rw [euclidProj_def, euclidProj_def]
  have hxy1 : x - y ≤ |x - y| := le_abs_self (x - y)
  have hxy2 : y - x ≤ |x - y| := by linarith [neg_le_abs (x - y)]
  have hmin : min b x - min b y ≤ |x - y| ∧ min b y - min b x ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · rw [min_eq_left hbx, min_eq_left hby]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_left hbx, min_eq_right hyb]
      exact ⟨by linarith, by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_right hxb, min_eq_left hby]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith⟩
    · rw [min_eq_right hxb, min_eq_right hyb]
      exact ⟨hxy1, hxy2⟩
  rw [abs_sub_le_iff]
  rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
    exact hmin
  · rw [max_eq_right hax, max_eq_left hya]
    exact ⟨by linarith [hmin.1], by linarith [abs_nonneg (x - y)]⟩
  · rw [max_eq_left hxa, max_eq_right hay]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [hmin.2]⟩
  · rw [max_eq_left hxa, max_eq_left hya]
    exact ⟨by linarith [abs_nonneg (x - y)], by linarith [abs_nonneg (x - y)]⟩

variable {B U : Type*} [Fintype B]

/-- Game-theoretic best-response transmit power
$[\alpha_i W / \beta_i - g_{j_i, i}^{-1}]_0^{p_i^{\max}}$ of base station `i` against power
profile `p : B → ℝ` under block schedule `sched : B → U`. -/
noncomputable def gtBestResponsePower (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) : ℝ :=
  euclidProj 0 (pMax i) (α i * W / β i - (equivChannelGain p linkGain noisePow (sched i) i)⁻¹)

/-- Unfolding equation for `gtBestResponsePower`. -/
theorem gtBestResponsePower_def (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i p =
      euclidProj 0 (pMax i)
        (α i * W / β i - (equivChannelGain p linkGain noisePow (sched i) i)⁻¹) := by
  rfl

/-- Synchronous parallel best-response power adaptation operator mapping a transmit power profile
`p : B → ℝ` to the updated profile `fun i ↦ gtBestResponsePower ... i p`. -/
noncomputable def gtParallelStep (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (p : B → ℝ) : B → ℝ :=
  fun i ↦ gtBestResponsePower α β pMax W sched linkGain noisePow i p

/-- Unfolding equation for `gtParallelStep`. -/
theorem gtParallelStep_def (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (p : B → ℝ) :
    gtParallelStep α β pMax W sched linkGain noisePow p =
      fun i ↦ gtBestResponsePower α β pMax W sched linkGain noisePow i p := by
  rfl

/-- Coordinatewise evaluation of `gtParallelStep`. -/
@[simp, grind =]
theorem gtParallelStep_apply (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (p : B → ℝ) (i : B) :
    gtParallelStep α β pMax W sched linkGain noisePow p i =
      gtBestResponsePower α β pMax W sched linkGain noisePow i p := by
  rfl

/-- `gtBestResponsePower` is always nonnegative because its lower projection endpoint is $0$. -/
theorem gtBestResponsePower_nonneg (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    0 ≤ gtBestResponsePower α β pMax W sched linkGain noisePow i p :=
  euclidProj_nonneg le_rfl _ _

/-- When $0 \le p_i^{\max}$, `gtBestResponsePower` lies in the feasible power interval
$[0, p_i^{\max}]$. -/
theorem gtBestResponsePower_mem_Icc {pMax : B → ℝ} {i : B} (hpMax : 0 ≤ pMax i)
    (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (p : B → ℝ) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i p ∈ Set.Icc 0 (pMax i) :=
  euclidProj_mem_Icc hpMax _

/-- When $0 \le p_i^{\max}$ for every base station `i`, `gtParallelStep` maps any profile into the
feasible power box $\prod_i [0, p_i^{\max}]$. -/
theorem gtParallelStep_mem_Icc {pMax : B → ℝ} (hpMax : ∀ i, 0 ≤ pMax i)
    (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (p : B → ℝ) (i : B) :
    gtParallelStep α β pMax W sched linkGain noisePow p i ∈ Set.Icc 0 (pMax i) :=
  gtBestResponsePower_mem_Icc (hpMax i) α β W sched linkGain noisePow p

/-- `gtBestResponsePower` for base station `i` depends only on the transmit powers $p_\ell$ of
other base stations $\ell \ne i$. -/
theorem gtBestResponsePower_congr_other (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) {i : B} {p q : B → ℝ}
    (h : ∀ ℓ, ℓ ≠ i → p ℓ = q ℓ) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i p =
      gtBestResponsePower α β pMax W sched linkGain noisePow i q := by
  rw [gtBestResponsePower_def, gtBestResponsePower_def,
    equivChannelGain_congr_other linkGain noisePow (sched i) h]

/-- Own-power invariance of `gtBestResponsePower` under unilateral `Function.update`. -/
@[simp, grind =]
theorem gtBestResponsePower_update_self [DecidableEq B] (α β pMax : B → ℝ) (W : ℝ)
    (sched : B → U) (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) (x : ℝ) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i (Function.update p i x) =
      gtBestResponsePower α β pMax W sched linkGain noisePow i p :=
  gtBestResponsePower_congr_other α β pMax W sched linkGain noisePow
    fun _ hℓ ↦ Function.update_of_ne hℓ x p

/-- Competitive water-filling antitonicity: increasing interfering base stations' transmit powers
weakly decreases base station `i`'s best-response transmit power. -/
theorem gtBestResponsePower_anti_other (α β pMax : B → ℝ) (W : ℝ) (sched : B → U)
    {linkGain : U → B → ℝ} (noisePow : ℝ) {i : B} {p q : B → ℝ}
    (hpq : ∀ ℓ, ℓ ≠ i → p ℓ ≤ q ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : 0 < linkGain (sched i) i) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i q ≤
      gtBestResponsePower α β pMax W sched linkGain noisePow i p := by
  rw [gtBestResponsePower_def, gtBestResponsePower_def]
  apply monotone_euclidProj
  rw [inv_equivChannelGain_eq, inv_equivChannelGain_eq]
  have hI : interCellInterference p linkGain (sched i) i ≤
      interCellInterference q linkGain (sched i) i :=
    interCellInterference_mono_other hpq hg (sched i)
  have hdiv : (interCellInterference p linkGain (sched i) i + noisePow) / linkGain (sched i) i ≤
      (interCellInterference q linkGain (sched i) i + noisePow) / linkGain (sched i) i :=
    div_le_div_of_nonneg_right (add_le_add_left hI noisePow) hg_pos.le
  linarith

end EuclidProjAndGTUpdate

/-! ### Strict Concavity, Unique Best-Response Optimality, and Nash Equilibrium Fixed Points -/

section BestResponseAndNashEquilibrium

variable {B U : Type*} [Fintype B]

/-- Base station `i`'s unilateral payoff slice $x \mapsto R_i(p_{-i}, x)$ is strictly concave on
$[0, \infty)$ under positive throughput weight, bandwidth, direct link gain, and thermal noise. -/
theorem strictConcaveOn_bsPayoff_Ici [DecidableEq B] {α : B → ℝ} (β : B → ℝ) {W : ℝ}
    {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ} {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i) (hσ : 0 < noisePow)
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) :
    StrictConcaveOn ℝ (Set.Ici 0)
      (fun x ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i x)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  simp only [bsPayoff_update_self, smul_eq_mul]
  let g := equivChannelGain p linkGain noisePow (sched i) i
  have hg_eq : 0 < g := equivChannelGain_pos hp hg hg_pos hσ
  have hX : 0 < 1 + x * g := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx hg_eq.le)
  have hY : 0 < 1 + y * g := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy hg_eq.le)
  have hXY : 1 + x * g ≠ 1 + y * g := by
    intro heq
    exact hxy (mul_right_cancel₀ hg_eq.ne' (add_left_cancel heq))
  have hlin : u * (1 + x * g) + v * (1 + y * g) = 1 + (u * x + v * y) * g := by
    calc
      u * (1 + x * g) + v * (1 + y * g) = (u + v) + (u * x + v * y) * g := by ring
      _ = 1 + (u * x + v * y) * g := by rw [huv]
  have hlog : u * Real.log (1 + x * g) + v * Real.log (1 + y * g) <
      Real.log (1 + (u * x + v * y) * g) := by
    rw [← hlin]
    exact strictConcaveOn_log_Ioi.2 hX hY hXY hu hv huv
  have hmul := mul_lt_mul_of_pos_left hlog (mul_pos hα hW)
  linarith

/-- Base station `i`'s unilateral payoff slice $x \mapsto R_i(p_{-i}, x)$ is strictly concave on
the feasible power interval $[0, p_i^{\max}]$. -/
theorem strictConcaveOn_bsPayoff_slice [DecidableEq B] {α : B → ℝ} (β pMax : B → ℝ) {W : ℝ}
    {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ} {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i) (hσ : 0 < noisePow)
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) :
    StrictConcaveOn ℝ (Set.Icc 0 (pMax i))
      (fun x ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i x)) :=
  (strictConcaveOn_bsPayoff_Ici β hα hW hg_pos hσ hp hg).subset Set.Icc_subset_Ici_self
    (convex_Icc 0 (pMax i))

/-- Strict optimality of the projected water-filling point $x^* = [a / b - g^{-1}]_0^{p_{\max}}$
for the concave objective $x \mapsto a \log(1 + x g) - b x$ on $[0, p_{\max}]$. -/
private lemma log_sub_linear_lt_at_euclidProj {a b g pMax : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hpMax : 0 ≤ pMax) {x : ℝ} (hx : x ∈ Set.Icc 0 pMax)
    (hne : x ≠ euclidProj 0 pMax (a / b - g⁻¹)) :
    a * Real.log (1 + x * g) - b * x <
      a * Real.log (1 + euclidProj 0 pMax (a / b - g⁻¹) * g) -
        b * euclidProj 0 pMax (a / b - g⁻¹) := by
  let w := a / b - g⁻¹
  let xStar := euclidProj 0 pMax w
  have hxStar : xStar ∈ Set.Icc 0 pMax := euclidProj_mem_Icc hpMax w
  have h1x : 0 < 1 + x * g := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 hg.le)
  have h1s : 0 < 1 + xStar * g :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hxStar.1 hg.le)
  have hq_pos : 0 < (1 + x * g) / (1 + xStar * g) := div_pos h1x h1s
  have hq_ne : (1 + x * g) / (1 + xStar * g) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq h1s.ne']
    intro heq
    exact hne (mul_right_cancel₀ hg.ne' (add_left_cancel heq))
  have hsub1 : (1 + x * g) / (1 + xStar * g) - 1 = g * (x - xStar) / (1 + xStar * g) := by
    rw [div_sub_one h1s.ne']
    congr 1
    ring
  have hlog : Real.log (1 + x * g) - Real.log (1 + xStar * g) <
      g * (x - xStar) / (1 + xStar * g) := by
    rw [← Real.log_div h1x.ne' h1s.ne', ← hsub1]
    exact Real.log_lt_sub_one_of_pos hq_pos hq_ne
  have halog := mul_lt_mul_of_pos_left hlog ha
  have hw_ident : b * g * (w - xStar) = a * g - b * (1 + xStar * g) := by
    calc
      b * g * (w - xStar) = (b * (a / b)) * g - b * (g * g⁻¹) - b * g * xStar := by
        simp only [w]
        ring
      _ = a * g - b * 1 - b * g * xStar := by
        rw [mul_div_cancel₀ a hb.ne', mul_inv_cancel₀ hg.ne']
      _ = a * g - b * (1 + xStar * g) := by ring
  have hident : a * (g * (x - xStar) / (1 + xStar * g)) - b * (x - xStar) =
      b * g / (1 + xStar * g) * ((w - xStar) * (x - xStar)) := by
    calc
      a * (g * (x - xStar) / (1 + xStar * g)) - b * (x - xStar)
        = (a * g * (x - xStar) - b * (x - xStar) * (1 + xStar * g)) / (1 + xStar * g) := by
          rw [mul_div_assoc', ← mul_assoc a g, sub_div, mul_div_cancel_right₀ _ h1s.ne']
      _ = (a * g - b * (1 + xStar * g)) * (x - xStar) / (1 + xStar * g) := by
          congr 1
          ring
      _ = b * g * (w - xStar) * (x - xStar) / (1 + xStar * g) := by rw [← hw_ident]
      _ = b * g / (1 + xStar * g) * ((w - xStar) * (x - xStar)) := by ring
  have hvar : (w - xStar) * (x - xStar) ≤ 0 := mul_sub_euclidProj_nonpos hpMax w hx
  have hcoef : 0 ≤ b * g / (1 + xStar * g) := (div_pos (mul_pos hb hg) h1s).le
  have hrhs : a * (g * (x - xStar) / (1 + xStar * g)) - b * (x - xStar) ≤ 0 := by
    rw [hident]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hvar
  linarith

/-- Unique constrained optimality of `gtBestResponsePower`: for positive $\alpha_i, \beta_i, W$,
noise power, and direct link gain, `gtBestResponsePower` belongs to $[0, p_i^{\max}]$ and strictly
maximizes base station `i`'s unilateral payoff over $[0, p_i^{\max}]$. -/
theorem isUniqueMaxOn_gtBestResponsePower [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hβ : 0 < β i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i)
    (hσ : 0 < noisePow) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hpMax : 0 ≤ pMax i) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i p ∈ Set.Icc 0 (pMax i) ∧
      ∀ x ∈ Set.Icc 0 (pMax i),
        x ≠ gtBestResponsePower α β pMax W sched linkGain noisePow i p →
          bsPayoff α β W sched linkGain noisePow i (Function.update p i x) <
            bsPayoff α β W sched linkGain noisePow i
              (Function.update p i
                (gtBestResponsePower α β pMax W sched linkGain noisePow i p)) := by
  refine ⟨gtBestResponsePower_mem_Icc hpMax α β W sched linkGain noisePow p, ?_⟩
  intro x hx hne
  rw [bsPayoff_update_self, bsPayoff_update_self, gtBestResponsePower_def]
  exact log_sub_linear_lt_at_euclidProj (mul_pos hα hW) hβ
    (equivChannelGain_pos hp hg hg_pos hσ) hpMax hx hne

/-- `gtBestResponsePower` attains the maximum of base station `i`'s payoff slice over
$[0, p_i^{\max}]$. -/
theorem isMaxOn_gtBestResponsePower [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hβ : 0 < β i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i)
    (hσ : 0 < noisePow) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hpMax : 0 ≤ pMax i) :
    IsMaxOn (fun x ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i x))
      (Set.Icc 0 (pMax i)) (gtBestResponsePower α β pMax W sched linkGain noisePow i p) := by
  rw [isMaxOn_iff]
  intro x hx
  by_cases hne : x = gtBestResponsePower α β pMax W sched linkGain noisePow i p
  · rw [hne]
  · exact ((isUniqueMaxOn_gtBestResponsePower hα hβ hW hg_pos hσ hp hg hpMax).2 x hx hne).le

/-- Exact characterization of constrained best responses for `bsPayoff`: a transmit power `y` is a
best response for base station `i` on $[0, p_i^{\max}]$ if and only if it equals
`gtBestResponsePower`. -/
theorem isBestResponseOn_bsPayoff_iff [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hβ : 0 < β i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i)
    (hσ : 0 < noisePow) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hpMax : 0 ≤ pMax i) (y : ℝ) :
    GameTheory.IsBestResponseOn (fun k ↦ Set.Icc 0 (pMax k))
        (bsPayoff α β W sched linkGain noisePow) i p y ↔
      y = gtBestResponsePower α β pMax W sched linkGain noisePow i p := by
  rw [GameTheory.isBestResponseOn_iff]
  have huniq := isUniqueMaxOn_gtBestResponsePower hα hβ hW hg_pos hσ hp hg hpMax
  constructor
  · rintro ⟨hy, hle⟩
    by_contra hne
    exact not_lt_of_ge (hle _ huniq.1) (huniq.2 y hy hne)
  · rintro rfl
    refine ⟨huniq.1, fun z hz ↦ ?_⟩
    by_cases hne : z = gtBestResponsePower α β pMax W sched linkGain noisePow i p
    · rw [hne]
    · exact (huniq.2 z hz hne).le

/-- Self-action best-response characterization: base station `i`'s current power `p i` is a
constrained best response to `p` on $\prod_k [0, p_k^{\max}]$ if and only if
$p_i = \mathrm{gtBestResponsePower}_i(p)$. -/
theorem isBestResponseOn_bsPayoff_iff_eq_gtBestResponsePower [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ}
    (hα : 0 < α i) (hβ : 0 < β i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i)
    (hσ : 0 < noisePow) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hpMax : 0 ≤ pMax i) :
    GameTheory.IsBestResponseOn (fun k ↦ Set.Icc 0 (pMax k))
        (bsPayoff α β W sched linkGain noisePow) i p (p i) ↔
      p i = gtBestResponsePower α β pMax W sched linkGain noisePow i p :=
  isBestResponseOn_bsPayoff_iff hα hβ hW hg_pos hσ hp hg hpMax (p i)

/-- Nash equilibrium fixed-point characterization: a power profile `p : B → ℝ` is a pure Nash
equilibrium on $\prod_i [0, p_i^{\max}]$ if and only if every coordinate lies in $[0, p_i^{\max}]$
and `gtParallelStep` fixes `p`. -/
theorem isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) (p : B → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) p ↔
      (∀ i, p i ∈ Set.Icc 0 (pMax i)) ∧
        gtParallelStep α β pMax W sched linkGain noisePow p = p := by
  constructor
  · intro hne
    have hmem : ∀ i, p i ∈ Set.Icc 0 (pMax i) := hne.mem
    have hp : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hmem ℓ).1
    refine ⟨hmem, funext fun i ↦ ?_⟩
    have hbr := GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hne i
    exact ((isBestResponseOn_bsPayoff_iff_eq_gtBestResponsePower
      (hα i) (hβ i) hW (hg_pos i) hσ hp hg (hpMax i)).mp hbr).symm
  · rintro ⟨hmem, hfix⟩
    have hp : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hmem ℓ).1
    rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
    intro i
    rw [isBestResponseOn_bsPayoff_iff_eq_gtBestResponsePower
      (hα i) (hβ i) hW (hg_pos i) hσ hp hg (hpMax i)]
    exact (congrFun hfix i).symm

/-- Unconstrained fixed-point form: because `gtParallelStep` automatically maps every profile into
$\prod_i [0, p_i^{\max}]$, `p` is a constrained Nash equilibrium if and only if `p` is a fixed
point of `gtParallelStep`. -/
theorem isNashEquilibriumOn_bsPayoff_iff_isFixedPt_gtParallelStep [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) (p : B → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) p ↔
      Function.IsFixedPt (gtParallelStep α β pMax W sched linkGain noisePow) p := by
  rw [isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq hα hβ hW hσ hpMax hg hg_pos,
    Function.IsFixedPt, and_iff_right_iff_imp]
  intro hfix i
  rw [← hfix]
  exact gtParallelStep_mem_Icc hpMax α β W sched linkGain noisePow p i

end BestResponseAndNashEquilibrium

/-! ### Contraction Property and Geometric Convergence Under Weak Interference -/

section ContractionAndConvergence

variable {B U : Type*} [Fintype B]

/-- Coordinatewise affine-reciprocal Lipschitz bound for `gtBestResponsePower`: perturbations in
opponent powers scale at most by the cross-to-direct channel gain ratios
$G_{j_i, \ell} / G_{j_i, i}$. -/
theorem abs_gtBestResponsePower_sub_le
    (α β pMax : B → ℝ) (W : ℝ) (sched : B → U) {linkGain : U → B → ℝ} (noisePow : ℝ)
    {i : B} (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hg_pos : 0 < linkGain (sched i) i)
    (p q : B → ℝ) :
    |gtBestResponsePower α β pMax W sched linkGain noisePow i p -
        gtBestResponsePower α β pMax W sched linkGain noisePow i q| ≤
      (by
        classical
        exact ∑ ℓ ∈ Finset.univ.erase i,
          (linkGain (sched i) ℓ / linkGain (sched i) i) * |p ℓ - q ℓ|) := by
  classical
  rw [gtBestResponsePower_def, gtBestResponsePower_def]
  calc
    |euclidProj 0 (pMax i)
          (α i * W / β i - (equivChannelGain p linkGain noisePow (sched i) i)⁻¹) -
        euclidProj 0 (pMax i)
          (α i * W / β i - (equivChannelGain q linkGain noisePow (sched i) i)⁻¹)|
      ≤ |(α i * W / β i - (equivChannelGain p linkGain noisePow (sched i) i)⁻¹) -
          (α i * W / β i - (equivChannelGain q linkGain noisePow (sched i) i)⁻¹)| :=
        abs_euclidProj_sub_le _ _ _ _
    _ = |(equivChannelGain p linkGain noisePow (sched i) i)⁻¹ -
          (equivChannelGain q linkGain noisePow (sched i) i)⁻¹| := by
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
    _ = |(interCellInterference p linkGain (sched i) i -
          interCellInterference q linkGain (sched i) i) / linkGain (sched i) i| := by
        rw [inv_equivChannelGain_sub_inv_equivChannelGain]
    _ = |∑ ℓ ∈ Finset.univ.erase i, (p ℓ - q ℓ) * linkGain (sched i) ℓ| /
          linkGain (sched i) i := by
        rw [abs_div, abs_of_pos hg_pos, interCellInterference_def, interCellInterference_def,
          ← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
    _ ≤ (∑ ℓ ∈ Finset.univ.erase i, |(p ℓ - q ℓ) * linkGain (sched i) ℓ|) /
          linkGain (sched i) i :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hg_pos.le
    _ = ∑ ℓ ∈ Finset.univ.erase i,
          (linkGain (sched i) ℓ / linkGain (sched i) i) * |p ℓ - q ℓ| := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hg (sched i) ℓ)]
        ring

/-- Supremum-norm Lipschitz bound for `gtParallelStep` when every base station's aggregate
cross-to-direct link gain ratio is bounded by $\kappa$. -/
theorem norm_gtParallelStep_sub_le
    (α β pMax : B → ℝ) (W : ℝ) (sched : B → U) {linkGain : U → B → ℝ} (noisePow : ℝ)
    {κ : NNReal} (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hg_pos : ∀ i, 0 < linkGain (sched i) i)
    (hsum : ∀ i : B,
      (by
        classical
        exact ∑ ℓ ∈ Finset.univ.erase i,
          linkGain (sched i) ℓ / linkGain (sched i) i) ≤ (κ : ℝ))
    (p q : B → ℝ) :
    ‖gtParallelStep α β pMax W sched linkGain noisePow p -
        gtParallelStep α β pMax W sched linkGain noisePow q‖ ≤ (κ : ℝ) * ‖p - q‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg κ.coe_nonneg (norm_nonneg (p - q)))).mpr fun i ↦ ?_
  simp only [Pi.sub_apply, gtParallelStep_apply, Real.norm_eq_abs]
  calc
    |gtBestResponsePower α β pMax W sched linkGain noisePow i p -
        gtBestResponsePower α β pMax W sched linkGain noisePow i q|
      ≤ ∑ ℓ ∈ Finset.univ.erase i,
          (linkGain (sched i) ℓ / linkGain (sched i) i) * |p ℓ - q ℓ| :=
        abs_gtBestResponsePower_sub_le α β pMax W sched noisePow hg (hg_pos i) p q
    _ ≤ ∑ ℓ ∈ Finset.univ.erase i,
          (linkGain (sched i) ℓ / linkGain (sched i) i) * ‖p - q‖ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hratio : 0 ≤ linkGain (sched i) ℓ / linkGain (sched i) i :=
          div_nonneg (hg (sched i) ℓ) (hg_pos i).le
        have hcoord : |p ℓ - q ℓ| ≤ ‖p - q‖ := by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (p - q) ℓ
        exact mul_le_mul_of_nonneg_left hcoord hratio
    _ = (∑ ℓ ∈ Finset.univ.erase i, linkGain (sched i) ℓ / linkGain (sched i) i) * ‖p - q‖ := by
        rw [← Finset.sum_mul]
    _ ≤ (κ : ℝ) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_right (hsum i) (norm_nonneg (p - q))

/-- `gtParallelStep` is `LipschitzWith κ` with respect to the supremum metric on `B → ℝ`. -/
theorem lipschitzWith_gtParallelStep
    (α β pMax : B → ℝ) (W : ℝ) (sched : B → U) {linkGain : U → B → ℝ} (noisePow : ℝ)
    {κ : NNReal} (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hg_pos : ∀ i, 0 < linkGain (sched i) i)
    (hsum : ∀ i : B,
      (by
        classical
        exact ∑ ℓ ∈ Finset.univ.erase i,
          linkGain (sched i) ℓ / linkGain (sched i) i) ≤ (κ : ℝ)) :
    LipschitzWith κ (gtParallelStep α β pMax W sched linkGain noisePow) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simpa only [dist_eq_norm] using
      norm_gtParallelStep_sub_le α β pMax W sched noisePow hg hg_pos hsum p q

/-- Under weak aggregate cross-link interference ($\kappa < 1$), there exists a unique pure Nash
equilibrium `pNE` on $\prod_i [0, p_i^{\max}]$, and for every initial feasible power allocation
`p₀`, the parallel best-response iterates `(gtParallelStep ...)^[t] p₀` converge geometrically to
`pNE` in the supremum norm. -/
theorem existsUnique_nashEquilibrium_and_tendsto_gtParallelStep [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {κ : NNReal}
    (hW : 0 < W) (hσ : 0 < noisePow) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) (hκ : κ < 1)
    (hsum : ∀ i : B,
      (by
        classical
        exact ∑ ℓ ∈ Finset.univ.erase i,
          linkGain (sched i) ℓ / linkGain (sched i) i) ≤ (κ : ℝ)) :
    ∃ pNE : B → ℝ,
      GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) pNE ∧
      (∀ p' : B → ℝ,
        GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
          (bsPayoff α β W sched linkGain noisePow) p' → p' = pNE) ∧
      ∀ p₀ : B → ℝ, (∀ i, p₀ i ∈ Set.Icc 0 (pMax i)) →
        Tendsto (fun t ↦ (gtParallelStep α β pMax W sched linkGain noisePow)^[t] p₀)
          atTop (nhds pNE) ∧
        ∀ t : ℕ,
          ‖(gtParallelStep α β pMax W sched linkGain noisePow)^[t] p₀ - pNE‖ ≤
            (κ : ℝ) ^ t / (1 - (κ : ℝ)) *
              ‖gtParallelStep α β pMax W sched linkGain noisePow p₀ - p₀‖ := by
  let F := gtParallelStep α β pMax W sched linkGain noisePow
  let S : Set (B → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc 0 (pMax i)
  have hS_closed : IsClosed S := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hS_comp : IsComplete S := hS_closed.isComplete
  have : CompleteSpace ↥S := hS_comp.completeSpace_coe
  have : Nonempty ↥S := ⟨⟨0, fun i _ ↦ ⟨le_rfl, hpMax i⟩⟩⟩
  have hmaps : Set.MapsTo F S S := fun p _ i _ ↦
    gtParallelStep_mem_Icc hpMax α β W sched linkGain noisePow p i
  have hF_contr : ContractingWith κ F :=
    ⟨hκ, lipschitzWith_gtParallelStep α β pMax W sched noisePow hg hg_pos fun i ↦
      (le_of_eq (by congr 1; ext ℓ; simp)).trans (hsum i)⟩
  have hS_contr : ContractingWith κ (hmaps.restrict F S S) := hF_contr.restrict hmaps
  let qNE : ↥S := hS_contr.fixedPoint (hmaps.restrict F S S)
  have hqNE_fix : hmaps.restrict F S S qNE = qNE := hS_contr.fixedPoint_isFixedPt
  have hpNE_fix : F qNE.1 = qNE.1 := congrArg Subtype.val hqNE_fix
  have hpNE_nash : GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
      (bsPayoff α β W sched linkGain noisePow) qNE.1 :=
    (isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq hα hβ hW hσ hpMax hg hg_pos qNE.1).mpr
      ⟨fun i ↦ qNE.2 i trivial, hpNE_fix⟩
  refine ⟨qNE.1, hpNE_nash, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨hp'_mem, hp'_fix⟩ :=
      (isNashEquilibriumOn_bsPayoff_iff_gtParallelStep_eq hα hβ hW hσ hpMax hg hg_pos p').mp hp'
    let q' : ↥S := ⟨p', fun i _ ↦ hp'_mem i⟩
    have hq'_fix : Function.IsFixedPt (hmaps.restrict F S S) q' := Subtype.ext hp'_fix
    exact congrArg Subtype.val (hS_contr.fixedPoint_unique hq'_fix)
  · intro p₀ hp₀
    let q₀ : ↥S := ⟨p₀, fun i _ ↦ hp₀ i⟩
    have hiter : ∀ t : ℕ, ((hmaps.restrict F S S)^[t] q₀).1 = F^[t] p₀ := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Set.MapsTo.val_restrict_apply, ih]
    refine ⟨?_, fun t ↦ ?_⟩
    · have htend :=
        (continuous_subtype_val.tendsto qNE).comp (hS_contr.tendsto_iterate_fixedPoint q₀)
      exact htend.congr fun t ↦ hiter t
    · have hdist := hS_contr.apriori_dist_iterate_fixedPoint_le q₀ t
      rw [Subtype.dist_eq, Subtype.dist_eq, hiter t, Set.MapsTo.val_restrict_apply,
        dist_eq_norm, dist_eq_norm, norm_sub_rev p₀ (F p₀)] at hdist
      exact hdist.trans_eq (by ring)

/-- Existence and uniqueness (`∃!`) of a constrained pure Nash equilibrium under the weak
interference contraction condition $\kappa < 1$. -/
theorem existsUnique_isNashEquilibriumOn_bsPayoff [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {κ : NNReal}
    (hW : 0 < W) (hσ : 0 < noisePow) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) (hκ : κ < 1)
    (hsum : ∀ i : B,
      (by
        classical
        exact ∑ ℓ ∈ Finset.univ.erase i,
          linkGain (sched i) ℓ / linkGain (sched i) i) ≤ (κ : ℝ)) :
    ∃! pNE : B → ℝ,
      GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) pNE := by
  obtain ⟨pNE, hNE, huniq, _⟩ :=
    existsUnique_nashEquilibrium_and_tendsto_gtParallelStep hW hσ hα hβ hpMax hg hg_pos hκ hsum
  exact ⟨pNE, hNE, huniq⟩

end ContractionAndConvergence

/-! ### Greedy Full-Power Dominance and Social Suboptimality Under Strong Overlapping Beams -/

section GreedyDominanceAndOverlappingBeams

section GeneralNetwork

variable {B U : Type*} [Fintype B]

/-- At zero power penalty ($\beta_i = 0$), peak transmit power $p_i^{\max}$ strictly dominates every
strictly smaller feasible power $z \in [0, p_i^{\max})$ across the entire feasible power box. -/
theorem strictlyDominatesOn_pMax_of_beta_eq_zero [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {z : ℝ}
    (hβ : β i = 0) (hα : 0 < α i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hg : ∀ i' ℓ, 0 ≤ linkGain (sched i') ℓ) (hg_pos : 0 < linkGain (sched i) i)
    (hz₀ : 0 ≤ z) (hz_lt : z < pMax i) :
    GameTheory.StrictlyDominatesOn (fun k ↦ Set.Icc 0 (pMax k))
      (bsPayoff α β W sched linkGain noisePow) i (pMax i) z := by
  rw [GameTheory.strictlyDominatesOn_iff]
  refine ⟨⟨hz₀.trans hz_lt.le, le_rfl⟩, ⟨hz₀, hz_lt.le⟩, fun p hp ↦ ?_⟩
  simp only [bsPayoff_update_self, hβ, zero_mul, sub_zero]
  have hp_nonneg : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hp ℓ trivial).1
  have hI_nonneg : 0 ≤ interCellInterference p linkGain (sched i) i := by
    rw [interCellInterference_def]
    exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hp_nonneg ℓ) (hg i ℓ)
  have hg_eq : 0 < equivChannelGain p linkGain noisePow (sched i) i := by
    rw [equivChannelGain_def]
    exact div_pos hg_pos (add_pos_of_nonneg_of_pos hI_nonneg hσ)
  have h1z : 0 < 1 + z * equivChannelGain p linkGain noisePow (sched i) i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hz₀ hg_eq.le)
  have hlt : 1 + z * equivChannelGain p linkGain noisePow (sched i) i <
      1 + pMax i * equivChannelGain p linkGain noisePow (sched i) i :=
    add_lt_add_right (mul_lt_mul_of_pos_right hz_lt hg_eq) 1
  exact mul_lt_mul_of_pos_left (Real.log_lt_log h1z hlt) (mul_pos hα hW)

/-- At zero power penalty ($\beta = 0$), a profile `p` is a constrained pure Nash equilibrium on
$\prod_i [0, p_i^{\max}]$ if and only if $p = p^{\max}$. -/
theorem isNashEquilibriumOn_bsPayoff_iff_eq_pMax_of_beta_eq_zero [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hβ : β = 0) (hα : ∀ i, 0 < α i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) (p : B → ℝ) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) p ↔ p = pMax := by
  constructor
  · intro hne
    have hp : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hne.mem ℓ).1
    ext i
    have hmax : p i ∈ Set.Icc 0 (pMax i) ∧
        IsMaxOn (fun y ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i y))
          (Set.Icc 0 (pMax i)) (p i) := by
      refine ⟨hne.mem i, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
      simpa only [Function.update_eq_self] using hne.le hy
    exact (isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero (congrFun hβ i) (hα i) hW (hg_pos i) hσ
      hp hg (hpMax i) (p i)).mp hmax
  · intro hp_eq
    subst hp_eq
    rw [GameTheory.isNashEquilibriumOn_iff]
    refine ⟨fun i ↦ ⟨hpMax i, le_rfl⟩, fun i y hy ↦ ?_⟩
    have hmax := ((isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero (congrFun hβ i) (hα i) hW
      (hg_pos i) hσ hpMax hg (hpMax i) (p i)).mpr rfl).2
    simpa only [Function.update_eq_self] using isMaxOn_iff.mp hmax y hy

/-- When $\beta = 0$, peak transmit power `pMax` is the unique pure Nash equilibrium on
$\prod_i [0, p_i^{\max}]$. -/
theorem isNashEquilibriumOn_pMax_of_beta_eq_zero [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hβ : β = 0) (hα : ∀ i, 0 < α i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) pMax ∧
      ∀ p : B → ℝ,
        GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
          (bsPayoff α β W sched linkGain noisePow) p → p = pMax := by
  refine ⟨(isNashEquilibriumOn_bsPayoff_iff_eq_pMax_of_beta_eq_zero hβ hα hW hσ hpMax hg hg_pos
    pMax).mpr rfl, fun p hp ↦ ?_⟩
  exact (isNashEquilibriumOn_bsPayoff_iff_eq_pMax_of_beta_eq_zero hβ hα hW hσ hpMax hg hg_pos
    p).mp hp

/-- Small positive power-penalty clamping: when $\beta_i > 0$ satisfies
$\beta_i (g_{j_i, i}^{-1} + p_i^{\max}) \le \alpha_i W$, base station `i`'s best-response power
clamps at full peak power $p_i^{\max}$. -/
theorem gtBestResponsePower_eq_pMax_of_small_beta
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ i' ℓ, 0 ≤ linkGain (sched i') ℓ)
    (hg_pos : 0 < linkGain (sched i) i) (hσ : 0 < noisePow)
    (hβ : 0 < β i) (hpMax : 0 ≤ pMax i)
    (hsmall : β i * (1 / equivChannelGain p linkGain noisePow (sched i) i + pMax i) ≤ α i * W) :
    gtBestResponsePower α β pMax W sched linkGain noisePow i p = pMax i := by
  have hI_nonneg : 0 ≤ interCellInterference p linkGain (sched i) i := by
    classical
    rw [interCellInterference_def]
    exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hp ℓ) (hg i ℓ)
  have hg_eq : 0 < equivChannelGain p linkGain noisePow (sched i) i := by
    rw [equivChannelGain_def]
    exact div_pos hg_pos (add_pos_of_nonneg_of_pos hI_nonneg hσ)
  have hαW_pos : 0 < α i * W :=
    lt_of_lt_of_le (mul_pos hβ (add_pos_of_pos_of_nonneg (one_div_pos.mpr hg_eq) hpMax)) hsmall
  rw [gtBestResponsePower_def]
  apply euclidProj_of_ge_right hpMax
  have hdiv : 1 / equivChannelGain p linkGain noisePow (sched i) i + pMax i ≤ α i * W / β i :=
    (le_div_iff₀' hβ).mpr hsmall
  have hinv : 1 / equivChannelGain p linkGain noisePow (sched i) i =
      (equivChannelGain p linkGain noisePow (sched i) i)⁻¹ :=
    one_div _
  linarith [hαW_pos]

/-- When the small-penalty condition $\beta_i (g_{j_i, i}(p^{\max})^{-1} + p_i^{\max}) \le \alpha_i
W$ holds at the worst-case interference profile `pMax`, full power `pMax` is the unique pure Nash
equilibrium on $\prod_i [0, p_i^{\max}]$ and is reached in a single parallel GT step from every
feasible initial profile. -/
theorem isNashEquilibriumOn_pMax_of_small_beta [DecidableEq B]
    {α β pMax : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hW : 0 < W) (hσ : 0 < noisePow)
    (hpMax : ∀ i, 0 ≤ pMax i) (hg : ∀ i' ℓ, 0 ≤ linkGain (sched i') ℓ)
    (hg_pos : ∀ i, 0 < linkGain (sched i) i)
    (hsmall : ∀ i,
      β i * (1 / equivChannelGain pMax linkGain noisePow (sched i) i + pMax i) ≤ α i * W) :
    GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
        (bsPayoff α β W sched linkGain noisePow) pMax ∧
      (∀ p : B → ℝ, (∀ i, p i ∈ Set.Icc 0 (pMax i)) →
        gtParallelStep α β pMax W sched linkGain noisePow p = pMax) ∧
      ∀ p : B → ℝ,
        GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
          (bsPayoff α β W sched linkGain noisePow) p → p = pMax := by
  have hstep : ∀ p : B → ℝ, (∀ i, p i ∈ Set.Icc 0 (pMax i)) →
      gtParallelStep α β pMax W sched linkGain noisePow p = pMax := by
    intro p hp_mem
    ext i
    rw [gtParallelStep_apply]
    have hp_nonneg : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hp_mem ℓ).1
    have hI_le : interCellInterference p linkGain (sched i) i ≤
        interCellInterference pMax linkGain (sched i) i := by
      rw [interCellInterference_def, interCellInterference_def]
      exact Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hp_mem ℓ).2 (hg i ℓ)
    have hinv_le : 1 / equivChannelGain p linkGain noisePow (sched i) i ≤
        1 / equivChannelGain pMax linkGain noisePow (sched i) i := by
      rw [one_div, one_div, inv_equivChannelGain_eq, inv_equivChannelGain_eq]
      exact div_le_div_of_nonneg_right (add_le_add_left hI_le noisePow) (hg_pos i).le
    have hsmall_p : β i * (1 / equivChannelGain p linkGain noisePow (sched i) i + pMax i) ≤
        α i * W :=
      (mul_le_mul_of_nonneg_left (add_le_add_left hinv_le (pMax i)) (hβ i).le).trans (hsmall i)
    exact gtBestResponsePower_eq_pMax_of_small_beta hp_nonneg hg (hg_pos i) hσ (hβ i) (hpMax i)
      hsmall_p
  have hslice_max : ∀ (p : B → ℝ) (i : B), (∀ k, p k ∈ Set.Icc 0 (pMax k)) →
      ∀ x ∈ Set.Icc 0 (pMax i), x ≠ pMax i →
        bsPayoff α β W sched linkGain noisePow i (Function.update p i x) <
          bsPayoff α β W sched linkGain noisePow i (Function.update p i (pMax i)) := by
    intro p i hp_mem x hx hne
    have hp_nonneg : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hp_mem ℓ).1
    have hI_nonneg : 0 ≤ interCellInterference p linkGain (sched i) i := by
      rw [interCellInterference_def]
      exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hp_nonneg ℓ) (hg i ℓ)
    have hg_eq : 0 < equivChannelGain p linkGain noisePow (sched i) i := by
      rw [equivChannelGain_def]
      exact div_pos (hg_pos i) (add_pos_of_nonneg_of_pos hI_nonneg hσ)
    have hpMax_eq : gtBestResponsePower α β pMax W sched linkGain noisePow i p = pMax i :=
      congrFun (hstep p hp_mem) i
    rw [bsPayoff_update_self, bsPayoff_update_self, ← hpMax_eq, gtBestResponsePower_def]
    rw [← hpMax_eq, gtBestResponsePower_def] at hne
    exact log_sub_linear_lt_at_euclidProj (mul_pos (hα i) hW) (hβ i) hg_eq (hpMax i) hx hne
  have hNE_pMax : GameTheory.IsNashEquilibriumOn (fun i ↦ Set.Icc 0 (pMax i))
      (bsPayoff α β W sched linkGain noisePow) pMax := by
    rw [GameTheory.isNashEquilibriumOn_iff]
    refine ⟨fun i ↦ ⟨hpMax i, le_rfl⟩, fun i y hy ↦ ?_⟩
    by_cases hy_eq : y = pMax i
    · rw [hy_eq, Function.update_eq_self]
    · have hlt := hslice_max pMax i (fun k ↦ ⟨hpMax k, le_rfl⟩) y hy hy_eq
      simpa only [Function.update_eq_self] using hlt.le
  refine ⟨hNE_pMax, hstep, fun p hp_nash ↦ ?_⟩
  ext i
  by_contra hne
  have hlt := hslice_max p i hp_nash.mem (p i) (hp_nash.mem i) hne
  rw [Function.update_eq_self] at hlt
  exact not_le_of_gt hlt (hp_nash.le ⟨hpMax i, le_rfl⟩)

end GeneralNetwork

section SymmetricTwoBS

/-- Closed-form network sum payoff in a symmetric two-base-station (`Fin 2`) cell pair at full
transmit power `fun _ ↦ pMax₀` with direct gain `gDir` and cross-beam interference gain `gInt`. -/
theorem networkPayoff_twoBS_fullPower {U : Type*} (α₀ β₀ W gDir gInt noisePow pMax₀ : ℝ)
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt) :
    networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) =
      2 * α₀ * W * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) -
        2 * β₀ * pMax₀ := by
  have hI0 : interCellInterference (fun _ : Fin 2 ↦ pMax₀) linkGain (sched 0) 0 =
      pMax₀ * gInt := by
    rw [interCellInterference_eq_sum_sub, Fin.sum_univ_two, hg00, hg01]
    ring
  have hI1 : interCellInterference (fun _ : Fin 2 ↦ pMax₀) linkGain (sched 1) 1 =
      pMax₀ * gInt := by
    rw [interCellInterference_eq_sum_sub, Fin.sum_univ_two, hg10, hg11]
    ring
  rw [networkPayoff_def, Fin.sum_univ_two, bsPayoff_def, bsPayoff_def,
    ueSINR_def, ueSINR_def, hI0, hI1, hg00, hg11]
  ring

/-- Closed-form network sum payoff in a symmetric two-base-station (`Fin 2`) cell pair under
single-BS transmission `fun i ↦ if i = 0 then pMax₀ else 0`. -/
theorem networkPayoff_twoBS_singleBS {U : Type*} (α₀ β₀ W gDir noisePow pMax₀ : ℝ)
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) :
    networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
        (fun i : Fin 2 ↦ if i = 0 then pMax₀ else 0) =
      α₀ * W * Real.log (1 + gDir * pMax₀ / noisePow) - β₀ * pMax₀ := by
  let pSingle : Fin 2 → ℝ := fun i ↦ if i = 0 then pMax₀ else 0
  have hI0 : interCellInterference pSingle linkGain (sched 0) 0 = 0 := by
    rw [interCellInterference_eq_sum_sub, Fin.sum_univ_two]
    simp [pSingle]
  rw [networkPayoff_def, Fin.sum_univ_two, bsPayoff_def, bsPayoff_def, ueSINR_def, ueSINR_def]
  change (α₀ * W * Real.log (1 + pSingle 0 * linkGain (sched 0) 0 /
        (interCellInterference pSingle linkGain (sched 0) 0 + noisePow)) - β₀ * pSingle 0) +
      (α₀ * W * Real.log (1 + pSingle 1 * linkGain (sched 1) 1 /
        (interCellInterference pSingle linkGain (sched 1) 1 + noisePow)) - β₀ * pSingle 1) = _
  have hp0 : pSingle 0 = pMax₀ := rfl
  have hp1 : pSingle 1 = 0 := rfl
  rw [hI0, hp0, hp1, hg00]
  simp only [zero_add, zero_mul, zero_div, add_zero, Real.log_one, mul_zero, sub_zero]
  rw [mul_comm pMax₀ gDir]

/-- Ceiling on full-power network payoff under overlapping beams ($g_{\mathrm{dir}} \le
g_{\mathrm{int}}$): each scheduled user's SINR is strictly below $1$, capping total network payoff
strictly below $2 \alpha_0 W \log 2 - 2 \beta_0 p_0^{\max}$. -/
theorem networkPayoff_fullPower_lt_two_log_two_sub {U : Type*}
    {α₀ W gDir gInt noisePow pMax₀ : ℝ} (β₀ : ℝ)
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt)
    (hgDir : 0 < gDir) (hg_le : gDir ≤ gInt)
    (hα : 0 < α₀) (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀) :
    networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) <
      2 * α₀ * W * Real.log 2 - 2 * β₀ * pMax₀ := by
  rw [networkPayoff_twoBS_fullPower α₀ β₀ W gDir gInt noisePow pMax₀ hg00 hg11 hg01 hg10]
  have hgInt : 0 < gInt := lt_of_lt_of_le hgDir hg_le
  have hden : 0 < pMax₀ * gInt + noisePow := add_pos (mul_pos hpMax hgInt) hσ
  have hsinr_pos : 0 < (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) :=
    div_pos (mul_pos hpMax hgDir) hden
  have hsinr_lt : (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) < 1 := by
    rw [div_lt_one hden]
    have hmul : pMax₀ * gDir ≤ pMax₀ * gInt := mul_le_mul_of_nonneg_left hg_le hpMax.le
    linarith
  have harg_pos : 0 < 1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) := by linarith
  have harg_lt : 1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) < 2 := by linarith
  have hlog : Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) < Real.log 2 :=
    Real.log_lt_log harg_pos harg_lt
  have h2αW : 0 < 2 * α₀ * W := mul_pos (mul_pos two_pos hα) hW
  linarith [mul_lt_mul_of_pos_left hlog h2αW]

/-- Under nonnegative power penalty $\beta_0 \ge 0$ and overlapping beams $g_{\mathrm{dir}} \le
g_{\mathrm{int}}$, full-power GT transmission never reaches $2 \alpha_0 W \log 2$. -/
theorem networkPayoff_fullPower_lt_two_log_two {U : Type*}
    {α₀ β₀ W gDir gInt noisePow pMax₀ : ℝ}
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt)
    (hgDir : 0 < gDir) (hg_le : gDir ≤ gInt) (hβ : 0 ≤ β₀)
    (hα : 0 < α₀) (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀) :
    networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) <
      2 * α₀ * W * Real.log 2 := by
  have hlt := networkPayoff_fullPower_lt_two_log_two_sub β₀ hg00 hg11 hg01 hg10 hgDir hg_le
    hα hW hσ hpMax
  have hpen : 0 ≤ 2 * β₀ * pMax₀ := mul_nonneg (mul_nonneg zero_le_two hβ) hpMax.le
  linarith

/-- Golden-ratio SNR inequality equivalence: for $S > 0$,
$((2 S + 1) / (S + 1))^2 < 1 + S \iff (1 + \sqrt{5}) / 2 < S$. -/
private lemma goldenRatio_snr_iff {S : ℝ} (hS : 0 < S) :
    ((2 * S + 1) / (S + 1)) ^ 2 < 1 + S ↔ (1 + Real.sqrt 5) / 2 < S := by
  have hS1 : 0 < S + 1 := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt_one : 1 < Real.sqrt 5 := by
    nlinarith [hsq5, Real.sqrt_nonneg 5]
  have hpos_factor : 0 < S + (Real.sqrt 5 - 1) / 2 := by linarith
  have hpoly : (1 + S) * (S + 1) ^ 2 - (2 * S + 1) ^ 2 =
      S * ((S - (1 + Real.sqrt 5) / 2) * (S + (Real.sqrt 5 - 1) / 2)) := by
    calc
      (1 + S) * (S + 1) ^ 2 - (2 * S + 1) ^ 2
        = S * (S ^ 2 - S - (5 - 1) / 4) := by ring
      _ = S * (S ^ 2 - S - (Real.sqrt 5 ^ 2 - 1) / 4) := by rw [hsq5]
      _ = S * ((S - (1 + Real.sqrt 5) / 2) * (S + (Real.sqrt 5 - 1) / 2)) := by ring
  rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hS1), ← sub_pos, hpoly,
    mul_pos_iff_of_pos_left hS, mul_pos_iff_of_pos_right hpos_factor, sub_pos]

/-- Algebraic rational identity $1 + (p g) / (p g + \sigma^2) = (2 S + 1) / (S + 1)$ where
$S = g p / \sigma^2$. -/
private lemma one_add_colocated_sinr_eq {g p σ2 : ℝ} (hg : 0 < g) (hp : 0 < p) (hσ : 0 < σ2) :
    1 + (p * g) / (p * g + σ2) = (2 * (g * p / σ2) + 1) / (g * p / σ2 + 1) := by
  have hden1 : p * g + σ2 ≠ 0 := (add_pos (mul_pos hp hg) hσ).ne'
  have hden2 : g * p / σ2 + 1 ≠ 0 :=
    (add_pos (div_pos (mul_pos hg hp) hσ) zero_lt_one).ne'
  rw [one_add_div hden1, div_eq_div_iff hden1 hden2]
  have hmul : (g * p / σ2) * σ2 = g * p := div_mul_cancel₀ _ hσ.ne'
  have hmul2 : (g * p / σ2) * (p * g) = (g * p / σ2) * (g * p) := by ring
  nlinarith [hmul, hmul2]

/-- Nonnegativity of all scheduled link gains in a symmetric two-BS setup with $0 < g_{\mathrm{dir}}
\le g_{\mathrm{int}}$. -/
private lemma linkGain_sched_nonneg_twoBS {U : Type*} {gDir gInt : ℝ}
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt)
    (hgDir : 0 < gDir) (hg_le : gDir ≤ gInt) :
    ∀ i ℓ : Fin 2, 0 ≤ linkGain (sched i) ℓ := by
  have hgInt : 0 < gInt := lt_of_lt_of_le hgDir hg_le
  intro i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · intro ℓ
    refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
    · rw [hg00]; exact hgDir.le
    · rw [Subsingleton.elim ℓ' 0, Fin.succ_zero_eq_one, hg01]; exact hgInt.le
  · rw [Subsingleton.elim i' 0, Fin.succ_zero_eq_one]
    intro ℓ
    refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
    · rw [hg10]; exact hgInt.le
    · rw [Subsingleton.elim ℓ' 0, Fin.succ_zero_eq_one, hg11]; exact hgDir.le

/-- Positivity of direct scheduled link gains in a symmetric two-BS setup. -/
private lemma linkGain_sched_pos_twoBS {U : Type*} {gDir : ℝ}
    {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hgDir : 0 < gDir) :
    ∀ i : Fin 2, 0 < linkGain (sched i) i := by
  intro i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rwa [hg00]
  · rw [Subsingleton.elim i' 0, Fin.succ_zero_eq_one, hg11]
    exact hgDir

/-- Exact colocated zero-penalty dilemma: when $\beta = 0$ and
$g_{\mathrm{int}} = g_{\mathrm{dir}}$, full power `fun _ ↦ pMax₀` is the unique pure Nash
equilibrium, yet the quantized boundary profile `fun i ↦ if i = 0 then pMax₀ else 0` achieves
strictly larger network payoff if and only if the single-link SNR exceeds the golden ratio
$(1 + \sqrt{5}) / 2$. -/
theorem unique_nashEquilibrium_and_suboptimal_iff_of_beta_eq_zero_colocated {U : Type*}
    {α₀ W gDir noisePow pMax₀ : ℝ} {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gDir) (hg10 : linkGain (sched 1) 0 = gDir)
    (hgDir : 0 < gDir) (hα : 0 < α₀) (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
        (bsPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow) (fun _ ↦ pMax₀) ∧
      (∀ p : Fin 2 → ℝ,
        GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
          (bsPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow) p → p = fun _ ↦ pMax₀) ∧
      (networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow (fun _ ↦ pMax₀) <
          networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow
            (fun i ↦ if i = 0 then pMax₀ else 0) ↔
        (1 + Real.sqrt 5) / 2 < gDir * pMax₀ / noisePow) := by
  have hg_sched := linkGain_sched_nonneg_twoBS hg00 hg11 hg01 hg10 hgDir le_rfl
  have hg_pos := linkGain_sched_pos_twoBS hg00 hg11 hgDir
  have hdom : ∀ (i : Fin 2) {z : ℝ}, 0 ≤ z → z < pMax₀ →
      GameTheory.StrictlyDominatesOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
        (bsPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow) i pMax₀ z := by
    intro i z hz₀ hz_lt
    exact strictlyDominatesOn_pMax_of_beta_eq_zero (β := (0 : Fin 2 → ℝ)) (pMax := fun _ ↦ pMax₀)
      rfl hα hW hσ hg_sched (hg_pos i) hz₀ hz_lt
  have hNE : GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
      (bsPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow) (fun _ ↦ pMax₀) := by
    rw [GameTheory.isNashEquilibriumOn_iff]
    refine ⟨fun _ ↦ ⟨hpMax.le, le_rfl⟩, fun i y hy ↦ ?_⟩
    rcases hy.2.eq_or_lt with rfl | hlt
    · simp only [Function.update_eq_self, le_rfl]
    · have hd := (GameTheory.strictlyDominatesOn_iff.mp (hdom i hy.1 hlt)).2.2
        (fun _ ↦ pMax₀) (fun _ _ ↦ ⟨hpMax.le, le_rfl⟩)
      simpa only [Function.update_eq_self] using hd.le
  have huniq : ∀ p : Fin 2 → ℝ,
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
        (bsPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow) p → p = fun _ ↦ pMax₀ := by
    intro p hp_nash
    ext i
    rcases (hp_nash.mem i).2.eq_or_lt with heq | hlt
    · exact heq
    · exact False.elim (GameTheory.ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hp_nash
        (hdom i (hp_nash.mem i).1 hlt) rfl)
  refine ⟨hNE, huniq, ?_⟩
  have h0_eq : (0 : Fin 2 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [h0_eq, networkPayoff_twoBS_fullPower α₀ 0 W gDir gDir noisePow pMax₀ hg00 hg11 hg01 hg10,
    networkPayoff_twoBS_singleBS α₀ 0 W gDir noisePow pMax₀ hg00]
  simp only [mul_zero, zero_mul, sub_zero]
  let S := gDir * pMax₀ / noisePow
  have hS : 0 < S := div_pos (mul_pos hgDir hpMax) hσ
  have hfrac : 1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow) = (2 * S + 1) / (S + 1) :=
    one_add_colocated_sinr_eq hgDir hpMax hσ
  have h2log : 2 * α₀ * W * Real.log ((2 * S + 1) / (S + 1)) =
      α₀ * W * Real.log (((2 * S + 1) / (S + 1)) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  have hpos_lhs : 0 < ((2 * S + 1) / (S + 1)) ^ 2 :=
    sq_pos_of_pos (div_pos (by linarith) (by linarith))
  have hpos_rhs : 0 < 1 + S := by linarith
  change 2 * α₀ * W * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow)) <
      α₀ * W * Real.log (1 + S) ↔ (1 + Real.sqrt 5) / 2 < S
  rw [hfrac, h2log, mul_lt_mul_iff_right₀ (mul_pos hα hW),
    Real.log_lt_log_iff hpos_lhs hpos_rhs]
  exact goldenRatio_snr_iff hS

/-- Direct strict-superiority consequence at $\beta = 0$ and $g_{\mathrm{int}} = g_{\mathrm{dir}}$
whenever $(1 + \sqrt{5}) / 2 < g_{\mathrm{dir}} p_0^{\max} / \sigma^2$. -/
theorem networkPayoff_fullPower_lt_singleBS_of_beta_eq_zero_colocated {U : Type*}
    {α₀ W gDir noisePow pMax₀ : ℝ} {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gDir) (hg10 : linkGain (sched 1) 0 = gDir)
    (hgDir : 0 < gDir) (hα : 0 < α₀) (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀)
    (hsnr : (1 + Real.sqrt 5) / 2 < gDir * pMax₀ / noisePow) :
    networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow (fun _ ↦ pMax₀) <
      networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow
        (fun i ↦ if i = 0 then pMax₀ else 0) :=
  (unique_nashEquilibrium_and_suboptimal_iff_of_beta_eq_zero_colocated hg00 hg11 hg01 hg10
    hgDir hα hW hσ hpMax).2.2.mpr hsnr

/-- Concrete rational SNR specialization ($2 \le g_{\mathrm{dir}} p_0^{\max} / \sigma^2$, e.g. $3$
dB single-link SNR): quantized $\{0, p_0^{\max}\}$ single-BS transmission strictly beats the unique
colocated zero-penalty Nash equilibrium `fun _ ↦ pMax₀`. -/
theorem networkPayoff_fullPower_lt_singleBS_of_two_le_snr {U : Type*}
    {α₀ W gDir noisePow pMax₀ : ℝ} {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gDir) (hg10 : linkGain (sched 1) 0 = gDir)
    (hgDir : 0 < gDir) (hα : 0 < α₀) (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀)
    (hsnr : 2 ≤ gDir * pMax₀ / noisePow) :
    (∀ i : Fin 2, (if i = 0 then pMax₀ else 0) ∈ ({0, pMax₀} : Set ℝ)) ∧
      networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow (fun _ ↦ pMax₀) <
        networkPayoff (fun _ ↦ α₀) 0 W sched linkGain noisePow
          (fun i ↦ if i = 0 then pMax₀ else 0) := by
  have hgold_lt_two : (1 + Real.sqrt 5) / 2 < 2 := by
    have hsqrt5_lt_3 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  refine ⟨fun i ↦ ?_,
    networkPayoff_fullPower_lt_singleBS_of_beta_eq_zero_colocated hg00 hg11 hg01 hg10
      hgDir hα hW hσ hpMax (hgold_lt_two.trans_le hsnr)⟩
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Overlapping-beam social suboptimality in the small positive power-penalty greedy regime: when
$0 < \beta_0$, $\beta_0 (\sigma^2 / g_{\mathrm{dir}} + (g_{\mathrm{int}} / g_{\mathrm{dir}} + 1)
p_0^{\max}) \le \alpha_0 W$, $g_{\mathrm{dir}} \le g_{\mathrm{int}}$, and $(1 + \sqrt{5}) / 2 <
g_{\mathrm{dir}} p_0^{\max} / \sigma^2$, full power `fun _ ↦ pMax₀` remains the unique continuous
GT Nash equilibrium, while quantized boundary transmission `fun i ↦ if i = 0 then pMax₀ else 0`
strictly beats `fun _ ↦ pMax₀` by a margin exceeding $\beta_0 p_0^{\max} > 0$. -/
theorem unique_nashEquilibrium_and_suboptimal_of_small_beta_overlapping {U : Type*}
    {α₀ β₀ W gDir gInt noisePow pMax₀ : ℝ} {sched : Fin 2 → U} {linkGain : U → Fin 2 → ℝ}
    (hg00 : linkGain (sched 0) 0 = gDir) (hg11 : linkGain (sched 1) 1 = gDir)
    (hg01 : linkGain (sched 0) 1 = gInt) (hg10 : linkGain (sched 1) 0 = gInt)
    (hgDir : 0 < gDir) (hg_le : gDir ≤ gInt) (hα : 0 < α₀) (hβ : 0 < β₀)
    (hW : 0 < W) (hσ : 0 < noisePow) (hpMax : 0 < pMax₀)
    (hsmall : β₀ * (noisePow / gDir + (gInt / gDir + 1) * pMax₀) ≤ α₀ * W)
    (hsnr : (1 + Real.sqrt 5) / 2 < gDir * pMax₀ / noisePow) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
        (bsPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow) (fun _ ↦ pMax₀) ∧
      (∀ p : Fin 2 → ℝ,
        GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc 0 pMax₀)
          (bsPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow) p →
            p = fun _ ↦ pMax₀) ∧
      networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) +
          β₀ * pMax₀ <
        networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
          (fun i ↦ if i = 0 then pMax₀ else 0) ∧
      networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) <
        networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
          (fun i ↦ if i = 0 then pMax₀ else 0) := by
  have hg_sched := linkGain_sched_nonneg_twoBS hg00 hg11 hg01 hg10 hgDir hg_le
  have hg_pos := linkGain_sched_pos_twoBS hg00 hg11 hgDir
  have hident_inv : (pMax₀ * gInt + noisePow) / gDir + pMax₀ =
      noisePow / gDir + (gInt / gDir + 1) * pMax₀ := by
    calc
      (pMax₀ * gInt + noisePow) / gDir + pMax₀
        = pMax₀ * (gInt / gDir) + noisePow / gDir + pMax₀ := by
          rw [add_div, mul_div_assoc]
      _ = noisePow / gDir + (gInt / gDir + 1) * pMax₀ := by ring
  have hsmall_gen : ∀ i : Fin 2,
      β₀ * (1 / equivChannelGain (fun _ ↦ pMax₀) linkGain noisePow (sched i) i + pMax₀) ≤
        α₀ * W := by
    intro i
    rw [one_div, inv_equivChannelGain_eq, interCellInterference_eq_sum_sub, Fin.sum_univ_two]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · rw [hg00, hg01]
      have hsub : pMax₀ * gDir + pMax₀ * gInt - pMax₀ * gDir = pMax₀ * gInt := by ring
      rw [hsub, hident_inv]
      exact hsmall
    · rw [Subsingleton.elim i' 0, Fin.succ_zero_eq_one, hg10, hg11]
      have hsub : pMax₀ * gInt + pMax₀ * gDir - pMax₀ * gDir = pMax₀ * gInt := by ring
      rw [hsub, hident_inv]
      exact hsmall
  obtain ⟨hNE, _, huniq⟩ := isNashEquilibriumOn_pMax_of_small_beta
    (fun _ ↦ hα) (fun _ ↦ hβ) hW hσ (fun _ ↦ hpMax.le) hg_sched hg_pos hsmall_gen
  refine ⟨hNE, huniq, ?_⟩
  have hgInt : 0 < gInt := lt_of_lt_of_le hgDir hg_le
  let S := gDir * pMax₀ / noisePow
  have hS : 0 < S := div_pos (mul_pos hgDir hpMax) hσ
  have hsinr_le : (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) ≤
      (pMax₀ * gDir) / (pMax₀ * gDir + noisePow) := by
    refine div_le_div_of_nonneg_left (mul_pos hpMax hgDir).le
      (add_pos (mul_pos hpMax hgDir) hσ) ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left hg_le hpMax.le) noisePow
  have h1_pos : 0 < 1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_pos hpMax hgDir).le (add_pos (mul_pos hpMax hgInt) hσ).le)
  have hlog_le : Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) ≤
      Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow)) :=
    Real.log_le_log h1_pos (add_le_add_right hsinr_le 1)
  have hfrac : 1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow) = (2 * S + 1) / (S + 1) :=
    one_add_colocated_sinr_eq hgDir hpMax hσ
  have hsq_lt : ((2 * S + 1) / (S + 1)) ^ 2 < 1 + S := (goldenRatio_snr_iff hS).mpr hsnr
  have hlog_sq_lt : 2 * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gDir + noisePow)) <
      Real.log (1 + S) := by
    have hpos_lhs : 0 < ((2 * S + 1) / (S + 1)) ^ 2 :=
      sq_pos_of_pos (div_pos (by linarith) (by linarith))
    have h2 : 2 * Real.log ((2 * S + 1) / (S + 1)) = Real.log (((2 * S + 1) / (S + 1)) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [hfrac, h2]
    exact Real.log_lt_log hpos_lhs hsq_lt
  have hrate_lt : 2 * α₀ * W * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) <
      α₀ * W * Real.log (1 + S) := by
    have h1 : 2 * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) < Real.log (1 + S) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_le zero_le_two) hlog_sq_lt
    have hmul := mul_lt_mul_of_pos_left h1 (mul_pos hα hW)
    linarith
  rw [networkPayoff_twoBS_fullPower α₀ β₀ W gDir gInt noisePow pMax₀ hg00 hg11 hg01 hg10,
    networkPayoff_twoBS_singleBS α₀ β₀ W gDir noisePow pMax₀ hg00]
  have hmargin : (2 * α₀ * W * Real.log (1 + (pMax₀ * gDir) / (pMax₀ * gInt + noisePow)) -
      2 * β₀ * pMax₀) + β₀ * pMax₀ < α₀ * W * Real.log (1 + S) - β₀ * pMax₀ := by
    linarith
  exact ⟨hmargin, by linarith [mul_pos hβ hpMax]⟩

/-- Repeated-slot consequence: over any positive block horizon $T > 0$, stationary play at the
greedy full-power GT equilibrium `fun _ _ ↦ pMax₀` yields strictly lower `avgNetworkPayoff` than
stationary boundary single-BS transmission whenever single-slot suboptimality holds. -/
theorem avgNetworkPayoff_const_fullPower_lt_singleBS {U : Type*}
    (α₀ β₀ W noisePow pMax₀ : ℝ) (sched : Fin 2 → U) (linkGain : U → Fin 2 → ℝ)
    {T : ℕ} (hT : 0 < T)
    (hlt : networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow (fun _ ↦ pMax₀) <
      networkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
        (fun i ↦ if i = 0 then pMax₀ else 0)) :
    avgNetworkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
        (fun _ _ ↦ pMax₀) T <
      avgNetworkPayoff (fun _ ↦ α₀) (fun _ ↦ β₀) W sched linkGain noisePow
        (fun _ i ↦ if i = 0 then pMax₀ else 0) T := by
  rw [avgNetworkPayoff_def, avgNetworkPayoff_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine div_lt_div_of_pos_right ?_ hT_pos
  exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT.ne') fun _ _ ↦ hlt

end SymmetricTwoBS

end GreedyDominanceAndOverlappingBeams

end Papers.arxiv_2110_08704
