module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chnag-Jian Zhao (Chang-Jian Zhao),
   "Orlicz version of the mixed width integrals", arXiv:2103.09751 (v1),
   https://arxiv.org/abs/2103.09751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate and Multivariate Orlicz Functions and Ray-Root Variational Calculus

This module develops the real-analytic theory of univariate and multivariate decreasing convex
Orlicz functions on the positive orthant, together with the implicit ray-root functional and its
uniform first-order right-variational calculus, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_09751.MemPhi`: the univariate Orlicz class $\Phi$ of convex, strictly
  decreasing functions $\varphi : (0, \infty) \to (0, \infty)$ satisfying
  $\lim_{t \to 0^+} \varphi(t) = +\infty$, $\lim_{t \to +\infty} \varphi(t) = 0$, and
  $\varphi(1) = 1$.
* `Papers.arxiv_2103_09751.phiInv`: the order-reversing inverse $\varphi^{-1}$ on $(0, \infty)$,
  defined as $\sup \{x > 0 : y \le \varphi(x)\}$, with continuity and strict antitonicity.
* `Papers.arxiv_2103_09751.rightDeriv`: the right-hand derivative $f'_r(a)$ on $(a, \infty)$,
  together with existence of $\varphi'_r(a)$, negativity $\varphi'_r(1) < 0$, and the left-hand
  difference-quotient limit of $\varphi^{-1}$ at $1$.
* `Papers.arxiv_2103_09751.MemPhiMulti` and `Papers.arxiv_2103_09751.orliczRayRoot`: the
  multivariate Orlicz class on $(0, \infty)^m$ and the implicit ray root
  $\sup \{t > 0 : \varphi(a_1/t, \dots, a_m/t) \le 1\}$, with positivity, implicit equation
  characterization, monotonicity, positive homogeneity, and continuity.
* `Papers.arxiv_2103_09751.orliczPerturbRoot`,
  `Papers.arxiv_2103_09751.tendstoUniformlyOn_orliczPerturbRoot`, and
  `Papers.arxiv_2103_09751.tendstoUniformlyOn_orliczPerturbRoot_pow_slope`: uniform convergence
  and uniform right-differentiability on compact boxes $[r, R]^2$ of the perturbed two-variable
  ray root solving $\varphi_1(a/t) + \varepsilon \varphi_2(b/t) = 1$ as $\varepsilon \to 0^+$.
* `Papers.arxiv_2103_09751.memPhi_rpow_neg`,
  `Papers.arxiv_2103_09751.strictConvexOn_rpow_neg`,
  `Papers.arxiv_2103_09751.exists_memPhi_affineOn_Icc`,
  `Papers.arxiv_2103_09751.not_exists_strictAnti_coord_unit_one_and_diag_one`,
  `Papers.arxiv_2103_09751.memPhiMulti_of_coord_unit_one`, and
  `Papers.arxiv_2103_09751.exists_coord_unit_one_memPhiMulti_ray_limit_pos`: negative-power
  instances $t \mapsto t^{-p}$, an explicit member of $\Phi$ that is affine on $[1/3, 3]$,
  incompatibility of unit-basis normalization with diagonal normalization under coordinatewise
  strict decrease, inclusion of coordinate-unit-normalized $\Phi_m$ ($m \ge 2$) into
  `MemPhiMulti`, and an explicit $\Phi_2$ witness with positive ray limit $1/4$ at $0^+$.

## Source correspondence

* Univariate class $\Phi$ and multivariate class $\Phi_m$: Section 1, p. 2, eq. (1.5) and
  Section 3, p. 4.
* Implicit ray-root characterization, sandwich bounds, and continuity: Section 3, Definition 3.1,
  eqs. (3.1)–(3.4), and Lemmas 3.2, 3.4, 3.5, and 3.6.
* Perturbed ray-root convergence and right-derivative formula: Section 4, Lemmas 4.1, 4.2, 4.3,
  and 4.4, eqs. (4.1)–(4.4).
* Negative-power Orlicz functions $t \mapsto t^{-p}$: Section 5, Corollary 5.5 and Section 6,
  Corollary 6.3.

## Formalization Notes

* In `arXiv:2103.09751v1`, Section 3 (p. 4 and Lemma 3.2), no function on $[0, \infty)^m$ for
  $m \ge 2$ that is strictly decreasing in each variable can simultaneously satisfy
  $\varphi(e_j) = 1$ and $\varphi(1, \dots, 1) = 1$
  (`not_exists_strictAnti_coord_unit_one_and_diag_one`), and for separable sums
  $\sum_{j=1}^m \varphi_0(x_j)$ the unit-diagonal ray root is $(\varphi_0^{-1}(1/m))^{-1} \ne 1$
  (`orliczRayRoot_sum_ones`, `orliczRayRoot_sum_ones_ne_one`).
* In `arXiv:2103.09751v1`, Lemma 4.3 (p. 8), the quantity
  $y = 1 - \varepsilon \varphi_2(\dots)$ approaches $1$ from below ($y \to 1^-$) rather than
  $1^+$ as $\varepsilon \to 0^+$; because $\varphi_1^{-1}$ is strictly decreasing, $y < 1$ maps to
  $\varphi_1^{-1}(y) > 1$, so the limit equals $((\varphi_1)'_r(1))^{-1}$
  (`MemPhi.tendsto_phiInv_slope_one_left`).
* In `arXiv:2103.09751v1`, Corollary 5.6 (p. 10), `exists_memPhi_affineOn_Icc` exhibits an
  explicit $\varphi \in \Phi$ that equals $(5 - t) / 4$ on $[1/3, 3]$, showing that strict
  convexity cannot be omitted when characterizing equality in Jensen's inequality.
-/

public section

namespace Papers.arxiv_2103_09751

private theorem nhdsGT_zero_Ioo {c : ℝ} (hc : 0 < c) :
    Set.Ioo (0 : ℝ) c ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hc)) self_mem_nhdsWithin)
    fun _ ht ↦ ⟨ht.2, ht.1⟩

private theorem tendsto_const_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ c / t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero

private theorem tendsto_const_div_atTop_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ c / t) Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop Filter.tendsto_id, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht using div_pos hc ht

private theorem tendsto_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-! ### Univariate Orlicz Class $\Phi$ -/

/-- A function `φ : ℝ → ℝ` belongs to the univariate Orlicz class $\Phi$ if on $(0, \infty)$ it is
convex, strictly decreasing, tends to $+\infty$ at $0^+$, tends to $0$ at $+\infty$, and satisfies
$\varphi(1) = 1$. -/
@[nolint defsWithUnderscore]
def MemPhi (φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ ∧
    StrictAntiOn φ (Set.Ioi (0 : ℝ)) ∧
    Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto φ Filter.atTop (nhds (0 : ℝ)) ∧
    φ 1 = 1

/-- Definitional unfolding of `MemPhi`. -/
theorem memPhi_def (φ : ℝ → ℝ) :
    MemPhi φ =
      (ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ ∧
        StrictAntiOn φ (Set.Ioi (0 : ℝ)) ∧
        Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop ∧
        Filter.Tendsto φ Filter.atTop (nhds (0 : ℝ)) ∧
        φ 1 = 1) := by rfl

/-- Logical characterization of `MemPhi`. -/
@[simp, grind =]
theorem memPhi_iff {φ : ℝ → ℝ} :
    MemPhi φ ↔
      ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ ∧
        StrictAntiOn φ (Set.Ioi (0 : ℝ)) ∧
        Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop ∧
        Filter.Tendsto φ Filter.atTop (nhds (0 : ℝ)) ∧
        φ 1 = 1 := by rfl

/-- Convexity of a member of $\Phi$ on $(0, \infty)$. -/
theorem MemPhi.convexOn {φ : ℝ → ℝ} (hφ : MemPhi φ) : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ := by
  exact hφ.1

/-- Strict antitonicity of a member of $\Phi$ on $(0, \infty)$. -/
theorem MemPhi.strictAntiOn {φ : ℝ → ℝ} (hφ : MemPhi φ) : StrictAntiOn φ (Set.Ioi (0 : ℝ)) := by
  exact hφ.2.1

/-- Divergence to $+\infty$ at $0^+$ for a member of $\Phi$. -/
theorem MemPhi.tendsto_zero {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    Filter.Tendsto φ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  exact hφ.2.2.1

/-- Decay to $0$ at $+\infty$ for a member of $\Phi$. -/
theorem MemPhi.tendsto_atTop {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    Filter.Tendsto φ Filter.atTop (nhds (0 : ℝ)) := by
  exact hφ.2.2.2.1

/-- Normalization $\varphi(1) = 1$ for a member of $\Phi$. -/
theorem MemPhi.map_one {φ : ℝ → ℝ} (hφ : MemPhi φ) : φ 1 = 1 := by
  exact hφ.2.2.2.2

/-- Every member of $\Phi$ is strictly positive on $(0, \infty)$. -/
theorem MemPhi.pos {φ : ℝ → ℝ} (hφ : MemPhi φ) {t : ℝ} (ht : 0 < t) : 0 < φ t := by
  have ht1 : 0 < t + 1 := by linarith
  have hlt : φ (t + 1) < φ t := hφ.strictAntiOn ht ht1 (by linarith)
  have hnonneg : 0 ≤ φ (t + 1) := by
    refine le_of_tendsto hφ.tendsto_atTop ?_
    filter_upwards [Filter.eventually_ge_atTop (t + 1)] with s hs
    exact hφ.strictAntiOn.antitoneOn ht1 (ht1.trans_le hs) hs
  exact hnonneg.trans_lt hlt

/-- Every member of $\Phi$ is continuous on $(0, \infty)$. -/
theorem MemPhi.continuousOn {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    ContinuousOn φ (Set.Ioi (0 : ℝ)) :=
  hφ.convexOn.continuousOn isOpen_Ioi

/-- For $\varphi \in \Phi$ and $t > 0$, $\varphi(t) < 1$ holds if and only if $1 < t$. -/
theorem MemPhi.lt_one_iff {φ : ℝ → ℝ} (hφ : MemPhi φ) {t : ℝ} (ht : 0 < t) :
    φ t < 1 ↔ 1 < t := by
  nth_rw 1 [← hφ.map_one]; exact hφ.strictAntiOn.lt_iff_gt ht zero_lt_one

/-- For $\varphi \in \Phi$ and $t > 0$, $\varphi(t) \le 1$ holds if and only if $1 \le t$. -/
theorem MemPhi.le_one_iff {φ : ℝ → ℝ} (hφ : MemPhi φ) {t : ℝ} (ht : 0 < t) :
    φ t ≤ 1 ↔ 1 ≤ t := by
  nth_rw 1 [← hφ.map_one]; exact hφ.strictAntiOn.le_iff_ge ht zero_lt_one

/-- For $\varphi \in \Phi$ and $t > 0$, $\varphi(t) = 1$ holds if and only if $t = 1$. -/
theorem MemPhi.eq_one_iff {φ : ℝ → ℝ} (hφ : MemPhi φ) {t : ℝ} (ht : 0 < t) :
    φ t = 1 ↔ t = 1 := by
  nth_rw 1 [← hφ.map_one]; exact hφ.strictAntiOn.injOn.eq_iff ht zero_lt_one

/-! ### Inverse Function `phiInv` on $(0, \infty)$ -/

/-- The order-reversing inverse $\varphi^{-1}(y) = \sup \{x > 0 : y \le \varphi(x)\}$ of an Orlicz
function $\varphi$ on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def phiInv (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ y ≤ φ x}

/-- Definitional unfolding of `phiInv`. -/
theorem phiInv_def (φ : ℝ → ℝ) (y : ℝ) :
    phiInv φ y = sSup {x : ℝ | 0 < x ∧ y ≤ φ x} := by rfl

private theorem exists_pos_apply_eq {φ : ℝ → ℝ} (hφ : MemPhi φ) {y : ℝ} (hy : 0 < y) :
    ∃ x > 0, φ x = y := by
  obtain ⟨a, ha_le, ha_pos⟩ :=
    ((hφ.tendsto_zero.eventually_ge_atTop y).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hab⟩ :=
    ((hφ.tendsto_atTop.eventually (gt_mem_nhds hy)).and (Filter.eventually_ge_atTop a)).exists
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    hφ.continuousOn.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1
  obtain ⟨x, hx_mem, hφx⟩ := intermediate_value_Icc' hab hcont ⟨hb_lt.le, ha_le⟩
  exact ⟨x, lt_of_lt_of_le ha_pos hx_mem.1, hφx⟩

/-- For $\varphi \in \Phi$ and $x > 0$, $\varphi^{-1}(\varphi(x)) = x$. -/
theorem MemPhi.phiInv_apply {φ : ℝ → ℝ} (hφ : MemPhi φ) {x : ℝ} (hx : 0 < x) :
    phiInv φ (φ x) = x := by
  have hset : {z : ℝ | 0 < z ∧ φ x ≤ φ z} = Set.Ioc 0 x := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    exact and_congr_right fun hz ↦ hφ.strictAntiOn.le_iff_ge hx hz
  rw [phiInv_def, hset, csSup_Ioc hx]

/-- For $\varphi \in \Phi$ and $y > 0$, $\varphi(\varphi^{-1}(y)) = y$. -/
theorem MemPhi.apply_phiInv {φ : ℝ → ℝ} (hφ : MemPhi φ) {y : ℝ} (hy : 0 < y) :
    φ (phiInv φ y) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_pos_apply_eq hφ hy; rw [hφ.phiInv_apply hx]

/-- For $\varphi \in \Phi$ and $y > 0$, $\varphi^{-1}(y) > 0$. -/
theorem MemPhi.phiInv_pos {φ : ℝ → ℝ} (hφ : MemPhi φ) {y : ℝ} (hy : 0 < y) :
    0 < phiInv φ y := by
  obtain ⟨x, hx, rfl⟩ := exists_pos_apply_eq hφ hy; rwa [hφ.phiInv_apply hx]

/-- Normalization $\varphi^{-1}(1) = 1$ for $\varphi \in \Phi$. -/
theorem MemPhi.phiInv_one {φ : ℝ → ℝ} (hφ : MemPhi φ) : phiInv φ 1 = 1 := by
  simpa [hφ.map_one] using hφ.phiInv_apply zero_lt_one

/-- For $\varphi \in \Phi$, the inverse $\varphi^{-1}$ is strictly decreasing on $(0, \infty)$. -/
theorem MemPhi.strictAntiOn_phiInv {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    StrictAntiOn (phiInv φ) (Set.Ioi (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  by_contra hle; push Not at hle
  have hanti := hφ.strictAntiOn.antitoneOn (hφ.phiInv_pos hy₁) (hφ.phiInv_pos hy₂) hle
  rw [hφ.apply_phiInv hy₁, hφ.apply_phiInv hy₂] at hanti; linarith

/-- For $\varphi \in \Phi$, the inverse $\varphi^{-1}$ is continuous on $(0, \infty)$. -/
theorem MemPhi.continuousOn_phiInv {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    ContinuousOn (phiInv φ) (Set.Ioi (0 : ℝ)) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  set x₀ := phiInv φ y₀
  have hx₀ : 0 < x₀ := hφ.phiInv_pos hy₀
  set δ := min (x₀ / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hx₀) (half_pos hε)
  have hx₀_sub : 0 < x₀ - δ := by linarith [min_le_left (x₀ / 2) (ε / 2)]
  have hx₀_add : 0 < x₀ + δ := by linarith
  have hy_lo : φ (x₀ + δ) < y₀ :=
    (hφ.strictAntiOn hx₀ hx₀_add (by linarith)).trans_eq (hφ.apply_phiInv hy₀)
  have hy_hi : y₀ < φ (x₀ - δ) :=
    (hφ.apply_phiInv hy₀).symm.trans_lt (hφ.strictAntiOn hx₀_sub hx₀ (by linarith))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hy_lo hy_hi)
  refine ⟨η, hη, fun y hy_dist ↦ ?_⟩
  obtain ⟨hy₁, hy₂⟩ := hball hy_dist
  have hy_pos : 0 < y := (hφ.pos hx₀_add).trans hy₁
  have h_left : x₀ - δ < phiInv φ y :=
    (hφ.phiInv_apply hx₀_sub).symm.trans_lt (hφ.strictAntiOn_phiInv hy_pos (hφ.pos hx₀_sub) hy₂)
  have h_right : phiInv φ y < x₀ + δ :=
    (hφ.strictAntiOn_phiInv (hφ.pos hx₀_add) hy_pos hy₁).trans_eq (hφ.phiInv_apply hx₀_add)
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### Right Derivative `rightDeriv` -/

/-- The right-hand derivative $f'_r(a)$ of $f : \mathbb{R} \to \mathbb{R}$ at $a$, defined as
`derivWithin f (Set.Ioi a) a`. -/
@[nolint defsWithUnderscore]
noncomputable def rightDeriv (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin f (Set.Ioi a) a

/-- Definitional unfolding of `rightDeriv`. -/
theorem rightDeriv_def (f : ℝ → ℝ) (a : ℝ) :
    rightDeriv f a = derivWithin f (Set.Ioi a) a := by rfl

/-- Every $\varphi \in \Phi$ is right-differentiable at every $a > 0$ with right derivative
`rightDeriv φ a`. -/
theorem MemPhi.hasDerivWithinAt_rightDeriv {φ : ℝ → ℝ} (hφ : MemPhi φ) {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt φ (rightDeriv φ a) (Set.Ioi a) a := by
  rw [rightDeriv_def]
  exact hφ.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by simpa [isOpen_Ioi.interior_eq] using ha)

/-- For $\varphi \in \Phi$, the right derivative at $1$ is strictly negative. -/
theorem MemPhi.rightDeriv_one_neg {φ : ℝ → ℝ} (hφ : MemPhi φ) : rightDeriv φ 1 < 0 := by
  rw [rightDeriv_def]
  have hmem : (1 : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simp [isOpen_Ioi.interior_eq]
  have hle : derivWithin φ (Set.Ioi 1) 1 ≤ slope φ 1 2 :=
    hφ.convexOn.rightDeriv_le_slope_of_mem_interior hmem (by norm_num) one_lt_two
  have hlt : slope φ 1 2 < 0 := by
    rw [slope_def_field]; linarith [hφ.strictAntiOn zero_lt_one zero_lt_two one_lt_two]
  exact hle.trans_lt hlt

/-- As $y \to 1^-$, the difference quotient $(\varphi^{-1}(y) - 1) / (y - 1)$ converges to
$(\varphi'_r(1))^{-1}$. -/
theorem MemPhi.tendsto_phiInv_slope_one_left {φ : ℝ → ℝ} (hφ : MemPhi φ) :
    Filter.Tendsto (fun y : ℝ ↦ (phiInv φ y - 1) / (y - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (rightDeriv φ 1)⁻¹) := by
  have hderiv : Filter.Tendsto (slope φ 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (rightDeriv φ 1)) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (hφ.hasDerivWithinAt_rightDeriv zero_lt_one)
  have hinv_slope : Filter.Tendsto (fun x : ℝ ↦ (x - 1) / (φ x - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (rightDeriv φ 1)⁻¹) := by
    refine (hderiv.inv₀ hφ.rightDeriv_one_neg.ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _hx
    rw [slope_def_field, hφ.map_one, inv_div]
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin)
      fun _ hy ↦ ⟨hy.1, hy.2⟩
  have hphiInv_tendsto :
      Filter.Tendsto (phiInv φ) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 1 (Set.Ioi 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont := hφ.continuousOn_phiInv.continuousAt (Ioi_mem_nhds zero_lt_one)
      simpa [hφ.phiInv_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with y hy
      exact hφ.phiInv_one.symm.trans_lt (hφ.strictAntiOn_phiInv hy.1 zero_lt_one hy.2)
  refine (hinv_slope.comp hphiInv_tendsto).congr' ?_
  filter_upwards [hIoo] with y hy
  simp only [Function.comp_apply, hφ.apply_phiInv hy.1]

/-! ### Multivariate Orlicz Class $\Phi_m$ and Ray Root `orliczRayRoot` -/

/-- A function $\varphi : (\mathrm{Fin}\, m \to \mathbb{R}) \to \mathbb{R}$ belongs to the
multivariate Orlicz class on the open positive orthant $(0, \infty)^m$ ($m \ge 1$) if it is
convex and strictly positive on $(0, \infty)^m$, coordinatewise non-increasing, strictly decreasing
under simultaneous strict increase of all coordinates, and along every positive ray
$t \mapsto \varphi(x / t)$ takes a value $< 1$ at some $t > 0$ and tends to $+\infty$ as
$t \to +\infty$. -/
@[nolint defsWithUnderscore]
def MemPhiMulti {m : ℕ} (φ : (Fin m → ℝ) → ℝ) : Prop :=
  0 < m ∧
    ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ ∧
    (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j ≤ y j) → φ y ≤ φ x) ∧
    (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j < y j) → φ y < φ x) ∧
    (∀ x : Fin m → ℝ, (∀ j, 0 < x j) → 0 < φ x) ∧
    (∀ x : Fin m → ℝ, (∀ j, 0 < x j) →
      (∃ t > 0, φ (fun j ↦ x j / t) < 1) ∧
      Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop)

/-- Definitional unfolding of `MemPhiMulti`. -/
theorem memPhiMulti_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) :
    MemPhiMulti φ =
      (0 < m ∧
        ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ ∧
        (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j ≤ y j) → φ y ≤ φ x) ∧
        (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j < y j) → φ y < φ x) ∧
        (∀ x : Fin m → ℝ, (∀ j, 0 < x j) → 0 < φ x) ∧
        (∀ x : Fin m → ℝ, (∀ j, 0 < x j) →
          (∃ t > 0, φ (fun j ↦ x j / t) < 1) ∧
          Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop)) := by
  rfl

/-- Logical characterization of `MemPhiMulti`. -/
@[simp, grind =]
theorem memPhiMulti_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} :
    MemPhiMulti φ ↔
      0 < m ∧
        ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ ∧
        (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j ≤ y j) → φ y ≤ φ x) ∧
        (∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 < x j) → (∀ j, x j < y j) → φ y < φ x) ∧
        (∀ x : Fin m → ℝ, (∀ j, 0 < x j) → 0 < φ x) ∧
        (∀ x : Fin m → ℝ, (∀ j, 0 < x j) →
          (∃ t > 0, φ (fun j ↦ x j / t) < 1) ∧
          Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop) := by
  rfl

/-- Positivity of the ambient dimension for `MemPhiMulti`. -/
theorem MemPhiMulti.dim_pos {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ) : 0 < m := by
  exact hφ.1

/-- Convexity of a multivariate Orlicz function on the open positive orthant. -/
theorem MemPhiMulti.convexOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ := by
  exact hφ.2.1

/-- Coordinatewise antitonicity of a multivariate Orlicz function on the positive orthant. -/
theorem MemPhiMulti.antitone_of_le {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {x y : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j ≤ y j) : φ y ≤ φ x := by
  exact hφ.2.2.1 hx hxy

/-- Strict decrease of a multivariate Orlicz function when every coordinate strictly increases. -/
theorem MemPhiMulti.strictAnti_of_lt {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {x y : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hxy : ∀ j, x j < y j) : φ y < φ x := by
  exact hφ.2.2.2.1 hx hxy

/-- Every multivariate Orlicz function is strictly positive on $(0, \infty)^m$. -/
theorem MemPhiMulti.pos {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) : 0 < φ x := by
  exact hφ.2.2.2.2.1 x hx

/-- Existence of a positive parameter $t > 0$ with $\varphi(x / t) < 1$ along every positive ray
$x \in (0, \infty)^m$. -/
theorem MemPhiMulti.exists_ray_lt_one {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) : ∃ t > 0, φ (fun j ↦ x j / t) < 1 := by
  exact (hφ.2.2.2.2.2 x hx).1

/-- Ray limit $\lim_{t \to +\infty} \varphi(x / t) = +\infty$ for a multivariate Orlicz
function. -/
theorem MemPhiMulti.tendsto_ray_atTop {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop := by
  exact (hφ.2.2.2.2.2 x hx).2

private theorem isOpen_posOrthant (m : ℕ) : IsOpen {x : Fin m → ℝ | ∀ j, 0 < x j} := by
  have h : {x : Fin m → ℝ | ∀ j, 0 < x j} =
      ⋂ j : Fin m, (fun x : Fin m → ℝ ↦ x j) ⁻¹' Set.Ioi 0 := by ext x; simp
  rw [h]; exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)

/-- Every multivariate Orlicz function is continuous on the open positive orthant $(0, \infty)^m$.
-/
theorem MemPhiMulti.continuousOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ) :
    ContinuousOn φ {x : Fin m → ℝ | ∀ j, 0 < x j} :=
  hφ.convexOn.continuousOn (isOpen_posOrthant m)

/-- Along any positive ray $t \mapsto \varphi(a / t)$, a multivariate Orlicz function is strictly
increasing on $(0, \infty)$. -/
theorem MemPhiMulti.strictMonoOn_ray {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) :
    StrictMonoOn (fun t : ℝ ↦ φ (fun j ↦ a j / t)) (Set.Ioi (0 : ℝ)) := fun _ ht₁ _ ht₂ ht₁₂ ↦
  hφ.strictAnti_of_lt (fun j ↦ div_pos (ha j) ht₂) fun j ↦ div_lt_div_of_pos_left (ha j) ht₁ ht₁₂

private theorem continuousOn_ray {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) :
    ContinuousOn (fun t : ℝ ↦ φ (fun j ↦ a j / t)) (Set.Ioi (0 : ℝ)) :=
  hφ.continuousOn.comp
    (continuousOn_pi.mpr fun _ ↦ continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
    fun _ ht j ↦ div_pos (ha j) ht

/-- The implicit ray-root functional $\sup \{t > 0 : \varphi(a_1/t, \dots, a_m/t) \le 1\}$
associated to $\varphi : (\mathrm{Fin}\, m \to \mathbb{R}) \to \mathbb{R}$ and
$a \in (0, \infty)^m$. -/
@[nolint defsWithUnderscore]
noncomputable def orliczRayRoot {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (a : Fin m → ℝ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ φ (fun j ↦ a j / t) ≤ 1}

/-- Definitional unfolding of `orliczRayRoot`. -/
theorem orliczRayRoot_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (a : Fin m → ℝ) :
    orliczRayRoot φ a = sSup {t : ℝ | 0 < t ∧ φ (fun j ↦ a j / t) ≤ 1} := by rfl

private theorem exists_ray_eq_one {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) : ∃ t > 0, φ (fun j ↦ a j / t) = 1 := by
  obtain ⟨t₁, ht₁_pos, ht₁_lt⟩ := hφ.exists_ray_lt_one ha
  obtain ⟨t₂, ht₂_ge, ht₁₂⟩ :=
    (((hφ.tendsto_ray_atTop ha).eventually_ge_atTop 1).and (Filter.eventually_ge_atTop t₁)).exists
  have hcont := (continuousOn_ray hφ ha).mono fun t (ht : t ∈ Set.Icc t₁ t₂) ↦
    lt_of_lt_of_le ht₁_pos ht.1
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht₁₂ hcont ⟨ht₁_lt.le, ht₂_ge⟩
  exact ⟨t₀, lt_of_lt_of_le ht₁_pos ht₀_mem.1, ht₀_eq⟩

private theorem orliczRayRoot_eq_of_apply_div_eq_one {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (heq : φ (fun j ↦ a j / t₀) = 1) : orliczRayRoot φ a = t₀ := by
  have hset : {t : ℝ | 0 < t ∧ φ (fun j ↦ a j / t) ≤ 1} = Set.Ioc 0 t₀ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    exact and_congr_right fun ht ↦ heq ▸ (hφ.strictMonoOn_ray ha).le_iff_le ht ht₀
  rw [orliczRayRoot_def, hset, csSup_Ioc ht₀]

/-- For $\varphi \in \Phi_m$ and $a \in (0, \infty)^m$, the ray root is strictly positive. -/
theorem MemPhiMulti.orliczRayRoot_pos {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) : 0 < orliczRayRoot φ a := by
  obtain ⟨t₀, ht₀, heq⟩ := exists_ray_eq_one hφ ha
  rwa [orliczRayRoot_eq_of_apply_div_eq_one hφ ha ht₀ heq]

/-- For $\varphi \in \Phi_m$ and $a \in (0, \infty)^m$, the ray root satisfies the implicit
normalization $\varphi(a / \mathrm{orliczRayRoot}\,\varphi\,a) = 1$. -/
theorem MemPhiMulti.apply_div_orliczRayRoot {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) : φ (fun j ↦ a j / orliczRayRoot φ a) = 1 := by
  obtain ⟨t₀, ht₀, heq⟩ := exists_ray_eq_one hφ ha
  rwa [orliczRayRoot_eq_of_apply_div_eq_one hφ ha ht₀ heq]

/-- For $\varphi \in \Phi_m$, $a \in (0, \infty)^m$, and $t > 0$, $\varphi(a / t) = 1$ holds if
and only if `orliczRayRoot φ a = t`. -/
theorem MemPhiMulti.apply_div_eq_one_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {t : ℝ} (ht : 0 < t) :
    φ (fun j ↦ a j / t) = 1 ↔ orliczRayRoot φ a = t :=
  ⟨orliczRayRoot_eq_of_apply_div_eq_one hφ ha ht, fun h ↦ h ▸ hφ.apply_div_orliczRayRoot ha⟩

/-- For $\varphi \in \Phi_m$, $a \in (0, \infty)^m$, and $t > 0$, $\varphi(a / t) \le 1$ holds if
and only if `t ≤ orliczRayRoot φ a`. -/
theorem MemPhiMulti.apply_div_le_one_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {t : ℝ} (ht : 0 < t) :
    φ (fun j ↦ a j / t) ≤ 1 ↔ t ≤ orliczRayRoot φ a := by
  rw [← hφ.apply_div_orliczRayRoot ha]
  exact (hφ.strictMonoOn_ray ha).le_iff_le ht (hφ.orliczRayRoot_pos ha)

/-- Coordinatewise monotonicity of `orliczRayRoot` on $(0, \infty)^m$. -/
theorem MemPhiMulti.orliczRayRoot_mono {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a b : Fin m → ℝ} (ha : ∀ j, 0 < a j) (hab : ∀ j, a j ≤ b j) :
    orliczRayRoot φ a ≤ orliczRayRoot φ b := by
  have hb : ∀ j, 0 < b j := fun j ↦ (ha j).trans_le (hab j)
  have hta : 0 < orliczRayRoot φ a := hφ.orliczRayRoot_pos ha
  rw [← hφ.apply_div_le_one_iff hb hta]
  exact (hφ.antitone_of_le (fun j ↦ div_pos (ha j) hta)
    fun j ↦ div_le_div_of_nonneg_right (hab j) hta.le).trans_eq (hφ.apply_div_orliczRayRoot ha)

/-- Positive $1$-homogeneity of `orliczRayRoot` on $(0, \infty)^m$. -/
theorem MemPhiMulti.orliczRayRoot_smul_pos {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {c : ℝ} (hc : 0 < c) :
    orliczRayRoot φ (c • a) = c * orliczRayRoot φ a := by
  have hca : ∀ j, 0 < (c • a) j := fun j ↦ mul_pos hc (ha j)
  have ht : 0 < c * orliczRayRoot φ a := mul_pos hc (hφ.orliczRayRoot_pos ha)
  rw [← hφ.apply_div_eq_one_iff hca ht]
  have hdiv : (fun j ↦ (c • a) j / (c * orliczRayRoot φ a)) = fun j ↦ a j / orliczRayRoot φ a := by
    ext j; exact mul_div_mul_left (a j) (orliczRayRoot φ a) hc.ne'
  rw [hdiv, hφ.apply_div_orliczRayRoot ha]

/-- Diagonal identity property of `orliczRayRoot` when $\varphi(1, \dots, 1) = 1$. -/
theorem MemPhiMulti.orliczRayRoot_const_of_apply_one {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (hφ : MemPhiMulti φ) {c : ℝ} (hc : 0 < c) (hone : φ (fun _ ↦ 1) = 1) :
    orliczRayRoot φ (fun _ ↦ c) = c := by
  rw [← hφ.apply_div_eq_one_iff (fun _ ↦ hc) hc]
  simpa [div_self hc.ne'] using hone

/-- Continuity of `orliczRayRoot φ` on the open positive orthant $(0, \infty)^m$. -/
theorem MemPhiMulti.continuousOn_orliczRayRoot {m : ℕ} {φ : (Fin m → ℝ) → ℝ} (hφ : MemPhiMulti φ) :
    ContinuousOn (orliczRayRoot φ) {a : Fin m → ℝ | ∀ j, 0 < a j} := by
  intro a₀ ha₀
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  set t₀ := orliczRayRoot φ a₀
  have ht₀ : 0 < t₀ := hφ.orliczRayRoot_pos ha₀
  set η := min ((1 : ℝ) / 2) (ε / (2 * t₀))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have h1mη : 0 < 1 - η := by linarith [min_le_left ((1 : ℝ) / 2) (ε / (2 * t₀))]
  have h1pη : 0 < 1 + η := by linarith
  have h_ev : ∀ᶠ a : Fin m → ℝ in nhds a₀, ∀ j, (1 - η) * a₀ j ≤ a j ∧ a j ≤ (1 + η) * a₀ j := by
    rw [Filter.eventually_all]; intro j
    have hlt₁ : (1 - η) * a₀ j < a₀ j := by nlinarith [ha₀ j, hη]
    have hlt₂ : a₀ j < (1 + η) * a₀ j := by nlinarith [ha₀ j, hη]
    have hcont : ContinuousAt (fun a : Fin m → ℝ ↦ a j) a₀ := (continuous_apply j).continuousAt
    filter_upwards [hcont.eventually (Ioo_mem_nhds hlt₁ hlt₂)] with a ha
    exact ⟨ha.1.le, ha.2.le⟩
  filter_upwards [h_ev] with a ha_bounds
  have h_lo : (1 - η) * t₀ ≤ orliczRayRoot φ a :=
    (hφ.orliczRayRoot_smul_pos ha₀ h1mη).symm.trans_le
      (hφ.orliczRayRoot_mono (fun j ↦ mul_pos h1mη (ha₀ j)) fun j ↦ (ha_bounds j).1)
  have ha_pos : ∀ j, 0 < a j := fun j ↦ (mul_pos h1mη (ha₀ j)).trans_le (ha_bounds j).1
  have h_hi : orliczRayRoot φ a ≤ (1 + η) * t₀ :=
    (hφ.orliczRayRoot_mono ha_pos fun j ↦ (ha_bounds j).2).trans_eq
      (hφ.orliczRayRoot_smul_pos ha₀ h1pη)
  have hηt₀ : η * t₀ < ε := by
    have hmul : η * t₀ ≤ (ε / (2 * t₀)) * t₀ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht₀.le
    have hsimp : (ε / (2 * t₀)) * t₀ = ε / 2 := by field_simp [ht₀.ne']
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### Separable Sums, Sandwich Bounds, Linear Combinations, and Perturbation Derivatives -/

private theorem convex_posOrthant (m : ℕ) : Convex ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} := by
  intro x hx y hy u v hu hv huv j
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huv; subst huv; simpa using hy j
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_pos_of_pos_of_nonneg (mul_pos hu' (hx j)) (mul_nonneg hv (hy j).le)

/-- Separable sums $\sum_{j=1}^m \varphi_j(x_j)$ of univariate Orlicz functions $\varphi_j \in \Phi$
belong to $\Phi_m$ for every $m > 0$. -/
theorem memPhiMulti_sum {m : ℕ} (hm : 0 < m) {φ : Fin m → ℝ → ℝ} (hφ : ∀ j, MemPhi (φ j)) :
    MemPhiMulti (fun x ↦ ∑ j, φ j (x j)) := by
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_posOrthant m, fun x hx y hy u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [smul_eq_mul] using (hφ j).convexOn.2 (hx j) (hy j) hu hv huv
  · exact fun x y hx hxy ↦ Finset.sum_le_sum fun j _ ↦
      (hφ j).strictAntiOn.antitoneOn (hx j) ((hx j).trans_le (hxy j)) (hxy j)
  · exact fun x y hx hxy ↦ Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦
      (hφ j).strictAntiOn (hx j) ((hx j).trans (hxy j)) (hxy j)
  · exact fun x hx ↦
      Finset.sum_pos (fun j _ ↦ (hφ j).pos (hx j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  · intro x hx; refine ⟨?_, ?_⟩
    · have hzero : Filter.Tendsto (fun t : ℝ ↦ ∑ j : Fin m, φ j (x j / t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
        tendsto_sum_zero Finset.univ fun j _ ↦
          (hφ j).tendsto_atTop.comp (tendsto_const_div_nhdsGT_zero (hx j))
      obtain ⟨t, ht_lt, ht_pos⟩ :=
        ((hzero.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
      exact ⟨t, ht_pos, ht_lt⟩
    · let j₀ : Fin m := ⟨0, hm⟩
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_
        ((hφ j₀).tendsto_zero.comp (tendsto_const_div_atTop_nhdsGT_zero (hx j₀)))
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact Finset.single_le_sum (fun j _ ↦ ((hφ j).pos (div_pos (hx j) ht)).le)
        (Finset.mem_univ j₀)

/-- Exact formula for the ray root of a constant vector under an $m$-fold separable sum
$\sum_{j=1}^m \varphi_0(x_j)$. -/
theorem orliczRayRoot_sum_const {m : ℕ} (hm : 0 < m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀)
    {c : ℝ} (hc : 0 < c) :
    orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) (fun _ ↦ c) =
      c / phiInv φ₀ (1 / (m : ℝ)) := by
  have hΦ := memPhiMulti_sum hm fun _ : Fin m ↦ hφ
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv_pos : 0 < phiInv φ₀ (1 / (m : ℝ)) := hφ.phiInv_pos (div_pos zero_lt_one hm_pos)
  rw [← hΦ.apply_div_eq_one_iff (fun _ ↦ hc) (div_pos hc hinv_pos)]
  simp only [div_div_cancel₀ hc.ne', hφ.apply_phiInv (div_pos zero_lt_one hm_pos),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hm_pos.ne'

/-- Jensen upper bound on the ray root of an $m$-fold separable sum in terms of the arithmetic mean
of the coordinates. -/
theorem orliczRayRoot_sum_le_avg {m : ℕ} (hm : 0 < m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) :
    orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) a ≤
      ((∑ j, a j) / (m : ℝ)) / phiInv φ₀ (1 / (m : ℝ)) := by
  have hΦ := memPhiMulti_sum hm fun _ : Fin m ↦ hφ
  set t := orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) a
  have ht : 0 < t := hΦ.orliczRayRoot_pos ha
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin m)), (1 / (m : ℝ)) = 1 := by simp [hm_pos.ne']
  have hjensen := hφ.convexOn.map_sum_le (fun _ _ ↦ by positivity) hw_sum
    fun j _ ↦ div_pos (ha j) ht
  have havg_pos : 0 < ((∑ j, a j) / (m : ℝ)) / t :=
    div_pos (div_pos (Finset.sum_pos (fun j _ ↦ ha j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩) hm_pos) ht
  have h_arg : (∑ j : Fin m, (1 / (m : ℝ)) • (a j / t)) = ((∑ j, a j) / (m : ℝ)) / t := by
    simp only [smul_eq_mul, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hsum_eq : ∑ j : Fin m, φ₀ (a j / t) = 1 := hΦ.apply_div_orliczRayRoot ha
  have h_rhs : (∑ j : Fin m, (1 / (m : ℝ)) • φ₀ (a j / t)) = 1 / (m : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_eq, mul_one]
  rw [h_arg, h_rhs] at hjensen
  have hinv_pos : 0 < phiInv φ₀ (1 / (m : ℝ)) := hφ.phiInv_pos (div_pos zero_lt_one hm_pos)
  have h_anti :=
    hφ.strictAntiOn_phiInv.antitoneOn (hφ.pos havg_pos) (div_pos zero_lt_one hm_pos) hjensen
  rw [hφ.phiInv_apply havg_pos] at h_anti
  rw [le_div_iff₀ hinv_pos]
  have h_prod := (le_div_iff₀ ht).mp h_anti
  linarith

/-- Sandwich bounds on the ray root of $\sum_{j=1}^m \varphi_0(x_j)$ when $r \le a_j \le R$ for
all $j$. -/
theorem orliczRayRoot_sum_const_bounds {m : ℕ} (hm : 0 < m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀)
    {a : Fin m → ℝ} {r R : ℝ} (hr₀ : 0 < r) (hr : ∀ j, r ≤ a j) (hR : ∀ j, a j ≤ R) :
    r / phiInv φ₀ (1 / (m : ℝ)) ≤ orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) a ∧
      orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) a ≤ R / phiInv φ₀ (1 / (m : ℝ)) := by
  have hΦ := memPhiMulti_sum hm fun _ : Fin m ↦ hφ
  have ha : ∀ j, 0 < a j := fun j ↦ hr₀.trans_le (hr j)
  refine ⟨(orliczRayRoot_sum_const hm hφ hr₀).symm.trans_le
    (hΦ.orliczRayRoot_mono (fun _ ↦ hr₀) hr), (orliczRayRoot_sum_le_avg hm hφ ha).trans ?_⟩
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine div_le_div_of_nonneg_right ((div_le_iff₀ hm_pos).mpr ?_)
    (hφ.phiInv_pos (div_pos zero_lt_one hm_pos)).le
  calc ∑ j : Fin m, a j ≤ ∑ _j : Fin m, R := Finset.sum_le_sum fun j _ ↦ hR j
    _ = R * (m : ℝ) := by simp [mul_comm]

/-- Nonnegative linear combinations
$(x_0, x_1) \mapsto \alpha \varphi_1(x_0) + \beta \varphi_2(x_1)$ with $\alpha, \beta \ge 0$,
$\alpha + \beta > 0$, and $\varphi_1, \varphi_2 \in \Phi$ belong to $\Phi_2$. -/
theorem memPhiMulti_linearComb {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    MemPhiMulti (fun x : Fin 2 → ℝ ↦ α * φ₁ (x 0) + β * φ₂ (x 1)) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_posOrthant 2, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hc₁ := hφ₁.convexOn.2 (hx 0) (hy 0) hu hv huv
    have hc₂ := hφ₂.convexOn.2 (hx 1) (hy 1) hu hv huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc₁ hc₂ ⊢; nlinarith
  · intro x y hx hxy
    have h₁ := hφ₁.strictAntiOn.antitoneOn (hx 0) ((hx 0).trans_le (hxy 0)) (hxy 0)
    have h₂ := hφ₂.strictAntiOn.antitoneOn (hx 1) ((hx 1).trans_le (hxy 1)) (hxy 1)
    nlinarith
  · intro x y hx hxy
    have h₁ := hφ₁.strictAntiOn (hx 0) ((hx 0).trans (hxy 0)) (hxy 0)
    have h₂ := hφ₂.strictAntiOn (hx 1) ((hx 1).trans (hxy 1)) (hxy 1)
    rcases eq_or_lt_of_le hα with rfl | hα' <;> nlinarith
  · intro x hx
    have h₁ : 0 < φ₁ (x 0) := hφ₁.pos (hx 0)
    have h₂ : 0 < φ₂ (x 1) := hφ₂.pos (hx 1)
    rcases eq_or_lt_of_le hα with rfl | hα' <;> nlinarith
  · intro x hx; refine ⟨?_, ?_⟩
    · have hzero : Filter.Tendsto (fun t : ℝ ↦ α * φ₁ (x 0 / t) + β * φ₂ (x 1 / t))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
        simpa using
          ((hφ₁.tendsto_atTop.comp (tendsto_const_div_nhdsGT_zero (hx 0))).const_mul α).add
            ((hφ₂.tendsto_atTop.comp (tendsto_const_div_nhdsGT_zero (hx 1))).const_mul β)
      obtain ⟨t, ht_lt, ht_pos⟩ :=
        ((hzero.eventually (gt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
      exact ⟨t, ht_pos, ht_lt⟩
    · rcases eq_or_lt_of_le hα with rfl | hα'
      · simp only [zero_add] at hαβ
        simpa using Filter.Tendsto.const_mul_atTop hαβ
          (hφ₂.tendsto_zero.comp (tendsto_const_div_atTop_nhdsGT_zero (hx 1)))
      · refine Filter.tendsto_atTop_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop hα'
            (hφ₁.tendsto_zero.comp (tendsto_const_div_atTop_nhdsGT_zero (hx 0))))
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        dsimp only [Function.comp_apply]
        linarith [mul_nonneg hβ (hφ₂.pos (div_pos (hx 1) ht)).le]

/-- The perturbed two-variable ray root solving
$\varphi_1(a / t) + \varepsilon \varphi_2(b / t) = 1$ for $\varepsilon > 0$, extended by $a$ for
$\varepsilon \le 0$. -/
@[nolint defsWithUnderscore]
noncomputable def orliczPerturbRoot (φ₁ φ₂ : ℝ → ℝ) (ε a b : ℝ) : ℝ :=
  if 0 < ε then orliczRayRoot (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) ![a, b] else a

/-- Definitional unfolding of `orliczPerturbRoot`. -/
theorem orliczPerturbRoot_def (φ₁ φ₂ : ℝ → ℝ) (ε a b : ℝ) :
    orliczPerturbRoot φ₁ φ₂ ε a b =
      if 0 < ε then orliczRayRoot (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) ![a, b] else a :=
  by rfl

/-- Evaluation of `orliczPerturbRoot` at $\varepsilon \le 0$. -/
@[simp, grind =]
theorem orliczPerturbRoot_of_nonpos {φ₁ φ₂ : ℝ → ℝ} {ε a b : ℝ} (hε : ε ≤ 0) :
    orliczPerturbRoot φ₁ φ₂ ε a b = a := by
  rw [orliczPerturbRoot_def]
  split_ifs with h
  · linarith
  · rfl

/-- Evaluation of `orliczPerturbRoot` at $\varepsilon > 0$. -/
theorem orliczPerturbRoot_of_pos {φ₁ φ₂ : ℝ → ℝ} {ε a b : ℝ} (hε : 0 < ε) :
    orliczPerturbRoot φ₁ φ₂ ε a b =
      orliczRayRoot (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) ![a, b] := by
  rw [orliczPerturbRoot_def, ite_eq_left_iff.mpr fun h ↦ absurd hε h]

/-- Positivity of `orliczPerturbRoot` for $a, b > 0$. -/
theorem orliczPerturbRoot_pos {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {ε a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < orliczPerturbRoot φ₁ φ₂ ε a b := by
  rw [orliczPerturbRoot_def]; split_ifs with hε
  · have hΦ : MemPhiMulti (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) := by
      simpa [one_mul] using memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one hε.le (by linarith)
    exact hΦ.orliczRayRoot_pos (Fin.forall_fin_two.mpr ⟨by simpa using ha, by simpa using hb⟩)
  · exact ha

/-- Implicit equation satisfied by `orliczPerturbRoot` when $\varepsilon, a, b > 0$. -/
theorem orliczPerturbRoot_eq {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    φ₁ (a / orliczPerturbRoot φ₁ φ₂ ε a b) +
      ε * φ₂ (b / orliczPerturbRoot φ₁ φ₂ ε a b) = 1 := by
  have hΦ : MemPhiMulti (fun x : Fin 2 → ℝ ↦ φ₁ (x 0) + ε * φ₂ (x 1)) := by
    simpa [one_mul] using memPhiMulti_linearComb hφ₁ hφ₂ zero_le_one hε.le (by linarith)
  have hab : ∀ j : Fin 2, 0 < (![a, b]) j :=
    Fin.forall_fin_two.mpr ⟨by simpa using ha, by simpa using hb⟩
  rw [orliczPerturbRoot_of_pos hε]
  simpa using hΦ.apply_div_orliczRayRoot hab

/-- For $\varepsilon, a, b > 0$, `orliczPerturbRoot φ₁ φ₂ ε a b < a`. -/
theorem orliczPerturbRoot_lt_left {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    orliczPerturbRoot φ₁ φ₂ ε a b < a := by
  set t := orliczPerturbRoot φ₁ φ₂ ε a b
  have ht : 0 < t := orliczPerturbRoot_pos hφ₁ hφ₂ ha hb
  have heq := orliczPerturbRoot_eq hφ₁ hφ₂ hε ha hb
  have hlt1 : φ₁ (a / t) < 1 := by linarith [mul_pos hε (hφ₂.pos (div_pos hb ht))]
  have hdiv := (lt_div_iff₀ ht).mp ((hφ₁.lt_one_iff (div_pos ha ht)).mp hlt1)
  linarith

private theorem perturb_box_estimates {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂)
    {r R ε a b : ℝ} (hr : 0 < r) (hp : (a, b) ∈ Set.Icc r R ×ˢ Set.Icc r R)
    (hε : 0 < ε) :
    let t := orliczPerturbRoot φ₁ φ₂ ε a b
    0 < t ∧ t < a ∧ 0 < φ₂ (b / t) ∧ φ₂ (b / t) ≤ φ₂ (r / R) ∧
      phiInv φ₁ (1 - ε * φ₂ (b / t)) = a / t := by
  have ha : 0 < a := hr.trans_le hp.1.1
  have hb : 0 < b := hr.trans_le hp.2.1
  have hR : 0 < R := ha.trans_le hp.1.2
  set t := orliczPerturbRoot φ₁ φ₂ ε a b
  have ht : 0 < t := orliczPerturbRoot_pos hφ₁ hφ₂ ha hb
  have hta : t < a := orliczPerturbRoot_lt_left hφ₁ hφ₂ hε ha hb
  have hbt : r / R ≤ b / t :=
    (div_le_div₀ hb.le hp.2.1 ha hp.1.2).trans (div_le_div_of_nonneg_left hb.le ht hta.le)
  have hφ₂_le : φ₂ (b / t) ≤ φ₂ (r / R) :=
    hφ₂.strictAntiOn.antitoneOn (div_pos hr hR) (div_pos hb ht) hbt
  have hy_eq : φ₁ (a / t) = 1 - ε * φ₂ (b / t) := by
    linarith [orliczPerturbRoot_eq hφ₁ hφ₂ hε ha hb]
  refine ⟨ht, hta, hφ₂.pos (div_pos hb ht), hφ₂_le, ?_⟩
  rw [← hy_eq, hφ₁.phiInv_apply (div_pos ha ht)]

/-- Uniform convergence of `(a, b) ↦ orliczPerturbRoot φ₁ φ₂ ε a b` to `(a, b) ↦ a` on compact
boxes $[r, R] \times [r, R] \subset (0, \infty)^2$ as $\varepsilon \to 0^+$. -/
theorem tendstoUniformlyOn_orliczPerturbRoot {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    TendstoUniformlyOn (fun ε (p : ℝ × ℝ) ↦ orliczPerturbRoot φ₁ φ₂ ε p.1 p.2)
      (fun p : ℝ × ℝ ↦ p.1) (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc r R ×ˢ Set.Icc r R) := by
  have hR_pos : 0 < R := hr.trans_le hrR
  set M := φ₂ (r / R)
  have hM_pos : 0 < M := hφ₂.pos (div_pos hr hR_pos)
  have h_lim : Filter.Tendsto (fun ε : ℝ ↦ R * (1 - (phiInv φ₁ (1 - ε * M))⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hy : Filter.Tendsto (fun ε : ℝ ↦ 1 - ε * M) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).mul_const M) using 2 <;>
        simp [mul_comm]
    have hcont := hφ₁.continuousOn_phiInv.continuousAt (Ioi_mem_nhds zero_lt_one)
    have hphi : Filter.Tendsto (fun ε : ℝ ↦ phiInv φ₁ (1 - ε * M))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h := hcont.tendsto.comp hy
      rwa [hφ₁.phiInv_one] at h
    convert (tendsto_const_nhds (x := R)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hphi.inv₀ one_ne_zero)) using 2
    norm_num
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  filter_upwards [nhdsGT_zero_Ioo (div_pos zero_lt_one (mul_pos zero_lt_two hM_pos)),
    h_lim.eventually (Metric.ball_mem_nhds 0 hδ)] with ε hε_Ioo hε_ball ⟨a, b⟩ hp
  obtain ⟨ht, hta, _hφ₂_pos, hφ₂_le, hphi_eq⟩ := perturb_box_estimates hφ₁ hφ₂ hr hp hε_Ioo.1
  have ha : 0 < a := hr.trans_le hp.1.1
  have h1mεM : 0 < 1 - ε * M := by
    have hlt := (lt_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp hε_Ioo.2
    linarith
  set y := 1 - ε * φ₂ (b / orliczPerturbRoot φ₁ φ₂ ε a b)
  have hy_ge : 1 - ε * M ≤ y := by nlinarith [hε_Ioo.1]
  have hy_pos : 0 < y := h1mεM.trans_le hy_ge
  have hphi_pos : 0 < phiInv φ₁ y := hφ₁.phiInv_pos hy_pos
  have ht_eq : orliczPerturbRoot φ₁ φ₂ ε a b = a / phiInv φ₁ y := by
    rw [hphi_eq, div_div_cancel₀ ha.ne']
  have hphi_le : phiInv φ₁ y ≤ phiInv φ₁ (1 - ε * M) :=
    hφ₁.strictAntiOn_phiInv.antitoneOn h1mεM hy_pos hy_ge
  have hphiM_gt_one : 1 < phiInv φ₁ (1 - ε * M) :=
    hφ₁.phiInv_one.symm.trans_lt
      (hφ₁.strictAntiOn_phiInv h1mεM zero_lt_one (by nlinarith [hε_Ioo.1, hM_pos]))
  have ht_ge : a * (phiInv φ₁ (1 - ε * M))⁻¹ ≤ orliczPerturbRoot φ₁ φ₂ ε a b := by
    rw [ht_eq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hphi_pos hphi_le) ha.le
  have hdiff_le : a - orliczPerturbRoot φ₁ φ₂ ε a b ≤ R * (1 - (phiInv φ₁ (1 - ε * M))⁻¹) := by
    have hinv_lt_one := inv_lt_one_of_one_lt₀ hphiM_gt_one
    calc a - orliczPerturbRoot φ₁ φ₂ ε a b
        ≤ a * (1 - (phiInv φ₁ (1 - ε * M))⁻¹) := by linarith
      _ ≤ R * (1 - (phiInv φ₁ (1 - ε * M))⁻¹) :=
        mul_le_mul_of_nonneg_right hp.1.2 (by linarith)
  have hball_lt : |R * (1 - (phiInv φ₁ (1 - ε * M))⁻¹)| < δ := by simpa [Real.dist_eq] using hε_ball
  dsimp only
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hta)]
  exact hdiff_le.trans_lt ((le_abs_self _).trans_lt hball_lt)

private theorem tendstoUniformlyOn_const_fn {α ι : Type*} {l : Filter ι} {s : Set α}
    (g : α → ℝ) : TendstoUniformlyOn (fun _ x ↦ g x) g l s :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
    Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private theorem tendstoUniformlyOn_add_fn {α ι : Type*} {l : Filter ι} {s : Set α}
    {f g : ι → α → ℝ} {f₀ g₀ : α → ℝ} (hf : TendstoUniformlyOn f f₀ l s)
    (hg : TendstoUniformlyOn g g₀ l s) :
    TendstoUniformlyOn (fun i x ↦ f i x + g i x) (fun x ↦ f₀ x + g₀ x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with i hfi hgi x hx
  have hdf : |f i x - f₀ x| < ε / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hfi x hx
  have hdg : |g i x - g₀ x| < ε / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hgi x hx
  rw [Real.dist_eq, abs_sub_comm]
  have h := abs_add_le (f i x - f₀ x) (g i x - g₀ x)
  have heq : (f i x + g i x) - (f₀ x + g₀ x) = (f i x - f₀ x) + (g i x - g₀ x) := by ring
  rw [heq]; linarith

private theorem tendstoUniformlyOn_finset_sum_fn {α ι β : Type*} {l : Filter ι} {s : Set α}
    (u : Finset β) {f : β → ι → α → ℝ} {f₀ : β → α → ℝ}
    (hf : ∀ b ∈ u, TendstoUniformlyOn (f b) (f₀ b) l s) :
    TendstoUniformlyOn (fun i x ↦ ∑ b ∈ u, f b i x) (fun x ↦ ∑ b ∈ u, f₀ b x) l s := by
  classical
  induction u using Finset.induction with
  | empty => simpa using tendstoUniformlyOn_const_fn (fun _ ↦ 0)
  | insert b u hb ih =>
    have h1 := hf b (Finset.mem_insert_self b u)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    simpa [Finset.sum_insert hb] using tendstoUniformlyOn_add_fn h1 h2

private theorem tendstoUniformlyOn_mul_of_bdd {α ι : Type*} {l : Filter ι} {s : Set α}
    {f g : ι → α → ℝ} {f₀ g₀ : α → ℝ} (hf : TendstoUniformlyOn f f₀ l s)
    (hg : TendstoUniformlyOn g g₀ l s) {Bf Bg : ℝ} (hBf₀ : 0 ≤ Bf) (hBg₀ : 0 ≤ Bg)
    (hBf : ∀ x ∈ s, |f₀ x| ≤ Bf) (hBg : ∀ x ∈ s, |g₀ x| ≤ Bg) :
    TendstoUniformlyOn (fun i x ↦ f i x * g i x) (fun x ↦ f₀ x * g₀ x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  set C := Bf + Bg + 1
  have hC : 0 < C := by positivity
  set η := min 1 (ε / (2 * C))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  filter_upwards [hf η hη, hg η hη] with i hfi hgi x hx
  have hdf : |f i x - f₀ x| < η := by simpa [Real.dist_eq, abs_sub_comm] using hfi x hx
  have hdg : |g i x - g₀ x| < η := by simpa [Real.dist_eq, abs_sub_comm] using hgi x hx
  have hfi_bdd : |f i x| ≤ Bf + 1 := by
    have h := abs_add_le (f i x - f₀ x) (f₀ x)
    rw [sub_add_cancel] at h
    linarith [hBf x hx, min_le_left 1 (ε / (2 * C))]
  have hprod :
      |f i x * g i x - f₀ x * g₀ x| ≤ (Bf + 1) * |g i x - g₀ x| + Bg * |f i x - f₀ x| := by
    calc |f i x * g i x - f₀ x * g₀ x|
        = |f i x * (g i x - g₀ x) + g₀ x * (f i x - f₀ x)| := by ring_nf
      _ ≤ |f i x| * |g i x - g₀ x| + |g₀ x| * |f i x - f₀ x| := by
          simpa [abs_mul] using abs_add_le (f i x * (g i x - g₀ x)) (g₀ x * (f i x - f₀ x))
      _ ≤ (Bf + 1) * |g i x - g₀ x| + Bg * |f i x - f₀ x| :=
          add_le_add (mul_le_mul_of_nonneg_right hfi_bdd (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hBg x hx) (abs_nonneg _))
  have hηC : C * η ≤ ε / 2 := by
    calc C * η ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = ε / 2 := by field_simp [hC.ne']
  rw [Real.dist_eq, abs_sub_comm]
  nlinarith [abs_nonneg (g i x - g₀ x), abs_nonneg (f i x - f₀ x)]

private theorem tendstoUniformlyOn_pow_of_bdd {α ι : Type*} {l : Filter ι} {s : Set α}
    {f : ι → α → ℝ} {f₀ : α → ℝ} (hf : TendstoUniformlyOn f f₀ l s)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x ∈ s, |f₀ x| ≤ B) :
    ∀ j : ℕ, TendstoUniformlyOn (fun i x ↦ (f i x) ^ j) (fun x ↦ (f₀ x) ^ j) l s
  | 0 => by simpa only [pow_zero] using tendstoUniformlyOn_const_fn (fun _ ↦ 1)
  | j + 1 => by
    simp only [pow_succ]
    refine tendstoUniformlyOn_mul_of_bdd (tendstoUniformlyOn_pow_of_bdd hf hB₀ hB j) hf
      (pow_nonneg hB₀ j) hB₀ (fun x hx ↦ ?_) hB
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) j

private theorem pow_sub_pow_eq_mul_sum (x y : ℝ) :
    ∀ k : ℕ, x ^ k - y ^ k = (x - y) * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    simp only [Nat.add_sub_cancel, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
    have hsum : (∑ j ∈ Finset.range k, x ^ (j + 1) * y ^ (k - (j + 1))) =
        x * ∑ j ∈ Finset.range k, x ^ j * y ^ (k - 1 - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : k - (j + 1) = k - 1 - j := by omega
      rw [hsub, pow_succ']; ring
    rw [hsum, pow_succ', pow_succ']
    linear_combination x * pow_sub_pow_eq_mul_sum x y k

/-- Uniform convergence on compact boxes $[r, R] \times [r, R] \subset (0, \infty)^2$ of the
first-order right difference quotient
`((orliczPerturbRoot φ₁ φ₂ ε a b) ^ k - a ^ k) / ε` as $\varepsilon \to 0^+$ to
`((k : ℝ) / rightDeriv φ₁ 1) * φ₂ (b / a) * a ^ k`. -/
theorem tendstoUniformlyOn_orliczPerturbRoot_pow_slope {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (k : ℕ) :
    TendstoUniformlyOn
      (fun ε (p : ℝ × ℝ) ↦ ((orliczPerturbRoot φ₁ φ₂ ε p.1 p.2) ^ k - p.1 ^ k) / ε)
      (fun p : ℝ × ℝ ↦ ((k : ℝ) / rightDeriv φ₁ 1) * φ₂ (p.2 / p.1) * p.1 ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc r R ×ˢ Set.Icc r R) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero, sub_self, zero_div, Nat.cast_zero, zero_mul] using
      tendstoUniformlyOn_const_fn (fun _ ↦ 0)
  set K : Set (ℝ × ℝ) := Set.Icc r R ×ˢ Set.Icc r R
  have hR_pos : 0 < R := hr.trans_le hrR
  set M := φ₂ (r / R)
  have hM_pos : 0 < M := hφ₂.pos (div_pos hr hR_pos)
  set T : ℝ → (ℝ × ℝ) → ℝ := fun ε p ↦ orliczPerturbRoot φ₁ φ₂ ε p.1 p.2
  have hT_unif : TendstoUniformlyOn T (fun p ↦ p.1) (nhdsWithin 0 (Set.Ioi 0)) K :=
    tendstoUniformlyOn_orliczPerturbRoot hφ₁ hφ₂ hr hrR
  have hB_T : ∀ p ∈ K, |p.1| ≤ R := fun p hp ↦ by
    rw [abs_of_pos (hr.trans_le hp.1.1)]; exact hp.1.2
  have hgeom_unif :
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦ ∑ j ∈ Finset.range k, (T ε p) ^ j * p.1 ^ (k - 1 - j))
        (fun p : ℝ × ℝ ↦ (k : ℝ) * p.1 ^ (k - 1)) (nhdsWithin 0 (Set.Ioi 0)) K := by
    have hsum := tendstoUniformlyOn_finset_sum_fn (Finset.range k) fun j _ ↦
      tendstoUniformlyOn_mul_of_bdd
        (tendstoUniformlyOn_pow_of_bdd hT_unif hR_pos.le hB_T j)
        (tendstoUniformlyOn_const_fn (fun p : ℝ × ℝ ↦ p.1 ^ (k - 1 - j)))
        (pow_nonneg hR_pos.le j) (pow_nonneg hR_pos.le (k - 1 - j))
        (fun p hp ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_T p hp) j)
        (fun p hp ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB_T p hp) _)
    refine hsum.congr_right fun p _ ↦ ?_
    dsimp only
    have hpow_eq : ∀ j ∈ Finset.range k, p.1 ^ j * p.1 ^ (k - 1 - j) = p.1 ^ (k - 1) :=
      fun j hj ↦ by rw [← pow_add]; congr 1; have := Finset.mem_range.mp hj; omega
    rw [Finset.sum_congr rfl hpow_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hφ₂_unif :
      TendstoUniformlyOn (fun ε (p : ℝ × ℝ) ↦ φ₂ (p.2 / T ε p))
        (fun p : ℝ × ℝ ↦ φ₂ (p.2 / p.1)) (nhdsWithin 0 (Set.Ioi 0)) K := by
    set J : Set ℝ := Set.Icc (r / R) (2 * R / r)
    have hJ_cont : ContinuousOn φ₂ J :=
      hφ₂.continuousOn.mono fun z hz ↦ lt_of_lt_of_le (div_pos hr hR_pos) hz.1
    have hJ_uc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hJ_cont)
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨η, hη, huc⟩ := hJ_uc δ hδ
    set η' := min (r / 2) (η * r ^ 2 / (2 * R))
    have hη' : 0 < η' := lt_min (half_pos hr) (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hT_unif η' hη'] with ε hε p hp
    have ha : 0 < p.1 := hr.trans_le hp.1.1
    have hb : 0 < p.2 := hr.trans_le hp.2.1
    have hdistT : |T ε p - p.1| < η' := by simpa [Real.dist_eq, abs_sub_comm] using hε p hp
    have hmin_r : η' ≤ r / 2 := min_le_left _ _
    have hT_ge : r / 2 ≤ T ε p := by linarith [(abs_lt.mp hdistT).1, hp.1.1]
    have hT_pos : 0 < T ε p := (half_pos hr).trans_le hT_ge
    have hba_mem : p.2 / p.1 ∈ J := ⟨div_le_div₀ hb.le hp.2.1 ha hp.1.2,
      (div_le_div₀ hR_pos.le hp.2.2 hr hp.1.1).trans
        (by rw [mul_div_assoc]; linarith [div_pos hR_pos hr])⟩
    have hbT_mem : p.2 / T ε p ∈ J := by
      refine ⟨?_, (div_le_div₀ hR_pos.le hp.2.2 (half_pos hr) hT_ge).trans_eq (by ring)⟩
      by_cases hε0 : 0 < ε
      · exact hba_mem.1.trans (div_le_div_of_nonneg_left hb.le hT_pos
          (orliczPerturbRoot_lt_left hφ₁ hφ₂ hε0 ha hb).le)
      · simp [T, orliczPerturbRoot_of_nonpos (not_lt.mp hε0), hba_mem.1]
    have hquot_dist : dist (p.2 / p.1) (p.2 / T ε p) < η := by
      rw [Real.dist_eq]
      have h_eq : p.2 / p.1 - p.2 / T ε p = p.2 * (T ε p - p.1) / (p.1 * T ε p) := by
        field_simp [ha.ne', hT_pos.ne']
      rw [h_eq, abs_div, abs_mul, abs_of_pos hb, abs_of_pos (mul_pos ha hT_pos)]
      have hdenom : r ^ 2 / 2 ≤ p.1 * T ε p := by nlinarith [hp.1.1]
      have hnum : p.2 * |T ε p - p.1| < R * η' :=
        (mul_le_mul_of_nonneg_right hp.2.2 (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hdistT hR_pos)
      calc p.2 * |T ε p - p.1| / (p.1 * T ε p)
          < R * η' / (r ^ 2 / 2) :=
            div_lt_div₀ hnum hdenom (mul_pos hR_pos hη').le (by positivity)
        _ ≤ R * (η * r ^ 2 / (2 * R)) / (r ^ 2 / 2) := by
            have := min_le_right (r / 2) (η * r ^ 2 / (2 * R)); gcongr
        _ = η := by field_simp [hr.ne', hR_pos.ne']
    exact huc (p.2 / p.1) hba_mem (p.2 / T ε p) hbT_mem hquot_dist
  have hslope_unif :
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          let y := 1 - ε * φ₂ (p.2 / T ε p); (phiInv φ₁ y - 1) / (y - 1))
        (fun _p : ℝ × ℝ ↦ (rightDeriv φ₁ 1)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) K := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨η, hη, hsl_ball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp
        (hφ₁.tendsto_phiInv_slope_one_left.eventually (Metric.ball_mem_nhds _ hδ)))
    filter_upwards [nhdsGT_zero_Ioo (lt_min (div_pos zero_lt_one (mul_pos zero_lt_two hM_pos))
      (div_pos hη hM_pos))] with ε hε_Ioo p hp
    obtain ⟨_ht, _hta, hφ₂_pos, hφ₂_le, _hphi_eq⟩ := perturb_box_estimates hφ₁ hφ₂ hr hp hε_Ioo.1
    set y := 1 - ε * φ₂ (p.2 / T ε p)
    have hy_lt1 : y < 1 := by nlinarith [hε_Ioo.1]
    have hy_dist : dist y 1 < η := by
      rw [Real.dist_eq, abs_of_neg (by linarith : y - 1 < 0)]
      have hεM : ε * M < η := (lt_div_iff₀ hM_pos).mp (hε_Ioo.2.trans_le (min_le_right _ _))
      nlinarith [hε_Ioo.1]
    simpa [Metric.mem_ball, dist_comm] using hsl_ball hy_dist hy_lt1
  have hB_geom : ∀ p ∈ K, |(k : ℝ) * p.1 ^ (k - 1)| ≤ (k : ℝ) * R ^ (k - 1) := fun p hp ↦ by
    have ha : 0 ≤ p.1 := (hr.trans_le hp.1.1).le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hp.1.2 _) (Nat.cast_nonneg k)
  have hB_φ₂ : ∀ p ∈ K, |φ₂ (p.2 / p.1)| ≤ M := fun p hp ↦ by
    have ha : 0 < p.1 := hr.trans_le hp.1.1
    have hb : 0 < p.2 := hr.trans_le hp.2.1
    rw [abs_of_pos (hφ₂.pos (div_pos hb ha))]
    exact hφ₂.strictAntiOn.antitoneOn (div_pos hr hR_pos) (div_pos hb ha)
      (div_le_div₀ hb.le hp.2.1 ha hp.1.2)
  have h12 := tendstoUniformlyOn_mul_of_bdd hgeom_unif hT_unif (by positivity) hR_pos.le
    hB_geom hB_T
  have h12_bdd : ∀ p ∈ K, |((k : ℝ) * p.1 ^ (k - 1)) * p.1| ≤ (k : ℝ) * R ^ k := fun p hp ↦ by
    have ha : 0 ≤ p.1 := (hr.trans_le hp.1.1).le
    have hk_pow : p.1 ^ (k - 1) * p.1 = p.1 ^ k := by rw [← pow_succ]; congr 1; omega
    rw [mul_assoc, hk_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hp.1.2 k) (Nat.cast_nonneg k)
  have h123 := tendstoUniformlyOn_mul_of_bdd h12 hφ₂_unif (by positivity) hM_pos.le h12_bdd hB_φ₂
  have h123_bdd :
      ∀ p ∈ K, |(((k : ℝ) * p.1 ^ (k - 1)) * p.1) * φ₂ (p.2 / p.1)| ≤ ((k : ℝ) * R ^ k) * M :=
    fun p hp ↦ by
      rw [abs_mul]; exact mul_le_mul (h12_bdd p hp) (hB_φ₂ p hp) (abs_nonneg _) (by positivity)
  have h1234 := tendstoUniformlyOn_mul_of_bdd h123 hslope_unif (by positivity)
    (abs_nonneg (rightDeriv φ₁ 1)⁻¹) h123_bdd fun _ _ ↦ le_rfl
  have h1234' :
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          (((∑ j ∈ Finset.range k, (T ε p) ^ j * p.1 ^ (k - 1 - j)) * T ε p) *
            φ₂ (p.2 / T ε p)) *
            (let y := 1 - ε * φ₂ (p.2 / T ε p); (phiInv φ₁ y - 1) / (y - 1)))
        (fun p : ℝ × ℝ ↦ ((k : ℝ) / rightDeriv φ₁ 1) * φ₂ (p.2 / p.1) * p.1 ^ k)
        (nhdsWithin 0 (Set.Ioi 0)) K := by
    refine h1234.congr_right fun p _ ↦ ?_
    dsimp only
    have hk_pow : p.1 ^ (k - 1) * p.1 = p.1 ^ k := by rw [← pow_succ]; congr 1; omega
    calc (((k : ℝ) * p.1 ^ (k - 1)) * p.1) * φ₂ (p.2 / p.1) * (rightDeriv φ₁ 1)⁻¹
        = (k : ℝ) * (p.1 ^ (k - 1) * p.1) * φ₂ (p.2 / p.1) * (rightDeriv φ₁ 1)⁻¹ := by ring
      _ = ((k : ℝ) / rightDeriv φ₁ 1) * φ₂ (p.2 / p.1) * p.1 ^ k := by
          rw [hk_pow, div_eq_mul_inv]; ring
  refine h1234'.congr ?_
  filter_upwards [nhdsGT_zero_Ioo (div_pos zero_lt_one (mul_pos zero_lt_two hM_pos))]
    with ε hε_Ioo p hp
  obtain ⟨hT_pos, _hta, hφ₂_pos, _hφ₂_le, hphi_eq⟩ := perturb_box_estimates hφ₁ hφ₂ hr hp hε_Ioo.1
  have h_geom := pow_sub_pow_eq_mul_sum (T ε p) p.1 k
  have hy_sub : (1 - ε * φ₂ (p.2 / T ε p)) - 1 = -ε * φ₂ (p.2 / T ε p) := by ring
  dsimp only [T] at h_geom hT_pos hφ₂_pos hy_sub ⊢
  rw [h_geom, hphi_eq, hy_sub]
  field_simp [hε_Ioo.1.ne', hT_pos.ne', hφ₂_pos.ne']; ring

/-- Pointwise right-derivative formula at $\varepsilon = 0^+$ for the $k$-th power of
`orliczPerturbRoot`. -/
theorem hasDerivWithinAt_orliczPerturbRoot_pow {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemPhi φ₁) (hφ₂ : MemPhi φ₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    HasDerivWithinAt (fun ε : ℝ ↦ (orliczPerturbRoot φ₁ φ₂ ε a b) ^ k)
      (((k : ℝ) / rightDeriv φ₁ 1) * φ₂ (b / a) * a ^ k) (Set.Ioi 0) 0 := by
  have hp_mem : (a, b) ∈ Set.Icc (min a b) (max a b) ×ˢ Set.Icc (min a b) (max a b) :=
    ⟨⟨min_le_left a b, le_max_left a b⟩, ⟨min_le_right a b, le_max_right a b⟩⟩
  have hpt := (tendstoUniformlyOn_orliczPerturbRoot_pow_slope hφ₁ hφ₂ (lt_min ha hb)
    ((min_le_left a b).trans (le_max_left a b)) k).tendsto_at hp_mem
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  refine hpt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _hε
  simp [slope_def_field]

/-! ### Power-Law Instances, Piecewise-Affine Witness, and Normalization Discrepancies -/

/-- For $p > 0$, the negative power function $t \mapsto t^{-p}$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_rpow_neg {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-p)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) hcont ?_
  rw [isOpen_Ioi.interior_eq, Real.deriv_rpow_const' (-p)]
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  dsimp only
  have hpow_lt : x ^ (p + 1) < y ^ (p + 1) := Real.rpow_lt_rpow hx.le hxy (by linarith)
  have heq : ∀ z : ℝ, 0 ≤ z → z ^ (-p - 1) = (z ^ (p + 1))⁻¹ := fun z hz ↦ by
    have : -p - 1 = -(p + 1) := by ring
    rw [this, Real.rpow_neg hz]
  rw [heq x hx.le, heq y hy.le]
  exact mul_lt_mul_of_neg_left
    (inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) hpow_lt) (neg_lt_zero.mpr hp)

/-- For $p > 0$, the negative power function $t \mapsto t^{-p}$ belongs to the univariate Orlicz
class $\Phi$. -/
theorem memPhi_rpow_neg {p : ℝ} (hp : 0 < p) :
    MemPhi (fun t : ℝ ↦ t ^ (-p)) := by
  refine ⟨(strictConvexOn_rpow_neg hp).convexOn, ?_,
    tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp), tendsto_rpow_neg_atTop hp,
    Real.one_rpow (-p)⟩
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  dsimp only
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_lt_rpow hx.le hxy hp)

/-- Positive linear combinations $(x_0, x_1) \mapsto \alpha \varphi_1(x_0) + \beta \varphi_2(x_1)$
of strictly convex functions on $(0, \infty)$ are strictly convex on $(0, \infty)^2$. -/
theorem strictConvexOn_sum_two {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ₁)
    (hφ₂ : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) φ₂)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j}
      (fun x ↦ α * φ₁ (x 0) + β * φ₂ (x 1)) := by
  refine ⟨convex_posOrthant 2, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h; push Not at h; apply hxy; ext j; fin_cases j
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · have hc₁ := hφ₁.2 (hx 0) (hy 0) h0 hu hv huv
    have hc₂ := hφ₂.convexOn.2 (hx 1) (hy 1) hu.le hv.le huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc₁ hc₂ ⊢; nlinarith
  · have hc₁ := hφ₁.convexOn.2 (hx 0) (hy 0) hu.le hv.le huv
    have hc₂ := hφ₂.2 (hx 1) (hy 1) h1 hu hv huv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc₁ hc₂ ⊢; nlinarith

/-- Strict convexity on $(0, \infty)^2$ of $(x_0, x_1) \mapsto x_0^{-p} + x_1^{-p}$ for $p > 0$. -/
theorem strictConvexOn_rpow_neg_sum_two {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j}
      (fun x ↦ x 0 ^ (-p) + x 1 ^ (-p)) := by
  simpa [one_mul] using
    strictConvexOn_sum_two (strictConvexOn_rpow_neg hp) (strictConvexOn_rpow_neg hp)
      zero_lt_one zero_lt_one

/-- Existence of a member $\varphi \in \Phi$ that coincides with the affine function
$t \mapsto (5 - t) / 4$ on the compact interval $[1/3, 3]$ (hence is not strictly convex). -/
theorem exists_memPhi_affineOn_Icc :
    ∃ φ : ℝ → ℝ, MemPhi φ ∧ ∀ t ∈ Set.Icc (1 / 3 : ℝ) 3, φ t = (5 - t) / 4 := by
  let φ : ℝ → ℝ := fun t ↦ max ((5 - t) / 4) ((9 * t)⁻¹)
  have h_on_Icc : ∀ t ∈ Set.Icc (1 / 3 : ℝ) 3, φ t = (5 - t) / 4 := fun t ht ↦
    max_eq_left ((inv_le_iff_one_le_mul₀ (by linarith [ht.1])).mpr (by nlinarith [ht.1, ht.2]))
  refine ⟨φ, ⟨?_, ?_, ?_, ?_, ?_⟩, h_on_Icc⟩
  · have hconv₁ : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (5 - t) / 4) :=
      ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
    have hconv₂ : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (9 * t)⁻¹) := by
      refine ⟨convex_Ioi 0, fun x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab ↦ ?_⟩
      have h := (strictConvexOn_rpow_neg zero_lt_one).convexOn.2 hx hy ha hb hab
      simp only [Real.rpow_neg_one, smul_eq_mul] at h ⊢
      have heq : ∀ z : ℝ, (9 * z)⁻¹ = (1 / 9 : ℝ) * z⁻¹ := fun z ↦ by ring
      rw [heq, heq, heq]; linarith
    exact hconv₁.sup hconv₂
  · intro x (hx : 0 < x) y _ hxy
    exact max_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))
      (lt_of_lt_of_le (inv_strictAnti₀ (by positivity) (by linarith)) (le_max_right _ _))
  · have htop : Filter.Tendsto (fun t : ℝ ↦ (1 / 9 : ℝ) * t⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    refine Filter.tendsto_atTop_mono' _ ?_ htop
    filter_upwards [self_mem_nhdsWithin] with t _ht
    exact (by ring : (1 / 9 : ℝ) * t⁻¹ = (9 * t)⁻¹).trans_le (le_max_right _ _)
  · have hzero : Filter.Tendsto (fun t : ℝ ↦ (9 * t)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
    refine hzero.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (5 : ℝ)] with t ht
    exact (max_eq_right (by linarith [inv_pos.mpr (by linarith : 0 < 9 * t)])).symm
  · rw [h_on_Icc 1 (by norm_num)]; norm_num

private theorem antitone_of_coord_strictAntiOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    (h_anti : ∀ (i : Fin m) (x : Fin m → ℝ), (∀ j, 0 ≤ x j) →
      StrictAntiOn (fun t : ℝ ↦ φ (Function.update x i t)) (Set.Ici (0 : ℝ))) :
    ∀ (s : Finset (Fin m)) {x y : Fin m → ℝ},
      (∀ j, 0 ≤ x j) → (∀ j, x j ≤ y j) →
      φ (fun j ↦ if j ∈ s then y j else x j) ≤ φ x := by
  intro s
  induction s using Finset.induction with
  | empty => intro _ _ _ _; simp
  | insert i s hi ih =>
    intro x y hx hxy
    let z : Fin m → ℝ := fun j ↦ if j ∈ s then y j else x j
    have hz_nonneg : ∀ j, 0 ≤ z j := fun j ↦ by
      dsimp only [z]; split_ifs <;> [exact (hx j).trans (hxy j); exact hx j]
    have hupd_hi : Function.update z i (y i) = fun j ↦ if j ∈ insert i s then y j else x j := by
      ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [z, *]
    have hupd_lo : Function.update z i (x i) = z := by
      ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [z, *]
    calc φ (fun j ↦ if j ∈ insert i s then y j else x j)
        = φ (Function.update z i (y i)) := by rw [hupd_hi]
      _ ≤ φ (Function.update z i (x i)) :=
          (h_anti i z hz_nonneg).antitoneOn (hx i) ((hx i).trans (hxy i)) (hxy i)
      _ = φ z := by rw [hupd_lo]
      _ ≤ φ x := ih hx hxy

/-- For $m \ge 2$, no function $\varphi : [0, \infty)^m \to \mathbb{R}$ that is strictly decreasing
in each coordinate on $[0, \infty)^m$ can simultaneously satisfy $\varphi(e_0) = 1$ and
$\varphi(1, \dots, 1) = 1$. -/
theorem not_exists_strictAnti_coord_unit_one_and_diag_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ¬ ∃ φ : (Fin m → ℝ) → ℝ,
      (∀ (i : Fin m) (x : Fin m → ℝ), (∀ j, 0 ≤ x j) →
        StrictAntiOn (fun t : ℝ ↦ φ (Function.update x i t)) (Set.Ici (0 : ℝ))) ∧
      φ (Pi.single 0 1) = 1 ∧
      φ (fun _ ↦ 1) = 1 := by
  rintro ⟨φ, h_anti, he₀, hdiag⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hi₁_ne : i₁ ≠ (0 : Fin m) := fun h ↦ by simpa [i₁] using congrArg Fin.val h
  let x₀ : Fin m → ℝ := Pi.single 0 1
  have hx₀_nonneg : ∀ j, 0 ≤ x₀ j := fun j ↦ by
    by_cases hj : j = 0 <;> [subst hj; skip] <;> simp [x₀, *]
  have hx₀_le_one : ∀ j, x₀ j ≤ (1 : ℝ) := fun j ↦ by
    by_cases hj : j = 0 <;> [subst hj; skip] <;> simp [x₀, *]
  let s : Finset (Fin m) := Finset.univ.erase i₁
  let z : Fin m → ℝ := fun j ↦ if j ∈ s then (1 : ℝ) else x₀ j
  have hz_le : φ z ≤ φ x₀ := antitone_of_coord_strictAntiOn h_anti s hx₀_nonneg hx₀_le_one
  have hz_nonneg : ∀ j, 0 ≤ z j := fun j ↦ by
    dsimp only [z]; split_ifs <;> [exact zero_le_one; exact hx₀_nonneg j]
  have hupd_one : Function.update z i₁ 1 = fun _ ↦ (1 : ℝ) := by
    ext j; by_cases hj : j = i₁ <;> [subst hj; skip] <;> simp [z, s, *]
  have hupd_zero : Function.update z i₁ 0 = z := by
    ext j; by_cases hj : j = i₁ <;> [subst hj; skip] <;> simp [z, s, x₀, *]
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have h1_mem : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  have hlt : φ (fun _ ↦ (1 : ℝ)) < φ z := by
    calc φ (fun _ ↦ (1 : ℝ)) = φ (Function.update z i₁ 1) := by rw [hupd_one]
      _ < φ (Function.update z i₁ 0) := h_anti i₁ z hz_nonneg h0_mem h1_mem zero_lt_one
      _ = φ z := by rw [hupd_zero]
  linarith

/-- For $\varphi_0 \in \Phi$ and $m > 0$, the ray root of the unit diagonal vector under
$\sum_{j=1}^m \varphi_0(x_j)$ equals $(\varphi_0^{-1}(1 / m))^{-1}$. -/
theorem orliczRayRoot_sum_ones {m : ℕ} (hm : 0 < m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) :
    orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) (fun _ ↦ 1) =
      (phiInv φ₀ (1 / (m : ℝ)))⁻¹ := by
  simpa [one_div] using orliczRayRoot_sum_const hm hφ zero_lt_one

/-- For $\varphi_0 \in \Phi$ and $m \ge 2$, the ray root of the unit diagonal vector under
$\sum_{j=1}^m \varphi_0(x_j)$ is strictly less than $1$ (in particular, $\ne 1$). -/
theorem orliczRayRoot_sum_ones_lt_one {m : ℕ} (hm : 2 ≤ m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) :
    orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) (fun _ ↦ 1) < 1 := by
  rw [orliczRayRoot_sum_ones (by omega) hφ]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv_gt1 : 1 < phiInv φ₀ (1 / (m : ℝ)) :=
    hφ.phiInv_one.symm.trans_lt
      (hφ.strictAntiOn_phiInv (div_pos zero_lt_one hm_pos) zero_lt_one
        ((div_lt_one hm_pos).mpr hm_gt1))
  exact inv_lt_one_of_one_lt₀ hinv_gt1

/-- For $\varphi_0 \in \Phi$ and $m \ge 2$, the ray root of the unit diagonal vector under
$\sum_{j=1}^m \varphi_0(x_j)$ is not equal to $1$. -/
theorem orliczRayRoot_sum_ones_ne_one {m : ℕ} (hm : 2 ≤ m) {φ₀ : ℝ → ℝ} (hφ : MemPhi φ₀) :
    orliczRayRoot (fun x : Fin m → ℝ ↦ ∑ j, φ₀ (x j)) (fun _ ↦ 1) ≠ 1 :=
  (orliczRayRoot_sum_ones_lt_one hm hφ).ne

/-- Any convex, strictly positive function $\varphi : (\mathrm{Fin}\, m \to \mathbb{R}) \to
\mathbb{R}$ ($m \ge 2$) that is strictly decreasing in each coordinate on
$[0, \infty)^m \setminus \{0\}$, diverges to $+\infty$ along positive rays as $t \to +\infty$,
and maps every standard coordinate basis vector $e_j$ to $1$ belongs to `MemPhiMulti`. -/
theorem memPhiMulti_of_coord_unit_one {m : ℕ} (hm : 2 ≤ m) {φ : (Fin m → ℝ) → ℝ}
    (hconv : ConvexOn ℝ {x : Fin m → ℝ | ∀ j, 0 < x j} φ)
    (hpos : ∀ x : Fin m → ℝ, (∀ j, 0 < x j) → 0 < φ x)
    (hanti : ∀ ⦃x y : Fin m → ℝ⦄, (∀ j, 0 ≤ x j) → x ≠ 0 → (∀ j, x j ≤ y j) →
      (∃ j, x j < y j) → φ y < φ x)
    (hatTop : ∀ x : Fin m → ℝ, (∀ j, 0 < x j) →
      Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop)
    (hunit : ∀ j : Fin m, φ (Pi.single j 1) = 1) : MemPhiMulti φ := by
  have hm0 : 0 < m := by omega
  let j₀ : Fin m := ⟨0, hm0⟩
  let j₁ : Fin m := ⟨1, hm⟩
  have hj_ne : j₁ ≠ j₀ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  refine ⟨hm0, hconv, ?_, ?_, hpos, ?_⟩
  · intro x y hx hxy
    by_cases heq : x = y
    · subst heq; exact le_rfl
    · have hne : ∃ j, x j ≠ y j := by
        by_contra h; push Not at h; exact heq (funext h)
      obtain ⟨j, hj⟩ := hne
      have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
      exact (hanti (fun i ↦ (hx i).le) hx_ne hxy ⟨j, lt_of_le_of_ne (hxy j) hj⟩).le
  · intro x y hx hxy
    have hx_ne : x ≠ 0 := fun h0 ↦ (hx j₀).ne' (congrFun h0 j₀)
    exact hanti (fun i ↦ (hx i).le) hx_ne (fun i ↦ (hxy i).le) ⟨j₀, hxy j₀⟩
  · intro x hx
    refine ⟨?_, hatTop x hx⟩
    refine ⟨x j₀, hx j₀, ?_⟩
    let e₀ : Fin m → ℝ := Pi.single j₀ 1
    let y : Fin m → ℝ := fun j ↦ x j / x j₀
    have he₀_nonneg : ∀ j, 0 ≤ e₀ j := fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [e₀]
      · simp [e₀, h]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 j₀
      simp [e₀] at h
    have he₀_le : ∀ j, e₀ j ≤ y j := fun j ↦ by
      by_cases h : j = j₀
      · subst h; simp [e₀, y, div_self (hx j₀).ne']
      · simp [e₀, y, h, div_nonneg (hx j).le (hx j₀).le]
    have he₀_lt : e₀ j₁ < y j₁ := by
      simpa [e₀, y, hj_ne] using div_pos (hx j₁) (hx j₀)
    calc φ y < φ e₀ := hanti he₀_nonneg he₀_ne he₀_le ⟨j₁, he₀_lt⟩
      _ = 1 := hunit j₀

private theorem convexOn_inv_affine {s : Set (Fin 2 → ℝ)} (hs : Convex ℝ s)
    {L : (Fin 2 → ℝ) → ℝ}
    (hL_aff : ∀ (x y : Fin 2 → ℝ) (a b : ℝ), a + b = 1 →
      L (a • x + b • y) = a * L x + b * L y)
    (hL_pos : ∀ x ∈ s, 0 < L x) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ s (fun x ↦ 1 / (c * L x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := (strictConvexOn_rpow_neg zero_lt_one).convexOn.2
    (hL_pos x hx) (hL_pos y hy) ha hb hab
  simp only [Real.rpow_neg_one, smul_eq_mul] at h ⊢
  rw [hL_aff x y a b hab]
  have heq : ∀ z : ℝ, 1 / (c * z) = c⁻¹ * z⁻¹ := fun z ↦ by ring
  rw [heq, heq, heq]
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le).trans_eq (by ring)

/-- Explicit bivariate function $\varphi \in \Phi_2$ satisfying the coordinate-unit normalization
and strict-antitonicity hypotheses on $[0, \infty)^2 \setminus \{0\}$, hence `MemPhiMulti φ`,
whose ray limit as $t \to 0^+$ equals $1/4 \ne 0$ along every positive ray $x \in (0, \infty)^2$.
-/
theorem exists_coord_unit_one_memPhiMulti_ray_limit_pos :
    ∃ φ : (Fin 2 → ℝ) → ℝ,
      ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} φ ∧
        (∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) → 0 < φ x) ∧
        (∀ ⦃x y : Fin 2 → ℝ⦄, (∀ j, 0 ≤ x j) → x ≠ 0 → (∀ j, x j ≤ y j) →
          (∃ j, x j < y j) → φ y < φ x) ∧
        (∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) →
          Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop) ∧
        (∀ j : Fin 2, φ (Pi.single j 1) = 1) ∧
        MemPhiMulti φ ∧
        φ ![1, 0] = 1 ∧
        φ ![0, 1] = 1 ∧
        (∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) →
          Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / 4 : ℝ))) := by
  let φ : (Fin 2 → ℝ) → ℝ := fun x ↦
    1 / 4 + 1 / (2 * (x 0 + x 1)) + 1 / (6 * (x 0 + 1)) + 1 / (6 * (x 1 + 1))
  have hs : Convex ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} := convex_posOrthant 2
  have hconv : ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} φ := by
    have h0 : ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} (fun _ ↦ (1 / 4 : ℝ)) :=
      convexOn_const (1 / 4) hs
    have h1 : ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} (fun x ↦ 1 / (2 * (x 0 + x 1))) :=
      convexOn_inv_affine hs
        (fun x y a b _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
        (fun x hx ↦ add_pos (hx 0) (hx 1)) zero_lt_two
    have h2 : ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} (fun x ↦ 1 / (6 * (x 0 + 1))) :=
      convexOn_inv_affine hs
        (fun x y a b hab ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -hab)
        (fun x hx ↦ by linarith [hx 0]) (by norm_num)
    have h3 : ConvexOn ℝ {x : Fin 2 → ℝ | ∀ j, 0 < x j} (fun x ↦ 1 / (6 * (x 1 + 1))) :=
      convexOn_inv_affine hs
        (fun x y a b hab ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -hab)
        (fun x hx ↦ by linarith [hx 1]) (by norm_num)
    exact ((h0.add h1).add h2).add h3
  have hpos : ∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) → 0 < φ x := fun x hx ↦ by
    have hx0 : 0 < x 0 := hx 0
    have hx1 : 0 < x 1 := hx 1
    dsimp only [φ]
    positivity
  have hanti : ∀ ⦃x y : Fin 2 → ℝ⦄, (∀ j, 0 ≤ x j) → x ≠ 0 → (∀ j, x j ≤ y j) →
      (∃ j, x j < y j) → φ y < φ x := by
    intro x y hx hx_ne hxy ⟨j, hj⟩
    have hx_sum_pos : 0 < x 0 + x 1 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := by linarith [hx 0, hx 1]
      have hx1 : x 1 = 0 := by linarith [hx 0, hx 1]
      apply hx_ne; ext k; fin_cases k
      · simpa using hx0
      · simpa using hx1
    have hxy_sum : x 0 + x 1 < y 0 + y 1 := by
      fin_cases j
      · have hj0 : x 0 < y 0 := by simpa using hj
        linarith [hxy 1]
      · have hj1 : x 1 < y 1 := by simpa using hj
        linarith [hxy 0]
    have hterm1 : 1 / (2 * (y 0 + y 1)) < 1 / (2 * (x 0 + x 1)) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hterm2 : 1 / (6 * (y 0 + 1)) ≤ 1 / (6 * (x 0 + 1)) :=
      one_div_le_one_div_of_le (by linarith [hx 0]) (by linarith [hxy 0])
    have hterm3 : 1 / (6 * (y 1 + 1)) ≤ 1 / (6 * (x 1 + 1)) :=
      one_div_le_one_div_of_le (by linarith [hx 1]) (by linarith [hxy 1])
    dsimp only [φ]; linarith
  have hatTop : ∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) →
      Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t)) Filter.atTop Filter.atTop := by
    intro x hx
    have hsum : 0 < x 0 + x 1 := add_pos (hx 0) (hx 1)
    have hc : 0 < 1 / (2 * (x 0 + x 1)) := by positivity
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : (1 / (2 * (x 0 + x 1))) * t = 1 / (2 * (x 0 / t + x 1 / t)) := by
      rw [← add_div]; field_simp [ht.ne', hsum.ne']
    have hx0t : 0 < x 0 / t := div_pos (hx 0) ht
    have hx1t : 0 < x 1 / t := div_pos (hx 1) ht
    have h2 : 0 ≤ 1 / (6 * (x 0 / t + 1)) := by positivity
    have h3 : 0 ≤ 1 / (6 * (x 1 / t + 1)) := by positivity
    dsimp only [φ, id]; linarith
  have h10 : φ ![1, 0] = 1 := by dsimp only [φ]; norm_num
  have h01 : φ ![0, 1] = 1 := by dsimp only [φ]; norm_num
  have hunit : ∀ j : Fin 2, φ (Pi.single j 1) = 1 := by
    intro j; fin_cases j
    · have hpi : (Pi.single (0 : Fin 2) (1 : ℝ)) = ![1, 0] := by
        ext i; fin_cases i <;> simp
      simpa [hpi] using h10
    · have hpi : (Pi.single (1 : Fin 2) (1 : ℝ)) = ![0, 1] := by
        ext i; fin_cases i <;> simp
      simpa [hpi] using h01
  have hmem : MemPhiMulti φ := memPhiMulti_of_coord_unit_one le_rfl hconv hpos hanti hatTop hunit
  have hray_zero : ∀ x : Fin 2 → ℝ, (∀ j, 0 < x j) →
      Filter.Tendsto (fun t : ℝ ↦ φ (fun j ↦ x j / t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
    intro x hx
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ t / (2 * (x 0 + x 1)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t / (2 * (x 0 + x 1))) 0 :=
        continuousAt_id.div_const (2 * (x 0 + x 1))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ t / (6 * (x 0 + t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t / (6 * (x 0 + t))) 0 :=
        continuousAt_id.div ((continuousAt_const.add continuousAt_id).const_mul 6)
          (by linarith [hx 0])
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun t : ℝ ↦ t / (6 * (x 1 + t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t / (6 * (x 1 + t))) 0 :=
        continuousAt_id.div ((continuousAt_const.add continuousAt_id).const_mul 6)
          (by linarith [hx 1])
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦ 1 / 4 + t / (2 * (x 0 + x 1)) + t / (6 * (x 0 + t)) + t / (6 * (x 1 + t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / 4 : ℝ)) := by
      simpa using ((tendsto_const_nhds.add ht0).add ht1).add ht2
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have heq0 : t / (2 * (x 0 + x 1)) = 1 / (2 * (x 0 / t + x 1 / t)) := by
      rw [← add_div, mul_div_assoc', one_div_div]
    have heq1 : t / (6 * (x 0 + t)) = 1 / (6 * (x 0 / t + 1)) := by
      rw [div_add_one ht.ne', mul_div_assoc', one_div_div]
    have heq2 : t / (6 * (x 1 + t)) = 1 / (6 * (x 1 / t + 1)) := by
      rw [div_add_one ht.ne', mul_div_assoc', one_div_div]
    dsimp only [φ]
    rw [heq0, heq1, heq2]
  exact ⟨φ, hconv, hpos, hanti, hatTop, hunit, hmem, h10, h01, hray_zero⟩

end Papers.arxiv_2103_09751
