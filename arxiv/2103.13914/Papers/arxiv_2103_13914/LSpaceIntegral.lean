module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Vahrameev–Babenko $L$-Spaces, Lebesgue Integration, and Iterated Fredholm Kernels

This module formalizes the Vahrameev–Babenko theory of $L$-spaces (semi-linear metric spaces with
translation subadditivity and scalar homogeneity of the metric), the Lebesgue integral for
continuous $L$-space-valued functions on compact metric spaces, and iterated continuous
non-negative Fredholm integral kernels on $C(T \times T, \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2103_13914.IsLSpace`: Vahrameev–Babenko $L$-space axioms (`one_smul`, `mul_smul`,
  `zero_smul`, `smul_zero`, `smul_add`, `add_smul_of_sameSign`, `dist_add_le`, `dist_smul`).
* `Papers.arxiv_2103_13914.IsLSpace.add_smul_nonneg`,
  `Papers.arxiv_2103_13914.IsLSpace.sum_smul_nonneg`,
  `Papers.arxiv_2103_13914.IsLSpace.dist_add_left`,
  `Papers.arxiv_2103_13914.IsLSpace.dist_add_right`,
  `Papers.arxiv_2103_13914.IsLSpace.dist_smul_sub_le_of_nonneg`: derived algebraic and metric
  properties of $L$-spaces.
* `Papers.arxiv_2103_13914.IsLSpace.continuous_add`,
  `Papers.arxiv_2103_13914.IsLSpace.continuous_smul_nonneg`,
  `Papers.arxiv_2103_13914.IsLSpace.continuous_smul`: joint continuity of addition and scalar
  multiplication on any $L$-space.
* `Papers.arxiv_2103_13914.instIsLSpaceOfNormedSpace`,
  `Papers.arxiv_2103_13914.instIsLSpaceNonemptyInterval`,
  `Papers.arxiv_2103_13914.instCompleteSpaceNonemptyInterval`,
  `Papers.arxiv_2103_13914.exists_nonemptyInterval_add_neg_one_smul_ne_zero`: canonical instances
  on every real normed space and on `NonemptyInterval ℝ`, together with completeness and a
  non-vector-space witness on `NonemptyInterval ℝ`.
* `Papers.arxiv_2103_13914.lspaceIntegral`,
  `Papers.arxiv_2103_13914.lspaceIntegral_const`,
  `Papers.arxiv_2103_13914.lspaceIntegral_zero`,
  `Papers.arxiv_2103_13914.lspaceIntegral_add`,
  `Papers.arxiv_2103_13914.lspaceIntegral_smul`,
  `Papers.arxiv_2103_13914.lspaceIntegral_smul_nonneg`,
  `Papers.arxiv_2103_13914.lspaceIntegral_smul_const_nonneg`,
  `Papers.arxiv_2103_13914.dist_lspaceIntegral_le`,
  `Papers.arxiv_2103_13914.parametricLSpaceIntegral`,
  `Papers.arxiv_2103_13914.lspaceIntegral_eq_bochner`: Lebesgue integral of continuous
  $L$-space-valued maps on compact metric spaces, its algebraic and metric API, parameter
  continuity, and agreement with the Bochner integral on real Banach spaces.
* `Papers.arxiv_2103_13914.kernelOp`, `Papers.arxiv_2103_13914.compKernel`,
  `Papers.arxiv_2103_13914.iteratedKernel`,
  `Papers.arxiv_2103_13914.kernelOp_iterate_apply`: continuous non-negative Fredholm integral
  operators, kernel composition, iterated kernels, and the Fubini power identity.

## Source correspondence

* `article.tex` (Section 1, Section 2.4 Example 3, and
  `\label{s::fredholmEquation}`):
  * $L$-space axioms and examples -> `IsLSpace`, `instIsLSpaceOfNormedSpace`,
    `instIsLSpaceNonemptyInterval`, `instCompleteSpaceNonemptyInterval`,
    `exists_nonemptyInterval_add_neg_one_smul_ne_zero`.
  * Lebesgue integral on $C(T, X)$ -> `lspaceIntegral`, `dist_lspaceIntegral_le`,
    `parametricLSpaceIntegral`, `lspaceIntegral_eq_bochner`.
  * `\label{s::fredholmEquation}` (iterated kernel operator $\lambda^n$ and kernels $Q_n$) ->
    `kernelOp`, `iteratedKernel`, `kernelOp_iterate_apply`.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2103_13914

/-! ### Section 1: Vahrameev–Babenko $L$-spaces -/

/-- A Vahrameev–Babenko $L$-space: a semi-linear metric space whose metric satisfies translation
subadditivity and absolute scalar homogeneity. -/
class IsLSpace (X : Type*) [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] : Prop where
  /-- Scalar multiplication by `1` acts as the identity. -/
  one_smul : ∀ x : X, (1 : ℝ) • x = x
  /-- Scalar multiplication associates with real multiplication. -/
  mul_smul : ∀ (a b : ℝ) (x : X), (a * b) • x = a • (b • x)
  /-- Scalar multiplication by `0` yields the additive identity. -/
  zero_smul : ∀ x : X, (0 : ℝ) • x = 0
  /-- Scalar multiplication preserves the additive identity. -/
  smul_zero : ∀ a : ℝ, a • (0 : X) = 0
  /-- Scalar multiplication distributes over addition in `X`. -/
  smul_add : ∀ (a : ℝ) (x y : X), a • (x + y) = a • x + a • y
  /-- Addition of scalars of the same sign distributes over scalar multiplication. -/
  add_smul_of_sameSign : ∀ {a b : ℝ} (x : X), 0 ≤ a * b → (a + b) • x = a • x + b • x
  /-- Joint subadditivity of the metric with respect to addition. -/
  dist_add_le : ∀ x y z w : X, dist (x + z) (y + w) ≤ dist x y + dist z w
  /-- Absolute homogeneity of the metric with respect to scalar multiplication. -/
  dist_smul : ∀ (a : ℝ) (x y : X), dist (a • x) (a • y) = |a| * dist x y

section LSpaceProps

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

namespace IsLSpace

/-- Addition of non-negative scalars distributes over scalar multiplication in an $L$-space. -/
theorem add_smul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : X) :
    (a + b) • x = a • x + b • x :=
  add_smul_of_sameSign x (mul_nonneg ha hb)

/-- Addition of non-positive scalars distributes over scalar multiplication in an $L$-space. -/
theorem add_smul_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (x : X) :
    (a + b) • x = a • x + b • x :=
  add_smul_of_sameSign x (mul_nonneg_of_nonpos_of_nonpos ha hb)

/-- Finite sums of non-negative scalars distribute over scalar multiplication in an $L$-space. -/
theorem sum_smul_nonneg {ι : Type*} (s : Finset ι) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) (x : X) :
    (∑ i ∈ s, c i) • x = ∑ i ∈ s, c i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_smul]
  | insert i s hi ih =>
    have hci : 0 ≤ c i := hc i (Finset.mem_insert_self i s)
    have hcs : ∀ j ∈ s, 0 ≤ c j := fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, add_smul_nonneg hci (Finset.sum_nonneg hcs), ih hcs,
      Finset.sum_insert hi]

/-- Scalar multiplication distributes over finite sums in an $L$-space. -/
theorem smul_sum {ι : Type*} (a : ℝ) (s : Finset ι) (f : ι → X) :
    a • ∑ i ∈ s, f i = ∑ i ∈ s, a • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, smul_add, ih, Finset.sum_insert hi]

/-- Subadditivity of distance across finite sums in an $L$-space. -/
theorem dist_sum_le {ι : Type*} (s : Finset ι) (f g : ι → X) :
    dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (dist_add_le _ _ _ _).trans (add_le_add le_rfl ih)

/-- Left translation is non-expansive in an $L$-space. -/
theorem dist_add_left (x y z : X) : dist (x + y) (x + z) ≤ dist y z := by
  simpa using dist_add_le x x y z

/-- Right translation is non-expansive in an $L$-space. -/
theorem dist_add_right (x y z : X) : dist (x + z) (y + z) ≤ dist x y := by
  simpa using dist_add_le x y z z

@[simp, grind =]
theorem dist_smul_zero (a : ℝ) (x : X) : dist (a • x) 0 = |a| * dist x 0 := by
  simpa [smul_zero] using dist_smul a x 0

/-- Metric Lipschitz bound in the scalar argument for non-negative scalars in an $L$-space. -/
theorem dist_smul_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : X) :
    dist (a • x) (b • x) ≤ |a - b| * dist x 0 := by
  rcases le_total a b with hab | hba
  · have hsplit : b • x = a • x + (b - a) • x := by
      rw [← add_smul_nonneg ha (sub_nonneg.mpr hab), add_sub_cancel]
    calc dist (a • x) (b • x)
        = dist (a • x + 0) (a • x + (b - a) • x) := by rw [add_zero, hsplit]
      _ ≤ dist 0 ((b - a) • x) := dist_add_left (a • x) 0 ((b - a) • x)
      _ = |a - b| * dist x 0 := by rw [dist_comm, dist_smul_zero, abs_sub_comm]
  · have hsplit : a • x = b • x + (a - b) • x := by
      rw [← add_smul_nonneg hb (sub_nonneg.mpr hba), add_sub_cancel]
    calc dist (a • x) (b • x)
        = dist (b • x + (a - b) • x) (b • x + 0) := by rw [add_zero, hsplit]
      _ ≤ dist ((a - b) • x) 0 := dist_add_left (b • x) ((a - b) • x) 0
      _ = |a - b| * dist x 0 := dist_smul_zero (a - b) x

/-- Metric Lipschitz bound in the scalar argument for non-positive scalars in an $L$-space. -/
theorem dist_smul_sub_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (x : X) :
    dist (a • x) (b • x) ≤ |a - b| * dist x 0 := by
  have key := dist_smul_sub_le_of_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) ((-1 : ℝ) • x)
  have h1 : (-a) • ((-1 : ℝ) • x) = a • x := by rw [← mul_smul, mul_neg_one, neg_neg]
  have h2 : (-b) • ((-1 : ℝ) • x) = b • x := by rw [← mul_smul, mul_neg_one, neg_neg]
  have h3 : dist ((-1 : ℝ) • x) 0 = dist x 0 := by simp [dist_smul_zero]
  have h4 : |-a - -b| = |a - b| := by rw [neg_sub_neg, abs_sub_comm]
  rwa [h1, h2, h3, h4] at key

/-- Addition is jointly continuous on any $L$-space. -/
theorem continuous_add : Continuous (fun p : X × X ↦ p.1 + p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxy
  exact (dist_add_le x x₀ y y₀).trans_lt ((add_lt_add hxy.1 hxy.2).trans_eq (add_halves ε))

/-- Every $L$-space has continuous addition. -/
scoped instance instContinuousAdd : ContinuousAdd X :=
  ⟨continuous_add⟩

/-- Non-negative scalar multiplication is jointly continuous on any $L$-space. -/
theorem continuous_smul_nonneg : Continuous (fun p : {r : ℝ // 0 ≤ r} × X ↦ p.1.1 • p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨⟨a₀, ha₀⟩, x₀⟩ ε hε
  let M : ℝ := (|a₀| + 1) + (dist x₀ 0 + 1)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨⟨a, ha⟩, x⟩ hax
  rw [Prod.dist_eq, max_lt_iff] at hax
  have ha_dist : |a - a₀| < min 1 (ε / (2 * M)) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hax.1
  have ha_eps : |a - a₀| < ε / (2 * M) := ha_dist.trans_le (min_le_right _ _)
  have hx_eps : dist x x₀ < ε / (2 * M) := hax.2.trans_le (min_le_right _ _)
  have ha_one : |a - a₀| < 1 := ha_dist.trans_le (min_le_left _ _)
  have ha_bd : |a| ≤ M := by
    have h1 : |a| ≤ |a₀| + |a - a₀| := by
      simpa [add_sub_cancel] using abs_add_le a₀ (a - a₀)
    have h2 : 0 ≤ dist x₀ 0 + 1 := by positivity
    linarith
  have hx₀_bd : dist x₀ 0 ≤ M := by
    have h1 : 0 ≤ |a₀| + 1 := by positivity
    linarith
  calc dist (a • x) (a₀ • x₀)
      ≤ dist (a • x) (a • x₀) + dist (a • x₀) (a₀ • x₀) := dist_triangle _ _ _
    _ ≤ |a| * dist x x₀ + |a - a₀| * dist x₀ 0 :=
        add_le_add (le_of_eq (dist_smul a x x₀)) (dist_smul_sub_le_of_nonneg ha ha₀ x₀)
    _ ≤ M * dist x x₀ + |a - a₀| * M :=
        add_le_add (mul_le_mul_of_nonneg_right ha_bd dist_nonneg)
          (mul_le_mul_of_nonneg_left hx₀_bd (abs_nonneg _))
    _ < M * (ε / (2 * M)) + (ε / (2 * M)) * M :=
        add_lt_add (mul_lt_mul_of_pos_left hx_eps hM) (mul_lt_mul_of_pos_right ha_eps hM)
    _ = ε := by field_simp; ring

/-- Scalar multiplication `ℝ × X → X` is jointly continuous on any $L$-space. -/
theorem continuous_smul : Continuous (fun p : ℝ × X ↦ p.1 • p.2) := by
  have hneg : Continuous (fun p : {r : ℝ // 0 ≤ r} × X ↦ (-p.1.1) • p.2) := by
    have heq : (fun p : {r : ℝ // 0 ≤ r} × X ↦ (-p.1.1) • p.2) =
        fun p ↦ p.1.1 • ((-1 : ℝ) • p.2) := by
      ext ⟨⟨r, _⟩, x⟩
      rw [← mul_smul, mul_neg_one]
    rw [heq]
    exact continuous_smul_nonneg.comp (continuous_fst.prodMk
      ((Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
        simpa [dist_smul] using hy⟩).comp continuous_snd))
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  rcases lt_trichotomy a₀ 0 with ha₀_neg | rfl | ha₀_pos
  · have hcont := hneg.continuousAt (x := (⟨-a₀, (neg_pos.mpr ha₀_neg).le⟩, x₀))
    rw [Metric.continuousAt_iff] at hcont ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont ε hε
    refine ⟨min (-a₀ / 2) δ₁, lt_min (by linarith) hδ₁, fun ⟨a, x⟩ hax ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hax
    have ha_dist : |a - a₀| < min (-a₀ / 2) δ₁ := by simpa [Real.dist_eq] using hax.1
    have ha_nonpos : 0 ≤ -a := by
      have h1 : a - a₀ < -a₀ / 2 := (le_abs_self _).trans_lt (ha_dist.trans_le (min_le_left _ _))
      linarith
    have hsub : dist ((⟨-a, ha_nonpos⟩ : {r : ℝ // 0 ≤ r}), x)
        (⟨-a₀, (neg_pos.mpr ha₀_neg).le⟩, x₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hax.2.trans_le (min_le_right _ _)⟩
      simpa [Subtype.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm] using
        ha_dist.trans_le (min_le_right _ _)
    simpa [neg_neg] using hball hsub
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := dist x₀ 0 + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun ⟨a, x⟩ hax ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hax
    have ha_eps : |a| < ε / M :=
      (by simpa [Real.dist_eq] using hax.1 : |a| < _).trans_le (min_le_right _ _)
    have hx_one : dist x x₀ < 1 := hax.2.trans_le (min_le_left _ _)
    have hx_bd : dist x 0 ≤ M := by linarith [dist_triangle x x₀ 0]
    calc dist (a • x) ((0 : ℝ) • x₀)
        = |a| * dist x 0 := by rw [zero_smul, dist_smul_zero]
      _ ≤ |a| * M := mul_le_mul_of_nonneg_left hx_bd (abs_nonneg a)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right ha_eps hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · have hcont := continuous_smul_nonneg.continuousAt (x := (⟨a₀, ha₀_pos.le⟩, x₀))
    rw [Metric.continuousAt_iff] at hcont ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont ε hε
    refine ⟨min (a₀ / 2) δ₁, lt_min (half_pos ha₀_pos) hδ₁, fun ⟨a, x⟩ hax ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hax
    have ha_dist : |a - a₀| < min (a₀ / 2) δ₁ := by simpa [Real.dist_eq] using hax.1
    have ha_nonneg : 0 ≤ a := by
      have h1 : a₀ - a < a₀ / 2 :=
        (abs_sub_comm a a₀ ▸ le_abs_self (a₀ - a)).trans_lt (ha_dist.trans_le (min_le_left _ _))
      linarith
    have hsub : dist ((⟨a, ha_nonneg⟩ : {r : ℝ // 0 ≤ r}), x) (⟨a₀, ha₀_pos.le⟩, x₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using ha_dist.trans_le (min_le_right _ _),
        hax.2.trans_le (min_le_right _ _)⟩
    exact hball hsub

/-- Every $L$-space has jointly continuous real scalar multiplication. -/
scoped instance instContinuousSMul : ContinuousSMul ℝ X :=
  ⟨continuous_smul⟩

end IsLSpace

end LSpaceProps

open scoped IsLSpace

/-! ### Canonical instances of `IsLSpace` -/

/-- Every real normed space is a Vahrameev–Babenko $L$-space. -/
instance instIsLSpaceOfNormedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLSpace E where
  one_smul := _root_.one_smul ℝ
  mul_smul := SemigroupAction.mul_smul
  zero_smul := _root_.zero_smul ℝ
  smul_zero := _root_.smul_zero
  smul_add := _root_.smul_add
  add_smul_of_sameSign x _ := _root_.add_smul _ _ x
  dist_add_le x y z w := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm]
    exact norm_add_le _ _
  dist_smul a x y := by
    rw [dist_eq_norm, dist_eq_norm, ← _root_.smul_sub, norm_smul, Real.norm_eq_abs]

/-- Compact real intervals `NonemptyInterval ℝ` form a Vahrameev–Babenko $L$-space. -/
instance instIsLSpaceNonemptyInterval : IsLSpace (NonemptyInterval ℝ) where
  one_smul := _root_.one_smul ℝ
  mul_smul := NonemptyInterval.mul_smul_real
  zero_smul := NonemptyInterval.zero_smul
  smul_zero := NonemptyInterval.smul_zero
  smul_add := NonemptyInterval.smul_add_real
  add_smul_of_sameSign x h := NonemptyInterval.add_smul_of_mul_nonneg h x
  dist_add_le x y z w := by
    simp only [NonemptyInterval.dist_eq, NonemptyInterval.fst_add, NonemptyInterval.snd_add]
    refine max_le ?_ ?_
    · calc |x.fst + z.fst - (y.fst + w.fst)|
          = |(x.fst - y.fst) + (z.fst - w.fst)| := by ring_nf
        _ ≤ |x.fst - y.fst| + |z.fst - w.fst| := abs_add_le _ _
        _ ≤ max |x.fst - y.fst| |x.snd - y.snd| + max |z.fst - w.fst| |z.snd - w.snd| :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |x.snd + z.snd - (y.snd + w.snd)|
          = |(x.snd - y.snd) + (z.snd - w.snd)| := by ring_nf
        _ ≤ |x.snd - y.snd| + |z.snd - w.snd| := abs_add_le _ _
        _ ≤ max |x.fst - y.fst| |x.snd - y.snd| + max |z.fst - w.fst| |z.snd - w.snd| :=
            add_le_add (le_max_right _ _) (le_max_right _ _)
  dist_smul := NonemptyInterval.dist_smul

/-- `NonemptyInterval ℝ` is a complete metric space under the supremum endpoint metric. -/
scoped instance instCompleteSpaceNonemptyInterval : CompleteSpace (NonemptyInterval ℝ) := by
  rw [completeSpace_iff_isComplete_range NonemptyInterval.toProd_isometry.isUniformInducing]
  have hrange : Set.range (NonemptyInterval.toProd : NonemptyInterval ℝ → ℝ × ℝ) =
      {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.fst_le_snd, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  rw [hrange]
  exact (isClosed_le continuous_fst continuous_snd).isComplete

/-- `NonemptyInterval ℝ` is a genuine non-vector-space $L$-space: `[0, 1] + (-1) • [0, 1] ≠ 0`. -/
theorem exists_nonemptyInterval_add_neg_one_smul_ne_zero :
    ∃ x : NonemptyInterval ℝ, x + (-1 : ℝ) • x ≠ 0 := by
  obtain ⟨x, hx, _⟩ := NonemptyInterval.exists_add_neg_ne_zero
  exact ⟨x, by rwa [NonemptyInterval.neg_one_smul]⟩

/-! ### Section 2: Lebesgue integral of continuous $L$-space-valued maps on compact spaces -/

/-- A finite measurable partition of a metric space `T` with controlled pairwise diameter `mesh`. -/
private structure MeasurablePartition (T : Type*) [MetricSpace T] [MeasurableSpace T] where
  k : ℕ
  part : Fin k → Set T
  measurableSet_part : ∀ i, MeasurableSet (part i)
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint part)
  iUnion_eq : (⋃ i, part i) = Set.univ
  mesh : ℝ
  diam_le : ∀ i, ∀ x ∈ part i, ∀ y ∈ part i, dist x y ≤ mesh

/-- Canonical dyadic finite measurable partition of a compact metric space `T` obtained by covering
`T` with finitely many open balls of radius `(2⁻¹ : ℝ) ^ (n + 1)` and disjointifying them. -/
private noncomputable def dyadicPartition (T : Type*) [MetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (n : ℕ) : MeasurablePartition T := by
  classical
  let r : ℝ := (2⁻¹ : ℝ) ^ (n + 1)
  have hr : 0 < r := by positivity
  let hcov := isCompact_univ.elim_nhds_subcover (fun x : T ↦ Metric.ball x r)
    (fun x _ ↦ Metric.ball_mem_nhds x hr)
  let t : Finset T := Classical.choose hcov
  have ht : Set.univ ⊆ ⋃ x ∈ t, Metric.ball x r := (Classical.choose_spec hcov).2
  let e : Fin t.card ≃ {x // x ∈ t} := t.equivFin.symm
  let B : Fin t.card → Set T := fun i ↦ Metric.ball (e i).1 r
  let E : Fin t.card → Set T := fun i ↦ B i \ ⋃ j ∈ Finset.univ.filter (· < i), B j
  refine
    { k := t.card
      part := E
      measurableSet_part := fun i ↦
        Metric.isOpen_ball.measurableSet.diff
          ((Finset.univ.filter (· < i)).measurableSet_biUnion
            fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      pairwiseDisjoint := ?_
      iUnion_eq := ?_
      mesh := (2⁻¹ : ℝ) ^ n
      diam_le := ?_ }
  · intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hxi.1
  · apply Subset.antisymm (subset_univ _)
    intro x hx
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht hx)
    let i₀ : Fin t.card := e.symm ⟨c, hct⟩
    have hxi₀ : x ∈ B i₀ := by
      change x ∈ Metric.ball (e (e.symm ⟨c, hct⟩)).1 r
      simpa using hxc
    let S : Finset (Fin t.card) := Finset.univ.filter (fun i ↦ x ∈ B i)
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hxi₀⟩⟩
    let m : Fin t.card := S.min' hS
    refine Set.mem_iUnion.mpr ⟨m, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun hlt_u ↦ ?_⟩
    obtain ⟨j, hj_mem, hxj⟩ := Set.mem_iUnion₂.mp hlt_u
    exact not_le_of_gt (Finset.mem_filter.mp hj_mem).2
      (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  · intro i x hx y hy
    have hxb : dist x (e i).1 < r := Metric.mem_ball.mp hx.1
    have hyb : dist y (e i).1 < r := Metric.mem_ball.mp hy.1
    have h2r : 2 * r = (2⁻¹ : ℝ) ^ n := by dsimp [r]; ring
    calc dist x y
        ≤ dist x (e i).1 + dist (e i).1 y := dist_triangle _ _ _
      _ = dist x (e i).1 + dist y (e i).1 := by rw [dist_comm (e i).1 y]
      _ ≤ r + r := add_le_add hxb.le hyb.le
      _ = (2⁻¹ : ℝ) ^ n := by linarith

private lemma tendsto_dyadicPartition_mesh {T : Type*} [MetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] :
    Tendsto (fun n : ℕ ↦ (dyadicPartition T n).mesh) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)

section PartitionSumAlgebra

variable {T : Type*} [MeasurableSpace T] (μ : Measure T)

/-- Single-cell Riemann–Lebesgue term `(μ s).toReal • F x_s` when `s` is nonempty, and `0` when `s`
is empty. -/
private noncomputable def partTerm {X : Type*} [Zero X] [SMul ℝ X]
    (s : Set T) (F : T → X) : X := by
  classical
  exact if h : s.Nonempty then (μ s).toReal • F h.some else 0

private lemma partTerm_of_nonempty {X : Type*} [Zero X] [SMul ℝ X]
    {s : Set T} (hs : s.Nonempty) (F : T → X) :
    partTerm μ s F = (μ s).toReal • F hs.some := by
  classical
  simp [partTerm, hs]

private lemma partTerm_of_not_nonempty {X : Type*} [Zero X] [SMul ℝ X]
    {s : Set T} (hs : ¬ s.Nonempty) (F : T → X) :
    partTerm μ s F = 0 := by
  classical
  simp [partTerm, hs]

private lemma partTerm_const {X : Type*} [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]
    (s : Set T) (x : X) :
    partTerm μ s (fun _ ↦ x) = (μ s).toReal • x := by
  by_cases h : s.Nonempty
  · exact partTerm_of_nonempty μ h _
  · rw [partTerm_of_not_nonempty μ h, Set.not_nonempty_iff_eq_empty.mp h, measure_empty,
      ENNReal.toReal_zero, IsLSpace.zero_smul]

/-- Finite measurable-partition Riemann–Lebesgue sum in `X`. -/
private noncomputable def partitionSum [MetricSpace T] {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    (P : MeasurablePartition T) (F : T → X) : X :=
  ∑ i : Fin P.k, partTerm μ (P.part i) F

section MetricPartitionAlgebra

variable [MetricSpace T]
variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

private lemma partitionSum_add (P : MeasurablePartition T) (F₁ F₂ : T → X) :
    partitionSum μ P (fun t ↦ F₁ t + F₂ t) = partitionSum μ P F₁ + partitionSum μ P F₂ := by
  simp only [partitionSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (P.part i).Nonempty
  · simp [partTerm_of_nonempty μ h, IsLSpace.smul_add]
  · simp [partTerm_of_not_nonempty μ h]

private lemma partitionSum_smul (P : MeasurablePartition T) (c : ℝ) (F : T → X) :
    partitionSum μ P (fun t ↦ c • F t) = c • partitionSum μ P F := by
  simp only [partitionSum, IsLSpace.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (P.part i).Nonempty
  · rw [partTerm_of_nonempty μ h, partTerm_of_nonempty μ h, ← IsLSpace.mul_smul, mul_comm,
      IsLSpace.mul_smul]
  · rw [partTerm_of_not_nonempty μ h, partTerm_of_not_nonempty μ h, IsLSpace.smul_zero]

/-- Pointwise comparison between partition sums of two maps `F₁, F₂` on the same partition `P`. -/
private lemma dist_partitionSum_pair_le (P : MeasurablePartition T) (F₁ F₂ : T → X) :
    dist (partitionSum μ P F₁) (partitionSum μ P F₂) ≤
      partitionSum μ P (fun s ↦ dist (F₁ s) (F₂ s)) := by
  refine (IsLSpace.dist_sum_le _ _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : (P.part i).Nonempty
  · rw [partTerm_of_nonempty μ hi, partTerm_of_nonempty μ hi, partTerm_of_nonempty μ hi,
      IsLSpace.dist_smul, abs_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  · simp [partTerm_of_not_nonempty μ hi]

section FiniteMeasurePartition

variable [IsFiniteMeasure μ]

private lemma measure_toReal_part_sum (P : MeasurablePartition T) :
    ∑ i : Fin P.k, (μ (P.part i)).toReal = (μ Set.univ).toReal := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.k))) P.part :=
    fun _ _ _ _ hij ↦ P.pairwiseDisjoint hij
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin P.k)), MeasurableSet (P.part i) :=
    fun i _ ↦ P.measurableSet_part i
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin P.k)), μ (P.part i) ≠ ∞ :=
    fun i _ ↦ measure_ne_top μ _
  have hbi := (measureReal_biUnion_finset (μ := μ) hd hm hfin).symm
  simp only [Finset.mem_univ, iUnion_true, P.iUnion_eq, measureReal_def] at hbi
  exact hbi

private lemma measure_toReal_inter_sum (P Q : MeasurablePartition T) (i : Fin P.k) :
    ∑ j : Fin Q.k, (μ (P.part i ∩ Q.part j)).toReal = (μ (P.part i)).toReal := by
  let g : Fin Q.k → Set T := fun j ↦ P.part i ∩ Q.part j
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Q.k))) g :=
    fun j₁ _ j₂ _ hij ↦ (Q.pairwiseDisjoint hij).mono inter_subset_right inter_subset_right
  have hm : ∀ j ∈ (Finset.univ : Finset (Fin Q.k)), MeasurableSet (g j) :=
    fun j _ ↦ (P.measurableSet_part i).inter (Q.measurableSet_part j)
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin Q.k)), μ (g j) ≠ ∞ :=
    fun _ _ ↦ measure_ne_top μ _
  have hunion : (⋃ j : Fin Q.k, g j) = P.part i := by
    dsimp [g]
    rw [← Set.inter_iUnion, Q.iUnion_eq, inter_univ]
  have hbi := (measureReal_biUnion_finset (μ := μ) hd hm hfin).symm
  simp only [Finset.mem_univ, iUnion_true, hunion, measureReal_def, g] at hbi
  exact hbi

private lemma partitionSum_const (P : MeasurablePartition T) (x : X) :
    partitionSum μ P (fun _ ↦ x) = (μ Set.univ).toReal • x := by
  simp only [partitionSum, partTerm_const]
  rw [← IsLSpace.sum_smul_nonneg _ (fun _ _ ↦ ENNReal.toReal_nonneg), measure_toReal_part_sum]

/-- Common-refinement stability estimate between two partition sums of mesh `P.mesh` and
`Q.mesh`. -/
private lemma dist_partitionSum_le (P Q : MeasurablePartition T) (F : T → X) {ε : ℝ}
    (hosc : ∀ x y : T, dist x y ≤ P.mesh + Q.mesh → dist (F x) (F y) ≤ ε) :
    dist (partitionSum μ P F) (partitionSum μ Q F) ≤ (μ Set.univ).toReal * ε := by
  classical
  let leftCell : Fin P.k → Fin Q.k → X := fun i j ↦
    if hi : (P.part i).Nonempty then (μ (P.part i ∩ Q.part j)).toReal • F hi.some else 0
  let rightCell : Fin P.k → Fin Q.k → X := fun i j ↦
    if hj : (Q.part j).Nonempty then (μ (P.part i ∩ Q.part j)).toReal • F hj.some else 0
  have hleft : ∀ i, ∑ j : Fin Q.k, leftCell i j = partTerm μ (P.part i) F := fun i ↦ by
    by_cases hi : (P.part i).Nonempty
    · have hcell_eq : ∀ j : Fin Q.k,
          leftCell i j = (μ (P.part i ∩ Q.part j)).toReal • F hi.some := fun j ↦ by
        dsimp [leftCell]; split_ifs; rfl
      simp_rw [hcell_eq, partTerm_of_nonempty μ hi]
      rw [← IsLSpace.sum_smul_nonneg _ (fun _ _ ↦ ENNReal.toReal_nonneg),
        measure_toReal_inter_sum]
    · simp [leftCell, hi, partTerm_of_not_nonempty μ hi]
  have hright : ∀ j, ∑ i : Fin P.k, rightCell i j = partTerm μ (Q.part j) F := fun j ↦ by
    by_cases hj : (Q.part j).Nonempty
    · have hcell_eq : ∀ i : Fin P.k,
          rightCell i j = (μ (Q.part j ∩ P.part i)).toReal • F hj.some := fun i ↦ by
        dsimp [rightCell]; split_ifs; rw [Set.inter_comm]
      simp_rw [hcell_eq, partTerm_of_nonempty μ hj]
      rw [← IsLSpace.sum_smul_nonneg _ (fun _ _ ↦ ENNReal.toReal_nonneg),
        measure_toReal_inter_sum]
    · simp [rightCell, hj, partTerm_of_not_nonempty μ hj]
  have hP : partitionSum μ P F = ∑ i : Fin P.k, ∑ j : Fin Q.k, leftCell i j :=
    Finset.sum_congr rfl fun i _ ↦ (hleft i).symm
  have hQ : partitionSum μ Q F = ∑ i : Fin P.k, ∑ j : Fin Q.k, rightCell i j :=
    (Finset.sum_congr rfl fun j _ ↦ (hright j).symm).trans Finset.sum_comm
  have hcell : ∀ i j, dist (leftCell i j) (rightCell i j) ≤
      (μ (P.part i ∩ Q.part j)).toReal * ε := fun i j ↦ by
    by_cases hij : (P.part i ∩ Q.part j).Nonempty
    · have hi : (P.part i).Nonempty := hij.left
      have hj : (Q.part j).Nonempty := hij.right
      have hLC : leftCell i j = (μ (P.part i ∩ Q.part j)).toReal • F hi.some := by
        dsimp [leftCell]; split_ifs; rfl
      have hRC : rightCell i j = (μ (P.part i ∩ Q.part j)).toReal • F hj.some := by
        dsimp [rightCell]; split_ifs; rfl
      rw [hLC, hRC, IsLSpace.dist_smul, abs_of_nonneg ENNReal.toReal_nonneg]
      obtain ⟨z, hzi, hzj⟩ := hij
      have hdist : dist hi.some hj.some ≤ P.mesh + Q.mesh :=
        (dist_triangle hi.some z hj.some).trans
          (add_le_add (P.diam_le i hi.some hi.some_mem z hzi)
            (Q.diam_le j z hzj hj.some hj.some_mem))
      exact mul_le_mul_of_nonneg_left (hosc _ _ hdist) ENNReal.toReal_nonneg
    · have hemp : P.part i ∩ Q.part j = ∅ := Set.not_nonempty_iff_eq_empty.mp hij
      have hLC : leftCell i j = 0 := by
        dsimp [leftCell]; split_ifs with hi <;> [simp [hemp, IsLSpace.zero_smul]; rfl]
      have hRC : rightCell i j = 0 := by
        dsimp [rightCell]; split_ifs with hj <;> [simp [hemp, IsLSpace.zero_smul]; rfl]
      rw [hLC, hRC, dist_self, hemp, measure_empty, ENNReal.toReal_zero, zero_mul]
  rw [hP, hQ]
  calc dist (∑ i, ∑ j, leftCell i j) (∑ i, ∑ j, rightCell i j)
      ≤ ∑ i, dist (∑ j, leftCell i j) (∑ j, rightCell i j) := IsLSpace.dist_sum_le _ _ _
    _ ≤ ∑ i, ∑ j, dist (leftCell i j) (rightCell i j) :=
        Finset.sum_le_sum fun i _ ↦ IsLSpace.dist_sum_le _ _ _
    _ ≤ ∑ i, ∑ j, (μ (P.part i ∩ Q.part j)).toReal * ε :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
    _ = (∑ i, (μ (P.part i)).toReal) * ε := by
        simp_rw [← Finset.sum_mul, measure_toReal_inter_sum]
    _ = (μ Set.univ).toReal * ε := by rw [measure_toReal_part_sum]

end FiniteMeasurePartition

end MetricPartitionAlgebra

end PartitionSumAlgebra

section LSpaceIntegralConstruction

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure T) [IsFiniteMeasure μ]

section PartitionSumLSpace

variable {X : Type*} [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

/-- The sequence of dyadic partition sums of any continuous `F : C(T, X)` is Cauchy in `X`. -/
private lemma cauchySeq_dyadicPartitionSum (F : C(T, X)) :
    CauchySeq (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) F) := by
  rw [Metric.cauchySeq_iff]
  intro η hη
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := η / M
  have hε : 0 < ε := div_pos hη hM
  obtain ⟨δ, hδ, hF⟩ := F.uniform_continuity ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadicPartition_mesh (T := T)))
    (δ / 2) (half_pos hδ)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_lt : (dyadicPartition T m).mesh < δ / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm)
  have hn_lt : (dyadicPartition T n).mesh < δ / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
  have hosc : ∀ x y : T,
      dist x y ≤ (dyadicPartition T m).mesh + (dyadicPartition T n).mesh →
      dist (F x) (F y) ≤ ε := fun x y hxy ↦
    (hF (hxy.trans_lt (by linarith))).le
  calc dist (partitionSum μ (dyadicPartition T m) F) (partitionSum μ (dyadicPartition T n) F)
      ≤ (μ Set.univ).toReal * ε :=
        dist_partitionSum_le μ (dyadicPartition T m) (dyadicPartition T n) F hosc
    _ < M * ε := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hε
    _ = η := mul_div_cancel₀ η hM.ne'

end PartitionSumLSpace

section LSpaceIntegralAPI

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

private lemma exists_tendsto_dyadicPartitionSum (F : C(T, X)) :
    ∃ x : X, Tendsto (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) F) atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete (cauchySeq_dyadicPartitionSum μ F)

/-- The Vahrameev–Babenko Lebesgue integral $\int_T F(s)\,d\mu(s) \in X$ of a continuous map
`F : C(T, X)` from a compact metric space `T` with finite Borel measure `μ` into a complete
$L$-space `X`, defined as the limit of dyadic measurable-partition sums. -/
noncomputable def lspaceIntegral (F : C(T, X)) : X :=
  Classical.choose (exists_tendsto_dyadicPartitionSum μ F)

private lemma tendsto_dyadicPartitionSum (F : C(T, X)) :
    Tendsto (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) F) atTop
      (𝓝 (lspaceIntegral μ F)) :=
  Classical.choose_spec (exists_tendsto_dyadicPartitionSum μ F)

/-- Unique limit characterization of `lspaceIntegral μ F` for any sequence of finite measurable
partitions of `T` whose mesh tends to `0`. -/
private lemma lspaceIntegral_eq_of_tendsto_partitionSum {P : ℕ → MeasurablePartition T}
    (hP : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0)) {F : C(T, X)} {x : X}
    (hx : Tendsto (fun n ↦ partitionSum μ (P n) F) atTop (𝓝 x)) :
    lspaceIntegral μ F = x := by
  have ht : Tendsto (fun n ↦ partitionSum μ (P n) F) atTop (𝓝 (lspaceIntegral μ F)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let M : ℝ := (μ Set.univ).toReal + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := (η / 2) / M
    have hε : 0 < ε := div_pos (half_pos hη) hM
    obtain ⟨δ, hδ, hF⟩ := F.uniform_continuity ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hP) (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadicPartition_mesh (T := T)))
      (δ / 2) (half_pos hδ)
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadicPartitionSum μ F))
      (η / 2) (half_pos hη)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hm₁ : (P n).mesh < δ / 2 :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn))
    have hm₂ : (dyadicPartition T n).mesh < δ / 2 :=
      (le_abs_self _).trans_lt (by
        simpa [Real.dist_eq] using hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
    have hosc : ∀ y z : T, dist y z ≤ (P n).mesh + (dyadicPartition T n).mesh →
        dist (F y) (F z) ≤ ε := fun y z hyz ↦ (hF (hyz.trans_lt (by linarith))).le
    have hclose : dist (partitionSum μ (P n) F) (partitionSum μ (dyadicPartition T n) F) <
        η / 2 := by
      calc dist (partitionSum μ (P n) F) (partitionSum μ (dyadicPartition T n) F)
          ≤ (μ Set.univ).toReal * ε :=
            dist_partitionSum_le μ (P n) (dyadicPartition T n) F hosc
        _ < M * ε := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hε
        _ = η / 2 := mul_div_cancel₀ (η / 2) hM.ne'
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hclose
      (hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn))).trans_eq (add_halves η))
  exact tendsto_nhds_unique ht hx

/-- Integral of a constant continuous map in an $L$-space. -/
@[simp, grind =]
theorem lspaceIntegral_const (x : X) :
    lspaceIntegral μ (ContinuousMap.const T x) = (μ Set.univ).toReal • x := by
  refine lspaceIntegral_eq_of_tendsto_partitionSum μ tendsto_dyadicPartition_mesh ?_
  have hconst : (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) (ContinuousMap.const T x)) =
      fun _ ↦ (μ Set.univ).toReal • x :=
    funext fun n ↦ partitionSum_const μ (dyadicPartition T n) x
  rw [hconst]
  exact tendsto_const_nhds

/-- Integral of the zero continuous map in an $L$-space. -/
@[simp, grind =]
theorem lspaceIntegral_zero : lspaceIntegral μ (0 : C(T, X)) = 0 := by
  have h0 : (0 : C(T, X)) = ContinuousMap.const T 0 := rfl
  rw [h0, lspaceIntegral_const, IsLSpace.smul_zero]

/-- Additivity of the $L$-space integral on `C(T, X)`. -/
@[simp, grind =]
theorem lspaceIntegral_add (F₁ F₂ : C(T, X)) :
    lspaceIntegral μ (F₁ + F₂) = lspaceIntegral μ F₁ + lspaceIntegral μ F₂ := by
  have hsum : (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) (F₁ + F₂)) =
      fun n ↦ partitionSum μ (dyadicPartition T n) F₁ +
        partitionSum μ (dyadicPartition T n) F₂ :=
    funext fun n ↦ partitionSum_add μ (dyadicPartition T n) F₁ F₂
  have ht := tendsto_dyadicPartitionSum μ (F₁ + F₂)
  rw [hsum] at ht
  exact tendsto_nhds_unique ht
    ((tendsto_dyadicPartitionSum μ F₁).add (tendsto_dyadicPartitionSum μ F₂))

/-- Real scalar homogeneity of the $L$-space integral on `C(T, X)`. -/
@[simp, grind =]
theorem lspaceIntegral_smul (c : ℝ) (F : C(T, X)) :
    lspaceIntegral μ (c • F) = c • lspaceIntegral μ F := by
  have hsmul : (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) (c • F)) =
      fun n ↦ c • partitionSum μ (dyadicPartition T n) F :=
    funext fun n ↦ partitionSum_smul μ (dyadicPartition T n) c F
  have ht := tendsto_dyadicPartitionSum μ (c • F)
  rw [hsmul] at ht
  exact tendsto_nhds_unique ht ((tendsto_dyadicPartitionSum μ F).const_smul c)

/-- Non-negative scalar homogeneity of the $L$-space integral on `C(T, X)`. -/
theorem lspaceIntegral_smul_nonneg (c : ℝ≥0) (F : C(T, X)) :
    lspaceIntegral μ ((c : ℝ) • F) = (c : ℝ) • lspaceIntegral μ F :=
  lspaceIntegral_smul μ (c : ℝ) F

end LSpaceIntegralAPI

section BochnerAndMetric

/-- Every continuous map from a compact metric space `T` into a normed group `E` is Bochner
integrable with respect to any finite Borel measure on `T`. -/
private lemma integrable_continuousMap {E : Type*} [NormedAddCommGroup E] (F : C(T, E)) :
    Integrable F μ :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- On any real Banach space `E`, `lspaceIntegral μ F` agrees with Mathlib's Bochner integral
`∫ s, F s ∂μ`. -/
theorem lspaceIntegral_eq_bochner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : C(T, E)) :
    lspaceIntegral μ F = ∫ s, F s ∂μ := by
  classical
  refine lspaceIntegral_eq_of_tendsto_partitionSum μ tendsto_dyadicPartition_mesh ?_
  rw [Metric.tendsto_atTop]
  intro η hη
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := η / M
  have hε : 0 < ε := div_pos hη hM
  obtain ⟨δ, hδ, hF⟩ := F.uniform_continuity ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_dyadicPartition_mesh (T := T))) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  let P := dyadicPartition T n
  have hmesh : P.mesh < δ := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
  let c : Fin P.k → E := fun i ↦ if hi : (P.part i).Nonempty then F hi.some else 0
  have hterm : ∀ i : Fin P.k, partTerm μ (P.part i) F = ∫ s in P.part i, c i ∂μ := fun i ↦ by
    by_cases hi : (P.part i).Nonempty
    · simp [partTerm_of_nonempty μ hi, c, hi, measureReal_def]
    · simp [partTerm_of_not_nonempty μ hi, c, hi]
  have hdecomp : ∫ s, F s ∂μ = ∑ i : Fin P.k, ∫ s in P.part i, F s ∂μ := by
    rw [← setIntegral_univ, ← P.iUnion_eq]
    exact integral_iUnion_fintype P.measurableSet_part P.pairwiseDisjoint
      fun i ↦ (integrable_continuousMap μ F).integrableOn
  have hdiff : partitionSum μ P F - ∫ s, F s ∂μ =
      ∑ i : Fin P.k, ∫ s in P.part i, (c i - F s) ∂μ := by
    rw [partitionSum, hdecomp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm i, ← integral_sub (integrableOn_const (hs := measure_ne_top μ _))
      (integrable_continuousMap μ F).integrableOn]
  have hcell : ∀ i : Fin P.k, ‖∫ s in P.part i, (c i - F s) ∂μ‖ ≤
      (μ (P.part i)).toReal * ε := fun i ↦ by
    have hint_norm : IntegrableOn (fun s ↦ ‖c i - F s‖) (P.part i) μ :=
      ((integrableOn_const (hs := measure_ne_top μ _)).sub
        (integrable_continuousMap μ F).integrableOn).norm
    calc ‖∫ s in P.part i, (c i - F s) ∂μ‖
        ≤ ∫ s in P.part i, ‖c i - F s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in P.part i, ε ∂μ := by
          refine setIntegral_mono_on hint_norm (integrableOn_const (hs := measure_ne_top μ _))
            (P.measurableSet_part i) fun s hs ↦ ?_
          have hi : (P.part i).Nonempty := ⟨s, hs⟩
          have hci : c i = F hi.some := by simp [c, hi]
          rw [hci, ← dist_eq_norm]
          exact (hF ((P.diam_le i hi.some hi.some_mem s hs).trans_lt hmesh)).le
      _ = (μ (P.part i)).toReal * ε := by rw [setIntegral_const, measureReal_def, smul_eq_mul]
  rw [dist_eq_norm, hdiff]
  calc ‖∑ i : Fin P.k, ∫ s in P.part i, (c i - F s) ∂μ‖
      ≤ ∑ i : Fin P.k, ‖∫ s in P.part i, (c i - F s) ∂μ‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin P.k, (μ (P.part i)).toReal * ε := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = (∑ i : Fin P.k, (μ (P.part i)).toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = (μ Set.univ).toReal * ε := by rw [measure_toReal_part_sum]
    _ < M * ε := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hε
    _ = η := mul_div_cancel₀ η hM.ne'

section MetricAndParametric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

/-- Fundamental metric inequality for the $L$-space integral:
`dist (lspaceIntegral μ F₁) (lspaceIntegral μ F₂) ≤ ∫ s, dist (F₁ s) (F₂ s) ∂μ`. -/
theorem dist_lspaceIntegral_le (F₁ F₂ : C(T, X)) :
    dist (lspaceIntegral μ F₁) (lspaceIntegral μ F₂) ≤ ∫ s, dist (F₁ s) (F₂ s) ∂μ := by
  let φ : C(T, ℝ) := ⟨fun s ↦ dist (F₁ s) (F₂ s), F₁.continuous.dist F₂.continuous⟩
  have h_lhs := (tendsto_dyadicPartitionSum μ F₁).dist (tendsto_dyadicPartitionSum μ F₂)
  have h_rhs : Tendsto (fun n : ℕ ↦ partitionSum μ (dyadicPartition T n) φ)
      atTop (𝓝 (∫ s, dist (F₁ s) (F₂ s) ∂μ)) :=
    lspaceIntegral_eq_bochner μ φ ▸ tendsto_dyadicPartitionSum μ φ
  exact le_of_tendsto_of_tendsto h_lhs h_rhs
    (Eventually.of_forall fun n ↦ dist_partitionSum_pair_le μ (dyadicPartition T n) F₁ F₂)

/-- Integrating a non-negative scalar weight `w : C(T, ℝ)` times a constant vector `x : X` yields
`(∫ s, w s ∂μ) • x`. -/
theorem lspaceIntegral_smul_const_nonneg {w : C(T, ℝ)} (hw : ∀ s, 0 ≤ w s) (x : X) :
    lspaceIntegral μ ⟨fun s ↦ w s • x, w.continuous.smul continuous_const⟩ =
      (∫ s, w s ∂μ) • x := by
  let F : C(T, X) := ⟨fun s ↦ w s • x, w.continuous.smul continuous_const⟩
  have hpart : ∀ P : MeasurablePartition T,
      partitionSum μ P F = (partitionSum μ P w) • x := fun P ↦ by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin P.k)), 0 ≤ partTerm μ (P.part i) w := by
      intro i _
      by_cases hi : (P.part i).Nonempty
      · exact (partTerm_of_nonempty μ hi w).symm ▸ mul_nonneg ENNReal.toReal_nonneg (hw hi.some)
      · rw [partTerm_of_not_nonempty μ hi]
    simp only [partitionSum]
    rw [IsLSpace.sum_smul_nonneg _ hnonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (P.part i).Nonempty
    · rw [partTerm_of_nonempty μ hi, partTerm_of_nonempty μ hi]
      exact (IsLSpace.mul_smul _ _ _).symm
    · rw [partTerm_of_not_nonempty μ hi, partTerm_of_not_nonempty μ hi, IsLSpace.zero_smul]
  refine lspaceIntegral_eq_of_tendsto_partitionSum (F := F) μ tendsto_dyadicPartition_mesh ?_
  simp_rw [hpart]
  exact (lspaceIntegral_eq_bochner μ w ▸ tendsto_dyadicPartitionSum μ w).smul_const x

/-- Parameter continuity of the $L$-space integral over any compact metric parameter space `S`. -/
theorem continuous_lspaceIntegral_curry_of_compact {S : Type*} [PseudoMetricSpace S]
    [CompactSpace S] (G : C(S × T, X)) :
    Continuous (fun u : S ↦ lspaceIntegral μ (G.curry u)) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM : 0 < M := by positivity
  let η : ℝ := ε / M
  have hη : 0 < η := div_pos hε hM
  obtain ⟨δ, hδ, hG⟩ := G.uniform_continuity η hη
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hslice : ∀ s : T, dist (G (u, s)) (G (u₀, s)) ≤ η := fun s ↦ by
    refine (hG ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hu
  have hint : Integrable (fun s : T ↦ dist (G (u, s)) (G (u₀, s))) μ :=
    integrable_continuousMap μ ⟨fun s ↦ dist (G (u, s)) (G (u₀, s)),
      ((G.curry u).continuous).dist ((G.curry u₀).continuous)⟩
  calc dist (lspaceIntegral μ (G.curry u)) (lspaceIntegral μ (G.curry u₀))
      ≤ ∫ s, dist (G (u, s)) (G (u₀, s)) ∂μ :=
        dist_lspaceIntegral_le μ (G.curry u) (G.curry u₀)
    _ ≤ ∫ _, η ∂μ := integral_mono hint (integrable_const η) hslice
    _ = (μ Set.univ).toReal * η := by rw [integral_const, measureReal_def, smul_eq_mul]
    _ < M * η := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hη
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Parameter continuity of `t ↦ lspaceIntegral μ (G.comp (ContinuousMap.coev T T t))` on `T`. -/
theorem continuous_lspaceIntegral_slice (G : C(T × T, X)) :
    Continuous (fun t : T ↦ lspaceIntegral μ (G.comp (ContinuousMap.coev T T t))) := by
  have heq : (fun t : T ↦ lspaceIntegral μ (G.comp (ContinuousMap.coev T T t))) =
      fun t : T ↦ lspaceIntegral μ (G.curry t) :=
    funext fun t ↦ congrArg (lspaceIntegral μ) (ContinuousMap.ext fun _ ↦ rfl)
  rw [heq]
  exact continuous_lspaceIntegral_curry_of_compact μ G

/-- Bundled continuous parameter-dependent $L$-space integral `t ↦ ∫_T G(t, s) dμ(s)` in
`C(T, X)`. -/
@[expose]
noncomputable def parametricLSpaceIntegral (G : C(T × T, X)) : C(T, X) where
  toFun t := lspaceIntegral μ (G.comp (ContinuousMap.coev T T t))
  continuous_toFun := by exact continuous_lspaceIntegral_slice μ G

/-- Definitional expansion of `parametricLSpaceIntegral`. -/
theorem parametricLSpaceIntegral_def (G : C(T × T, X)) :
    parametricLSpaceIntegral μ G =
      ⟨fun t ↦ lspaceIntegral μ (G.comp (ContinuousMap.coev T T t)),
        continuous_lspaceIntegral_slice μ G⟩ := rfl

@[simp, grind =]
theorem parametricLSpaceIntegral_apply (G : C(T × T, X)) (t : T) :
    parametricLSpaceIntegral μ G t = lspaceIntegral μ (G.comp (ContinuousMap.coev T T t)) := rfl

/-- Pointwise metric bound for `parametricLSpaceIntegral`. -/
theorem dist_parametricLSpaceIntegral_apply_le (G₁ G₂ : C(T × T, X)) (t : T) :
    dist (parametricLSpaceIntegral μ G₁ t) (parametricLSpaceIntegral μ G₂ t) ≤
      ∫ s, dist (G₁ (t, s)) (G₂ (t, s)) ∂μ :=
  dist_lspaceIntegral_le μ (G₁.comp (ContinuousMap.coev T T t))
    (G₂.comp (ContinuousMap.coev T T t))

end MetricAndParametric

end BochnerAndMetric

end LSpaceIntegralConstruction

/-! ### Section 3: Continuous Fredholm integral operators and iterated kernels -/

section FredholmKernels

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure T) [IsFiniteMeasure μ]

/-- Continuity of `t ↦ ∫ s, Q (t, s) * w s ∂μ` for `Q : C(T × T, ℝ)` and `w : C(T, ℝ)`. -/
theorem continuous_integral_kernel_mul (Q : C(T × T, ℝ)) (w : C(T, ℝ)) :
    Continuous (fun t : T ↦ ∫ s, Q (t, s) * w s ∂μ) := by
  let G : C(T × T, ℝ) := Q * w.comp ContinuousMap.snd
  have heq : (fun t : T ↦ lspaceIntegral μ (G.curry t)) =
      fun t : T ↦ ∫ s, Q (t, s) * w s ∂μ :=
    funext fun t ↦ lspaceIntegral_eq_bochner μ (G.curry t)
  exact heq ▸ continuous_lspaceIntegral_curry_of_compact μ G

/-- Linear Fredholm integral operator `kernelOp μ Q : C(T, ℝ) → C(T, ℝ)` defined by
`kernelOp μ Q w t = ∫ s, Q (t, s) * w s ∂μ`. -/
@[expose]
noncomputable def kernelOp (Q : C(T × T, ℝ)) (w : C(T, ℝ)) : C(T, ℝ) where
  toFun t := ∫ s, Q (t, s) * w s ∂μ
  continuous_toFun := by exact continuous_integral_kernel_mul μ Q w

/-- Definitional expansion of `kernelOp`. -/
theorem kernelOp_def (Q : C(T × T, ℝ)) (w : C(T, ℝ)) :
    kernelOp μ Q w =
      ⟨fun t ↦ ∫ s, Q (t, s) * w s ∂μ, continuous_integral_kernel_mul μ Q w⟩ := rfl

@[simp, grind =]
theorem kernelOp_apply (Q : C(T × T, ℝ)) (w : C(T, ℝ)) (t : T) :
    kernelOp μ Q w t = ∫ s, Q (t, s) * w s ∂μ := rfl

@[simp, grind =]
theorem kernelOp_zero (Q : C(T × T, ℝ)) : kernelOp μ Q 0 = 0 := by
  ext t; simp

@[simp, grind =]
theorem kernelOp_add (Q : C(T × T, ℝ)) (w₁ w₂ : C(T, ℝ)) :
    kernelOp μ Q (w₁ + w₂) = kernelOp μ Q w₁ + kernelOp μ Q w₂ := by
  ext t
  simp only [kernelOp_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add
    (integrable_continuousMap μ ((Q.curry t) * w₁))
    (integrable_continuousMap μ ((Q.curry t) * w₂))

@[simp, grind =]
theorem kernelOp_smul (Q : C(T × T, ℝ)) (c : ℝ) (w : C(T, ℝ)) :
    kernelOp μ Q (c • w) = c • kernelOp μ Q w := by
  ext t
  simp only [kernelOp_apply, ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (Q (t, _)) c]
  exact integral_const_mul c _

/-- Pointwise non-negativity preservation of `kernelOp μ Q` for a non-negative kernel `Q`. -/
theorem kernelOp_apply_nonneg {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) {w : C(T, ℝ)}
    (hw : ∀ s, 0 ≤ w s) (t : T) :
    0 ≤ kernelOp μ Q w t :=
  integral_nonneg fun s ↦ mul_nonneg (hQ (t, s)) (hw s)

/-- Order non-negativity preservation of `kernelOp μ Q` on `C(T, ℝ)` for a non-negative kernel
`Q`. -/
theorem kernelOp_nonneg {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) {w : C(T, ℝ)} (hw : 0 ≤ w) :
    0 ≤ kernelOp μ Q w :=
  fun t ↦ kernelOp_apply_nonneg μ hQ hw t

/-- Monotonicity of `kernelOp μ Q` on `C(T, ℝ)` for a non-negative kernel `Q`. -/
theorem kernelOp_mono {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) {w₁ w₂ : C(T, ℝ)} (hw : w₁ ≤ w₂) :
    kernelOp μ Q w₁ ≤ kernelOp μ Q w₂ := by
  rw [ContinuousMap.le_def]
  intro t
  rw [kernelOp_apply, kernelOp_apply]
  exact integral_mono
    (integrable_continuousMap μ ((Q.curry t) * w₁))
    (integrable_continuousMap μ ((Q.curry t) * w₂))
    fun s ↦ mul_le_mul_of_nonneg_left (hw s) (hQ (t, s))

/-- Supremum-norm operator bound `‖kernelOp μ Q w‖ ≤ ‖Q‖ * (μ Set.univ).toReal * ‖w‖`. -/
theorem norm_kernelOp_le (Q : C(T × T, ℝ)) (w : C(T, ℝ)) :
    ‖kernelOp μ Q w‖ ≤ ‖Q‖ * (μ Set.univ).toReal * ‖w‖ := by
  rw [(kernelOp μ Q w).norm_le (by positivity)]
  intro t
  have hint : Integrable (fun s : T ↦ ‖Q (t, s) * w s‖) μ :=
    (integrable_continuousMap μ ((Q.curry t) * w)).norm
  calc ‖kernelOp μ Q w t‖
      ≤ ∫ s, ‖Q (t, s) * w s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖Q‖ * ‖w‖ ∂μ := integral_mono hint (integrable_const _) fun s ↦ by
        rw [norm_mul]
        exact mul_le_mul (Q.norm_coe_le_norm (t, s)) (w.norm_coe_le_norm s)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖Q‖ * (μ Set.univ).toReal * ‖w‖ := by
        rw [integral_const, measureReal_def, smul_eq_mul]; ring

/-- Continuity of `(t, s) ↦ ∫ u, K₁(t, u) * K₂(u, s) ∂μ` on `T × T`. -/
theorem continuous_compKernel_integral (K₁ K₂ : C(T × T, ℝ)) :
    Continuous (fun p : T × T ↦ ∫ u, K₁ (p.1, u) * K₂ (u, p.2) ∂μ) := by
  let H : C((T × T) × T, ℝ) :=
    ⟨fun q ↦ K₁ (q.1.1, q.2) * K₂ (q.2, q.1.2),
      (K₁.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (K₂.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩
  have heq : (fun p : T × T ↦ lspaceIntegral μ (H.curry p)) =
      fun p : T × T ↦ ∫ u, K₁ (p.1, u) * K₂ (u, p.2) ∂μ :=
    funext fun p ↦ lspaceIntegral_eq_bochner μ (H.curry p)
  exact heq ▸ continuous_lspaceIntegral_curry_of_compact μ H

/-- Continuous Fredholm kernel composition `(K₁ ∘_μ K₂)(t, s) = ∫ u, K₁(t, u) * K₂(u, s) ∂μ`. -/
@[expose]
noncomputable def compKernel (K₁ K₂ : C(T × T, ℝ)) : C(T × T, ℝ) where
  toFun p := ∫ u, K₁ (p.1, u) * K₂ (u, p.2) ∂μ
  continuous_toFun := by exact continuous_compKernel_integral μ K₁ K₂

/-- Definitional expansion of `compKernel`. -/
theorem compKernel_def (K₁ K₂ : C(T × T, ℝ)) :
    compKernel μ K₁ K₂ =
      ⟨fun p ↦ ∫ u, K₁ (p.1, u) * K₂ (u, p.2) ∂μ, continuous_compKernel_integral μ K₁ K₂⟩ := rfl

@[simp, grind =]
theorem compKernel_apply (K₁ K₂ : C(T × T, ℝ)) (p : T × T) :
    compKernel μ K₁ K₂ p = ∫ u, K₁ (p.1, u) * K₂ (u, p.2) ∂μ := rfl

/-- Iterated continuous Fredholm kernels `Q_n : C(T × T, ℝ)` (`1`-indexed following the source
paper): `iteratedKernel μ Q 0 = 0`, `iteratedKernel μ Q 1 = Q`, and
`iteratedKernel μ Q (n + 1) (t, s) = ∫ u, iteratedKernel μ Q n (t, u) * Q (u, s) ∂μ` for `n ≥ 1`. -/
@[expose]
noncomputable def iteratedKernel (Q : C(T × T, ℝ)) : ℕ → C(T × T, ℝ)
  | 0 => 0
  | 1 => Q
  | n + 2 => compKernel μ (iteratedKernel Q (n + 1)) Q

@[simp, grind =]
theorem iteratedKernel_zero (Q : C(T × T, ℝ)) : iteratedKernel μ Q 0 = 0 := rfl

@[simp, grind =]
theorem iteratedKernel_one (Q : C(T × T, ℝ)) : iteratedKernel μ Q 1 = Q := rfl

@[simp, grind =]
theorem iteratedKernel_add_two (Q : C(T × T, ℝ)) (n : ℕ) :
    iteratedKernel μ Q (n + 2) = compKernel μ (iteratedKernel μ Q (n + 1)) Q := rfl

/-- Pointwise recurrence `Q_{n+1}(t, s) = ∫ u, Q_n(t, u) * Q(u, s) ∂μ` for all `n ≥ 1`. -/
theorem iteratedKernel_succ (Q : C(T × T, ℝ)) {n : ℕ} (hn : 1 ≤ n) (t s : T) :
    iteratedKernel μ Q (n + 1) (t, s) =
      ∫ u, iteratedKernel μ Q n (t, u) * Q (u, s) ∂μ := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rfl

/-- Non-negativity of all iterated kernels `Q_n` when `Q` is non-negative. -/
theorem iteratedKernel_nonneg {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) :
    ∀ (n : ℕ) (p : T × T), 0 ≤ iteratedKernel μ Q n p
  | 0, _ => le_rfl
  | 1, p => hQ p
  | n + 2, p => integral_nonneg fun u ↦
      mul_nonneg (iteratedKernel_nonneg hQ (n + 1) (p.1, u)) (hQ (u, p.2))

/-- Supremum-norm bound on `iteratedKernel μ Q (n + 1)`. -/
theorem norm_iteratedKernel_succ_le (Q : C(T × T, ℝ)) :
    ∀ n : ℕ, ‖iteratedKernel μ Q (n + 1)‖ ≤ ‖Q‖ ^ (n + 1) * (μ Set.univ).toReal ^ n
  | 0 => by simp
  | n + 1 => by
      rw [(iteratedKernel μ Q (n + 2)).norm_le (by positivity)]
      intro p
      have hcont : Continuous (fun u : T ↦
          iteratedKernel μ Q (n + 1) (p.1, u) * Q (u, p.2)) :=
        ((iteratedKernel μ Q (n + 1)).continuous.comp (continuous_const.prodMk continuous_id)).mul
          (Q.continuous.comp (continuous_id.prodMk continuous_const))
      have hint : Integrable (fun u : T ↦
          ‖iteratedKernel μ Q (n + 1) (p.1, u) * Q (u, p.2)‖) μ :=
        (integrable_continuousMap μ ⟨_, hcont⟩).norm
      have ih := norm_iteratedKernel_succ_le Q n
      calc ‖iteratedKernel μ Q (n + 2) p‖
          ≤ ∫ u, ‖iteratedKernel μ Q (n + 1) (p.1, u) * Q (u, p.2)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖iteratedKernel μ Q (n + 1)‖ * ‖Q‖ ∂μ :=
            integral_mono hint (integrable_const _) fun u ↦ by
              rw [norm_mul]
              exact mul_le_mul ((iteratedKernel μ Q (n + 1)).norm_coe_le_norm (p.1, u))
                (Q.norm_coe_le_norm (u, p.2)) (norm_nonneg _) (norm_nonneg _)
        _ = (μ Set.univ).toReal * (‖iteratedKernel μ Q (n + 1)‖ * ‖Q‖) := by
            rw [integral_const, measureReal_def, smul_eq_mul]
        _ ≤ (μ Set.univ).toReal * ((‖Q‖ ^ (n + 1) * (μ Set.univ).toReal ^ n) * ‖Q‖) := by gcongr
        _ = ‖Q‖ ^ (n + 2) * (μ Set.univ).toReal ^ (n + 1) := by ring

/-- Fubini power identity for `(m + 1)`-fold iterates of `kernelOp μ Q`. -/
theorem kernelOp_iterate_succ_apply (Q : C(T × T, ℝ)) :
    ∀ (m : ℕ) (w : C(T, ℝ)) (t : T),
      ((kernelOp μ Q)^[m + 1] w) t = ∫ s, iteratedKernel μ Q (m + 1) (t, s) * w s ∂μ
  | 0, w, t => rfl
  | m + 1, w, t => by
      rw [Function.iterate_succ_apply, kernelOp_iterate_succ_apply Q m (kernelOp μ Q w) t]
      let H : C(T × T, ℝ) :=
        ⟨fun p ↦ iteratedKernel μ Q (m + 1) (t, p.1) * (Q (p.1, p.2) * w p.2),
          ((iteratedKernel μ Q (m + 1)).continuous.comp
            (continuous_const.prodMk continuous_fst)).mul
            (Q.continuous.mul (w.continuous.comp continuous_snd))⟩
      have hH_int : Integrable H (μ.prod μ) :=
        H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
      calc ∫ u, iteratedKernel μ Q (m + 1) (t, u) * kernelOp μ Q w u ∂μ
          = ∫ u, ∫ s, iteratedKernel μ Q (m + 1) (t, u) * (Q (u, s) * w s) ∂μ ∂μ := by
            simp_rw [kernelOp_apply, ← integral_const_mul]
        _ = ∫ s, ∫ u, iteratedKernel μ Q (m + 1) (t, u) * (Q (u, s) * w s) ∂μ ∂μ :=
            integral_integral_swap hH_int
        _ = ∫ s, (∫ u, iteratedKernel μ Q (m + 1) (t, u) * Q (u, s) ∂μ) * w s ∂μ := by
            simp_rw [← mul_assoc, integral_mul_const]
        _ = ∫ s, iteratedKernel μ Q (m + 2) (t, s) * w s ∂μ := rfl

/-- Fubini power identity: for every `n ≥ 1` and `w : C(T, ℝ)`,
`((kernelOp μ Q)^[n] w) t = ∫ s, iteratedKernel μ Q n (t, s) * w s ∂μ`. -/
theorem kernelOp_iterate_apply (Q : C(T × T, ℝ)) {n : ℕ} (hn : 1 ≤ n) (w : C(T, ℝ)) (t : T) :
    ((kernelOp μ Q)^[n] w) t = ∫ s, iteratedKernel μ Q n (t, s) * w s ∂μ := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact kernelOp_iterate_succ_apply μ Q m w t

end FredholmKernels

end Papers.arxiv_2103_13914
