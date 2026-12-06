module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on the Representation
   Power of GHHs", arXiv:2101.11286 (v1), https://arxiv.org/abs/2101.11286. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2101_11286.Defs

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Integrability Dichotomy for Finite Sums of Periodic Functions

This module formalizes Lemma 2.2 of `arXiv:2101.11286v1`: any finite sum
$f(x) = \sum_{i=1}^m f_i(x)$ of periodic functions $f_i : \mathbb{R}^n \to \mathbb{R}$ with nonzero
invariant vectors $v_i \neq 0$ is either non-integrable ($\int_{\mathbb{R}^n} |f| = \infty$) or the
zero function ($f = 0$ almost everywhere with respect to Lebesgue measure, and $f \equiv 0$
identically whenever $f$ is continuous).

Following the inductive proof in Section 2 of the paper:
1. **Base case ($m = 1$)**: for a single periodic (or almost-everywhere periodic) function $f$ with
   invariant vector $v \neq 0$ and orthogonal hyperplane
   $H_v = \{x \in \mathbb{R}^n \mid x^\top v = 0\}$, decomposing $\mathbb{R}^n$ into the countable
   disjoint family of measurable slabs
   $S_k = \{x \mid k \le \langle x, v \rangle / \|v\|^2 < k + 1\}$ ($k \in \mathbb{Z}$) parallel to
   $H_v$ shows that $\int_{S_k}^- |f| = \int_{S_0}^- |f|$ for every $k \in \mathbb{Z}$. Hence
   $\int_{\mathbb{R}^n}^- |f| = \sum_{k \in \mathbb{Z}} \int_{S_0}^- |f|$ is either $\infty$ or $0$.
2. **Inductive step ($m \to m + 1$)**: if $f = \sum_{i=1}^{m+1} f_i$ is integrable, then the
   difference $g(x) := f(x + v_{m+1}) - f(x) = \sum_{i=1}^m (f_i(x + v_{m+1}) - f_i(x))$ is also
   integrable, and each summand $f_i(x + v_{m+1}) - f_i(x)$ is periodic with invariant vector
   $v_i \neq 0$. By the induction hypothesis, $g = 0$ almost everywhere, so $f$ itself is
   almost-everywhere periodic with nonzero invariant vector $v_{m+1}$, and the base case yields
   $f = 0$ almost everywhere (and $f \equiv 0$ everywhere when $f$ is continuous).

## Main declarations

* `Papers.arxiv_2101_11286.orthogonalHyperplane`, `Papers.arxiv_2101_11286.periodicSlab`:
  the orthogonal hyperplane $H_v = \{x \mid x^\top v = 0\}$ and parallel slab decomposition of
  `EuclideanSpace ℝ (Fin n)` along a nonzero vector $v$.
* `Papers.arxiv_2101_11286.lintegral_eq_top_or_eq_zero_of_ae_periodic`,
  `Papers.arxiv_2101_11286.ae_eq_zero_of_integrable_of_ae_periodic`:
  base case ($m = 1$) for an almost-everywhere periodic function with nonzero invariant vector.
* `Papers.arxiv_2101_11286.periodic_shift_sub`: if $f_i$ has period $v_i$, then
  $x \mapsto f_i(x + w) - f_i(x)$ has period $v_i$.
* `Papers.arxiv_2101_11286.ae_eq_zero_of_integrable_sum_periodic`,
  `Papers.arxiv_2101_11286.lintegral_sum_periodic_eq_top_or_eq_zero`,
  `Papers.arxiv_2101_11286.lintegral_sum_periodic_eq_top_or_ae_eq_zero`,
  `Papers.arxiv_2101_11286.lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
  `Papers.arxiv_2101_11286.not_integrable_or_ae_eq_zero_of_sum_periodic`:
  Lemma 2.2 in Lebesgue-integral, almost-everywhere, continuous pointwise, and
  Bochner-integrability forms.
* `Papers.arxiv_2101_11286.IsOrderHH.eq_zero_of_integrable_sub_two`,
  `Papers.arxiv_2101_11286.IsOrderHH.lintegral_eq_top_or_eq_zero_sub_two`:
  every $(n-2)$-HH model on $\mathbb{R}^n$ ($n \ge 2$) is either non-integrable or identically zero.
* `Papers.arxiv_2101_11286.exists_isPeriodicWithNonzeroPeriod_integrable_ne_zero`,
  `Papers.arxiv_2101_11286.not_forall_integrable_sum_periodic_eq_zero`,
  `Papers.arxiv_2101_11286.exists_sum_periodic_lintegral_ne_top_ne_zero_R2`:
  counterexamples showing that without continuity, an integrable periodic function need not be
  pointwise identically zero, and for $m \ge 2$ without measurability the inner Lebesgue integral
  dichotomy fails (via a 1-dimensional Bernstein set on $\mathbb{R}^2$).

## Source correspondence

* `main.tex` (`arXiv:2101.11286v1`):
  * Lemma 2.2 (`main.tex:123-140`) —
    `orthogonalHyperplane`, `lintegral_eq_top_or_eq_zero_of_ae_periodic`,
    `periodic_shift_sub`, `ae_eq_zero_of_integrable_sum_periodic`,
    `lintegral_sum_periodic_eq_top_or_eq_zero`, `lintegral_sum_periodic_eq_top_or_ae_eq_zero`,
    `lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
    `not_integrable_or_ae_eq_zero_of_sum_periodic`.

## Formalization notes

In `main.tex:123-128` (Lemma 2.2), the paper states that every finite sum $f = \sum_{i=1}^m f_i$
of periodic functions satisfies $\int |f| = \infty$ or $f \equiv 0$. Without continuity, pointwise
$f \equiv 0$ does not follow from integrability (for example,
$x \mapsto \mathbf{1}_{x_0 \in \mathbb{Z}}$ is $e_0$-periodic, integrable with $\int |f| = 0$,
and nonzero at $0$; see `not_forall_integrable_sum_periodic_eq_zero`), so the general statements
conclude
`f =ᵐ[volume] 0` (`ae_eq_zero_of_integrable_sum_periodic`) and recover pointwise `∀ x, f x = 0`
under `Continuous` (`lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`). Furthermore, for
$m \ge 2$ in the extended-real lower Lebesgue integral (`lintegral`), `AEMeasurable` is strictly
necessary (`exists_sum_periodic_lintegral_ne_top_ne_zero_R2`), whereas for $m = 1$ no
measurability hypothesis is needed (`lintegral_eq_top_or_eq_zero_of_isPeriodicWithNonzeroPeriod`).
-/

public section

namespace Papers.arxiv_2101_11286

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Base Case ($m = 1$): Orthogonal Hyperplane and Slab Decomposition -/

section BaseCase

variable {n : ℕ}

/-- The orthogonal hyperplane $H_v = \{x \in \mathbb{R}^n \mid x^\top v = 0\}$ to a vector
`v : EuclideanSpace ℝ (Fin n)`. -/
def orthogonalHyperplane (v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x, v⟫ = 0}

theorem orthogonalHyperplane_def (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalHyperplane v = {x : EuclideanSpace ℝ (Fin n) | ⟪x, v⟫ = 0} := by
  rfl

@[simp, grind =]
theorem mem_orthogonalHyperplane_iff (v x : EuclideanSpace ℝ (Fin n)) :
    x ∈ orthogonalHyperplane v ↔ ⟪x, v⟫ = 0 := by
  rfl

/-- Normalized coordinate projection `x ↦ ⟪x, v⟫ / ‖v‖ ^ 2` along `v` (orthogonal to
`orthogonalHyperplane v`). -/
noncomputable def slabCoord (v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, v⟫ / ‖v‖ ^ 2

theorem slabCoord_def (v x : EuclideanSpace ℝ (Fin n)) :
    slabCoord v x = ⟪x, v⟫ / ‖v‖ ^ 2 := by
  rfl

/-- The kernel of `slabCoord v` is the orthogonal hyperplane `orthogonalHyperplane v` whenever
`v ≠ 0`. -/
theorem slabCoord_eq_zero_iff {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    slabCoord v x = 0 ↔ x ∈ orthogonalHyperplane v := by
  have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [slabCoord_def, div_eq_zero_iff, mem_orthogonalHyperplane_iff]
  exact ⟨fun h ↦ h.resolve_right hnorm, Or.inl⟩

/-- Translating `x` by `c • v` shifts `slabCoord v x` by `c` whenever `v ≠ 0`. -/
theorem slabCoord_add_smul {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    slabCoord v (x + c • v) = slabCoord v x + c := by
  have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [slabCoord_def, slabCoord_def, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, add_div, mul_div_cancel_right₀ c hnorm]

/-- The $k$-th slab parallel to `orthogonalHyperplane v`:
`periodicSlab v k = {x | (k : ℝ) ≤ slabCoord v x ∧ slabCoord v x < (k : ℝ) + 1}`. -/
def periodicSlab (v : EuclideanSpace ℝ (Fin n)) (k : ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (k : ℝ) ≤ slabCoord v x ∧ slabCoord v x < (k : ℝ) + 1}

theorem periodicSlab_def (v : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    periodicSlab v k =
      {x : EuclideanSpace ℝ (Fin n) | (k : ℝ) ≤ slabCoord v x ∧ slabCoord v x < (k : ℝ) + 1} := by
  rfl

private theorem measurableSet_periodicSlab (v : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    MeasurableSet (periodicSlab v k) := by
  have hcont : Continuous (slabCoord v) := by
    rw [show slabCoord v = fun x ↦ ⟪x, v⟫ / ‖v‖ ^ 2 from funext (slabCoord_def v)]
    fun_prop
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isOpen_lt hcont continuous_const).measurableSet

private theorem pairwise_disjoint_periodicSlab (v : EuclideanSpace ℝ (Fin n)) :
    Pairwise (Disjoint on periodicSlab v) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hfloor₁ : Int.floor (slabCoord v x) = k₁ :=
    Int.floor_eq_iff.mpr ⟨hx₁.1, hx₁.2⟩
  have hfloor₂ : Int.floor (slabCoord v x) = k₂ :=
    Int.floor_eq_iff.mpr ⟨hx₂.1, hx₂.2⟩
  exact hne (hfloor₁.symm.trans hfloor₂)

private theorem iUnion_periodicSlab (v : EuclideanSpace ℝ (Fin n)) :
    (⋃ k : ℤ, periodicSlab v k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨Int.floor (slabCoord v x),
    Int.floor_le (slabCoord v x), Int.lt_floor_add_one (slabCoord v x)⟩

private theorem mem_periodicSlab_add_zsmul_iff {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    x + (k : ℝ) • v ∈ periodicSlab v k ↔ x ∈ periodicSlab v 0 := by
  simp only [periodicSlab_def, Set.mem_ofPred_eq, slabCoord_add_smul hv, Int.cast_zero, zero_add]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Translating an almost-everywhere equality `∀ᵐ x ∂volume, P x` by any vector `w` preserves
almost-everywhere validity under Lebesgue measure. -/
private theorem ae_add_right_of_ae {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P x)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P (x + w) :=
  (measurePreserving_add_right volume w).quasiMeasurePreserving.ae hP

/-- An almost-everywhere periodic function `∀ᵐ x ∂volume, f (x + v) = f x` satisfies
`∀ᵐ x ∂volume, f (x + (k : ℝ) • v) = f x` for every integer `k : ℤ`. -/
private theorem ae_periodic_int_smul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)}
    (hper : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (x + v) = f x) :
    ∀ k : ℤ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      f (x + (k : ℝ) • v) = f x := by
  have hnat : ∀ m : ℕ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      f (x + (m : ℝ) • v) = f x := by
    intro m
    induction m with
    | zero =>
      filter_upwards with x
      simp
    | succ m ih =>
      have hshift := ae_add_right_of_ae ih v
      filter_upwards [hper, hshift] with x hx₁ hx₂
      have hadd : x + ((m + 1 : ℕ) : ℝ) • v = (x + v) + (m : ℝ) • v := by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [hadd, hx₂, hx₁]
  intro k
  cases k with
  | ofNat m =>
    simpa using hnat m
  | negSucc m =>
    have hm := ae_add_right_of_ae (hnat (m + 1)) (-(((m + 1 : ℕ) : ℝ) • v))
    filter_upwards [hm] with x hx
    have hcast : ((Int.negSucc m : ℤ) : ℝ) • v = -(((m + 1 : ℕ) : ℝ) • v) := by
      rw [Int.cast_negSucc, neg_smul]
    rw [hcast]
    have hcancel : (x + -(((m + 1 : ℕ) : ℝ) • v)) + ((m + 1 : ℕ) : ℝ) • v = x :=
      neg_add_cancel_right x (((m + 1 : ℕ) : ℝ) • v)
    rw [hcancel] at hx
    exact hx.symm

/-- On each slab `periodicSlab v k`, the Lebesgue integral of any almost-everywhere `v`-periodic
nonnegative function agrees with its Lebesgue integral on `periodicSlab v 0`. -/
private theorem setLIntegral_periodicSlab_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hper : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (x + v) = f x) (k : ℤ) :
    (∫⁻ x in periodicSlab v k, ENNReal.ofReal |f x| ∂volume) =
      ∫⁻ x in periodicSlab v 0, ENNReal.ofReal |f x| ∂volume := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  rw [← lintegral_indicator (measurableSet_periodicSlab v k),
    ← lintegral_indicator (measurableSet_periodicSlab v 0),
    ← lintegral_add_right_eq_self ((periodicSlab v k).indicator g) ((k : ℝ) • v)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_periodic_int_smul hper k] with x hx
  by_cases hx0 : x ∈ periodicSlab v 0
  · have hxk : x + (k : ℝ) • v ∈ periodicSlab v k :=
      (mem_periodicSlab_add_zsmul_iff hv x k).mpr hx0
    simp only [Set.indicator_of_mem hx0, Set.indicator_of_mem hxk, g, hx]
  · have hxk : x + (k : ℝ) • v ∉ periodicSlab v k := fun h ↦
      hx0 ((mem_periodicSlab_add_zsmul_iff hv x k).mp h)
    simp only [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hxk]

/-- Base case of Lemma 2.2: for any function `f : EuclideanSpace ℝ (Fin n) → ℝ`
that is almost everywhere invariant under translation by a nonzero vector `v ≠ 0`
(`∀ᵐ x ∂volume, f (x + v) = f x`), the Lebesgue integral `∫⁻ x, ENNReal.ofReal |f x| ∂volume` is
either `⊤` (`∞`) or `0`. -/
theorem lintegral_eq_top_or_eq_zero_of_ae_periodic {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hper : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (x + v) = f x) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂volume = ⊤) ∨
      (∫⁻ x, ENNReal.ofReal |f x| ∂volume = 0) := by
  have hdecomp :
      (∫⁻ x, ENNReal.ofReal |f x| ∂volume) =
        ∑' _ : ℤ, ∫⁻ x in periodicSlab v 0, ENNReal.ofReal |f x| ∂volume := by
    rw [← setLIntegral_univ, ← iUnion_periodicSlab v,
      lintegral_iUnion (measurableSet_periodicSlab v) (pairwise_disjoint_periodicSlab v)]
    exact tsum_congr fun k ↦ setLIntegral_periodicSlab_eq hv hper k
  set c : ℝ≥0∞ := ∫⁻ x in periodicSlab v 0, ENNReal.ofReal |f x| ∂volume
  by_cases hc : c = 0
  · refine Or.inr ?_
    rw [hdecomp, hc, tsum_zero]
  · refine Or.inl ?_
    rw [hdecomp]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hc

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is integrable and almost everywhere periodic with a
nonzero period `v ≠ 0`, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_integrable_of_ae_periodic {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hper : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), f (x + v) = f x)
    (hf : Integrable f volume) :
    f =ᵐ[volume] 0 := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable.norm
  have hlt_top : (∫⁻ x, ENNReal.ofReal |f x| ∂volume) < ⊤ := by
    have heq : (fun x ↦ ENNReal.ofReal |f x|) = fun x ↦ ‖f x‖ₑ := by
      funext x
      rw [Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact hf.2
  have hzero : (∫⁻ x, ENNReal.ofReal |f x| ∂volume) = 0 :=
    (lintegral_eq_top_or_eq_zero_of_ae_periodic hv hper).resolve_left hlt_top.ne
  have hae := (lintegral_eq_zero_iff' hmeas).mp hzero
  filter_upwards [hae] with x hx
  have hle : |f x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact abs_nonpos_iff.mp hle

end BaseCase

/-! ### Inductive Step ($m \to m + 1$) & Lemma 2.2 -/

section InductiveStep

variable {n : ℕ}

/-- If `g : EuclideanSpace ℝ (Fin n) → ℝ` is periodic with period `v`, then for any shift vector `w`
the difference `x ↦ g (x + w) - g x` is also periodic with period `v`. -/
theorem periodic_shift_sub {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hg : Function.Periodic g v)
    (w : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (fun x ↦ g (x + w) - g x) v := fun x ↦ by
  dsimp
  rw [show x + v + w = (x + w) + v by abel, hg (x + w), hg x]

/-- Translating an integrable function `f : EuclideanSpace ℝ (Fin n) → ℝ` by `w` preserves
integrability under Lebesgue measure. -/
private theorem integrable_add_right {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f volume) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ f (x + w)) volume :=
  (measurePreserving_add_right volume w).integrable_comp_of_integrable hf

/-- Inductive core of Lemma 2.2: if `f` is a finite sum of `m` periodic
functions `f_i` with nonzero invariant vectors `v_i ≠ 0` and `f` is integrable on `ℝ^n`, then
`f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_integrable_sum_periodic :
    ∀ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i)) →
      Integrable (fun x ↦ ∑ i : Fin m, f i x) volume →
      (fun x ↦ ∑ i : Fin m, f i x) =ᵐ[volume] 0
  | 0, f, _, _, _ => by
    filter_upwards with x
    simp
  | m + 1, f, v, hper, hint => by
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i : Fin (m + 1), f i x
    let vm : EuclideanSpace ℝ (Fin n) := v (Fin.last m)
    have hvm_ne : vm ≠ 0 := (hper (Fin.last m)).1
    have hvm_per : Function.Periodic (f (Fin.last m)) vm := (hper (Fin.last m)).2
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F (x + vm) - F x
    have hg_int : Integrable g volume := (integrable_add_right hint vm).sub hint
    let d : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i x ↦ f i.castSucc (x + vm) - f i.castSucc x
    have hg_decomp (x : EuclideanSpace ℝ (Fin n)) : g x = ∑ i : Fin m, d i x := by
      dsimp [g, F, d]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hvm_per x]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    have hd_per (i : Fin m) :
        v i.castSucc ≠ 0 ∧ Function.Periodic (d i) (v i.castSucc) :=
      ⟨(hper i.castSucc).1, periodic_shift_sub (hper i.castSucc).2 vm⟩
    have hd_int : Integrable (fun x ↦ ∑ i : Fin m, d i x) volume := by
      convert hg_int using 1
      funext x
      exact (hg_decomp x).symm
    have hg_zero : (fun x ↦ ∑ i : Fin m, d i x) =ᵐ[volume] 0 :=
      ae_eq_zero_of_integrable_sum_periodic m d (fun i ↦ v i.castSucc) hd_per hd_int
    have hF_ae_per :
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), F (x + vm) = F x := by
      filter_upwards [hg_zero] with x hx
      have hgx : g x = 0 := by
        rw [hg_decomp x]
        exact hx
      exact sub_eq_zero.mp hgx
    exact ae_eq_zero_of_integrable_of_ae_periodic hvm_ne hF_ae_per hint

/-- Lemma 2.2 (integrability dichotomy): for any finite family of periodic
functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` with nonzero invariant vectors `v i ≠ 0`,
their sum `x ↦ ∑ i, f i x` is either non-integrable or almost everywhere zero. -/
theorem not_integrable_or_ae_eq_zero_of_sum_periodic {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hper : ∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i)) :
    ¬ Integrable (fun x ↦ ∑ i : Fin m, f i x) volume ∨
      ((fun x ↦ ∑ i : Fin m, f i x) =ᵐ[volume] 0) := by
  by_cases hint : Integrable (fun x ↦ ∑ i : Fin m, f i x) volume
  · exact Or.inr (ae_eq_zero_of_integrable_sum_periodic m f v hper hint)
  · exact Or.inl hint

/-- Lemma 2.2 (Lebesgue integral form): for any finite family of periodic
functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` with nonzero invariant vectors `v i ≠ 0` whose
sum `F x = ∑ i, f i x` is almost everywhere measurable, either `∫⁻ x, ENNReal.ofReal |F x| = ⊤` or
`F =ᵐ[volume] 0`. -/
theorem lintegral_sum_periodic_eq_top_or_ae_eq_zero {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hper : ∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i))
    (hmeas : AEMeasurable (fun x ↦ ∑ i : Fin m, f i x) volume) :
    (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = ⊤) ∨
      ((fun x ↦ ∑ i : Fin m, f i x) =ᵐ[volume] 0) := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume) = ⊤
  · exact Or.inl htop
  · refine Or.inr
      (ae_eq_zero_of_integrable_sum_periodic m f v hper ⟨hmeas.aestronglyMeasurable, ?_⟩)
    have heq : (fun x ↦ ‖∑ i : Fin m, f i x‖ₑ) =
        fun x ↦ ENNReal.ofReal |∑ i : Fin m, f i x| := by
      funext x
      exact Real.eNorm_eq_ofReal_abs (∑ i : Fin m, f i x)
    rw [HasFiniteIntegral, heq]
    exact lt_top_iff_ne_top.mpr htop

/-- Lemma 2.2 (Lebesgue integral zero/infinity dichotomy): for any finite family
of periodic functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` with nonzero invariant vectors
`v i ≠ 0` whose sum `F x = ∑ i, f i x` is almost everywhere measurable, either
`∫⁻ x, ENNReal.ofReal |F x| = ⊤` or `∫⁻ x, ENNReal.ofReal |F x| = 0`. -/
theorem lintegral_sum_periodic_eq_top_or_eq_zero {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hper : ∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i))
    (hmeas : AEMeasurable (fun x ↦ ∑ i : Fin m, f i x) volume) :
    (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = ⊤) ∨
      (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = 0) := by
  rcases lintegral_sum_periodic_eq_top_or_ae_eq_zero f v hper hmeas with htop | hae
  · exact Or.inl htop
  · refine Or.inr ?_
    have hae' : (fun x ↦ ENNReal.ofReal |∑ i : Fin m, f i x|) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      change ENNReal.ofReal |∑ i : Fin m, f i x| = 0
      rw [hx, Pi.zero_apply, abs_zero, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hae']
    simp

/-- If a continuous function `F : EuclideanSpace ℝ (Fin n) → ℝ` is almost everywhere zero with
respect to Lebesgue measure, then `F` is identically zero everywhere (`∀ x, F x = 0`). -/
theorem eq_zero_of_continuous_of_ae_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous F) (hae : F =ᵐ[volume] 0) :
    ∀ x : EuclideanSpace ℝ (Fin n), F x = 0 := by
  have heq : F = 0 := Measure.eq_of_ae_eq hae hcont continuous_zero
  exact fun x ↦ congrFun heq x

/-- Lemma 2.2 (continuous pointwise form): if
`f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` is a finite family of periodic functions with nonzero
invariant vectors `v i ≠ 0` and their sum `x ↦ ∑ i, f i x` is continuous, then either
`∫⁻ x, ENNReal.ofReal |∑ i, f i x| ∂volume = ⊤` or `∑ i, f i x = 0` for all `x ∈ ℝ^n`. -/
theorem lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hper : ∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i))
    (hcont : Continuous (fun x ↦ ∑ i : Fin m, f i x)) :
    (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = ⊤) ∨
      (∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m, f i x = 0) := by
  rcases lintegral_sum_periodic_eq_top_or_ae_eq_zero f v hper hcont.aemeasurable with htop | hae
  · exact Or.inl htop
  · exact Or.inr (eq_zero_of_continuous_of_ae_eq_zero hcont hae)

/-- If a continuous function `F` can be written as a finite sum of periodic functions with nonzero
invariant vectors and `F` is integrable on `ℝ^n`, then `F x = 0` for all `x ∈ ℝ^n`. -/
theorem eq_zero_of_integrable_of_continuous_sum_periodic {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hper : ∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i))
    (hcont : Continuous (fun x ↦ ∑ i : Fin m, f i x))
    (hint : Integrable (fun x ↦ ∑ i : Fin m, f i x) volume) :
    ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m, f i x = 0 :=
  eq_zero_of_continuous_of_ae_eq_zero hcont
    (ae_eq_zero_of_integrable_sum_periodic m f v hper hint)

/-- For `n ≥ 2`, every $(n - 2)$-HH model `f` on `EuclideanSpace ℝ (Fin n)` satisfies the
dichotomy `∫⁻ x, ENNReal.ofReal |f x| ∂volume = ⊤` or `∀ x, f x = 0`. -/
theorem IsOrderHH.lintegral_eq_top_or_eq_zero_sub_two (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH (n - 2) f) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂volume = ⊤) ∨
      (∀ x : EuclideanSpace ℝ (Fin n), f x = 0) := by
  obtain ⟨m, h, v, hper, hfeq⟩ := hf.exists_sum_periodic_sub_two hn
  have hfeq' : f = fun x ↦ ∑ j : Fin m, h j x := funext hfeq
  have hcont : Continuous (fun x ↦ ∑ j : Fin m, h j x) := hfeq' ▸ hf.isCPWL.continuous
  rcases lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous h v hper hcont with htop | hzero
  · refine Or.inl ?_
    simpa only [hfeq] using htop
  · exact Or.inr fun x ↦ (hfeq x).trans (hzero x)

/-- For `n ≥ 2`, every integrable $(n - 2)$-HH model `f` on `EuclideanSpace ℝ (Fin n)` is
identically zero everywhere (`∀ x, f x = 0`). -/
theorem IsOrderHH.eq_zero_of_integrable_sub_two (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH (n - 2) f)
    (hint : Integrable f volume) :
    ∀ x : EuclideanSpace ℝ (Fin n), f x = 0 := by
  obtain ⟨m, h, v, hper, hfeq⟩ := hf.exists_sum_periodic_sub_two hn
  have hfeq' : f = fun x ↦ ∑ j : Fin m, h j x := funext hfeq
  have hzero := eq_zero_of_integrable_of_continuous_sum_periodic h v hper
    (hfeq' ▸ hf.isCPWL.continuous) (hfeq' ▸ hint)
  exact fun x ↦ (hfeq x).trans (hzero x)

/-- Lemma 2.2 (integrability dichotomy via `IsPeriodicWithNonzeroPeriod`):
for any finite family of periodic functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` satisfying
Definition 2.1 (`IsPeriodicWithNonzeroPeriod (f i)`), their sum `x ↦ ∑ i, f i x` is either
non-integrable or almost everywhere zero. -/
theorem not_integrable_or_ae_eq_zero_of_forall_isPeriodicWithNonzeroPeriod {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i : Fin m, IsPeriodicWithNonzeroPeriod (f i)) :
    ¬ Integrable (fun x ↦ ∑ i : Fin m, f i x) volume ∨
      ((fun x ↦ ∑ i : Fin m, f i x) =ᵐ[volume] 0) := by
  have hf' : ∀ i : Fin m, ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Function.Periodic (f i) v :=
    fun i ↦ (isPeriodicWithNonzeroPeriod_def (f i)) ▸ hf i
  choose v hv using hf'
  exact not_integrable_or_ae_eq_zero_of_sum_periodic f v hv

/-- Lemma 2.2 (Lebesgue integral form via `IsPeriodicWithNonzeroPeriod`):
for any finite family of periodic functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` satisfying
Definition 2.1 whose sum is almost everywhere measurable, either
`∫⁻ x, ENNReal.ofReal |∑ i, f i x| ∂volume = ⊤` or `(fun x ↦ ∑ i, f i x) =ᵐ[volume] 0`. -/
theorem lintegral_sum_eq_top_or_ae_eq_zero_of_forall_isPeriodicWithNonzeroPeriod {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i : Fin m, IsPeriodicWithNonzeroPeriod (f i))
    (hmeas : AEMeasurable (fun x ↦ ∑ i : Fin m, f i x) volume) :
    (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = ⊤) ∨
      ((fun x ↦ ∑ i : Fin m, f i x) =ᵐ[volume] 0) := by
  have hf' : ∀ i : Fin m, ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Function.Periodic (f i) v :=
    fun i ↦ (isPeriodicWithNonzeroPeriod_def (f i)) ▸ hf i
  choose v hv using hf'
  exact lintegral_sum_periodic_eq_top_or_ae_eq_zero f v hv hmeas

/-- Lemma 2.2 (continuous pointwise form via `IsPeriodicWithNonzeroPeriod`):
for any finite family of periodic functions `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ` satisfying
Definition 2.1 whose sum is continuous, either `∫⁻ x, ENNReal.ofReal |∑ i, f i x| ∂volume = ⊤`
or `∀ x, ∑ i, f i x = 0`. -/
theorem lintegral_sum_eq_top_or_eq_zero_of_continuous_of_forall_isPeriodicWithNonzeroPeriod {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i : Fin m, IsPeriodicWithNonzeroPeriod (f i))
    (hcont : Continuous (fun x ↦ ∑ i : Fin m, f i x)) :
    (∫⁻ x, ENNReal.ofReal |∑ i : Fin m, f i x| ∂volume = ⊤) ∨
      (∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m, f i x = 0) := by
  have hf' : ∀ i : Fin m, ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Function.Periodic (f i) v :=
    fun i ↦ (isPeriodicWithNonzeroPeriod_def (f i)) ▸ hf i
  choose v hv using hf'
  exact lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous f v hv hcont

/-- Concrete non-vacuity witness on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): the two coordinate
functions `x ↦ |x₀|` (periodic along `e₁`) and `x ↦ |x₁|` (periodic along `e₀`) satisfy
Definition 2.1 with linearly independent nonzero periods, have a continuous non-zero sum, and
realize the `∫⁻ |f| = ⊤` branch of Lemma 2.2. -/
theorem exists_periodic_sum_lintegral_eq_top_R2 :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i : Fin 2, IsPeriodicWithNonzeroPeriod (f i)) ∧
      Continuous (fun x ↦ ∑ i : Fin 2, f i x) ∧
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |∑ i : Fin 2, f i x| ∂volume) = ⊤ := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x.ofLp i|
  have hper : ∀ i : Fin 2, IsPeriodicWithNonzeroPeriod (f i) := by
    intro i
    rw [isPeriodicWithNonzeroPeriod_def]
    let j : Fin 2 := ⟨1 - i.1, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
    refine ⟨EuclideanSpace.single j (1 : ℝ), ?_, fun x ↦ ?_⟩
    · intro h0
      have hc : (EuclideanSpace.single j (1 : ℝ)).ofLp j = 0 := by rw [h0]; rfl
      simp at hc
    · simp [f, hij]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, f i x) := by
    have hsum : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, f i x) =
        fun x ↦ |(EuclideanSpace.proj (0 : Fin 2) x : ℝ)| +
          |(EuclideanSpace.proj (1 : Fin 2) x : ℝ)| := by
      funext x
      simp [f, Fin.sum_univ_two]
    rw [hsum]
    fun_prop
  refine ⟨f, hper, hcont, ?_⟩
  rcases lintegral_sum_eq_top_or_eq_zero_of_continuous_of_forall_isPeriodicWithNonzeroPeriod
      f hper hcont with htop | hzero
  · exact htop
  · exfalso
    have hval := hzero (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simp [f, Fin.sum_univ_two] at hval

end InductiveStep

section Counterexamples

variable {n : ℕ}

/-- Base case of Lemma 2.2 via `IsPeriodicWithNonzeroPeriod`: for a single periodic function
`f : EuclideanSpace ℝ (Fin n) → ℝ` with a nonzero period, the Lebesgue integral
`∫⁻ x, ENNReal.ofReal |f x| ∂volume` is either `⊤` or `0` without any measurability hypothesis. -/
theorem lintegral_eq_top_or_eq_zero_of_isPeriodicWithNonzeroPeriod
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsPeriodicWithNonzeroPeriod f) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂volume = ⊤) ∨
      (∫⁻ x, ENNReal.ofReal |f x| ∂volume = 0) := by
  obtain ⟨v, hv, hper⟩ := (isPeriodicWithNonzeroPeriod_def f) ▸ hf
  exact lintegral_eq_top_or_eq_zero_of_ae_periodic hv (Filter.Eventually.of_forall hper)

/-- For `1 ≤ n`, the indicator of `{x : EuclideanSpace ℝ (Fin n) | ∃ k : ℤ, x.ofLp 0 = k}` is
periodic along `e₀`, Lebesgue integrable with zero integral, and nonzero at `0`. -/
private noncomputable def intSliceIndicator (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  by classical exact if ∃ k : ℤ, x.ofLp ⟨0, hn⟩ = (k : ℝ) then 1 else 0

private theorem isPeriodicWithNonzeroPeriod_intSliceIndicator (hn : 1 ≤ n) :
    IsPeriodicWithNonzeroPeriod (intSliceIndicator hn) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  rw [isPeriodicWithNonzeroPeriod_def]
  refine ⟨e₀, ?_, fun x ↦ ?_⟩
  · intro h0
    have hc : e₀.ofLp i₀ = 0 := by rw [h0]; rfl
    simp [e₀] at hc
  · classical
    simp only [intSliceIndicator, PiLp.add_apply]
    have hx : x.ofLp i₀ + e₀.ofLp i₀ = x.ofLp i₀ + 1 := by simp [e₀]
    have hiff : (∃ k : ℤ, x.ofLp i₀ + e₀.ofLp i₀ = (k : ℝ)) ↔
        ∃ k : ℤ, x.ofLp i₀ = (k : ℝ) := by
      rw [hx]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k - 1, by push_cast; linarith⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by push_cast; linarith⟩
    exact if_congr hiff rfl rfl

private theorem intSliceIndicator_ae_eq_zero (hn : 1 ≤ n) :
    intSliceIndicator hn =ᵐ[volume] 0 := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hnull_slice (k : ℤ) :
      volume {x : EuclideanSpace ℝ (Fin n) | x.ofLp i₀ = (k : ℝ)} = 0 := by
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
      AffineSubspace.mk' ((k : ℝ) • e₀) (LinearMap.ker L)
    have hS_eq : (S : Set (EuclideanSpace ℝ (Fin n))) =
        {x : EuclideanSpace ℝ (Fin n) | x.ofLp i₀ = (k : ℝ)} := by
      ext x
      simp only [S, AffineSubspace.mem_mk', SetLike.mem_coe, LinearMap.mem_ker, L,
        vsub_eq_sub, Set.mem_ofPred_eq]
      change (x - (k : ℝ) • e₀).ofLp i₀ = 0 ↔ x.ofLp i₀ = (k : ℝ)
      simp [e₀, sub_eq_zero]
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : ((k : ℝ) + 1) • e₀ ∈ (S : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [htop]
        exact Set.mem_univ _
      rw [hS_eq, Set.mem_ofPred_eq] at hmem
      simp [e₀] at hmem
    rw [← hS_eq]
    exact Measure.addHaar_affineSubspace volume S hS_ne
  have hnull : volume {x : EuclideanSpace ℝ (Fin n) | ∃ k : ℤ, x.ofLp i₀ = (k : ℝ)} = 0 := by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∃ k : ℤ, x.ofLp i₀ = (k : ℝ)} =
        ⋃ k : ℤ, {x : EuclideanSpace ℝ (Fin n) | x.ofLp i₀ = (k : ℝ)} by ext; simp]
    exact measure_iUnion_null hnull_slice
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, intSliceIndicator] at hx ⊢
  by_contra hne
  exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

/-- Counterexample showing why continuity is necessary for the pointwise conclusion `f ≡ 0` of
Lemma 2.2 (`main.tex:123-128`): for every `n ≥ 1`, there exists a periodic function on `ℝ^n` with
a nonzero period that is Lebesgue integrable (with extended-real integral `0`), yet nonzero at
`0`. -/
theorem exists_isPeriodicWithNonzeroPeriod_integrable_ne_zero (hn : 1 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsPeriodicWithNonzeroPeriod f ∧
      Integrable f volume ∧
      (∫⁻ x, ENNReal.ofReal |f x| ∂volume) = 0 ∧
      f 0 ≠ 0 := by
  refine ⟨intSliceIndicator hn, isPeriodicWithNonzeroPeriod_intSliceIndicator hn, ?_, ?_, ?_⟩
  · exact (integrable_zero _ _ _).congr (intSliceIndicator_ae_eq_zero hn).symm
  · have hae : (fun x ↦ ENNReal.ofReal |intSliceIndicator hn x|) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [intSliceIndicator_ae_eq_zero hn] with x hx
      simp [hx]
    rw [lintegral_congr_ae hae, lintegral_zero]
  · classical
    have hex : ∃ k : ℤ, (0 : ℝ) = (k : ℝ) := ⟨0, by simp⟩
    simp [intSliceIndicator, hex]

/-- Direct refutation of the literal universal pointwise statement of Lemma 2.2 (`main.tex:123-128`)
without continuity or almost-everywhere qualification, valid in every dimension `n ≥ 1`. -/
theorem not_forall_integrable_sum_periodic_eq_zero (hn : 1 ≤ n) :
    ¬ ∀ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
        (v : Fin m → EuclideanSpace ℝ (Fin n)),
        (∀ i : Fin m, v i ≠ 0 ∧ Function.Periodic (f i) (v i)) →
        Integrable (fun x ↦ ∑ i : Fin m, f i x) volume →
        ∀ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin m, f i x = 0 := by
  intro hall
  obtain ⟨f, hper, hint, _, hf0⟩ := exists_isPeriodicWithNonzeroPeriod_integrable_ne_zero hn
  obtain ⟨v, hv, hfper⟩ := (isPeriodicWithNonzeroPeriod_def f) ▸ hper
  have hsum_int : Integrable (fun x ↦ ∑ _ : Fin 1, f x) volume := by simpa using hint
  have h0 := hall 1 (fun _ ↦ f) (fun _ ↦ v) (fun _ ↦ ⟨hv, hfper⟩) hsum_int 0
  have h0' : f 0 = 0 := by simpa using h0
  exact hf0 h0'

private theorem continuum_le_card_of_isCompact_volume_pos (K : Set ℝ) (hK : IsCompact K)
    (hpos : 0 < volume K) :
    Cardinal.continuum ≤ Cardinal.mk K := by
  have hne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hK_Icc : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hball : |x| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
    exact abs_le.mp hball
  have hK_lt : volume K < ⊤ := hK.measure_lt_top
  set c : ℝ := (volume K).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hK_lt.ne
  let φ : ℝ → ℝ := fun t ↦ (volume (K ∩ Set.Iic t)).toReal
  have hφ_mono : Monotone φ := fun t₁ t₂ ht ↦
    ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_lt).ne
      (measure_mono (Set.inter_subset_inter_right K (Set.Iic_subset_Iic.mpr ht)))
  have hφ_lip : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → φ t₂ - φ t₁ ≤ t₂ - t₁ := fun t₁ t₂ ht ↦ by
    have hsub : K ∩ Set.Iic t₂ ⊆ (K ∩ Set.Iic t₁) ∪ Set.Ioc t₁ t₂ := fun x ⟨hxK, hx2⟩ ↦ by
      rcases le_or_gt x t₁ with hx1 | hx1
      · exact Or.inl ⟨hxK, hx1⟩
      · exact Or.inr ⟨hx1, hx2⟩
    have hle : volume (K ∩ Set.Iic t₂) ≤ volume (K ∩ Set.Iic t₁) + volume (Set.Ioc t₁ t₂) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin1 : volume (K ∩ Set.Iic t₁) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hK_lt).ne
    have hfin2 : volume (Set.Ioc t₁ t₂) ≠ ⊤ := by simp
    have hle' : φ t₂ ≤ φ t₁ + (volume (Set.Ioc t₁ t₂)).toReal := by
      calc
        φ t₂ ≤ (volume (K ∩ Set.Iic t₁) + volume (Set.Ioc t₁ t₂)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hle
        _ = φ t₁ + (volume (Set.Ioc t₁ t₂)).toReal := ENNReal.toReal_add hfin1 hfin2
    have hvol : (volume (Set.Ioc t₁ t₂)).toReal = t₂ - t₁ := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
    linarith
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rw [Real.dist_eq] at hs ⊢
    rcases le_total s t with hst | hts
    · have h1 : φ t - φ s ≤ t - s := hφ_lip s t hst
      have h2 : 0 ≤ φ t - φ s := sub_nonneg.mpr (hφ_mono hst)
      rw [abs_sub_comm, abs_of_nonneg h2]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hs
      linarith
    · have h1 : φ s - φ t ≤ s - t := hφ_lip t s hts
      have h2 : 0 ≤ φ s - φ t := sub_nonneg.mpr (hφ_mono hts)
      rw [abs_of_nonneg h2]
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hs
      linarith
  have hφ_left : φ (-R - 1) = 0 := by
    have hempty : K ∩ Set.Iic (-R - 1) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxK
      have := (hK_Icc hxK).1
      linarith
    simp [φ, hempty]
  have hφ_right : φ R = c := by
    have heq : K ∩ Set.Iic R = K := Set.inter_eq_left.mpr fun x hx ↦ (hK_Icc hx).2
    simp [φ, heq, c]
  let g : ℝ → ℝ := fun y ↦ sInf {t : ℝ | y ≤ φ t}
  have hg_mem_K : ∀ y ∈ Set.Ioo 0 c, g y ∈ K := by
    intro y ⟨hy0, hyc⟩
    let S : Set ℝ := {t : ℝ | y ≤ φ t}
    have hS_ne : S.Nonempty := ⟨R, by simpa [S, hφ_right] using hyc.le⟩
    have hS_bdd : BddBelow S := ⟨-R - 1, fun t ht ↦ by
      by_contra hlt
      have hlt' : t < -R - 1 := lt_of_not_ge hlt
      have : φ t ≤ φ (-R - 1) := hφ_mono hlt'.le
      rw [hφ_left] at this
      have : y ≤ 0 := ht.trans this
      linarith⟩
    have hS_closed : IsClosed S := isClosed_le continuous_const hφ_cont
    have hg_in_S : g y ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    by_contra hg_not_K
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl (g y) hg_not_K
    have hhalf_pos : 0 < δ / 2 := by positivity
    have hIic_eq : K ∩ Set.Iic (g y - δ / 2) = K ∩ Set.Iic (g y) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · exact fun ⟨hxK, hx⟩ ↦ ⟨hxK, by linarith⟩
      · rintro ⟨hxK, hx⟩
        refine ⟨hxK, ?_⟩
        by_contra hgt
        have hgt' : g y - δ / 2 < x := lt_of_not_ge hgt
        have hx_ball : x ∈ Metric.ball (g y) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith
        exact hball hx_ball hxK
    have hφ_eq : φ (g y - δ / 2) = φ (g y) := by simp [φ, hIic_eq]
    have hmem' : g y - δ / 2 ∈ S := by
      change y ≤ φ (g y - δ / 2)
      rw [hφ_eq]
      exact hg_in_S
    have hle : g y ≤ g y - δ / 2 := csInf_le hS_bdd hmem'
    linarith
  have hg_val : ∀ y ∈ Set.Ioo 0 c, φ (g y) = y := by
    intro y ⟨hy0, hyc⟩
    let S : Set ℝ := {t : ℝ | y ≤ φ t}
    have hS_ne : S.Nonempty := ⟨R, by simpa [S, hφ_right] using hyc.le⟩
    have hS_bdd : BddBelow S := ⟨-R - 1, fun t ht ↦ by
      by_contra hlt
      have hlt' : t < -R - 1 := lt_of_not_ge hlt
      have : φ t ≤ φ (-R - 1) := hφ_mono hlt'.le
      rw [hφ_left] at this
      linarith [ht.trans this]⟩
    have hge : y ≤ φ (g y) := (isClosed_le continuous_const hφ_cont).csInf_mem hS_ne hS_bdd
    refine le_antisymm ?_ hge
    by_contra hgt
    have hgt' : y < φ (g y) := lt_of_not_ge hgt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuous_iff.mp hφ_cont (g y) (φ (g y) - y) (by linarith)
    have hdist : dist (g y - δ / 2) (g y) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hclose := hball (a := g y - δ / 2) hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hmem' : g y - δ / 2 ∈ S := by
      change y ≤ φ (g y - δ / 2)
      linarith [hclose.1]
    have hle := csInf_le hS_bdd hmem'
    linarith
  have h_inj : Set.InjOn g (Set.Ioo 0 c) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    rw [← hg_val y₁ hy₁, ← hg_val y₂ hy₂, heq]
  calc
    Cardinal.continuum = Cardinal.mk (Set.Ioo 0 c) := (Cardinal.mk_Ioo_real hc_pos).symm
    _ ≤ Cardinal.mk K := Cardinal.mk_le_of_injective
      (f := fun y : Set.Ioo 0 c ↦ ⟨g y.1, hg_mem_K y.1 y.2⟩)
      fun y₁ y₂ h ↦ Subtype.ext (h_inj y₁.2 y₂.2 (congrArg Subtype.val h))

/-- Existence of a 1-dimensional Bernstein set `B : Set ℝ`: every measurable subset of `B` or `Bᶜ`
has Lebesgue measure zero. -/
theorem exists_bernstein_set_real :
    ∃ B : Set ℝ,
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ B → volume E = 0) ∧
      (∀ E : Set ℝ, MeasurableSet E → E ⊆ Bᶜ → volume E = 0) := by
  let 𝒦 : Type := {K : Set ℝ // IsCompact K ∧ 0 < volume K}
  have h𝒦_card : Cardinal.mk 𝒦 ≤ Cardinal.continuum := by
    obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis ℝ
    have h_inj : Function.Injective (fun K : 𝒦 ↦ {s : b | (s : Set ℝ) ⊆ K.1ᶜ}) := by
      intro K₁ K₂ h
      have hopen₁ : IsOpen K₁.1ᶜ := K₁.2.1.isClosed.isOpen_compl
      have hopen₂ : IsOpen K₂.1ᶜ := K₂.2.1.isClosed.isOpen_compl
      have hcov₁ : K₁.1ᶜ = ⋃ s ∈ {s : b | (s : Set ℝ) ⊆ K₁.1ᶜ}, (s : Set ℝ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        constructor
        · intro hx
          obtain ⟨s, hsb, hxs, hs_sub⟩ :=
            hb_basis.mem_nhds_iff.mp (hopen₁.mem_nhds hx)
          exact ⟨⟨s, hsb⟩, hs_sub, hxs⟩
        · rintro ⟨s, hs_sub, hxs⟩
          exact hs_sub hxs
      have hcov₂ : K₂.1ᶜ = ⋃ s ∈ {s : b | (s : Set ℝ) ⊆ K₂.1ᶜ}, (s : Set ℝ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        constructor
        · intro hx
          obtain ⟨s, hsb, hxs, hs_sub⟩ :=
            hb_basis.mem_nhds_iff.mp (hopen₂.mem_nhds hx)
          exact ⟨⟨s, hsb⟩, hs_sub, hxs⟩
        · rintro ⟨s, hs_sub, hxs⟩
          exact hs_sub hxs
      have h' : {s : b | (s : Set ℝ) ⊆ K₁.1ᶜ} = {s : b | (s : Set ℝ) ⊆ K₂.1ᶜ} := h
      have hcompl : K₁.1ᶜ = K₂.1ᶜ := by
        rw [hcov₁, hcov₂, h']
      exact Subtype.ext (compl_injective hcompl)
    have hb_ct : Countable b := hb_count.to_subtype
    calc
      Cardinal.mk 𝒦 ≤ Cardinal.mk (Set b) := Cardinal.mk_le_of_injective h_inj
      _ = 2 ^ Cardinal.mk b := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0)
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  let ι := ((Cardinal.mk 𝒦).ord).ToType
  have hι_card : Cardinal.mk ι = Cardinal.mk 𝒦 := by
    simp [ι]
  obtain ⟨e⟩ := Cardinal.eq.mp hι_card
  have hr_wf : WellFounded (· < · : ι → ι → Prop) := wellFounded_lt
  have hpick : ∀ (i : ι) (prev : ∀ j : ι, j < i → ℝ × ℝ),
      ∃ p : ℝ × ℝ, p.1 ∈ (e i).1 ∧ p.2 ∈ (e i).1 ∧ p.1 ≠ p.2 ∧
        (∀ j (hj : j < i), p.1 ≠ (prev j hj).1 ∧ p.1 ≠ (prev j hj).2 ∧
          p.2 ≠ (prev j hj).1 ∧ p.2 ≠ (prev j hj).2) := by
    intro i prev
    let S : Set ℝ :=
      ⋃ q : {j : ι // j < i}, {(prev q.1 q.2).1, (prev q.1 q.2).2}
    have hq_card : Cardinal.mk {j : ι // j < i} < Cardinal.continuum := by
      have hlt_ord : (Ordinal.typein (· < · : ι → ι → Prop) i) < (Cardinal.mk 𝒦).ord := by
        simpa [ι] using Ordinal.typein_lt_type (· < · : ι → ι → Prop) i
      have hlt : (Ordinal.typein (· < · : ι → ι → Prop) i).card < Cardinal.mk 𝒦 :=
        Cardinal.lt_ord.mp hlt_ord
      have heq_card : Cardinal.mk {j : ι // j < i} =
          (Ordinal.typein (· < · : ι → ι → Prop) i).card := by
        have h_inj : Function.Injective (fun q : ULift.{1} {j : ι // j < i} ↦
            (⟨Ordinal.typein (· < · : ι → ι → Prop) q.down.1,
              (Ordinal.typein_lt_typein _).mpr q.down.2⟩ :
              Set.Iio (Ordinal.typein (· < · : ι → ι → Prop) i))) :=
          fun _ _ h ↦ ULift.ext (Subtype.ext ((Ordinal.typein_inj _).mp (congrArg Subtype.val h)))
        have h_surj : Function.Surjective (fun q : ULift.{1} {j : ι // j < i} ↦
            (⟨Ordinal.typein (· < · : ι → ι → Prop) q.down.1,
              (Ordinal.typein_lt_typein _).mpr q.down.2⟩ :
              Set.Iio (Ordinal.typein (· < · : ι → ι → Prop) i))) := by
          rintro ⟨o, ho⟩
          obtain ⟨j, hj⟩ := Ordinal.typein_surj (· < · : ι → ι → Prop)
            (ho.trans (Ordinal.typein_lt_type _ i))
          have hji : j < i := (Ordinal.typein_lt_typein _).mp (hj.symm ▸ ho)
          exact ⟨⟨⟨j, hji⟩⟩, Subtype.ext hj⟩
        have hlift : Cardinal.lift.{1, 0} (Cardinal.mk {j : ι // j < i}) =
            Cardinal.lift.{1, 0} (Ordinal.typein (· < · : ι → ι → Prop) i).card := by
          have hcongr := Cardinal.mk_congr (Equiv.ofBijective _ ⟨h_inj, h_surj⟩)
          simpa only [Cardinal.mk_uLift, Ordinal.cardinalMk_Iio] using hcongr
        exact Cardinal.lift_inj.mp hlift
      exact (heq_card ▸ hlt).trans_le h𝒦_card
    have hS_card : Cardinal.mk S < Cardinal.continuum := by
      by_cases hne : Nonempty {j : ι // j < i}
      · have h_le : Cardinal.mk S ≤ Cardinal.mk {j : ι // j < i} * 2 := by
          refine (Cardinal.mk_iUnion_le _).trans ?_
          have h2 : ∀ q : {j : ι // j < i},
              Cardinal.mk ({(prev q.1 q.2).1, (prev q.1 q.2).2} : Set ℝ) ≤ 2 := fun q ↦ by
            calc
              Cardinal.mk ({(prev q.1 q.2).1, (prev q.1 q.2).2} : Set ℝ) ≤
                  Cardinal.mk ({(prev q.1 q.2).1} : Set ℝ) +
                    Cardinal.mk ({(prev q.1 q.2).2} : Set ℝ) :=
                Cardinal.mk_union_le _ _
              _ = 1 + 1 := by simp
              _ = 2 := by norm_num
          gcongr
          exact ciSup_le h2
        exact h_le.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hq_card
          ((Cardinal.natCast_lt_aleph0 (n := 2)).trans_le Cardinal.aleph0_le_continuum))
      · have hS_empty : S = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [S, Set.mem_iUnion] at hx
          obtain ⟨q, _⟩ := hx
          exact hne ⟨q⟩
        rw [hS_empty, Cardinal.mk_eq_zero]
        exact Cardinal.continuum_pos
    have hK_card : Cardinal.continuum ≤ Cardinal.mk (e i).1 :=
      continuum_le_card_of_isCompact_volume_pos (e i).1 (e i).2.1 (e i).2.2
    let D : Set ℝ := (e i).1 \ S
    have hD_gt_one : 1 < Cardinal.mk D := by
      by_contra hle1
      have hle1' : Cardinal.mk D ≤ 1 := le_of_not_gt hle1
      have hsub : (e i).1 ⊆ D ∪ S := fun x hx ↦ by
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · exact Or.inl ⟨hx, hxS⟩
      have hle_sum : Cardinal.mk (e i).1 ≤ Cardinal.mk D + Cardinal.mk S :=
        (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le D S)
      have hlt_c : Cardinal.mk D + Cardinal.mk S < Cardinal.continuum :=
        Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
          (hle1'.trans_lt (Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum))
          hS_card
      exact not_lt_of_ge hK_card (hle_sum.trans_lt hlt_c)
    have hD_nontriv : ∃ a ∈ D, ∃ b ∈ D, a ≠ b := by
      have h_nontriv : Nontrivial D := Cardinal.one_lt_iff_nontrivial.mp hD_gt_one
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := exists_pair_ne D
      exact ⟨a, ha, b, hb, fun h ↦ hab (Subtype.ext h)⟩
    obtain ⟨a, haD, b, hbD, hab⟩ := hD_nontriv
    refine ⟨(a, b), haD.1, hbD.1, hab, fun q hq ↦ ?_⟩
    have haS : a ∉ S := haD.2
    have hbS : b ∉ S := hbD.2
    simp only [S, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists,
      not_or] at haS hbS
    exact ⟨(haS ⟨q, hq⟩).1, (haS ⟨q, hq⟩).2, (hbS ⟨q, hq⟩).1, (hbS ⟨q, hq⟩).2⟩
  let F : ι → ℝ × ℝ := hr_wf.fix fun i prev ↦ Classical.choose (hpick i prev)
  have hF_spec : ∀ i : ι,
      (F i).1 ∈ (e i).1 ∧ (F i).2 ∈ (e i).1 ∧ (F i).1 ≠ (F i).2 ∧
        (∀ j (hj : j < i),
          (F i).1 ≠ (F j).1 ∧ (F i).1 ≠ (F j).2 ∧
          (F i).2 ≠ (F j).1 ∧ (F i).2 ≠ (F j).2) := by
    intro i
    have hfix : F i = Classical.choose (hpick i (fun j _ ↦ F j)) :=
      hr_wf.fix_eq (fun i prev ↦ Classical.choose (hpick i prev)) i
    have hspec := Classical.choose_spec (hpick i (fun j _ ↦ F j))
    simpa only [← hfix] using hspec
  let B : Set ℝ := {x : ℝ | ∃ i : ι, x = (F i).1}
  have h_disj : ∀ i : ι, (F i).2 ∉ B := by
    rintro i ⟨j, hj⟩
    rcases lt_trichotomy j i with hlt | heq | hgt
    · exact ((hF_spec i).2.2.2 j hlt).2.2.1 hj
    · subst heq
      exact (hF_spec j).2.2.1 hj.symm
    · exact ((hF_spec j).2.2.2 i hgt).2.1 hj.symm
  have h_null_of_no_compact : ∀ E : Set ℝ, MeasurableSet E →
      (∀ K : Set ℝ, IsCompact K → K ⊆ E → volume K = 0) → volume E = 0 := by
    intro E hEm hno
    have hcov : E = ⋃ n : ℕ, E ∩ Set.Icc (-(n : ℝ)) n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨n, hx, abs_le.mp hn⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hcov]
    refine measure_iUnion_null fun n ↦ ?_
    set En : Set ℝ := E ∩ Set.Icc (-(n : ℝ)) n
    have hEn_meas : MeasurableSet En := hEm.inter measurableSet_Icc
    have hEn_fin : volume En ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top).ne
    by_contra hne0
    obtain ⟨K, hKE, hKcomp, hKpos⟩ := hEn_meas.exists_isCompact_sdiff_lt hEn_fin hne0
    have hK0 : volume K = 0 := hno K hKcomp (hKE.trans Set.inter_subset_left)
    have hle : volume En ≤ volume (En \ K) + volume K :=
      (measure_mono (Set.subset_sdiff_union En K)).trans (measure_union_le _ _)
    rw [hK0, add_zero] at hle
    exact not_lt_of_ge hle hKpos
  refine ⟨B, fun E hEm hEB ↦ h_null_of_no_compact E hEm fun K hKcomp hKE ↦ ?_,
      fun E hEm hEBc ↦ h_null_of_no_compact E hEm fun K hKcomp hKE ↦ ?_⟩
  · by_contra hne0
    have hpos : 0 < volume K := pos_iff_ne_zero.mpr hne0
    let i : ι := e.symm ⟨K, hKcomp, hpos⟩
    have hei : (e i).1 = K := congrArg Subtype.val (e.apply_symm_apply ⟨K, hKcomp, hpos⟩)
    exact h_disj i (hEB (hKE (hei ▸ (hF_spec i).2.1)))
  · by_contra hne0
    have hpos : 0 < volume K := pos_iff_ne_zero.mpr hne0
    let i : ι := e.symm ⟨K, hKcomp, hpos⟩
    have hei : (e i).1 = K := congrArg Subtype.val (e.apply_symm_apply ⟨K, hKcomp, hpos⟩)
    exact hEBc (hKE (hei ▸ (hF_spec i).1)) ⟨i, rfl⟩

/-- Any measurable subset `A` of `EuclideanSpace ℝ (Fin (m + 1))` whose `0`-th coordinate lies in
a set `N : Set ℝ` of inner Lebesgue measure zero has Lebesgue measure zero. -/
theorem volume_eq_zero_of_subset_coord_zero {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {N : Set ℝ} (hAm : MeasurableSet A)
    (hN : ∀ E : Set ℝ, MeasurableSet E → E ⊆ N → volume E = 0)
    (hsub : A ⊆ {x : EuclideanSpace ℝ (Fin (m + 1)) | x.ofLp 0 ∈ N}) :
    volume A = 0 := by
  let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin (m + 1) → ℝ)
      measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable
      measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable }
  have he₁ : MeasurePreserving e₁ volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  let e₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he₂ : MeasurePreserving e₂ volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := e₁.trans e₂
  have he : MeasurePreserving e volume volume := he₂.comp he₁
  let A' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' A
  have hA'_meas : MeasurableSet A' := hAm.preimage e.symm.measurable
  have hvol : volume A = volume A' := by
    simpa [A'] using (he.symm.measure_preimage hAm.nullMeasurableSet).symm
  rw [hvol, Measure.volume_eq_prod, Measure.prod_apply_symm hA'_meas]
  have hae : (fun y : Fin m → ℝ ↦ volume ((fun t : ℝ ↦ (t, y)) ⁻¹' A')) =ᵐ[volume] fun _ ↦ 0 := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    let Ey : Set ℝ := {t : ℝ | (t, y) ∈ A'}
    have hEy_meas : MeasurableSet Ey :=
      hA'_meas.preimage (measurable_id.prodMk measurable_const)
    refine hN Ey hEy_meas fun t ht ↦ ?_
    have hmem : e.symm (t, y) ∈ A := ht
    have hNmem : (e.symm (t, y)).ofLp 0 ∈ N := hsub hmem
    have hcoord : (e.symm (t, y)).ofLp 0 = t := by
      change (Fin.cons t y : Fin (m + 1) → ℝ) 0 = t
      simp
    rwa [hcoord] at hNmem
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Counterexample showing why `AEMeasurable` is strictly necessary in the extended-real
`lintegral` dichotomy of Lemma 2.2 (`lintegral_sum_periodic_eq_top_or_eq_zero`) for `m ≥ 2`:
using a 1-dimensional Bernstein set on `ℝ²`, there exist two periodic functions `f₀, f₁` with
nonzero invariant vectors whose sum has inner Lebesgue integral `∫⁻ |f₀ + f₁| = 1` (neither `⊤`
nor `0`). -/
theorem exists_sum_periodic_lintegral_ne_top_ne_zero_R2 :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ i : Fin 2, IsPeriodicWithNonzeroPeriod (f i)) ∧
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal |∑ i : Fin 2, f i x| ∂volume) = 1 := by
  classical
  obtain ⟨B, hB_null, hBc_null⟩ := exists_bernstein_set_real
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    match i with
    | ⟨0, _⟩ => if Int.fract (x.ofLp 0) ∈ B ∧ x.ofLp 1 ∈ Set.Ico 0 1 then 1 else 0
    | ⟨1, _⟩ => if Int.fract (x.ofLp 0) ∉ B ∧ x.ofLp 0 ∈ Set.Ico 0 1 then 1 else 0
  have hper : ∀ i : Fin 2, IsPeriodicWithNonzeroPeriod (f i) := by
    intro i
    fin_cases i
    · rw [isPeriodicWithNonzeroPeriod_def]
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
      refine ⟨e₀, ?_, fun x ↦ ?_⟩
      · intro h0
        have hc : e₀.ofLp 0 = 0 := by rw [h0]; rfl
        simp [e₀] at hc
      · have h0 : (x + e₀).ofLp 0 = x.ofLp 0 + 1 := by simp [e₀]
        have h1 : (x + e₀).ofLp 1 = x.ofLp 1 := by simp [e₀]
        have hfr : Int.fract ((x + e₀).ofLp 0) = Int.fract (x.ofLp 0) := by
          rw [h0, ← Int.cast_one (R := ℝ), Int.fract_add_intCast]
        simp only [f]
        rw [hfr, h1]
    · rw [isPeriodicWithNonzeroPeriod_def]
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      refine ⟨e₁, ?_, fun x ↦ ?_⟩
      · intro h0
        have hc : e₁.ofLp 1 = 0 := by rw [h0]; rfl
        simp [e₁] at hc
      · have h0 : (x + e₁).ofLp 0 = x.ofLp 0 := by simp [e₁]
        simp only [f]
        rw [h0]
  let Q₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Set.Ico 0 1 ∧ x.ofLp 1 ∈ Set.Ico 0 1}
  have hQ₀_meas : MeasurableSet Q₀ :=
    ((measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))
  have hQ₀_vol : volume Q₀ = 1 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) :=
      { toEquiv := WithLp.equiv 2 (Fin 2 → ℝ)
        measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
        measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable }
    have he₁ : MeasurePreserving e₁ volume volume :=
      PiLp.volume_preserving_ofLp (Fin 2)
    have hpre : e₁.symm ⁻¹' Q₀ = Set.univ.pi (fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1) := by
      ext y
      have he₁0 : (e₁.symm y).ofLp 0 = y 0 := rfl
      have he₁1 : (e₁.symm y).ofLp 1 = y 1 := rfl
      simp only [Set.mem_preimage, Q₀, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        he₁0, he₁1]
      constructor
      · rintro ⟨h0, h1⟩ i
        fin_cases i
        · exact h0
        · exact h1
      · intro hy
        exact ⟨hy 0, hy 1⟩
    rw [← he₁.symm.measure_preimage hQ₀_meas.nullMeasurableSet, hpre,
      MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  have h_on_Q₀ : ∀ x ∈ Q₀, ENNReal.ofReal |∑ i : Fin 2, f i x| = 1 := by
    intro x ⟨hx0, hx1⟩
    have hfr : Int.fract (x.ofLp 0) = x.ofLp 0 := Int.fract_eq_self.mpr hx0
    rw [Fin.sum_univ_two]
    simp only [f, hfr, hx0, hx1, and_true]
    by_cases hxB : x.ofLp 0 ∈ B <;> simp [hxB]
  refine ⟨f, hper, le_antisymm ?_ ?_⟩
  · obtain ⟨g, hg_meas, hg_le, hg_eq⟩ :=
      exists_measurable_le_lintegral_eq volume (fun x ↦ ENNReal.ofReal |∑ i : Fin 2, f i x|)
    rw [hg_eq, ← lintegral_add_compl g hQ₀_meas]
    have hpart1 : (∫⁻ x in Q₀, g x ∂volume) ≤ 1 := by
      calc
        (∫⁻ x in Q₀, g x ∂volume) ≤ ∫⁻ x in Q₀, 1 ∂volume := by
          refine setLIntegral_mono' hQ₀_meas fun x hx ↦ ?_
          exact (hg_le x).trans_eq (h_on_Q₀ x hx)
        _ = volume Q₀ := by simp
        _ = 1 := hQ₀_vol
    have hpart2 : (∫⁻ x in Q₀ᶜ, g x ∂volume) = 0 := by
      rw [setLIntegral_eq_zero_iff hQ₀_meas.compl hg_meas]
      let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | g x ≠ 0} ∩ Q₀ᶜ
      have hE_meas : MeasurableSet E :=
        (measurableSet_support hg_meas).inter hQ₀_meas.compl
      let E₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
        E ∩ {x | x.ofLp 0 ∈ Set.Ico 0 1}
      let E₂ : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
        E ∩ {x | x.ofLp 0 ∉ Set.Ico 0 1} ∩ {x | x.ofLp 0 ∈ Set.Ico (k : ℝ) (k + 1)}
      have hIco_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Set.Ico 0 1} :=
        measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
      have hE₁_meas : MeasurableSet E₁ := hE_meas.inter hIco_meas
      have hE₂_meas (k : ℤ) : MeasurableSet (E₂ k) :=
        (hE_meas.inter hIco_meas.compl).inter
          (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)
      have hsub_cov : E ⊆ E₁ ∪ ⋃ k : ℤ, E₂ k := fun x hxE ↦ by
        by_cases hx0 : x.ofLp 0 ∈ Set.Ico 0 1
        · exact Or.inl ⟨hxE, hx0⟩
        · refine Or.inr (Set.mem_iUnion.mpr ⟨⌊x.ofLp 0⌋, ⟨hxE, hx0⟩, ?_⟩)
          exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h_elem_ne (x : EuclideanSpace ℝ (Fin 2)) (hxE : x ∈ E) :
          (∑ i : Fin 2, f i x) ≠ 0 := by
        have hgx0 : g x ≠ 0 := hxE.1
        have hs_pos : 0 < ENNReal.ofReal |∑ i : Fin 2, f i x| :=
          (pos_iff_ne_zero.mpr hgx0).trans_le (hg_le x)
        intro hz
        rw [hz, abs_zero, ENNReal.ofReal_zero] at hs_pos
        exact lt_irrefl 0 hs_pos
      have hE₁_null : volume E₁ = 0 := by
        refine volume_eq_zero_of_subset_coord_zero hE₁_meas hBc_null fun x ⟨hxE, hx0⟩ ↦ ?_
        have hx1 : x.ofLp 1 ∉ Set.Ico 0 1 := fun h1 ↦ hxE.2 ⟨hx0, h1⟩
        have hsum := h_elem_ne x hxE
        rw [Fin.sum_univ_two] at hsum
        have hf0 : f 0 x = 0 := by dsimp [f]; simp [hx1]
        rw [hf0, zero_add] at hsum
        have hf1_ne : Int.fract (x.ofLp 0) ∉ B ∧ x.ofLp 0 ∈ Set.Ico 0 1 := by
          by_contra hnot
          exact hsum (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
        rw [Int.fract_eq_self.mpr hx0] at hf1_ne
        exact hf1_ne.1
      have hE₂_null (k : ℤ) : volume (E₂ k) = 0 := by
        let N : Set ℝ := (fun t ↦ t + (k : ℝ)) '' B
        have hN_null : ∀ A : Set ℝ, MeasurableSet A → A ⊆ N → volume A = 0 := by
          intro A hAm hAN
          let A' : Set ℝ := (fun t ↦ t + (k : ℝ)) ⁻¹' A
          have hA'_meas : MeasurableSet A' := hAm.preimage (measurable_id.add_const _)
          have hA'_sub : A' ⊆ B := fun t ht ↦ by
            obtain ⟨b, hbB, hbk⟩ := hAN ht
            have htb : b = t := by linarith
            rwa [← htb]
          have hvol_eq : volume A' = volume A := by
            simp [A', (measurePreserving_add_right volume (k : ℝ)).measure_preimage
              hAm.nullMeasurableSet]
          rw [← hvol_eq]
          exact hB_null A' hA'_meas hA'_sub
        refine volume_eq_zero_of_subset_coord_zero (hE₂_meas k) hN_null
          fun x ⟨⟨hxE, hx0⟩, hxk⟩ ↦ ?_
        have hsum := h_elem_ne x hxE
        rw [Fin.sum_univ_two] at hsum
        have hx0' : x.ofLp 0 ∉ Set.Ico 0 1 := hx0
        have hf1 : f 1 x = 0 := by dsimp [f]; simp [hx0']
        rw [hf1, add_zero] at hsum
        have hf0_ne : Int.fract (x.ofLp 0) ∈ B ∧ x.ofLp 1 ∈ Set.Ico 0 1 := by
          by_contra hnot
          exact hsum (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
        have hfl : ⌊x.ofLp 0⌋ = k := Int.floor_eq_iff.mpr hxk
        refine ⟨Int.fract (x.ofLp 0), hf0_ne.1, ?_⟩
        rw [Int.fract, hfl]
        ring
      have hE_null : volume E = 0 :=
        measure_mono_null hsub_cov (measure_union_null hE₁_null (measure_iUnion_null hE₂_null))
      rw [ae_iff]
      have hsub_ae : {a : EuclideanSpace ℝ (Fin 2) | ¬(a ∈ Q₀ᶜ → g a = 0)} ⊆ E := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_imp] at hx
        exact ⟨hx.2, hx.1⟩
      exact measure_mono_null hsub_ae hE_null
    exact le_trans (add_le_add hpart1 (le_of_eq hpart2)) (by simp)
  · calc
      (1 : ℝ≥0∞) = volume Q₀ := hQ₀_vol.symm
      _ = ∫⁻ x in Q₀, 1 ∂volume := by simp
      _ = ∫⁻ x in Q₀, ENNReal.ofReal |∑ i : Fin 2, f i x| ∂volume :=
        setLIntegral_congr_fun hQ₀_meas fun x hx ↦ (h_on_Q₀ x hx).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal |∑ i : Fin 2, f i x| ∂volume := setLIntegral_le_lintegral _ _

end Counterexamples

end Papers.arxiv_2101_11286
