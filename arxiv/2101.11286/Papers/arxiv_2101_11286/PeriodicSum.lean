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

* `Papers.«arxiv-2101.11286».orthogonalHyperplane`, `Papers.«arxiv-2101.11286».periodicSlab`:
  the orthogonal hyperplane $H_v = \{x \mid x^\top v = 0\}$ and parallel slab decomposition of
  `EuclideanSpace ℝ (Fin n)` along a nonzero vector $v$.
* `Papers.«arxiv-2101.11286».lintegral_eq_top_or_eq_zero_of_ae_periodic`,
  `Papers.«arxiv-2101.11286».ae_eq_zero_of_integrable_of_ae_periodic`:
  base case ($m = 1$) for an almost-everywhere periodic function with nonzero invariant vector.
* `Papers.«arxiv-2101.11286».periodic_shift_sub`: if $f_i$ has period $v_i$, then
  $x \mapsto f_i(x + w) - f_i(x)$ has period $v_i$.
* `Papers.«arxiv-2101.11286».ae_eq_zero_of_integrable_sum_periodic`,
  `Papers.«arxiv-2101.11286».lintegral_sum_periodic_eq_top_or_eq_zero`,
  `Papers.«arxiv-2101.11286».lintegral_sum_periodic_eq_top_or_ae_eq_zero`,
  `Papers.«arxiv-2101.11286».lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
  `Papers.«arxiv-2101.11286».not_integrable_or_ae_eq_zero_of_sum_periodic`:
  Lemma 2.2 in Lebesgue-integral, almost-everywhere, continuous pointwise, and
  Bochner-integrability forms.
* `Papers.«arxiv-2101.11286».IsOrderHH.eq_zero_of_integrable_sub_two`,
  `Papers.«arxiv-2101.11286».IsOrderHH.lintegral_eq_top_or_eq_zero_sub_two`:
  every $(n-2)$-HH model on $\mathbb{R}^n$ ($n \ge 2$) is either non-integrable or identically zero.

## Source correspondence

* `main.tex` (`arXiv:2101.11286v1`):
  * Lemma 2.2 (`main.tex:123-140`) —
    `orthogonalHyperplane`, `lintegral_eq_top_or_eq_zero_of_ae_periodic`,
    `periodic_shift_sub`, `ae_eq_zero_of_integrable_sum_periodic`,
    `lintegral_sum_periodic_eq_top_or_eq_zero`, `lintegral_sum_periodic_eq_top_or_ae_eq_zero`,
    `lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
    `not_integrable_or_ae_eq_zero_of_sum_periodic`.

## Formalization notes

None.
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

end Papers.arxiv_2101_11286
