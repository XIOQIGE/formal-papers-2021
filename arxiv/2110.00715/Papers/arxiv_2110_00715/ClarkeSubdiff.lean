module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00715.Model
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Clarke Subdifferential of the Feature Regularizer and Variational Objective

This module establishes the exact Hilbert-space Clarke generalized gradient formulas for the
nonsmooth $l_{2,1}$ feature regularizer $r(x) = \sum_{j=1}^m \|g_j(x)\|$ and the total
variational objective $\phi(x) = f(x) + \kappa r(x)$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_00715.zeroFeatureIdx`, `Papers.arxiv_2110_00715.nonzeroFeatureIdx`:
  active and inactive feature index sets $I_0 = \{j \mid \|g_j(x)\| = 0\}$ and
  $I_1 = [m] \setminus I_0$.
- `Papers.arxiv_2110_00715.hasStrictFDerivAt_of_continuousAt_fderiv`,
  `Papers.arxiv_2110_00715.hasStrictFDerivAt_of_lipschitz_fderiv`,
  `Papers.arxiv_2110_00715.hasStrictFDerivAt_of_continuousAt_gradient`,
  `Papers.arxiv_2110_00715.hasStrictFDerivAt_of_lipschitz_gradient`: strict Fréchet
  differentiability from continuous or Lipschitz Fréchet derivatives and gradients.
- `Papers.arxiv_2110_00715.clarkeDirDeriv_norm_comp_of_eq_zero`,
  `Papers.arxiv_2110_00715.clarkeDirDeriv_featureReg`: exact Clarke directional derivatives of
  $\|g_j(\cdot)\|$ at zeros and of `featureReg g`.
- `Papers.arxiv_2110_00715.adjoint_starProjection_rangeClosure`,
  `Papers.arxiv_2110_00715.adjoint_starProjection_range`: invariance of $A^\dagger w$ under
  orthogonal projection onto the (closed) range $\mathcal{C}(A)$.
- `Papers.arxiv_2110_00715.clarkeGradSubdiff_featureReg_eq_norm_le_one`,
  `Papers.arxiv_2110_00715.clarkeGradSubdiff_featureReg`,
  `Papers.arxiv_2110_00715.clarkeGradSubdiff_featureReg_eq_proj`: exact Clarke subdifferential
  of `featureReg g` on general real Hilbert spaces and on finite-dimensional codomains.
- `Papers.arxiv_2110_00715.clarkeGradSubdiff_totalObj_eq_add_smul`,
  `Papers.arxiv_2110_00715.clarkeGradSubdiff_totalObj`,
  `Papers.arxiv_2110_00715.clarkeGradSubdiff_totalObj_eq_proj`,
  `Papers.arxiv_2110_00715.mem_clarkeGradSubdiff_totalObj_of_norm_le_one`: exact Clarke
  subdifferential of `totalObj f g κ` and membership criteria.

## Source correspondence

Formalizes the Clarke subdifferential identities from `arXiv:2110.00715v1`
(`template.tex`):
- Appendix A, Lemma `lem:r_subdiff` and equation `eq:r_subdiff` (lines 1005–1011).
- Appendix A, proof of Theorem `theorem a6`, equation `eq:d_phi_xhat` (lines 1255–1261).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2110_00715

/-! ### 1. Active and inactive feature index sets -/

section ActiveIndex

variable {E F : Type*}

/-- The active index set $I_0(x) = \{j \in \mathrm{Fin}\, m \mid g_j(x) = 0\}$ where the
feature map vanishes. -/
noncomputable def zeroFeatureIdx [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ g j x = 0

/-- Definitional unfolding of `zeroFeatureIdx`. -/
theorem zeroFeatureIdx_def [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    zeroFeatureIdx g x =
      @Finset.filter (Fin m) (fun j ↦ g j x = 0) (Classical.decPred _) Finset.univ := by
  ext j
  simp [zeroFeatureIdx]

/-- Membership characterization for `zeroFeatureIdx`. -/
@[simp, grind =]
theorem mem_zeroFeatureIdx_iff [Zero F] {m : ℕ} {g : Fin m → E → F} {x : E} {j : Fin m} :
    j ∈ zeroFeatureIdx g x ↔ g j x = 0 := by
  simp [zeroFeatureIdx]

/-- Norm characterization of `zeroFeatureIdx`: $j \in I_0(x) \iff \|g_j(x)\| = 0$. -/
theorem mem_zeroFeatureIdx_iff_norm_eq_zero [NormedAddCommGroup F] {m : ℕ} {g : Fin m → E → F}
    {x : E} {j : Fin m} :
    j ∈ zeroFeatureIdx g x ↔ ‖g j x‖ = 0 := by
  rw [mem_zeroFeatureIdx_iff, norm_eq_zero]

/-- The inactive index set $I_1(x) = \{j \in \mathrm{Fin}\, m \mid g_j(x) \ne 0\}$ where the
feature map is nonzero. -/
noncomputable def nonzeroFeatureIdx [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ g j x ≠ 0

/-- Definitional unfolding of `nonzeroFeatureIdx`. -/
theorem nonzeroFeatureIdx_def [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    nonzeroFeatureIdx g x =
      @Finset.filter (Fin m) (fun j ↦ g j x ≠ 0) (Classical.decPred _) Finset.univ := by
  ext j
  simp [nonzeroFeatureIdx]

/-- Membership characterization for `nonzeroFeatureIdx`. -/
@[simp, grind =]
theorem mem_nonzeroFeatureIdx_iff [Zero F] {m : ℕ} {g : Fin m → E → F} {x : E} {j : Fin m} :
    j ∈ nonzeroFeatureIdx g x ↔ g j x ≠ 0 := by
  simp [nonzeroFeatureIdx]

/-- Positive-norm characterization of `nonzeroFeatureIdx`: $j \in I_1(x) \iff 0 < \|g_j(x)\|$. -/
theorem mem_nonzeroFeatureIdx_iff_norm_pos [NormedAddCommGroup F] {m : ℕ} {g : Fin m → E → F}
    {x : E} {j : Fin m} :
    j ∈ nonzeroFeatureIdx g x ↔ 0 < ‖g j x‖ := by
  rw [mem_nonzeroFeatureIdx_iff, norm_pos_iff]

/-- The active and inactive feature index sets are disjoint. -/
theorem disjoint_zeroFeatureIdx_nonzeroFeatureIdx [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    Disjoint (zeroFeatureIdx g x) (nonzeroFeatureIdx g x) := by
  rw [Finset.disjoint_left]
  intro j hj0 hj1
  exact (mem_nonzeroFeatureIdx_iff.1 hj1) (mem_zeroFeatureIdx_iff.1 hj0)

/-- The active and inactive feature index sets partition `Finset.univ`. -/
theorem zeroFeatureIdx_union_nonzeroFeatureIdx [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    zeroFeatureIdx g x ∪ nonzeroFeatureIdx g x = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_zeroFeatureIdx_iff, mem_nonzeroFeatureIdx_iff,
    Finset.mem_univ, iff_true]
  exact eq_or_ne (g j x) 0

/-- Complement identity $I_1(x) = \mathrm{univ} \setminus I_0(x)$. -/
theorem nonzeroFeatureIdx_eq_sdiff [Zero F] {m : ℕ} (g : Fin m → E → F) (x : E) :
    nonzeroFeatureIdx g x = Finset.univ \ zeroFeatureIdx g x := by
  ext j
  simp only [mem_nonzeroFeatureIdx_iff, Finset.mem_sdiff, Finset.mem_univ,
    mem_zeroFeatureIdx_iff, true_and]

/-- Splitting a finite sum over `Fin m` into its `zeroFeatureIdx` and `nonzeroFeatureIdx`
parts. -/
theorem sum_zeroFeatureIdx_add_nonzeroFeatureIdx [Zero F] {M : Type*} [AddCommMonoid M]
    {m : ℕ} (g : Fin m → E → F) (x : E) (h : Fin m → M) :
    ∑ j ∈ zeroFeatureIdx g x, h j + ∑ j ∈ nonzeroFeatureIdx g x, h j = ∑ j : Fin m, h j := by
  rw [← Finset.sum_union (disjoint_zeroFeatureIdx_nonzeroFeatureIdx g x),
    zeroFeatureIdx_union_nonzeroFeatureIdx]

end ActiveIndex

/-! ### 2. Strict differentiability from continuous or Lipschitz derivatives -/

section StrictDifferentiability

/-- A map differentiable near `x` with `fderiv` continuous at `x` is strictly Fréchet
differentiable at `x`. -/
theorem hasStrictFDerivAt_of_continuousAt_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {x : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    HasStrictFDerivAt g (fderiv ℝ g x) x :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (hdiff.mono fun _ hy ↦ hy.hasFDerivAt) hcont

/-- A globally differentiable map whose Fréchet derivative is globally Lipschitz is strictly
Fréchet differentiable at every point. -/
theorem hasStrictFDerivAt_of_lipschitz_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {L : ℝ}
    (hdiff : Differentiable ℝ g)
    (hL : ∀ x₁ x₂ : E, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ L * ‖x₁ - x₂‖) (x : E) :
    HasStrictFDerivAt g (fderiv ℝ g x) x := by
  have hlip : LipschitzWith ⟨max L 0, le_max_right L 0⟩ (fderiv ℝ g) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hL x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  exact hasStrictFDerivAt_of_continuousAt_fderiv (Eventually.of_forall hdiff)
    hlip.continuous.continuousAt

/-- A real-valued function on a real Hilbert space that is differentiable near `x` with gradient
continuous at `x` is strictly Fréchet differentiable at `x` with derivative
`innerSL ℝ (gradient f x)`. -/
theorem hasStrictFDerivAt_of_continuousAt_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hcont : ContinuousAt (gradient f) x) :
    HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hder : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (gradient f y)) y := by
    refine hdiff.mono fun y hy ↦ ?_
    have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f y)) y :=
      hasGradientAt_iff_hasFDerivAt.1 hy.hasGradientAt
    exact hgrad.congr_fderiv (by ext v; rfl)
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hder
    ((innerSL ℝ).continuous.continuousAt.comp hcont)

/-- A globally differentiable real-valued function on a real Hilbert space whose gradient is
globally Lipschitz is strictly Fréchet differentiable at every point with derivative
`innerSL ℝ (gradient f x)`. -/
theorem hasStrictFDerivAt_of_lipschitz_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ f)
    (hL : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L * ‖x₁ - x₂‖) (x : E) :
    HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hlip : LipschitzWith ⟨max L 0, le_max_right L 0⟩ (gradient f) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hL x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  exact hasStrictFDerivAt_of_continuousAt_gradient (Eventually.of_forall hdiff)
    hlip.continuous.continuousAt

end StrictDifferentiability

/-! ### 3. Local Lipschitzness and Clarke directional derivatives -/

section ClarkeDirectionalDerivative

/-- Helper: finite sums of locally Lipschitz functions at `x` are locally Lipschitz at `x`. -/
private lemma isLocallyLipschitzAt_finset_sum {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) {h : ι → E → ℝ} {x : E}
    (hh : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (h i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, h i y) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, le_rfl, Set.univ, univ_mem, fun y _ z _ ↦ ?_⟩
    simp
  | @insert a s ha ih =>
    have ha' := hh a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    convert ha'.add hs' using 1
    ext y
    simp [Finset.sum_insert ha]

/-- Helper: finite-sum subadditivity for the Clarke directional derivative of locally Lipschitz
functions. -/
private lemma clarkeDirDeriv_finset_sum_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {h : ι → E → ℝ} {x : E}
    (hh : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (h i) x) (v : E) :
    VariationalAnalysis.clarkeDirDeriv (fun y ↦ ∑ i ∈ s, h i y) x v ≤
      ∑ i ∈ s, VariationalAnalysis.clarkeDirDeriv (h i) x v := by
  classical
  induction s using Finset.induction with
  | empty =>
    change VariationalAnalysis.clarkeDirDeriv (0 : E → ℝ) x v ≤ 0
    exact (VariationalAnalysis.clarkeDirDeriv_zero_left x v).le
  | @insert a s ha ih =>
    have ha' := hh a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (h i) x :=
      fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, h i y) = h a + fun y ↦ ∑ i ∈ s, h i y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (VariationalAnalysis.clarkeDirDeriv_add_le (.inl ha') v).trans
      (add_le_add le_rfl (ih hs'))

/-- Helper: coercion of a real finite sum into `EReal`. -/
private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- Helper: finite-sum limit rule for real-valued functions along any filter. -/
private lemma tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hb] using h1.add h2

/-- Helper: `EReal` limsup upper bound from an eventually-valid inequality. -/
private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ z in l, u z ≤ b) :
    Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-- Helper: if `a ≤ (b + δ : ℝ)` in `EReal` for every `δ > 0`, then `a ≤ (b : EReal)`. -/
private lemma ereal_le_coe_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → a ≤ ((b + δ : ℝ) : EReal)) :
    a ≤ (b : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le.2 (EReal.coe_lt_top (b + 1)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun δ hδ ↦ EReal.coe_le_coe_iff.1 (h δ hδ)

/-- Helper: right-hand directional difference-quotient limit bounds `clarkeDirDeriv` from
below. -/
private lemma le_clarkeDirDeriv_of_tendsto_nhdsGT {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x v : E} {L : ℝ}
    (hL : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    (L : EReal) ≤ VariationalAnalysis.clarkeDirDeriv f x v := by
  rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
  refine le_sInf fun c hc ↦ ?_
  have hφ : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (((f (x + t • v) - f x) / t : ℝ) : EReal) ≤ c :=
    hφ.eventually hc
  have htend :
      Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp hL
  exact le_of_tendsto htend hle

/-- Helper: directional difference quotient along a ray `t ↦ x + t • v` for any Fréchet
differentiable map. -/
private lemma tendsto_slope_vec_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E} (hg : HasFDerivAt g A x) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x)) (𝓝[>] (0 : ℝ)) (𝓝 (A v)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg' : HasFDerivAt g A (x + (0 : ℝ) • v) := by simpa using hg
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (A v) 0 := hg'.comp_hasDerivAt 0 hline
  have hslope :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (g (x + t • v) - g x)) (𝓝[≠] (0 : ℝ)) (𝓝 (A v)) := by
    simpa [slope_def_module, zero_smul, add_zero] using hasDerivAt_iff_tendsto_slope_zero.1 hcomp
  exact hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)

/-- Helper: directional difference quotient of `y ↦ ‖g y‖` at a zero of `g`. -/
private lemma tendsto_slope_norm_comp_of_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E}
    (hg : HasFDerivAt g A x) (hgx : g x = 0) (v : E) :
    Tendsto (fun t : ℝ ↦ (‖g (x + t • v)‖ - ‖g x‖) / t) (𝓝[>] (0 : ℝ)) (𝓝 ‖A v‖) := by
  refine (tendsto_slope_vec_of_hasFDerivAt hg v).norm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  rw [hgx, sub_zero, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htpos.le),
    div_eq_inv_mul]

/-- Helper: directional difference quotient of a Fréchet differentiable scalar function. -/
private lemma tendsto_slope_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f L x) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 (L v)) := by
  refine (tendsto_slope_vec_of_hasFDerivAt hf v).congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, div_eq_inv_mul]

/-- If `g` has strict Fréchet derivative `A` at `x`, then `y ↦ ‖g y‖` is locally Lipschitz at
`x` with constant `‖A‖ + 1`. -/
theorem isLocallyLipschitzWithAt_norm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E} (hg : HasStrictFDerivAt g A x) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (‖A‖ + 1) (fun y ↦ ‖g y‖) x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hg.isLittleO.bound zero_lt_one)
  refine ⟨by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hmem : (y, z) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
  have hbd : ‖g y - g z - A (y - z)‖ ≤ ‖y - z‖ := by simpa [one_mul] using hball hmem
  have htri : ‖g y - g z‖ ≤ ‖g y - g z - A (y - z)‖ + ‖A (y - z)‖ := by
    simpa [sub_add_cancel] using norm_add_le (g y - g z - A (y - z)) (A (y - z))
  have hA : ‖A (y - z)‖ ≤ ‖A‖ * ‖y - z‖ := A.le_opNorm (y - z)
  have hnorm : |‖g y‖ - ‖g z‖| ≤ ‖g y - g z‖ := abs_norm_sub_norm_le (g y) (g z)
  linarith

/-- If `g` has strict Fréchet derivative `A` at `x`, then `y ↦ ‖g y‖` is locally Lipschitz at
`x`. -/
theorem isLocallyLipschitzAt_norm_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E} (hg : HasStrictFDerivAt g A x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun y ↦ ‖g y‖) x :=
  (isLocallyLipschitzWithAt_norm_comp hg).isLocallyLipschitzAt

/-- If every component `g j` is strictly Fréchet differentiable at `x`, then `featureReg g` is
locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_featureReg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (featureReg g) x := by
  rw [featureReg_def]
  exact isLocallyLipschitzAt_finset_sum Finset.univ fun j _ ↦
    isLocallyLipschitzAt_norm_comp (hg j)

/-- On a real inner product space, the norm is strictly Fréchet differentiable at every nonzero
point `y` with derivative `innerSL ℝ (‖y‖⁻¹ • y)`. -/
theorem hasStrictFDerivAt_norm_of_ne_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {y : F} (hy : y ≠ 0) :
    HasStrictFDerivAt (fun z : F ↦ ‖z‖) (innerSL ℝ (‖y‖⁻¹ • y)) y := by
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : ‖y‖ ^ 2 ≠ 0 := by positivity
  have hsqrt : HasStrictDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖y‖ ^ 2))) (‖y‖ ^ 2) :=
    Real.hasStrictDerivAt_sqrt hsq
  have hcomp := hsqrt.hasStrictFDerivAt.comp y (hasStrictFDerivAt_norm_sq y)
  have hfun : (fun z : F ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : F ↦ ‖z‖ := by
    ext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, Real.sqrt_sq hny.le, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, real_inner_smul_left]
  field_simp

/-- If `g` has strict Fréchet derivative `A` at `x` and `g x ≠ 0`, then `y ↦ ‖g y‖` is strictly
Fréchet differentiable at `x` with gradient `A.adjoint (‖g x‖⁻¹ • g x)`. -/
theorem hasStrictFDerivAt_norm_comp_of_ne_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : E → F} {A : E →L[ℝ] F} {x : E}
    (hg : HasStrictFDerivAt g A x) (hgx : g x ≠ 0) :
    HasStrictFDerivAt (fun y ↦ ‖g y‖) (innerSL ℝ (A.adjoint (‖g x‖⁻¹ • g x))) x := by
  have hcomp := (hasStrictFDerivAt_norm_of_ne_zero hgx).comp x hg
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- If `g` has strict Fréchet derivative `A` at `x` and `g x = 0`, then the Clarke directional
derivative of `y ↦ ‖g y‖` at `x` in direction `v` equals `‖A v‖`. -/
theorem clarkeDirDeriv_norm_comp_of_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {A : E →L[ℝ] F} {x : E}
    (hg : HasStrictFDerivAt g A x) (hgx : g x = 0) (v : E) :
    VariationalAnalysis.clarkeDirDeriv (fun y ↦ ‖g y‖) x v = (‖A v‖ : EReal) := by
  refine le_antisymm ?_
    (le_clarkeDirDeriv_of_tendsto_nhdsGT
      (tendsto_slope_norm_comp_of_eq_zero hg.hasFDerivAt hgx v))
  refine ereal_le_coe_of_forall_pos_le_add fun δ hδ ↦ ?_
  let c : ℝ := δ / (‖v‖ + 1)
  have hc : 0 < c := div_pos hδ (by positivity)
  have hcv : c * ‖v‖ ≤ δ := by
    have hle : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc
      c * ‖v‖ = δ * (‖v‖ / (‖v‖ + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hle hδ.le
      _ = δ := mul_one δ
  have hcont : Continuous (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
  have htend : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
    have hle : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, (0 : ℝ)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    have ht0 : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
        (𝓝 (x, (0 : ℝ))) (𝓝 (x + (0 : ℝ) • v, x)) :=
      hcont.continuousAt.tendsto
    rw [zero_smul, add_zero] at ht0
    exact ht0.mono_left hle
  have hev_o :
      ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        ‖g (p.1 + p.2 • v) - g p.1 - A ((p.1 + p.2 • v) - p.1)‖ ≤
          c * ‖(p.1 + p.2 • v) - p.1‖ :=
    htend.eventually (hg.isLittleO.bound hc)
  have hev_pos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), (0 : ℝ) < p.2 :=
    Filter.tendsto_snd.eventually self_mem_nhdsWithin
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine ereal_limsup_le_of_eventually_le ?_
  filter_upwards [hev_o, hev_pos] with p hp hpos
  rw [add_sub_cancel_left] at hp
  rw [EReal.coe_le_coe_iff]
  have hsmul_v : ‖p.2 • v‖ = p.2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hpos.le]
  have hsmul_Av : ‖A (p.2 • v)‖ = p.2 * ‖A v‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hpos.le]
  have hdiff : ‖g (p.1 + p.2 • v)‖ - ‖g p.1‖ ≤ ‖g (p.1 + p.2 • v) - g p.1‖ :=
    norm_sub_norm_le _ _
  have htri :
      ‖g (p.1 + p.2 • v) - g p.1‖ ≤
        ‖g (p.1 + p.2 • v) - g p.1 - A (p.2 • v)‖ + ‖A (p.2 • v)‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (g (p.1 + p.2 • v) - g p.1 - A (p.2 • v)) (A (p.2 • v))
  have hnum : ‖g (p.1 + p.2 • v)‖ - ‖g p.1‖ ≤ p.2 * (‖A v‖ + δ) := by
    have h1 : ‖g (p.1 + p.2 • v)‖ - ‖g p.1‖ ≤ p.2 * (‖A v‖ + c * ‖v‖) := by
      nlinarith [hdiff, htri, hp, hsmul_v, hsmul_Av]
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hpos.le)
  exact (div_le_iff₀ hpos).2 (by linarith)

/-- Exact formula for the Clarke directional derivative of the $l_{2,1}$ feature regularizer
`featureReg g` when every component `g j` is strictly Fréchet differentiable at `x`. -/
theorem clarkeDirDeriv_featureReg {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (v : E) :
    VariationalAnalysis.clarkeDirDeriv (featureReg g) x v =
      ((∑ j ∈ zeroFeatureIdx g x, ‖A j v‖ +
        ∑ j ∈ nonzeroFeatureIdx g x, ⟪(A j).adjoint (‖g j x‖⁻¹ • g j x), v⟫_ℝ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have hle :
        VariationalAnalysis.clarkeDirDeriv (featureReg g) x v ≤
          ∑ j : Fin m, VariationalAnalysis.clarkeDirDeriv (fun y ↦ ‖g j y‖) x v := by
      rw [featureReg_def]
      exact clarkeDirDeriv_finset_sum_le Finset.univ
        (fun j _ ↦ isLocallyLipschitzAt_norm_comp (hg j)) v
    refine hle.trans_eq ?_
    rw [← sum_zeroFeatureIdx_add_nonzeroFeatureIdx g x]
    have h0 :
        ∑ j ∈ zeroFeatureIdx g x, VariationalAnalysis.clarkeDirDeriv (fun y ↦ ‖g j y‖) x v =
          ((∑ j ∈ zeroFeatureIdx g x, ‖A j v‖ : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        clarkeDirDeriv_norm_comp_of_eq_zero (hg j) (mem_zeroFeatureIdx_iff.1 hj) v
    have h1 :
        ∑ j ∈ nonzeroFeatureIdx g x, VariationalAnalysis.clarkeDirDeriv (fun y ↦ ‖g j y‖) x v =
          ((∑ j ∈ nonzeroFeatureIdx g x,
            ⟪(A j).adjoint (‖g j x‖⁻¹ • g j x), v⟫_ℝ : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hstrict := hasStrictFDerivAt_norm_comp_of_ne_zero (hg j)
        (mem_nonzeroFeatureIdx_iff.1 hj)
      simpa only [innerSL_apply_apply] using hstrict.clarkeDirDeriv_eq v
    rw [h0, h1, ← EReal.coe_add]
  · refine le_clarkeDirDeriv_of_tendsto_nhdsGT ?_
    have h0 :
        Tendsto
          (fun t : ℝ ↦ ∑ j ∈ zeroFeatureIdx g x, (‖g j (x + t • v)‖ - ‖g j x‖) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ zeroFeatureIdx g x, ‖A j v‖)) :=
      tendsto_sum_real _ fun j hj ↦
        tendsto_slope_norm_comp_of_eq_zero (hg j).hasFDerivAt (mem_zeroFeatureIdx_iff.1 hj) v
    have h1 :
        Tendsto
          (fun t : ℝ ↦ ∑ j ∈ nonzeroFeatureIdx g x, (‖g j (x + t • v)‖ - ‖g j x‖) / t)
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑ j ∈ nonzeroFeatureIdx g x, ⟪(A j).adjoint (‖g j x‖⁻¹ • g j x), v⟫_ℝ)) :=
      tendsto_sum_real _ fun j hj ↦ by
        have hstrict := hasStrictFDerivAt_norm_comp_of_ne_zero (hg j)
          (mem_nonzeroFeatureIdx_iff.1 hj)
        simpa only [innerSL_apply_apply] using tendsto_slope_of_hasFDerivAt hstrict.hasFDerivAt v
    refine (h0.add h1).congr fun t ↦ ?_
    rw [sum_zeroFeatureIdx_add_nonzeroFeatureIdx g x
      (fun j ↦ (‖g j (x + t • v)‖ - ‖g j x‖) / t),
      ← Finset.sum_div, Finset.sum_sub_distrib, featureReg_apply, featureReg_apply]

end ClarkeDirectionalDerivative

/-! ### 4. Orthogonal projection onto the column space -/

section ColumnSpaceProjection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For any subspace `K` admitting an orthogonal projection and containing the range of `A`,
projecting `w` onto `K` does not change `A.adjoint w`. -/
theorem adjoint_starProjection_of_range_le [CompleteSpace F]
    (A : E →L[ℝ] F) (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    (hK : A.range ≤ K) (w : F) :
    A.adjoint (K.starProjection w) = A.adjoint w := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  have horth : ⟪w - K.starProjection w, A v⟫_ℝ = 0 :=
    K.starProjection_inner_eq_zero w (A v) (hK ⟨v, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- On general real Hilbert spaces, projecting `w` onto the closure of `A.range` preserves
`A.adjoint w`. -/
theorem adjoint_starProjection_rangeClosure [CompleteSpace F] (A : E →L[ℝ] F) (w : F) :
    A.adjoint (A.range.topologicalClosure.starProjection w) = A.adjoint w :=
  adjoint_starProjection_of_range_le A A.range.topologicalClosure
    (Submodule.le_topologicalClosure _) w

/-- When the codomain `F` is finite-dimensional, projecting `w` onto the column space `A.range`
preserves `A.adjoint w`. -/
theorem adjoint_starProjection_range [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (w : F) :
    A.adjoint (A.range.starProjection w) = A.adjoint w :=
  adjoint_starProjection_of_range_le A A.range le_rfl w

/-- Orthogonal projection onto a subspace is norm-nonincreasing, so vectors of norm at most `1`
project to vectors of norm at most `1`. -/
theorem norm_starProjection_le_one_of_norm_le_one
    (K : Submodule ℝ F) [K.HasOrthogonalProjection] {w : F} (hw : ‖w‖ ≤ 1) :
    ‖K.starProjection w‖ ≤ 1 :=
  (K.norm_starProjection_apply_le w).trans hw

end ColumnSpaceProjection

/-! ### 5. Exact Clarke subdifferential of the feature regularizer -/

section FeatureRegSubdiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Norm-ball characterization of the Hilbert-space Clarke subdifferential of `featureReg g` on
general real Hilbert spaces. -/
theorem clarkeGradSubdiff_featureReg_eq_norm_le_one [CompleteSpace F]
    {m : ℕ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) :
    VariationalAnalysis.clarkeGradSubdiff (featureReg g) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x, ‖w j‖ ≤ 1) ∧
        ξ = ∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) +
          ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x)} := by
  ext ξ
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le, Set.mem_ofPred_eq]
  let s₁ : E := ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x)
  have hchar :
      (∀ v : E, (⟪ξ, v⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv (featureReg g) x v) ↔
        ∀ v : E, ⟪ξ - s₁, v⟫_ℝ ≤ ∑ j ∈ zeroFeatureIdx g x, ‖A j v‖ := by
    refine forall_congr' fun v ↦ ?_
    rw [clarkeDirDeriv_featureReg hg v, EReal.coe_le_coe_iff, inner_sub_left, sub_le_iff_le_add]
    have hs₁ :
        ⟪s₁, v⟫_ℝ = ∑ j ∈ nonzeroFeatureIdx g x, ⟪(A j).adjoint (‖g j x‖⁻¹ • g j x), v⟫_ℝ := by
      simp [s₁, sum_inner]
    rw [hs₁]
  rw [hchar]
  constructor
  · intro hη
    let η : E := ξ - s₁
    let T : E →ₗ[ℝ] (Fin m → F) :=
      { toFun := fun v j ↦ A j v
        map_add' := fun u v ↦ funext fun j ↦ map_add (A j) u v
        map_smul' := fun c v ↦ funext fun j ↦ map_smul (A j) c v }
    let N : (Fin m → F) → ℝ := fun y ↦ ∑ j ∈ zeroFeatureIdx g x, ‖y j‖
    have hN_hom : ∀ c : ℝ, 0 < c → ∀ y, N (c • y) = c * N y := by
      intro c hc y
      simp only [N, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le, Finset.mul_sum]
    have hN_add : ∀ y z, N (y + z) ≤ N y + N z := by
      intro y z
      simp only [N, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ norm_add_le (y j) (z j)
    have hker : ∀ v : E, T v = 0 → ⟪η, v⟫_ℝ = 0 := by
      intro v hv
      have hAv : ∀ j : Fin m, A j v = 0 := fun j ↦ congr_fun hv j
      have hle : ⟪η, v⟫_ℝ ≤ 0 := by simpa [η, hAv] using hη v
      have hge : 0 ≤ ⟪η, v⟫_ℝ := by
        have hneg := hη (-v)
        simp only [inner_neg_right, map_neg, hAv, neg_zero, norm_zero, Finset.sum_const_zero]
          at hneg
        linarith
      exact le_antisymm hle hge
    have hval : ∀ (y : LinearMap.range T) (v : E), T v = y.1 → ⟪η, y.2.choose⟫_ℝ = ⟪η, v⟫_ℝ := by
      intro y v hv
      have hsub : T (y.2.choose - v) = 0 := by rw [map_sub, y.2.choose_spec, hv, sub_self]
      have h0 := hker (y.2.choose - v) hsub
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0
    let ℓ₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ⟪η, y.2.choose⟫_ℝ
        map_add' := fun y z ↦ by
          have hadd : T (y.2.choose + z.2.choose) = (y + z).1 := by
            rw [map_add, y.2.choose_spec, z.2.choose_spec]; rfl
          rw [hval (y + z) (y.2.choose + z.2.choose) hadd, inner_add_right]
        map_smul' := fun c y ↦ by
          have hsm : T (c • y.2.choose) = (c • y).1 := by
            rw [map_smul, y.2.choose_spec]; rfl
          rw [hval (c • y) (c • y.2.choose) hsm, real_inner_smul_right, RingHom.id_apply,
            smul_eq_mul] }
    let ℓp : (Fin m → F) →ₗ.[ℝ] ℝ := ⟨LinearMap.range T, ℓ₀⟩
    have hℓ_le : ∀ y : ℓp.domain, ℓp y ≤ N y := by
      intro y
      have hAj : ∀ j : Fin m, A j y.2.choose = y.1 j := fun j ↦ congr_fun y.2.choose_spec j
      change ⟪η, y.2.choose⟫_ℝ ≤ ∑ j ∈ zeroFeatureIdx g x, ‖y.1 j‖
      simpa [η, hAj] using hη y.2.choose
    obtain ⟨ψ, hψ_ext, hψ_le⟩ := exists_extension_of_le_sublinear ℓp N hN_hom hN_add hℓ_le
    have hN_single_le : ∀ (j : Fin m) (u : F), N (Pi.single j u) ≤ ‖u‖ := by
      classical
      intro j u
      by_cases hj : j ∈ zeroFeatureIdx g x
      · have heq : N (Pi.single j u) = ‖u‖ := by
          simp only [N]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hnot; exact absurd hj hnot
        exact heq.le
      · have heq : N (Pi.single j u) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [Pi.single_eq_of_ne hij]
        rw [heq]; exact norm_nonneg u
    have hsingle_neg : ∀ (j : Fin m) (u : F),
        Pi.single (M := fun _ : Fin m ↦ F) j (-u) = -Pi.single j u := by
      classical
      intro j u
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    have hψ_single_zero : ∀ {j : Fin m}, j ∉ zeroFeatureIdx g x →
        ∀ u : F, ψ (Pi.single j u) = 0 := by
      classical
      intro j hj u
      have hN0 : ∀ z : F, N (Pi.single j z) = 0 := fun z ↦
        Finset.sum_eq_zero fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [Pi.single_eq_of_ne hij]
      have hle : ψ (Pi.single j u) ≤ 0 := (hψ_le (Pi.single j u)).trans_eq (hN0 u)
      have hneg : ψ (Pi.single j (-u)) ≤ 0 := (hψ_le (Pi.single j (-u))).trans_eq (hN0 (-u))
      rw [hsingle_neg, map_neg] at hneg
      linarith
    let φ : Fin m → F →L[ℝ] ℝ := fun j ↦
      (ψ.comp (LinearMap.single ℝ (fun _ : Fin m ↦ F) j)).mkContinuous 1 fun u ↦ by
        simp only [LinearMap.comp_apply, LinearMap.single_apply, Real.norm_eq_abs, one_mul,
          abs_le]
        have hpos : ψ (Pi.single j u) ≤ ‖u‖ := (hψ_le (Pi.single j u)).trans (hN_single_le j u)
        have hneg := (hψ_le (Pi.single j (-u))).trans (hN_single_le j (-u))
        rw [hsingle_neg, map_neg, norm_neg] at hneg
        exact ⟨by linarith, hpos⟩
    let w : Fin m → F := fun j ↦ (InnerProductSpace.toDual ℝ F).symm (φ j)
    refine ⟨w, fun j _ ↦ ?_, ?_⟩
    · calc
        ‖w j‖ = ‖φ j‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map (φ j)
        _ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    · have hη_eq : η = ∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) := by
        refine ext_inner_right ℝ fun v ↦ ?_
        have hTv : T v = ∑ j : Fin m, Pi.single j (A j v) := by
          classical
          ext i
          simp [T, Finset.sum_apply, Pi.single_apply]
        have hψv : ψ (T v) = ⟪η, v⟫_ℝ :=
          (hψ_ext ⟨T v, ⟨v, rfl⟩⟩).trans (hval ⟨T v, ⟨v, rfl⟩⟩ v rfl)
        rw [← hψv, hTv, map_sum, ← sum_zeroFeatureIdx_add_nonzeroFeatureIdx g x]
        have h1_zero : ∑ j ∈ nonzeroFeatureIdx g x, ψ (Pi.single j (A j v)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            hψ_single_zero (by rw [mem_zeroFeatureIdx_iff]; exact mem_nonzeroFeatureIdx_iff.1 hj)
              (A j v)
        rw [h1_zero, add_zero, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hdual : ⟪w j, A j v⟫_ℝ = φ j (A j v) := by
          simp [w]
        rw [hdual]
        rfl
      have hξ : ξ = η + s₁ := (sub_add_cancel ξ s₁).symm
      rw [hξ, hη_eq]
  · rintro ⟨w, hw, hξ⟩ v
    have hη_eq : ξ - s₁ = ∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) := by
      rw [hξ, add_sub_cancel_right]
    rw [hη_eq, sum_inner]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc
      ⟪w j, A j v⟫_ℝ ≤ ‖w j‖ * ‖A j v‖ := real_inner_le_norm (w j) (A j v)
      _ ≤ 1 * ‖A j v‖ := mul_le_mul_of_nonneg_right (hw j hj) (norm_nonneg _)
      _ = ‖A j v‖ := one_mul _

/-- General Hilbert-space Clarke subdifferential formula for `featureReg g` using orthogonal
projections onto the closed ranges `(A j).range.topologicalClosure`. -/
theorem clarkeGradSubdiff_featureReg [CompleteSpace F]
    {m : ℕ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) :
    VariationalAnalysis.clarkeGradSubdiff (featureReg g) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(A j).range.topologicalClosure.starProjection (w j)‖ ≤ 1) ∧
        ξ = ∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) +
          ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x)} := by
  rw [clarkeGradSubdiff_featureReg_eq_norm_le_one hg]
  ext ξ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hξ⟩
    exact ⟨w, fun j hj ↦ norm_starProjection_le_one_of_norm_le_one _ (hw j hj), hξ⟩
  · rintro ⟨w, hw, hξ⟩
    refine ⟨fun j ↦ (A j).range.topologicalClosure.starProjection (w j), hw, ?_⟩
    rw [hξ]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (adjoint_starProjection_rangeClosure (A j) (w j)).symm

/-- Finite-dimensional Clarke subdifferential formula for `featureReg g` expressed via
orthogonal projections onto the column spaces `(fderiv ℝ (g j) x).range`. -/
theorem clarkeGradSubdiff_featureReg_eq_proj [FiniteDimensional ℝ F]
    {m : ℕ} {g : Fin m → E → F} {x : E}
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) :
    VariationalAnalysis.clarkeGradSubdiff (featureReg g) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(fderiv ℝ (g j) x).range.starProjection (w j)‖ ≤ 1) ∧
        ξ = ∑ j ∈ zeroFeatureIdx g x, (fderiv ℝ (g j) x).adjoint (w j) +
          ∑ j ∈ nonzeroFeatureIdx g x,
            (fderiv ℝ (g j) x).adjoint (‖g j x‖⁻¹ • g j x)} := by
  rw [clarkeGradSubdiff_featureReg_eq_norm_le_one hg]
  ext ξ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hξ⟩
    exact ⟨w, fun j hj ↦ norm_starProjection_le_one_of_norm_le_one _ (hw j hj), hξ⟩
  · rintro ⟨w, hw, hξ⟩
    refine ⟨fun j ↦ (fderiv ℝ (g j) x).range.starProjection (w j), hw, ?_⟩
    rw [hξ]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      (adjoint_starProjection_range (fderiv ℝ (g j) x) (w j)).symm

/-- Specialization of `clarkeGradSubdiff_featureReg_eq_proj` when every component map `g j` is
differentiable with globally Lipschitz Fréchet derivative. -/
theorem clarkeGradSubdiff_featureReg_eq_proj_of_lipschitz_fderiv [FiniteDimensional ℝ F]
    {m : ℕ} {g : Fin m → E → F} {L_g : ℝ}
    (hg_diff : ∀ j : Fin m, Differentiable ℝ (g j))
    (hg_lip : ∀ (j : Fin m) (x₁ x₂ : E),
      ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff (featureReg g) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(fderiv ℝ (g j) x).range.starProjection (w j)‖ ≤ 1) ∧
        ξ = ∑ j ∈ zeroFeatureIdx g x, (fderiv ℝ (g j) x).adjoint (w j) +
          ∑ j ∈ nonzeroFeatureIdx g x,
            (fderiv ℝ (g j) x).adjoint (‖g j x‖⁻¹ • g j x)} :=
  clarkeGradSubdiff_featureReg_eq_proj fun j ↦
    hasStrictFDerivAt_of_lipschitz_fderiv (hg_diff j) (hg_lip j) x

end FeatureRegSubdiff

/-! ### 6. Exact Clarke subdifferential of the total variational objective -/

section TotalObjSubdiff

/-- Helper: affine image `{g₀} + κ • {ξ | ∃ w, P w ∧ ξ = h w}`. -/
private lemma singleton_add_smul_setOf_exists {E α : Type*} [Add E] [SMul ℝ E]
    (g₀ : E) (κ : ℝ) (P : α → Prop) (h : α → E) :
    {g₀} + κ • {ξ : E | ∃ w : α, P w ∧ ξ = h w} =
      {ξ : E | ∃ w : α, P w ∧ ξ = g₀ + κ • h w} := by
  ext ξ
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨g₀, rfl, κ • h w, ⟨h w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Sum-and-scaling decomposition of the Clarke subdifferential of `totalObj f g κ`:
$\partial \phi(x) = \{\nabla f(x)\} + \kappa \partial r(x)$. -/
theorem clarkeGradSubdiff_totalObj_eq_add_smul [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (κ : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x =
      {gradient f x} + κ • VariationalAnalysis.clarkeGradSubdiff (featureReg g) x := by
  have hfun : totalObj f g κ = κ • featureReg g + f := by
    ext y
    simp [totalObj_apply, add_comm]
  rw [hfun, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hf, add_comm,
    VariationalAnalysis.clarkeGradSubdiff_smul (isLocallyLipschitzAt_featureReg hg) κ]

section HilbertCodomain

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Norm-ball characterization of the Clarke subdifferential of `totalObj f g κ` on general
real Hilbert spaces. -/
theorem clarkeGradSubdiff_totalObj_eq_norm_le_one [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (κ : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x, ‖w j‖ ≤ 1) ∧
        ξ = gradient f x +
          κ • (∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) +
            ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x))} := by
  rw [clarkeGradSubdiff_totalObj_eq_add_smul hf hg κ,
    clarkeGradSubdiff_featureReg_eq_norm_le_one hg, singleton_add_smul_setOf_exists]

/-- General Hilbert-space Clarke subdifferential formula for `totalObj f g κ` using orthogonal
projections onto the closed ranges `(A j).range.topologicalClosure`. -/
theorem clarkeGradSubdiff_totalObj [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (κ : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(A j).range.topologicalClosure.starProjection (w j)‖ ≤ 1) ∧
        ξ = gradient f x +
          κ • ∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) +
          κ • ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x)} := by
  rw [clarkeGradSubdiff_totalObj_eq_add_smul hf hg κ, clarkeGradSubdiff_featureReg hg,
    singleton_add_smul_setOf_exists]
  simp only [smul_add, add_assoc]

/-- Finite-dimensional Clarke subdifferential formula for `totalObj f g κ` expressed via
orthogonal projections onto the column spaces `(fderiv ℝ (g j) x).range`. -/
theorem clarkeGradSubdiff_totalObj_eq_proj [FiniteDimensional ℝ F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (fderiv ℝ (g j) x) x) (κ : ℝ) :
    VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(fderiv ℝ (g j) x).range.starProjection (w j)‖ ≤ 1) ∧
        ξ = gradient f x +
          κ • ∑ j ∈ zeroFeatureIdx g x, (fderiv ℝ (g j) x).adjoint (w j) +
          κ • ∑ j ∈ nonzeroFeatureIdx g x,
            (fderiv ℝ (g j) x).adjoint (‖g j x‖⁻¹ • g j x)} := by
  rw [clarkeGradSubdiff_totalObj_eq_add_smul hf hg κ, clarkeGradSubdiff_featureReg_eq_proj hg,
    singleton_add_smul_setOf_exists]
  simp only [smul_add, add_assoc]

/-- Specialization of `clarkeGradSubdiff_totalObj_eq_proj` under globally Lipschitz `gradient f`
and globally Lipschitz component derivatives `fderiv ℝ (g j)`. -/
theorem clarkeGradSubdiff_totalObj_eq_proj_of_lipschitz [FiniteDimensional ℝ F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g : ℝ}
    (hf_diff : Differentiable ℝ f)
    (hf_lip : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg_diff : ∀ j : Fin m, Differentiable ℝ (g j))
    (hg_lip : ∀ (j : Fin m) (x₁ x₂ : E),
      ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖) (κ : ℝ) (x : E) :
    VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x =
      {ξ : E | ∃ w : Fin m → F,
        (∀ j ∈ zeroFeatureIdx g x,
          ‖(fderiv ℝ (g j) x).range.starProjection (w j)‖ ≤ 1) ∧
        ξ = gradient f x +
          κ • ∑ j ∈ zeroFeatureIdx g x, (fderiv ℝ (g j) x).adjoint (w j) +
          κ • ∑ j ∈ nonzeroFeatureIdx g x,
            (fderiv ℝ (g j) x).adjoint (‖g j x‖⁻¹ • g j x)} :=
  clarkeGradSubdiff_totalObj_eq_proj
    (hasStrictFDerivAt_of_lipschitz_gradient hf_diff hf_lip x)
    (fun j ↦ hasStrictFDerivAt_of_lipschitz_fderiv (hg_diff j) (hg_lip j) x) κ

/-- Membership criterion for `clarkeGradSubdiff (totalObj f g κ) x` on general real Hilbert
spaces from any active-index family `w` of norm at most `1`. -/
theorem mem_clarkeGradSubdiff_totalObj_of_norm_le_one [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (κ : ℝ)
    {w : Fin m → F} (hw : ∀ j ∈ zeroFeatureIdx g x, ‖w j‖ ≤ 1) :
    gradient f x +
      κ • (∑ j ∈ zeroFeatureIdx g x, (A j).adjoint (w j) +
        ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x)) ∈
      VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x := by
  rw [clarkeGradSubdiff_totalObj_eq_norm_le_one hf hg κ]
  exact ⟨w, hw, rfl⟩

/-- Zero-witness specialization of `mem_clarkeGradSubdiff_totalObj_of_norm_le_one`: taking
$w_j = 0$ on $I_0(x)$ yields an explicit element of $\partial \phi(x)$. -/
theorem mem_clarkeGradSubdiff_totalObj_of_zero [CompleteSpace F]
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {A : Fin m → E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x)
    (hg : ∀ j : Fin m, HasStrictFDerivAt (g j) (A j) x) (κ : ℝ) :
    gradient f x +
      κ • ∑ j ∈ nonzeroFeatureIdx g x, (A j).adjoint (‖g j x‖⁻¹ • g j x) ∈
      VariationalAnalysis.clarkeGradSubdiff (totalObj f g κ) x := by
  have h := mem_clarkeGradSubdiff_totalObj_of_norm_le_one hf hg κ (w := 0)
    (fun _ _ ↦ by simp)
  simpa using h

end HilbertCodomain

end TotalObjSubdiff

end Papers.arxiv_2110_00715
