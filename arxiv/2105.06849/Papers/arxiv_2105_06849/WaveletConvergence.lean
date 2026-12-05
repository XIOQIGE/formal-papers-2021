module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.Defs
public import Papers.arxiv_2105_06849.IsotropicDyadicTree

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2105_06849.SeparabilityAndWavelets
import Papers.arxiv_2105_06849.SparsityAndIndices

/-!
# Wavelet Reconstruction Convergence, Multiscale Orthogonality, and Sparsity Differentiability

This module establishes four foundational analytical results for the geometric wavelet and
$\tau$-sparsity framework of Ben-Shaul and Dekel (`arXiv:2105.06849v1`) under standard Lean axioms:

1. **Finite decision-tree leaf lookup**: recursive lookup `FinitePartitionTree.leafRegionAt`
   identifying the unique leaf cell containing any query point `p ∈ Ω₀`, proving that single
   decision-tree predictions, finite wavelet decompositions, and random forest ensembles evaluate
   to the empirical sample means over those leaf cells.
2. **Continuum multiscale wavelet convergence**: pointwise reconstruction convergence of the
   partial geometric wavelet expansion to `f x` at every continuity point `x ∈ T.root` of an
   integrable function on a refining binary space-partition tree, together with specializations to
   `isotropicDyadicTree` on `unitCube 2`.
3. **Multiscale geometric wavelet orthogonality**: pointwise and $L^2$ orthogonality of
   `detailWavelet` across disjoint cells and same-depth nodes, the unconditional zero-mean identity
   for the combined child detail wavelet `motherDetail`, and full multiscale $L^2$ orthogonality of
   `motherDetail` across all distinct tree nodes and against `fatherWavelet`.
4. **Smoothness and differentiability of forest $\tau$-sparsity**: real closed-form reduction and
   $C^\infty$ smoothness (hence differentiability) of `forestTauSparsityReal` and
   `tauSparsityAngle` on `(0, ∞)` for finite-support forests.

## Main declarations

* `Papers.arxiv_2105_06849.FinitePartitionTree.leafRegionAt`,
  `Papers.arxiv_2105_06849.FinitePartitionTree.predict_eq_empiricalRegionMean_leafRegionAt`,
  `Papers.arxiv_2105_06849.FinitePartitionTree.waveletDecomp_eq_empiricalRegionMean_leafRegionAt`:
  unique leaf-cell lookup and empirical-mean characterization of finite tree and wavelet
  predictions.
* `Papers.arxiv_2105_06849.tendsto_fatherWavelet_add_sum_detailWavelet`,
  `Papers.arxiv_2105_06849.tendsto_isotropicDyadicTree_wavelet_of_continuousWithinAt`,
  `Papers.arxiv_2105_06849.tendsto_isotropicDyadicTree_wavelet_of_continuousOn`: continuum
  multiscale geometric wavelet reconstruction limit on refining trees and on `isotropicDyadicTree`.
* `Papers.arxiv_2105_06849.integral_inner_detailWavelet_eq_zero_of_mem_levelNodes`,
  `Papers.arxiv_2105_06849.motherDetail`,
  `Papers.arxiv_2105_06849.integral_motherDetail_eq_zero`,
  `Papers.arxiv_2105_06849.integral_inner_motherDetail_eq_zero_of_ne`: same-scale and multiscale
  $L^2$ orthogonality of geometric wavelets.
* `Papers.arxiv_2105_06849.contDiffAt_forestTauSparsityReal_of_finite_support`,
  `Papers.arxiv_2105_06849.differentiableAt_forestTauSparsityReal_of_finite_support`,
  `Papers.arxiv_2105_06849.differentiableAt_tauSparsityAngle_of_finite_support`: smoothness and
  differentiability of `forestTauSparsityReal` and `tauSparsityAngle` on `(0, ∞)`.

## Source correspondence

* `SIMODS_main.tex`, Section 3.1.1, lines 252–259: leaf-region lookup characterization of decision
  tree and random forest approximations.
* `SIMODS_main.tex`, Section 3.1.1, lines 273–277 (`\eqref{eq3a}`): multiscale geometric wavelet
  reconstruction $f = \sum_{\Omega \in \mathcal{T}} \psi_\Omega$ and $L^2$ wavelet structure.
* `SIMODS_main.tex`, Section 3.3, lines 337–345: differentiability of $N_\tau(f, \mathcal{F})$ and
  derivative-angle curve $\theta(\tau) = \arctan(N'_\tau(\tau))$ on finite forests.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 3.1.1: Unique Leaf-Region Lookup for Finite Decision Trees -/

section LeafLookup

variable {ι : Type*} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unique leaf cell of a finite hyperplane decision tree `T` rooted at `Ω₀` reached when routing a
query point `p ∈ ℝ^n` through the tree splits. -/
noncomputable def FinitePartitionTree.leafRegionAt :
    FinitePartitionTree n → Set (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))
  | .leaf, Ω₀, _ => Ω₀
  | .branch s l r, Ω₀, p =>
      by classical exact
        if p ∈ s.leftHalfSpace then l.leafRegionAt (Ω₀ ∩ s.leftHalfSpace) p
        else r.leafRegionAt (Ω₀ ∩ s.rightHalfSpace) p

@[simp]
theorem FinitePartitionTree.leafRegionAt_leaf (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    FinitePartitionTree.leaf.leafRegionAt Ω₀ p = Ω₀ := by rfl

@[simp]
theorem FinitePartitionTree.leafRegionAt_branch (s : HyperplaneSplit n)
    (l r : FinitePartitionTree n) (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n)) :
    (FinitePartitionTree.branch s l r).leafRegionAt Ω₀ p =
      by classical exact
        if p ∈ s.leftHalfSpace then l.leafRegionAt (Ω₀ ∩ s.leftHalfSpace) p
        else r.leafRegionAt (Ω₀ ∩ s.rightHalfSpace) p := by rfl

/-- Every point `p ∈ Ω₀` belongs to the leaf region `T.leafRegionAt Ω₀ p` selected by routing `p`
down `T`. -/
theorem FinitePartitionTree.mem_leafRegionAt (T : FinitePartitionTree n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Ω₀) :
    p ∈ T.leafRegionAt Ω₀ p := by
  classical
  induction T generalizing Ω₀ with
  | leaf => exact hp
  | branch s l r ihl ihr =>
    rw [FinitePartitionTree.leafRegionAt_branch]
    split_ifs with hpL
    · exact ihl ⟨hp, hpL⟩
    · exact ihr ⟨hp, s.mem_rightHalfSpace.mpr (lt_of_not_ge (s.mem_leftHalfSpace.not.mp hpL))⟩

/-- Every leaf region returned by `T.leafRegionAt Ω₀ p` is contained in the root domain `Ω₀`. -/
theorem FinitePartitionTree.leafRegionAt_subset (T : FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    T.leafRegionAt Ω₀ p ⊆ Ω₀ := by
  classical
  induction T generalizing Ω₀ with
  | leaf => exact subset_rfl
  | branch s l r ihl ihr =>
    rw [FinitePartitionTree.leafRegionAt_branch]
    split_ifs <;> [exact (ihl _).trans inter_subset_left; exact (ihr _).trans inter_subset_left]

/-- Outside the root domain `Ω₀`, the finite decision-tree prediction `T.predict` vanishes. -/
theorem FinitePartitionTree.predict_eq_zero_of_notMem (T : FinitePartitionTree n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∉ Ω₀) :
    T.predict Ω₀ I x f p = 0 := by
  induction T generalizing Ω₀ with
  | leaf => simp [hp]
  | branch s l r ihl ihr =>
    rw [FinitePartitionTree.predict_branch,
      ihl (Ω₀ := Ω₀ ∩ s.leftHalfSpace) (fun h ↦ hp h.1),
      ihr (Ω₀ := Ω₀ ∩ s.rightHalfSpace) (fun h ↦ hp h.1), add_zero]

/-- At every point `p ∈ Ω₀`, a finite decision tree `T` predicts the empirical sample mean over the
unique leaf cell `T.leafRegionAt Ω₀ p` containing `p`. -/
theorem FinitePartitionTree.predict_eq_empiricalRegionMean_leafRegionAt
    (T : FinitePartitionTree n) {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Ω₀) :
    T.predict Ω₀ I x f p = empiricalRegionMean I x f (T.leafRegionAt Ω₀ p) := by
  classical
  induction T generalizing Ω₀ with
  | leaf => simp [hp]
  | branch s l r ihl ihr =>
    rw [FinitePartitionTree.predict_branch, FinitePartitionTree.leafRegionAt_branch]
    split_ifs with hpL
    · have hpR : p ∉ Ω₀ ∩ s.rightHalfSpace := fun h ↦
        Disjoint.notMem_of_mem_left s.disjoint_halfSpaces hpL h.2
      rw [ihl (Ω₀ := Ω₀ ∩ s.leftHalfSpace) ⟨hp, hpL⟩,
        r.predict_eq_zero_of_notMem I x f hpR, add_zero]
    · have hpR : p ∈ s.rightHalfSpace :=
        s.mem_rightHalfSpace.mpr (lt_of_not_ge (s.mem_leftHalfSpace.not.mp hpL))
      rw [l.predict_eq_zero_of_notMem (Ω₀ := Ω₀ ∩ s.leftHalfSpace) I x f (fun h ↦ hpL h.2),
        ihr (Ω₀ := Ω₀ ∩ s.rightHalfSpace) ⟨hp, hpR⟩, zero_add]

/-- At every point `p ∈ Ω₀`, the finite geometric wavelet decomposition of `T` evaluates to the
empirical sample mean over the unique leaf cell `T.leafRegionAt Ω₀ p` containing `p`. -/
theorem FinitePartitionTree.waveletDecomp_eq_empiricalRegionMean_leafRegionAt
    (T : FinitePartitionTree n) {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Ω₀) :
    T.waveletDecomp Ω₀ I x f p = empiricalRegionMean I x f (T.leafRegionAt Ω₀ p) := by
  rw [T.waveletDecomp_eq_predict, T.predict_eq_empiricalRegionMean_leafRegionAt I x f hp]

/-- At every point `p ∈ Ω₀`, the random forest prediction averages the empirical leaf means of the
unique leaf cells `(F j).leafRegionAt Ω₀ p` across the ensemble. -/
theorem randomForestPredict_eq_sum_empiricalRegionMean_leafRegionAt
    {J : ℕ} (F : Fin J → FinitePartitionTree n) {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Ω₀) :
    randomForestPredict F Ω₀ I x f p =
      (J : ℝ)⁻¹ • ∑ j : Fin J, empiricalRegionMean I x f ((F j).leafRegionAt Ω₀ p) := by
  rw [randomForestPredict_def]
  simp_rw [FinitePartitionTree.predict_eq_empiricalRegionMean_leafRegionAt _ I x f hp]

end LeafLookup

/-! ### Section 3.1.1: Continuum Multiscale Wavelet Reconstruction Limit -/

section ContinuumConvergence

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Multiscale continuum geometric wavelet reconstruction theorem: if `T` is a refining binary
partition tree, `f` is Bochner integrable on `T.root`, and `f` is continuous within `T.root` at
`x ∈ T.root` (with positive cell volume along the cells containing `x`), then the partial wavelet
expansion up to depth `k` converges to `f x` as `k → ∞`. -/
theorem tendsto_fatherWavelet_add_sum_detailWavelet
    {f : EuclideanSpace ℝ (Fin n) → E} {T : BinaryPartitionTree n}
    (hT : T.IsRefining) (hf : IntegrableOn f T.root volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ T.root)
    (hpos : ∀ k u, u ∈ levelNodes k → x ∈ T.cellRegion u → volume (T.cellRegion u) ≠ 0)
    (hcont : ContinuousWithinAt f T.root x) :
    Filter.Tendsto
      (fun k ↦ fatherWavelet f T x +
        ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
          (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x))
      Filter.atTop (nhds (f x)) := by
  rcases BinaryPartitionTree.isRefining_iff.mp hT with ⟨hbdd, hmesh⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hmesh) δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  have hx_union : x ∈ ⋃ u ∈ levelNodes k, T.cellRegion u := by
    rwa [T.biUnion_levelNodes_cellRegion k]
  rcases mem_iUnion₂.mp hx_union with ⟨u, hu, hxu⟩
  rw [fatherWavelet_add_sum_detailWavelet,
    sum_levelNodes_indicator_cellMean_of_mem f T hu hxu, dist_eq_norm]
  let Ω := T.cellRegion u
  have hΩ_sub : Ω ⊆ T.root := T.cellRegion_subset_root u
  have hΩ_lt_top : volume Ω < ⊤ := (measure_mono hΩ_sub).trans_lt hbdd.measure_lt_top
  have hΩ_real_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hpos k u hu hxu) hΩ_lt_top.ne
  have hmean_sub : cellMean f Ω - f x = (volume.real Ω)⁻¹ • ∫ y in Ω, (f y - f x) := by
    have hfx : f x = (volume.real Ω)⁻¹ • ∫ _ in Ω, f x := by
      rw [setIntegral_const, smul_smul, inv_mul_cancel₀ hΩ_real_pos.ne', one_smul]
    conv_lhs => rw [cellMean_def, setAverage_eq, hfx]
    rw [← smul_sub, ← integral_sub (hf.mono_set hΩ_sub) (integrableOn_const hΩ_lt_top.ne)]
  have hmesh_lt : T.meshSize k < δ := by
    have hd := hK k hk; rw [Real.dist_0_eq_abs] at hd; exact (le_abs_self _).trans_lt hd
  have hbound : ‖∫ y in Ω, (f y - f x)‖ ≤ (ε / 2) * volume.real Ω := by
    refine norm_setIntegral_le_of_norm_le_const hΩ_lt_top fun y hy ↦ ?_
    have hdist_le : dist y x ≤ T.meshSize k :=
      (Metric.dist_le_diam_of_mem (hbdd.subset hΩ_sub) hy hxu).trans
        (by rw [BinaryPartitionTree.meshSize_def]
            exact Finset.le_sup' (fun v ↦ Metric.diam (T.cellRegion v)) hu)
    rw [← dist_eq_norm]
    exact (hcont_δ (hΩ_sub hy) (hdist_le.trans_lt hmesh_lt)).le
  rw [hmean_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΩ_real_pos.le)]
  calc (volume.real Ω)⁻¹ * ‖∫ y in Ω, (f y - f x)‖
      ≤ (volume.real Ω)⁻¹ * ((ε / 2) * volume.real Ω) := by gcongr
    _ = ε / 2 := by field_simp [hΩ_real_pos.ne']
    _ < ε := half_lt_self hε

/-- On `isotropicDyadicTree`, the multiscale geometric wavelet expansion of any function
`f : ℝ^2 → E` integrable on `unitCube 2` converges to `f x` at every point `x ∈ unitCube 2` where
`f` is continuous within `unitCube 2`. -/
theorem tendsto_isotropicDyadicTree_wavelet_of_continuousWithinAt
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IntegrableOn f (unitCube 2) volume)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCube 2)
    (hcont : ContinuousWithinAt f (unitCube 2) x) :
    Filter.Tendsto
      (fun k ↦ fatherWavelet f isotropicDyadicTree x +
        ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
          (detailWavelet f isotropicDyadicTree (false :: u) x +
            detailWavelet f isotropicDyadicTree (true :: u) x))
      Filter.atTop (nhds (f x)) := by
  refine tendsto_fatherWavelet_add_sum_detailWavelet isotropicDyadicTree_isRefining
    (by simpa using hf) (by simpa using hx) (fun _ u _ _ ↦ ?_) (by simpa using hcont)
  rw [volume_isotropicDyadicTree_cellRegion]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- On `isotropicDyadicTree`, the multiscale geometric wavelet expansion of any function
continuous on `unitCube 2` converges pointwise to `f x` at every `x ∈ unitCube 2`. -/
theorem tendsto_isotropicDyadicTree_wavelet_of_continuousOn
    {f : EuclideanSpace ℝ (Fin 2) → E} (hcont : ContinuousOn f (unitCube 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCube 2) :
    Filter.Tendsto
      (fun k ↦ fatherWavelet f isotropicDyadicTree x +
        ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
          (detailWavelet f isotropicDyadicTree (false :: u) x +
            detailWavelet f isotropicDyadicTree (true :: u) x))
      Filter.atTop (nhds (f x)) :=
  tendsto_isotropicDyadicTree_wavelet_of_continuousWithinAt
    (hcont.integrableOn_compact isCompact_unitCube_two) hx (hcont x hx)

end ContinuumConvergence

/-! ### Section 3.1.1: Multiscale Geometric Wavelet Zero-Mean and $L^2$ Orthogonality -/

section WaveletOrthogonality

variable {n : ℕ}

private theorem cellRegion_append_subset (T : BinaryPartitionTree n) (p u : List Bool) :
    T.cellRegion (p ++ u) ⊆ T.cellRegion u := by
  induction p with
  | nil => simp
  | cons b p ih =>
    cases b <;> simp only [List.cons_append, BinaryPartitionTree.cellRegion_false_cons,
      BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left.trans ih

private theorem detailWavelet_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    {u : List Bool} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ T.cellRegion u) :
    detailWavelet f T u x = 0 := by
  cases u with
  | nil => simp
  | cons b v => simp [detailWavelet_cons, Set.indicator_of_notMem hx]

/-- Pointwise orthogonality of `detailWavelet` across any two nodes with disjoint cell regions. -/
theorem inner_detailWavelet_eq_zero_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    {u v : List Bool} (hdisj : Disjoint (T.cellRegion u) (T.cellRegion v))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪detailWavelet f T u x, detailWavelet f T v x⟫ = 0 := by
  by_cases hxu : x ∈ T.cellRegion u
  · rw [detailWavelet_eq_zero_of_notMem f T (Disjoint.notMem_of_mem_left hdisj hxu),
      inner_zero_right]
  · rw [detailWavelet_eq_zero_of_notMem f T hxu, inner_zero_left]

/-- $L^2$ orthogonality of `detailWavelet` across any two nodes with disjoint cell regions. -/
theorem integral_inner_detailWavelet_eq_zero_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    {u v : List Bool} (hdisj : Disjoint (T.cellRegion u) (T.cellRegion v)) :
    ∫ x, ⟪detailWavelet f T u x, detailWavelet f T v x⟫ = 0 := by
  simp [inner_detailWavelet_eq_zero_of_disjoint f T hdisj]

/-- Distinct nodes `u ≠ v` at the same tree depth `k` have $L^2$-orthogonal detail wavelets. -/
theorem integral_inner_detailWavelet_eq_zero_of_mem_levelNodes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    {k : ℕ} {u v : List Bool} (hu : u ∈ levelNodes k) (hv : v ∈ levelNodes k) (hne : u ≠ v) :
    ∫ x, ⟪detailWavelet f T u x, detailWavelet f T v x⟫ = 0 :=
  integral_inner_detailWavelet_eq_zero_of_disjoint f T
    (T.pairwiseDisjoint_levelNodes k hu hv hne)

/-- Combined child geometric detail wavelet `ψ_{false :: u}(x) + ψ_{true :: u}(x)` attached to an
internal split at node `u`. -/
noncomputable def motherDetail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n) (u : List Bool)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x

theorem motherDetail_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n) (u : List Bool) :
    motherDetail f T u =
      fun x ↦ detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x := by rfl

@[simp]
theorem motherDetail_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n) (u : List Bool)
    (x : EuclideanSpace ℝ (Fin n)) :
    motherDetail f T u x =
      detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x := by rfl

private theorem measureReal_smul_cellMean_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hvol : volume Ω ≠ ⊤) :
    volume.real Ω • cellMean f Ω = ∫ x in Ω, f x := by
  rw [cellMean_def, setAverage_eq]
  by_cases hzero : volume Ω = 0
  · rw [Measure.real, hzero, ENNReal.toReal_zero, zero_smul,
      Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
  · have hpos : 0 < volume.real Ω := ENNReal.toReal_pos hzero hvol
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem integrable_detailWavelet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) {T : BinaryPartitionTree n}
    (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤) (u : List Bool) :
    Integrable (detailWavelet f T u) volume := by
  cases u with
  | nil => simp
  | cons b v =>
    rw [detailWavelet_cons]
    have hlt : volume (T.cellRegion (b :: v)) < ⊤ :=
      (measure_mono (T.cellRegion_subset_root (b :: v))).trans_lt hvol.lt_top
    exact (integrableOn_const hlt.ne).integrable_indicator
      (T.measurableSet_cellRegion hroot (b :: v))

private theorem integrable_motherDetail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin n) → E) {T : BinaryPartitionTree n}
    (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤) (u : List Bool) :
    Integrable (motherDetail f T u) volume :=
  (integrable_detailWavelet f hroot hvol (false :: u)).add
    (integrable_detailWavelet f hroot hvol (true :: u))

/-- Unconditional zero-mean property of `motherDetail`: for every node `u` of a measurable
finite-volume partition tree and every integrable function `f` on `T.root`, the integral of the
combined child detail wavelet `ψ_{false :: u} + ψ_{true :: u}` over `ℝ^n` vanishes. -/
theorem integral_motherDetail_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin n) → E} {T : BinaryPartitionTree n}
    (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (hf : IntegrableOn f T.root volume) (u : List Bool) :
    ∫ x, motherDetail f T u x = 0 := by
  simp_rw [motherDetail_apply]
  rw [integral_add (integrable_detailWavelet f hroot hvol (false :: u))
    (integrable_detailWavelet f hroot hvol (true :: u))]
  let Ω := T.cellRegion u
  let ΩL := T.cellRegion (false :: u)
  let ΩR := T.cellRegion (true :: u)
  have hmeasL : MeasurableSet ΩL := T.measurableSet_cellRegion hroot (false :: u)
  have hmeasR : MeasurableSet ΩR := T.measurableSet_cellRegion hroot (true :: u)
  have hvol_ne : ∀ w, volume (T.cellRegion w) ≠ ⊤ := fun w ↦
    ((measure_mono (T.cellRegion_subset_root w)).trans_lt hvol.lt_top).ne
  have hintL : ∫ x, detailWavelet f T (false :: u) x =
      (∫ x in ΩL, f x) - volume.real ΩL • cellMean f Ω := by
    rw [detailWavelet_cons, integral_indicator hmeasL, setIntegral_const, smul_sub,
      measureReal_smul_cellMean_eq_setIntegral f (hvol_ne (false :: u))]
  have hintR : ∫ x, detailWavelet f T (true :: u) x =
      (∫ x in ΩR, f x) - volume.real ΩR • cellMean f Ω := by
    rw [detailWavelet_cons, integral_indicator hmeasR, setIntegral_const, smul_sub,
      measureReal_smul_cellMean_eq_setIntegral f (hvol_ne (true :: u))]
  have hunion_int : (∫ x in ΩL, f x) + ∫ x in ΩR, f x = ∫ x in Ω, f x := by
    rw [← setIntegral_union (T.disjoint_children u) hmeasR
      (hf.mono_set (T.cellRegion_subset_root (false :: u)))
      (hf.mono_set (T.cellRegion_subset_root (true :: u))), T.union_children]
  have hunion_vol : volume.real ΩL + volume.real ΩR = volume.real Ω := by
    rw [← measureReal_union (T.disjoint_children u) hmeasR
      (h₁ := hvol_ne (false :: u)) (h₂ := hvol_ne (true :: u)), T.union_children]
  rw [hintL, hintR,
    show ((∫ x in ΩL, f x) - volume.real ΩL • cellMean f Ω) +
        ((∫ x in ΩR, f x) - volume.real ΩR • cellMean f Ω) =
      ((∫ x in ΩL, f x) + ∫ x in ΩR, f x) -
        (volume.real ΩL + volume.real ΩR) • cellMean f Ω by rw [add_smul]; abel,
    hunion_int, hunion_vol, measureReal_smul_cellMean_eq_setIntegral f (hvol_ne u), sub_self]

private theorem motherDetail_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    {u : List Bool} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ T.cellRegion u) :
    motherDetail f T u x = 0 := by
  rw [motherDetail_apply,
    detailWavelet_eq_zero_of_notMem f T (u := false :: u)
      (fun h ↦ hx (cellRegion_append_subset T [false] u h)),
    detailWavelet_eq_zero_of_notMem f T (u := true :: u)
      (fun h ↦ hx (cellRegion_append_subset T [true] u h)), add_zero]

private theorem motherDetail_eq_of_mem_child {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    (b : Bool) (u : List Bool) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ T.cellRegion (b :: u)) :
    motherDetail f T u x = cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u) := by
  rw [motherDetail_apply]
  cases b
  · rw [detailWavelet_cons, detailWavelet_cons, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (T.disjoint_children u) hx), add_zero]
  · rw [detailWavelet_cons, detailWavelet_cons,
      Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (T.disjoint_children u).symm hx),
      Set.indicator_of_mem hx, zero_add]

private theorem prefix_trichotomy (A B : List Bool) (hne : A ≠ B) :
    (∃ (b : Bool) (q : List Bool), B = A ++ b :: q) ∨
    (∃ (b : Bool) (q : List Bool), A = B ++ b :: q) ∨
    (∃ (w q₁ q₂ : List Bool) (b₁ b₂ : Bool),
      b₁ ≠ b₂ ∧ A = w ++ b₁ :: q₁ ∧ B = w ++ b₂ :: q₂) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact absurd rfl hne
    | cons b q => exact Or.inl ⟨b, q, rfl⟩
  | cons a A' ih =>
    cases B with
    | nil => exact Or.inr (Or.inl ⟨a, A', rfl⟩)
    | cons b B' =>
      by_cases hab : a = b
      · subst hab
        rcases ih B' (fun h ↦ hne (congrArg (a :: ·) h)) with
          ⟨c, q, hB'⟩ | ⟨c, q, hA'⟩ | ⟨w, q₁, q₂, b₁, b₂, hb, hA', hB'⟩
        · exact Or.inl ⟨c, q, by simp [hB']⟩
        · exact Or.inr (Or.inl ⟨c, q, by simp [hA']⟩)
        · exact Or.inr (Or.inr ⟨a :: w, q₁, q₂, b₁, b₂, hb, by simp [hA'], by simp [hB']⟩)
      · exact Or.inr (Or.inr ⟨[], A', B', a, b, hab, rfl, rfl⟩)

private theorem suffix_trichotomy {u v : List Bool} (hne : u ≠ v) :
    (∃ (p : List Bool) (b : Bool), v = p ++ b :: u) ∨
    (∃ (p : List Bool) (b : Bool), u = p ++ b :: v) ∨
    (∃ (w p₁ p₂ : List Bool) (b₁ b₂ : Bool),
      b₁ ≠ b₂ ∧ u = p₁ ++ b₁ :: w ∧ v = p₂ ++ b₂ :: w) := by
  rcases prefix_trichotomy u.reverse v.reverse (fun h ↦ hne (List.reverse_injective h)) with
    ⟨b, q, hB⟩ | ⟨b, q, hA⟩ | ⟨w, q₁, q₂, b₁, b₂, hb, hA, hB⟩
  · exact Or.inl ⟨q.reverse, b,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hB⟩
  · exact Or.inr (Or.inl ⟨q.reverse, b,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hA⟩)
  · exact Or.inr (Or.inr ⟨w.reverse, q₁.reverse, q₂.reverse, b₁, b₂, hb,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hA,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hB⟩)

private theorem integral_inner_motherDetail_of_descendant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (hf : IntegrableOn f T.root volume) (u p : List Bool) (b : Bool) :
    ∫ x, ⟪motherDetail f T u x, motherDetail f T (p ++ b :: u) x⟫ = 0 := by
  let c : E := cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u)
  have hpt : ∀ x, ⟪motherDetail f T u x, motherDetail f T (p ++ b :: u) x⟫ =
      (innerSL ℝ c) (motherDetail f T (p ++ b :: u) x) := fun x ↦ by
    change _ = ⟪c, motherDetail f T (p ++ b :: u) x⟫
    by_cases hx : x ∈ T.cellRegion (p ++ b :: u)
    · rw [motherDetail_eq_of_mem_child f T b u (cellRegion_append_subset T p (b :: u) hx)]
    · rw [motherDetail_eq_zero_of_notMem f T hx, inner_zero_right, inner_zero_right]
  simp_rw [hpt]
  rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ c)
    (integrable_motherDetail f hroot hvol (p ++ b :: u)),
    integral_motherDetail_eq_zero hroot hvol hf, map_zero]

/-- Orthogonality of `fatherWavelet` and `motherDetail` at every node `u : List Bool`. -/
theorem integral_inner_fatherWavelet_motherDetail_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (hf : IntegrableOn f T.root volume) (u : List Bool) :
    ∫ x, ⟪fatherWavelet f T x, motherDetail f T u x⟫ = 0 := by
  let c : E := cellMean f T.root
  have hpt : ∀ x, ⟪fatherWavelet f T x, motherDetail f T u x⟫ =
      (innerSL ℝ c) (motherDetail f T u x) := fun x ↦ by
    change _ = ⟪c, motherDetail f T u x⟫
    by_cases hx : x ∈ T.root
    · rw [fatherWavelet_apply, Set.indicator_of_mem hx]
    · rw [motherDetail_eq_zero_of_notMem f T (fun h ↦ hx (T.cellRegion_subset_root u h)),
        inner_zero_right, inner_zero_right]
  simp_rw [hpt]
  rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ c)
    (integrable_motherDetail f hroot hvol u),
    integral_motherDetail_eq_zero hroot hvol hf, map_zero]

/-- Full multiscale $L^2$ orthogonality of `motherDetail`: for any two distinct tree nodes
`u ≠ v : List Bool` (across arbitrary depths), `motherDetail f T u` and `motherDetail f T v` are
orthogonal in $L^2(\mathbb{R}^n; E)$. -/
theorem integral_inner_motherDetail_eq_zero_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin n) → E}
    {T : BinaryPartitionTree n} (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (hf : IntegrableOn f T.root volume) {u v : List Bool} (hne : u ≠ v) :
    ∫ x, ⟪motherDetail f T u x, motherDetail f T v x⟫ = 0 := by
  rcases suffix_trichotomy hne with
    ⟨p, b, rfl⟩ | ⟨p, b, rfl⟩ | ⟨w, p₁, p₂, b₁, b₂, hb, rfl, rfl⟩
  · exact integral_inner_motherDetail_of_descendant hroot hvol hf u p b
  · have hcomm : (fun x ↦ ⟪motherDetail f T (p ++ b :: v) x, motherDetail f T v x⟫) =
        fun x ↦ ⟪motherDetail f T v x, motherDetail f T (p ++ b :: v) x⟫ :=
      funext fun _ ↦ real_inner_comm _ _
    rw [hcomm]
    exact integral_inner_motherDetail_of_descendant hroot hvol hf v p b
  · have hdisj_ch : Disjoint (T.cellRegion (b₁ :: w)) (T.cellRegion (b₂ :: w)) := by
      cases b₁ <;> cases b₂ <;>
        [exact absurd rfl hb; exact T.disjoint_children w;
         exact (T.disjoint_children w).symm; exact absurd rfl hb]
    have hdisj : Disjoint (T.cellRegion (p₁ ++ b₁ :: w)) (T.cellRegion (p₂ ++ b₂ :: w)) :=
      hdisj_ch.mono (cellRegion_append_subset T p₁ (b₁ :: w))
        (cellRegion_append_subset T p₂ (b₂ :: w))
    have hpt : ∀ x,
        ⟪motherDetail f T (p₁ ++ b₁ :: w) x, motherDetail f T (p₂ ++ b₂ :: w) x⟫ = 0 := fun x ↦ by
      by_cases hx : x ∈ T.cellRegion (p₁ ++ b₁ :: w)
      · rw [motherDetail_eq_zero_of_notMem f T (Disjoint.notMem_of_mem_left hdisj hx),
          inner_zero_right]
      · rw [motherDetail_eq_zero_of_notMem f T hx, inner_zero_left]
    simp_rw [hpt]; simp

end WaveletOrthogonality

/-! ### Section 3.3: Smoothness and Differentiability of Forest $\tau$-Sparsity on `(0, ∞)` -/

section ForestSparsityDifferentiability

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When all nonzero detail wavelet norms in each tree `F j` lie inside a finite set `s j`,
`forestTauSparsityReal f F τ` reduces for `0 < τ` to a finite real $\ell_\tau$-quasinorm. -/
theorem forestTauSparsityReal_eq_of_support_subset {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n} {τ : ℝ} (hτ : 0 < τ)
    (s : Fin J → Finset {u : List Bool // u ≠ []})
    (hs : ∀ (j : Fin J) (u : {u : List Bool // u ≠ []}),
      u ∉ s j → waveletL2Norm f (F j) u.1 = 0) :
    forestTauSparsityReal f F τ =
      (J : ℝ)⁻¹ * (∑ j : Fin J, ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ τ) ^ (1 / τ) := by
  rw [forestTauSparsityReal_def, forestTauSparsity_eq_double_sum hτ,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg J)]
  congr 1
  have htsum : ∀ j : Fin J,
      (∑' u : {u : List Bool // u ≠ []}, ENNReal.ofReal (waveletL2Norm f (F j) u.1) ^ τ) =
        ENNReal.ofReal (∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ τ) := fun j ↦ by
    rw [tsum_eq_sum (s := s j) fun u hu ↦ by
      rw [hs j u hu, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hτ]]
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦
      Real.rpow_nonneg (waveletL2Norm_nonneg f (F j) u.1) τ]
    exact Finset.sum_congr rfl fun u _ ↦
      ENNReal.ofReal_rpow_of_nonneg (waveletL2Norm_nonneg f (F j) u.1) hτ.le
  simp_rw [htsum]
  have hsum_nn : ∀ j : Fin J, 0 ≤ ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ τ := fun j ↦
    Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (waveletL2Norm_nonneg f (F j) u.1) τ
  have htot_nn : 0 ≤ ∑ j : Fin J, ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ τ :=
    Finset.sum_nonneg fun j _ ↦ hsum_nn j
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hsum_nn j,
    ENNReal.ofReal_rpow_of_nonneg htot_nn (one_div_nonneg.mpr hτ.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg htot_nn (1 / τ))]

/-- For any forest `F` whose trees each have finitely many nonzero geometric wavelet norms, the
real-valued forest $\tau$-sparsity `forestTauSparsityReal f F` is $C^\infty$ at every `τ > 0`. -/
theorem contDiffAt_forestTauSparsityReal_of_finite_support
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite)
    {τ : ℝ} (hτ : 0 < τ) :
    ContDiffAt ℝ ∞ (forestTauSparsityReal f F) τ := by
  let s : Fin J → Finset {u : List Bool // u ≠ []} := fun j ↦ (hS j).toFinset
  have hs_zero : ∀ (j : Fin J) (u : {u : List Bool // u ≠ []}),
      u ∉ s j → waveletL2Norm f (F j) u.1 = 0 := fun j u hu ↦
    by_contra fun hne ↦ hu ((hS j).mem_toFinset.mpr hne)
  have hs_pos : ∀ (j : Fin J) {u : {u : List Bool // u ≠ []}},
      u ∈ s j → 0 < waveletL2Norm f (F j) u.1 := fun j {u} hu ↦
    lt_of_le_of_ne (waveletL2Norm_nonneg f (F j) u.1) ((hS j).mem_toFinset.mp hu).symm
  let g : ℝ → ℝ := fun x ↦ ∑ j : Fin J, ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ x
  by_cases hne : ∃ (j : Fin J) (u : {u : List Bool // u ≠ []}), waveletL2Norm f (F j) u.1 ≠ 0
  · have hg_smooth : ContDiff ℝ ∞ g := by
      refine ContDiff.sum fun j _ ↦ ContDiff.sum fun u hu ↦ ?_
      have hterm : (fun x : ℝ ↦ waveletL2Norm f (F j) u.1 ^ x) =
          fun x : ℝ ↦ Real.exp (Real.log (waveletL2Norm f (F j) u.1) * x) :=
        funext fun x ↦ Real.rpow_def_of_pos (hs_pos j hu) x
      rw [hterm]
      exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by
      rcases hne with ⟨j₀, u₀, hu₀⟩
      have hu₀_mem : u₀ ∈ s j₀ := (hS j₀).mem_toFinset.mpr hu₀
      have hle₁ : waveletL2Norm f (F j₀) u₀.1 ^ x ≤
          ∑ u ∈ s j₀, waveletL2Norm f (F j₀) u.1 ^ x :=
        Finset.single_le_sum (f := fun u ↦ waveletL2Norm f (F j₀) u.1 ^ x)
          (fun u _ ↦ Real.rpow_nonneg (waveletL2Norm_nonneg _ _ _) x) hu₀_mem
      have hle₂ : (∑ u ∈ s j₀, waveletL2Norm f (F j₀) u.1 ^ x) ≤ g x :=
        Finset.single_le_sum (f := fun j ↦ ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ x)
          (fun j _ ↦ Finset.sum_nonneg fun u _ ↦
            Real.rpow_nonneg (waveletL2Norm_nonneg _ _ _) x) (Finset.mem_univ j₀)
      exact (Real.rpow_pos_of_pos (hs_pos j₀ hu₀_mem) x).trans_le (hle₁.trans hle₂)
    let φ : ℝ → ℝ := fun x ↦ (J : ℝ)⁻¹ * Real.exp (Real.log (g x) * x⁻¹)
    have hφ_smooth : ContDiffAt ℝ ∞ φ τ :=
      contDiffAt_const.mul <| Real.contDiff_exp.contDiffAt.comp τ <|
        (hg_smooth.contDiffAt.log (hg_pos τ).ne').mul (contDiffAt_inv ℝ hτ.ne')
    have hev : forestTauSparsityReal f F =ᶠ[nhds τ] φ := by
      filter_upwards [Ioi_mem_nhds hτ] with x hx
      rw [forestTauSparsityReal_eq_of_support_subset hx s hs_zero]
      change (J : ℝ)⁻¹ * g x ^ (1 / x) = (J : ℝ)⁻¹ * Real.exp (Real.log (g x) * x⁻¹)
      rw [one_div, Real.rpow_def_of_pos (hg_pos x)]
    exact hφ_smooth.congr_of_eventuallyEq hev
  · push Not at hne
    have hev : forestTauSparsityReal f F =ᶠ[nhds τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hτ] with x hx
      rw [forestTauSparsityReal_eq_of_support_subset hx s hs_zero]
      have hzero_sum : (∑ j : Fin J, ∑ u ∈ s j, waveletL2Norm f (F j) u.1 ^ x) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun u _ ↦ by
          rw [hne j u, Real.zero_rpow hx.ne']
      rw [hzero_sum, Real.zero_rpow (one_div_ne_zero hx.ne'), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- For any forest `F` whose trees each have finitely many nonzero geometric wavelet norms,
`forestTauSparsityReal f F` is differentiable at every `τ > 0`. -/
theorem differentiableAt_forestTauSparsityReal_of_finite_support
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite)
    {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableAt ℝ (forestTauSparsityReal f F) τ :=
  (contDiffAt_forestTauSparsityReal_of_finite_support hS hτ).differentiableAt (by simp)

/-- For any finite-support forest `F`, `forestTauSparsityReal f F` is $C^\infty$ on `(0, ∞)`. -/
theorem contDiffOn_forestTauSparsityReal_of_finite_support
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite) :
    ContDiffOn ℝ ∞ (forestTauSparsityReal f F) (Ioi 0) :=
  fun _ hτ ↦ (contDiffAt_forestTauSparsityReal_of_finite_support hS hτ).contDiffWithinAt

/-- For any finite-support forest `F`, the derivative-angle curve
`θ(τ) = arctan(N'_τ(τ))` (`tauSparsityAngle f F`) is differentiable at every `τ > 0`. -/
theorem differentiableAt_tauSparsityAngle_of_finite_support
    {f : EuclideanSpace ℝ (Fin n) → E} {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hS : ∀ j : Fin J, {u : {u : List Bool // u ≠ []} | waveletL2Norm f (F j) u.1 ≠ 0}.Finite)
    {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableAt ℝ (tauSparsityAngle f F) τ := by
  have hderiv_diff : DifferentiableAt ℝ (tauSparsityDeriv f F) τ := by
    rw [show tauSparsityDeriv f F = deriv (forestTauSparsityReal f F) from
      funext (tauSparsityDeriv_def f F)]
    exact ((contDiffAt_forestTauSparsityReal_of_finite_support hS hτ).derivWithin
      (m := ∞) (by simp)).differentiableAt (by simp)
  rw [show tauSparsityAngle f F = fun x ↦ Real.arctan (tauSparsityDeriv f F x) from
    funext (tauSparsityAngle_def f F)]
  exact hderiv_diff.arctan

end ForestSparsityDifferentiability

end Papers.arxiv_2105_06849
