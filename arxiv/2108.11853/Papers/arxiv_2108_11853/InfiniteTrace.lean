module

/-
Source paper attribution (adapted work):
  Title: Lower bounds for integration and recovery in L_2
  Authors: Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral
  Source: arXiv:2108.11853v2, https://arxiv.org/abs/2108.11853v2
    (Journal of Complexity 72 (2022), 101662, DOI: 10.1016/j.jco.2022.101662)
  Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided without warranties of any kind; see Section 5 of CC BY 4.0.
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
  Non-endorsement: Nothing herein constitutes or implies endorsement by the original authors.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2108_11853.RecoverySetup

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Arbitrarily Slow Sampling and Quadrature Decay in Infinite-Trace RKHS

This module establishes the infinite-trace lower bounds for weighted $L_2$-integration and
$L_2$-sampling recovery in reproducing kernel Hilbert spaces:

1. **Orthonormal-feature sequence RKHS machinery** (`Papers.arxiv_2108_11853.OrthoFeatureRKHS`,
   `Papers.arxiv_2108_11853.toLpCLM_injective_count`): Hilbert spaces of functions on discrete
   domains $D$ built from an orthonormal system in $L_2(D, \mathrm{count})$ and positive bounded
   singular weights.
2. **Finite binary Walsh-Hadamard RKHS lower bound** (`Papers.arxiv_2108_11853.binEquiv`,
   `Papers.arxiv_2108_11853.walshVec`, `Papers.arxiv_2108_11853.WalshRKHS`,
   `Papers.arxiv_2108_11853.exists_finite_rkhs_intQuadError_ge`): for $\sigma \notin \ell_2$,
   $n_0 \in \mathbb{N}$, and $\varepsilon > 0$, existence of $H \subset \ell_2^m$ ($m = 2^d$) and
   unit $h \in \ell_2^m$ with $a_n(H, \ell_2^m) = \sigma_n$ ($n < m$) and
   $e_{n_0}(H, \mathrm{INT}_h) \ge (1 - \varepsilon)\sigma_0$.
3. **Infinite-dimensional sequence extension on $\mathbb{N}$**
   (`Papers.arxiv_2108_11853.BlockTailRKHS`,
   `Papers.arxiv_2108_11853.exists_nat_rkhs_intQuadError_ge`): extending the Walsh block by an
   orthogonal diagonal tail yields $a_n(H, \ell_2(\mathbb{N})) = \sigma_n$ for all
   $n \in \mathbb{N}$ while preserving the quadrature lower bound at $n_0$.
4. **Uniform eventual lower bounds for infinite-trace RKHS** (`Papers.arxiv_2108_11853.partEnum`,
   `Papers.arxiv_2108_11853.exists_nat_rkhs_eventually_intQuadError_ge`,
   `Papers.arxiv_2108_11853.exists_nat_rkhs_frequently_samplingNumber_ge`,
   `Papers.arxiv_2108_11853.exists_compact_nat_rkhs_eventually_samplingNumber_ge`,
   `Papers.arxiv_2108_11853.infinite_trace_harmonic_log_witness`): gluing block-tail spaces across
   a dyadic partition of $\mathbb{N}$ yields $a_n(H, \ell_2) = \sigma_n$ for all $n$ and
   $g_n(H, \ell_2) \ge e_n(H, \mathrm{INT}_h) \ge \tau_n$ eventually, together with compact and
   harmonic-logarithmic specializations.

## Main declarations

* `Papers.arxiv_2108_11853.toLpCLM_injective_count`, `Papers.arxiv_2108_11853.OrthoFeatureRKHS`
* `Papers.arxiv_2108_11853.binEquiv`, `Papers.arxiv_2108_11853.walshVec`,
  `Papers.arxiv_2108_11853.WalshRKHS`, `Papers.arxiv_2108_11853.exists_finite_rkhs_intQuadError_ge`
* `Papers.arxiv_2108_11853.BlockTailRKHS`, `Papers.arxiv_2108_11853.exists_nat_rkhs_intQuadError_ge`
* `Papers.arxiv_2108_11853.partEnum`,
  `Papers.arxiv_2108_11853.exists_nat_rkhs_eventually_intQuadError_ge`,
  `Papers.arxiv_2108_11853.exists_nat_rkhs_frequently_samplingNumber_ge`,
  `Papers.arxiv_2108_11853.exists_compact_nat_rkhs_eventually_samplingNumber_ge`,
  `Papers.arxiv_2108_11853.infinite_trace_harmonic_log_witness`

## Source correspondence

* `main.tex` (`arXiv:2108.11853v2`):
  - Lines 388–402 (compact infinite-trace theorem and harmonic-logarithmic illustration):
    `Papers.arxiv_2108_11853.exists_compact_nat_rkhs_eventually_samplingNumber_ge`,
    `Papers.arxiv_2108_11853.infinite_trace_harmonic_log_witness`.
  - Lines 1185–1196 (`\label{lem:HNV}`): `Papers.arxiv_2108_11853.binEquiv`,
    `Papers.arxiv_2108_11853.walshVec`, `Papers.arxiv_2108_11853.WalshRKHS`,
    `Papers.arxiv_2108_11853.exists_finite_rkhs_intQuadError_ge`.
  - Lines 1213–1223 (`[HNV08]` subsequence theorem):
    `Papers.arxiv_2108_11853.exists_nat_rkhs_frequently_samplingNumber_ge`.
  - Lines 1246–1258 (`\label{thm:infinite}`):
    `Papers.arxiv_2108_11853.exists_nat_rkhs_eventually_intQuadError_ge`.
  - Lines 1262–1285 (`\label{lem:HNVmod}`): `Papers.arxiv_2108_11853.BlockTailRKHS`,
    `Papers.arxiv_2108_11853.exists_nat_rkhs_intQuadError_ge`.
  - Lines 1288–1340 (dyadic partition $I_j$ and direct sum): `Papers.arxiv_2108_11853.partEnum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace TopologicalSpace _root_.RKHS
open scoped NNReal ENNReal InnerProductSpace Topology lp

/-! ### 1. Non-square-summable antitone sequences and quadrature zero-extensions -/

private lemma pos_of_antitone_not_summable_sq {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2) (n : ℕ) : 0 < σ n := by
  refine lt_of_le_of_ne (hσ_nn n) fun h0 ↦ hσ_not_l2
    (summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_)
  have hzero : σ k = 0 := le_antisymm
    ((hσ_anti (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).trans h0.symm.le) (hσ_nn k)
  simp [hzero]

private lemma decreasingRearrangement_eq_of_antitone {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (n : ℕ) : TauCeti.decreasingRearrangement σ n = σ n :=
  le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (hσ_nn n) (s := Finset.range n) (by simp)
      fun k hk ↦ hσ_anti (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)))
    (TauCeti.le_decreasingRearrangement ⟨σ 0, by rintro _ ⟨k, rfl⟩; exact hσ_anti (Nat.zero_le k)⟩
      (s := Finset.range (n + 1)) (by simp) fun k hk ↦
      hσ_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- On any measurable domain equipped with counting measure, the natural embedding
`toLpCLM 𝕜 H D Measure.count` of an embedded RKHS is injective. -/
theorem toLpCLM_injective_count {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace D]
    [RKHS 𝕜 H D 𝕜] [IsEmbeddedRKHS 𝕜 H D Measure.count] :
    Function.Injective (toLpCLM 𝕜 H D Measure.count) := fun f g hfg ↦
  RKHS.ext (Measure.ae_count_iff.mp
    ((coeFn_toLpCLM 𝕜 H D Measure.count f).symm.trans (hfg ▸ coeFn_toLpCLM 𝕜 H D Measure.count g)))

private lemma quadError_le_of_extension_along {𝕜 D₁ D₂ H₁ H₂ : Type*} [RCLike 𝕜] [Nonempty D₁]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ D₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ D₂ 𝕜]
    (φ : D₁ → D₂) {J : H₁ →L[𝕜] H₂} (hJ_norm : ‖J‖ ≤ 1)
    (hJ_in : ∀ (f : H₁) (y : D₁), J f (φ y) = f y)
    (hJ_out : ∀ (f : H₁) (x : D₂), x ∉ Set.range φ → J f x = 0) (I : H₂ →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H₁ D₁ (I.comp J) n ≤ quadError 𝕜 H₂ D₂ I n := by
  classical
  let y₀ : D₁ := Classical.arbitrary D₁
  let _ : Nonempty ((Fin n → D₂) × (Fin n → 𝕜)) := ⟨(fun _ ↦ φ y₀, 0)⟩
  rw [quadError_def 𝕜 H₂ D₂ I n]; refine le_ciInf fun p ↦ ?_
  let y' : Fin n → D₁ := fun i ↦ if hx : p.1 i ∈ Set.range φ then hx.choose else y₀
  let w' : Fin n → 𝕜 := fun i ↦ if p.1 i ∈ Set.range φ then p.2 i else 0
  have hq : quadRuleCLM 𝕜 H₁ y' w' = (quadRuleCLM 𝕜 H₂ p.1 p.2).comp J := by
    ext1 f; rw [quadRuleCLM_apply, ContinuousLinearMap.comp_apply, quadRuleCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : p.1 i ∈ Set.range φ
    · simp only [y', w', hx, ↓reduceDIte, ↓reduceIte, ← hJ_in f hx.choose, hx.choose_spec]
    · simp only [w', hx, ↓reduceIte, zero_mul, hJ_out f (p.1 i) hx, mul_zero]
  calc quadError 𝕜 H₁ D₁ (I.comp J) n
      ≤ worstCaseQuadError (I.comp J) (quadRuleCLM 𝕜 H₁ y' w') :=
        quadError_le_worstCaseQuadError (I.comp J) y' w'
    _ = ‖(I - quadRuleCLM 𝕜 H₂ p.1 p.2).comp J‖ := by
        rw [worstCaseQuadError_def, hq, ← ContinuousLinearMap.sub_comp]
    _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * ‖J‖ := opNorm_comp_le _ _
    _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * 1 := mul_le_mul_of_nonneg_left hJ_norm (norm_nonneg _)
    _ = worstCaseQuadError I (quadRuleCLM 𝕜 H₂ p.1 p.2) := by rw [mul_one, worstCaseQuadError_def]

/-! ### 2. Counting-measure $L_2$ evaluations and orthonormal-feature RKHS -/

private lemma norm_sum_smul_hilbertBasis_sq {α ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (φ : α ↪ ι) (s : Finset α) (c : α → ℝ) :
    ‖∑ a ∈ s, c a • b (φ a)‖ ^ 2 = ∑ a ∈ s, (c a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [inner_sum, Finset.sum_eq_single a
    (fun a' _ ha' ↦ by
      rw [inner_smul_left, inner_smul_right,
        b.orthonormal.2 (fun heq ↦ ha' (φ.injective heq).symm)]; ring)
    (fun hnot ↦ (hnot ha).elim)]
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1,
    conj_trivial]; ring

/-- Continuous linear map evaluating elements of `Lp ℝ 2 Measure.count` at every point of `D`. -/
noncomputable def evalCountLpCLM (D : Type*) [MeasurableSpace D] [MeasurableSingletonClass D] :
    Lp ℝ 2 (Measure.count : Measure D) →L[ℝ] (D → ℝ) :=
  ContinuousLinearMap.pi fun x : D ↦
    innerSL ℝ (indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℝ))

@[simp]
theorem evalCountLpCLM_apply {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (g : Lp ℝ 2 (Measure.count : Measure D)) (x : D) : evalCountLpCLM D g x = (g : D → ℝ) x := by
  simp only [evalCountLpCLM, ContinuousLinearMap.pi_apply, innerSL_apply_apply]
  rw [L2.inner_indicatorConstLp_one (measurableSet_singleton x) (by simp) g,
    Measure.restrict_singleton, Measure.count_singleton, one_smul, integral_dirac]

/-- Pointwise evaluation `evalCountLpCLM D` is injective on `Lp ℝ 2 Measure.count`. -/
theorem evalCountLpCLM_injective (D : Type*) [MeasurableSpace D] [MeasurableSingletonClass D] :
    Function.Injective (evalCountLpCLM D) := fun _ _ h ↦
  Lp.ext_iff.mpr (Measure.ae_count_iff.mpr fun x ↦ by simpa using congrFun h x)

private lemma memLp_of_hasSum_sq {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {ψ : D → ℝ} (h : HasSum (fun x ↦ ψ x * ψ x) 1) : MemLp ψ 2 (Measure.count : Measure D) := by
  rw [memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable,
    integrable_count_iff]
  convert h.summable using 1; ext x
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, abs_of_nonneg (mul_self_nonneg (ψ x))]

/-- Lift a pointwise orthonormal family `Ψ : ι → D → ℝ` to `Lp ℝ 2 Measure.count`. -/
noncomputable def orthoToLp {ι D : Type*} [DecidableEq ι] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] {Ψ : ι → D → ℝ}
    (hΨ : ∀ i j, HasSum (fun x ↦ Ψ i x * Ψ j x) (if i = j then 1 else 0)) (i : ι) :
    Lp ℝ 2 (Measure.count : Measure D) :=
  (memLp_of_hasSum_sq (by simpa using hΨ i i)).toLp (Ψ i)

private lemma coeFn_orthoToLp {ι D : Type*} [DecidableEq ι] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] {Ψ : ι → D → ℝ}
    (hΨ : ∀ i j, HasSum (fun x ↦ Ψ i x * Ψ j x) (if i = j then 1 else 0)) (i : ι) (x : D) :
    (orthoToLp hΨ i : D → ℝ) x = Ψ i x := Measure.ae_count_iff.mp (MemLp.coeFn_toLp _) x

private lemma orthonormal_orthoToLp {ι D : Type*} [DecidableEq ι] [MeasurableSpace D]
    [DiscreteMeasurableSpace D] [Countable D] {Ψ : ι → D → ℝ}
    (hΨ : ∀ i j, HasSum (fun x ↦ Ψ i x * Ψ j x) (if i = j then 1 else 0)) :
    Orthonormal ℝ (orthoToLp hΨ) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [L2.inner_def, integral_countable (L2.integrable_inner (𝕜 := ℝ) _ _)]
  rw [show (fun x : D ↦ (Measure.count : Measure D).real {x} •
    ⟪(orthoToLp hΨ i : D → ℝ) x, (orthoToLp hΨ j : D → ℝ) x⟫_ℝ) = fun x ↦ Ψ i x * Ψ j x from
      funext fun x ↦ by simp [coeFn_orthoToLp, mul_comm], (hΨ i j).tsum_eq]

/-- Hilbert space of functions on `D` with coordinates in `ℓ²(ι, ℝ)` relative to an orthonormal
feature family `u : ι → Lp ℝ 2 (Measure.count : Measure D)` weighted by `σ : ι → ℝ`. -/
@[expose, nolint unusedArguments]
def OrthoFeatureRKHS {ι D : Type*} [MeasurableSpace D]
    (_u : ι → Lp ℝ 2 (Measure.count : Measure D)) (_σ : ι → ℝ) : Type _ := lp (fun _ : ι ↦ ℝ) 2

section OrthoFeatureRKHSInstances

variable {ι D : Type*} [MeasurableSpace D]
  {u : ι → Lp ℝ 2 (Measure.count : Measure D)} {σ : ι → ℝ}

/-- Underlying `ℓ²(ι, ℝ)` coordinate sequence of an element of `OrthoFeatureRKHS u σ`. -/
def OrthoFeatureRKHS.coord (f : OrthoFeatureRKHS u σ) : lp (fun _ : ι ↦ ℝ) 2 := f

/-- Normed additive group structure on `OrthoFeatureRKHS u σ`. -/
noncomputable instance : NormedAddCommGroup (OrthoFeatureRKHS u σ) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ι ↦ ℝ) 2))

/-- Real inner product space structure on `OrthoFeatureRKHS u σ`. -/
noncomputable instance : InnerProductSpace ℝ (OrthoFeatureRKHS u σ) :=
  inferInstanceAs (InnerProductSpace ℝ (lp (fun _ : ι ↦ ℝ) 2))

/-- Completeness of `OrthoFeatureRKHS u σ`. -/
instance : CompleteSpace (OrthoFeatureRKHS u σ) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ι ↦ ℝ) 2))

/-- Canonical Hilbert basis of `OrthoFeatureRKHS u σ` indexed by `ι`. -/
noncomputable def OrthoFeatureRKHS.hilbertBasis : HilbertBasis ι ℝ (OrthoFeatureRKHS u σ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ι ↦ ℝ) 2))

/-- Separability of `OrthoFeatureRKHS u σ` over a countable index type `ι`. -/
instance [Countable ι] : SeparableSpace (OrthoFeatureRKHS u σ) := by
  let b := OrthoFeatureRKHS.hilbertBasis (u := u) (σ := σ)
  let S : Set (OrthoFeatureRKHS u σ) := (Submodule.span ℝ (Set.range b) : Set _)
  have hsep : IsSeparable (closure S) := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
  have hd := congrArg SetLike.coe b.dense_span
  rw [Submodule.topologicalClosure_coe, Submodule.top_coe] at hd
  rw [show closure S = Set.univ from hd] at hsep; exact isSeparable_univ_iff.mp hsep

/-- Coordinatewise diagonal multiplier on `ℓ²(ι, ℝ)` for a bounded weight family. -/
noncomputable def scaleLpCLM (σ : ι → ℝ) (hσ_bdd : BddAbove (Set.range (|σ ·|))) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 := by
  let M : ℝ := max 0 hσ_bdd.some
  have hle (c : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
      ‖σ i * (c : ι → ℝ) i‖ ^ (2 : ℝ) ≤ M ^ 2 * ‖(c : ι → ℝ) i‖ ^ (2 : ℝ) := by
    have hM : |σ i| ≤ M := (hσ_bdd.choose_spec ⟨i, rfl⟩).trans (le_max_right _ _)
    simp only [Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM 2) (sq_nonneg _)
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hmem (c : lp (fun _ : ι ↦ ℝ) 2) : Memℓp (fun i ↦ σ i * c i) 2 :=
    memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ by simpa [ENNReal.toReal_ofNat] using hle c i)
      (((lp.memℓp c).summable h2).mul_left (M ^ 2)))
  let L : lp (fun _ : ι ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
    { toFun := fun c ↦ ⟨fun i ↦ σ i * c i, hmem c⟩
      map_add' := fun c d ↦ by ext i; exact mul_add (σ i) (c i) (d i)
      map_smul' := fun r c ↦ by ext i; exact mul_left_comm (σ i) r (c i) }
  refine L.mkContinuous M fun c ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_left _ _) (norm_nonneg c))).mp ?_
  have hL_sq : ‖L c‖ ^ 2 = ∑' i, ‖(L c : ι → ℝ) i‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 (L c)
  have hc_sq : ‖c‖ ^ 2 = ∑' i, ‖(c : ι → ℝ) i‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 c
  rw [mul_pow, hL_sq, hc_sq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (hle c)
    (by simpa [ENNReal.toReal_ofNat] using (lp.memℓp (L c)).summable h2)
    (by simpa [ENNReal.toReal_ofNat] using ((lp.memℓp c).summable h2).mul_left (M ^ 2))

@[simp]
theorem scaleLpCLM_apply (σ : ι → ℝ) (hσ_bdd : BddAbove (Set.range (|σ ·|)))
    (c : lp (fun _ : ι ↦ ℝ) 2) (i : ι) : (scaleLpCLM σ hσ_bdd c : ι → ℝ) i = σ i * c i := by rfl

/-- Boundedness of `|σ ·|` for a positive bounded-above family `σ`. -/
theorem bddAbove_abs_of_pos_bddAbove (hσ_pos : ∀ i, 0 < σ i) (hσ_bdd : BddAbove (Set.range σ)) :
    BddAbove (Set.range (|σ ·|)) := by
  obtain ⟨M, hM⟩ := hσ_bdd
  exact ⟨M, by rintro _ ⟨i, rfl⟩; dsimp only; rw [abs_of_pos (hσ_pos i)]; exact hM ⟨i, rfl⟩⟩

/-- Continuous linear map embedding `OrthoFeatureRKHS u σ` into `Lp ℝ 2 Measure.count`. -/
noncomputable def OrthoFeatureRKHS.embedLpCLM (hu : Orthonormal ℝ u)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_bdd : BddAbove (Set.range σ)) :
    OrthoFeatureRKHS u σ →L[ℝ] Lp ℝ 2 (Measure.count : Measure D) :=
  hu.orthogonalFamily.linearIsometry.toContinuousLinearMap.comp
    (scaleLpCLM σ (bddAbove_abs_of_pos_bddAbove hσ_pos hσ_bdd))

/-- `OrthoFeatureRKHS.embedLpCLM` is injective when all weights `σ i` are positive. -/
theorem OrthoFeatureRKHS.embedLpCLM_injective (hu : Orthonormal ℝ u)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_bdd : BddAbove (Set.range σ)) :
    Function.Injective (OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) hu hσ_pos hσ_bdd) :=
  fun f g hfg ↦ by
    have h1 := hu.orthogonalFamily.linearIsometry.injective hfg
    refine lp.ext (funext fun i ↦ ?_)
    have hi := congrArg (fun c : lp (fun _ : ι ↦ ℝ) 2 ↦ (c : ι → ℝ) i) h1
    change σ i * (f.coord : ι → ℝ) i = σ i * (g.coord : ι → ℝ) i at hi
    exact mul_left_cancel₀ (hσ_pos i).ne' hi

section WithFacts

variable [Fact (Orthonormal ℝ u)] [Fact (∀ i, 0 < σ i)] [Fact (BddAbove (Set.range σ))]
variable [MeasurableSingletonClass D]

/-- Reproducing kernel Hilbert space structure on `OrthoFeatureRKHS u σ` over `D`. -/
noncomputable instance : RKHS ℝ (OrthoFeatureRKHS u σ) D ℝ where
  coeCLM := (evalCountLpCLM D).comp
    (OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) Fact.out Fact.out Fact.out)
  coeCLM_injective := (evalCountLpCLM_injective D).comp
    (OrthoFeatureRKHS.embedLpCLM_injective Fact.out Fact.out Fact.out)

private lemma OrthoFeatureRKHS.coe_apply (f : OrthoFeatureRKHS u σ) (x : D) :
    (f : D → ℝ) x =
      (OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) Fact.out Fact.out Fact.out f : D → ℝ) x := by
  change (evalCountLpCLM D
    (OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) Fact.out Fact.out Fact.out f)) x = _
  rw [evalCountLpCLM_apply]

/-- `OrthoFeatureRKHS u σ` is naturally embedded in `L_2(D, Measure.count)`. -/
instance : IsEmbeddedRKHS ℝ (OrthoFeatureRKHS u σ) D Measure.count where
  memLp f := by
    rw [show (fun x ↦ (f : D → ℝ) x) =
      (OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) Fact.out Fact.out Fact.out f : D → ℝ) from
      funext (OrthoFeatureRKHS.coe_apply f)]
    exact Lp.memLp _

private lemma OrthoFeatureRKHS.toLpCLM_eq_embedLpCLM :
    toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count =
      OrthoFeatureRKHS.embedLpCLM (u := u) (σ := σ) Fact.out Fact.out Fact.out := by
  ext1 f; rw [Lp.ext_iff]
  filter_upwards [coeFn_toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count f] with x hx
  rw [hx, OrthoFeatureRKHS.coe_apply]

private lemma OrthoFeatureRKHS.toLpCLM_hilbertBasis (i : ι) :
    toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count (OrthoFeatureRKHS.hilbertBasis i) =
      σ i • u i := by
  classical
  let U := (Fact.out : Orthonormal ℝ u).orthogonalFamily.linearIsometry
  let bdd := bddAbove_abs_of_pos_bddAbove (σ := σ) Fact.out Fact.out
  rw [OrthoFeatureRKHS.toLpCLM_eq_embedLpCLM]
  have hsc : scaleLpCLM σ bdd (lp.single 2 i (1 : ℝ)) = lp.single 2 i (σ i) :=
    lp.ext (funext fun j ↦ by
      rw [scaleLpCLM_apply]; by_cases hji : j = i
      · subst hji; simp
      · simp [hji])
  change U (scaleLpCLM σ bdd (lp.single 2 i (1 : ℝ))) = σ i • u i
  rw [hsc, OrthogonalFamily.linearIsometry_apply_single]; rfl

private lemma OrthoFeatureRKHS.hilbertBasis_eval (i : ι) (x : D) :
    (OrthoFeatureRKHS.hilbertBasis (u := u) (σ := σ) i : OrthoFeatureRKHS u σ) x =
      σ i * (u i : D → ℝ) x :=
  Measure.ae_count_iff.mp
    ((coeFn_toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count
      (OrthoFeatureRKHS.hilbertBasis (u := u) (σ := σ) i)).symm.trans
      (OrthoFeatureRKHS.toLpCLM_hilbertBasis (u := u) (σ := σ) i ▸ Lp.coeFn_smul (σ i) (u i))) x

private lemma OrthoFeatureRKHS.approxNumber_eq_decreasingRearrangement (n : ℕ) :
    approxNumber ℝ (OrthoFeatureRKHS u σ) D Measure.count n =
      TauCeti.decreasingRearrangement σ n := by
  let b := OrthoFeatureRKHS.hilbertBasis (u := u) (σ := σ)
  have horth : Pairwise fun i j ↦
      ⟪toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count (b i),
        toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count (b j)⟫_ℝ = 0 := fun i j hij ↦ by
    change ⟪toLpCLM ℝ _ D Measure.count (b i), toLpCLM ℝ _ D Measure.count (b j)⟫_ℝ = 0
    rw [OrthoFeatureRKHS.toLpCLM_hilbertBasis, OrthoFeatureRKHS.toLpCLM_hilbertBasis,
      inner_smul_left, inner_smul_right, (Fact.out : Orthonormal ℝ u).2 hij]; simp
  have hnorm (i : ι) : ‖toLpCLM ℝ (OrthoFeatureRKHS u σ) D Measure.count (b i)‖ = σ i := by
    rw [OrthoFeatureRKHS.toLpCLM_hilbertBasis, norm_smul,
      Real.norm_of_nonneg ((Fact.out : ∀ k, 0 < σ k) i).le, (Fact.out : Orthonormal ℝ u).1 i,
      mul_one]
  rw [approxNumber_def, b.singularValue_eq_decreasingRearrangement horth n]; simp_rw [hnorm]

private lemma OrthoFeatureRKHS.intFunctional_basis (i : ι) (f : OrthoFeatureRKHS u σ) :
    intFunctional ℝ (OrthoFeatureRKHS u σ) D Measure.count (u i) f =
      σ i * (f.coord : ι → ℝ) i := by
  classical
  let U := (Fact.out : Orthonormal ℝ u).orthogonalFamily.linearIsometry
  let bdd := bddAbove_abs_of_pos_bddAbove (σ := σ) Fact.out Fact.out
  rw [intFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    OrthoFeatureRKHS.toLpCLM_eq_embedLpCLM]
  have hui : u i = U (lp.single 2 i (1 : ℝ)) := by
    dsimp only [U]; rw [OrthogonalFamily.linearIsometry_apply_single]; simp
  change ⟪u i, U (scaleLpCLM σ bdd f.coord)⟫_ℝ = _
  rw [hui, LinearIsometry.inner_map_map, lp.inner_single_left]; simp

end WithFacts

end OrthoFeatureRKHSInstances

/-! ### 3. Binary Walsh-Hadamard RKHS and finite-dimensional quadrature lower bound -/

section WalshHadamard

private lemma sum_zmod_two_pow_lt :
    ∀ (d : ℕ) (v : Fin d → ZMod 2), ∑ j : Fin d, (v j).val * 2 ^ j.1 < 2 ^ d
  | 0, _ => by simp
  | d + 1, v => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := sum_zmod_two_pow_lt d (fun j ↦ v j.castSucc)
    have hlast : (v (Fin.last d)).val * 2 ^ d ≤ 2 ^ d := by
      simpa using Nat.mul_le_mul_right (2 ^ d) (Nat.lt_succ_iff.mp (ZMod.val_lt (v (Fin.last d))))
    rw [pow_succ]; omega

private lemma sum_div_two_pow_mod_two :
    ∀ (d n : ℕ), (∑ j : Fin d, (n / 2 ^ j.1 % 2) * 2 ^ j.1) = n % 2 ^ d
  | 0, n => by simp [Nat.mod_one]
  | d + 1, n => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_div_two_pow_mod_two d n]
    let q := n / 2 ^ d; let r := n % 2 ^ d
    have hr : r < 2 ^ d := Nat.mod_lt n (Nat.two_pow_pos d)
    have hq2 : q % 2 ≤ 1 := by have := Nat.mod_lt q (by omega : 0 < 2); omega
    have hn_eq : r + q % 2 * 2 ^ d + 2 ^ (d + 1) * (q / 2) = n := by
      have h1 : 2 ^ d * (2 * (q / 2) + q % 2) + r = n := by
        rw [Nat.div_add_mod q 2]; exact Nat.div_add_mod n (2 ^ d)
      rw [pow_succ]; linarith
    have hlt2 : r + q % 2 * 2 ^ d < 2 ^ (d + 1) := by
      have hle : q % 2 * 2 ^ d ≤ 2 ^ d := by simpa using Nat.mul_le_mul_right (2 ^ d) hq2
      rw [pow_succ]; omega
    conv_rhs => rw [← hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

private lemma binEquiv_left_inv (d : ℕ) : Function.LeftInverse
    (fun v : Fin d → ZMod 2 ↦
      (⟨∑ j : Fin d, (v j).val * 2 ^ j.1, sum_zmod_two_pow_lt d v⟩ : Fin (2 ^ d)))
    (fun k : Fin (2 ^ d) ↦ fun j : Fin d ↦ ((k.1 / 2 ^ j.1 : ℕ) : ZMod 2)) := fun k ↦ by
  ext; simp only [ZMod.val_natCast, sum_div_two_pow_mod_two, Nat.mod_eq_of_lt k.2]

private lemma binEquiv_right_inv (d : ℕ) : Function.RightInverse
    (fun v : Fin d → ZMod 2 ↦
      (⟨∑ j : Fin d, (v j).val * 2 ^ j.1, sum_zmod_two_pow_lt d v⟩ : Fin (2 ^ d)))
    (fun k : Fin (2 ^ d) ↦ fun j : Fin d ↦ ((k.1 / 2 ^ j.1 : ℕ) : ZMod 2)) := by
  have hbij : Function.Bijective
      (fun k : Fin (2 ^ d) ↦ fun j : Fin d ↦ ((k.1 / 2 ^ j.1 : ℕ) : ZMod 2)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨(binEquiv_left_inv d).injective, by simp⟩
  intro v; obtain ⟨k, rfl⟩ := hbij.surjective v; rw [binEquiv_left_inv d k]

/-- Binary digit equivalence between `Fin (2 ^ d)` and `Fin d → ZMod 2`. -/
def binEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → ZMod 2) where
  toFun k j := ((k.1 / 2 ^ j.1 : ℕ) : ZMod 2)
  invFun v := ⟨∑ j : Fin d, (v j).val * 2 ^ j.1, sum_zmod_two_pow_lt d v⟩
  left_inv := binEquiv_left_inv d
  right_inv := binEquiv_right_inv d

@[simp, grind =]
theorem binEquiv_apply (d : ℕ) (k : Fin (2 ^ d)) (j : Fin d) :
    binEquiv d k j = ((k.1 / 2 ^ j.1 : ℕ) : ZMod 2) := by rfl

@[simp, grind =]
theorem binEquiv_symm_apply (d : ℕ) (v : Fin d → ZMod 2) :
    ((binEquiv d).symm v).1 = ∑ j : Fin d, (v j).val * 2 ^ j.1 := by rfl

@[simp]
theorem binEquiv_zero (d : ℕ) : binEquiv d (0 : Fin (2 ^ d)) = 0 := by
  ext j; simp [binEquiv_apply]

private lemma sum_fin_pad_nat {m n : ℕ} (hmn : m ≤ n) (F : Fin m → ℕ) :
    (∑ i : Fin n, if hi : i.1 < m then F ⟨i.1, hi⟩ else 0) = ∑ j : Fin m, F j := by
  induction hmn with
  | refl => exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  | @step k hmk ih => simp [Fin.sum_univ_castSucc, Nat.not_lt.mpr hmk, ih]

/-- For `t ≤ d`, `k.1 < 2 ^ t` holds iff all binary digits of `k` at positions `j ≥ t` vanish. -/
theorem val_lt_two_pow_iff_binEquiv_eq_zero {d t : ℕ} (htd : t ≤ d) (k : Fin (2 ^ d)) :
    k.1 < 2 ^ t ↔ ∀ j : Fin d, t ≤ j.1 → binEquiv d k j = 0 := by
  refine ⟨fun hk j hj ↦ by
    simp [binEquiv_apply, Nat.div_eq_of_lt (hk.trans_le (Nat.pow_le_pow_right (by omega) hj))],
    fun hzero ↦ ?_⟩
  have hsum : k.1 = ∑ j : Fin d, (binEquiv d k j).val * 2 ^ j.1 :=
    congrArg Fin.val ((binEquiv d).symm_apply_apply k).symm
  let u : Fin t → ZMod 2 := fun i ↦ binEquiv d k ⟨i.1, i.2.trans_le htd⟩
  have hsplit : (∑ j : Fin d, (binEquiv d k j).val * 2 ^ j.1) =
      ∑ j : Fin d, if hj : j.1 < t then (u ⟨j.1, hj⟩).val * 2 ^ j.1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j.1 < t
      · simp [hj, u]
      · simp [hj, hzero j (Nat.le_of_not_lt hj)]
  rw [hsum, hsplit, sum_fin_pad_nat htd fun i ↦ (u i).val * 2 ^ i.1]
  exact sum_zmod_two_pow_lt t u

/-- Normalized Walsh-Hadamard basis vectors on `Fin (2 ^ d)`. -/
noncomputable def walshVec (d : ℕ) (ξ x : Fin (2 ^ d)) : ℝ :=
  (Real.sqrt (2 ^ d : ℝ))⁻¹ * (-1 : ℝ) ^ (∑ j : Fin d, (binEquiv d ξ j * binEquiv d x j).val)

/-- Unfolding equation for `RKHS.walshVec`. -/
theorem walshVec_def (d : ℕ) (ξ x : Fin (2 ^ d)) :
    walshVec d ξ x = (Real.sqrt (2 ^ d : ℝ))⁻¹ *
      (-1 : ℝ) ^ (∑ j : Fin d, (binEquiv d ξ j * binEquiv d x j).val) := by rfl

@[simp]
theorem walshVec_zero (d : ℕ) (x : Fin (2 ^ d)) :
    walshVec d (0 : Fin (2 ^ d)) x = (Real.sqrt (2 ^ d : ℝ))⁻¹ := by simp [walshVec_def]

private def zmodTwoChar (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

private lemma zmodTwoChar_add (a b : ZMod 2) :
    zmodTwoChar (a + b) = zmodTwoChar a * zmodTwoChar b := by
  fin_cases a <;> fin_cases b
  · change (-1 : ℝ) ^ (0 : ℕ) = (-1 : ℝ) ^ (0 : ℕ) * (-1 : ℝ) ^ (0 : ℕ); norm_num
  · change (-1 : ℝ) ^ (1 : ℕ) = (-1 : ℝ) ^ (0 : ℕ) * (-1 : ℝ) ^ (1 : ℕ); norm_num
  · change (-1 : ℝ) ^ (1 : ℕ) = (-1 : ℝ) ^ (1 : ℕ) * (-1 : ℝ) ^ (0 : ℕ); norm_num
  · change (-1 : ℝ) ^ (0 : ℕ) = (-1 : ℝ) ^ (1 : ℕ) * (-1 : ℝ) ^ (1 : ℕ); norm_num

private lemma neg_one_pow_sum_val {d : ℕ} (f : Fin d → ZMod 2) :
    (-1 : ℝ) ^ (∑ j : Fin d, (f j).val) = zmodTwoChar (∑ j : Fin d, f j) := by
  have hmod (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]; rw [pow_add, pow_mul]; norm_num
  have hcast : ((∑ j : Fin d, (f j).val : ℕ) : ZMod 2) = ∑ j : Fin d, f j := by
    push_cast; exact Finset.sum_congr rfl fun j _ ↦ ZMod.natCast_zmod_val (f j)
  rw [hmod, ← ZMod.val_natCast (n := 2), hcast, zmodTwoChar]

private lemma zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma zmodTwo_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  simpa [add_assoc, zmodTwo_add_self] using congrArg (· + b) h

/-- Orthonormality of the Walsh-Hadamard vectors in `ℝ^{2^d}`. -/
theorem sum_walshVec_mul_walshVec (d : ℕ) (ξ ξ' : Fin (2 ^ d)) :
    (∑ x : Fin (2 ^ d), walshVec d ξ x * walshVec d ξ' x) = if ξ = ξ' then 1 else 0 := by
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hsqrt_sq : ((Real.sqrt (2 ^ d : ℝ))⁻¹) ^ 2 = (2 ^ d : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h2d_pos.le]
  let u : Fin d → ZMod 2 := binEquiv d ξ + binEquiv d ξ'
  have hterm (x : Fin (2 ^ d)) : walshVec d ξ x * walshVec d ξ' x =
      (2 ^ d : ℝ)⁻¹ * zmodTwoChar (∑ j : Fin d, u j * binEquiv d x j) := by
    rw [walshVec_def, walshVec_def, neg_one_pow_sum_val, neg_one_pow_sum_val]
    have hmul : zmodTwoChar (∑ j, binEquiv d ξ j * binEquiv d x j) *
        zmodTwoChar (∑ j, binEquiv d ξ' j * binEquiv d x j) =
        zmodTwoChar (∑ j, u j * binEquiv d x j) := by
      rw [← zmodTwoChar_add, ← Finset.sum_add_distrib]
      exact congrArg zmodTwoChar (Finset.sum_congr rfl fun j _ ↦ by simp [u, add_mul])
    calc ((Real.sqrt (2 ^ d : ℝ))⁻¹ * zmodTwoChar (∑ j, binEquiv d ξ j * binEquiv d x j)) *
          ((Real.sqrt (2 ^ d : ℝ))⁻¹ * zmodTwoChar (∑ j, binEquiv d ξ' j * binEquiv d x j))
        = ((Real.sqrt (2 ^ d : ℝ))⁻¹) ^ 2 *
            (zmodTwoChar (∑ j, binEquiv d ξ j * binEquiv d x j) *
              zmodTwoChar (∑ j, binEquiv d ξ' j * binEquiv d x j)) := by ring
      _ = (2 ^ d : ℝ)⁻¹ * zmodTwoChar (∑ j : Fin d, u j * binEquiv d x j) := by rw [hsqrt_sq, hmul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← (binEquiv d).symm.sum_comp
    (fun x : Fin (2 ^ d) ↦ zmodTwoChar (∑ j : Fin d, u j * binEquiv d x j))]
  simp only [Equiv.apply_symm_apply]
  split_ifs with hξ
  · subst hξ
    have hu0 : ∀ j : Fin d, u j = 0 := fun _ ↦ zmodTwo_add_self _
    have hz0 : zmodTwoChar 0 = 1 := rfl
    simp [hu0, hz0, h2d_pos.ne']
  · have hne : binEquiv d ξ ≠ binEquiv d ξ' := fun h ↦ hξ ((binEquiv d).injective h)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, u j₀ ≠ 0 := by
      by_contra! hall; exact hne (funext fun j ↦ zmodTwo_eq_of_add_eq_zero (hall j))
    have huj₀ : u j₀ = 1 := by
      generalize ha : u j₀ = a at hj₀ ⊢; fin_cases a <;> [contradiction; rfl]
    let S : ℝ := ∑ w : Fin d → ZMod 2, zmodTwoChar (∑ j : Fin d, u j * w j)
    suffices hS : S = 0 by change (2 ^ d : ℝ)⁻¹ * S = 0; rw [hS, mul_zero]
    let τ : (Fin d → ZMod 2) ≃ (Fin d → ZMod 2) := Equiv.addRight (Pi.single j₀ 1)
    have hz1 : zmodTwoChar 1 = -1 := by change (-1 : ℝ) ^ (1 : ℕ) = -1; norm_num
    have hflip : S = -S := by
      calc S = ∑ w : Fin d → ZMod 2, zmodTwoChar (∑ j : Fin d, u j * τ w j) :=
            (τ.sum_comp (fun w ↦ zmodTwoChar (∑ j : Fin d, u j * w j))).symm
        _ = ∑ w : Fin d → ZMod 2, -zmodTwoChar (∑ j : Fin d, u j * w j) :=
            Finset.sum_congr rfl fun w _ ↦ by
              have hsum_add : (∑ j : Fin d, u j * τ w j) = (∑ j : Fin d, u j * w j) + 1 := by
                simp only [τ, Equiv.coe_addRight, Pi.add_apply, mul_add, Finset.sum_add_distrib]
                congr 1; rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
                  (fun h ↦ (h (Finset.mem_univ j₀)).elim)]; simp [huj₀]
              rw [hsum_add, zmodTwoChar_add, hz1, mul_neg_one]
        _ = -S := Finset.sum_neg_distrib
              (f := fun w : Fin d → ZMod 2 ↦ zmodTwoChar (∑ j : Fin d, u j * w j))
    linarith

private lemma hasSum_walshVec (d : ℕ) (ξ ξ' : Fin (2 ^ d)) :
    HasSum (fun x : Fin (2 ^ d) ↦ walshVec d ξ x * walshVec d ξ' x) (if ξ = ξ' then 1 else 0) :=
  sum_walshVec_mul_walshVec d ξ ξ' ▸ hasSum_fintype _

/-- Walsh basis elements in `Lp ℝ 2 (Measure.count : Measure (Fin (2 ^ d)))`. -/
noncomputable def walshLpBasis (d : ℕ) :
    Fin (2 ^ d) → Lp ℝ 2 (Measure.count : Measure (Fin (2 ^ d))) := orthoToLp (hasSum_walshVec d)

/-- Automatic `Fact` wrapper for `orthonormal_orthoToLp (hasSum_walshVec d)`. -/
instance instFactOrthonormalWalshLpBasis (d : ℕ) : Fact (Orthonormal ℝ (walshLpBasis d)) :=
  ⟨orthonormal_orthoToLp (hasSum_walshVec d)⟩

/-- Every function on a finite index type has bounded-above range in `ℝ`. -/
local instance instFactBddAboveRangeOfFinite {ι : Type*} [Finite ι] (g : ι → ℝ) :
    Fact (BddAbove (Set.range g)) := ⟨(Set.finite_range g).bddAbove⟩

/-- Finite-dimensional binary Walsh-Hadamard RKHS on `Fin (2 ^ d)` with singular weights `σ`. -/
abbrev WalshRKHS (d : ℕ) (σ : ℕ → ℝ) : Type :=
  OrthoFeatureRKHS (walshLpBasis d) (fun k : Fin (2 ^ d) ↦ σ k.1)

private lemma walshRKHS_approxNumber {d : ℕ} {σ : ℕ → ℝ} [Fact (∀ k : Fin (2 ^ d), 0 < σ k.1)]
    (hσ_anti : Antitone σ) {n : ℕ} (hn : n < 2 ^ d) :
    approxNumber ℝ (WalshRKHS d σ) (Fin (2 ^ d)) Measure.count n = σ n := by
  rw [OrthoFeatureRKHS.approxNumber_eq_decreasingRearrangement]
  refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le
      (((Fact.out : ∀ k : Fin (2 ^ d), 0 < σ k.1) ⟨n, hn⟩).le)
      (s := Finset.univ.filter fun k : Fin (2 ^ d) ↦ k.1 < n)
      (by simp [Fin.card_filter_val_lt]) fun k hk ↦ ?_)
    (TauCeti.le_decreasingRearrangement Fact.out
      (s := Finset.univ.filter fun k : Fin (2 ^ d) ↦ k.1 < n + 1)
      (by rw [Fin.card_filter_val_lt]; omega) fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hσ_anti hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hσ_anti (Nat.lt_succ_iff.mp hk)

private theorem intQuadError_ge_of_walsh_embed {d : ℕ} {σ₁ σ₂ : ℕ → ℝ}
    {u₂ : ℕ → Lp ℝ 2 (Measure.count : Measure ℕ)}
    [Fact (∀ k : Fin (2 ^ d), 0 < σ₁ k.1)]
    [Fact (Orthonormal ℝ u₂)] [Fact (∀ j, 0 < σ₂ j)] [Fact (BddAbove (Set.range σ₂))]
    (φ : Fin (2 ^ d) ↪ ℕ) (hσ : ∀ k : Fin (2 ^ d), σ₂ (φ k) = σ₁ k.1)
    (hu_in : ∀ k y : Fin (2 ^ d), (u₂ (φ k) : ℕ → ℝ) (φ y) = walshVec d k y)
    (hu_out : ∀ (k : Fin (2 ^ d)) (x : ℕ), x ∉ Set.range φ → (u₂ (φ k) : ℕ → ℝ) x = 0)
    (h : Lp ℝ 2 (Measure.count : Measure ℕ)) {c : ℝ} (hc : 0 ≤ c)
    (hh0 : intFunctional ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h
      (OrthoFeatureRKHS.hilbertBasis (φ ⟨0, Nat.two_pow_pos d⟩)) = c * σ₁ 0)
    (hh_ne : ∀ k : Fin (2 ^ d), k ≠ ⟨0, Nat.two_pow_pos d⟩ →
      intFunctional ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h
        (OrthoFeatureRKHS.hilbertBasis (φ k)) = 0) (n : ℕ) :
    c * intQuadError ℝ (WalshRKHS d σ₁) (Fin (2 ^ d)) Measure.count
        (walshLpBasis d ⟨0, Nat.two_pow_pos d⟩) n ≤
      intQuadError ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h n := by
  let _ : Nonempty (Fin (2 ^ d)) := ⟨⟨0, Nat.two_pow_pos d⟩⟩
  let b₁ := OrthoFeatureRKHS.hilbertBasis (u := walshLpBasis d)
    (σ := fun k : Fin (2 ^ d) ↦ σ₁ k.1)
  let b₂ := OrthoFeatureRKHS.hilbertBasis (u := u₂) (σ := σ₂)
  let J : WalshRKHS d σ₁ →L[ℝ] OrthoFeatureRKHS u₂ σ₂ :=
    ∑ k : Fin (2 ^ d), (innerSL ℝ (b₁ k)).smulRight (b₂ (φ k))
  have hJ_apply (f : WalshRKHS d σ₁) : J f = ∑ k : Fin (2 ^ d), ⟪b₁ k, f⟫_ℝ • b₂ (φ k) := by
    simp [J]
  have hf_sum (f : WalshRKHS d σ₁) : f = ∑ k : Fin (2 ^ d), ⟪b₁ k, f⟫_ℝ • b₁ k := by
    have hrepr := (b₁.hasSum_repr f).unique (hasSum_fintype _)
    conv_lhs => rw [hrepr]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [b₁.repr_apply_apply]
  have hJ_norm : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun f ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖J f‖ ^ 2 = ∑ k : Fin (2 ^ d), ⟪b₁ k, f⟫_ℝ ^ 2 := by
      rw [hJ_apply f]; exact norm_sum_smul_hilbertBasis_sq b₂ φ Finset.univ fun k ↦ ⟪b₁ k, f⟫_ℝ
    have h2 : ‖f‖ ^ 2 = ∑ k : Fin (2 ^ d), ⟪b₁ k, f⟫_ℝ ^ 2 := by
      conv_lhs => rw [hf_sum f]
      exact norm_sum_smul_hilbertBasis_sq b₁ (.refl _) Finset.univ fun k ↦ ⟪b₁ k, f⟫_ℝ
    rw [h1, h2]
  have hJ_in (f : WalshRKHS d σ₁) (y : Fin (2 ^ d)) : J f (φ y) = f y := by
    rw [← eval_apply (φ y) (J f), hJ_apply, map_sum]
    conv_rhs => rw [hf_sum f, ← eval_apply y, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, eval_apply, eval_apply, smul_eq_mul, smul_eq_mul,
      OrthoFeatureRKHS.hilbertBasis_eval, OrthoFeatureRKHS.hilbertBasis_eval, hσ k, hu_in k y,
      walshLpBasis, coeFn_orthoToLp]
  have hJ_out (f : WalshRKHS d σ₁) (x : ℕ) (hx : x ∉ Set.range φ) : J f x = 0 := by
    rw [← eval_apply x (J f), hJ_apply, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, eval_apply, smul_eq_mul, OrthoFeatureRKHS.hilbertBasis_eval,
        hu_out k x hx, mul_zero, mul_zero]
  let k₀ : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
  have hint_comp : (intFunctional ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h).comp J =
      c • intFunctional ℝ (WalshRKHS d σ₁) (Fin (2 ^ d)) Measure.count (walshLpBasis d k₀) := by
    ext1 f; rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hJ_apply, map_sum,
      OrthoFeatureRKHS.intFunctional_basis, Finset.sum_eq_single k₀
        (fun k _ hk ↦ by rw [map_smul, smul_eq_mul, hh_ne k hk, mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_univ k₀)).elim)]
    rw [map_smul, smul_eq_mul, hh0, ← b₁.repr_apply_apply f k₀,
      show (b₁.repr f : Fin (2 ^ d) → ℝ) k₀ = (f.coord : Fin (2 ^ d) → ℝ) k₀ from rfl]
    dsimp only [k₀]; ring
  calc c * intQuadError ℝ (WalshRKHS d σ₁) (Fin (2 ^ d)) Measure.count (walshLpBasis d k₀) n
      = quadError ℝ (WalshRKHS d σ₁) (Fin (2 ^ d))
          ((intFunctional ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h).comp J) n := by
        rw [hint_comp, quadError_smul, Real.norm_of_nonneg hc, intQuadError_def]
    _ ≤ intQuadError ℝ (OrthoFeatureRKHS u₂ σ₂) ℕ Measure.count h n := by
        rw [intQuadError_def]; exact quadError_le_of_extension_along φ hJ_norm hJ_in hJ_out _ n

private lemma card_walsh_indistinguishable_ge {d n₀ s : ℕ} (hns : n₀ ≤ s) (hsd : s ≤ d)
    (S : Fin n₀ → Fin (2 ^ d)) :
    2 ^ (s - n₀) - 1 ≤ (Finset.univ.filter fun k : Fin (2 ^ d) ↦
      (k.1 ≠ 0 ∧ ∀ r : Fin n₀, walshVec d k (S r) = walshVec d ⟨0, Nat.two_pow_pos d⟩ (S r)) ∧
        k.1 < 2 ^ s).card := by
  classical
  let k₀ : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
  let zext (u : Fin s → ZMod 2) : Fin d → ZMod 2 := fun j ↦ if hj : j.1 < s then u ⟨j.1, hj⟩ else 0
  have hzext_inj : Function.Injective zext := fun u₁ u₂ h ↦
    funext fun i ↦ by simpa [zext, i.2] using congrFun h ⟨i.1, i.2.trans_le hsd⟩
  let Φ : (Fin s → ZMod 2) →+ (Fin n₀ → ZMod 2) :=
    { toFun := fun u r ↦ ∑ j : Fin d, zext u j * binEquiv d (S r) j
      map_zero' := by ext r; simp [zext]
      map_add' := fun u₁ u₂ ↦ by
        ext r; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < s <;> simp [zext, hj, add_mul] }
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
  simp only [Nat.card_eq_fintype_card] at hlag
  have hquot_le : Fintype.card ((Fin s → ZMod 2) ⧸ Φ.ker) ≤ 2 ^ n₀ := by
    simpa using Fintype.card_le_of_injective _
      (Subtype.val_injective.comp (QuotientAddGroup.rangeKerLift_injective Φ))
  have hdom_card : Fintype.card (Fin s → ZMod 2) = 2 ^ n₀ * 2 ^ (s - n₀) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rw [← pow_add, Nat.add_sub_of_le hns]
  have hker_ge : 2 ^ (s - n₀) ≤ Fintype.card Φ.ker := Nat.le_of_mul_le_mul_left
    (by rw [← hdom_card, hlag]; exact Nat.mul_le_mul_right _ hquot_le) (Nat.two_pow_pos n₀)
  let K_nz : Finset Φ.ker := Finset.univ.erase ⟨0, Φ.ker.zero_mem⟩
  let emb (u : Φ.ker) : Fin (2 ^ d) := (binEquiv d).symm (zext u.1)
  have hemb_inj : Function.Injective emb :=
    fun u₁ u₂ h ↦ Subtype.ext (hzext_inj ((binEquiv d).symm.injective h))
  have hsub : K_nz.image emb ⊆ Finset.univ.filter fun k : Fin (2 ^ d) ↦
      (k.1 ≠ 0 ∧ ∀ r : Fin n₀, walshVec d k (S r) = walshVec d k₀ (S r)) ∧ k.1 < 2 ^ s := by
    intro k hk; obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hk
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hu_mem).1 (Subtype.ext h0)
    have hk_bin : binEquiv d (emb u) = zext u.1 := (binEquiv d).apply_symm_apply _
    have hk_lt : (emb u).1 < 2 ^ s := (val_lt_two_pow_iff_binEquiv_eq_zero hsd _).mpr
      fun j hj ↦ by rw [hk_bin]; simp [zext, Nat.not_lt.mpr hj]
    have hk_nz : (emb u).1 ≠ 0 := fun h0 ↦ by
      have hz0 : zext u.1 = 0 := by
        rw [← hk_bin, show emb u = 0 from Fin.ext (h0.trans (Fin.val_zero (2 ^ d)).symm),
          binEquiv_zero]
      exact hu_ne (hzext_inj (hz0.trans (by ext j; simp [zext])))
    have hk_walsh (r : Fin n₀) : walshVec d (emb u) (S r) = walshVec d k₀ (S r) := by
      have hz0 : zmodTwoChar 0 = 1 := rfl
      have hker_r : (∑ j : Fin d, zext u.1 j * binEquiv d (S r) j) = 0 := congrFun u.2 r
      rw [walshVec_def, neg_one_pow_sum_val]; simp_rw [hk_bin]
      rw [hker_r, hz0, mul_one, show k₀ = 0 from Fin.mk_zero' (2 ^ d), walshVec_zero]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hk_nz, hk_walsh⟩, hk_lt⟩
  calc 2 ^ (s - n₀) - 1 ≤ Fintype.card Φ.ker - 1 := Nat.sub_le_sub_right hker_ge 1
    _ = (K_nz.image emb).card := by
        rw [Finset.card_image_of_injective K_nz hemb_inj,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    _ ≤ _ := Finset.card_le_card hsub

private lemma sum_stride_dyadic_Ico (f : ℕ → ℝ) (L : ℕ) :
    ∀ M : ℕ, (∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (2 ^ ((m + 1) * L)) (2 ^ ((m + 2) * L)), f j) =
      ∑ j ∈ Finset.Ico (2 ^ L) (2 ^ ((M + 1) * L)), f j
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_stride_dyadic_Ico f L M,
      Finset.sum_Ico_consecutive f (Nat.pow_le_pow_right (by omega) (by nlinarith))
        (Nat.pow_le_pow_right (by omega) (by nlinarith))]

private lemma walsh_kernel_weight_lower_bound {M n₀ : ℕ} {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (S : Fin n₀ → Fin (2 ^ ((M + 1) * (n₀ + 2)))) :
    ((2 : ℝ) ^ (2 * (n₀ + 2)))⁻¹ *
        (∑ j ∈ Finset.Ico (2 ^ (n₀ + 2)) (2 ^ ((M + 1) * (n₀ + 2))), (σ j) ^ 2) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ ((M + 1) * (n₀ + 2))) ↦
        k.1 ≠ 0 ∧ ∀ r : Fin n₀, walshVec ((M + 1) * (n₀ + 2)) k (S r) =
          walshVec ((M + 1) * (n₀ + 2)) ⟨0, Nat.two_pow_pos _⟩ (S r)), (σ k.1) ^ 2 := by
  classical
  let L : ℕ := n₀ + 2; let d : ℕ := (M + 1) * L; let k₀ : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
  let A := Finset.univ.filter fun k : Fin (2 ^ d) ↦
    k.1 ≠ 0 ∧ ∀ r : Fin n₀, walshVec d k (S r) = walshVec d k₀ (S r)
  let S_t (t : ℕ) := A.filter fun k ↦ k.1 < 2 ^ t; let w (j : ℕ) : ℝ := (σ j) ^ 2
  have hw_anti : Antitone w := fun _ _ hab ↦ pow_le_pow_left₀ (hσ_nn _) (hσ_anti hab) 2
  have hS0 : S_t 0 = ∅ := by ext k; simp [S_t, A]; omega
  have hS_mono {a b : ℕ} (hab : a ≤ b) : S_t a ⊆ S_t b := fun k hk ↦ by
    simp only [S_t, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans_le (Nat.pow_le_pow_right (by omega) hab)⟩
  have hshell_sum (K : ℕ) :
      (∑ m ∈ Finset.range K, ∑ k ∈ S_t ((m + 1) * L) \ S_t (m * L), w k.1) =
        ∑ k ∈ S_t (K * L), w k.1 := by
    induction K with
    | zero => simp [hS0]
    | succ K ih => rw [Finset.sum_range_succ, ih, add_comm,
        Finset.sum_sdiff (hS_mono (Nat.mul_le_mul_right L (Nat.le_succ K)))]
  have hW_shells :
      (∑ m ∈ Finset.range M, ∑ k ∈ S_t ((m + 1) * L) \ S_t (m * L), w k.1) ≤ ∑ k ∈ A, w k.1 := by
    rw [hshell_sum M]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun _ _ _ ↦ sq_nonneg _
  have hblock (m : ℕ) (hm : m ∈ Finset.range M) :
      (∑ j ∈ Finset.Ico (2 ^ ((m + 1) * L)) (2 ^ ((m + 2) * L)), w j) ≤
        (2 : ℝ) ^ (2 * L) * ∑ k ∈ S_t ((m + 1) * L) \ S_t (m * L), w k.1 := by
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hm1_le : (m + 1) * L ≤ d := Nat.mul_le_mul_right L (by omega)
    have hm_le : m * L ≤ d := Nat.mul_le_mul_right L (by omega)
    have hns_m : n₀ ≤ (m + 1) * L := by dsimp [L]; nlinarith
    have hlow_card : 2 ^ ((m + 1) * L - n₀) - 1 ≤ (S_t ((m + 1) * L)).card := by
      dsimp only [S_t, A]; rw [Finset.filter_filter]
      exact card_walsh_indistinguishable_ge hns_m hm1_le S
    have hup_card : (S_t (m * L)).card ≤ 2 ^ (m * L) := by
      have hsub : S_t (m * L) ⊆ Finset.univ.filter fun k : Fin (2 ^ d) ↦ k.1 < 2 ^ (m * L) :=
        fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      have hcard : (Finset.univ.filter fun k : Fin (2 ^ d) ↦ k.1 < 2 ^ (m * L)).card =
          2 ^ (m * L) := by
        rw [Fin.card_filter_val_lt]
        exact min_eq_right (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm_le)
      exact hcard ▸ Finset.card_le_card hsub
    have hsdiff_card : 2 ^ (m * L) ≤ (S_t ((m + 1) * L) \ S_t (m * L)).card := by
      rw [Finset.card_sdiff_of_subset (hS_mono (Nat.mul_le_mul_right L (by omega)))]
      have hexp : (m + 1) * L - n₀ = m * L + 2 := by dsimp [L]; ring_nf; omega
      have h4 : 4 * 2 ^ (m * L) - 1 ≤ (S_t ((m + 1) * L)).card := by
        rwa [hexp, show 2 ^ (m * L + 2) = 4 * 2 ^ (m * L) by ring] at hlow_card
      have hpos : 1 ≤ 2 ^ (m * L) := Nat.one_le_two_pow; omega
    have hsdiff_sum : (2 : ℝ) ^ (m * L) * w (2 ^ ((m + 1) * L)) ≤
        ∑ k ∈ S_t ((m + 1) * L) \ S_t (m * L), w k.1 := by
      calc (2 : ℝ) ^ (m * L) * w (2 ^ ((m + 1) * L))
          ≤ ((S_t ((m + 1) * L) \ S_t (m * L)).card : ℝ) * w (2 ^ ((m + 1) * L)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsdiff_card) (sq_nonneg _)
        _ = ∑ _k ∈ S_t ((m + 1) * L) \ S_t (m * L), w (2 ^ ((m + 1) * L)) := by simp
        _ ≤ ∑ k ∈ S_t ((m + 1) * L) \ S_t (m * L), w k.1 :=
            Finset.sum_le_sum fun k hk ↦
              hw_anti (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2.le
    have hIco_le : (∑ j ∈ Finset.Ico (2 ^ ((m + 1) * L)) (2 ^ ((m + 2) * L)), w j) ≤
        (2 : ℝ) ^ (2 * L) * ((2 : ℝ) ^ (m * L) * w (2 ^ ((m + 1) * L))) := by
      calc (∑ j ∈ Finset.Ico (2 ^ ((m + 1) * L)) (2 ^ ((m + 2) * L)), w j)
          ≤ ∑ _j ∈ Finset.Ico (2 ^ ((m + 1) * L)) (2 ^ ((m + 2) * L)), w (2 ^ ((m + 1) * L)) :=
            Finset.sum_le_sum fun j hj ↦ hw_anti (Finset.mem_Ico.mp hj).1
        _ = (((2 ^ ((m + 2) * L) - 2 ^ ((m + 1) * L) : ℕ) : ℝ)) * w (2 ^ ((m + 1) * L)) := by
            simp [Nat.card_Ico]
        _ ≤ ((2 ^ ((m + 2) * L) : ℕ) : ℝ) * w (2 ^ ((m + 1) * L)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (sq_nonneg _)
        _ = (2 : ℝ) ^ (2 * L) * ((2 : ℝ) ^ (m * L) * w (2 ^ ((m + 1) * L))) := by
            push_cast; rw [show (m + 2) * L = 2 * L + m * L by ring, pow_add, mul_assoc]
    exact hIco_le.trans (mul_le_mul_of_nonneg_left hsdiff_sum (by positivity))
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * L) := by positivity
  have htotal : (∑ j ∈ Finset.Ico (2 ^ L) (2 ^ d), w j) ≤ (2 : ℝ) ^ (2 * L) * ∑ k ∈ A, w k.1 := by
    rw [← sum_stride_dyadic_Ico w L M]
    exact (Finset.sum_le_sum hblock).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hW_shells h2pow_pos.le))
  calc ((2 : ℝ) ^ (2 * L))⁻¹ * ∑ j ∈ Finset.Ico (2 ^ L) (2 ^ d), w j
      ≤ ((2 : ℝ) ^ (2 * L))⁻¹ * ((2 : ℝ) ^ (2 * L) * ∑ k ∈ A, w k.1) :=
        mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr h2pow_pos.le)
    _ = ∑ k ∈ A, w k.1 := inv_mul_cancel_left₀ h2pow_pos.ne' _

private theorem exists_walshRKHS_intQuadError_ge {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2) (n₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ,
      let h : Lp ℝ 2 (Measure.count : Measure (Fin (2 ^ d))) :=
        walshLpBasis d ⟨0, Nat.two_pow_pos d⟩
      have : Fact (∀ k : Fin (2 ^ d), 0 < σ k.1) :=
        ⟨fun k ↦ pos_of_antitone_not_summable_sq hσ_nn hσ_anti hσ_not_l2 k.1⟩
      ‖h‖ = 1 ∧ (1 - ε) * σ 0 ≤
        intQuadError ℝ (WalshRKHS d σ) (Fin (2 ^ d)) Measure.count h n₀ := by
  classical
  have hσ_pos (n : ℕ) : 0 < σ n := pos_of_antitone_not_summable_sq hσ_nn hσ_anti hσ_not_l2 n
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, ?_⟩
    have : Fact (∀ k : Fin (2 ^ 0), 0 < σ k.1) := ⟨fun k ↦ hσ_pos k.1⟩
    refine ⟨(Fact.out : Orthonormal ℝ (walshLpBasis 0)).1 _, ?_⟩; rw [intQuadError_def]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε1) (hσ_nn 0)).trans
      (quadError_nonneg ℝ (WalshRKHS 0 σ) (Fin (2 ^ 0)) _ n₀)
  · have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hδ_pos : 0 < ((1 - ε) ^ 2)⁻¹ - 1 :=
      sub_pos.mpr ((one_lt_inv₀ (sq_pos_of_pos h1ε_pos)).mpr (by nlinarith))
    let δ_gap : ℝ := ((1 - ε) ^ 2)⁻¹ - 1; let Bnd : ℝ := (σ 0) ^ 2 / δ_gap + 1
    have hBnd_pos : 0 < Bnd := by positivity
    let L : ℕ := n₀ + 2
    have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (σ j) ^ 2) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun j ↦ sq_nonneg (σ j)).mp hσ_not_l2
    let target : ℝ := (2 : ℝ) ^ (2 * L) * Bnd + ∑ j ∈ Finset.range (2 ^ L), (σ j) ^ 2
    obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop target).exists
    let M : ℕ := max (2 ^ L) N; let d : ℕ := (M + 1) * L
    have htail_ge : (2 : ℝ) ^ (2 * L) * Bnd ≤ ∑ j ∈ Finset.Ico (2 ^ L) (2 ^ d), (σ j) ^ 2 := by
      have hMd : M ≤ d := by dsimp [d, L]; nlinarith
      have hM_le_2d : M ≤ 2 ^ d := hMd.trans Nat.lt_two_pow_self.le
      have hrange_le : target ≤ ∑ j ∈ Finset.range M, (σ j) ^ 2 := hN.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
          fun _ _ _ ↦ sq_nonneg _)
      have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ (σ j) ^ 2) (le_max_left (2 ^ L) N)
      have hIco_mono : (∑ j ∈ Finset.Ico (2 ^ L) M, (σ j) ^ 2) ≤
          ∑ j ∈ Finset.Ico (2 ^ L) (2 ^ d), (σ j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hM_le_2d)
          fun _ _ _ ↦ sq_nonneg _
      dsimp [target] at hrange_le; linarith
    refine ⟨d, ?_⟩
    let k₀ : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
    let h : Lp ℝ 2 (Measure.count : Measure (Fin (2 ^ d))) := walshLpBasis d k₀
    have : Fact (∀ k : Fin (2 ^ d), 0 < σ k.1) := ⟨fun k ↦ hσ_pos k.1⟩
    refine ⟨(Fact.out : Orthonormal ℝ (walshLpBasis d)).1 k₀, ?_⟩
    rw [intQuadError_def, quadError_def]
    let _ : Nonempty ((Fin n₀ → Fin (2 ^ d)) × (Fin n₀ → ℝ)) := ⟨(fun _ ↦ k₀, 0)⟩
    refine le_ciInf fun p ↦ ?_
    let S : Fin n₀ → Fin (2 ^ d) := p.1
    let A := Finset.univ.filter fun k : Fin (2 ^ d) ↦
      k.1 ≠ 0 ∧ ∀ r : Fin n₀, walshVec d k (S r) = walshVec d k₀ (S r)
    let W_A : ℝ := ∑ k ∈ A, (σ k.1) ^ 2
    have hW_ge_Bnd : Bnd ≤ W_A := by
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * L) := by positivity
      calc Bnd = ((2 : ℝ) ^ (2 * L))⁻¹ * ((2 : ℝ) ^ (2 * L) * Bnd) :=
            (inv_mul_cancel_left₀ h2pow_pos.ne' _).symm
        _ ≤ ((2 : ℝ) ^ (2 * L))⁻¹ * ∑ j ∈ Finset.Ico (2 ^ L) (2 ^ d), (σ j) ^ 2 :=
            mul_le_mul_of_nonneg_left htail_ge (inv_nonneg.mpr h2pow_pos.le)
        _ ≤ W_A := walsh_kernel_weight_lower_bound hσ_nn hσ_anti S
    have hW_pos : 0 < W_A := hBnd_pos.trans_le hW_ge_Bnd
    have hk₀_notMem : k₀ ∉ A := by simp [A, k₀]
    let b := OrthoFeatureRKHS.hilbertBasis (u := walshLpBasis d)
      (σ := fun k : Fin (2 ^ d) ↦ σ k.1)
    let coeff (k : Fin (2 ^ d)) : ℝ := if k = k₀ then 1 else -(σ 0 * σ k.1 / W_A)
    let f : WalshRKHS d σ := ∑ k ∈ insert k₀ A, coeff k • b k
    have hb_eval (k x : Fin (2 ^ d)) : (b k : WalshRKHS d σ) x = σ k.1 * walshVec d k x :=
      (OrthoFeatureRKHS.hilbertBasis_eval k x).trans (by rw [walshLpBasis, coeFn_orthoToLp])
    have hf_S (r : Fin n₀) : f (S r) = 0 := by
      rw [← eval_apply (S r) f, map_sum, Finset.sum_insert hk₀_notMem]
      simp only [coeff, ↓reduceIte, one_smul, eval_apply, hb_eval, k₀]
      have hsum_eq : (∑ k ∈ A,
          ((if k = ⟨0, Nat.two_pow_pos d⟩ then (1 : ℝ) else -(σ 0 * σ k.1 / W_A)) • b k) (S r)) =
          -(σ 0 / W_A * walshVec d ⟨0, Nat.two_pow_pos d⟩ (S r)) * W_A := by
        dsimp only [W_A]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ ⟨0, Nat.two_pow_pos d⟩ := fun h0 ↦
          (Finset.mem_filter.mp hk).2.1 (congrArg Fin.val h0)
        simp only [hne, ↓reduceIte, coe_smul, Pi.smul_apply, hb_eval, smul_eq_mul]
        rw [(Finset.mem_filter.mp hk).2.2 r]; ring
      rw [hsum_eq]; field_simp [hW_pos.ne']; ring
    have hquad_zero : quadRuleCLM ℝ (WalshRKHS d σ) S p.2 f = 0 := by
      rw [quadRuleCLM_apply]; simp [hf_S]
    have hint_b (k : Fin (2 ^ d)) :
        intFunctional ℝ (WalshRKHS d σ) (Fin (2 ^ d)) Measure.count h (b k) =
          if k = k₀ then σ 0 else 0 := by
      rw [OrthoFeatureRKHS.intFunctional_basis]
      have hcoord : ((b k).coord : Fin (2 ^ d) → ℝ) k₀ = if k = k₀ then 1 else 0 := by
        rw [show (b k).coord = lp.single 2 k (1 : ℝ) from b.repr_self k]
        by_cases hk : k = k₀ <;> simp [hk, eq_comm]
      rw [hcoord]; split_ifs <;> simp [k₀]
    have hint_f : intFunctional ℝ (WalshRKHS d σ) (Fin (2 ^ d)) Measure.count h f = σ 0 := by
      rw [map_sum, Finset.sum_insert hk₀_notMem]
      simp only [coeff, ↓reduceIte, one_smul, hint_b k₀]
      rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [map_smul, hint_b k, smul_eq_mul]
        simp [show k ≠ k₀ from fun h0 ↦ hk₀_notMem (h0 ▸ hk)], add_zero]
    have hnorm_sq : ‖f‖ ^ 2 = 1 + (σ 0) ^ 2 / W_A := by
      have h1 : ‖f‖ ^ 2 = ∑ k ∈ insert k₀ A, (coeff k) ^ 2 :=
        norm_sum_smul_hilbertBasis_sq b (.refl _) (insert k₀ A) coeff
      rw [h1, Finset.sum_insert hk₀_notMem]
      simp only [coeff, ↓reduceIte, one_pow]
      have hsum_A : (∑ k ∈ A, (if k = k₀ then (1 : ℝ) else -(σ 0 * σ k.1 / W_A)) ^ 2) =
          ((σ 0) ^ 2 / W_A ^ 2) * W_A := by
        dsimp only [W_A]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := fun h0 ↦ hk₀_notMem (h0 ▸ hk)
        simp only [hne, ↓reduceIte]; ring
      rw [hsum_A]; field_simp [hW_pos.ne']
    have hnorm_le : ‖f‖ ≤ (1 - ε)⁻¹ := by
      refine (sq_le_sq₀ (norm_nonneg f) (inv_nonneg.mpr h1ε_pos.le)).mp ?_
      rw [hnorm_sq, inv_pow]
      have h1 := div_le_div_of_nonneg_left (sq_nonneg (σ 0)) hBnd_pos hW_ge_Bnd
      have h2 : (σ 0) ^ 2 / Bnd ≤ δ_gap := (div_le_iff₀ hBnd_pos).mpr <| by
        calc (σ 0) ^ 2 = ((σ 0) ^ 2 / δ_gap) * δ_gap := (div_mul_cancel₀ _ hδ_pos.ne').symm
          _ ≤ Bnd * δ_gap := mul_le_mul_of_nonneg_right (by dsimp [Bnd]; linarith) hδ_pos.le
          _ = δ_gap * Bnd := mul_comm _ _
      dsimp [δ_gap] at h2; linarith
    rw [worstCaseQuadError_def]
    let D_op := intFunctional ℝ (WalshRKHS d σ) (Fin (2 ^ d)) Measure.count h -
      quadRuleCLM ℝ (WalshRKHS d σ) S p.2
    have hDf : ‖D_op f‖ = σ 0 := by
      rw [sub_apply, hint_f, hquad_zero, sub_zero, Real.norm_of_nonneg (hσ_nn 0)]
    have hle_op : σ 0 ≤ ‖D_op‖ * (1 - ε)⁻¹ :=
      hDf ▸ (D_op.le_opNorm f).trans (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
    calc (1 - ε) * σ 0 ≤ (1 - ε) * (‖D_op‖ * (1 - ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hle_op h1ε_pos.le
      _ = ‖D_op‖ := by field_simp [h1ε_pos.ne']

/-- For any nonnegative antitone sequence `σ : ℕ → ℝ` that is not square-summable, any sample
budget `n₀ : ℕ`, and any `ε > 0`, there exist `m > 0`, a finite-dimensional real RKHS `H` on
`Fin m` injectively embedded in `L_2(Fin m, Measure.count)`, and a unit vector `h` in
`L_2(Fin m, Measure.count)` whose initial `m` approximation numbers match `σ` and whose `n₀`-point
quadrature error for `INT_h` is at least `(1 - ε) * σ 0`. -/
theorem exists_finite_rkhs_intQuadError_ge {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2) (n₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin m) ℝ)
      (_ : IsEmbeddedRKHS ℝ H (Fin m) Measure.count)
      (h : Lp ℝ 2 (Measure.count : Measure (Fin m))),
      0 < m ∧ Function.Injective (toLpCLM ℝ H (Fin m) Measure.count) ∧ ‖h‖ = 1 ∧
        (∀ n < m, approxNumber ℝ H (Fin m) Measure.count n = σ n) ∧
        (1 - ε) * σ 0 ≤ intQuadError ℝ H (Fin m) Measure.count h n₀ := by
  obtain ⟨d, hh_norm, hquad⟩ := exists_walshRKHS_intQuadError_ge hσ_nn hσ_anti hσ_not_l2 n₀ hε
  have : Fact (∀ k : Fin (2 ^ d), 0 < σ k.1) :=
    ⟨fun k ↦ pos_of_antitone_not_summable_sq hσ_nn hσ_anti hσ_not_l2 k.1⟩
  exact ⟨2 ^ d, WalshRKHS d σ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, walshLpBasis d ⟨0, Nat.two_pow_pos d⟩, Nat.two_pow_pos d,
    toLpCLM_injective_count, hh_norm, fun _ hn ↦ walshRKHS_approxNumber hσ_anti hn, hquad⟩

end WalshHadamard

/-! ### 4. Block-tail RKHS on $\mathbb{N}$ and infinite-dimensional extension -/

section BlockTail

private noncomputable def blockTailVec (d r x : ℕ) : ℝ :=
  if hr : r < 2 ^ d then
    if hx : x < 2 ^ d then walshVec d ⟨r, hr⟩ ⟨x, hx⟩ else 0
  else if x = r then 1 else 0

private lemma hasSum_blockTailVec (d r₁ r₂ : ℕ) :
    HasSum (fun x : ℕ ↦ blockTailVec d r₁ x * blockTailVec d r₂ x) (if r₁ = r₂ then 1 else 0) := by
  have hcross {a b : ℕ} (ha : a < 2 ^ d) (hb : ¬ b < 2 ^ d) (x : ℕ) :
      blockTailVec d a x * blockTailVec d b x = 0 := by
    by_cases hx : x < 2 ^ d
    · simp [blockTailVec, ha, hb, hx, show x ≠ b by omega]
    · simp [blockTailVec, ha, hx]
  by_cases hr₁ : r₁ < 2 ^ d <;> by_cases hr₂ : r₂ < 2 ^ d
  · refine (Function.Injective.hasSum_iff (α := ℝ) (Fin.val_injective (n := 2 ^ d)) ?_).mp ?_
    · intro x hx; simp [blockTailVec, hr₁, hr₂, show ¬ x < 2 ^ d from fun h ↦ hx ⟨⟨x, h⟩, rfl⟩]
    · have hval : (if (⟨r₁, hr₁⟩ : Fin (2 ^ d)) = ⟨r₂, hr₂⟩ then (1 : ℝ) else 0) =
          if r₁ = r₂ then 1 else 0 := by simp [Fin.ext_iff]
      have hfun : ((fun x : ℕ ↦ blockTailVec d r₁ x * blockTailVec d r₂ x) ∘
          (Fin.val : Fin (2 ^ d) → ℕ)) =
          fun y : Fin (2 ^ d) ↦ walshVec d ⟨r₁, hr₁⟩ y * walshVec d ⟨r₂, hr₂⟩ y :=
        funext fun y ↦ by simp [blockTailVec, hr₁, hr₂, y.2]
      rw [← hval, hfun]; exact hasSum_walshVec d ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
  · simp only [show r₁ ≠ r₂ by omega, ↓reduceIte, hcross hr₁ hr₂]; exact hasSum_zero
  · simp only [show r₁ ≠ r₂ by omega, ↓reduceIte, mul_comm (blockTailVec d r₁ _), hcross hr₂ hr₁]
    exact hasSum_zero
  · by_cases heq : r₁ = r₂
    · subst heq; simp only [↓reduceIte]
      rw [show (fun x : ℕ ↦ blockTailVec d r₁ x * blockTailVec d r₁ x) =
        fun x ↦ if x = r₁ then (1 : ℝ) else 0 from funext fun x ↦ by
          by_cases hx : x = r₁ <;> simp [blockTailVec, hr₁, hx]]
      exact hasSum_ite_eq r₁ (1 : ℝ)
    · simp only [heq, ↓reduceIte]
      rw [show (fun x : ℕ ↦ blockTailVec d r₁ x * blockTailVec d r₂ x) = 0 from funext fun x ↦ by
        by_cases hx : x = r₁ <;> simp [blockTailVec, hr₁, hr₂, hx, heq]]
      exact hasSum_zero

/-- Orthonormal sequence in `L_2(ℕ, Measure.count)` combining the `2^d`-dimensional Walsh block
with the canonical tail basis on `{k : ℕ | 2^d ≤ k}`. -/
noncomputable def blockTailLpBasis (d : ℕ) : ℕ → Lp ℝ 2 (Measure.count : Measure ℕ) :=
  orthoToLp (hasSum_blockTailVec d)

/-- Automatic `Fact` wrapper for `orthonormal_orthoToLp (hasSum_blockTailVec d)`. -/
instance instFactOrthonormalBlockTailLpBasis (d : ℕ) :
    Fact (Orthonormal ℝ (blockTailLpBasis d)) := ⟨orthonormal_orthoToLp (hasSum_blockTailVec d)⟩

/-- Separable sequence RKHS on `ℕ` extending `WalshRKHS d σ` by an orthogonal diagonal tail. -/
abbrev BlockTailRKHS (d : ℕ) (σ : ℕ → ℝ) : Type := OrthoFeatureRKHS (blockTailLpBasis d) σ

/-- For any nonnegative antitone sequence `σ : ℕ → ℝ` that is not square-summable, any sample
budget `n₀ : ℕ`, and any `ε > 0`, there exist a separable real RKHS `H` on `ℕ` injectively
embedded in `L_2(ℕ, Measure.count)` and a unit vector `h` in `L_2(ℕ, Measure.count)` whose
approximation numbers equal `σ n` for all `n : ℕ` and whose `n₀`-point quadrature error for
`INT_h` is at least `(1 - ε) * σ 0`. -/
theorem exists_nat_rkhs_intQuadError_ge {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2) (n₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H ℕ ℝ)
      (_ : IsEmbeddedRKHS ℝ H ℕ Measure.count) (h : Lp ℝ 2 (Measure.count : Measure ℕ)),
      Function.Injective (toLpCLM ℝ H ℕ Measure.count) ∧ ‖h‖ = 1 ∧
        (∀ n : ℕ, approxNumber ℝ H ℕ Measure.count n = σ n) ∧
        (1 - ε) * σ 0 ≤ intQuadError ℝ H ℕ Measure.count h n₀ := by
  have hσ_pos (n : ℕ) : 0 < σ n := pos_of_antitone_not_summable_sq hσ_nn hσ_anti hσ_not_l2 n
  obtain ⟨d, _, hquad_fin⟩ := exists_walshRKHS_intQuadError_ge hσ_nn hσ_anti hσ_not_l2 n₀ hε
  have : Fact (∀ k : Fin (2 ^ d), 0 < σ k.1) := ⟨fun k ↦ hσ_pos k.1⟩
  have : Fact (BddAbove (Set.range fun k : Fin (2 ^ d) ↦ σ k.1)) :=
    ⟨(Set.finite_range _).bddAbove⟩
  have : Fact (∀ n, 0 < σ n) := ⟨hσ_pos⟩
  have : Fact (BddAbove (Set.range σ)) :=
    ⟨⟨σ 0, by rintro _ ⟨k, rfl⟩; exact hσ_anti (Nat.zero_le k)⟩⟩
  let b₂ := OrthoFeatureRKHS.hilbertBasis (u := blockTailLpBasis d) (σ := σ)
  have htrans := intQuadError_ge_of_walsh_embed (d := d) (σ₁ := σ) (σ₂ := σ)
    (u₂ := blockTailLpBasis d) ⟨Fin.val, Fin.val_injective⟩ (fun _ ↦ rfl)
    (fun k y ↦ by
      rw [Function.Embedding.coeFn_mk, blockTailLpBasis, coeFn_orthoToLp]
      simp [blockTailVec, k.2, y.2])
    (fun k x hx ↦ by
      rw [Function.Embedding.coeFn_mk, blockTailLpBasis, coeFn_orthoToLp]
      simp [blockTailVec, k.2, show ¬ x < 2 ^ d from fun hlt ↦ hx ⟨⟨x, hlt⟩, rfl⟩])
    (blockTailLpBasis d 0) zero_le_one
    (by
      rw [OrthoFeatureRKHS.intFunctional_basis, one_mul]
      have hr : (b₂ 0).coord = lp.single 2 (0 : ℕ) (1 : ℝ) := b₂.repr_self 0
      simp [b₂, hr])
    (fun k hk ↦ by
      rw [OrthoFeatureRKHS.intFunctional_basis]
      have hr : (b₂ k.1).coord = lp.single 2 k.1 (1 : ℝ) := b₂.repr_self k.1
      simp [b₂, hr, show (0 : ℕ) ≠ k.1 from fun h0 ↦ hk (Fin.ext h0.symm)]) n₀
  rw [one_mul] at htrans
  refine ⟨BlockTailRKHS d σ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, blockTailLpBasis d 0, toLpCLM_injective_count,
    (Fact.out : Orthonormal ℝ (blockTailLpBasis d)).1 0, fun n ↦ ?_, hquad_fin.trans htrans⟩
  rw [OrthoFeatureRKHS.approxNumber_eq_decreasingRearrangement,
    decreasingRearrangement_eq_of_antitone hσ_nn hσ_anti]

end BlockTail

/-! ### 5. Dyadic partition, Hilbert direct sum, and uniform infinite-trace lower bounds -/

section InfiniteTrace

/-- Zero-indexed dyadic partition `I_j` of `ℕ`, sending `(j, 0) ↦ 2 * j` and
`(j, m + 1) ↦ 2 ^ (j + 1) * (2 * m + 1) - 1`. -/
def partEnum (j r : ℕ) : ℕ := if r = 0 then 2 * j else 2 ^ (j + 1) * (2 * (r - 1) + 1) - 1

/-- Unfolding equation for `RKHS.partEnum`. -/
theorem partEnum_def (j r : ℕ) :
    partEnum j r = if r = 0 then 2 * j else 2 ^ (j + 1) * (2 * (r - 1) + 1) - 1 := by rfl

@[simp, grind =]
theorem partEnum_zero (j : ℕ) : partEnum j 0 = 2 * j := by simp [partEnum_def]

private lemma partEnum_succ_add_one (j m : ℕ) :
    partEnum j (m + 1) + 1 = 2 ^ (j + 1) * (2 * m + 1) := by
  rw [partEnum_def]; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hpos : 1 ≤ 2 ^ (j + 1) * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos (j + 1)) (by omega)
  omega

private lemma two_mul_add_one_lt_two_pow : ∀ j : ℕ, 2 * j + 1 < 2 ^ (j + 1)
  | 0 => by omega
  | j + 1 => by
    have ih := two_mul_add_one_lt_two_pow j
    have h2 : 2 ≤ 2 ^ (j + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
    rw [pow_succ]; omega

/-- Each block enumeration `r ↦ partEnum j r` is strictly increasing. -/
theorem strictMono_partEnum (j : ℕ) : StrictMono (partEnum j) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rcases r with _ | m
    · have h1 := partEnum_succ_add_one j 0; have h2 := two_mul_add_one_lt_two_pow j
      rw [partEnum_zero]; omega
    · have h1 := partEnum_succ_add_one j m; have h2 := partEnum_succ_add_one j (m + 1)
      have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 2 * m + 1 < 2 * (m + 1) + 1)
        (Nat.two_pow_pos (j + 1))
      omega

/-- `Function.uncurry partEnum : ℕ × ℕ → ℕ` is a bijection onto `ℕ`. -/
theorem bijective_uncurry_partEnum : Function.Bijective (Function.uncurry partEnum) := by
  have hlt_false {j₁ j₂ m₁ m₂ : ℕ} (hlt : j₁ < j₂)
      (h : 2 ^ (j₁ + 1) * (2 * m₁ + 1) = 2 ^ (j₂ + 1) * (2 * m₂ + 1)) : False := by
    conv_rhs at h => rw [show j₂ + 1 = (j₁ + 1) + (j₂ - j₁) by omega, pow_add, mul_assoc]
    have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (j₁ + 1)) h
    rw [show j₂ - j₁ = (j₂ - j₁ - 1) + 1 by omega, pow_succ', mul_assoc] at hc
    have := congrArg (· % 2) hc; omega
  refine ⟨?_, fun k ↦ ?_⟩
  · rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq; dsimp only [Function.uncurry] at heq
    have h1 : partEnum j₁ r₁ + 1 = partEnum j₂ r₂ + 1 := congrArg (· + 1) heq
    rcases r₁ with _ | m₁ <;> rcases r₂ with _ | m₂
    · simp only [partEnum_zero] at h1; ext <;> omega
    · exfalso; rw [partEnum_zero, partEnum_succ_add_one, pow_succ', mul_assoc] at h1
      have := congrArg (· % 2) h1; omega
    · exfalso; rw [partEnum_succ_add_one, partEnum_zero, pow_succ', mul_assoc] at h1
      have := congrArg (· % 2) h1; omega
    · rw [partEnum_succ_add_one, partEnum_succ_add_one] at h1
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact (hlt_false hlt h1).elim
      · have hm := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (j₁ + 1)) h1; ext <;> omega
      · exact (hlt_false hgt h1.symm).elim
  · suffices ∀ N : ℕ, 0 < N → ∃ p : ℕ × ℕ, partEnum p.1 p.2 + 1 = N by
      obtain ⟨p, hp⟩ := this (k + 1) (Nat.succ_pos k); exact ⟨p, Nat.succ_inj.mp hp⟩
    intro N; induction N using Nat.strongRecOn with
    | ind N ih =>
      intro hN; rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
      · obtain ⟨⟨j₀, _ | m⟩, hp⟩ := ih (N / 2) (by omega) (by omega)
        · refine ⟨(0, j₀ + 1), ?_⟩
          dsimp only at hp ⊢; rw [partEnum_zero] at hp; rw [partEnum_succ_add_one]; omega
        · refine ⟨(j₀ + 1, m + 1), ?_⟩; dsimp only at hp ⊢
          rw [partEnum_succ_add_one] at hp ⊢; rw [pow_succ', mul_assoc, hp]; omega
      · refine ⟨(N / 2, 0), ?_⟩; dsimp only; rw [partEnum_zero]; omega

private lemma sum_blocks_Ico (w : ℕ → ℝ) (P : ℕ) :
    ∀ M : ℕ, (∑ m ∈ Finset.range M, ∑ q ∈ Finset.Ico ((m + 1) * P) ((m + 2) * P), w q) =
      ∑ k ∈ Finset.Ico P ((M + 1) * P), w k
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_blocks_Ico w P M,
      Finset.sum_Ico_consecutive w (by nlinarith) (by nlinarith)]

private lemma not_summable_partEnum_sq {σ : ℕ → ℝ} (hσ_nn : ∀ n, 0 ≤ σ n) (hσ_anti : Antitone σ)
    (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2) (j : ℕ) :
    ¬ Summable fun r : ℕ ↦ (σ (partEnum j r)) ^ 2 := fun hsum ↦ by
  have hsum_shift : Summable fun m : ℕ ↦ (σ (partEnum j (m + 1))) ^ 2 :=
    (summable_nat_add_iff 1).mpr hsum
  let P : ℕ := 2 ^ (j + 2); have hP_pos : 1 ≤ P := Nat.one_le_two_pow
  let w (k : ℕ) : ℝ := (σ k) ^ 2
  have hw_anti : Antitone w := fun _ _ hab ↦ pow_le_pow_left₀ (hσ_nn _) (hσ_anti hab) 2
  have hpart_le (m : ℕ) : partEnum j (m + 1) ≤ (m + 1) * P := by
    have h := partEnum_succ_add_one j m
    have hP : P = 2 * 2 ^ (j + 1) := by dsimp [P]; ring
    nlinarith
  let Bnd : ℝ := (∑ k ∈ Finset.range P, w k) + (P : ℝ) * ∑' m : ℕ, w (partEnum j (m + 1))
  have hpartial_le (N : ℕ) : (∑ k ∈ Finset.range N, w k) ≤ Bnd := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
      (Finset.range_mono (by nlinarith : N ≤ (N + 1) * P)) fun _ _ _ ↦ sq_nonneg _
    have hsplit := Finset.sum_range_add_sum_Ico w (by nlinarith : P ≤ (N + 1) * P)
    have hIco_le : (∑ k ∈ Finset.Ico P ((N + 1) * P), w k) ≤
        (P : ℝ) * ∑' m : ℕ, w (partEnum j (m + 1)) := by
      rw [← sum_blocks_Ico w P N]
      calc (∑ m ∈ Finset.range N, ∑ q ∈ Finset.Ico ((m + 1) * P) ((m + 2) * P), w q)
          ≤ ∑ m ∈ Finset.range N, (P : ℝ) * w (partEnum j (m + 1)) :=
            Finset.sum_le_sum fun m _ ↦ by
              refine (Finset.sum_le_sum fun q hq ↦
                hw_anti ((hpart_le m).trans (Finset.mem_Ico.mp hq).1)).trans_eq ?_
              have hsub_P : (m + 2) * P - (m + 1) * P = P := by
                rw [show (m + 2) * P = (m + 1) * P + P by ring, Nat.add_sub_cancel_left]
              simp [Nat.card_Ico, hsub_P]
        _ = (P : ℝ) * ∑ m ∈ Finset.range N, w (partEnum j (m + 1)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (P : ℝ) * ∑' m : ℕ, w (partEnum j (m + 1)) :=
            mul_le_mul_of_nonneg_left
              (hsum_shift.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _) (by positivity)
    dsimp [Bnd]; linarith
  obtain ⟨N, hN⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ sq_nonneg (σ k)).mp
    hσ_not_l2).eventually_ge_atTop (Bnd + 1)).exists
  linarith [hpartial_le N]

private noncomputable def partEquiv : ℕ × ℕ ≃ ℕ :=
  Equiv.ofBijective (Function.uncurry partEnum) bijective_uncurry_partEnum

private noncomputable def directSumVec (d : ℕ → ℕ) (k x : ℕ) : ℝ :=
  if (partEquiv.symm k).1 = (partEquiv.symm x).1 then
    blockTailVec (d (partEquiv.symm k).1) (partEquiv.symm k).2 (partEquiv.symm x).2
  else 0

private lemma hasSum_directSumVec (d : ℕ → ℕ) (k₁ k₂ : ℕ) :
    HasSum (fun x : ℕ ↦ directSumVec d k₁ x * directSumVec d k₂ x) (if k₁ = k₂ then 1 else 0) := by
  rcases h1 : partEquiv.symm k₁ with ⟨j₁, r₁⟩; rcases h2 : partEquiv.symm k₂ with ⟨j₂, r₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    refine (Function.Injective.hasSum_iff (α := ℝ) (strictMono_partEnum j₁).injective ?_).mp ?_
    · intro x hx
      have hnej : j₁ ≠ (partEquiv.symm x).1 := fun heq ↦ hx ⟨(partEquiv.symm x).2, by
        have hpx : partEnum (partEquiv.symm x).1 (partEquiv.symm x).2 = x :=
          partEquiv.apply_symm_apply x
        rwa [← heq] at hpx⟩
      simp [directSumVec, h1, hnej]
    · have hk_iff : k₁ = k₂ ↔ r₁ = r₂ :=
        ⟨fun hk ↦ (Prod.mk.inj (h1.symm.trans ((congrArg partEquiv.symm hk).trans h2))).2,
          fun hr ↦ partEquiv.symm.injective (by rw [h1, h2, hr])⟩
      rw [if_congr hk_iff rfl rfl,
        show ((fun x : ℕ ↦ directSumVec d k₁ x * directSumVec d k₂ x) ∘ partEnum j₁) =
          fun y : ℕ ↦ blockTailVec (d j₁) r₁ y * blockTailVec (d j₁) r₂ y from funext fun y ↦ by
          have hpy : partEquiv.symm (partEnum j₁ y) = (j₁, y) := partEquiv.symm_apply_apply (j₁, y)
          simp [directSumVec, h1, h2, hpy]]
      exact hasSum_blockTailVec (d j₁) r₁ r₂
  · simp only [show k₁ ≠ k₂ from fun hk ↦
      hj (Prod.mk.inj (h1.symm.trans ((congrArg partEquiv.symm hk).trans h2))).1, ↓reduceIte]
    rw [show (fun x : ℕ ↦ directSumVec d k₁ x * directSumVec d k₂ x) = 0 from funext fun x ↦ by
      by_cases hx : j₁ = (partEquiv.symm x).1
      · have hx2 : j₂ ≠ (partEquiv.symm x).1 := fun h ↦ hj (hx.trans h.symm)
        simp [directSumVec, h1, h2, hx, hx2]
      · simp [directSumVec, h1, hx]]
    exact hasSum_zero

private noncomputable def directSumLpBasis (d : ℕ → ℕ) : ℕ → Lp ℝ 2 (Measure.count : Measure ℕ) :=
  orthoToLp (hasSum_directSumVec d)

private lemma hasSum_two_rpow_neg_half_sq :
    HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ (-((j + 1 : ℝ) / 2))) ^ 2) 1 := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ) using 1
  · ext j
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      show -((j + 1 : ℝ) / 2) * 2 = -((j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), Real.rpow_natCast, pow_succ', mul_inv,
      one_div, inv_pow]
  · norm_num

/-- For any nonnegative antitone sequence `σ : ℕ → ℝ` that is not square-summable and any
nonnegative antitone null sequence `τ : ℕ → ℝ`, there exist a separable real RKHS `H` on `ℕ`
injectively embedded in `L_2(ℕ, Measure.count)` and a unit vector `h` in `L_2(ℕ, Measure.count)`
whose approximation numbers equal `σ n` at every index `n : ℕ` and whose `n`-point quadrature
and sampling errors satisfy `τ n ≤ e_n(H, INT_h) ≤ g_n(H, L_2)` for all sufficiently large `n`. -/
theorem exists_nat_rkhs_eventually_intQuadError_ge {σ τ : ℕ → ℝ}
    (hσ_nn : ∀ n, 0 ≤ σ n) (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2)
    (hτ_nn : ∀ n, 0 ≤ τ n) (hτ_anti : Antitone τ) (hτ_lim : Tendsto τ Filter.atTop (𝓝 0)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H ℕ ℝ)
      (_ : IsEmbeddedRKHS ℝ H ℕ Measure.count) (h : Lp ℝ 2 (Measure.count : Measure ℕ)),
      Function.Injective (toLpCLM ℝ H ℕ Measure.count) ∧ ‖h‖ = 1 ∧
        (∀ n : ℕ, approxNumber ℝ H ℕ Measure.count n = σ n) ∧
        ∀ᶠ n in Filter.atTop, τ n ≤ intQuadError ℝ H ℕ Measure.count h n ∧
          intQuadError ℝ H ℕ Measure.count h n ≤ samplingNumber ℝ H ℕ Measure.count n := by
  classical
  have hσ_pos (n : ℕ) : 0 < σ n := pos_of_antitone_not_summable_sq hσ_nn hσ_anti hσ_not_l2 n
  let wt (j : ℕ) : ℝ := (2 : ℝ) ^ (-((j + 1 : ℝ) / 2))
  have hwt_pos (j : ℕ) : 0 < wt j := Real.rpow_pos_of_pos (by positivity) _
  have hex_N (j : ℕ) : ∃ N : ℕ, τ N ≤ wt j * (σ (2 * j) / 2) := by
    have hnorm_lim := tendsto_iff_norm_sub_tendsto_zero.mp hτ_lim
    obtain ⟨N, hN⟩ := (hnorm_lim.eventually (gt_mem_nhds
      (mul_pos (hwt_pos j) (half_pos (hσ_pos _))))).exists
    rw [sub_zero, Real.norm_of_nonneg (hτ_nn N)] at hN
    exact ⟨N, hN.le⟩
  let N_base (j : ℕ) : ℕ := (hex_N j).choose
  let nseq : ℕ → ℕ := Nat.rec (N_base 0) fun j prev ↦ max (prev + 1) (N_base (j + 1))
  have hnseq_strict : StrictMono nseq :=
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hnseq_tau (j : ℕ) : τ (nseq j) ≤ wt j * (σ (2 * j) / 2) :=
    (hτ_anti (by cases j <;> [exact le_rfl; exact le_max_right _ _])).trans (hex_N j).choose_spec
  have hex_d (j : ℕ) : ∃ d_j : ℕ,
      have : Fact (∀ k : Fin (2 ^ d_j), 0 < σ (partEnum j k.1)) :=
        ⟨fun k ↦ hσ_pos (partEnum j k.1)⟩
      have : Fact (BddAbove (Set.range fun k : Fin (2 ^ d_j) ↦ σ (partEnum j k.1))) :=
        ⟨(Set.finite_range _).bddAbove⟩
      σ (2 * j) / 2 ≤ intQuadError ℝ (WalshRKHS d_j (fun r ↦ σ (partEnum j r)))
        (Fin (2 ^ d_j)) Measure.count (walshLpBasis d_j ⟨0, Nat.two_pow_pos d_j⟩)
        (nseq (j + 1)) := by
    obtain ⟨d_j, _, hquad_fin⟩ := exists_walshRKHS_intQuadError_ge (fun _ ↦ hσ_nn _)
      (fun _ _ hab ↦ hσ_anti ((strictMono_partEnum j).monotone hab))
      (not_summable_partEnum_sq hσ_nn hσ_anti hσ_not_l2 j) (nseq (j + 1))
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine ⟨d_j, ?_⟩; rw [show σ (2 * j) / 2 = (1 - 1 / 2) * σ (partEnum j 0) by simp; ring]
    exact hquad_fin
  let d (j : ℕ) : ℕ := (hex_d j).choose
  have horth_ds : Orthonormal ℝ (directSumLpBasis d) :=
    orthonormal_orthoToLp (hasSum_directSumVec d)
  have : Fact (Orthonormal ℝ (directSumLpBasis d)) := ⟨horth_ds⟩
  have : Fact (∀ n, 0 < σ n) := ⟨hσ_pos⟩
  have : Fact (BddAbove (Set.range σ)) :=
    ⟨⟨σ 0, by rintro _ ⟨k, rfl⟩; exact hσ_anti (Nat.zero_le k)⟩⟩
  let H : Type := OrthoFeatureRKHS (directSumLpBasis d) σ
  let wt_full (m : ℕ) : ℝ := if m % 2 = 0 then wt (m / 2) else 0
  have hwt_hasSum : HasSum (fun m : ℕ ↦ ‖wt_full m‖ ^ (2 : ℝ)) 1 := by
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b h ↦ by dsimp only at h; omega
    refine (Function.Injective.hasSum_iff (α := ℝ) hinj ?_).mp ?_
    · intro m hm
      have hodd : m % 2 ≠ 0 := fun hev ↦ hm ⟨m / 2, by dsimp only; omega⟩
      simp [wt_full, hodd]
    · have hfun : ((fun m : ℕ ↦ ‖wt_full m‖ ^ (2 : ℝ)) ∘ fun j : ℕ ↦ 2 * j) =
          fun j : ℕ ↦ ((2 : ℝ) ^ (-((j + 1 : ℝ) / 2))) ^ 2 := funext fun j ↦ by
        simp only [Function.comp_apply, wt_full, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2), Real.rpow_two,
          Real.norm_of_nonneg (hwt_pos j).le]; rfl
      rw [hfun]; exact hasSum_two_rpow_neg_half_sq
  let wt_lp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨wt_full, memℓp_gen (by
    simpa [ENNReal.toReal_ofNat] using hwt_hasSum.summable)⟩
  let U := horth_ds.orthogonalFamily.linearIsometry
  let h : Lp ℝ 2 (Measure.count : Measure ℕ) := U wt_lp
  have hh_norm : ‖h‖ = 1 := by
    rw [U.norm_map]
    refine Real.rpow_left_injOn (by positivity : (2 : ℝ) ≠ 0) (norm_nonneg _) zero_le_one ?_
    have hc := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) wt_lp
    simp only [ENNReal.toReal_ofNat, wt_lp] at hc
    dsimp only; rw [Real.one_rpow]; exact hc.unique hwt_hasSum
  let b₂ := OrthoFeatureRKHS.hilbertBasis (u := directSumLpBasis d) (σ := σ)
  have hint_b₂ (m : ℕ) : intFunctional ℝ H ℕ Measure.count h (b₂ m) = wt_full m * σ m := by
    rw [intFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      OrthoFeatureRKHS.toLpCLM_hilbertBasis, inner_smul_right]
    have hum : directSumLpBasis d m = U (lp.single 2 m (1 : ℝ)) := by
      dsimp only [U]; rw [OrthogonalFamily.linearIsometry_apply_single]; simp
    change σ m * ⟪U wt_lp, directSumLpBasis d m⟫_ℝ = _
    rw [hum, LinearIsometry.inner_map_map, lp.inner_single_right]; simp [wt_lp]; ring
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h, toLpCLM_injective_count, hh_norm, fun n ↦ by
      rw [OrthoFeatureRKHS.approxNumber_eq_decreasingRearrangement,
        decreasingRearrangement_eq_of_antitone hσ_nn hσ_anti], ?_⟩
  rw [eventually_atTop]; refine ⟨nseq 0, fun n hn0 ↦ ⟨?_,
    intQuadError_le_samplingNumber_of_norm_eq_one ℝ H ℕ Measure.count hh_norm n⟩⟩
  have hex_k : ∃ k : ℕ, n < nseq k :=
    ⟨n + 1, (Nat.lt_succ_self n).trans_le (hnseq_strict.id_le (n + 1))⟩
  let k := @Nat.find (fun m ↦ n < nseq m) (fun m ↦ Nat.decLt n (nseq m)) hex_k
  have hk_spec : n < nseq k :=
    @Nat.find_spec (fun m ↦ n < nseq m) (fun m ↦ Nat.decLt n (nseq m)) hex_k
  have hk_ne : k ≠ 0 := fun hk0 ↦ (hk0 ▸ hk_spec).not_ge hn0
  obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have hnj_le : nseq j ≤ n := not_lt.mp
    (@Nat.find_min (fun m ↦ n < nseq m) (fun m ↦ Nat.decLt n (nseq m)) hex_k j (by omega))
  have hn_lt : n < nseq (j + 1) := hj_eq ▸ hk_spec
  let σ_j (r : ℕ) : ℝ := σ (partEnum j r)
  have : Fact (∀ q : Fin (2 ^ (d j)), 0 < σ_j q.1) := ⟨fun q ↦ hσ_pos (partEnum j q.1)⟩
  have : Fact (BddAbove (Set.range fun q : Fin (2 ^ (d j)) ↦ σ_j q.1)) :=
    ⟨(Set.finite_range _).bddAbove⟩
  let φ_j : Fin (2 ^ (d j)) ↪ ℕ :=
    ⟨fun q ↦ partEnum j q.1, fun _ _ hq ↦ Fin.ext ((strictMono_partEnum j).injective hq)⟩
  have hsymm_j (r : ℕ) : partEquiv.symm (partEnum j r) = (j, r) := partEquiv.symm_apply_apply (j, r)
  have htrans := intQuadError_ge_of_walsh_embed (d := d j) (σ₁ := σ_j) (σ₂ := σ)
    (u₂ := directSumLpBasis d) φ_j (fun _ ↦ rfl)
    (fun q y ↦ by
      change (directSumLpBasis d (partEnum j q.1) : ℕ → ℝ) (partEnum j y.1) = _
      rw [directSumLpBasis, coeFn_orthoToLp]; dsimp only [directSumVec]
      rw [hsymm_j q.1, hsymm_j y.1]; simp [blockTailVec, q.2, y.2])
    (fun q x hx ↦ by
      change (directSumLpBasis d (partEnum j q.1) : ℕ → ℝ) x = 0
      rw [directSumLpBasis, coeFn_orthoToLp]; dsimp only [directSumVec]; rw [hsymm_j q.1]
      by_cases hjx : j = (partEquiv.symm x).1
      · have hge : ¬ (partEquiv.symm x).2 < 2 ^ (d j) := fun hlt ↦ hx ⟨⟨(partEquiv.symm x).2, hlt⟩,
          by have hpx : partEnum (partEquiv.symm x).1 (partEquiv.symm x).2 = x :=
               partEquiv.apply_symm_apply x
             rwa [← hjx] at hpx⟩
        simp [← hjx, blockTailVec, q.2, hge]
      · simp [hjx])
    h (hwt_pos j).le
    (by
      change intFunctional ℝ H ℕ Measure.count h (b₂ (partEnum j 0)) = wt j * σ_j 0
      simp [hint_b₂, wt_full, σ_j])
    (fun q hq ↦ by
      change intFunctional ℝ H ℕ Measure.count h (b₂ (partEnum j q.1)) = 0
      rcases hq_val : q.1 with _ | m
      · exact (hq (Fin.ext hq_val)).elim
      · have h1 := partEnum_succ_add_one j m
        rw [pow_succ', mul_assoc] at h1
        have hodd : partEnum j (m + 1) % 2 = 1 := by omega
        rw [hint_b₂]; simp [wt_full, hodd]) n
  calc τ n ≤ τ (nseq j) := hτ_anti hnj_le
    _ ≤ wt j * (σ (2 * j) / 2) := hnseq_tau j
    _ ≤ wt j * intQuadError ℝ (WalshRKHS (d j) σ_j) (Fin (2 ^ (d j))) Measure.count
          (walshLpBasis (d j) ⟨0, Nat.two_pow_pos (d j)⟩) (nseq (j + 1)) :=
        mul_le_mul_of_nonneg_left (hex_d j).choose_spec (hwt_pos j).le
    _ ≤ wt j * intQuadError ℝ (WalshRKHS (d j) σ_j) (Fin (2 ^ (d j))) Measure.count
          (walshLpBasis (d j) ⟨0, Nat.two_pow_pos (d j)⟩) n := by
        refine mul_le_mul_of_nonneg_left ?_ (hwt_pos j).le
        rw [intQuadError_def, intQuadError_def]
        exact antitone_quadError ℝ (WalshRKHS (d j) σ_j) (Fin (2 ^ (d j))) _ hn_lt.le
    _ ≤ intQuadError ℝ H ℕ Measure.count h n := htrans

/-- Infinitely-many-indices sampling lower bound in the infinite-trace regime: for any nonnegative
antitone `σ ∉ ℓ_2(ℕ)` and nonnegative antitone null sequence `τ`, there exists a separable RKHS
`H` on `ℕ` injectively embedded in `L_2(ℕ, Measure.count)` with `a_n(H, L_2) = σ n` for all `n`
and `τ n ≤ g_n(H, L_2)` for infinitely many `n : ℕ`. -/
theorem exists_nat_rkhs_frequently_samplingNumber_ge {σ τ : ℕ → ℝ}
    (hσ_nn : ∀ n, 0 ≤ σ n) (hσ_anti : Antitone σ) (hσ_not_l2 : ¬ Summable fun n ↦ (σ n) ^ 2)
    (hτ_nn : ∀ n, 0 ≤ τ n) (hτ_anti : Antitone τ) (hτ_lim : Tendsto τ Filter.atTop (𝓝 0)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H ℕ ℝ)
      (_ : IsEmbeddedRKHS ℝ H ℕ Measure.count),
      Function.Injective (toLpCLM ℝ H ℕ Measure.count) ∧
        (∀ n : ℕ, approxNumber ℝ H ℕ Measure.count n = σ n) ∧
        ∃ᶠ n in Filter.atTop, τ n ≤ samplingNumber ℝ H ℕ Measure.count n := by
  obtain ⟨H, _, _, _, _, _, _, _, hinj, _, happrox, hev⟩ :=
    exists_nat_rkhs_eventually_intQuadError_ge hσ_nn hσ_anti hσ_not_l2 hτ_nn hτ_anti hτ_lim
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hinj, happrox, (hev.mono fun _ hn ↦ hn.1.trans hn.2).frequently⟩

/-- Compactly embedded infinite-trace RKHS lower bound: for any nonnegative antitone null sequences
`a, τ : ℕ → ℝ` with `a ∉ ℓ_2(ℕ)`, there exists a separable RKHS `H` on `ℕ` compactly and
injectively embedded in `L_2(ℕ, Measure.count)` such that `a_n(H, L_2) = a n` for all `n : ℕ` and
`τ n ≤ g_n(H, L_2)` for all sufficiently large `n : ℕ`. -/
theorem exists_compact_nat_rkhs_eventually_samplingNumber_ge {a τ : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) (ha_lim : Tendsto a Filter.atTop (𝓝 0))
    (ha_not_l2 : ¬ Summable fun n ↦ (a n) ^ 2)
    (hτ_nn : ∀ n, 0 ≤ τ n) (hτ_anti : Antitone τ) (hτ_lim : Tendsto τ Filter.atTop (𝓝 0)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H ℕ ℝ)
      (_ : IsEmbeddedRKHS ℝ H ℕ Measure.count),
      Function.Injective (toLpCLM ℝ H ℕ Measure.count) ∧
        IsCompactOperator (toLpCLM ℝ H ℕ Measure.count) ∧
        (∀ n : ℕ, approxNumber ℝ H ℕ Measure.count n = a n) ∧
        ∀ᶠ n in Filter.atTop, τ n ≤ samplingNumber ℝ H ℕ Measure.count n := by
  obtain ⟨H, _, _, _, _, _, _, _, hinj, _, happrox, hev⟩ :=
    exists_nat_rkhs_eventually_intQuadError_ge ha_nn ha_anti ha_not_l2 hτ_nn hτ_anti hτ_lim
  have hsing_lim : Tendsto (toLpCLM ℝ H ℕ Measure.count).singularValue atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    exact ha_lim.congr fun n ↦ (happrox n).symm.trans (approxNumber_def ℝ H ℕ Measure.count n)
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hinj, ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue hsing_lim,
    happrox, hev.mono fun _ hn ↦ hn.1.trans hn.2⟩

/-- Concrete harmonic-logarithmic witness: there exists a separable real RKHS `H` on `ℕ` compactly
and injectively embedded in `L_2(ℕ, Measure.count)` whose approximation numbers equal
`(n + 1)^{-1/2}` for every `n : ℕ` while its sampling numbers satisfy
`(log (n + 2))^{-1/2} ≤ g_n(H, L_2)` for all sufficiently large `n : ℕ`. -/
theorem infinite_trace_harmonic_log_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (_ : RKHS ℝ H ℕ ℝ)
      (_ : IsEmbeddedRKHS ℝ H ℕ Measure.count),
      Function.Injective (toLpCLM ℝ H ℕ Measure.count) ∧
        IsCompactOperator (toLpCLM ℝ H ℕ Measure.count) ∧
        (∀ n : ℕ, approxNumber ℝ H ℕ Measure.count n = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) ≤ samplingNumber ℝ H ℕ Measure.count n := by
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  let τ (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ))
  have hlog_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have ha_anti : Antitone a := fun m n hmn ↦ by
    dsimp only [a]; rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        (by norm_num))
  have ha_not_l2 : ¬ Summable fun n : ℕ ↦ (a n) ^ 2 := by
    have hsq : (fun n : ℕ ↦ (a n) ^ 2) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := funext fun n ↦ by
      dsimp only [a]
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
    rw [hsq]
    exact (summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).not.mpr
      Real.not_summable_natCast_inv
  have hτ_anti : Antitone τ := fun m n hmn ↦ by
    dsimp only [τ]; rw [Real.rpow_neg (hlog_pos m).le, Real.rpow_neg (hlog_pos n).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hlog_pos m) _)
      (Real.rpow_le_rpow (hlog_pos m).le
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2))
        (by norm_num))
  exact exists_compact_nat_rkhs_eventually_samplingNumber_ge
    (fun _ ↦ Real.rpow_nonneg (by positivity) _) ha_anti
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    ha_not_l2 (fun n ↦ Real.rpow_nonneg (hlog_pos n).le _) hτ_anti
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))

end InfiniteTrace

end Papers.arxiv_2108_11853
