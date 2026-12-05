/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darinka Dentcheva, Yang Lin, "Bias
   Reduction in Sample-Based Optimization", arXiv:2103.07553 (v1),
   https://arxiv.org/abs/2103.07553, DOI: https://doi.org/10.1137/20m1326428. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2103_07553.Moduli

import Papers.arxiv_2103_07553.Consistency
import Papers.arxiv_2103_07553.ConvexBias

/-!
# Two-Sample Binary SVM Classification, Strong Consistency, and Convex Kernel Bounds

Formalization of Section 4.2 (Binary SVM Classification) of Dentcheva and Lin, *"Bias Reduction in
Sample-Based Optimization"* (`arXiv:2103.07553v1`), extending kernel-smoothed stochastic
optimization to two-sample programs with sample sizes $(m_1, m_2)$ and class bandwidths
$(h_1, h_2)$:
1. **Normalized Linear SVM Domain and Hinge Losses**: compact domain `svmFeasibleSet n c`,
   nonemptiness/separation witnesses, convex $1$-Lipschitz losses `svmLossClass1`, `svmLossClass2`.
2. **Two-Sample Estimators, Consistency, and Convex Bounds**: population, SAA, and kernel-smoothed
   estimators, downward SAA bias, a.s. consistency, samplewise sandwich, and MAD/SD/RMSE bounds.
3. **Active `[Nontrivial]` Witness**: `exists_nontrivial_svm_twoSample_witness` on
   `EuclideanSpace ℝ (Fin 1)` with `uniformBallKernel 1`.

## Main declarations
* `svmFeasibleSet`, `isCompact_svmFeasibleSet`,
  `svmFeasibleSet_nonempty`, `zero_notMem_svmFeasibleSet`,
  `svmLossClass1`, `svmLossClass2`.
* `twoSampleExpectedObj`, `twoSampleStochOptVal`,
  `twoSampleStochOptSet`, `twoSampleSaaObj`,
  `twoSampleSaaOptVal`, `twoSampleSaaOptSet`,
  `twoSampleKernelObj`, `twoSampleKernelOptVal`,
  `twoSampleKernelOptSet`.
* `integral_twoSampleSaaOptVal_le_twoSampleStochOptVal`,
  `ae_tendsto_svm_twoSampleKernelOptVal_and_excessDist`,
  `svm_twoSampleSaaOptVal_le_and_kernelOptVal_le_add`,
  `exists_bandwidth_svm_abs_kernelOptVal_bias_le`,
  `exists_bandwidth_svm_convex_bounds`,
  `exists_nontrivial_svm_twoSample_witness`.

## Source correspondence
* `main.tex`, Section 4.2 (lines 823–876): `\eqref{eq:svmE1}`
  (835–841), `\eqref{eq:svm_kernel}` (846–853), and consistency/convex-bias analysis (854–876).

## Formalization Notes
* Line 828: "$y^j$, $j = 1, \dots, m_1$" is a typo for $j = 1, \dots, m_2$ (`Fin m₁` vs `Fin m₂`).
* Lines 859 and 866: $F_1(v, \gamma, x)$ and $f^1_{v, \gamma}(x)$ write $+\gamma$ for $-\gamma$
  (cf. line 833, `\eqref{eq:svmE1}`, `\eqref{eq:svm_kernel}`), and $f^2_v$ omits $\gamma$;
  `svmLossClass1` uses $-\gamma$.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2103_07553
/-! ### Internal Geometry, Measure-Theoretic, and L² Dispersion Helpers -/
private lemma norm_fin_one_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma convexOn_sub_inner_const {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    ConvexOn ℝ univ fun x : EuclideanSpace ℝ (Fin n) ↦ c₁ * ⟪v, x⟫ + c₂ :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    rw [show a * (c₁ * ⟪v, x⟫ + c₂) + b * (c₁ * ⟪v, y⟫ + c₂) =
        c₁ * (a * ⟪v, x⟫ + b * ⟪v, y⟫) + c₂ * (a + b) by ring, hab, mul_one]⟩
private lemma tendsto_mul_max_zero_nhdsGT (L : ℝ) :
    Tendsto (fun t : ℝ ↦ L * max 0 t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by
    have hc : Continuous fun t : ℝ ↦ L * max 0 t :=
      continuous_const.mul (continuous_const.max continuous_id)
    simpa using hc.tendsto (0 : ℝ)
private lemma integral_le_add_const_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v : Ω → ℝ} {C : ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : u ≤ᵐ[μ] fun ω ↦ v ω + C) : ∫ ω, u ω ∂μ ≤ ∫ ω, v ω ∂μ + C := by
  have hle := integral_mono_ae hu (hv.add (integrable_const C)) h; dsimp only [Pi.add_apply] at hle
  rwa [integral_add hv (integrable_const C), integral_const, probReal_univ, one_smul] at hle
private lemma sqrt_integral_sq_le_add_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω| + C) :
    (∫ ω, (f ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤ (∫ ω, (g ω) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C := by
  simp_rw [← Real.sqrt_eq_rpow]
  have hg_abs : Integrable (fun ω ↦ |g ω|) μ :=
    (hg.norm.integrable one_le_two).congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  let m_g := ∫ ω, |g ω| ∂μ; let s_g := √(∫ ω, (g ω) ^ 2 ∂μ)
  have hs_g_sq : s_g ^ 2 = ∫ ω, (g ω) ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hm_le_s : m_g ≤ s_g := by
    have hvar : 0 ≤ ∫ ω, (|g ω| - m_g) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|g ω| - m_g) ^ 2) = fun ω ↦ ((g ω) ^ 2 - (2 * m_g) * |g ω|) + m_g ^ 2 :=
      funext fun ω ↦ by have hsq := sq_abs (g ω); linear_combination hsq
    have hd1 : Integrable (fun ω ↦ (g ω) ^ 2 - (2 * m_g) * |g ω|) μ :=
      hg.integrable_sq.sub (hg_abs.const_mul (2 * m_g))
    rw [hexp, integral_add hd1 (integrable_const (m_g ^ 2)), integral_sub hg.integrable_sq
      (hg_abs.const_mul (2 * m_g)), integral_const_mul, integral_const, probReal_univ, one_smul,
      ← hs_g_sq] at hvar
    change 0 ≤ s_g ^ 2 - 2 * m_g * m_g + m_g ^ 2 at hvar
    nlinarith [Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂μ)]
  have hae_sq : (fun ω ↦ (f ω) ^ 2) ≤ᵐ[μ] fun ω ↦ ((g ω) ^ 2 + (2 * C) * |g ω|) + C ^ 2 :=
    hbound.mono fun ω hω ↦ by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hω 2; rw [sq_abs] at h1; linarith [sq_abs (g ω)]
  have hint_mid : Integrable (fun ω ↦ (g ω) ^ 2 + (2 * C) * |g ω|) μ :=
    hg.integrable_sq.add (hg_abs.const_mul (2 * C))
  have hint_le := integral_le_add_const_of_ae hf.integrable_sq hint_mid hae_sq
  rw [integral_add hg.integrable_sq (hg_abs.const_mul (2 * C)), integral_const_mul,
    ← hs_g_sq] at hint_le
  change ∫ ω, (f ω) ^ 2 ∂μ ≤ s_g ^ 2 + 2 * C * m_g + C ^ 2 at hint_le
  exact (Real.sqrt_le_sqrt (by nlinarith : ∫ ω, (f ω) ^ 2 ∂μ ≤ (s_g + C) ^ 2)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hC))
private lemma twoSample_disp_and_rmse_of_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ C : ℝ} (hC : 0 ≤ C) {θ_S θ_K : Ω → ℝ} (hmem_S : MemLp θ_S 2 μ)
    (hmem_K : MemLp θ_K 2 μ) (hsand : ∀ ω, θ_S ω ≤ θ_K ω ∧ θ_K ω ≤ θ_S ω + C) :
    (∫ ω, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ∂μ ≤ ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + C) ∧
    ((∫ ω, (θ_K ω - ∫ ω', θ_K ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C) ∧
    ((∫ ω, (θ_K ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (∫ ω, (θ_S ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + C) := by
  have hint_S := hmem_S.integrable one_le_two; have hint_K := hmem_K.integrable one_le_two
  have hmean_lo := integral_mono hint_S hint_K fun ω ↦ (hsand ω).1
  have hmean_hi := integral_le_add_const_of_ae hint_K hint_S (ae_of_all _ fun ω ↦ (hsand ω).2)
  have hae_cent : ∀ᵐ ω ∂μ, |θ_K ω - ∫ ω', θ_K ω' ∂μ| ≤ |θ_S ω - ∫ ω', θ_S ω' ∂μ| + C :=
    ae_of_all _ fun ω ↦ by
      obtain ⟨_, _⟩ := hsand ω
      linarith [abs_sub_abs_le_abs_sub (θ_K ω - ∫ ω', θ_K ω' ∂μ) (θ_S ω - ∫ ω', θ_S ω' ∂μ),
        (abs_le.mpr ⟨by linarith, by linarith⟩ :
          |(θ_K ω - ∫ ω', θ_K ω' ∂μ) - (θ_S ω - ∫ ω', θ_S ω' ∂μ)| ≤ C)]
  have hae_rmse : ∀ᵐ ω ∂μ, |θ_K ω - θ| ≤ |θ_S ω - θ| + C := ae_of_all _ fun ω ↦ by
    obtain ⟨_, _⟩ := hsand ω; linarith [abs_sub_abs_le_abs_sub (θ_K ω - θ) (θ_S ω - θ),
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |(θ_K ω - θ) - (θ_S ω - θ)| ≤ C)]
  exact ⟨integral_le_add_const_of_ae (hint_K.sub (integrable_const _)).abs
      (hint_S.sub (integrable_const _)).abs hae_cent,
    sqrt_integral_sq_le_add_of_ae_abs_le (hmem_K.sub (memLp_const _))
      (hmem_S.sub (memLp_const _)) hC hae_cent,
    sqrt_integral_sq_le_add_of_ae_abs_le (hmem_K.sub (memLp_const _))
      (hmem_S.sub (memLp_const _)) hC hae_rmse⟩
private lemma measurable_sInf_compact {Θ Ω : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Ω]
    {U : Set Θ} (hU : IsCompact U) {Φ : Ω → Θ → ℝ} (hcont : ∀ ω, ContinuousOn (Φ ω) U)
    (hmeas : ∀ p ∈ U, Measurable fun ω ↦ Φ ω p) : Measurable fun ω ↦ sInf (Φ ω '' U) :=
  (show (fun ω ↦ saaOptVal (fun _ : Fin 1 ↦ ω) U fun p ω' ↦ Φ ω' p) = fun ω ↦ sInf (Φ ω '' U) from
      funext fun ω ↦ by simp only [saaOptVal_def]; congr 2; ext p; simp [saaObjective_apply]) ▸
    measurable_saaOptVal hU hmeas hcont (X_seq := fun _ : Fin 1 ↦ id) (fun _ ↦ measurable_id)
private lemma memLp_finset_sum_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    (f : Fin k → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) : MemLp (fun ω ↦ ∑ i : Fin k, f i ω) 2 μ := by
  classical suffices ∀ s : Finset (Fin k), MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => exact (by ext; simp : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset (Fin k)), f i ω) = 0) ▸ .zero
  | insert a s ha ih =>
    exact ((hf a).add ih).ae_eq (Eventually.of_forall fun _ ↦ (Finset.sum_insert ha).symm)
private lemma abs_sInf_image_le_of_dom {Θ : Type*} {U : Set Θ} (hUne : U.Nonempty)
    {φ : Θ → ℝ} {M : ℝ} (hdom : ∀ p ∈ U, |φ p| ≤ M) : |sInf (φ '' U)| ≤ M := by
  rcases hUne with ⟨p₀, hp₀⟩; exact abs_le.mpr ⟨le_csInf ⟨_, p₀, hp₀, rfl⟩
      (forall_mem_image.mpr fun p hp ↦ neg_le_of_abs_le (hdom p hp)),
    (csInf_le ⟨_, forall_mem_image.mpr fun p hp ↦ neg_le_of_abs_le (hdom p hp)⟩
      ⟨p₀, hp₀, rfl⟩).trans (le_of_abs_le (hdom p₀ hp₀))⟩
private lemma integrable_shift_1lip {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : ∀ x z, |g (x + z) - g x| ≤ ‖z‖)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) : Integrable (fun z ↦ g (x + h • z) * K z) volume :=
  integrable_shift_mul_of_sum_holder (ι := Unit) hK hK2 (L := fun _ ↦ 1) (α := fun _ ↦ 1)
    (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) (fun a z ↦ (hlip a z).trans_eq (by simp)) x h

/-! ### 1. Normalized Linear SVM Feasible Set and Class Hinge Losses -/

section BinarySVM

/-- Feasible parameter set $\{(v, \gamma) \in \mathbb{R}^n \times \mathbb{R} \mid ‖v‖ = 1,\;
|\gamma| \le c\}$ for normalized linear SVM classifiers. -/
def svmFeasibleSet (n : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ |p.2| ≤ c}
theorem svmFeasibleSet_def (n : ℕ) (c : ℝ) : svmFeasibleSet n c = {p | ‖p.1‖ = 1 ∧ |p.2| ≤ c} := rfl
@[simp, grind =] theorem mem_svmFeasibleSet_iff {n : ℕ} {c : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ svmFeasibleSet n c ↔ ‖p.1‖ = 1 ∧ |p.2| ≤ c := Iff.rfl
/-- Compactness of `svmFeasibleSet n c` in `EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem isCompact_svmFeasibleSet (n : ℕ) (c : ℝ) : IsCompact (svmFeasibleSet n c) :=
  (show svmFeasibleSet n c = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-c) c by
    ext p; simp [svmFeasibleSet_def, abs_le]) ▸
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).prod isCompact_Icc
/-- Nonemptiness of `svmFeasibleSet n c` whenever $0 < n$ and $0 \le c$. -/
theorem svmFeasibleSet_nonempty {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    (svmFeasibleSet n c).Nonempty := ⟨(EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0),
  mem_svmFeasibleSet_iff.mpr ⟨by rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hn⟩
    (fun _ _ h ↦ by simp [h]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp, by simpa⟩⟩
/-- Negative separation witness: `(0, 0)` never belongs to `svmFeasibleSet n c`. -/
theorem zero_notMem_svmFeasibleSet (n : ℕ) (c : ℝ) :
    ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∉ svmFeasibleSet n c := by
  rw [mem_svmFeasibleSet_iff]; rintro ⟨hnorm, _⟩; norm_num at hnorm
variable {n : ℕ}

/-- Class-1 hinge loss $\max\{0, \langle v, x \rangle - \gamma\}$ for binary linear SVM. -/
def svmLossClass1 (p : EuclideanSpace ℝ (Fin n) × ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (⟪p.1, x⟫ - p.2)
theorem svmLossClass1_def (p : EuclideanSpace ℝ (Fin n) × ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    svmLossClass1 p x = max 0 (⟪p.1, x⟫ - p.2) := rfl
@[simp, grind =] theorem svmLossClass1_apply (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : svmLossClass1 p x = max 0 (⟪p.1, x⟫ - p.2) := rfl
/-- Class-2 hinge loss $\max\{0, \gamma - \langle v, y \rangle\}$ for binary linear SVM. -/
def svmLossClass2 (p : EuclideanSpace ℝ (Fin n) × ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (p.2 - ⟪p.1, y⟫)
theorem svmLossClass2_def (p : EuclideanSpace ℝ (Fin n) × ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    svmLossClass2 p y = max 0 (p.2 - ⟪p.1, y⟫) := rfl
@[simp, grind =] theorem svmLossClass2_apply (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : svmLossClass2 p y = max 0 (p.2 - ⟪p.1, y⟫) := rfl
private lemma measurable_svmLossClass1 (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    Measurable (svmLossClass1 p) :=
  (continuous_const.max ((innerSL ℝ p.1).continuous.sub continuous_const)).measurable
private lemma measurable_svmLossClass2 (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    Measurable (svmLossClass2 p) :=
  (continuous_const.max (continuous_const.sub (innerSL ℝ p.1).continuous)).measurable
/-- Spatial convexity of `svmLossClass1 p` on `Set.univ`. -/
theorem convexOn_svmLossClass1 (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ConvexOn ℝ univ (svmLossClass1 p) := (show svmLossClass1 p = fun x ↦
      max 0 (1 * ⟪p.1, x⟫ + (-p.2)) by ext x; simp [sub_eq_add_neg]) ▸
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_sub_inner_const p.1 1 (-p.2))
/-- Spatial convexity of `svmLossClass2 p` on `Set.univ`. -/
theorem convexOn_svmLossClass2 (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ConvexOn ℝ univ (svmLossClass2 p) := (show svmLossClass2 p = fun y ↦
      max 0 ((-1) * ⟪p.1, y⟫ + p.2) by ext y; simp [sub_eq_add_neg, add_comm]) ▸
    (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_sub_inner_const p.1 (-1) p.2)
/-- Continuity of `p ↦ svmLossClass1 p x` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem continuous_svmLossClass1_param (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ svmLossClass1 p x :=
  (funext fun p ↦ svmLossClass1_apply p x) ▸
    continuous_const.max ((continuous_fst.inner continuous_const).sub continuous_snd)
/-- Continuity of `p ↦ svmLossClass2 p y` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem continuous_svmLossClass2_param (y : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ svmLossClass2 p y :=
  (funext fun p ↦ svmLossClass2_apply p y) ▸
    continuous_const.max (continuous_snd.sub (continuous_fst.inner continuous_const))
/-- Uniform envelope bound `|svmLossClass1 p x| ≤ ‖x‖ + c` on `svmFeasibleSet n c`. -/
theorem abs_svmLossClass1_le {c : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ svmFeasibleSet n c) (x : EuclideanSpace ℝ (Fin n)) : |svmLossClass1 p x| ≤ ‖x‖ + c :=
  by rw [mem_svmFeasibleSet_iff] at hp; rw [svmLossClass1_apply, abs_of_nonneg (le_max_left _ _)]
     have hin := hp.1 ▸ abs_real_inner_le_norm p.1 x; rw [one_mul] at hin
     exact max_le (by linarith [norm_nonneg x, abs_nonneg p.2, hp.2])
       (by linarith [(abs_le.mp hin).2, (abs_le.mp hp.2).1])
/-- Uniform envelope bound `|svmLossClass2 p y| ≤ ‖y‖ + c` on `svmFeasibleSet n c`. -/
theorem abs_svmLossClass2_le {c : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ svmFeasibleSet n c) (y : EuclideanSpace ℝ (Fin n)) : |svmLossClass2 p y| ≤ ‖y‖ + c :=
  by rw [mem_svmFeasibleSet_iff] at hp; rw [svmLossClass2_apply, abs_of_nonneg (le_max_left _ _)]
     have hin := hp.1 ▸ abs_real_inner_le_norm p.1 y; rw [one_mul] at hin
     exact max_le (by linarith [norm_nonneg y, abs_nonneg p.2, hp.2])
       (by linarith [(abs_le.mp hin).1, (abs_le.mp hp.2).2])
/-- $1$-Lipschitz spatial modulus of `svmLossClass1` whenever `‖p.1‖ ≤ 1`. -/
theorem abs_svmLossClass1_add_sub_le {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : ‖p.1‖ ≤ 1)
    (x z : EuclideanSpace ℝ (Fin n)) : |svmLossClass1 p (x + z) - svmLossClass1 p x| ≤ ‖z‖ := by
  rw [svmLossClass1_apply, svmLossClass1_apply, max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ 0).trans ((show ⟪p.1, x + z⟫ - p.2 - (⟪p.1, x⟫ - p.2) =
    ⟪p.1, z⟫ by rw [inner_add_right]; ring) ▸ (abs_real_inner_le_norm p.1 z).trans
      (by nlinarith [norm_nonneg z]))
/-- $1$-Lipschitz spatial modulus of `svmLossClass2` whenever `‖p.1‖ ≤ 1`. -/
theorem abs_svmLossClass2_add_sub_le {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : ‖p.1‖ ≤ 1)
    (y z : EuclideanSpace ℝ (Fin n)) : |svmLossClass2 p (y + z) - svmLossClass2 p y| ≤ ‖z‖ := by
  rw [svmLossClass2_apply, svmLossClass2_apply, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [show p.2 - ⟪p.1, y + z⟫ - (p.2 - ⟪p.1, y⟫) = -⟪p.1, z⟫ by rw [inner_add_right]; ring, abs_neg]
  exact (abs_real_inner_le_norm p.1 z).trans (by nlinarith [norm_nonneg z])

/-! ### 2. Two-Sample Estimators, Strong Consistency, and Convex Bounds -/
section TwoSampleEstimators
variable {Θ X₁ X₂ Ω : Type*}
section TwoSamplePop
variable [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Two-sample population objective $\mathbb{E}_{P_1}[F_1(u, X)] + \mathbb{E}_{P_2}[F_2(u, Y)]$. -/
def twoSampleExpectedObj (P₁ : Measure X₁) (P₂ : Measure X₂) (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ)
    (u : Θ) : ℝ := expectedObjective P₁ F₁ u + expectedObjective P₂ F₂ u
theorem twoSampleExpectedObj_def (P₁ : Measure X₁) (P₂ : Measure X₂) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) (u : Θ) : twoSampleExpectedObj P₁ P₂ F₁ F₂ u =
      expectedObjective P₁ F₁ u + expectedObjective P₂ F₂ u := rfl
@[simp, grind =] theorem twoSampleExpectedObj_apply (P₁ : Measure X₁) (P₂ : Measure X₂)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) (u : Θ) : twoSampleExpectedObj P₁ P₂ F₁ F₂ u =
      expectedObjective P₁ F₁ u + expectedObjective P₂ F₂ u := rfl
/-- Two-sample population optimal value over $U \subseteq \Theta$. -/
def twoSampleStochOptVal (P₁ : Measure X₁) (P₂ : Measure X₂) (U : Set Θ) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) : ℝ := sInf (twoSampleExpectedObj P₁ P₂ F₁ F₂ '' U)
theorem twoSampleStochOptVal_def (P₁ : Measure X₁) (P₂ : Measure X₂) (U : Set Θ) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) : twoSampleStochOptVal P₁ P₂ U F₁ F₂ =
      sInf (twoSampleExpectedObj P₁ P₂ F₁ F₂ '' U) := rfl
/-- Two-sample population optimal solution set over $U \subseteq \Theta$. -/
def twoSampleStochOptSet (P₁ : Measure X₁) (P₂ : Measure X₂) (U : Set Θ) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) : Set Θ := {u ∈ U | IsMinOn (twoSampleExpectedObj P₁ P₂ F₁ F₂) U u}
theorem twoSampleStochOptSet_def (P₁ : Measure X₁) (P₂ : Measure X₂) (U : Set Θ) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) : twoSampleStochOptSet P₁ P₂ U F₁ F₂ =
      {u ∈ U | IsMinOn (twoSampleExpectedObj P₁ P₂ F₁ F₂) U u} := rfl
@[simp, grind =] theorem mem_twoSampleStochOptSet_iff {P₁ : Measure X₁} {P₂ : Measure X₂}
    {U : Set Θ} {F₁ : Θ → X₁ → ℝ} {F₂ : Θ → X₂ → ℝ} {u : Θ} :
    u ∈ twoSampleStochOptSet P₁ P₂ U F₁ F₂ ↔
      u ∈ U ∧ IsMinOn (twoSampleExpectedObj P₁ P₂ F₁ F₂) U u := Iff.rfl
end TwoSamplePop
/-- Two-sample SAA objective $\frac{1}{m_1}\sum_{i=1}^{m_1} F_1(u, \xi_{1,i}) +
\frac{1}{m_2}\sum_{j=1}^{m_2} F_2(u, \xi_{2,j})$. -/
def twoSampleSaaObj {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) (u : Θ) : ℝ := saaObjective ξ₁ F₁ u + saaObjective ξ₂ F₂ u
theorem twoSampleSaaObj_def {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (F₁ : Θ → X₁ → ℝ)
    (F₂ : Θ → X₂ → ℝ) (u : Θ) : twoSampleSaaObj ξ₁ ξ₂ F₁ F₂ u =
      saaObjective ξ₁ F₁ u + saaObjective ξ₂ F₂ u := rfl
@[simp, grind =] theorem twoSampleSaaObj_apply {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) (u : Θ) : twoSampleSaaObj ξ₁ ξ₂ F₁ F₂ u =
      saaObjective ξ₁ F₁ u + saaObjective ξ₂ F₂ u := rfl
/-- Two-sample SAA optimal value over $U \subseteq \Theta$. -/
def twoSampleSaaOptVal {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (U : Set Θ)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) : ℝ := sInf (twoSampleSaaObj ξ₁ ξ₂ F₁ F₂ '' U)
theorem twoSampleSaaOptVal_def {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (U : Set Θ)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) : twoSampleSaaOptVal ξ₁ ξ₂ U F₁ F₂ =
      sInf (twoSampleSaaObj ξ₁ ξ₂ F₁ F₂ '' U) := rfl
/-- Two-sample SAA optimal solution set over $U \subseteq \Theta$. -/
def twoSampleSaaOptSet {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (U : Set Θ)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (twoSampleSaaObj ξ₁ ξ₂ F₁ F₂) U u}
theorem twoSampleSaaOptSet_def {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → X₁) (ξ₂ : Fin m₂ → X₂) (U : Set Θ)
    (F₁ : Θ → X₁ → ℝ) (F₂ : Θ → X₂ → ℝ) : twoSampleSaaOptSet ξ₁ ξ₂ U F₁ F₂ =
      {u ∈ U | IsMinOn (twoSampleSaaObj ξ₁ ξ₂ F₁ F₂) U u} := rfl
@[simp, grind =] theorem mem_twoSampleSaaOptSet_iff {m₁ m₂ : ℕ} {ξ₁ : Fin m₁ → X₁}
    {ξ₂ : Fin m₂ → X₂} {U : Set Θ} {F₁ : Θ → X₁ → ℝ} {F₂ : Θ → X₂ → ℝ} {u : Θ} :
    u ∈ twoSampleSaaOptSet ξ₁ ξ₂ U F₁ F₂ ↔ u ∈ U ∧ IsMinOn (twoSampleSaaObj ξ₁ ξ₂ F₁ F₂) U u :=
  Iff.rfl

/-- Two-sample kernel-smoothed objective combining bandwidths $h_1$ and $h_2$ on $\xi_1, \xi_2$. -/
def twoSampleKernelObj (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n))
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) (u : Θ) : ℝ :=
  kernelSampleObjective K h₁ ξ₁ F₁ u + kernelSampleObjective K h₂ ξ₂ F₂ u
theorem twoSampleKernelObj_def (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n))
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) (u : Θ) : twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂ u =
      kernelSampleObjective K h₁ ξ₁ F₁ u + kernelSampleObjective K h₂ ξ₂ F₂ u := rfl
@[simp, grind =] theorem twoSampleKernelObj_apply (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ)
    {m₁ m₂ : ℕ} (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n))
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) (u : Θ) : twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂ u =
      kernelSampleObjective K h₁ ξ₁ F₁ u + kernelSampleObjective K h₂ ξ₂ F₂ u := rfl
/-- Two-sample kernel-smoothed optimal value over $U \subseteq \Theta$. -/
def twoSampleKernelOptVal (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) (U : Set Θ)
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂ '' U)
theorem twoSampleKernelOptVal_def (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) (U : Set Θ)
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) : twoSampleKernelOptVal K h₁ h₂ ξ₁ ξ₂ U F₁ F₂ =
      sInf (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂ '' U) := rfl
/-- Two-sample kernel-smoothed optimal solution set over $U \subseteq \Theta$. -/
def twoSampleKernelOptSet (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) (U : Set Θ)
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) : Set Θ :=
  {u ∈ U | IsMinOn (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂) U u}
theorem twoSampleKernelOptSet_def (K : EuclideanSpace ℝ (Fin n) → ℝ) (h₁ h₂ : ℝ) {m₁ m₂ : ℕ}
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) (U : Set Θ)
    (F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ) : twoSampleKernelOptSet K h₁ h₂ ξ₁ ξ₂ U F₁ F₂ =
      {u ∈ U | IsMinOn (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂) U u} := rfl
@[simp, grind =] theorem mem_twoSampleKernelOptSet_iff {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {h₁ h₂ : ℝ} {m₁ m₂ : ℕ} {ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)}
    {ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)} {U : Set Θ} {F₁ F₂ : Θ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : Θ} : u ∈ twoSampleKernelOptSet K h₁ h₂ ξ₁ ξ₂ U F₁ F₂ ↔
      u ∈ U ∧ IsMinOn (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ F₁ F₂) U u := Iff.rfl

private lemma twoSampleExpectedObj_eq_stochOptVal_of_mem [MeasurableSpace X₁] [MeasurableSpace X₂]
    {P₁ : Measure X₁} {P₂ : Measure X₂} {U : Set Θ} {F₁ : Θ → X₁ → ℝ} {F₂ : Θ → X₂ → ℝ} {u : Θ}
    (hu : u ∈ twoSampleStochOptSet P₁ P₂ U F₁ F₂) :
    twoSampleExpectedObj P₁ P₂ F₁ F₂ u = twoSampleStochOptVal P₁ P₂ U F₁ F₂ :=
  le_antisymm (le_csInf (Set.Nonempty.image _ ⟨u, hu.1⟩) <| by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv)
    (csInf_le ⟨_, by rintro _ ⟨_, hv, rfl⟩; exact hu.2 hv⟩ ⟨u, hu.1, rfl⟩)
private lemma abs_kernel_sub_saa_1lip {m : ℕ} (hm : 0 < m) {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    (ξ : Fin m → EuclideanSpace ℝ (Fin n)) {F : EuclideanSpace ℝ (Fin n) × ℝ →
      EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hlip : ∀ x z, |F p (x + z) - F p x| ≤ ‖z‖) {h : ℝ} (hh : 0 ≤ h) :
    |kernelSampleObjective K h ξ F p - saaObjective ξ F p| ≤ h * kernelAbsMoment K 1 := by
  simpa using abs_kernelSampleObjective_sub_saaObjective_le_sum_holder (ι := Unit) hm hK hK2 ξ
    (F := F) (u := p) (L := fun _ ↦ 1) (α := fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one, by norm_num⟩)
    (fun x z ↦ (hlip x z).trans_eq (by simp)) hh
/-- **Two-sample SAA downward bias**: for identically distributed class-1 and class-2 samples
with sample sizes $m_1 > 0$ and $m_2 > 0$,
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(m_1, m_2)}] \le \theta$. -/
theorem integral_twoSampleSaaOptVal_le_twoSampleStochOptVal [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Ω] {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {μ : Measure Ω} {P₁ : Measure X₁} {P₂ : Measure X₂} {X₁_seq : Fin m₁ → Ω → X₁}
    {X₂_seq : Fin m₂ → Ω → X₂} (hmeas₁ : ∀ i, AEMeasurable (X₁_seq i) μ)
    (hmeas₂ : ∀ j, AEMeasurable (X₂_seq j) μ) (hident₁ : ∀ i, μ.map (X₁_seq i) = P₁)
    (hident₂ : ∀ j, μ.map (X₂_seq j) = P₂) {U : Set Θ} (hU : U.Nonempty) {F₁ : Θ → X₁ → ℝ}
    {F₂ : Θ → X₂ → ℝ} (hint₁ : ∀ u ∈ U, Integrable (F₁ u) P₁)
    (hint₂ : ∀ u ∈ U, Integrable (F₂ u) P₂) (hbdd : ∀ᵐ ω ∂μ,
      BddBelow (twoSampleSaaObj (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) F₁ F₂ '' U))
    (hintVal : Integrable (fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
      F₁ F₂) μ) : ∫ ω, twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U F₁ F₂ ∂μ ≤
      twoSampleStochOptVal P₁ P₂ U F₁ F₂ := by
  refine le_csInf (hU.image _) ?_; rintro _ ⟨u, hu, rfl⟩
  have hsaa₁ : Integrable (fun ω ↦ saaObjective (fun i ↦ X₁_seq i ω) F₁ u) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      ((hident₁ i).symm ▸ hint₁ u hu).comp_aemeasurable (hmeas₁ i)).const_mul _
  have hsaa₂ : Integrable (fun ω ↦ saaObjective (fun j ↦ X₂_seq j ω) F₂ u) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      ((hident₂ j).symm ▸ hint₂ u hu).comp_aemeasurable (hmeas₂ j)).const_mul _
  have hint_le := integral_mono_ae hintVal (hsaa₁.add hsaa₂)
    (hbdd.mono fun ω hω ↦ csInf_le hω ⟨u, hu, rfl⟩)
  dsimp only [twoSampleSaaObj_apply, Pi.add_apply] at hint_le
  rwa [integral_add hsaa₁ hsaa₂,
    integral_saaObjective_eq_expectedObjective hm₁ hmeas₁ hident₁ (hint₁ u hu),
    integral_saaObjective_eq_expectedObjective hm₂ hmeas₂ hident₂ (hint₂ u hu)] at hint_le

private lemma kernelSampleObjective_sub_expectedObjective_tendsto_of_unif_saa
    {P : Measure (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K) {U : Set Θ}
    {F : Θ → EuclideanSpace ℝ (Fin n) → ℝ} (h1lip : ∀ u ∈ U, ∀ x z, |F u (x + z) - F u x| ≤ ‖z‖)
    {X_seq : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {m_seq : ℕ → ℕ} (hm : Tendsto m_seq atTop atTop)
    {h_seq : ℕ → ℝ} (hh : Tendsto h_seq atTop (𝓝 0)) {ω : Ω}
    (hsaa : TendstoUniformlyOn (fun (N : ℕ) (u : Θ) ↦ saaObjective (fun i : Fin N ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U) : TendstoUniformlyOn (fun (k : ℕ) (u : Θ) ↦
      kernelSampleObjective K (h_seq k) (fun i : Fin (m_seq k) ↦ X_seq i ω) F u)
      (expectedObjective P F) atTop U := by
  have hsaa_sub : TendstoUniformlyOn (fun (k : ℕ) (u : Θ) ↦
      saaObjective (fun i : Fin (m_seq k) ↦ X_seq i ω) F u) (expectedObjective P F) atTop U :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hm.eventually (Metric.tendstoUniformlyOn_iff.mp hsaa ε hε)
  rw [Metric.tendstoUniformlyOn_iff] at hsaa_sub ⊢; intro ε hε
  have hlim_bias : Tendsto (fun k : ℕ ↦ |h_seq k| * kernelAbsMoment K 1) atTop (𝓝 0) := by
    simpa using hh.abs.mul_const (kernelAbsMoment K 1)
  filter_upwards [hsaa_sub (ε / 2) (half_pos hε), hm.eventually (eventually_gt_atTop 0),
    (tendsto_order.mp hlim_bias).2 (ε / 2) (half_pos hε)] with k hk_saa hk_pos hk_bias u hu
  have hdis := abs_kernelSampleObjective_sub_saaObjective_le_sum_holder (ι := Unit) hk_pos hK hK2
    (fun i : Fin (m_seq k) ↦ X_seq i ω) (L := fun _ ↦ 1) (α := fun _ ↦ 1)
    (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) (fun x z ↦ (h1lip u hu x z).trans_eq (by simp))
    (abs_nonneg (h_seq k))
  have hkern_eq : kernelSampleObjective K |h_seq k| (fun i : Fin (m_seq k) ↦ X_seq i ω) F u =
      kernelSampleObjective K (h_seq k) (fun i : Fin (m_seq k) ↦ X_seq i ω) F u := by
    rcases le_total 0 (h_seq k) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, kernelSampleObjective_apply, kernelSampleObjective_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ F u (X_seq i ω + (-h_seq k) • z) * K z) =
          fun z ↦ F u (X_seq i ω + h_seq k • (-z)) * K (-z) from
        funext fun z ↦ by rw [smul_neg, neg_smul, hK.symm z],
        integral_neg_eq_self (fun z ↦ F u (X_seq i ω + h_seq k • z) * K z) volume]
  rw [hkern_eq] at hdis
  have hdiscrep : |saaObjective (fun i : Fin (m_seq k) ↦ X_seq i ω) F u -
      kernelSampleObjective K (h_seq k) (fun i : Fin (m_seq k) ↦ X_seq i ω) F u| ≤
      |h_seq k| * kernelAbsMoment K 1 := by
    rw [abs_sub_comm]; simpa [mul_comm, mul_assoc] using hdis
  have h1 := hk_saa u hu; rw [Real.dist_eq] at h1 ⊢
  exact (abs_sub_le _ (saaObjective (fun i : Fin (m_seq k) ↦ X_seq i ω) F u) _).trans_lt
    ((add_lt_add h1 (hdiscrep.trans_lt hk_bias)).trans_eq (add_halves ε))
private lemma svm_isCaratheodory_class1 (c : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsCaratheodoryFamilyOn P (svmFeasibleSet n c) svmLossClass1 :=
  isCaratheodoryFamilyOn_of_uniformModulus P (tendsto_mul_max_zero_nhdsGT 1)
    (fun _ hp x z ↦ (abs_svmLossClass1_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le x z).trans
      (by simp)) (fun x ↦ (continuous_svmLossClass1_param x).continuousOn)
private lemma svm_isCaratheodory_class2 (c : ℝ) (P : Measure (EuclideanSpace ℝ (Fin n))) :
    IsCaratheodoryFamilyOn P (svmFeasibleSet n c) svmLossClass2 :=
  isCaratheodoryFamilyOn_of_uniformModulus P (tendsto_mul_max_zero_nhdsGT 1)
    (fun _ hp y z ↦ (abs_svmLossClass2_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le y z).trans
      (by simp)) (fun y ↦ (continuous_svmLossClass2_param y).continuousOn)
private lemma continuousOn_twoSampleExpectedObj_svm (c : ℝ)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (hP₁ : Integrable norm P₁) (hP₂ : Integrable norm P₂) :
    ContinuousOn (twoSampleExpectedObj P₁ P₂ svmLossClass1 svmLossClass2) (svmFeasibleSet n c) :=
  (funext (twoSampleExpectedObj_apply P₁ P₂ svmLossClass1 svmLossClass2)) ▸
    ((continuousOn_expectedObjective (svm_isCaratheodory_class1 c P₁) (hP₁.add (integrable_const c))
        fun _ hp ↦ ae_of_all _ (abs_svmLossClass1_le hp)).add
      (continuousOn_expectedObjective (svm_isCaratheodory_class2 c P₂)
        (hP₂.add (integrable_const c)) fun _ hp ↦ ae_of_all _ (abs_svmLossClass2_le hp)))
/-- **Two-sample SVM strong consistency**: for $n > 0$, $c \ge 0$, symmetric probability density
kernel $K$ with finite positive second moments, integrable norms under $P_1$ and $P_2$,
sample-size sequences $m_1(k) \to \infty$ and $m_2(k) \to \infty$, bandwidths $h_1(k) \to 0$ and
$h_2(k) \to 0$, and pairwise independent i.i.d. sample sequences, both the two-sample SVM kernel
optimal value and optimal solution set converge almost surely to their population counterparts. -/
theorem ae_tendsto_svm_twoSampleKernelOptVal_and_excessDist [MeasurableSpace Ω]
    (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K)
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} (hP₁ : Integrable norm P₁)
    (hP₂ : Integrable norm P₂) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₁ m₂ : ℕ → ℕ} (hm₁ : Tendsto m₁ atTop atTop) (hm₂ : Tendsto m₂ atTop atTop)
    {h₁ h₂ : ℕ → ℝ} (hh₁ : Tendsto h₁ atTop (𝓝 0)) (hh₂ : Tendsto h₂ atTop (𝓝 0))
    {X_seq Y_seq : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ i, Measurable (X_seq i))
    (hY : ∀ j, Measurable (Y_seq j)) (hmapX : ∀ i, μ.map (X_seq i) = P₁)
    (hmapY : ∀ j, μ.map (Y_seq j) = P₂) (hindepX : Pairwise fun i j ↦ X_seq i ⟂ᵢ[μ] X_seq j)
    (hindepY : Pairwise fun i j ↦ Y_seq i ⟂ᵢ[μ] Y_seq j) :
    let U := svmFeasibleSet n c; ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ twoSampleKernelOptVal K (h₁ k) (h₂ k) (fun i : Fin (m₁ k) ↦ X_seq i ω)
        (fun j : Fin (m₂ k) ↦ Y_seq j ω) U svmLossClass1 svmLossClass2)
        atTop (𝓝 (twoSampleStochOptVal P₁ P₂ U svmLossClass1 svmLossClass2)) ∧
      Tendsto (fun k ↦ excessDist (twoSampleKernelOptSet K (h₁ k) (h₂ k)
        (fun i : Fin (m₁ k) ↦ X_seq i ω) (fun j : Fin (m₂ k) ↦ Y_seq j ω)
        U svmLossClass1 svmLossClass2) (twoSampleStochOptSet P₁ P₂ U svmLossClass1 svmLossClass2))
        atTop (𝓝 0) := by
  intro U; have _ := svmFeasibleSet_nonempty hn hc; have hU_comp := isCompact_svmFeasibleSet n c
  have _ : IsProbabilityMeasure P₁ :=
    (hmapX 0) ▸ (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure P₂ :=
    (hmapY 0) ▸ (Measure.isProbabilityMeasure_map_iff (hY 0).aemeasurable).mpr inferInstance
  have hcont_exp := continuousOn_twoSampleExpectedObj_svm c P₁ P₂ hP₁ hP₂
  filter_upwards [ae_tendstoUniformlyOn_saaObjective hU_comp (svm_isCaratheodory_class1 c P₁)
      (hP₁.add (integrable_const c)) (fun _ hp ↦ abs_svmLossClass1_le hp) hX hmapX hindepX,
    ae_tendstoUniformlyOn_saaObjective hU_comp (svm_isCaratheodory_class2 c P₂)
      (hP₂.add (integrable_const c)) (fun _ hp ↦ abs_svmLossClass2_le hp) hY hmapY hindepY] with
    ω hω₁ hω₂
  have hk_sum : TendstoUniformlyOn (fun (k : ℕ) p ↦ twoSampleKernelObj K (h₁ k) (h₂ k)
      (fun i : Fin (m₁ k) ↦ X_seq i ω) (fun j : Fin (m₂ k) ↦ Y_seq j ω)
      svmLossClass1 svmLossClass2 p)
      (twoSampleExpectedObj P₁ P₂ svmLossClass1 svmLossClass2) atTop U := by
    have hk1 := Metric.tendstoUniformlyOn_iff.mp
      (kernelSampleObjective_sub_expectedObjective_tendsto_of_unif_saa hK hK2
        (fun p hp ↦ abs_svmLossClass1_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le) hm₁ hh₁ hω₁)
    have hk2 := Metric.tendstoUniformlyOn_iff.mp
      (kernelSampleObjective_sub_expectedObjective_tendsto_of_unif_saa hK hK2
        (fun p hp ↦ abs_svmLossClass2_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le) hm₂ hh₂ hω₂)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hk1 (ε / 2) (half_pos hε), hk2 (ε / 2) (half_pos hε)] with k h1 h2 p hp
    have hd1 := h1 p hp; have hd2 := h2 p hp; rw [Real.dist_eq] at hd1 hd2 ⊢
    rw [twoSampleExpectedObj_apply, twoSampleKernelObj_apply]
    have hsum := (abs_add_le (expectedObjective P₁ svmLossClass1 p -
      kernelSampleObjective K (h₁ k) (fun i : Fin (m₁ k) ↦ X_seq i ω) svmLossClass1 p)
      (expectedObjective P₂ svmLossClass2 p - kernelSampleObjective K (h₂ k)
        (fun j : Fin (m₂ k) ↦ Y_seq j ω) svmLossClass2 p)).trans_lt (add_lt_add hd1 hd2)
    convert hsum.trans_eq (add_halves ε) using 2; ring
  rw [twoSampleStochOptVal_def, twoSampleStochOptSet_def]
  simp_rw [twoSampleKernelOptVal_def, twoSampleKernelOptSet_def]
  exact ⟨tendsto_sInf_image_of_tendstoUniformlyOn hU_comp hcont_exp hk_sum,
    tendsto_excessDist_isMinOn_of_tendstoUniformlyOn hU_comp hcont_exp hk_sum⟩
/-- **Samplewise two-sample SVM convex sandwich**: for any $m_1 > 0, m_2 > 0$ and $h_1, h_2 \ge 0$,
$\theta_{\mathrm{SAA}}^{(m_1, m_2)} \le \theta_K^{(m_1, m_2)} \le
\theta_{\mathrm{SAA}}^{(m_1, m_2)} + \bar{m}_1(K)(h_1 + h_2)$. -/
theorem svm_twoSampleSaaOptVal_le_and_kernelOptVal_le_add {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (c : ℝ) {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n)) (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) :
    let U := svmFeasibleSet n c
    twoSampleSaaOptVal ξ₁ ξ₂ U svmLossClass1 svmLossClass2 ≤
      twoSampleKernelOptVal K h₁ h₂ ξ₁ ξ₂ U svmLossClass1 svmLossClass2 ∧
    twoSampleKernelOptVal K h₁ h₂ ξ₁ ξ₂ U svmLossClass1 svmLossClass2 ≤
      twoSampleSaaOptVal ξ₁ ξ₂ U svmLossClass1 svmLossClass2 + kernelAbsMoment K 1 * (h₁ + h₂) := by
  intro U; have hU_comp := isCompact_svmFeasibleSet n c
  have hobj_ge : ∀ p ∈ U, twoSampleSaaObj ξ₁ ξ₂ svmLossClass1 svmLossClass2 p ≤
      twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ svmLossClass1 svmLossClass2 p := fun p hp ↦ add_le_add
    (saaObjective_le_kernelSampleObjective_of_convexOn hK h₁ ξ₁ (convexOn_svmLossClass1 p) fun i ↦
      integrable_shift_1lip hK hK2 (abs_svmLossClass1_add_sub_le
        (mem_svmFeasibleSet_iff.mp hp).1.le) (ξ₁ i) h₁)
    (saaObjective_le_kernelSampleObjective_of_convexOn hK h₂ ξ₂ (convexOn_svmLossClass2 p) fun j ↦
      integrable_shift_1lip hK hK2 (abs_svmLossClass2_add_sub_le
        (mem_svmFeasibleSet_iff.mp hp).1.le) (ξ₂ j) h₂)
  have hobj_diff : ∀ p ∈ U, |twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ svmLossClass1 svmLossClass2 p -
      twoSampleSaaObj ξ₁ ξ₂ svmLossClass1 svmLossClass2 p| ≤ kernelAbsMoment K 1 * (h₁ + h₂) :=
    fun p hp ↦ by
      have hd1 := abs_kernel_sub_saa_1lip hm₁ hK hK2 ξ₁
        (abs_svmLossClass1_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le) hh₁
      have hd2 := abs_kernel_sub_saa_1lip hm₂ hK hK2 ξ₂
        (abs_svmLossClass2_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le) hh₂
      rw [twoSampleKernelObj_apply, twoSampleSaaObj_apply]
      have hsub : kernelSampleObjective K h₁ ξ₁ svmLossClass1 p +
            kernelSampleObjective K h₂ ξ₂ svmLossClass2 p -
            (saaObjective ξ₁ svmLossClass1 p + saaObjective ξ₂ svmLossClass2 p) =
          (kernelSampleObjective K h₁ ξ₁ svmLossClass1 p - saaObjective ξ₁ svmLossClass1 p) +
            (kernelSampleObjective K h₂ ξ₂ svmLossClass2 p -
              saaObjective ξ₂ svmLossClass2 p) := by ring
      exact (hsub ▸ abs_add_le _ _).trans (by linarith)
  have hbdd_saa : BddBelow (twoSampleSaaObj ξ₁ ξ₂ svmLossClass1 svmLossClass2 '' U) :=
    (hU_comp.image_of_continuousOn <| (funext (twoSampleSaaObj_apply ξ₁ ξ₂ svmLossClass1
      svmLossClass2)) ▸ ((continuousOn_saaObjective (fun x ↦
        (continuous_svmLossClass1_param x).continuousOn) ξ₁).add (continuousOn_saaObjective
          (fun y ↦ (continuous_svmLossClass2_param y).continuousOn) ξ₂))).bddBelow
  rcases U.eq_empty_or_nonempty with hUemp | hUne
  · rw [hUemp, twoSampleSaaOptVal_def, twoSampleKernelOptVal_def]
    simpa [hUemp] using mul_nonneg (kernelAbsMoment_nonneg hK.nonneg 1) (add_nonneg hh₁ hh₂)
  · refine ⟨le_csInf (hUne.image _) (forall_mem_image.mpr fun p hp ↦
        (csInf_le hbdd_saa ⟨p, hp, rfl⟩).trans (hobj_ge p hp)),
      sub_le_iff_le_add.mp (le_csInf (hUne.image _) (forall_mem_image.mpr fun p hp ↦ ?_))⟩
    have hk := csInf_le ⟨_, forall_mem_image.mpr fun q hq ↦
      (csInf_le hbdd_saa ⟨q, hq, rfl⟩).trans (hobj_ge q hq)⟩ ⟨p, hp, rfl⟩
    rw [← twoSampleKernelOptVal_def] at hk; linarith [le_of_abs_le (hobj_diff p hp)]

private lemma continuousOn_twoSampleKernelObj_svm {m₁ m₂ : ℕ} (c : ℝ)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) (h₁ h₂ : ℝ) (ξ₁ : Fin m₁ → EuclideanSpace ℝ (Fin n))
    (ξ₂ : Fin m₂ → EuclideanSpace ℝ (Fin n)) : ContinuousOn
      (twoSampleKernelObj K h₁ h₂ ξ₁ ξ₂ svmLossClass1 svmLossClass2) (svmFeasibleSet n c) := by
  let w : ℝ → ℝ := fun t ↦ max 0 t
  have hw_vol : ∀ h : ℝ, Integrable (fun z ↦ w (|h| * ‖z‖) * K z) volume := fun h ↦
    (show (fun z : EuclideanSpace ℝ (Fin n) ↦ w (|h| * ‖z‖) * K z) =
        fun z ↦ |h| * (‖z‖ ^ (1 : ℝ) * K z) from funext fun z ↦ by
      dsimp [w]; rw [max_eq_right (mul_nonneg (abs_nonneg h) (norm_nonneg z)),
        Real.rpow_one]; ring) ▸ (integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
          ⟨zero_le_one, by norm_num⟩).const_mul |h|
  exact (funext (twoSampleKernelObj_apply K h₁ h₂ ξ₁ ξ₂ svmLossClass1 svmLossClass2)) ▸
    ((continuousOn_kernelSampleObjective (ω := fun _ t ↦ w t) hK.nonneg hK.integrable (h := h₁)
        (U := svmFeasibleSet n c) (F := svmLossClass1) (fun p _ ↦ measurable_svmLossClass1 p)
        (fun x ↦ (continuous_svmLossClass1_param x).continuousOn) (ξ := ξ₁) (fun p hp x z ↦
          (abs_svmLossClass1_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le x z).trans
            (le_max_right 0 _)) (fun _ ↦ hw_vol h₁)).add
      (continuousOn_kernelSampleObjective (ω := fun _ t ↦ w t) hK.nonneg hK.integrable (h := h₂)
        (U := svmFeasibleSet n c) (F := svmLossClass2) (fun p _ ↦ measurable_svmLossClass2 p)
        (fun y ↦ (continuous_svmLossClass2_param y).continuousOn) (ξ := ξ₂) (fun p hp y z ↦
          (abs_svmLossClass2_add_sub_le (mem_svmFeasibleSet_iff.mp hp).1.le y z).trans
            (le_max_right 0 _)) (fun _ ↦ hw_vol h₂)))
private lemma integrable_svm_saa [MeasurableSpace Ω] {m : ℕ} (c : ℝ) {μ : Measure Ω}
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] (hP : Integrable norm P)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, μ.map (X i) = P) {G : Θ → EuclideanSpace ℝ (Fin n) → ℝ} {p : Θ}
    (hGm : Measurable (G p)) (hGb : ∀ x, |G p x| ≤ ‖x‖ + c) :
    Integrable (G p) P ∧ Integrable (fun ω ↦ saaObjective (fun i ↦ X i ω) G p) μ :=
  have hp : Integrable (G p) P := (hP.add (integrable_const c)).mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hGb x)
  ⟨hp, (integrable_finsetSum Finset.univ fun i _ ↦
    ((hident i).symm ▸ hp).comp_aemeasurable (hX i).aemeasurable).const_mul _⟩
private lemma measurable_shift_integral {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (h : ℝ) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ∫ z, F (x + h • z) * K z ∂volume := by
  let K₀ := hK.integrable.aestronglyMeasurable.mk K
  exact (funext fun x ↦ integral_congr_ae (hK.integrable.aestronglyMeasurable.ae_eq_mk.mono
    fun z hz ↦ congrArg (F (x + h • z) * ·) hz)) ▸ ((hF.comp (continuous_fst.add
      ((continuous_const_smul h).comp continuous_snd)).measurable).mul
      (hK.integrable.aestronglyMeasurable.measurable_mk.comp
        measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
private lemma memLp_twoSampleOptVal_svm [MeasurableSpace Ω] {m₁ m₂ : ℕ} (hn : 0 < n)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {c : ℝ} (hc : 0 ≤ c) {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsSymmetricDensityKernel K) (hK2 : HasPosFiniteSecondMoment K) {h₁ h₂ : ℝ}
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} (hP₁ : MemLp norm 2 P₁) (hP₂ : MemLp norm 2 P₂)
    {X₁_seq : Fin m₁ → Ω → EuclideanSpace ℝ (Fin n)}
    {X₂_seq : Fin m₂ → Ω → EuclideanSpace ℝ (Fin n)} (hX₁ : ∀ i, Measurable (X₁_seq i))
    (hX₂ : ∀ j, Measurable (X₂_seq j)) (hident₁ : ∀ i, μ.map (X₁_seq i) = P₁)
    (hident₂ : ∀ j, μ.map (X₂_seq j) = P₂) :
    MemLp (fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
      (svmFeasibleSet n c) svmLossClass1 svmLossClass2) 2 μ ∧
    MemLp (fun ω ↦ twoSampleKernelOptVal K h₁ h₂ (fun i ↦ X₁_seq i ω)
      (fun j ↦ X₂_seq j ω) (svmFeasibleSet n c) svmLossClass1 svmLossClass2) 2 μ := by
  let U := svmFeasibleSet n c; have hU_comp := isCompact_svmFeasibleSet n c
  have hUne := svmFeasibleSet_nonempty hn hc
  have hm_saa : Measurable fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω)
      (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2 := by
    simp_rw [twoSampleSaaOptVal_def]; exact measurable_sInf_compact hU_comp (fun ω ↦
      (funext (twoSampleSaaObj_apply _ _ svmLossClass1 svmLossClass2)) ▸
        ((continuousOn_saaObjective (fun x ↦ (continuous_svmLossClass1_param x).continuousOn) _).add
          (continuousOn_saaObjective (fun y ↦ (continuous_svmLossClass2_param y).continuousOn) _)))
      fun p _ ↦ (funext fun ω ↦ twoSampleSaaObj_apply (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
        svmLossClass1 svmLossClass2 p) ▸ ((measurable_const.mul (Finset.measurable_sum Finset.univ
          fun i _ ↦ (measurable_svmLossClass1 p).comp (hX₁ i))).add (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_svmLossClass2 p).comp (hX₂ j))))
  have hm_kern : Measurable fun ω ↦ twoSampleKernelOptVal K h₁ h₂ (fun i ↦ X₁_seq i ω)
      (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2 := by
    simp_rw [twoSampleKernelOptVal_def]; exact measurable_sInf_compact hU_comp
      (fun ω ↦ continuousOn_twoSampleKernelObj_svm c hK hK2 h₁ h₂ _ _) fun p _ ↦
      (funext fun ω ↦ twoSampleKernelObj_apply K h₁ h₂ (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
        svmLossClass1 svmLossClass2 p) ▸ ((measurable_const.mul (Finset.measurable_sum Finset.univ
          fun i _ ↦ (measurable_shift_integral hK h₁ (measurable_svmLossClass1 p)).comp
            (hX₁ i))).add (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
              (measurable_shift_integral hK h₂ (measurable_svmLossClass2 p)).comp (hX₂ j))))
  have hdom_saa : MemLp (fun ω ↦ (m₁ : ℝ)⁻¹ * ∑ i : Fin m₁, (‖X₁_seq i ω‖ + c) +
      (m₂ : ℝ)⁻¹ * ∑ j : Fin m₂, (‖X₂_seq j ω‖ + c)) 2 μ :=
    ((memLp_finset_sum_fin _ fun i ↦ ((memLp_map_measure_iff ((hident₁ i).symm ▸
      hP₁.aestronglyMeasurable) (hX₁ i).aemeasurable).mp ((hident₁ i).symm ▸ hP₁)).add
        (memLp_const c)).const_mul _).add ((memLp_finset_sum_fin _ fun j ↦
          ((memLp_map_measure_iff ((hident₂ j).symm ▸ hP₂.aestronglyMeasurable)
            (hX₂ j).aemeasurable).mp ((hident₂ j).symm ▸ hP₂)).add (memLp_const c)).const_mul _)
  have hsaa_lp : MemLp (fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
      svmLossClass1 svmLossClass2) 2 μ := hdom_saa.mono' hm_saa.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; refine abs_sInf_image_le_of_dom hUne fun p hp ↦ ?_
      rw [twoSampleSaaObj_apply, saaObjective_apply, saaObjective_apply]
      have havg : ∀ {k : ℕ} (f g : Fin k → ℝ), (∀ i, |f i| ≤ g i) →
          |(k : ℝ)⁻¹ * ∑ i, f i| ≤ (k : ℝ)⁻¹ * ∑ i, g i := fun f g hfg ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hfg i)) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add (havg _ _ fun _ ↦ abs_svmLossClass1_le hp _)
        (havg _ _ fun _ ↦ abs_svmLossClass2_le hp _)))
  refine ⟨hsaa_lp, (hsaa_lp.norm.add (memLp_const (kernelAbsMoment K 1 * (h₁ + h₂)))).mono'
    hm_kern.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)⟩
  have hsand := svm_twoSampleSaaOptVal_le_and_kernelOptVal_le_add hm₁ hm₂ c hK hK2 hh₁ hh₂
    (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
  have hC0 := mul_nonneg (kernelAbsMoment_nonneg hK.nonneg 1) (add_nonneg hh₁ hh₂)
  dsimp only [Pi.add_apply]; simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (twoSampleSaaOptVal (fun i ↦ X₁_seq i ω)
    (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2), hsand.1],
    by linarith [le_abs_self (twoSampleSaaOptVal (fun i ↦ X₁_seq i ω)
      (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2), hsand.2]⟩
/-- **Two-sample SVM bias-magnitude reduction** on $(0, h^*)$ under strict downward SAA bias
$\mathbb{E}[\theta_{\mathrm{SAA}}^{(m_1, m_2)}] < \theta$ ($m_1 > 0, m_2 > 0$). -/
theorem exists_bandwidth_svm_abs_kernelOptVal_bias_le [MeasurableSpace Ω] {m₁ m₂ : ℕ}
    (hn : 0 < n) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {c : ℝ} (hc : 0 ≤ c)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} (hP₁ : MemLp norm 2 P₁) (hP₂ : MemLp norm 2 P₂)
    {X₁_seq : Fin m₁ → Ω → EuclideanSpace ℝ (Fin n)}
    {X₂_seq : Fin m₂ → Ω → EuclideanSpace ℝ (Fin n)} (hX₁ : ∀ i, Measurable (X₁_seq i))
    (hX₂ : ∀ j, Measurable (X₂_seq j)) (hident₁ : ∀ i, μ.map (X₁_seq i) = P₁)
    (hident₂ : ∀ j, μ.map (X₂_seq j) = P₂)
    (hsaa_lt : ∫ ω, twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
      (svmFeasibleSet n c) svmLossClass1 svmLossClass2 ∂μ <
      twoSampleStochOptVal P₁ P₂ (svmFeasibleSet n c) svmLossClass1 svmLossClass2) :
    let U := svmFeasibleSet n c; ∃ h_star > 0, ∀ h₁ ∈ Ioo 0 h_star, ∀ h₂ ∈ Ioo 0 h_star,
      |∫ ω, twoSampleKernelOptVal K h₁ h₂ (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
          svmLossClass1 svmLossClass2 ∂μ -
        twoSampleStochOptVal P₁ P₂ U svmLossClass1 svmLossClass2| ≤
      |∫ ω, twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
          svmLossClass1 svmLossClass2 ∂μ -
        twoSampleStochOptVal P₁ P₂ U svmLossClass1 svmLossClass2| := by
  intro U; have hU_comp := isCompact_svmFeasibleSet n c; have hUne := svmFeasibleSet_nonempty hn hc
  have _ : IsProbabilityMeasure P₁ :=
    (hident₁ ⟨0, hm₁⟩) ▸ (Measure.isProbabilityMeasure_map_iff (hX₁ ⟨0, hm₁⟩).aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure P₂ :=
    (hident₂ ⟨0, hm₂⟩) ▸ (Measure.isProbabilityMeasure_map_iff (hX₂ ⟨0, hm₂⟩).aemeasurable).mpr ‹_›
  obtain ⟨p_hat, hp_hat_U, hp_hat_min⟩ := hU_comp.exists_isMinOn hUne
    (continuousOn_twoSampleExpectedObj_svm c P₁ P₂ (hP₁.integrable one_le_two)
      (hP₂.integrable one_le_two))
  have hC1_pos : 0 < kernelAbsMoment K 1 :=
    kernelAbsMoment_pos_of_hasPosFiniteSecondMoment hn hK hK2 ⟨zero_le_one, by norm_num⟩
  let θ := twoSampleStochOptVal P₁ P₂ U svmLossClass1 svmLossClass2
  let θ_S : Ω → ℝ := fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
    svmLossClass1 svmLossClass2
  let Δ := θ - ∫ ω, θ_S ω ∂μ; let h_star := Δ / (2 * kernelAbsMoment K 1)
  refine ⟨h_star, div_pos (sub_pos.mpr hsaa_lt) (by positivity), fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  have hmem := memLp_twoSampleOptVal_svm hn hm₁ hm₂ hc hK hK2 hh₁.1.le hh₂.1.le hP₁ hP₂ hX₁ hX₂
    hident₁ hident₂
  let θ_K : Ω → ℝ := fun ω ↦ twoSampleKernelOptVal K h₁ h₂ (fun i ↦ X₁_seq i ω)
    (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2
  have hmean_lo : ∫ ω, θ_S ω ∂μ ≤ ∫ ω, θ_K ω ∂μ :=
    integral_mono_ae (hmem.1.integrable one_le_two) (hmem.2.integrable one_le_two)
      (ae_of_all _ fun ω ↦ (svm_twoSampleSaaOptVal_le_and_kernelOptVal_le_add hm₁ hm₂ c hK hK2
        hh₁.1.le hh₂.1.le (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)).1)
  obtain ⟨hint_phat₁, hint_saa₁⟩ := integrable_svm_saa c (hP₁.integrable one_le_two) hX₁ hident₁
    (measurable_svmLossClass1 p_hat) (abs_svmLossClass1_le hp_hat_U)
  obtain ⟨hint_phat₂, hint_saa₂⟩ := integrable_svm_saa c (hP₂.integrable one_le_two) hX₂ hident₂
    (measurable_svmLossClass2 p_hat) (abs_svmLossClass2_le hp_hat_U)
  let C_hi : ℝ := kernelAbsMoment K 1 * (h₁ + h₂)
  have hint_saa12 : Integrable (fun ω ↦ saaObjective (fun i ↦ X₁_seq i ω) svmLossClass1 p_hat +
      saaObjective (fun j ↦ X₂_seq j ω) svmLossClass2 p_hat) μ := hint_saa₁.add hint_saa₂
  have hae_hi : θ_K ≤ᵐ[μ] fun ω ↦ (saaObjective (fun i ↦ X₁_seq i ω) svmLossClass1 p_hat +
      saaObjective (fun j ↦ X₂_seq j ω) svmLossClass2 p_hat) + C_hi := ae_of_all _ fun ω ↦ by
    have hk_le := csInf_le (hU_comp.image_of_continuousOn (continuousOn_twoSampleKernelObj_svm c
      hK hK2 h₁ h₂ (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω))).bddBelow ⟨p_hat, hp_hat_U, rfl⟩
    rw [← twoSampleKernelOptVal_def, twoSampleKernelObj_apply] at hk_le
    have h1b := (abs_le.mp (abs_kernel_sub_saa_1lip hm₁ hK hK2 (fun i ↦ X₁_seq i ω)
      (abs_svmLossClass1_add_sub_le (mem_svmFeasibleSet_iff.mp hp_hat_U).1.le) hh₁.1.le)).2
    have h2b := (abs_le.mp (abs_kernel_sub_saa_1lip hm₂ hK hK2 (fun j ↦ X₂_seq j ω)
      (abs_svmLossClass2_add_sub_le (mem_svmFeasibleSet_iff.mp hp_hat_U).1.le) hh₂.1.le)).2
    exact hk_le.trans ((add_le_add (by linarith) (by linarith) :
      _ ≤ (saaObjective (fun i ↦ X₁_seq i ω) svmLossClass1 p_hat + h₁ * kernelAbsMoment K 1) +
        (saaObjective (fun j ↦ X₂_seq j ω) svmLossClass2 p_hat +
          h₂ * kernelAbsMoment K 1)).trans_eq (by dsimp [C_hi]; ring))
  have hint_hi := integral_le_add_const_of_ae (hmem.2.integrable one_le_two) hint_saa12 hae_hi
  rw [integral_add hint_saa₁ hint_saa₂,
    integral_saaObjective_eq_expectedObjective hm₁ (fun i ↦ (hX₁ i).aemeasurable) hident₁
      hint_phat₁, integral_saaObjective_eq_expectedObjective hm₂ (fun j ↦ (hX₂ j).aemeasurable)
      hident₂ hint_phat₂, ← twoSampleExpectedObj_apply P₁ P₂ svmLossClass1 svmLossClass2 p_hat,
    twoSampleExpectedObj_eq_stochOptVal_of_mem (mem_twoSampleStochOptSet_iff.mpr
      ⟨hp_hat_U, hp_hat_min⟩)] at hint_hi
  have hsum_le : C_hi ≤ Δ := (mul_le_mul_of_nonneg_left (by linarith [hh₁.2, hh₂.2] :
      h₁ + h₂ ≤ 2 * h_star) hC1_pos.le).trans_eq (by
    dsimp [h_star]; rw [← mul_assoc, mul_comm _ (2 : ℝ)]
    exact mul_div_cancel₀ Δ (by change 2 * kernelAbsMoment K 1 ≠ 0; positivity))
  rw [abs_of_neg (sub_neg.mpr hsaa_lt), neg_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- **Turnkey two-sample SVM convex bias reduction, MAD, SD, and RMSE bounds** under
`MemLp norm 2 P₁` and `MemLp norm 2 P₂` ($m_1 > 0, m_2 > 0$). -/
theorem exists_bandwidth_svm_convex_bounds [MeasurableSpace Ω] {m₁ m₂ : ℕ}
    (hn : 0 < n) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {c : ℝ} (hc : 0 ≤ c)
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSymmetricDensityKernel K)
    (hK2 : HasPosFiniteSecondMoment K) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))} (hP₁ : MemLp norm 2 P₁) (hP₂ : MemLp norm 2 P₂)
    {X₁_seq : Fin m₁ → Ω → EuclideanSpace ℝ (Fin n)}
    {X₂_seq : Fin m₂ → Ω → EuclideanSpace ℝ (Fin n)} (hX₁ : ∀ i, Measurable (X₁_seq i))
    (hX₂ : ∀ j, Measurable (X₂_seq j)) (hident₁ : ∀ i, μ.map (X₁_seq i) = P₁)
    (hident₂ : ∀ j, μ.map (X₂_seq j) = P₂)
    (hsaa_lt : ∫ ω, twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)
      (svmFeasibleSet n c) svmLossClass1 svmLossClass2 ∂μ <
      twoSampleStochOptVal P₁ P₂ (svmFeasibleSet n c) svmLossClass1 svmLossClass2) :
    let U := svmFeasibleSet n c; let θ := twoSampleStochOptVal P₁ P₂ U svmLossClass1 svmLossClass2
    let θ_S : Ω → ℝ := fun ω ↦ twoSampleSaaOptVal (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U
      svmLossClass1 svmLossClass2
    let θ_K : ℝ → ℝ → Ω → ℝ := fun h₁ h₂ ω ↦ twoSampleKernelOptVal K h₁ h₂
      (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω) U svmLossClass1 svmLossClass2
    ∃ h_star > 0, ∀ h₁ ∈ Ioo 0 h_star, ∀ h₂ ∈ Ioo 0 h_star,
      (|∫ ω, θ_K h₁ h₂ ω ∂μ - θ| ≤ |∫ ω, θ_S ω ∂μ - θ|) ∧
      (∫ ω, |θ_K h₁ h₂ ω - ∫ ω', θ_K h₁ h₂ ω' ∂μ| ∂μ ≤
        ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + kernelAbsMoment K 1 * (h₁ + h₂)) ∧
      ((∫ ω, (θ_K h₁ h₂ ω - ∫ ω', θ_K h₁ h₂ ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + kernelAbsMoment K 1 * (h₁ + h₂)) ∧
      ((∫ ω, (θ_K h₁ h₂ ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
        (∫ ω, (θ_S ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + kernelAbsMoment K 1 * (h₁ + h₂)) := by
  intro U θ θ_S θ_K; obtain ⟨h_star, hh_star, hbias⟩ :=
    exists_bandwidth_svm_abs_kernelOptVal_bias_le hn hm₁ hm₂ hc hK hK2 hP₁ hP₂ hX₁ hX₂ hident₁
      hident₂ hsaa_lt
  refine ⟨h_star, hh_star, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  have hmem := memLp_twoSampleOptVal_svm hn hm₁ hm₂ hc hK hK2 hh₁.1.le hh₂.1.le hP₁ hP₂ hX₁ hX₂
    hident₁ hident₂
  exact ⟨hbias h₁ hh₁ h₂ hh₂, twoSample_disp_and_rmse_of_sandwich (mul_nonneg
      (kernelAbsMoment_nonneg hK.nonneg 1) (add_nonneg hh₁.1.le hh₂.1.le)) hmem.1 hmem.2 fun ω ↦
    svm_twoSampleSaaOptVal_le_and_kernelOptVal_le_add hm₁ hm₂ c hK hK2 hh₁.1.le hh₂.1.le
      (fun i ↦ X₁_seq i ω) (fun j ↦ X₂_seq j ω)⟩
end TwoSampleEstimators
/-! ### 3. Active Two-Sample SVM Bias-Reduction Witness -/
private lemma integral_bool_half (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have hf := Integrable.smul_measure (μ := Measure.dirac false) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  have ht := Integrable.smul_measure (μ := Measure.dirac true) (c := (1 / 2 : ℝ≥0∞))
    (integrable_dirac (f := f) (by simp [Real.eNorm_eq_ofReal_abs])) (by norm_num)
  rw [integral_add_measure hf ht, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]; simp [ENNReal.toReal_inv]
/-- Active `[Nontrivial]` two-sample SVM witness on `EuclideanSpace ℝ (Fin 1)` ($n = 1$, $c = 1$,
$m_1 = m_2 = 1$) with `uniformBallKernel 1` and symmetric Rademacher marginals: verifies
non-vacuity and separation of `svmFeasibleSet 1 1`, exact population optimal value $\theta = 1$,
strict downward SAA bias $\mathbb{E}[\theta_{\mathrm{SAA}}] = 0 < 1$, strictly positive
equal-bandwidth kernel optimal value $\theta_K(h, h) = h \bar{m}_1(K) > 0$, strict bias-magnitude
reduction on $(0, \bar{m}_1(K)^{-1})$, and turnkey two-sample $(h_1, h_2)$ bounds. -/
theorem exists_nontrivial_svm_twoSample_witness :
    (let U := svmFeasibleSet 1 1; let K : EuclideanSpace ℝ (Fin 1) → ℝ := uniformBallKernel 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • .dirac true
    let X₀ : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then e₀ else -e₀; let P := μ.map X₀
    let θ := twoSampleStochOptVal P P U svmLossClass1 svmLossClass2
    let θ_S : Bool → ℝ := fun ω ↦ twoSampleSaaOptVal (fun _ : Fin 1 ↦ X₀ ω) (fun _ : Fin 1 ↦ X₀ ω)
      U svmLossClass1 svmLossClass2
    let θ_K : ℝ → ℝ → Bool → ℝ := fun h₁ h₂ ω ↦ twoSampleKernelOptVal K h₁ h₂
      (fun _ : Fin 1 ↦ X₀ ω) (fun _ : Fin 1 ↦ X₀ ω) U svmLossClass1 svmLossClass2
    Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧ IsCompact U ∧ U.Nontrivial ∧
      (e₀, (0 : ℝ)) ∈ U ∧ ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∉ U ∧
      IsSymmetricDensityKernel K ∧ HasPosFiniteSecondMoment K ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ θ = 1 ∧ ∫ ω, θ_S ω ∂μ = 0 ∧
      ∫ ω, θ_S ω ∂μ < θ ∧ (∀ h > 0, ∀ ω, 0 < θ_K h h ω ∧ θ_K h h ω = h * kernelAbsMoment K 1) ∧
      (∀ h ∈ Ioo 0 (kernelAbsMoment K 1)⁻¹, |∫ ω, θ_K h h ω ∂μ - θ| < |∫ ω, θ_S ω ∂μ - θ|) ∧
      ∃ h_star > 0, ∀ h₁ ∈ Ioo 0 h_star, ∀ h₂ ∈ Ioo 0 h_star,
        (|∫ ω, θ_K h₁ h₂ ω ∂μ - θ| ≤ |∫ ω, θ_S ω ∂μ - θ|) ∧
        (∫ ω, |θ_K h₁ h₂ ω - ∫ ω', θ_K h₁ h₂ ω' ∂μ| ∂μ ≤
          ∫ ω, |θ_S ω - ∫ ω', θ_S ω' ∂μ| ∂μ + kernelAbsMoment K 1 * (h₁ + h₂)) ∧
        ((∫ ω, (θ_K h₁ h₂ ω - ∫ ω', θ_K h₁ h₂ ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (θ_S ω - ∫ ω', θ_S ω' ∂μ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) +
            kernelAbsMoment K 1 * (h₁ + h₂)) ∧
        ((∫ ω, (θ_K h₁ h₂ ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫ ω, (θ_S ω - θ) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) + kernelAbsMoment K 1 * (h₁ + h₂))) := by
  intro U K e₀ μ X₀ P θ θ_S θ_K
  have hK : IsSymmetricDensityKernel K := isSymmetricDensityKernel_uniformBallKernel 1
  have hK2 : HasPosFiniteSecondMoment K := hasPosFiniteSecondMoment_uniformBallKernel 1
  have hC1_pos := kernelAbsMoment_pos_of_hasPosFiniteSecondMoment zero_lt_one hK hK2
    ⟨zero_le_one, by norm_num⟩
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hX_meas : Measurable X₀ := measurable_of_countable X₀
  have hP_prob := (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr hμ_prob
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_fin_one_eq_abs, he₀_0, abs_one]
  have he₀_mem : (e₀, (0 : ℝ)) ∈ U := mem_svmFeasibleSet_iff.mpr ⟨he₀_norm, by norm_num⟩
  have hne₀_mem : (-e₀, (0 : ℝ)) ∈ U := mem_svmFeasibleSet_iff.mpr
    ⟨by rw [norm_neg, he₀_norm], by norm_num⟩
  have hX₀_norm : ∀ b, ‖X₀ b‖ = 1 := fun b ↦ by
    cases b <;> [exact (norm_neg e₀).trans he₀_norm; exact he₀_norm]
  have hpb : ∀ b, (e₀, (X₀ b).ofLp 0) ∈ U := fun b ↦ mem_svmFeasibleSet_iff.mpr
    ⟨he₀_norm, (norm_fin_one_eq_abs (X₀ b)).symm.trans_le (hX₀_norm b).le⟩
  have hin : ∀ v x : EuclideanSpace ℝ (Fin 1), ⟪v, x⟫ = v.ofLp 0 * x.ofLp 0 :=
    fun v x ↦ by simp [PiLp.inner_apply, mul_comm]
  have hmax_abs : ∀ t : ℝ, max 0 t + max 0 (-t) = |t| := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), abs_of_nonneg ht, add_zero]
    · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), abs_of_nonpos ht, zero_add]
  have hexp : ∀ p ∈ U, twoSampleExpectedObj P P svmLossClass1 svmLossClass2 p = 1 := fun p hp ↦ by
    obtain ⟨hv, hγ⟩ := mem_svmFeasibleSet_iff.mp hp; rw [norm_fin_one_eq_abs] at hv
    obtain ⟨hγ1, hγ2⟩ := abs_le.mp hγ
    rw [twoSampleExpectedObj_apply, expectedObjective_apply, expectedObjective_apply,
      integral_map hX_meas.aemeasurable (measurable_svmLossClass1 p).aestronglyMeasurable,
      integral_map hX_meas.aemeasurable (measurable_svmLossClass2 p).aestronglyMeasurable,
      integral_bool_half, integral_bool_half]
    simp only [svmLossClass1_apply, svmLossClass2_apply, hin, X₀, ↓reduceIte, Bool.false_eq_true,
      PiLp.neg_apply, he₀_0, mul_one, mul_neg]
    rcases abs_eq (zero_le_one' ℝ) |>.mp hv with hv1 | hv1
    · rw [hv1, max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [hv1, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hθ_eq : θ = 1 := le_antisymm
    ((csInf_le ⟨1, forall_mem_image.mpr fun p hp ↦ (hexp p hp).ge⟩ ⟨(e₀, 0), he₀_mem, rfl⟩).trans_eq
      (hexp _ he₀_mem))
    (le_csInf ⟨_, (e₀, 0), he₀_mem, rfl⟩ (forall_mem_image.mpr fun p hp ↦ (hexp p hp).ge))
  have hsaa_val : ∀ b : Bool, θ_S b = 0 := fun b ↦ by
    have hsaa_nn : ∀ p ∈ U, 0 ≤ twoSampleSaaObj (fun _ : Fin 1 ↦ X₀ b) (fun _ : Fin 1 ↦ X₀ b)
        svmLossClass1 svmLossClass2 p := fun p _ ↦ by
      rw [twoSampleSaaObj_apply, saaObjective_apply, saaObjective_apply]
      exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _))
    exact le_antisymm ((csInf_le ⟨0, forall_mem_image.mpr hsaa_nn⟩ ⟨_, hpb b, rfl⟩).trans_eq
      (by simp [twoSampleSaaObj_apply, saaObjective_apply, hin, he₀_0]))
      (le_csInf ⟨_, _, hpb b, rfl⟩ (forall_mem_image.mpr hsaa_nn))
  have hsaa_mean : ∫ ω, θ_S ω ∂μ = 0 := by
    rw [integral_bool_half, hsaa_val false, hsaa_val true]; norm_num
  have hkern_val : ∀ h > 0, ∀ b : Bool, θ_K h h b = h * kernelAbsMoment K 1 := fun h hh b ↦ by
    have hsum : ∀ p ∈ U, Integrable (fun z ↦ |⟪p.1, X₀ b + h • z⟫ - p.2| * K z) volume ∧
        twoSampleKernelObj K h h (fun _ : Fin 1 ↦ X₀ b) (fun _ : Fin 1 ↦ X₀ b) svmLossClass1
          svmLossClass2 p = ∫ z, |⟪p.1, X₀ b + h • z⟫ - p.2| * K z ∂volume := fun p hp ↦ by
      have hp1 := (mem_svmFeasibleSet_iff.mp hp).1.le
      have hi1 := integrable_shift_1lip hK hK2 (abs_svmLossClass1_add_sub_le hp1) (X₀ b) h
      have hi2 := integrable_shift_1lip hK hK2 (abs_svmLossClass2_add_sub_le hp1) (X₀ b) h
      have hpt : ∀ z, svmLossClass1 p (X₀ b + h • z) * K z +
          svmLossClass2 p (X₀ b + h • z) * K z = |⟪p.1, X₀ b + h • z⟫ - p.2| * K z := fun z ↦ by
        rw [svmLossClass1_apply, svmLossClass2_apply, ← add_mul,
          show p.2 - ⟪p.1, X₀ b + h • z⟫ = -(⟪p.1, X₀ b + h • z⟫ - p.2) by ring, hmax_abs]
      refine ⟨(hi1.add hi2).congr (ae_of_all _ hpt), ?_⟩
      rw [twoSampleKernelObj_apply, kernelSampleObjective_apply, kernelSampleObjective_apply]
      simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      exact (integral_add hi1 hi2).symm.trans (integral_congr_ae (ae_of_all _ hpt))
    have hat : twoSampleKernelObj K h h (fun _ : Fin 1 ↦ X₀ b) (fun _ : Fin 1 ↦ X₀ b)
        svmLossClass1 svmLossClass2 (e₀, (X₀ b).ofLp 0) = h * kernelAbsMoment K 1 := by
      rw [(hsum _ (hpb b)).2, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
          |⟪e₀, X₀ b + h • z⟫ - (X₀ b).ofLp 0| * K z) = fun z ↦ h * (‖z‖ ^ (1 : ℝ) * K z) from
        funext fun z ↦ by rw [hin, he₀_0, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          add_sub_cancel_left, abs_mul, abs_of_pos hh, norm_fin_one_eq_abs, Real.rpow_one]; ring,
        integral_const_mul, ← kernelAbsMoment_apply]
    have hge : ∀ p ∈ U, h * kernelAbsMoment K 1 ≤ twoSampleKernelObj K h h
        (fun _ : Fin 1 ↦ X₀ b) (fun _ : Fin 1 ↦ X₀ b) svmLossClass1 svmLossClass2 p := fun p hp ↦ by
      obtain ⟨hg_int, hg_eq⟩ := hsum p hp; rw [hg_eq]
      have hp1 := (mem_svmFeasibleSet_iff.mp hp).1
      let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ |⟪p.1, X₀ b + h • z⟫ - p.2| * K z
      have hle := integral_mono ((integrable_rpow_norm_mul_of_hasPosFiniteSecondMoment hK hK2
          ⟨zero_le_one, by norm_num⟩).const_mul h)
        ((hg_int.const_mul (1 / 2)).add (hg_int.comp_neg.const_mul (1 / 2))) fun z ↦ by
          dsimp only [g, Pi.add_apply]; rw [hK.symm z, Real.rpow_one]
          have hd : (⟪p.1, X₀ b + h • z⟫ - p.2) + -(⟪p.1, X₀ b + h • (-z)⟫ - p.2) =
              (2 * h) * (p.1.ofLp 0 * z.ofLp 0) := by
            rw [inner_add_right, inner_add_right, smul_neg, inner_neg_right,
              real_inner_smul_right, hin p.1 z]; ring
          have htri := abs_add_le (⟪p.1, X₀ b + h • z⟫ - p.2) (-(⟪p.1, X₀ b + h • (-z)⟫ - p.2))
          rw [abs_neg, hd, abs_mul, abs_of_pos (by positivity : 0 < 2 * h), abs_mul,
            ← norm_fin_one_eq_abs, hp1, one_mul, ← norm_fin_one_eq_abs] at htri
          nlinarith [mul_le_mul_of_nonneg_right htri (hK.nonneg z)]
      dsimp only [Pi.add_apply] at hle; rw [integral_const_mul, ← kernelAbsMoment_apply,
        integral_add (hg_int.const_mul _) (hg_int.comp_neg.const_mul _), integral_const_mul,
        integral_const_mul, integral_neg_eq_self g volume] at hle; linarith
    exact le_antisymm ((csInf_le ⟨_, forall_mem_image.mpr hge⟩ ⟨_, hpb b, rfl⟩).trans_eq hat)
      (le_csInf ⟨_, _, hpb b, rfl⟩ (forall_mem_image.mpr hge))
  have hP_mem : MemLp norm 2 P := (memLp_map_measure_iff
    continuous_norm.measurable.aestronglyMeasurable hX_meas.aemeasurable).mpr
      ((memLp_const (1 : ℝ)).ae_eq (ae_of_all _ fun b ↦ (hX₀_norm b).symm))
  have hsaa_lt : ∫ ω, θ_S ω ∂μ < θ := by rw [hsaa_mean, hθ_eq]; norm_num
  refine ⟨⟨0, e₀, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
      rw [PiLp.zero_apply, he₀_0] at h0; norm_num at h0⟩,
    isCompact_svmFeasibleSet 1 1, ⟨(e₀, 0), he₀_mem, (-e₀, 0), hne₀_mem, fun h ↦ by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1.ofLp 0) h
      simp only [PiLp.neg_apply, he₀_0] at h0; norm_num at h0⟩,
    he₀_mem, zero_notMem_svmFeasibleSet 1 1, hK, hK2, hμ_prob, hP_prob, hθ_eq, hsaa_mean, hsaa_lt,
    fun h hh ω ↦ ⟨by rw [hkern_val h hh ω]; positivity, hkern_val h hh ω⟩,
    fun h hh ↦ ?_, exists_bandwidth_svm_convex_bounds zero_lt_one zero_lt_one zero_lt_one
      zero_le_one hK hK2 hP_mem hP_mem (fun _ ↦ hX_meas) (fun _ ↦ hX_meas) (fun _ ↦ rfl)
      (fun _ ↦ rfl) hsaa_lt⟩
  have hk_mean : ∫ ω, θ_K h h ω ∂μ = h * kernelAbsMoment K 1 := by
    rw [integral_bool_half, hkern_val h hh.1 false, hkern_val h hh.1 true]; ring
  have hlt1 : h * kernelAbsMoment K 1 < 1 :=
    (mul_lt_mul_of_pos_right hh.2 hC1_pos).trans_eq (inv_mul_cancel₀ hC1_pos.ne')
  rw [hk_mean, hsaa_mean, hθ_eq, abs_of_neg (by linarith), abs_of_neg (by norm_num)]
  linarith [mul_pos hh.1 hC1_pos]
end BinarySVM
end Papers.arxiv_2103_07553
end
