module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00072.ConjugateGradient
public import Papers.arxiv_2109_00072.NoisyDescent

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Gradient-Difference Quality Measure and Low-Rank Sherman–Morrison Reformulation

Formalization of Subsection 3.1 (`\label{cg-objective}`, `lines 616–633`), the quadratic-objective
descent bridge for Section 3 (`lines 459–482`, `560–600`), and Section 4 (`\label{sec-sto}`,
`lines 704–793`) of Shen Peng, Gianpiero Canessa, David Ek, and Anders Forsgren, *Quasi-Newton
methods for minimizing a quadratic function subject to uncertainty* (`arXiv:2109.00072`), under
standard Lean axioms.

## Main declarations

- **Quality measures & affine-span orthogonality**: `tailGradDiffQuality`,
  `gradDiffQuality` (`convexOn_*`, `continuous_*`, `*_eq_zero_iff`,
  `gradDiffQuality_eq_zero_of_isKrylovCorrectDir`, `isMinOn_gradDiffQuality_of_isKrylovCorrectDir`),
  `vectorSpan_image_le_eq_span_sub`,
  `gradDiffQuality_eq_zero_iff_orthog_vectorSpan`,
  `gradDiffQuality_eq_zero_iff_orthog_affineSpan`.
- **Quadratic-objective descent bridge**: `hasDerivAt_quadraticObj_ray`,
  `isDescentDir_quadraticGrad_iff_deriv_neg`,
  `quadraticObj_lt_of_noisy_grad`,
  `prob_quadraticObj_lt_ge_of_isChanceQNFeasible`,
  `prob_quadraticObj_lt_ge_of_isChanceQNFeasible_const`.
- **Shifted rank-one Sherman–Morrison calculus & $\rho \leftrightarrow \gamma$ duality**:
  `shiftedRankOneMatrix`, `shiftedRankOneMatrix_add_outerProd`,
  `lowRankGamma`, `lowRankRho`, `lowRankDir`,
  `inv_shiftedRankOneMatrix`, `shiftedRankOneMatrix_lowRankRho_inv`,
  `posDef_shiftedRankOneMatrix_iff`, `posDef_shiftedRankOneMatrix_iff_lt`,
  `posDef_shiftedRankOneMatrix_lowRankRho_iff_lt`, `lowRankRhoGammaEquiv`.
- **Simplified deterministic model `(DS)` & `Fin 2` witness**: `IsModelDSFeasible`,
  `isDetQNFeasible_shiftedRankOneMatrix_iff_isModelDSFeasible`,
  `isLeast_gradDiffQuality_shiftedRankOneMatrix_iff`,
  `sInf_gradDiffQuality_shiftedRankOneMatrix_eq`,
  `gradDiffQuality_lowRankDir_eq_quad`,
  `convexOn_gradDiffQuality_lowRankDir`,
  `exists_isMinOn_gradDiffQuality_lowRankDir_Ici`,
  `exists_isModelDSFeasible_isMinOn_of_pos_tol`,
  `exists_finTwo_lowRankDS_witness`.

## Source correspondence

Anchored to `sqn.tex`:
- `\label{Th_noise}` (`lines 459–482`) & `\label{Th_noiseCC}` (`lines 560–600`):
  `hasDerivAt_quadraticObj_ray`, `isDescentDir_quadraticGrad_iff_deriv_neg`,
  `quadraticObj_lt_of_noisy_grad`, `prob_quadraticObj_lt_ge_of_isChanceQNFeasible_const`.
- `\label{cg-objective}` (`(3.3)`, `lines 616–633`) & `\label{form:m1}` (`(D)`, `lines 646–653`):
  `tailGradDiffQuality`, `gradDiffQuality`, `gradDiffQuality_eq_zero_of_isKrylovCorrectDir`,
  `gradDiffQuality_eq_zero_iff_orthog_vectorSpan`, `gradDiffQuality_eq_zero_iff_orthog_affineSpan`.
- `\label{eqn-Bk}` (`(4.1)`), `\label{eqn-barBk}` (`(4.2)`), `\label{eqn-Bkinv}` (`(4.3)`),
  `\label{eqn-gamma}` (`(4.4)`), `\label{eqn-rho}` (`(4.5)`) (`lines 721–774`):
  `shiftedRankOneMatrix`, `lowRankGamma`, `lowRankRho`, `lowRankDir`, `inv_shiftedRankOneMatrix`,
  `posDef_shiftedRankOneMatrix_iff`, `posDef_shiftedRankOneMatrix_iff_lt`,
  `posDef_shiftedRankOneMatrix_lowRankRho_iff_lt`, `lowRankRhoGammaEquiv`.
- `\label{form:P}` (`(DS)`, `lines 775–793`): `IsModelDSFeasible`,
  `isDetQNFeasible_shiftedRankOneMatrix_iff_isModelDSFeasible`,
  `gradDiffQuality_lowRankDir_eq_quad`, `convexOn_gradDiffQuality_lowRankDir`,
  `exists_isMinOn_gradDiffQuality_lowRankDir_Ici`, `exists_isModelDSFeasible_isMinOn_of_pos_tol`.

## Formalization Notes

1. Equation `\label{cg-objective}` (`(3.3)`, `line 627`) prints the lower summation limit $i = 1$,
   whereas `line 624` ($i = 0, \dots, k - 1$), the affine-span orthogonality note (`lines 629–630`),
   and `\label{form:m1}`, `\label{form:P}` sum over $i = 0, \dots, k - 1$.
   `gradDiffQuality` formalizes the $i = 0, \dots, k - 1$ sum, while
   `tailGradDiffQuality` covers any starting index $k_0$.
2. In Section 4 (`lines 763–770`) and `\label{form:P}` (`lines 776–787`), `line 769` writes
   $\bar{\rho}$ where `lines 722, 726, 748, 760` write $\hat{\rho}_{k-1}$, and dividing by
   $(g_k - g_{k-1})^{\mathsf{T}} \hat{B}_k^{-1} (g_k - g_{k-1})$ requires $g_k - g_{k-1} \ne 0$
   (compare the division-free `posDef_shiftedRankOneMatrix_iff`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open MeasureTheory Optimization

namespace Papers.arxiv_2109_00072

/-! ### 1. Gradient-difference quality measures and affine-span orthogonality -/

private lemma sub_zero_mem_span_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (g : ℕ → E) (k : ℕ) :
    ∀ m ≤ k, g m - g 0 ∈ Submodule.span ℝ ((fun i ↦ g (i + 1) - g i) '' {i | i < k})
  | 0, _ => by simp
  | m + 1, hm => by
    rw [show g (m + 1) - g 0 = (g m - g 0) + (g (m + 1) - g m) by abel]
    exact Submodule.add_mem _ (sub_zero_mem_span_sub g k m (Nat.le_of_succ_le hm))
      (Submodule.subset_span ⟨m, Nat.lt_of_succ_le hm, rfl⟩)

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {α : Type*}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section QualityMeasure

variable {ι : Type*} [Fintype ι]

/-- Windowed quality measure $\sum_{i = k_0}^{k - 1} \langle g_{i+1} - g_i, p \rangle^2$. -/
noncomputable def tailGradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ)
    (p : EuclideanSpace ℝ ι) : ℝ := ∑ i ∈ Finset.Ico k₀ k, ⟪g (i + 1) - g i, p⟫_ℝ ^ 2

/-- Definitional unfolding of `tailGradDiffQuality`. -/
theorem tailGradDiffQuality_def (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ)
    (p : EuclideanSpace ℝ ι) :
    tailGradDiffQuality g k₀ k p = ∑ i ∈ Finset.Ico k₀ k, ⟪g (i + 1) - g i, p⟫_ℝ ^ 2 := rfl

/-- Full quality measure $r_k(p) = \sum_{i = 0}^{k - 1} \langle g_{i+1} - g_i, p \rangle^2$. -/
noncomputable def gradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) : ℝ := ∑ i ∈ Finset.range k, ⟪g (i + 1) - g i, p⟫_ℝ ^ 2

/-- Definitional unfolding of `gradDiffQuality`. -/
theorem gradDiffQuality_def (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g k p = ∑ i ∈ Finset.range k, ⟪g (i + 1) - g i, p⟫_ℝ ^ 2 := rfl

/-- `gradDiffQuality g k p` coincides with `tailGradDiffQuality g 0 k p`. -/
theorem gradDiffQuality_eq_tailGradDiffQuality_zero (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) : gradDiffQuality g k p = tailGradDiffQuality g 0 k p := by
  rw [gradDiffQuality_def, tailGradDiffQuality_def, Nat.Ico_zero_eq_range]

@[simp, grind =]
theorem gradDiffQuality_zero_left (g : ℕ → EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g 0 p = 0 := by simp [gradDiffQuality_def]

@[simp, grind =]
theorem gradDiffQuality_zero_right (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    gradDiffQuality g k 0 = 0 := by simp [gradDiffQuality_def]

@[simp, grind =]
theorem tailGradDiffQuality_zero_right (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ) :
    tailGradDiffQuality g k₀ k 0 = 0 := by simp [tailGradDiffQuality_def]

/-- Step recursion for `gradDiffQuality` at `k + 1`. -/
theorem gradDiffQuality_succ (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g (k + 1) p = gradDiffQuality g k p + ⟪g (k + 1) - g k, p⟫_ℝ ^ 2 := by
  rw [gradDiffQuality_def, gradDiffQuality_def, Finset.sum_range_succ]

/-- Nonnegativity of `tailGradDiffQuality`. -/
theorem tailGradDiffQuality_nonneg (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ)
    (p : EuclideanSpace ℝ ι) : 0 ≤ tailGradDiffQuality g k₀ k p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `gradDiffQuality`. -/
theorem gradDiffQuality_nonneg (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) : 0 ≤ gradDiffQuality g k p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Antitonicity of `tailGradDiffQuality g k₀ k p` in the lower window index `k₀`. -/
theorem tailGradDiffQuality_anti_left {k₀ k₁ : ℕ} (hk₀ : k₀ ≤ k₁)
    (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (p : EuclideanSpace ℝ ι) :
    tailGradDiffQuality g k₁ k p ≤ tailGradDiffQuality g k₀ k p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk₀) fun _ _ _ ↦ sq_nonneg _

/-- Monotonicity of `tailGradDiffQuality g k₀ k p` in the upper iteration index `k`. -/
theorem tailGradDiffQuality_mono_right {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (g : ℕ → EuclideanSpace ℝ ι) (k₀ : ℕ) (p : EuclideanSpace ℝ ι) :
    tailGradDiffQuality g k₀ k₁ p ≤ tailGradDiffQuality g k₀ k₂ p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk) fun _ _ _ ↦ sq_nonneg _

/-- Every windowed quality measure is bounded above by `gradDiffQuality g k p`. -/
theorem tailGradDiffQuality_le_gradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ)
    (p : EuclideanSpace ℝ ι) : tailGradDiffQuality g k₀ k p ≤ gradDiffQuality g k p :=
  gradDiffQuality_eq_tailGradDiffQuality_zero g k p ▸
    tailGradDiffQuality_anti_left (Nat.zero_le k₀) g k p

/-- Monotonicity of `gradDiffQuality g k p` in the iteration index `k`. -/
theorem gradDiffQuality_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (g : ℕ → EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι) : gradDiffQuality g k₁ p ≤ gradDiffQuality g k₂ p := by
  rw [gradDiffQuality_eq_tailGradDiffQuality_zero, gradDiffQuality_eq_tailGradDiffQuality_zero]
  exact tailGradDiffQuality_mono_right hk g 0 p

/-- Convexity of `p ↦ tailGradDiffQuality g k₀ k p` on `EuclideanSpace ℝ ι`. -/
theorem convexOn_tailGradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ) :
    ConvexOn ℝ Set.univ (tailGradDiffQuality g k₀ k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [tailGradDiffQuality_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hid : a * ⟪g (i + 1) - g i, x⟫_ℝ ^ 2 + b * ⟪g (i + 1) - g i, y⟫_ℝ ^ 2 -
      ⟪g (i + 1) - g i, a • x + b • y⟫_ℝ ^ 2 =
      a * b * (⟪g (i + 1) - g i, x⟫_ℝ - ⟪g (i + 1) - g i, y⟫_ℝ) ^ 2 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, show b = 1 - a by linarith]; ring
  linarith [show 0 ≤ a * b * (⟪g (i + 1) - g i, x⟫_ℝ - ⟪g (i + 1) - g i, y⟫_ℝ) ^ 2 by positivity]

/-- Convexity of `p ↦ gradDiffQuality g k p` on `EuclideanSpace ℝ ι`. -/
theorem convexOn_gradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    ConvexOn ℝ Set.univ (gradDiffQuality g k) :=
  funext (gradDiffQuality_eq_tailGradDiffQuality_zero g k) ▸ convexOn_tailGradDiffQuality g 0 k

/-- Continuity of `p ↦ tailGradDiffQuality g k₀ k p`. -/
theorem continuous_tailGradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ) :
    Continuous (tailGradDiffQuality g k₀ k) := by
  rw [funext (tailGradDiffQuality_def g k₀ k)]
  exact continuous_sum_finset _ fun i _ ↦ (continuous_const.inner continuous_id).pow 2

/-- Continuity of `p ↦ gradDiffQuality g k p`. -/
theorem continuous_gradDiffQuality (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    Continuous (gradDiffQuality g k) :=
  funext (gradDiffQuality_eq_tailGradDiffQuality_zero g k) ▸ continuous_tailGradDiffQuality g 0 k

/-- Zero characterization of `tailGradDiffQuality`. -/
theorem tailGradDiffQuality_eq_zero_iff (g : ℕ → EuclideanSpace ℝ ι) (k₀ k : ℕ)
    (p : EuclideanSpace ℝ ι) :
    tailGradDiffQuality g k₀ k p = 0 ↔ ∀ i, k₀ ≤ i → i < k → ⟪g (i + 1) - g i, p⟫_ℝ = 0 := by
  rw [tailGradDiffQuality_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h i hk₀ hik ↦ sq_eq_zero_iff.mp (h i (Finset.mem_Ico.mpr ⟨hk₀, hik⟩)),
    fun h i hi ↦ sq_eq_zero_iff.mpr (h i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)⟩

/-- Zero characterization of `gradDiffQuality`. -/
theorem gradDiffQuality_eq_zero_iff (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g k p = 0 ↔ ∀ i < k, ⟪g (i + 1) - g i, p⟫_ℝ = 0 := by
  rw [gradDiffQuality_eq_tailGradDiffQuality_zero, tailGradDiffQuality_eq_zero_iff]
  exact ⟨fun h i hi ↦ h i (Nat.zero_le i) hi, fun h i _ hi ↦ h i hi⟩

/-- Every `IsKrylovCorrectDir g k p` achieves `tailGradDiffQuality g k₀ k p = 0`. -/
theorem tailGradDiffQuality_eq_zero_of_isKrylovCorrectDir {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    {p : EuclideanSpace ℝ ι} (hp : IsKrylovCorrectDir g k p) (k₀ : ℕ) :
    tailGradDiffQuality g k₀ k p = 0 := by
  have horth := (isKrylovCorrectDir_iff.mp hp).2
  rw [tailGradDiffQuality_eq_zero_iff]; intro i _ hik
  rw [inner_sub_left, horth (i + 1) (Nat.succ_le_of_lt hik), horth i (Nat.le_of_lt hik), sub_self]

/-- Every `IsKrylovCorrectDir g k p` achieves `gradDiffQuality g k p = 0` (`lines 622–628`). -/
theorem gradDiffQuality_eq_zero_of_isKrylovCorrectDir {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    {p : EuclideanSpace ℝ ι} (hp : IsKrylovCorrectDir g k p) : gradDiffQuality g k p = 0 := by
  rw [gradDiffQuality_eq_tailGradDiffQuality_zero]
  exact tailGradDiffQuality_eq_zero_of_isKrylovCorrectDir hp 0

/-- Every `IsKrylovCorrectDir g k p` globally minimizes `gradDiffQuality g k` (`lines 624–628`). -/
theorem isMinOn_gradDiffQuality_of_isKrylovCorrectDir {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    {p : EuclideanSpace ℝ ι} (hp : IsKrylovCorrectDir g k p) :
    IsMinOn (gradDiffQuality g k) Set.univ p := fun q _ ↦ by
  change gradDiffQuality g k p ≤ gradDiffQuality g k q
  rw [gradDiffQuality_eq_zero_of_isKrylovCorrectDir hp]; exact gradDiffQuality_nonneg g k q

/-- `vectorSpan ℝ (g '' {i | i ≤ k})` equals the linear span of `{g (i + 1) - g i | i < k}`. -/
theorem vectorSpan_image_le_eq_span_sub (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    vectorSpan ℝ (g '' {i | i ≤ k}) =
      Submodule.span ℝ ((fun i ↦ g (i + 1) - g i) '' {i | i < k}) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change g a - g b ∈ Submodule.span ℝ ((fun i ↦ g (i + 1) - g i) '' {i | i < k})
    rw [show g a - g b = (g a - g 0) - (g b - g 0) by abel]
    exact Submodule.sub_mem _ (sub_zero_mem_span_sub g k a ha) (sub_zero_mem_span_sub g k b hb)
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    exact vsub_mem_vectorSpan ℝ ⟨i + 1, Nat.succ_le_of_lt hi, rfl⟩ ⟨i, Nat.le_of_lt hi, rfl⟩

/-- **Affine-span direction orthogonality** (`sqn.tex`, `lines 629–630`):
`gradDiffQuality g k p = 0` iff `p` is orthogonal to `vectorSpan ℝ (g '' {i | i ≤ k})`. -/
theorem gradDiffQuality_eq_zero_iff_orthog_vectorSpan (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g k p = 0 ↔ ∀ v ∈ vectorSpan ℝ (g '' {i | i ≤ k}), ⟪v, p⟫_ℝ = 0 := by
  rw [gradDiffQuality_eq_zero_iff, vectorSpan_image_le_eq_span_sub]
  refine ⟨fun h v hv ↦ ?_, fun h i hi ↦ h _ (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
  induction hv using Submodule.span_induction with
  | mem u hu => rcases hu with ⟨i, hi, rfl⟩; exact h i hi
  | zero => exact inner_zero_left p
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

/-- **Affine-span pairwise difference orthogonality** (`sqn.tex`, `lines 629–630`). -/
theorem gradDiffQuality_eq_zero_iff_orthog_affineSpan (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (p : EuclideanSpace ℝ ι) :
    gradDiffQuality g k p = 0 ↔
      ∀ x ∈ affineSpan ℝ (g '' {i | i ≤ k}),
        ∀ y ∈ affineSpan ℝ (g '' {i | i ≤ k}), ⟪x -ᵥ y, p⟫_ℝ = 0 := by
  rw [gradDiffQuality_eq_zero_iff_orthog_vectorSpan]
  refine ⟨fun h x hx y hy ↦
    h (x -ᵥ y) (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx hy), fun h v hv ↦ ?_⟩
  have hg0 : g 0 ∈ affineSpan ℝ (g '' {i | i ≤ k}) := mem_affineSpan ℝ ⟨0, Nat.zero_le k, rfl⟩
  simpa only [vadd_vsub] using
    h (v +ᵥ g 0) (vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hg0 hv) (g 0) hg0

end QualityMeasure

/-! ### 2. Quadratic objective bridge for `IsDescentDir` -/

section QuadraticDescentBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directional derivative of `quadraticObj H c d` along `u ↦ x + u • p` for symmetric `H`. -/
theorem hasDerivAt_quadraticObj_ray {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x p : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ quadraticObj H c d (x + u • p))
      ⟪quadraticGrad H c (x + t • p), p⟫_ℝ t := by
  have hgrad := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadraticObj hH c d (x + t • p))
  have hray : HasDerivAt (fun u : ℝ ↦ x + u • p) p t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add x
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hgrad.comp_hasDerivAt t hray

/-- For symmetric `H`, `IsDescentDir (quadraticGrad H c x) p` iff the ray derivative at `0` is
strictly negative. -/
theorem isDescentDir_quadraticGrad_iff_deriv_neg {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (c : EuclideanSpace ℝ ι) (d : ℝ) (x p : EuclideanSpace ℝ ι) :
    IsDescentDir (quadraticGrad H c x) p ↔
      deriv (fun u : ℝ ↦ quadraticObj H c d (x + u • p)) 0 < 0 := by
  have hd0 : HasDerivAt (fun u : ℝ ↦ quadraticObj H c d (x + u • p))
      ⟪quadraticGrad H c x, p⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_quadraticObj_ray hH c d x p 0
  rw [hd0.deriv, isDescentDir_iff]

/-- Positive exact line-search step length for any descent direction of `quadraticObj` (`H ≻ 0`). -/
theorem quadraticExactStep_pos_of_isDescentDir {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {c x p : EuclideanSpace ℝ ι} (hdesc : IsDescentDir (quadraticGrad H c x) p) :
    0 < quadraticExactStep H (quadraticGrad H c x) p :=
  quadraticExactStep_pos hH (isDescentDir_iff.mp hdesc)

/-- Strict exact-linesearch decrease of `quadraticObj H c d` along any `IsDescentDir` (`H ≻ 0`). -/
theorem quadraticObj_add_quadraticExactStep_lt_of_isDescentDir {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (c : EuclideanSpace ℝ ι) (d : ℝ) {x p : EuclideanSpace ℝ ι}
    (hdesc : IsDescentDir (quadraticGrad H c x) p) :
    quadraticObj H c d (x + quadraticExactStep H (quadraticGrad H c x) p • p) <
      quadraticObj H c d x :=
  quadraticObj_add_quadraticExactStep_lt hH c d (isDescentDir_iff.mp hdesc)

/-- Quadratic-minimization corollary of `\label{Th_noise}` (`sqn.tex`, `lines 459–482`). -/
theorem quadraticObj_lt_of_noisy_grad {H B : Matrix ι ι ℝ} {c x g ε p : EuclideanSpace ℝ ι} (d : ℝ)
    (hH : H.PosDef) (hg : g = quadraticGrad H c x + ε) (hB : B.PosDef)
    (hnoise : ‖ε‖ < quasiNewtonNoiseBound B g) (hp : B.toEuclideanLin p = -g) :
    quadraticObj H c d (x + quadraticExactStep H (quadraticGrad H c x) p • p) <
      quadraticObj H c d x :=
  quadraticObj_add_quadraticExactStep_lt_of_isDescentDir hH c d
    (isDescentDir_of_noisy_grad hg hB hnoise hp)

/-- Probabilistic exact-linesearch decrease under a measurable random matrix `B_k`. -/
theorem prob_quadraticObj_lt_ge_of_isChanceQNFeasible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H : Matrix ι ι ℝ} {r_k : EuclideanSpace ℝ ι → ℝ}
    {c x : EuclideanSpace ℝ ι} (d : ℝ) {ε_tilde p_k : Ω → EuclideanSpace ℝ ι}
    {B_k : Ω → Matrix ι ι ℝ} {α β t : ℝ} (hH : H.PosDef) (hε : Measurable ε_tilde)
    (hB : Measurable B_k)
    (hcc : IsChanceQNFeasible μ r_k (fun ω ↦ quadraticGrad H c x + ε_tilde ω) β t p_k B_k)
    (hnoise : 1 - α ≤ μ.real {ω |
      ‖ε_tilde ω‖ < quasiNewtonNoiseBound (B_k ω) (quadraticGrad H c x + ε_tilde ω)}) :
    max (1 - α - β) 0 ≤ μ.real {ω |
      quadraticObj H c d (x + quadraticExactStep H (quadraticGrad H c x) (p_k ω) • p_k ω) <
        quadraticObj H c d x} :=
  le_trans (prob_isDescentDir_ge_of_isChanceQNFeasible hε hB hcc hnoise)
    (measureReal_mono fun _ hω ↦ quadraticObj_add_quadraticExactStep_lt_of_isDescentDir hH c d hω)

/-- Probabilistic exact-linesearch decrease with a deterministic matrix `B_k`. -/
theorem prob_quadraticObj_lt_ge_of_isChanceQNFeasible_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {H B_k : Matrix ι ι ℝ} {r_k : EuclideanSpace ℝ ι → ℝ}
    {c x : EuclideanSpace ℝ ι} (d : ℝ) {ε_tilde p_k : Ω → EuclideanSpace ℝ ι} {α β t : ℝ}
    (hH : H.PosDef) (hε : Measurable ε_tilde)
    (hcc : IsChanceQNFeasible μ r_k (fun ω ↦ quadraticGrad H c x + ε_tilde ω) β t p_k
      (fun _ ↦ B_k))
    (hnoise : 1 - α ≤ μ.real {ω |
      ‖ε_tilde ω‖ < quasiNewtonNoiseBound B_k (quadraticGrad H c x + ε_tilde ω)}) :
    max (1 - α - β) 0 ≤ μ.real {ω |
      quadraticObj H c d (x + quadraticExactStep H (quadraticGrad H c x) (p_k ω) • p_k ω) <
        quadraticObj H c d x} :=
  prob_quadraticObj_lt_ge_of_isChanceQNFeasible d hH hε measurable_const hcc hnoise

end QuadraticDescentBridge

/-! ### 3. Shifted rank-one parametrization, Sherman–Morrison, and $\rho \leftrightarrow \gamma$ -/

section ShiftedRankOne

variable {ι : Type*}

private lemma smul_vecMulVec_left (c : ℝ) (u v : ι → ℝ) :
    c • Matrix.vecMulVec u v = Matrix.vecMulVec (c • u) v := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]

/-- Shifted rank-one quasi-Newton matrix $B = \hat{B} + (\rho - \hat{\rho}) u u^{\mathsf{T}}$
(`\label{eqn-Bk}`, `(4.1)`). -/
noncomputable def shiftedRankOneMatrix (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) : Matrix ι ι ℝ := B_hat + (ρ - ρ_hat) • outerProd u u

/-- Definitional unfolding of `shiftedRankOneMatrix`. -/
theorem shiftedRankOneMatrix_def (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) :
    shiftedRankOneMatrix B_hat u ρ_hat ρ = B_hat + (ρ - ρ_hat) • outerProd u u := rfl

@[simp, grind =]
theorem shiftedRankOneMatrix_apply (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) (i j : ι) :
    shiftedRankOneMatrix B_hat u ρ_hat ρ i j =
      B_hat i j + (ρ - ρ_hat) * (u.ofLp i * u.ofLp j) := by simp [shiftedRankOneMatrix_def]

@[simp, grind =]
theorem shiftedRankOneMatrix_self (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ : ℝ) :
    shiftedRankOneMatrix B_hat u ρ ρ = B_hat := by simp [shiftedRankOneMatrix_def]

/-- Shift cancellation identity `(4.1)`–`(4.2)`. -/
theorem shiftedRankOneMatrix_add_outerProd (V : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) :
    shiftedRankOneMatrix (V + ρ_hat • outerProd u u) u ρ_hat ρ = V + ρ • outerProd u u := by
  rw [shiftedRankOneMatrix_def, add_assoc, ← add_smul, add_sub_cancel]

/-- Symmetry preservation of `shiftedRankOneMatrix`. -/
theorem isSymm_shiftedRankOneMatrix {B_hat : Matrix ι ι ℝ} (hB : B_hat.IsSymm)
    (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) : (shiftedRankOneMatrix B_hat u ρ_hat ρ).IsSymm :=
  hB.add ((isSymm_outerProd_self u).smul (ρ - ρ_hat))

private lemma isHermitian_shiftedRankOneMatrix {B_hat : Matrix ι ι ℝ} (hB : B_hat.IsHermitian)
    (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) : (shiftedRankOneMatrix B_hat u ρ_hat ρ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_shiftedRankOneMatrix hB.isSymm u ρ_hat ρ)

end ShiftedRankOne

section LowRankShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) : ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (Matrix.isHermitian_iff_isSymm.mpr hA).eq]

private lemma inner_posDef_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {u : EuclideanSpace ℝ ι}
    (hu : u ≠ 0) : 0 < ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos fun h ↦ hu (WithLp.ofLp_injective 2 h)

private lemma inner_posDef_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u : EuclideanSpace ℝ ι) :
    0 ≤ ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg u.ofLp

private lemma inv_toEuclideanLin_cancel {A : Matrix ι ι ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply],
    by simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]⟩

private lemma toEuclideanLin_shiftedRankOneMatrix_apply (B_hat : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) (v : EuclideanSpace ℝ ι) :
    (shiftedRankOneMatrix B_hat u ρ_hat ρ).toEuclideanLin v =
      B_hat.toEuclideanLin v + ((ρ - ρ_hat) * ⟪u, v⟫_ℝ) • u := by
  rw [shiftedRankOneMatrix_def, Matrix.toEuclideanLin, map_add, map_smul]
  change B_hat.toEuclideanLin v + (ρ - ρ_hat) • (outerProd u u).toEuclideanLin v = _
  rw [toEuclideanLin_outerProd_apply, smul_smul]

/-- Dual Sherman–Morrison scalar parameter (`\label{eqn-gamma}`, `(4.4)`). -/
noncomputable def lowRankGamma (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) : ℝ := -(ρ - ρ_hat) / (1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ)

/-- Definitional unfolding of `lowRankGamma`. -/
theorem lowRankGamma_def (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) :
    lowRankGamma B_hat u ρ_hat ρ =
      -(ρ - ρ_hat) / (1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ) := rfl

@[simp, grind =]
theorem lowRankGamma_self (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ : ℝ) :
    lowRankGamma B_hat u ρ ρ = 0 := by simp [lowRankGamma_def]

/-- Primal rank-one weight recovery (`\label{eqn-rho}`, `(4.5)`). -/
noncomputable def lowRankRho (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι)
    (ρ_hat γ : ℝ) : ℝ := ρ_hat - γ / (1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ)

/-- Definitional unfolding of `lowRankRho`. -/
theorem lowRankRho_def (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ_hat γ : ℝ) :
    lowRankRho B_hat u ρ_hat γ = ρ_hat - γ / (1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ) := rfl

@[simp, grind =]
theorem lowRankRho_zero (B_hat : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (ρ_hat : ℝ) :
    lowRankRho B_hat u ρ_hat 0 = ρ_hat := by simp [lowRankRho_def]

/-- Low-rank Sherman–Morrison search direction (`sqn.tex`, `lines 752–755`, `780–782`). -/
noncomputable def lowRankDir (B_hat : Matrix ι ι ℝ) (u g_curr : EuclideanSpace ℝ ι)
    (γ : ℝ) : EuclideanSpace ℝ ι :=
  -B_hat⁻¹.toEuclideanLin g_curr -
    (γ * ⟪u, B_hat⁻¹.toEuclideanLin g_curr⟫_ℝ) • B_hat⁻¹.toEuclideanLin u

/-- Definitional unfolding of `lowRankDir`. -/
theorem lowRankDir_def (B_hat : Matrix ι ι ℝ) (u g_curr : EuclideanSpace ℝ ι) (γ : ℝ) :
    lowRankDir B_hat u g_curr γ = -B_hat⁻¹.toEuclideanLin g_curr -
      (γ * ⟪u, B_hat⁻¹.toEuclideanLin g_curr⟫_ℝ) • B_hat⁻¹.toEuclideanLin u := rfl

@[simp, grind =]
theorem lowRankDir_zero (B_hat : Matrix ι ι ℝ) (u g_curr : EuclideanSpace ℝ ι) :
    lowRankDir B_hat u g_curr 0 = -B_hat⁻¹.toEuclideanLin g_curr := by simp [lowRankDir_def]

/-- Reciprocal capacitance identity for `lowRankGamma`. -/
theorem one_add_lowRankGamma_mul_eq_inv {B_hat : Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι}
    {ρ_hat ρ : ℝ} (hd : 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    1 + lowRankGamma B_hat u ρ_hat ρ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ =
      (1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ)⁻¹ := by
  rw [lowRankGamma_def]; field_simp [hd]; ring

/-- Left-inverse law `(4.4)` → `(4.5)`: `lowRankRho` recovers `ρ` from `lowRankGamma`. -/
theorem lowRankRho_lowRankGamma {B_hat : Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι}
    {ρ_hat ρ : ℝ} (hd : 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    lowRankRho B_hat u ρ_hat (lowRankGamma B_hat u ρ_hat ρ) = ρ := by
  rw [lowRankRho_def, one_add_lowRankGamma_mul_eq_inv hd, lowRankGamma_def]; field_simp [hd]; ring

/-- Reciprocal capacitance identity for `lowRankRho`. -/
theorem one_add_lowRankRho_sub_mul_eq_inv {B_hat : Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι}
    (ρ_hat : ℝ) {γ : ℝ} (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    1 + (lowRankRho B_hat u ρ_hat γ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ =
      (1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ)⁻¹ := by
  rw [lowRankRho_def]; field_simp [hγ]; ring

private lemma one_add_lowRankRho_sub_mul_ne_zero {B_hat : Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι}
    (ρ_hat : ℝ) {γ : ℝ} (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    1 + (lowRankRho B_hat u ρ_hat γ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0 := by
  rw [one_add_lowRankRho_sub_mul_eq_inv ρ_hat hγ]; exact inv_ne_zero hγ

/-- Right-inverse law `(4.5)` → `(4.4)`: `lowRankGamma` recovers `γ` from `lowRankRho`. -/
theorem lowRankGamma_lowRankRho {B_hat : Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι}
    (ρ_hat : ℝ) {γ : ℝ} (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    lowRankGamma B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ) = γ := by
  rw [lowRankGamma_def, one_add_lowRankRho_sub_mul_eq_inv ρ_hat hγ, lowRankRho_def]
  field_simp [hγ]; ring

/-- Sherman–Morrison invertibility equivalence for `shiftedRankOneMatrix`. -/
theorem isUnit_shiftedRankOneMatrix_iff {B_hat : Matrix ι ι ℝ} (hB : IsUnit B_hat)
    (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) :
    IsUnit (shiftedRankOneMatrix B_hat u ρ_hat ρ) ↔
      1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0 := by
  rw [shiftedRankOneMatrix_def, outerProd_def, smul_vecMulVec_left,
    Matrix.isUnit_add_vecMulVec_iff B_hat hB ((ρ - ρ_hat) • u.ofLp) u.ofLp,
    isUnit_iff_ne_zero, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    inner_toEuclideanLin_eq_dotProduct]

/-- **Sherman–Morrison inverse formula** (`\label{eqn-Bkinv}`, `(4.3)`) for `B_hat.PosDef`. -/
theorem inv_shiftedRankOneMatrix {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} {ρ_hat ρ : ℝ}
    (hd : 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat ρ)⁻¹ =
      B_hat⁻¹ + lowRankGamma B_hat u ρ_hat ρ •
        outerProd (B_hat⁻¹.toEuclideanLin u) (B_hat⁻¹.toEuclideanLin u) := by
  have hd_unit : IsUnit (1 + u.ofLp ⬝ᵥ (B_hat⁻¹ *ᵥ ((ρ - ρ_hat) • u.ofLp))) := by
    rw [isUnit_iff_ne_zero, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      ← inner_toEuclideanLin_eq_dotProduct]; exact hd
  have hvecMul : u.ofLp ᵥ* B_hat⁻¹ = B_hat⁻¹ *ᵥ u.ofLp := by
    rw [← Matrix.mulVec_transpose, hB.inv.isHermitian.isSymm.eq]
  rw [shiftedRankOneMatrix_def, outerProd_def, smul_vecMulVec_left,
    Matrix.inv_add_vecMulVec B_hat hB.isUnit ((ρ - ρ_hat) • u.ofLp) u.ofLp hd_unit,
    Ring.inverse_eq_inv', Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hvecMul,
    lowRankGamma_def, inner_toEuclideanLin_eq_dotProduct, outerProd_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, smul_eq_mul]; ring

/-- Explicit search-direction identity (`sqn.tex`, `lines 752–755`). -/
theorem neg_inv_shiftedRankOneMatrix_toEuclideanLin {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (g_curr : EuclideanSpace ℝ ι) {ρ_hat ρ : ℝ}
    (hd : 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    -(shiftedRankOneMatrix B_hat u ρ_hat ρ)⁻¹.toEuclideanLin g_curr =
      lowRankDir B_hat u g_curr (lowRankGamma B_hat u ρ_hat ρ) := by
  rw [inv_shiftedRankOneMatrix hB hd, Matrix.toEuclideanLin, map_add, map_smul]
  change -(B_hat⁻¹.toEuclideanLin g_curr + lowRankGamma B_hat u ρ_hat ρ •
    (outerProd (B_hat⁻¹.toEuclideanLin u) (B_hat⁻¹.toEuclideanLin u)).toEuclideanLin g_curr) = _
  rw [toEuclideanLin_outerProd_apply,
    inner_toEuclideanLin_symm hB.inv.isHermitian.isSymm u g_curr, smul_smul, lowRankDir_def]; abel

/-- Forward quasi-Newton linear-system identity: `lowRankDir` solves `B_k p = -g_curr`. -/
theorem toEuclideanLin_shiftedRankOneMatrix_lowRankDir {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (g_curr : EuclideanSpace ℝ ι) {ρ_hat ρ : ℝ}
    (hd : 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat ρ).toEuclideanLin
        (lowRankDir B_hat u g_curr (lowRankGamma B_hat u ρ_hat ρ)) = -g_curr := by
  have hU := (isUnit_shiftedRankOneMatrix_iff hB.isUnit u ρ_hat ρ).mpr hd
  rw [← neg_inv_shiftedRankOneMatrix_toEuclideanLin hB g_curr hd, map_neg,
    (inv_toEuclideanLin_cancel hU g_curr).2]

/-- Inverse of `shiftedRankOneMatrix` parametrized by `γ` via `lowRankRho` (`(4.3)`, `(4.5)`). -/
theorem shiftedRankOneMatrix_lowRankRho_inv {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (ρ_hat : ℝ) {γ : ℝ}
    (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ))⁻¹ =
      B_hat⁻¹ + γ • outerProd (B_hat⁻¹.toEuclideanLin u) (B_hat⁻¹.toEuclideanLin u) := by
  rw [inv_shiftedRankOneMatrix hB (one_add_lowRankRho_sub_mul_ne_zero ρ_hat hγ),
    lowRankGamma_lowRankRho ρ_hat hγ]

/-- Search-direction identity for `shiftedRankOneMatrix` parametrized by `γ` via `lowRankRho`. -/
theorem neg_inv_shiftedRankOneMatrix_lowRankRho_toEuclideanLin {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {u : EuclideanSpace ℝ ι} (g_curr : EuclideanSpace ℝ ι) (ρ_hat : ℝ) {γ : ℝ}
    (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    -(shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ))⁻¹.toEuclideanLin g_curr =
      lowRankDir B_hat u g_curr γ := by
  rw [neg_inv_shiftedRankOneMatrix_toEuclideanLin hB g_curr
    (one_add_lowRankRho_sub_mul_ne_zero ρ_hat hγ), lowRankGamma_lowRankRho ρ_hat hγ]

/-- Quasi-Newton linear-system identity parametrized by `γ` via `lowRankRho`. -/
theorem toEuclideanLin_shiftedRankOneMatrix_lowRankRho_lowRankDir {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {u : EuclideanSpace ℝ ι} (g_curr : EuclideanSpace ℝ ι) (ρ_hat : ℝ) {γ : ℝ}
    (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ)).toEuclideanLin
        (lowRankDir B_hat u g_curr γ) = -g_curr := by
  simpa only [lowRankGamma_lowRankRho ρ_hat hγ] using
    toEuclideanLin_shiftedRankOneMatrix_lowRankDir hB g_curr
      (one_add_lowRankRho_sub_mul_ne_zero ρ_hat hγ)

/-- **Division-free positive-definiteness characterization** (`sqn.tex`, `lines 763–773`):
for `B_hat.PosDef` and arbitrary `u`, `shiftedRankOneMatrix B_hat u ρ_hat ρ` is positive definite
iff `0 < 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ`. -/
theorem posDef_shiftedRankOneMatrix_iff {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    (u : EuclideanSpace ℝ ι) (ρ_hat ρ : ℝ) :
    (shiftedRankOneMatrix B_hat u ρ_hat ρ).PosDef ↔
      0 < 1 + (ρ - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := by
  let c : ℝ := ρ - ρ_hat; let w : EuclideanSpace ℝ ι := B_hat⁻¹.toEuclideanLin u
  let s : ℝ := ⟪u, w⟫_ℝ; have hB_symm : B_hat.IsSymm := hB.isHermitian.isSymm
  have hBw : B_hat.toEuclideanLin w = u := (inv_toEuclideanLin_cancel hB.isUnit u).2
  constructor
  · intro hPos; rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hs_pos : 0 < s := inner_posDef_pos hB.inv hu
      have hquad_pos := inner_posDef_pos hPos (u := w) fun hw0 ↦ hu (by rw [← hBw, hw0, map_zero])
      rw [toEuclideanLin_shiftedRankOneMatrix_apply, hBw, inner_add_right, inner_smul_right,
        show ⟪w, u⟫_ℝ = s from real_inner_comm u w,
        show s + (ρ - ρ_hat) * s * s = s * (1 + (ρ - ρ_hat) * s) by ring] at hquad_pos
      exact pos_of_mul_pos_right hquad_pos hs_pos.le
  · intro hcap
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_shiftedRankOneMatrix hB.isHermitian u ρ_hat ρ) fun x_lp hx_lp ↦ ?_
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 x_lp
    have hx : x ≠ 0 := fun h0 ↦ hx_lp (congrArg WithLp.ofLp h0)
    rw [star_trivial, ← inner_toEuclideanLin_eq_dotProduct _ x x,
      toEuclideanLin_shiftedRankOneMatrix_apply, inner_add_right, inner_smul_right,
      real_inner_comm u x]
    rcases eq_or_ne u 0 with rfl | hu
    · simp only [inner_zero_left, mul_zero, add_zero]; exact inner_posDef_pos hB hx
    · have hs_pos : 0 < s := inner_posDef_pos hB.inv hu
      let t : ℝ := ⟪u, x⟫_ℝ / s; let z : EuclideanSpace ℝ ι := x - t • w
      have hz_decomp : ⟪x, B_hat.toEuclideanLin x⟫_ℝ + (ρ - ρ_hat) * ⟪u, x⟫_ℝ * ⟪u, x⟫_ℝ =
          ⟪z, B_hat.toEuclideanLin z⟫_ℝ + ((1 + c * s) / s) * ⟪u, x⟫_ℝ ^ 2 := by
        have hwx : ⟪w, B_hat.toEuclideanLin x⟫_ℝ = ⟪u, x⟫_ℝ := by
          rw [← inner_toEuclideanLin_symm hB_symm w x, hBw]
        have hxw : ⟪x, B_hat.toEuclideanLin w⟫_ℝ = ⟪u, x⟫_ℝ := by rw [hBw, real_inner_comm u x]
        have hww : ⟪w, B_hat.toEuclideanLin w⟫_ℝ = s := by rw [hBw, real_inner_comm]
        simp only [z, t, c, map_sub, map_smul, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, hwx, hxw, hww]
        field_simp [hs_pos.ne']; ring
      rw [hz_decomp]; have hz_nn := inner_posDef_nonneg hB.posSemidef z
      rcases eq_or_ne ⟪u, x⟫_ℝ 0 with hux0 | hux_ne
      · rw [hux0, sq, mul_zero, mul_zero, add_zero, show z = x by simp [z, t, hux0]]
        exact inner_posDef_pos hB hx
      · linarith [mul_pos (div_pos hcap hs_pos) (sq_pos_of_ne_zero hux_ne)]

/-- **Strict-lower-bound positive-definiteness equivalence in `ρ`** (`sqn.tex`, `lines 763–770`). -/
theorem posDef_shiftedRankOneMatrix_iff_lt {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat ρ : ℝ) :
    (shiftedRankOneMatrix B_hat u ρ_hat ρ).PosDef ↔
      -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < ρ - ρ_hat := by
  rw [posDef_shiftedRankOneMatrix_iff hB u ρ_hat ρ, div_lt_iff₀ (inner_posDef_pos hB.inv hu)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Division-free positive-definiteness equivalence in `γ` via `lowRankRho`. -/
theorem posDef_shiftedRankOneMatrix_lowRankRho_iff {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    (u : EuclideanSpace ℝ ι) (ρ_hat : ℝ) {γ : ℝ}
    (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ)).PosDef ↔
      0 < 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := by
  rw [posDef_shiftedRankOneMatrix_iff hB, one_add_lowRankRho_sub_mul_eq_inv ρ_hat hγ, inv_pos]

/-- **Strict-lower-bound positive-definiteness equivalence in `γ`** (`sqn.tex`, `lines 763–770`). -/
theorem posDef_shiftedRankOneMatrix_lowRankRho_iff_lt {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat : ℝ) {γ : ℝ}
    (hγ : 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ ≠ 0) :
    (shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ)).PosDef ↔
      -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < γ := by
  rw [posDef_shiftedRankOneMatrix_lowRankRho_iff hB u ρ_hat hγ,
    div_lt_iff₀ (inner_posDef_pos hB.inv hu)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every `γ > -1 / ⟪u, B_hat⁻¹ u⟫_ℝ` yields a positive definite matrix via `lowRankRho`. -/
theorem posDef_shiftedRankOneMatrix_lowRankRho_of_lt {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat : ℝ) {γ : ℝ}
    (hγ_lt : -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < γ) :
    (shiftedRankOneMatrix B_hat u ρ_hat (lowRankRho B_hat u ρ_hat γ)).PosDef := by
  have hmul := (div_lt_iff₀ (inner_posDef_pos hB.inv hu)).mp hγ_lt
  have hpos : 0 < 1 + γ * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := by linarith
  exact (posDef_shiftedRankOneMatrix_lowRankRho_iff hB u ρ_hat hpos.ne').mpr hpos

/-- **Bundled $\rho \leftrightarrow \gamma$ involution bijection** (`(4.4)`–`(4.5)`, `sqn.tex`,
`lines 757–773`) for `B_hat.PosDef` and `u ≠ 0`. -/
noncomputable def lowRankRhoGammaEquiv {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat : ℝ) :
    {ρ : ℝ // -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < ρ - ρ_hat} ≃
      {γ : ℝ // -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < γ} where
  toFun ρ := ⟨lowRankGamma B_hat u ρ_hat ρ.1, by
    have hs_pos : 0 < ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := inner_posDef_pos hB.inv hu
    have hmul := (div_lt_iff₀ hs_pos).mp ρ.2
    have hd_pos : 0 < 1 + (ρ.1 - ρ_hat) * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := by linarith
    have hinv_pos : 0 < 1 + lowRankGamma B_hat u ρ_hat ρ.1 * ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ := by
      rw [one_add_lowRankGamma_mul_eq_inv hd_pos.ne']; exact inv_pos.mpr hd_pos
    rw [div_lt_iff₀ hs_pos]; linarith⟩
  invFun γ := ⟨lowRankRho B_hat u ρ_hat γ.1,
    (posDef_shiftedRankOneMatrix_iff_lt hB hu ρ_hat _).mp
      (posDef_shiftedRankOneMatrix_lowRankRho_of_lt hB hu ρ_hat γ.2)⟩
  left_inv ρ := Subtype.ext <|
    lowRankRho_lowRankGamma (by linarith [(div_lt_iff₀ (inner_posDef_pos hB.inv hu)).mp ρ.2])
  right_inv γ := Subtype.ext <|
    lowRankGamma_lowRankRho ρ_hat (by linarith [(div_lt_iff₀ (inner_posDef_pos hB.inv hu)).mp γ.2])

@[simp, grind =]
theorem lowRankRhoGammaEquiv_apply {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat : ℝ)
    (ρ : {ρ : ℝ // -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < ρ - ρ_hat}) :
    (lowRankRhoGammaEquiv hB hu ρ_hat ρ : ℝ) = lowRankGamma B_hat u ρ_hat ρ.1 := rfl

@[simp, grind =]
theorem lowRankRhoGammaEquiv_symm_apply {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (ρ_hat : ℝ)
    (γ : {γ : ℝ // -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < γ}) :
    ((lowRankRhoGammaEquiv hB hu ρ_hat).symm γ : ℝ) = lowRankRho B_hat u ρ_hat γ.1 := rfl

/-! ### 4. Simplified deterministic model `(DS)` -/

/-- Feasibility predicate for the simplified deterministic low-rank model `(DS)` (`\label{form:P}`,
`sqn.tex`, `lines 776–787`). -/
def IsModelDSFeasible (B_hat : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (γ : ℝ)
    (p_k : EuclideanSpace ℝ ι) : Prop :=
  p_k = lowRankDir B_hat (g k - g (k - 1)) (g k) γ ∧
    -1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ < γ

/-- Definitional unfolding of `IsModelDSFeasible`. -/
theorem isModelDSFeasible_def (B_hat : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ)
    (γ : ℝ) (p_k : EuclideanSpace ℝ ι) :
    IsModelDSFeasible B_hat g k γ p_k = (p_k = lowRankDir B_hat (g k - g (k - 1)) (g k) γ ∧
      -1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ < γ) := rfl

@[simp, grind =]
theorem isModelDSFeasible_iff {B_hat : Matrix ι ι ℝ} {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    {γ : ℝ} {p_k : EuclideanSpace ℝ ι} :
    IsModelDSFeasible B_hat g k γ p_k ↔ p_k = lowRankDir B_hat (g k - g (k - 1)) (g k) γ ∧
      -1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ < γ := Iff.rfl

/-- Forward feasibility reduction from `(D)` to `(DS)` via `lowRankGamma`. -/
theorem isModelDSFeasible_lowRankGamma_of_isDetQNFeasible {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0)
    (ρ_hat ρ : ℝ) {p_k : EuclideanSpace ℝ ι}
    (hfeas : IsDetQNFeasible (g k) p_k (shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat ρ)) :
    IsModelDSFeasible B_hat g k (lowRankGamma B_hat (g k - g (k - 1)) ρ_hat ρ) p_k := by
  let u := g k - g (k - 1)
  rcases isDetQNFeasible_iff.mp hfeas with ⟨hsys, hPos⟩
  have hρ_lt := (posDef_shiftedRankOneMatrix_iff_lt hB hu ρ_hat ρ).mp hPos
  have hd_pos := (posDef_shiftedRankOneMatrix_iff hB u ρ_hat ρ).mp hPos
  have hp_eq : p_k = -(shiftedRankOneMatrix B_hat u ρ_hat ρ)⁻¹.toEuclideanLin (g k) :=
    (toEuclideanLin_eq_neg_iff hPos (g k) p_k).mp hsys
  rw [neg_inv_shiftedRankOneMatrix_toEuclideanLin hB (g k) hd_pos.ne'] at hp_eq
  exact ⟨hp_eq, (lowRankRhoGammaEquiv hB hu ρ_hat ⟨ρ, hρ_lt⟩).2⟩

/-- Reverse feasibility reconstruction from `(DS)` back to `(D)` via `lowRankRho`. -/
theorem isDetQNFeasible_shiftedRankOneMatrix_lowRankRho_of_isModelDSFeasible
    {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hu : g k - g (k - 1) ≠ 0) (ρ_hat : ℝ) {γ : ℝ} {p_k : EuclideanSpace ℝ ι}
    (hds : IsModelDSFeasible B_hat g k γ p_k) :
    IsDetQNFeasible (g k) p_k
      (shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat
        (lowRankRho B_hat (g k - g (k - 1)) ρ_hat γ)) := by
  rcases isModelDSFeasible_iff.mp hds with ⟨rfl, hγ_lt⟩
  have hmul := (div_lt_iff₀ (inner_posDef_pos hB.inv hu)).mp hγ_lt
  exact isDetQNFeasible_iff.mpr
    ⟨toEuclideanLin_shiftedRankOneMatrix_lowRankRho_lowRankDir hB (g k) ρ_hat (by linarith),
      posDef_shiftedRankOneMatrix_lowRankRho_of_lt hB hu ρ_hat hγ_lt⟩

/-- **Exact search-direction feasibility equivalence** (`sqn.tex`, `lines 740–793`) between `(D)`
and `(DS)` when `B_hat.PosDef` and `g k - g (k - 1) ≠ 0`. -/
theorem isDetQNFeasible_shiftedRankOneMatrix_iff_isModelDSFeasible {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0)
    (ρ_hat : ℝ) (p_k : EuclideanSpace ℝ ι) :
    (∃ ρ B_k, B_k = shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat ρ ∧
      IsDetQNFeasible (g k) p_k B_k) ↔ ∃ γ, IsModelDSFeasible B_hat g k γ p_k :=
  ⟨fun ⟨ρ, _, hBk, hfeas⟩ ↦ ⟨_, isModelDSFeasible_lowRankGamma_of_isDetQNFeasible hB hu ρ_hat ρ
    (hBk ▸ hfeas)⟩,
   fun ⟨_, hds⟩ ↦ ⟨_, _, rfl,
    isDetQNFeasible_shiftedRankOneMatrix_lowRankRho_of_isModelDSFeasible hB hu ρ_hat hds⟩⟩

/-- Equality of achievable `gradDiffQuality` objective-value sets between `(D)`, `(DS)`, and the
eliminated 1D parameter ray. -/
theorem image_gradDiffQuality_shiftedRankOneMatrix_eq {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0)
    (ρ_hat : ℝ) :
    {v : ℝ | ∃ ρ p_k B_k,
        B_k = shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat ρ ∧
        IsDetQNFeasible (g k) p_k B_k ∧ v = gradDiffQuality g k p_k} =
      {v : ℝ | ∃ γ p_k, IsModelDSFeasible B_hat g k γ p_k ∧ v = gradDiffQuality g k p_k} ∧
    {v : ℝ | ∃ γ p_k, IsModelDSFeasible B_hat g k γ p_k ∧ v = gradDiffQuality g k p_k} =
      (fun γ : ℝ ↦ gradDiffQuality g k (lowRankDir B_hat (g k - g (k - 1)) (g k) γ)) ''
        Set.Ioi (-1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ) := by
  refine ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨ρ, p_k, B_k, hBk, hf, hv⟩ ↦ ?_, fun ⟨γ, p_k, hds, hv⟩ ↦ ?_⟩
    · obtain ⟨γ, hds⟩ := (isDetQNFeasible_shiftedRankOneMatrix_iff_isModelDSFeasible hB hu ρ_hat
        p_k).mp ⟨ρ, B_k, hBk, hf⟩; exact ⟨γ, p_k, hds, hv⟩
    · obtain ⟨ρ, B_k, hBk, hf⟩ := (isDetQNFeasible_shiftedRankOneMatrix_iff_isModelDSFeasible hB hu
        ρ_hat p_k).mpr ⟨γ, hds⟩; exact ⟨ρ, p_k, B_k, hBk, hf, hv⟩
  · simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioi, isModelDSFeasible_iff]
    exact ⟨fun ⟨γ, _, ⟨hp, hγ⟩, hv⟩ ↦ ⟨γ, hγ, (hv.trans (congrArg _ hp)).symm⟩,
      fun ⟨γ, hγ, hv⟩ ↦ ⟨γ, _, ⟨rfl, hγ⟩, hv.symm⟩⟩

/-- Optimal-value (`IsLeast`) preservation between `(D)` and `(DS)`. -/
theorem isLeast_gradDiffQuality_shiftedRankOneMatrix_iff {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0)
    (ρ_hat v_star : ℝ) :
    IsLeast {v : ℝ | ∃ ρ p_k B_k,
        B_k = shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat ρ ∧
        IsDetQNFeasible (g k) p_k B_k ∧ v = gradDiffQuality g k p_k} v_star ↔
      IsLeast {v : ℝ | ∃ γ p_k,
        IsModelDSFeasible B_hat g k γ p_k ∧ v = gradDiffQuality g k p_k} v_star := by
  rw [(image_gradDiffQuality_shiftedRankOneMatrix_eq hB hu ρ_hat).1]

/-- Nonemptiness, boundedness below by `0`, and `sInf` preservation between `(D)` and `(DS)`. -/
theorem sInf_gradDiffQuality_shiftedRankOneMatrix_eq {B_hat : Matrix ι ι ℝ}
    (hB : B_hat.PosDef) {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0)
    (ρ_hat : ℝ) :
    let S_D := {v : ℝ | ∃ ρ p_k B_k,
      B_k = shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat ρ ∧
      IsDetQNFeasible (g k) p_k B_k ∧ v = gradDiffQuality g k p_k}
    let S_DS := {v : ℝ | ∃ γ p_k, IsModelDSFeasible B_hat g k γ p_k ∧ v = gradDiffQuality g k p_k}
    S_D.Nonempty ∧ BddBelow S_D ∧ S_DS.Nonempty ∧ BddBelow S_DS ∧ sInf S_D = sInf S_DS := by
  intro S_D S_DS
  have hEq : S_D = S_DS := (image_gradDiffQuality_shiftedRankOneMatrix_eq hB hu ρ_hat).1
  have h0_lt : -1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ < 0 :=
    div_neg_of_neg_of_pos neg_one_lt_zero (inner_posDef_pos hB.inv hu)
  have hne : S_DS.Nonempty := ⟨_, 0, _, ⟨rfl, h0_lt⟩, rfl⟩
  have hbdd : BddBelow S_DS := ⟨0, fun _ ⟨_, p_k, _, hv⟩ ↦ hv ▸ gradDiffQuality_nonneg g k p_k⟩
  rw [hEq]; exact ⟨hne, hbdd, hne, hbdd, rfl⟩

/-- `γ ↦ gradDiffQuality g k (lowRankDir B_hat u g_curr γ)` is a nonnegative quadratic polynomial
`a * γ ^ 2 + 2 * b * γ + c` with `0 ≤ a`, `0 ≤ c`, and `a = 0 → b = 0`. -/
theorem gradDiffQuality_lowRankDir_eq_quad (B_hat : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (u g_curr : EuclideanSpace ℝ ι) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ (a = 0 → b = 0) ∧
      ∀ γ : ℝ, gradDiffQuality g k (lowRankDir B_hat u g_curr γ) = a * γ ^ 2 + 2 * b * γ + c := by
  let p₀ := -B_hat⁻¹.toEuclideanLin g_curr
  let d := -⟪u, B_hat⁻¹.toEuclideanLin g_curr⟫_ℝ • B_hat⁻¹.toEuclideanLin u
  refine ⟨gradDiffQuality g k d, ∑ i ∈ Finset.range k, ⟪g (i + 1) - g i, p₀⟫_ℝ *
    ⟪g (i + 1) - g i, d⟫_ℝ, gradDiffQuality g k p₀, gradDiffQuality_nonneg g k d,
    gradDiffQuality_nonneg g k p₀, fun ha ↦ Finset.sum_eq_zero fun i hi ↦ by
      rw [(gradDiffQuality_eq_zero_iff g k d).mp ha i (Finset.mem_range.mp hi), mul_zero],
    fun γ ↦ ?_⟩
  have hdir : lowRankDir B_hat u g_curr γ = p₀ + γ • d := by
    apply WithLp.ofLp_injective 2; ext i; simp [lowRankDir_def, p₀, d]; ring
  rw [hdir, gradDiffQuality_def, gradDiffQuality_def, gradDiffQuality_def, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_right, inner_smul_right]; ring

/-- Convexity of `γ ↦ gradDiffQuality g k (lowRankDir B_hat u g_curr γ)` on `ℝ`. -/
theorem convexOn_gradDiffQuality_lowRankDir (B_hat : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (u g_curr : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (fun γ : ℝ ↦ gradDiffQuality g k (lowRankDir B_hat u g_curr γ)) := by
  obtain ⟨a, b, c, ha, _, _, hq⟩ := gradDiffQuality_lowRankDir_eq_quad B_hat g k u g_curr
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [hq, smul_eq_mul]
  have hid : α * (a * x ^ 2 + 2 * b * x + c) + β * (a * y ^ 2 + 2 * b * y + c) -
      (a * (α * x + β * y) ^ 2 + 2 * b * (α * x + β * y) + c) =
      a * α * β * (x - y) ^ 2 := by rw [show β = 1 - α by linarith]; ring
  linarith [show 0 ≤ a * α * β * (x - y) ^ 2 by positivity]

/-- Global minimizer attainment of `γ ↦ gradDiffQuality g k (lowRankDir B_hat u g_curr γ)` on any
closed half-ray `Set.Ici γ_min` (`sqn.tex`, `lines 788–790`). -/
theorem exists_isMinOn_gradDiffQuality_lowRankDir_Ici (B_hat : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (k : ℕ) (u g_curr : EuclideanSpace ℝ ι) (γ_min : ℝ) :
    ∃ γ_star ∈ Set.Ici γ_min,
      IsMinOn (fun γ : ℝ ↦ gradDiffQuality g k (lowRankDir B_hat u g_curr γ))
        (Set.Ici γ_min) γ_star := by
  obtain ⟨a, b, c, ha, _, hab0, hq⟩ := gradDiffQuality_lowRankDir_eq_quad B_hat g k u g_curr
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · refine ⟨γ_min, Set.mem_Ici.mpr le_rfl, fun γ _ ↦ ?_⟩
    change gradDiffQuality g k (lowRankDir B_hat u g_curr γ_min) ≤
      gradDiffQuality g k (lowRankDir B_hat u g_curr γ)
    rw [hq γ_min, hq γ, hab0 rfl]; ring_nf; exact le_rfl
  · let γ_unc : ℝ := -b / a; let γ_star : ℝ := max γ_min γ_unc
    refine ⟨γ_star, le_max_left γ_min γ_unc, fun γ hγ ↦ ?_⟩
    change gradDiffQuality g k (lowRankDir B_hat u g_curr γ_star) ≤
      gradDiffQuality g k (lowRankDir B_hat u g_curr γ)
    have hγ_ge : γ_min ≤ γ := hγ
    have hcomp : ∀ t : ℝ, a * t ^ 2 + 2 * b * t + c = a * (t - γ_unc) ^ 2 + (c - b ^ 2 / a) :=
      fun t ↦ by dsimp only [γ_unc]; field_simp [ha_pos.ne']; ring
    rw [hq γ_star, hq γ, hcomp γ_star, hcomp γ]
    have hsq_le : (γ_star - γ_unc) ^ 2 ≤ (γ - γ_unc) ^ 2 := by
      rcases le_or_gt γ_min γ_unc with hle | hgt
      · rw [show γ_star = γ_unc from max_eq_right hle, sub_self, zero_pow (by decide)]
        exact sq_nonneg _
      · rw [show γ_star = γ_min from max_eq_left hgt.le]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq_le ha_pos.le]

/-- **Tolerance-regularized `(DS)` solvability** (`sqn.tex`, `lines 788–792`): for `B_hat.PosDef`,
`g k - g (k - 1) ≠ 0`, and `0 < δ`, the closed ray shifted by `δ` above the strict lower bound
admits a global minimizer `γ_star` satisfying both `IsModelDSFeasible` and `IsDetQNFeasible`. -/
theorem exists_isModelDSFeasible_isMinOn_of_pos_tol {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {g : ℕ → EuclideanSpace ℝ ι} {k : ℕ} (hu : g k - g (k - 1) ≠ 0) (ρ_hat : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    let γ_min := -1 / ⟪g k - g (k - 1), B_hat⁻¹.toEuclideanLin (g k - g (k - 1))⟫_ℝ + δ
    ∃ γ_star ∈ Set.Ici γ_min,
      IsModelDSFeasible B_hat g k γ_star (lowRankDir B_hat (g k - g (k - 1)) (g k) γ_star) ∧
      IsDetQNFeasible (g k) (lowRankDir B_hat (g k - g (k - 1)) (g k) γ_star)
        (shiftedRankOneMatrix B_hat (g k - g (k - 1)) ρ_hat
          (lowRankRho B_hat (g k - g (k - 1)) ρ_hat γ_star)) ∧
      IsMinOn (fun γ : ℝ ↦ gradDiffQuality g k (lowRankDir B_hat (g k - g (k - 1)) (g k) γ))
        (Set.Ici γ_min) γ_star := by
  intro γ_min; let u := g k - g (k - 1)
  obtain ⟨γ_star, hmem, hmin⟩ :=
    exists_isMinOn_gradDiffQuality_lowRankDir_Ici B_hat g k u (g k) γ_min
  have hmem_le : γ_min ≤ γ_star := hmem
  have hds : IsModelDSFeasible B_hat g k γ_star (lowRankDir B_hat u (g k) γ_star) :=
    ⟨rfl, by dsimp only [γ_min, u] at hmem_le ⊢; linarith⟩
  exact ⟨γ_star, hmem, hds,
    isDetQNFeasible_shiftedRankOneMatrix_lowRankRho_of_isModelDSFeasible hB hu ρ_hat hds, hmin⟩

end LowRankShermanMorrison

/-! ### 5. Concrete `Fin 2` non-vacuity witness -/

section FinTwoWitness

/-- Concrete two-dimensional (`Fin 2`) witness for the low-rank Sherman–Morrison reformulation and
model `(DS)` with `B_hat = Matrix.diagonal ![2, 1]`, nonzero `g 0, g 1, g 2`, `g 2 - g 1 ≠ 0`,
interior optimal parameter `γ* = -4 / 13 ↔ ρ* = 5` (at `ρ_hat = 1`), and strict quality
improvement from `20` to `4 / 13`. -/
theorem exists_finTwo_lowRankDS_witness :
    ∃ (B_hat : Matrix (Fin 2) (Fin 2) ℝ) (hB : B_hat.PosDef)
      (g : ℕ → EuclideanSpace ℝ (Fin 2)) (hu : g 2 - g 1 ≠ 0),
      B_hat = Matrix.diagonal ![2, 1] ∧ g 0 ≠ 0 ∧ g 1 ≠ 0 ∧ g 2 ≠ 0 ∧
      let u := g 2 - g 1; let γ_star : ℝ := -4 / 13; let ρ_star : ℝ := 5
      let p_star := lowRankDir B_hat u (g 2) γ_star
      ∃ (hρ : -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < ρ_star - 1)
        (hγ : -1 / ⟪u, B_hat⁻¹.toEuclideanLin u⟫_ℝ < γ_star),
        (lowRankRhoGammaEquiv hB hu 1 ⟨ρ_star, hρ⟩ : ℝ) = γ_star ∧
        ((lowRankRhoGammaEquiv hB hu 1).symm ⟨γ_star, hγ⟩ : ℝ) = ρ_star ∧
        IsModelDSFeasible B_hat g 2 γ_star p_star ∧
        IsDetQNFeasible (g 2) p_star (shiftedRankOneMatrix B_hat u 1 ρ_star) ∧
        gradDiffQuality g 2 p_star = 4 / 13 ∧
        gradDiffQuality g 2 p_star < gradDiffQuality g 2 (lowRankDir B_hat u (g 2) 0) ∧
        IsMinOn (fun γ : ℝ ↦ gradDiffQuality g 2 (lowRankDir B_hat u (g 2) γ)) Set.univ γ_star := by
  let B_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hB : B_hat.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBinv : B_hat⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := Matrix.inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B_hat, Matrix.mul_apply, Fin.sum_univ_two])
  let g : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![2, 1] | 1 => WithLp.toLp 2 ![0, 1] | _ => WithLp.toLp 2 ![2, 2]
  have hnz : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), v.ofLp i ≠ 0 → v ≠ 0 :=
    fun v i hi h0 ↦ hi (by simp [h0])
  have hg0 : g 0 ≠ 0 := hnz _ 0 (by norm_num [g])
  have hu_eq : g 2 - g 1 = WithLp.toLp 2 ![2, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [g]
  have hu : g 2 - g 1 ≠ 0 := hu_eq ▸ hg0
  have hd0_eq : g 1 - g 0 = WithLp.toLp 2 ![-2, 0] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [g]
  have hBu : B_hat⁻¹.toEuclideanLin (g 2 - g 1) = WithLp.toLp 2 ![1, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [hu_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hBinv, Matrix.mulVec_diagonal]
  have hBg2 : B_hat⁻¹.toEuclideanLin (g 2) = WithLp.toLp 2 ![1, 2] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hBinv, Matrix.mulVec_diagonal]
  have hs : ⟪g 2 - g 1, B_hat⁻¹.toEuclideanLin (g 2 - g 1)⟫_ℝ = 3 := by
    rw [hBu, hu_eq, PiLp.inner_apply]; simp [Fin.sum_univ_two]; norm_num
  have hug2 : ⟪g 2 - g 1, B_hat⁻¹.toEuclideanLin (g 2)⟫_ℝ = 4 := by
    rw [hBg2, hu_eq, PiLp.inner_apply]; simp [Fin.sum_univ_two]; norm_num
  have hqual_eq : ∀ γ : ℝ, gradDiffQuality g 2 (lowRankDir B_hat (g 2 - g 1) (g 2) γ) =
      208 * (γ + 4 / 13) ^ 2 + 4 / 13 := fun γ ↦ by
    have hp_ofLp : (lowRankDir B_hat (g 2 - g 1) (g 2) γ).ofLp = ![-1 - 4 * γ, -2 - 4 * γ] := by
      ext i; rw [lowRankDir_def, hug2, hBg2, hBu]; fin_cases i <;> simp <;> ring
    rw [gradDiffQuality_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, PiLp.inner_apply, PiLp.inner_apply, hp_ofLp, hd0_eq, hu_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; ring
  refine ⟨B_hat, hB, g, hu, rfl, hg0, hnz _ 1 (by norm_num [g]), hnz _ 0 (by norm_num [g]),
    by rw [hs]; norm_num, by rw [hs]; norm_num, ?_, ?_, ⟨rfl, by rw [hs]; norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [lowRankRhoGammaEquiv_apply]; dsimp only; rw [lowRankGamma_def, hs]; norm_num
  · rw [lowRankRhoGammaEquiv_symm_apply]; dsimp only; rw [lowRankRho_def, hs]; norm_num
  · rw [← show lowRankRho B_hat (g 2 - g 1) 1 (-4 / 13) = 5 by rw [lowRankRho_def, hs]; norm_num]
    exact isDetQNFeasible_shiftedRankOneMatrix_lowRankRho_of_isModelDSFeasible hB hu 1
      ⟨rfl, by rw [hs]; norm_num⟩
  · rw [hqual_eq (-4 / 13)]; norm_num
  · rw [hqual_eq (-4 / 13), hqual_eq 0]; norm_num
  · intro γ _
    change gradDiffQuality g 2 (lowRankDir B_hat (g 2 - g 1) (g 2) (-4 / 13)) ≤
      gradDiffQuality g 2 (lowRankDir B_hat (g 2 - g 1) (g 2) γ)
    rw [hqual_eq (-4 / 13), hqual_eq γ]; linarith [show 0 ≤ 208 * (γ + 4 / 13) ^ 2 by positivity]

end FinTwoWitness

end Papers.arxiv_2109_00072
