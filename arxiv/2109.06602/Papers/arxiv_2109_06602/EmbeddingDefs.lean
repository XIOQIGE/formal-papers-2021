module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, "$$\varepsilon
   $$-Isometric Dimension Reduction for Incompressible Subsets of $$\ell _p$$",
   arXiv:2109.06602, https://arxiv.org/abs/2109.06602, DOI:
   https://doi.org/10.1007/s00454-023-00587-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

/-!
# Metric Embedding, Dimension Reduction, and Incompressibility Definitions

Foundational definitions and structural equivalence lemmas for Sections 1 and 2.2–2.3 of
Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction for incompressible subsets of
$\ell_p$* (`quasi-dimension.tex`).

## Main declarations

- `Papers.arxiv_2109_06602.abs_sub_le_abs_rpow_sub_rpow_rpow`,
  `Papers.arxiv_2109_06602.abs_sub_le_sqrt_abs_sq_sub_sq`:
  elementary `|a - b| ≤ |a ^ p - b ^ p| ^ (1 / p)` and quadratic specialization inequalities.
- `Papers.arxiv_2109_06602.IsBiLipschitzEmbeddingWith`,
  `Papers.arxiv_2109_06602.isBiLipschitzEmbeddingWith_iff_exists_biLipschitzWith`,
  `Papers.arxiv_2109_06602.IsEpsIsometricEmbedding`,
  `Papers.arxiv_2109_06602.isEpsIsometricEmbedding_one_of_rpow`:
  bi-Lipschitz and `(ε, r)`-isometric embeddings, `BiLipschitzWith` bridge, and `r = p → 1`.
- `Papers.arxiv_2109_06602.AdmitsBiLipschitzDimReductionWith`,
  `Papers.arxiv_2109_06602.AdmitsBiLipschitzDimReduction`,
  `Papers.arxiv_2109_06602.admitsBiLipschitzDimReductionWith_iff_card_le`,
  `Papers.arxiv_2109_06602.AdmitsMetricDimReduction`,
  `Papers.arxiv_2109_06602.le_of_admitsMetricDimReduction_of_nontrivial`,
  `Papers.arxiv_2109_06602.admitsBiLipschitzDimReductionWith_of_metricDimReduction`,
  `Papers.arxiv_2109_06602.admitsBiLipschitzDimReduction_of_metricDimReduction`,
  `Papers.arxiv_2109_06602.AdmitsEpsIsometricDimReduction`,
  `Papers.arxiv_2109_06602.admitsEpsIsometricDimReduction_of_biLipschitzDimReductionWith`,
  `Papers.arxiv_2109_06602.AdmitsLinearLpEpsIsometricDimReduction`:
  dimension reduction predicates, scaling reductions, and linear `ℓ_p` specialization.
- `Papers.arxiv_2109_06602.maxAbsFn`, `Papers.arxiv_2109_06602.memLp_maxAbsFn`,
  `Papers.arxiv_2109_06602.incompressibility`,
  `Papers.arxiv_2109_06602.IsIncompressible`,
  `Papers.arxiv_2109_06602.incompressibility_eq_norm_toLp`,
  `Papers.arxiv_2109_06602.uniformFinMeasure`,
  `Papers.arxiv_2109_06602.norm_lp_uniformFinMeasure_le_of_le`,
  `Papers.arxiv_2109_06602.closedBall_uniformFinMeasure_subset`,
  `Papers.arxiv_2109_06602.lp_not_finiteDimensional`,
  `Papers.arxiv_2109_06602.uniformFinMeasure_four_witness`:
  incompressibility, `L_p^N` counting measure, `B_{L_q^N} ⊆ B_{L_p^N}`, infinite dimensionality
  of `ℓ_p`, and a non-degenerate `uniformFinMeasure 4` witness.

## Source correspondence

- `quasi-dimension.tex`: Sec. 1.1 (`IsBiLipschitzEmbeddingWith`,
  `AdmitsBiLipschitzDimReductionWith`, `AdmitsBiLipschitzDimReduction`); Sec. 1.2 (`maxAbsFn`,
  `incompressibility`, `IsIncompressible`, `IsEpsIsometricEmbedding`,
  `abs_sub_le_abs_rpow_sub_rpow_rpow`, `isEpsIsometricEmbedding_one_of_rpow`); Sec. 1.4
  (`AdmitsMetricDimReduction`, `le_of_admitsMetricDimReduction_of_nontrivial`,
  `admitsBiLipschitzDimReductionWith_of_metricDimReduction`,
  `admitsBiLipschitzDimReduction_of_metricDimReduction`, `AdmitsEpsIsometricDimReduction`,
  `admitsEpsIsometricDimReduction_of_biLipschitzDimReductionWith`); Sec. 1.5
  (`AdmitsLinearLpEpsIsometricDimReduction`); Sec. 2.2 (`uniformFinMeasure`,
  `norm_lp_uniformFinMeasure_le_of_le`, `closedBall_uniformFinMeasure_subset`,
  `abs_sub_le_sqrt_abs_sq_sub_sq`).

## Formalization Notes

None.
-/

public section

open Metric MeasureTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2109_06602

section RealInequalities

/-- For `1 ≤ p` and nonnegative `a, b : ℝ`, `|a - b| ≤ |a ^ p - b ^ p| ^ (1 / p)`. -/
theorem abs_sub_le_abs_rpow_sub_rpow_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |a - b| ≤ |a ^ p - b ^ p| ^ (1 / p) := by
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v - u ≤ (v ^ p - u ^ p) ^ (1 / p) := by
    intro u v hu huv
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hpow : (v - u) ^ p + u ^ p ≤ v ^ p := by
      simpa [sub_add_cancel] using Real.add_rpow_le_rpow_add hvu hu hp
    calc v - u = ((v - u) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hvu, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (v ^ p - u ^ p) ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg hvu p)
          (le_sub_iff_add_le.mpr hpow) (one_div_nonneg.mpr hp_pos.le)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab (zero_le_one.trans hp)))]
    exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (zero_le_one.trans hp)))]
    exact hle hb hba

/-- Quadratic specialization: for nonnegative `a, b : ℝ`, `|a - b| ≤ √|a ^ 2 - b ^ 2|`. -/
theorem abs_sub_le_sqrt_abs_sq_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  rw [Real.sqrt_eq_rpow]
  simpa [Real.rpow_two] using
    abs_sub_le_abs_rpow_sub_rpow_rpow (by norm_num : (1 : ℝ) ≤ 2) ha hb

end RealInequalities

section Embeddings

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- A map `f : M → N` is a bi-Lipschitz embedding with distortion at most `α` if `1 ≤ α` and
there exists `σ > 0` with `σ * dist x y ≤ dist (f x) (f y) ≤ α * σ * dist x y`. -/
def IsBiLipschitzEmbeddingWith (α : ℝ) (f : M → N) : Prop :=
  1 ≤ α ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ x y : M,
    σ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ α * σ * dist x y

theorem isBiLipschitzEmbeddingWith_def (α : ℝ) (f : M → N) :
    IsBiLipschitzEmbeddingWith α f = (1 ≤ α ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ x y : M,
      σ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ α * σ * dist x y) := by rfl

@[simp, grind =]
theorem isBiLipschitzEmbeddingWith_iff (α : ℝ) (f : M → N) :
    IsBiLipschitzEmbeddingWith α f ↔ 1 ≤ α ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ x y : M,
      σ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ α * σ * dist x y := Iff.rfl

/-- Bridge between `IsBiLipschitzEmbeddingWith` and `BiLipschitzWith`. -/
theorem isBiLipschitzEmbeddingWith_iff_exists_biLipschitzWith {α : ℝ} {f : M → N} :
    IsBiLipschitzEmbeddingWith α f ↔
      1 ≤ α ∧ ∃ σ : ℝ≥0, 0 < σ ∧ BiLipschitzWith σ⁻¹ (Real.toNNReal α * σ) f := by
  constructor
  · rintro ⟨hα, σ, hσ, hf⟩
    let σ' : ℝ≥0 := ⟨σ, hσ.le⟩
    refine ⟨hα, σ', hσ, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
    exact ⟨by rw [NNReal.coe_inv]; exact (le_inv_mul_iff₀ hσ).mpr (hf x y).1,
      by rw [NNReal.coe_mul, Real.coe_toNNReal α (zero_le_one.trans hα)]; exact (hf x y).2⟩
  · rintro ⟨hα, σ, hσ, hf⟩
    have hσ' : (0 : ℝ) < σ := hσ
    refine ⟨hα, σ, hσ', fun x y ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := biLipschitzWith_iff_dist.mp hf x y
    exact ⟨by rw [NNReal.coe_inv] at hlo; exact (le_inv_mul_iff₀ hσ').mp hlo,
      by rw [NNReal.coe_mul, Real.coe_toNNReal α (zero_le_one.trans hα)] at hhi; exact hhi⟩

/-- A map `f : M → N` is an `(ε, r)`-isometric embedding if
`dist x y ^ r - ε ≤ dist (f x) (f y) ^ r ≤ dist x y ^ r + ε` for all `x, y : M`. -/
def IsEpsIsometricEmbedding (ε r : ℝ) (f : M → N) : Prop :=
  ∀ x y : M, dist x y ^ r - ε ≤ dist (f x) (f y) ^ r ∧
    dist (f x) (f y) ^ r ≤ dist x y ^ r + ε

theorem isEpsIsometricEmbedding_def (ε r : ℝ) (f : M → N) :
    IsEpsIsometricEmbedding ε r f = (∀ x y : M, dist x y ^ r - ε ≤ dist (f x) (f y) ^ r ∧
      dist (f x) (f y) ^ r ≤ dist x y ^ r + ε) := by rfl

@[simp, grind =]
theorem isEpsIsometricEmbedding_iff (ε r : ℝ) (f : M → N) :
    IsEpsIsometricEmbedding ε r f ↔ ∀ x y : M, dist x y ^ r - ε ≤ dist (f x) (f y) ^ r ∧
      dist (f x) (f y) ^ r ≤ dist x y ^ r + ε := Iff.rfl

/-- For `1 ≤ p`, every `(ε, p)`-isometric embedding is an `(ε ^ (1 / p), 1)`-isometric
embedding. -/
theorem isEpsIsometricEmbedding_one_of_rpow {ε p : ℝ} {f : M → N} (hp : 1 ≤ p)
    (hf : IsEpsIsometricEmbedding ε p f) : IsEpsIsometricEmbedding (ε ^ (1 / p)) 1 f := by
  intro x y
  obtain ⟨hlo, hhi⟩ := hf x y
  have habs_pow : |dist (f x) (f y) ^ p - dist x y ^ p| ≤ ε :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hhi, sub_le_iff_le_add'.mpr (by linarith)⟩
  have habs : |dist (f x) (f y) - dist x y| ≤ ε ^ (1 / p) :=
    (abs_sub_le_abs_rpow_sub_rpow_rpow hp dist_nonneg dist_nonneg).trans <|
      Real.rpow_le_rpow (abs_nonneg _) habs_pow (one_div_nonneg.mpr (zero_le_one.trans hp))
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp habs
  simp only [Real.rpow_one]
  exact ⟨by linarith, by linarith⟩

end Embeddings

section DimReduction

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real normed space `E` admits bi-Lipschitz dimension reduction with distortion `α` if
`1 ≤ α` and some `k : ℕ → ℕ` (`1 ≤ k n`, `log (k n) / log n → 0`) bounds the subspace dimension
for bi-Lipschitz embeddings of every `n`-point subset `S` of `E`. -/
def AdmitsBiLipschitzDimReductionWith (α : ℝ) : Prop :=
  1 ≤ α ∧ ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (S : Finset E), S.card = n → ∃ (F : Submodule ℝ E),
      Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧ ∃ f : S → F, IsBiLipschitzEmbeddingWith α f

/-- `E` admits bi-Lipschitz dimension reduction if it does for some `α : ℝ`. -/
def AdmitsBiLipschitzDimReduction : Prop :=
  ∃ α : ℝ, AdmitsBiLipschitzDimReductionWith E α

/-- `E` admits metric dimension reduction with moduli `(ω, Ω)` if some subpolynomial `k : ℕ → ℕ`
bounds the subspace dimension for `(ω, Ω)`-distance-preserving maps on `n`-tuples in `E`. -/
def AdmitsMetricDimReduction (ω Ω : ℝ → ℝ) : Prop :=
  ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (x : Fin n → E), ∃ (F : Submodule ℝ E),
      Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧ ∃ y : Fin n → F, ∀ i j : Fin n,
        ω (‖x i - x j‖) ≤ ‖(y i : E) - (y j : E)‖ ∧ ‖(y i : E) - (y j : E)‖ ≤ Ω (‖x i - x j‖)

/-- `Metric.closedBall (0 : E) 1` admits `(ε, r)`-isometric dimension reduction if some
subpolynomial `k : ℕ → ℕ` bounds the subspace dimension for `(ε, r)`-isometric maps on
`n`-tuples in `Metric.closedBall (0 : E) 1`. -/
def AdmitsEpsIsometricDimReduction (ε r : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ Metric.closedBall (0 : E) 1) →
      ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧
        ∃ y : Fin n → F, ∀ i j : Fin n,
          ‖x i - x j‖ ^ r - ε ≤ ‖(y i : E) - (y j : E)‖ ^ r ∧
          ‖(y i : E) - (y j : E)‖ ^ r ≤ ‖x i - x j‖ ^ r + ε

variable {E}

theorem admitsBiLipschitzDimReductionWith_def (α : ℝ) :
    AdmitsBiLipschitzDimReductionWith E α = (1 ≤ α ∧ ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (S : Finset E), S.card = n → ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧
        Module.finrank ℝ F ≤ k n ∧ ∃ f : S → F, IsBiLipschitzEmbeddingWith α f) := by rfl

theorem admitsBiLipschitzDimReductionWith_iff (α : ℝ) :
    AdmitsBiLipschitzDimReductionWith E α ↔ (1 ≤ α ∧ ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (S : Finset E), S.card = n → ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧
        Module.finrank ℝ F ≤ k n ∧ ∃ f : S → F, IsBiLipschitzEmbeddingWith α f) := Iff.rfl

theorem admitsBiLipschitzDimReduction_def :
    AdmitsBiLipschitzDimReduction E = (∃ α : ℝ, AdmitsBiLipschitzDimReductionWith E α) := by rfl

theorem admitsBiLipschitzDimReduction_iff :
    AdmitsBiLipschitzDimReduction E ↔ ∃ α : ℝ, AdmitsBiLipschitzDimReductionWith E α := Iff.rfl

theorem admitsMetricDimReduction_def (ω Ω : ℝ → ℝ) :
    AdmitsMetricDimReduction E ω Ω = (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → E), ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧
        Module.finrank ℝ F ≤ k n ∧ ∃ y : Fin n → F, ∀ i j : Fin n,
          ω (‖x i - x j‖) ≤ ‖(y i : E) - (y j : E)‖ ∧
          ‖(y i : E) - (y j : E)‖ ≤ Ω (‖x i - x j‖)) := by rfl

theorem admitsMetricDimReduction_iff (ω Ω : ℝ → ℝ) :
    AdmitsMetricDimReduction E ω Ω ↔ (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → E), ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧
        Module.finrank ℝ F ≤ k n ∧ ∃ y : Fin n → F, ∀ i j : Fin n,
          ω (‖x i - x j‖) ≤ ‖(y i : E) - (y j : E)‖ ∧
          ‖(y i : E) - (y j : E)‖ ≤ Ω (‖x i - x j‖)) := Iff.rfl

theorem admitsEpsIsometricDimReduction_def (ε r : ℝ) :
    AdmitsEpsIsometricDimReduction E ε r = (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ Metric.closedBall (0 : E) 1) →
        ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧ ∃ y : Fin n → F,
          ∀ i j : Fin n, ‖x i - x j‖ ^ r - ε ≤ ‖(y i : E) - (y j : E)‖ ^ r ∧
            ‖(y i : E) - (y j : E)‖ ^ r ≤ ‖x i - x j‖ ^ r + ε) := by rfl

theorem admitsEpsIsometricDimReduction_iff (ε r : ℝ) :
    AdmitsEpsIsometricDimReduction E ε r ↔ (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ Metric.closedBall (0 : E) 1) →
        ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧ ∃ y : Fin n → F,
          ∀ i j : Fin n, ‖x i - x j‖ ^ r - ε ≤ ‖(y i : E) - (y j : E)‖ ^ r ∧
            ‖(y i : E) - (y j : E)‖ ^ r ≤ ‖x i - x j‖ ^ r + ε) := Iff.rfl

private lemma infinite_of_nontrivial_normedSpace [Nontrivial E] : Infinite E := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  refine Infinite.of_injective (fun c : ℝ ↦ c • x₀) fun c₁ c₂ h ↦ ?_
  dsimp only at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right hx₀)

/-- Under `[Nontrivial E]`, bi-Lipschitz dimension reduction for exact `n`-point subsets is
equivalent to bi-Lipschitz dimension reduction for subsets of cardinality at most `n`. -/
theorem admitsBiLipschitzDimReductionWith_iff_card_le [Nontrivial E] (α : ℝ) :
    AdmitsBiLipschitzDimReductionWith E α ↔
      1 ≤ α ∧ ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
        Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
        ∀ (n : ℕ) (S : Finset E), S.card ≤ n →
          ∃ (F : Submodule ℝ E), Module.Finite ℝ F ∧ Module.finrank ℝ F ≤ k n ∧
            ∃ f : S → F, IsBiLipschitzEmbeddingWith α f := by
  have hInf : Infinite E := infinite_of_nontrivial_normedSpace
  constructor
  · rintro ⟨hα, k, hk1, hk_lim, hk_map⟩
    refine ⟨hα, k, hk1, hk_lim, fun n S hSn ↦ ?_⟩
    obtain ⟨T, hST, hTn⟩ := Infinite.exists_superset_card_eq S n hSn
    obtain ⟨F, hFin, hdim, f, _, σ, hσ, hf⟩ := hk_map n T hTn
    refine ⟨F, hFin, hdim, fun u ↦ f ⟨u.1, hST u.2⟩, hα, σ, hσ, fun u v ↦ ?_⟩
    simpa [Subtype.dist_eq] using hf ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩
  · rintro ⟨hα, k, hk1, hk_lim, hk_map⟩
    exact ⟨hα, k, hk1, hk_lim, fun n S hSn ↦ hk_map n S hSn.le⟩

/-- If a nontrivial real normed space `E` admits metric dimension reduction with moduli `(ω, Ω)`
satisfying `ω t / t → a` and `Ω t / t → b` as `t → ∞`, then `a ≤ b`. -/
theorem le_of_admitsMetricDimReduction_of_nontrivial [Nontrivial E] {ω Ω : ℝ → ℝ} {a b : ℝ}
    (hω : Filter.Tendsto (fun t : ℝ ↦ ω t / t) Filter.atTop (nhds a))
    (hΩ : Filter.Tendsto (fun t : ℝ ↦ Ω t / t) Filter.atTop (nhds b))
    (hE : AdmitsMetricDimReduction E ω Ω) : a ≤ b := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨_, _, _, hk_map⟩ := hE
  refine le_of_tendsto_of_tendsto hω hΩ (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let s : ℝ := t / ‖x₀‖
  let x : Fin 2 → E := ![0, s • x₀]
  obtain ⟨_, _, _, y, hy⟩ := hk_map 2 x
  obtain ⟨hlo, hhi⟩ := hy 1 0
  have hnorm : ‖x 1 - x 0‖ = t := by
    rw [show x 1 - x 0 = s • x₀ by simp [x], norm_smul,
      Real.norm_of_nonneg (div_pos ht_pos hx₀_pos).le, div_mul_cancel₀ t hx₀_pos.ne']
  rw [hnorm] at hlo hhi
  exact div_le_div_of_nonneg_right (hlo.trans hhi) ht_pos.le

/-- If a nontrivial real normed space `E` admits metric dimension reduction with moduli `(ω, Ω)`
satisfying `ω t / t → a > 0` and `Ω t / t → b > 0` as `t → ∞`, then for every `η ∈ (0, 1)`, `E`
admits bi-Lipschitz dimension reduction with distortion `((1 + η) / (1 - η)) * (b / a)`. -/
theorem admitsBiLipschitzDimReductionWith_of_metricDimReduction [Nontrivial E] {ω Ω : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω : Filter.Tendsto (fun t : ℝ ↦ ω t / t) Filter.atTop (nhds a))
    (hΩ : Filter.Tendsto (fun t : ℝ ↦ Ω t / t) Filter.atTop (nhds b))
    (hE : AdmitsMetricDimReduction E ω Ω) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    AdmitsBiLipschitzDimReductionWith E (((1 + η) / (1 - η)) * (b / a)) := by
  classical
  have hab : a ≤ b := le_of_admitsMetricDimReduction_of_nontrivial hω hΩ hE
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have hr1 : 1 ≤ (1 + η) / (1 - η) := (one_le_div h1m).mpr (by linarith)
  have hα : 1 ≤ ((1 + η) / (1 - η)) * (b / a) := by
    simpa using mul_le_mul hr1 ((one_le_div ha).mpr hab) zero_le_one (zero_le_one.trans hr1)
  obtain ⟨k, hk1, hk_lim, hk_map⟩ := hE
  refine ⟨hα, k, hk1, hk_lim, fun n S hSn ↦ ?_⟩
  rcases subsingleton_or_nontrivial S with hSub | hNon
  · refine ⟨⊥, inferInstance, by rw [finrank_bot]; exact Nat.zero_le _, fun _ ↦ 0,
      hα, 1, zero_lt_one, fun u v ↦ ?_⟩
    rw [hSub.elim u v, dist_self, dist_self, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · have hω_ev : ∀ᶠ t : ℝ in Filter.atTop, (1 - η) * a ≤ ω t / t :=
      ((Metric.tendsto_nhds.mp hω) (η * a) (mul_pos hη0 ha)).mono fun t ht ↦ by
        rw [Real.dist_eq, abs_lt] at ht; linarith
    have hΩ_ev : ∀ᶠ t : ℝ in Filter.atTop, Ω t / t ≤ (1 + η) * b :=
      ((Metric.tendsto_nhds.mp hΩ) (η * b) (mul_pos hη0 hb)).mono fun t ht ↦ by
        rw [Real.dist_eq, abs_lt] at ht; linarith
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hω_ev
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp hΩ_ev
    let T : ℝ := max 1 (max T₁ T₂)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hSn)).symm
    let x : Fin n → E := fun i ↦ (e i : E)
    let term : Fin n × Fin n → ℝ := fun p ↦ if x p.1 = x p.2 then 0 else T / ‖x p.1 - x p.2‖
    have hterm_nn : ∀ p, 0 ≤ term p := fun p ↦ by
      dsimp only [term]; split_ifs <;> [exact le_rfl; exact div_nonneg hT_pos.le (norm_nonneg _)]
    let s : ℝ := 1 + ∑ p : Fin n × Fin n, term p
    have hs_pos : 0 < s := by
      have hsum := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ hterm_nn p
      linarith
    obtain ⟨F, hFin, hdim, y, hy⟩ := hk_map n (fun i ↦ s • x i)
    refine ⟨F, hFin, hdim, fun u ↦ s⁻¹ • y (e.symm u), hα, (1 - η) * a, mul_pos h1m ha,
      fun u v ↦ ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · simp
    · let i := e.symm u; let j := e.symm v
      have hij : x i ≠ x j := fun hxy ↦ huv (e.symm.injective (e.injective (Subtype.ext hxy)))
      have hd_pos : 0 < ‖x i - x j‖ := norm_sub_pos_iff.mpr hij
      have hd_eq : dist u v = ‖x i - x j‖ := by
        simp only [Subtype.dist_eq, dist_eq_norm]; congr 1; simp [x, i, j]
      have hT_le : T ≤ s * ‖x i - x j‖ := by
        have hle := Finset.single_le_sum (fun p _ ↦ hterm_nn p) (Finset.mem_univ (i, j))
        simp only [term, hij, ↓reduceIte] at hle
        exact (div_le_iff₀ hd_pos).mp (by linarith)
      have ht_pos : 0 < s * ‖x i - x j‖ := mul_pos hs_pos hd_pos
      have ht1 : T₁ ≤ s * ‖x i - x j‖ :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hT_le
      have ht2 : T₂ ≤ s * ‖x i - x j‖ :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans hT_le
      have hlo_t := (le_div_iff₀ ht_pos).mp (hT₁ _ ht1)
      have hhi_t := (div_le_iff₀ ht_pos).mp (hT₂ _ ht2)
      obtain ⟨hylo, hyhi⟩ := hy i j
      rw [show ‖s • x i - s • x j‖ = s * ‖x i - x j‖ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]] at hylo hyhi
      have hyd : dist (s⁻¹ • y i) (s⁻¹ • y j) = s⁻¹ * ‖(y i : E) - (y j : E)‖ := by
        rw [dist_eq_norm, show ‖s⁻¹ • y i - s⁻¹ • y j‖ = ‖((s⁻¹ • y i - s⁻¹ • y j : F) : E)‖
          from rfl, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hc : ((1 + η) / (1 - η)) * (b / a) * ((1 - η) * a) = (1 + η) * b := by
        field_simp [h1m.ne', ha.ne']
      dsimp only; rw [hd_eq, hyd, hc]
      refine ⟨?_, ?_⟩
      · calc (1 - η) * a * ‖x i - x j‖
            = s⁻¹ * ((1 - η) * a * (s * ‖x i - x j‖)) := by field_simp [hs_pos.ne']
          _ ≤ s⁻¹ * ‖(y i : E) - (y j : E)‖ :=
            mul_le_mul_of_nonneg_left (hlo_t.trans hylo) (inv_nonneg.mpr hs_pos.le)
      · calc s⁻¹ * ‖(y i : E) - (y j : E)‖
            ≤ s⁻¹ * ((1 + η) * b * (s * ‖x i - x j‖)) :=
            mul_le_mul_of_nonneg_left (hyhi.trans hhi_t) (inv_nonneg.mpr hs_pos.le)
          _ = (1 + η) * b * ‖x i - x j‖ := by field_simp [hs_pos.ne']

/-- Any real normed space `E` (including trivial ones) admitting metric dimension reduction with
moduli `(ω, Ω)` satisfying `ω t / t → a > 0` and `Ω t / t → b > 0` as `t → ∞` admits bi-Lipschitz
dimension reduction. -/
theorem admitsBiLipschitzDimReduction_of_metricDimReduction {ω Ω : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hω : Filter.Tendsto (fun t : ℝ ↦ ω t / t) Filter.atTop (nhds a))
    (hΩ : Filter.Tendsto (fun t : ℝ ↦ Ω t / t) Filter.atTop (nhds b))
    (hE : AdmitsMetricDimReduction E ω Ω) : AdmitsBiLipschitzDimReduction E := by
  rcases subsingleton_or_nontrivial E with hSub | hNon
  · refine ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ le_rfl, ?_, fun n S _ ↦ ?_⟩
    · simp only [Nat.cast_one, Real.log_one, zero_div, tendsto_const_nhds_iff]
    · refine ⟨⊥, inferInstance, by rw [finrank_bot]; exact Nat.zero_le _,
        fun _ ↦ 0, le_rfl, 1, zero_lt_one, fun u v ↦ ?_⟩
      simp [Subtype.ext (Subsingleton.elim (u : E) (v : E))]
  · exact ⟨_, admitsBiLipschitzDimReductionWith_of_metricDimReduction ha hb hω hΩ hE
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)⟩

/-- If a real normed space `E` admits bi-Lipschitz dimension reduction with distortion
`(1 + ε) / (1 - ε)` for `ε ∈ (0, 1)`, then `Metric.closedBall (0 : E) 1` admits
`(2 * ε, 1)`-isometric dimension reduction. -/
theorem admitsEpsIsometricDimReduction_of_biLipschitzDimReductionWith {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE : AdmitsBiLipschitzDimReductionWith E ((1 + ε) / (1 - ε))) :
    AdmitsEpsIsometricDimReduction E (2 * ε) 1 := by
  classical
  rcases subsingleton_or_nontrivial E with hSub | hNon
  · refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, ?_, fun n x _ ↦ ?_⟩
    · simp only [Nat.cast_one, Real.log_one, zero_div, tendsto_const_nhds_iff]
    · refine ⟨⊥, inferInstance, by rw [finrank_bot]; exact Nat.zero_le _, fun _ ↦ 0, fun i j ↦ ?_⟩
      simp [Subsingleton.elim (x i) (x j)]; linarith
  · have hInf : Infinite E := infinite_of_nontrivial_normedSpace
    obtain ⟨_, k, hk1, hk_lim, hk_map⟩ := hE
    refine ⟨k, hk1, hk_lim, fun n x hx ↦ ?_⟩
    obtain ⟨T, hST, hTn⟩ := Infinite.exists_superset_card_eq (Finset.univ.image x) n
      (Finset.card_image_le.trans (by simp))
    obtain ⟨F, hFin, hdim, f, _, σ, hσ, hf⟩ := hk_map n T hTn
    have hxT : ∀ i : Fin n, x i ∈ T := fun i ↦
      hST (Finset.mem_image_of_mem x (Finset.mem_univ i))
    let y : Fin n → F := fun i ↦ ((1 - ε) / σ) • f ⟨x i, hxT i⟩
    refine ⟨F, hFin, hdim, y, fun i j ↦ ?_⟩
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    have hsc : 0 < (1 - ε) / σ := div_pos h1m hσ
    have hny : ‖(y i : E) - (y j : E)‖ =
        ((1 - ε) / σ) * dist (f ⟨x i, hxT i⟩) (f ⟨x j, hxT j⟩) := by
      simp only [y, Submodule.coe_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hsc.le,
        dist_eq_norm]
      rfl
    obtain ⟨hlo, hhi⟩ := hf ⟨x i, hxT i⟩ ⟨x j, hxT j⟩
    rw [show dist (⟨x i, hxT i⟩ : T) ⟨x j, hxT j⟩ = ‖x i - x j‖ by
      simp [Subtype.dist_eq, dist_eq_norm]] at hlo hhi
    have hn2 : ‖x i - x j‖ ≤ 2 := (norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.mp (hx i), mem_closedBall_zero_iff.mp (hx j)])
    have hlo' : (1 - ε) * ‖x i - x j‖ ≤ ‖(y i : E) - (y j : E)‖ := by
      calc (1 - ε) * ‖x i - x j‖ = ((1 - ε) / σ) * (σ * ‖x i - x j‖) := by field_simp [hσ.ne']
        _ ≤ ((1 - ε) / σ) * dist (f ⟨x i, hxT i⟩) (f ⟨x j, hxT j⟩) :=
          mul_le_mul_of_nonneg_left hlo hsc.le
        _ = ‖(y i : E) - (y j : E)‖ := hny.symm
    have hhi' : ‖(y i : E) - (y j : E)‖ ≤ (1 + ε) * ‖x i - x j‖ := by
      calc ‖(y i : E) - (y j : E)‖ = ((1 - ε) / σ) * dist (f ⟨x i, hxT i⟩) (f ⟨x j, hxT j⟩) :=
          hny
        _ ≤ ((1 - ε) / σ) * (((1 + ε) / (1 - ε)) * σ * ‖x i - x j‖) :=
          mul_le_mul_of_nonneg_left hhi hsc.le
        _ = (1 + ε) * ‖x i - x j‖ := by field_simp [h1m.ne', hσ.ne']
    have hεb : ε * ‖x i - x j‖ ≤ 2 * ε := by nlinarith [hε0, hn2]
    simp only [Real.rpow_one]
    exact ⟨by linarith, by linarith⟩

/-- The closed unit ball of `ℓ_p = lp (fun _ : ℕ ↦ ℝ) p` admits linear `(ε, r)`-isometric
dimension reduction if some subpolynomial `k : ℕ → ℕ` bounds `d` for linear maps
`T : span ℝ (Set.range x) →ₗ[ℝ] PiLp p (fun _ : Fin d ↦ ℝ)` satisfying `(ε, r)`-isometry. -/
def AdmitsLinearLpEpsIsometricDimReduction (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε r : ℝ) : Prop :=
  ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (x : Fin n → lp (fun _ : ℕ ↦ ℝ) p),
      (∀ i, x i ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) →
      ∃ (d : ℕ), d ≤ k n ∧
        ∃ T : Submodule.span ℝ (Set.range x) →ₗ[ℝ] PiLp p (fun _ : Fin d ↦ ℝ),
          ∀ i j : Fin n,
            ‖x i - x j‖ ^ r - ε ≤
              ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ∧
            ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ≤
              ‖x i - x j‖ ^ r + ε

theorem admitsLinearLpEpsIsometricDimReduction_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε r : ℝ) :
    AdmitsLinearLpEpsIsometricDimReduction p ε r = (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → lp (fun _ : ℕ ↦ ℝ) p),
        (∀ i, x i ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) →
        ∃ (d : ℕ), d ≤ k n ∧
          ∃ T : Submodule.span ℝ (Set.range x) →ₗ[ℝ] PiLp p (fun _ : Fin d ↦ ℝ),
            ∀ i j : Fin n, ‖x i - x j‖ ^ r - ε ≤
                ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                  T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ∧
              ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                  T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ≤
                ‖x i - x j‖ ^ r + ε) := by rfl

theorem admitsLinearLpEpsIsometricDimReduction_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε r : ℝ) :
    AdmitsLinearLpEpsIsometricDimReduction p ε r ↔ (∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (x : Fin n → lp (fun _ : ℕ ↦ ℝ) p),
        (∀ i, x i ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) p) 1) →
        ∃ (d : ℕ), d ≤ k n ∧
          ∃ T : Submodule.span ℝ (Set.range x) →ₗ[ℝ] PiLp p (fun _ : Fin d ↦ ℝ),
            ∀ i j : Fin n, ‖x i - x j‖ ^ r - ε ≤
                ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                  T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ∧
              ‖T ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩ -
                  T ⟨x j, Submodule.subset_span (Set.mem_range_self j)⟩‖ ^ r ≤
                ‖x i - x j‖ ^ r + ε) := Iff.rfl

end DimReduction

section Incompressibility

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fintype ι]

/-- Pointwise maximum absolute value `max_{i : ι} |(x i) ω|` of a finite family `x : ι → Lp ℝ p μ`,
defined via `Finset.sup` in `ℝ≥0`. -/
noncomputable def maxAbsFn (x : ι → Lp ℝ p μ) (ω : Ω) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)

theorem maxAbsFn_def (x : ι → Lp ℝ p μ) :
    maxAbsFn x = fun ω ↦ ((Finset.univ.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ) := by rfl

@[simp, grind =]
theorem maxAbsFn_apply (x : ι → Lp ℝ p μ) (ω : Ω) :
    maxAbsFn x ω = ((Finset.univ.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ) := by rfl

/-- `maxAbsFn x` is pointwise nonnegative. -/
theorem maxAbsFn_nonneg (x : ι → Lp ℝ p μ) (ω : Ω) : 0 ≤ maxAbsFn x ω :=
  NNReal.coe_nonneg _

/-- Every coordinate function `|(x i) ω|` is bounded above pointwise by `maxAbsFn x ω`. -/
theorem abs_apply_le_maxAbsFn (x : ι → Lp ℝ p μ) (i : ι) (ω : Ω) :
    |(x i : Ω → ℝ) ω| ≤ maxAbsFn x ω := by
  have h : ‖(x i : Ω → ℝ) ω‖₊ ≤ Finset.univ.sup (fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊) :=
    Finset.le_sup (f := fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊) (Finset.mem_univ i)
  rw [← Real.norm_eq_abs]
  exact (coe_nnNorm ((x i : Ω → ℝ) ω)).symm.trans_le (NNReal.coe_le_coe.mpr h)

omit [Fintype ι] in
private lemma aestronglyMeasurable_finsetSup (x : ι → Lp ℝ p μ) (s : Finset ι) :
    AEStronglyMeasurable (fun ω ↦ ((s.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert i s _ ih =>
    have hcoe : ∀ u v : ℝ≥0, ((u ⊔ v : ℝ≥0) : ℝ) = (u : ℝ) ⊔ (v : ℝ) := fun u v ↦ by
      rcases le_total u v with h | h <;> simp [h]
    have hfun : (fun ω ↦ (((insert i s).sup fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)) =
        (fun ω ↦ ‖(x i : Ω → ℝ) ω‖) ⊔
          (fun ω ↦ ((s.sup fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)) := by
      ext ω; simp [Finset.sup_insert, hcoe]
    rw [hfun]
    exact (Lp.aestronglyMeasurable (x i)).norm.sup ih

/-- `maxAbsFn x` lies in `MemLp _ p μ` for every `p : ℝ≥0∞`. -/
theorem memLp_maxAbsFn (x : ι → Lp ℝ p μ) : MemLp (maxAbsFn x) p μ := by
  have hmeas : AEStronglyMeasurable (maxAbsFn x) μ :=
    aestronglyMeasurable_finsetSup x Finset.univ
  have hsum : MemLp (fun ω ↦ ∑ i : ι, ‖(x i : Ω → ℝ) ω‖) p μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (x i)).norm
  refine hsum.of_le hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (maxAbsFn_nonneg x ω),
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
  have hsup : Finset.univ.sup (fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊) ≤
      ∑ i : ι, ‖(x i : Ω → ℝ) ω‖₊ :=
    Finset.sup_le fun i _ ↦
      Finset.single_le_sum (f := fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊) (fun _ _ ↦ bot_le)
        (Finset.mem_univ i)
  simpa [maxAbsFn, coe_nnNorm] using NNReal.coe_le_coe.mpr hsup

/-- The `eLpNorm` of `maxAbsFn x` is finite (`≠ ⊤`), guarding `ENNReal.toReal`. -/
theorem eLpNorm_maxAbsFn_ne_top (x : ι → Lp ℝ p μ) : eLpNorm (maxAbsFn x) p μ ≠ ⊤ :=
  (memLp_maxAbsFn x).eLpNorm_ne_top

/-- Incompressibility parameter `I(x) := ‖max_i |x i|‖_{L_p(μ)}`. -/
noncomputable def incompressibility (x : ι → Lp ℝ p μ) : ℝ :=
  (eLpNorm (maxAbsFn x) p μ).toReal

theorem incompressibility_def (x : ι → Lp ℝ p μ) :
    incompressibility x = (eLpNorm (maxAbsFn x) p μ).toReal := by rfl

/-- `incompressibility x` is nonnegative. -/
theorem incompressibility_nonneg (x : ι → Lp ℝ p μ) : 0 ≤ incompressibility x :=
  ENNReal.toReal_nonneg

/-- `incompressibility x` equals the `Lp` norm of `(memLp_maxAbsFn x).toLp (maxAbsFn x)`. -/
theorem incompressibility_eq_norm_toLp (x : ι → Lp ℝ p μ) :
    incompressibility x = ‖(memLp_maxAbsFn x).toLp (maxAbsFn x)‖ := by
  rw [incompressibility_def, Lp.norm_toLp (maxAbsFn x) (memLp_maxAbsFn x)]

/-- Every member `x i` has `Lp` norm bounded above by `incompressibility x`. -/
theorem norm_le_incompressibility (x : ι → Lp ℝ p μ) (i : ι) :
    ‖x i‖ ≤ incompressibility x := by
  rw [Lp.norm_def, incompressibility_def]
  refine ENNReal.toReal_mono (eLpNorm_maxAbsFn_ne_top x) ?_
  exact eLpNorm_mono_real (Lp.aestronglyMeasurable (x i)) fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_maxAbsFn x i ω

/-- A finite family `x : ι → Lp ℝ p μ` is `K`-incompressible if `incompressibility x ≤ K`. -/
def IsIncompressible (K : ℝ) (x : ι → Lp ℝ p μ) : Prop :=
  incompressibility x ≤ K

theorem isIncompressible_def (K : ℝ) (x : ι → Lp ℝ p μ) :
    IsIncompressible K x = (incompressibility x ≤ K) := by rfl

@[simp, grind =]
theorem isIncompressible_iff (K : ℝ) (x : ι → Lp ℝ p μ) :
    IsIncompressible K x ↔ incompressibility x ≤ K := Iff.rfl

/-- Every `K`-incompressible family satisfies `0 ≤ K`. -/
theorem IsIncompressible.nonneg {K : ℝ} {x : ι → Lp ℝ p μ} (hx : IsIncompressible K x) :
    0 ≤ K :=
  (incompressibility_nonneg x).trans hx

end Incompressibility

section UniformFinMeasure

/-- Normalized counting measure `μ_N := (N : ℝ≥0∞)⁻¹ • Measure.count` on `Fin N`. -/
noncomputable def uniformFinMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformFinMeasure_def (N : ℕ) :
    uniformFinMeasure N = (N : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `uniformFinMeasure N` is a finite measure on `Fin N` for every `N : ℕ`. -/
instance instIsFiniteMeasureUniformFinMeasure (N : ℕ) :
    IsFiniteMeasure (uniformFinMeasure N) where
  measure_univ_lt_top := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [uniformFinMeasure_def]
    · have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
      rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      push_cast; rw [ENNReal.inv_mul_cancel hN0 hNt]; exact ENNReal.one_lt_top

/-- `uniformFinMeasure N` is a probability measure on `Fin N` whenever `[NeZero N]`. -/
instance instIsProbabilityMeasureUniformFinMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformFinMeasure N) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    push_cast; exact ENNReal.inv_mul_cancel hN0 hNt

/-- Every `a : Fin N → ℝ` belongs to `MemLp a p (uniformFinMeasure N)` for all `p : ℝ≥0∞`. -/
theorem memLp_uniformFinMeasure (N : ℕ) (p : ℝ≥0∞) (a : Fin N → ℝ) :
    MemLp a p (uniformFinMeasure N) :=
  MemLp.of_discrete

/-- Exact `eLpNorm` formula on `uniformFinMeasure N` for `p ≠ 0` and `p ≠ ⊤`. -/
theorem eLpNorm_uniformFinMeasure_eq (N : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (a : Fin N → ℝ) :
    eLpNorm a p (uniformFinMeasure N) =
      (((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ‖a i‖ₑ ^ p.toReal) ^ (1 / p.toReal)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [uniformFinMeasure_def, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hpt,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt Measurable.of_discrete.aestronglyMeasurable,
    lintegral_count, tsum_fintype, smul_eq_mul]
  simp only [one_div, ENNReal.toReal_inv]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le)]

/-- Exact `Lp` norm formula on `uniformFinMeasure N` for `p ≠ 0` and `p ≠ ⊤`. -/
theorem norm_toLp_uniformFinMeasure_eq (N : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (a : Fin N → ℝ) :
    ‖(memLp_uniformFinMeasure N p a).toLp a‖ =
      (((∑ i : Fin N, |a i| ^ p.toReal) / N) ^ (1 / p.toReal)) := by
  rw [Lp.norm_toLp a (memLp_uniformFinMeasure N p a), eLpNorm_uniformFinMeasure_eq N hp0 hpt a,
    ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by finiteness]
  congr 1; rw [div_eq_inv_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Exact `L_∞` norm formula on `uniformFinMeasure N`. -/
theorem norm_toLp_uniformFinMeasure_top_eq (N : ℕ) (a : Fin N → ℝ) :
    ‖(memLp_uniformFinMeasure N ⊤ a).toLp a‖ = ⨆ i : Fin N, |a i| := by
  have hN0 : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  rw [Lp.norm_toLp a (memLp_uniformFinMeasure N ⊤ a), uniformFinMeasure_def,
    eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_ennreal_smul_measure hN0, eLpNormEssSup_count]
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.toReal_iSup (fun i ↦ by finiteness)]
  congr 1; ext i; exact ENNReal.toReal_ofReal (abs_nonneg _)

/-- Monotonicity of `L_p^N` norms: for `p ≤ q` in `ℝ≥0∞`, `‖toLp p a‖ ≤ ‖toLp q a‖`. -/
theorem norm_lp_uniformFinMeasure_le_of_le {N : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (a : Fin N → ℝ) :
    ‖(memLp_uniformFinMeasure N p a).toLp a‖ ≤ ‖(memLp_uniformFinMeasure N q a).toLp a‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : uniformFinMeasure 0 = 0 := by ext s; simp [Set.eq_empty_of_isEmpty s]
    simp only [Lp.norm_toLp, h0, eLpNorm_measure_zero, ENNReal.toReal_zero, le_refl]
  · have hNeZ : NeZero N := ⟨hN⟩
    rw [Lp.norm_toLp a (memLp_uniformFinMeasure N p a),
      Lp.norm_toLp a (memLp_uniformFinMeasure N q a)]
    exact ENNReal.toReal_mono (memLp_uniformFinMeasure N q a).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Unit-ball nesting `B_{L_q^N} ⊆ B_{L_p^N}` for all `p ≤ q` in `ℝ≥0∞`. -/
theorem unitBall_uniformFinMeasure_subset {N : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) :
    {a : Fin N → ℝ | ‖(memLp_uniformFinMeasure N q a).toLp a‖ ≤ 1} ⊆
      {a : Fin N → ℝ | ‖(memLp_uniformFinMeasure N p a).toLp a‖ ≤ 1} :=
  fun a ha ↦ (norm_lp_uniformFinMeasure_le_of_le hpq a).trans ha

/-- Unit-ball nesting `B_{L_q^N} ⊆ B_{L_p^N}` via `Metric.closedBall 0 1` for `1 ≤ p ≤ q ≤ ∞`. -/
theorem closedBall_uniformFinMeasure_subset {N : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) :
    {a : Fin N → ℝ | (memLp_uniformFinMeasure N q a).toLp a ∈ Metric.closedBall 0 1} ⊆
      {a : Fin N → ℝ | (memLp_uniformFinMeasure N p a).toLp a ∈ Metric.closedBall 0 1} := by
  intro a ha
  rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff] at ha ⊢
  exact (norm_lp_uniformFinMeasure_le_of_le hpq a).trans ha

end UniformFinMeasure

section Witnesses

/-- Sequence space `ℓ_p = lp (fun _ : ℕ ↦ ℝ) p` is not finite-dimensional over `ℝ`. -/
theorem lp_not_finiteDimensional (p : ℝ≥0∞) : ¬ Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single p n (1 : ℝ)) := by
    refine linearIndependent_iff.mpr fun l hl ↦ Finsupp.ext fun i ↦ ?_
    have hev := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) p ↦ (f : ℕ → ℝ) i) hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hev
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, lp.coeFn_zero,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_apply] at hev
    simpa using hev
  intro hFin
  exact Module.Finite.not_linearIndependent_of_infinite (fun n : ℕ ↦ lp.single p n (1 : ℝ)) hli

/-- Non-degenerate intended-domain witness on `uniformFinMeasure 4`:
`uniformFinMeasure 4` is a probability measure; the two Rademacher vectors `![1, 1, -1, -1]` and
`![1, -1, 1, -1]` in `Lp ℝ 2 (μ_4)` are distinct with `0 < incompressibility x`; and
`B_{L_2^4} ⊊ B_{L_1^4}` as witnessed by `![3, 0, 0, 0]`. -/
theorem uniformFinMeasure_four_witness :
    IsProbabilityMeasure (uniformFinMeasure 4) ∧
    (let x : Fin 2 → Lp ℝ 2 (uniformFinMeasure 4) :=
      ![(memLp_uniformFinMeasure 4 2 ![1, 1, -1, -1]).toLp ![1, 1, -1, -1],
        (memLp_uniformFinMeasure 4 2 ![1, -1, 1, -1]).toLp ![1, -1, 1, -1]];
      x 0 ≠ x 1 ∧ 0 < incompressibility x) ∧
    ({a : Fin 4 → ℝ | (memLp_uniformFinMeasure 4 2 a).toLp a ∈ Metric.closedBall 0 1} ⊆
      {a : Fin 4 → ℝ | (memLp_uniformFinMeasure 4 1 a).toLp a ∈ Metric.closedBall 0 1}) ∧
    (∃ a : Fin 4 → ℝ,
      (memLp_uniformFinMeasure 4 1 a).toLp a ∈ Metric.closedBall 0 1 ∧
      (memLp_uniformFinMeasure 4 2 a).toLp a ∉ Metric.closedBall 0 1) := by
  refine ⟨inferInstance, ?_, closedBall_uniformFinMeasure_subset (by norm_num), ?_⟩
  · dsimp only
    let x₀ := (memLp_uniformFinMeasure 4 2 ![1, 1, -1, -1]).toLp ![1, 1, -1, -1]
    let x₁ := (memLp_uniformFinMeasure 4 2 ![1, -1, 1, -1]).toLp ![1, -1, 1, -1]
    let x : Fin 2 → Lp ℝ 2 (uniformFinMeasure 4) := ![x₀, x₁]
    have hne : x 0 ≠ x 1 := by
      intro heq
      have hsub0 : ‖x₀ - x₁‖ = 0 := by change ‖x 0 - x 1‖ = 0; rw [heq, sub_self, norm_zero]
      have hsub_eq : x₀ - x₁ =
          (memLp_uniformFinMeasure 4 2 _).toLp (![1, 1, -1, -1] - ![1, -1, 1, -1]) :=
        ((memLp_uniformFinMeasure 4 2 _).toLp_sub (memLp_uniformFinMeasure 4 2 _)).symm
      rw [hsub_eq, norm_toLp_uniformFinMeasure_eq 4 two_ne_zero ENNReal.coe_ne_top] at hsub0
      norm_num [Fin.sum_univ_four] at hsub0
    have hnorm0 : ‖x 0‖ = 1 := by
      change ‖x₀‖ = 1
      rw [norm_toLp_uniformFinMeasure_eq 4 two_ne_zero ENNReal.coe_ne_top]
      norm_num [Fin.sum_univ_four]
    exact ⟨hne, lt_of_lt_of_le zero_lt_one (calc
      (1 : ℝ) = ‖x 0‖ := hnorm0.symm
      _ ≤ incompressibility x := norm_le_incompressibility x 0)⟩
  · refine ⟨![3, 0, 0, 0], ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_toLp_uniformFinMeasure_eq 4 one_ne_zero ENNReal.coe_ne_top]
      norm_num [Fin.sum_univ_four]
    · rw [mem_closedBall_zero_iff, norm_toLp_uniformFinMeasure_eq 4 two_ne_zero ENNReal.coe_ne_top]
      norm_num [Fin.sum_univ_four]

end Witnesses

end Papers.arxiv_2109_06602
