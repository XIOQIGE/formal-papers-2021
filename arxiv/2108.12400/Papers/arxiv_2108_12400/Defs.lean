module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Francisco J.
   Carmona Fuertes, "On the concept of non-ultrametric non-Archimedean analysis",
   arXiv:2108.12400 (v1), https://arxiv.org/abs/2108.12400. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Foundations of Non-Ultrametric Non-Archimedean Normed Spaces

This module formalizes the introductory definitions, motivating examples, and foundational results
from Section 1 (together with the shared isometry conventions at the opening of Section 2) of
Javier Cabello Sánchez and Francisco J. Carmona Fuertes, *On the concept of non-ultrametric
non-Archimedean analysis* (`arXiv:2108.12400v1`).

Over a valued field `K`, non-Archimedean boundedness of `ℕ`-multiples `n ↦ |n α|` forces the field
valuation itself to be ultrametric (`|λ + μ| ≤ max {|λ|, |μ|}`). On vector spaces `X` over a
non-Archimedean field `K`, however, norms satisfying the classical subadditive triangle inequality
`‖x + y‖ ≤ ‖x‖ + ‖y‖` need not be ultrametric: while `(K^n, ‖·‖_∞)` and weighted `ℓ^∞` sums
`⊕_∞ (K, α_i |·|)` remain ultrametric whenever `K` is ultrametric, the `ℓ^1` space
`(ℚ_[p]^2, ‖·‖_1)` is genuinely non-ultrametric over the ultrametric field `ℚ_[p]`.

## Main declarations

* `Papers.arxiv_2108_12400.mem_range_norm_padic_iff_mem_range_zpow`,
  `Papers.arxiv_2108_12400.norm_div_notMem_range_padic_iff`,
  `Papers.arxiv_2108_12400.norm_smul_add_smul_eq_max_of_div_notMem_range`,
  `Papers.arxiv_2108_12400.norm_smul_add_smul_padic_eq_max_of_div_notMem_zpow`,
  `Papers.arxiv_2108_12400.padic_plane_ultrametric_norm_eq_max`: determination of any ultrametric
  norm on a two-vector span or `ℚ_[p]^2` when the ratio of basis vector norms avoids the field's
  nonzero value group `p^ℤ`.
* `Papers.arxiv_2108_12400.weightedSupNorm`,
  `Papers.arxiv_2108_12400.WeightedSupSpace`,
  `Papers.arxiv_2108_12400.WeightedSupSpace.equivFun`,
  `Papers.arxiv_2108_12400.one_div_sqrt_two_notMem_range_padic_zpow`,
  `Papers.arxiv_2108_12400.padic_plane_weightedSup_sqrt_two_eq_max`: weighted supremum norm
  `⊕_∞ (K, α_i |·|)` for positive weights `α`, its norm and ultrametric properties, its normed
  space structure and coordinate equivalence API, and a concrete `ℚ_[p]^2` instantiation with
  weights `(1, √2)`.
* `Papers.arxiv_2108_12400.IsNonArchimedeanValuedField`,
  `Papers.arxiv_2108_12400.isNonArchimedeanValuedField_iff_isUltrametricDist`,
  `Papers.arxiv_2108_12400.ostrowski_rat`,
  `Papers.arxiv_2108_12400.isNonarchimedean_of_bddAbove_rat_via_ostrowski`: valued field,
  non-Archimedean valued field, and ultrametric valued field predicates, equivalence of
  non-Archimedean and ultrametric field valuations, and Ostrowski's theorem on `ℚ` together with its
  ultrametricity consequence.
* `Papers.arxiv_2108_12400.SpaceLInfty`, `Papers.arxiv_2108_12400.SpaceL1`,
  `Papers.arxiv_2108_12400.PlaneL1`, `Papers.arxiv_2108_12400.planeL1EquivFin2`,
  `Papers.arxiv_2108_12400.isUltrametricDist_piLp_infty_iff`,
  `Papers.arxiv_2108_12400.exists_norm_add_gt_max_spaceLInfty_rat`,
  `Papers.arxiv_2108_12400.exists_norm_add_gt_max_spaceLInfty_real`: canonical `PiLp` and
  `WithLp` carriers for `(K^n, ‖·‖_∞)`, `(K^n, ‖·‖_1)`, and `(K^2, ‖·‖_1)` with explicit linear
  isometric equivalence `WithLp 1 (K × K) ≃ₗᵢ[K] PiLp 1 (fun _ : Fin 2 ↦ K)`, sharp ultrametricity
  characterization of `PiLp ∞` (`n ≥ 1`) with Archimedean counterexamples on `ℚ^n` and `ℝ^n`, and
  concrete proof `not_isUltrametricDist_piLp_one_padic` that `(ℚ_[p]^2, ‖·‖_1)` is not ultrametric.
* `Papers.arxiv_2108_12400.IsAbsoluteWrtBasis`,
  `Papers.arxiv_2108_12400.isAbsoluteWrtBasis_of_norm_eq_sup`,
  `Papers.arxiv_2108_12400.isAbsoluteWrtBasis_piLp_basisFun`,
  `Papers.arxiv_2108_12400.IsOrthogonalMaxBasis`,
  `Papers.arxiv_2108_12400.IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace`,
  `Papers.arxiv_2108_12400.exists_isOrthogonalMaxBasis_of_properSpace`,
  `Papers.arxiv_2108_12400.exists_linearIsometryEquiv_weightedSupSpace_of_properSpace`,
  `Papers.arxiv_2108_12400.exists_isAbsoluteWrtBasis_of_properSpace`,
  `Papers.arxiv_2108_12400.padic_exists_isOrthogonalMaxBasis`,
  `Papers.arxiv_2108_12400.padic_exists_linearIsometryEquiv_weightedSupSpace`,
  `Papers.arxiv_2108_12400.padic_exists_isAbsoluteWrtBasis`: norms absolute with respect to a
  basis, Goldman–Iwahori orthogonal max-bases over proper ultrametric fields and `ℚ_[p]`,
  isometric classification of finite-dimensional ultranormed spaces into `WeightedSupSpace`, and
  unconditional existence of an absolute basis for every ultranorm on a finite-dimensional
  `ℚ_[p]`-vector space.
* `Papers.arxiv_2108_12400.IsCentredIsometry`,
  `Papers.arxiv_2108_12400.norm_map_of_isCentredIsometry`: origin-preserving bijective isometries
  `ϕ : X ≃ᵢ Y` (`ϕ 0 = 0`) and norm preservation.

## Source correspondence

* `NonUltraNonArchi.tex`:
  * Section 1, lines 128–135 (motivating `ℚ_p^2` ultrametric rigidity):
    `mem_range_norm_padic_iff_mem_range_zpow`, `norm_div_notMem_range_padic_iff`,
    `norm_smul_add_smul_eq_max_of_div_notMem_range`,
    `norm_smul_add_smul_padic_eq_max_of_div_notMem_zpow`, `padic_plane_ultrametric_norm_eq_max`,
    `padic_plane_weightedSup_sqrt_two_eq_max`.
  * Section 1, lines 146–166 (equation ``, Goldman–Iwahori orthogonal max-bases, and
    isometric classification into `⊕_∞ (K, α_i |·|)`):
    `weightedSupNorm`, `weightedSupNorm_eq_zero_iff`, `weightedSupNorm_smul`,
    `weightedSupNorm_add_le`, `weightedSupNorm_add_le_max`, `WeightedSupSpace`,
    `WeightedSupSpace.equivFun`, `IsOrthogonalMaxBasis`, `isOrthogonalMaxBasis_iff_sup'`,
    `IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace`,
    `exists_isOrthogonalMaxBasis_of_properSpace`,
    `exists_linearIsometryEquiv_weightedSupSpace_of_properSpace`,
    `padic_exists_isOrthogonalMaxBasis`, `padic_exists_isOrthogonalMaxBasis_fin`,
    `padic_exists_linearIsometryEquiv_weightedSupSpace`,
    `padic_exists_linearIsometryEquiv_weightedSupSpace_fin`.
  * Definition 1.1 (``, lines 170–178): `valuedField_axioms`, `normAbsoluteValue`.
  * Definition 1.2 (``, lines 180–184) & Definition 1.3 (``,
    lines 186–191): `IsNonArchimedeanValuedField`, `isUltrametricDist_iff_norm_add_le_max`,
    `isNonArchimedeanValuedField_iff_isUltrametricDist`,
    `IsUltrametricDist.of_isNonArchimedeanValuedField`.
  * Theorem 1.4 (``, lines 193–200): `ostrowski_rat`,
    `isNonarchimedean_of_bddAbove_rat_via_ostrowski`, `isNonarchimedean_rat_iff_forall_bddAbove`.
  * Definition 1.5 (``, lines 209–218): `normedSpace_axioms`.
  * Example 1.6 (``, ``, lines 228–237): `SpaceLInfty`,
    `norm_piLp_infty_eq_ciSup`, `norm_piLp_infty_eq_sup'`, `piLp_infty_norm_axioms`,
    `isUltrametricDist_piLp_infty`, `norm_add_le_max_piLp_infty`,
    `isUltrametricDist_piLp_infty_iff`, `exists_norm_add_gt_max_spaceLInfty_rat`,
    `exists_norm_add_gt_max_spaceLInfty_real`.
  * Example 1.7 (``, lines 239–243): `SpaceL1`, `PlaneL1`, `planeL1EquivFin2`,
    `norm_piLp_one_eq_sum`, `norm_planeL1_eq_add`, `piLp_one_norm_axioms`, `planeL1_norm_axioms`,
    `not_isUltrametricDist_piLp_one`, `not_isUltrametricDist_piLp_one_padic`,
    `not_isUltrametricDist_planeL1_padic`.
  * Remark 1.8 (``, ``, lines 245–257, underlying Question 1.9
    ``, lines 259–261): `IsAbsoluteWrtBasis`,
    `isAbsoluteWrtBasis_iff_equivFun_symm`, `isAbsoluteWrtBasis_iff_repr`,
    `isAbsoluteWrtBasis_of_norm_eq_sup`, `IsOrthogonalMaxBasis.isAbsoluteWrtBasis`,
    `exists_isAbsoluteWrtBasis_of_properSpace`, `padic_exists_isAbsoluteWrtBasis`,
    `padic_exists_isAbsoluteWrtBasis_fin`, `isAbsoluteWrtBasis_piLp_basisFun`,
    `isAbsoluteWrtBasis_piLp_one_basisFun`, `isAbsoluteWrtBasis_piLp_infty_basisFun`.
  * Section 2 opening notation (`nota`, lines 265–270): `IsCentredIsometry`,
    `IsCentredIsometry.refl`, `IsCentredIsometry.symm`, `IsCentredIsometry.trans`,
    `norm_map_of_isCentredIsometry`.

## Formalization Notes

* Example 1.6 (``, `NonUltraNonArchi.tex`, lines 228–237 of
  `arXiv:2108.12400v1`): `(K, |·|)` is quantified as an arbitrary valued field in the sense of
  Definition 1.1, and lines 234–236 state that `‖·‖_∞` on `K^n` also satisfies the strong triangle
  inequality `‖x + y‖_∞ ≤ max {‖x‖_∞, ‖y‖_∞}`. For `n ≥ 1`, `‖·‖_∞` on `K^n` satisfies the strong
  triangle inequality if and only if the valuation on `K` is itself ultrametric
  (`isUltrametricDist_piLp_infty_iff`, `norm_add_le_max_piLp_infty`). Over an Archimedean valued
  field such as `ℚ` or `ℝ` with its Euclidean absolute value, `x = y = e_1` satisfies
  `max {‖x‖_∞, ‖y‖_∞} = 1 < 2 = ‖x + y‖_∞` (`exists_norm_add_gt_max_spaceLInfty_rat`,
  `exists_norm_add_gt_max_spaceLInfty_real`).
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2108_12400

/-! ### Motivating ultrametric rigidity on two-vector spans and `ℚ_[p]^2` -/

/-- A positive real number lies in the norm image of `ℚ_[p]` if and only if it is an integer power
`(p : ℝ) ^ z` (`z : ℤ`). -/
theorem mem_range_norm_padic_iff_mem_range_zpow (p : ℕ) [Fact p.Prime] {r : ℝ} (hr : 0 < r) :
    r ∈ Set.range (fun c : ℚ_[p] ↦ ‖c‖) ↔ r ∈ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hr
    exact ⟨-c.valuation, (Padic.norm_eq_zpow_neg_valuation hc).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨(p : ℚ_[p]) ^ (-z), ?_⟩
    simp

/-- For two nonzero vectors `e₁, e₂` in a normed group, the norm ratio `‖e₁‖ / ‖e₂‖` avoids the
norm range of `ℚ_[p]` if and only if it avoids `p^ℤ`. -/
theorem norm_div_notMem_range_padic_iff (p : ℕ) [Fact p.Prime] {X : Type*} [NormedAddCommGroup X]
    {e₁ e₂ : X} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) :
    ‖e₁‖ / ‖e₂‖ ∉ Set.range (fun c : ℚ_[p] ↦ ‖c‖) ↔
      ‖e₁‖ / ‖e₂‖ ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z) := by
  have hpos : 0 < ‖e₁‖ / ‖e₂‖ :=
    div_pos (norm_pos_iff.mpr he₁) (norm_pos_iff.mpr he₂)
  exact not_congr (mem_range_norm_padic_iff_mem_range_zpow p hpos)

/-- In an ultrametric normed vector space `X` over a normed field `K`, if the norm ratio
`‖e₁‖ / ‖e₂‖` does not belong to the scalar norm range `Set.range (fun c : K ↦ ‖c‖)`, then every
linear combination `a • e₁ + b • e₂` has norm `max (‖a‖ * ‖e₁‖) (‖b‖ * ‖e₂‖)`. -/
theorem norm_smul_add_smul_eq_max_of_div_notMem_range {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X] {e₁ e₂ : X}
    (h : ‖e₁‖ / ‖e₂‖ ∉ Set.range (fun c : K ↦ ‖c‖)) (a b : K) :
    ‖a • e₁ + b • e₂‖ = max (‖a‖ * ‖e₁‖) (‖b‖ * ‖e₂‖) := by
  have he₂ : ‖e₂‖ ≠ 0 := fun h0 ↦ h ⟨0, by simp [h0]⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_smul, zero_add, norm_zero, zero_mul, norm_smul]
    exact (max_eq_right (by positivity)).symm
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_smul, add_zero, norm_zero, zero_mul, norm_smul]
    exact (max_eq_left (by positivity)).symm
  have hne : ‖a • e₁‖ ≠ ‖b • e₂‖ := by
    intro heq
    rw [norm_smul, norm_smul] at heq
    have ha_norm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    refine h ⟨b / a, ?_⟩
    dsimp only
    rw [norm_div, div_eq_div_iff ha_norm he₂]
    linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_smul, norm_smul]

/-- Over `ℚ_[p]`, if `e₁, e₂ ≠ 0` lie in an ultrametric normed space `X` and
`‖e₁‖ / ‖e₂‖ ∉ p^ℤ`, then `‖a • e₁ + b • e₂‖ = max (‖a‖ * ‖e₁‖) (‖b‖ * ‖e₂‖)` for all
`a, b ∈ ℚ_[p]`. -/
theorem norm_smul_add_smul_padic_eq_max_of_div_notMem_zpow (p : ℕ) [Fact p.Prime] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X] {e₁ e₂ : X}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (h : ‖e₁‖ / ‖e₂‖ ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z)) (a b : ℚ_[p]) :
    ‖a • e₁ + b • e₂‖ = max (‖a‖ * ‖e₁‖) (‖b‖ * ‖e₂‖) :=
  norm_smul_add_smul_eq_max_of_div_notMem_range
    ((norm_div_notMem_range_padic_iff p he₁ he₂).mpr h) a b

/-- Concrete specialization to `ℚ_[p] × ℚ_[p]`: for any ultrametric `ℚ_[p]`-normed space `X`
linearly identified with `ℚ_[p] × ℚ_[p]` via `e : (ℚ_[p] × ℚ_[p]) ≃ₗ[ℚ_[p]] X`, if
`‖e (1, 0)‖ / ‖e (0, 1)‖ ∉ p^ℤ`, then `‖e (a, b)‖ = max (‖a‖ * ‖e (1, 0)‖) (‖b‖ * ‖e (0, 1)‖)`
for every `(a, b) ∈ ℚ_[p] × ℚ_[p]`. -/
theorem padic_plane_ultrametric_norm_eq_max (p : ℕ) [Fact p.Prime] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    (e : (ℚ_[p] × ℚ_[p]) ≃ₗ[ℚ_[p]] X)
    (h : ‖e (1, 0)‖ / ‖e (0, 1)‖ ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z)) (a b : ℚ_[p]) :
    ‖e (a, b)‖ = max (‖a‖ * ‖e (1, 0)‖) (‖b‖ * ‖e (0, 1)‖) := by
  have he₁ : e (1, 0) ≠ 0 := by simp
  have he₂ : e (0, 1) ≠ 0 := by simp
  have hdecomp : (a, b) = a • ((1, 0) : ℚ_[p] × ℚ_[p]) + b • ((0, 1) : ℚ_[p] × ℚ_[p]) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul]
  exact norm_smul_add_smul_padic_eq_max_of_div_notMem_zpow p he₁ he₂ h a b

/-! ### Weighted supremum model `⊕_∞ (K, α_i |·|)` -/

/-- The weighted supremum norm `max_i (α_i |x_i|)` on `ι → K` for positive real weights `α`,
defined via `Finset.sup` in `ℝ≥0` so that the empty index type cleanly evaluates to `0`. -/
noncomputable def weightedSupNorm {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) : ℝ :=
  ((Finset.univ.sup (fun i : ι ↦
    (⟨α i * ‖x i‖, mul_nonneg (hα i).le (norm_nonneg (x i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Unfolding lemma for `weightedSupNorm`. -/
theorem weightedSupNorm_def {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) :
    weightedSupNorm α hα x =
      ((Finset.univ.sup (fun i : ι ↦
        (⟨α i * ‖x i‖, mul_nonneg (hα i).le (norm_nonneg (x i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
  rfl

/-- Nonnegativity of `weightedSupNorm`. -/
theorem weightedSupNorm_nonneg {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) :
    0 ≤ weightedSupNorm α hα x := by
  rw [weightedSupNorm_def]
  exact NNReal.coe_nonneg _

/-- On a nonempty finite index type, `weightedSupNorm α hα x` coincides with
`Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α i * ‖x i‖)`. -/
theorem weightedSupNorm_eq_sup' {K ι : Type*} [NormedField K] [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) :
    weightedSupNorm α hα x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ α i * ‖x i‖) := by
  let f : ι → ℝ≥0 := fun i ↦ ⟨α i * ‖x i‖, mul_nonneg (hα i).le (norm_nonneg (x i))⟩
  change ((Finset.univ.sup f : ℝ≥0) : ℝ) =
    Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (f i : ℝ))
  rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty _ fun _ _ ↦ rfl

/-- Each weighted coordinate `α i * ‖x i‖` is bounded above by `weightedSupNorm α hα x`. -/
theorem le_weightedSupNorm {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) (i : ι) :
    α i * ‖x i‖ ≤ weightedSupNorm α hα x := by
  let f : ι → ℝ≥0 := fun j ↦ ⟨α j * ‖x j‖, mul_nonneg (hα j).le (norm_nonneg (x j))⟩
  change (f i : ℝ) ≤ ((Finset.univ.sup f : ℝ≥0) : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))

/-- Least-upper-bound characterization of `weightedSupNorm α hα x ≤ C` for `0 ≤ C`. -/
theorem weightedSupNorm_le_iff {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) {C : ℝ} (hC : 0 ≤ C) :
    weightedSupNorm α hα x ≤ C ↔ ∀ i : ι, α i * ‖x i‖ ≤ C := by
  lift C to ℝ≥0 using hC
  let f : ι → ℝ≥0 := fun i ↦ ⟨α i * ‖x i‖, mul_nonneg (hα i).le (norm_nonneg (x i))⟩
  change ((Finset.univ.sup f : ℝ≥0) : ℝ) ≤ (C : ℝ) ↔ ∀ i : ι, (f i : ℝ) ≤ (C : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp [← NNReal.coe_le_coe]

/-- `weightedSupNorm` vanishes at `0`. -/
@[simp, grind =]
theorem weightedSupNorm_zero {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) :
    weightedSupNorm α hα (0 : ι → K) = 0 := by
  apply le_antisymm
  · rw [weightedSupNorm_le_iff α hα 0 le_rfl]
    intro i
    simp
  · exact weightedSupNorm_nonneg α hα 0

/-- Positive definiteness of `weightedSupNorm`: `weightedSupNorm α hα x = 0` if and only if
`x = 0`. -/
@[simp, grind =]
theorem weightedSupNorm_eq_zero_iff {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) :
    weightedSupNorm α hα x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  have hi : α i * ‖x i‖ ≤ 0 := (le_weightedSupNorm α hα x i).trans_eq h
  have h0 : α i * ‖x i‖ = 0 :=
    le_antisymm hi (mul_nonneg (hα i).le (norm_nonneg (x i)))
  rcases mul_eq_zero.mp h0 with hα0 | hx0
  · exact False.elim ((hα i).ne' hα0)
  · exact norm_eq_zero.mp hx0

/-- Absolute homogeneity of `weightedSupNorm` under scalar multiplication. -/
@[simp, grind =]
theorem weightedSupNorm_smul {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (c : K) (x : ι → K) :
    weightedSupNorm α hα (c • x) = ‖c‖ * weightedSupNorm α hα x := by
  apply le_antisymm
  · rw [weightedSupNorm_le_iff α hα _ (mul_nonneg (norm_nonneg c) (weightedSupNorm_nonneg α hα x))]
    intro i
    calc
      α i * ‖(c • x) i‖ = ‖c‖ * (α i * ‖x i‖) := by
        simp [Pi.smul_apply, norm_mul, mul_left_comm]
      _ ≤ ‖c‖ * weightedSupNorm α hα x :=
        mul_le_mul_of_nonneg_left (le_weightedSupNorm α hα x i) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos,
        weightedSupNorm_le_iff α hα x (div_nonneg (weightedSupNorm_nonneg α hα _) hc_pos.le)]
      intro i
      rw [le_div_iff₀' hc_pos]
      calc
        ‖c‖ * (α i * ‖x i‖) = α i * ‖(c • x) i‖ := by
          simp [Pi.smul_apply, norm_mul, mul_left_comm]
        _ ≤ weightedSupNorm α hα (c • x) := le_weightedSupNorm α hα (c • x) i

/-- Symmetry of `weightedSupNorm` under negation. -/
@[simp, grind =]
theorem weightedSupNorm_neg {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : ι → K) :
    weightedSupNorm α hα (-x) = weightedSupNorm α hα x := by
  apply le_antisymm
  · rw [weightedSupNorm_le_iff α hα _ (weightedSupNorm_nonneg α hα x)]
    intro i
    simpa using le_weightedSupNorm α hα x i
  · rw [weightedSupNorm_le_iff α hα _ (weightedSupNorm_nonneg α hα (-x))]
    intro i
    simpa using le_weightedSupNorm α hα (-x) i

/-- Subadditivity (triangle inequality) of `weightedSupNorm`. -/
theorem weightedSupNorm_add_le {K ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x y : ι → K) :
    weightedSupNorm α hα (x + y) ≤ weightedSupNorm α hα x + weightedSupNorm α hα y := by
  rw [weightedSupNorm_le_iff α hα _
    (add_nonneg (weightedSupNorm_nonneg α hα x) (weightedSupNorm_nonneg α hα y))]
  intro i
  calc
    α i * ‖(x + y) i‖ ≤ α i * (‖x i‖ + ‖y i‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le (x i) (y i)) (hα i).le
    _ = α i * ‖x i‖ + α i * ‖y i‖ := mul_add _ _ _
    _ ≤ weightedSupNorm α hα x + weightedSupNorm α hα y :=
      add_le_add (le_weightedSupNorm α hα x i) (le_weightedSupNorm α hα y i)

/-- Ultrametric inequality for `weightedSupNorm` when the base field `K` is ultrametric. -/
theorem weightedSupNorm_add_le_max {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x y : ι → K) :
    weightedSupNorm α hα (x + y) ≤ max (weightedSupNorm α hα x) (weightedSupNorm α hα y) := by
  rw [weightedSupNorm_le_iff α hα _
    (le_max_of_le_left (weightedSupNorm_nonneg α hα x))]
  intro i
  calc
    α i * ‖(x + y) i‖ ≤ α i * max ‖x i‖ ‖y i‖ :=
      mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max (x i) (y i)) (hα i).le
    _ = max (α i * ‖x i‖) (α i * ‖y i‖) := mul_max_of_nonneg _ _ (hα i).le
    _ ≤ max (weightedSupNorm α hα x) (weightedSupNorm α hα y) :=
      max_le_max (le_weightedSupNorm α hα x i) (le_weightedSupNorm α hα y i)

/-- Evaluation of `weightedSupNorm` on a single coordinate vector `Pi.single i c`. -/
@[simp, grind =]
theorem weightedSupNorm_single {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (hα : ∀ i, 0 < α i) (i : ι) (c : K) :
    weightedSupNorm α hα (Pi.single i c) = α i * ‖c‖ := by
  apply le_antisymm
  · rw [weightedSupNorm_le_iff α hα _ (mul_nonneg (hα i).le (norm_nonneg c))]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, mul_nonneg (hα i).le (norm_nonneg c)]
  · simpa using le_weightedSupNorm α hα (Pi.single i c) i

/-- The finite-dimensional `K`-vector space `⊕_∞ (K, α_i |·|)` carrying `weightedSupNorm α hα` as
its canonical `NormedAddCommGroup` and `NormedSpace K` structure. -/
structure WeightedSupSpace (K : Type*) {ι : Type*} [NormedField K] [Fintype ι]
    (α : ι → ℝ) (_hα : ∀ i, 0 < α i) where
  /-- Coordinate vector in `ι → K`. -/
  ofWeight : ι → K

namespace WeightedSupSpace

section NormedSpace

variable {K ι : Type*} [NormedField K] [Fintype ι] {α : ι → ℝ} {hα : ∀ i, 0 < α i}

/-- Extensionality for `WeightedSupSpace K α hα` via coordinates. -/
@[ext]
theorem ext {x y : WeightedSupSpace K α hα} (h : ∀ i, x.ofWeight i = y.ofWeight i) : x = y := by
  cases x
  cases y
  simp only [mk.injEq]
  exact funext h

/-- Coordinatewise zero element of `WeightedSupSpace K α hα`. -/
instance instZero : Zero (WeightedSupSpace K α hα) := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `WeightedSupSpace K α hα`. -/
instance instAdd : Add (WeightedSupSpace K α hα) := ⟨fun x y ↦ ⟨x.ofWeight + y.ofWeight⟩⟩

/-- Coordinatewise negation on `WeightedSupSpace K α hα`. -/
instance instNeg : Neg (WeightedSupSpace K α hα) := ⟨fun x ↦ ⟨-x.ofWeight⟩⟩

/-- Coordinatewise subtraction on `WeightedSupSpace K α hα`. -/
instance instSub : Sub (WeightedSupSpace K α hα) := ⟨fun x y ↦ ⟨x.ofWeight - y.ofWeight⟩⟩

/-- Coordinatewise `K`-scalar multiplication on `WeightedSupSpace K α hα`. -/
instance instSMul : SMul K (WeightedSupSpace K α hα) := ⟨fun c x ↦ ⟨c • x.ofWeight⟩⟩

/-- Coordinatewise `ℕ`-scalar multiplication on `WeightedSupSpace K α hα`. -/
instance instNSmul : SMul ℕ (WeightedSupSpace K α hα) := ⟨fun n x ↦ ⟨n • x.ofWeight⟩⟩

/-- Coordinatewise `ℤ`-scalar multiplication on `WeightedSupSpace K α hα`. -/
instance instZSmul : SMul ℤ (WeightedSupSpace K α hα) := ⟨fun z x ↦ ⟨z • x.ofWeight⟩⟩

/-- Coordinate projection of `0` in `WeightedSupSpace K α hα`. -/
@[simp, grind =] theorem ofWeight_zero : (0 : WeightedSupSpace K α hα).ofWeight = 0 := by rfl

/-- Coordinate projection of `x + y` in `WeightedSupSpace K α hα`. -/
@[simp, grind =] theorem ofWeight_add (x y : WeightedSupSpace K α hα) :
    (x + y).ofWeight = x.ofWeight + y.ofWeight := by rfl

/-- Coordinate projection of `-x` in `WeightedSupSpace K α hα`. -/
@[simp, grind =] theorem ofWeight_neg (x : WeightedSupSpace K α hα) :
    (-x).ofWeight = -x.ofWeight := by rfl

/-- Coordinate projection of `x - y` in `WeightedSupSpace K α hα`. -/
@[simp, grind =] theorem ofWeight_sub (x y : WeightedSupSpace K α hα) :
    (x - y).ofWeight = x.ofWeight - y.ofWeight := by rfl

/-- Coordinate projection of `c • x` in `WeightedSupSpace K α hα`. -/
@[simp, grind =] theorem ofWeight_smul (c : K) (x : WeightedSupSpace K α hα) :
    (c • x).ofWeight = c • x.ofWeight := by rfl

/-- Weighted supremum norm instance on `WeightedSupSpace K α hα`. -/
noncomputable instance instNorm : Norm (WeightedSupSpace K α hα) where
  norm x := weightedSupNorm α hα x.ofWeight

/-- Unfolding lemma for the norm on `WeightedSupSpace K α hα`. -/
@[simp, grind =]
theorem norm_def (x : WeightedSupSpace K α hα) : ‖x‖ = weightedSupNorm α hα x.ofWeight := by
  rfl

/-- Normed additive commutative group structure on `WeightedSupSpace K α hα` induced by
`weightedSupNorm α hα`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSupSpace K α hα) where
  add_assoc x y z := ext fun i ↦ add_assoc (x.ofWeight i) (y.ofWeight i) (z.ofWeight i)
  zero_add x := ext fun i ↦ zero_add (x.ofWeight i)
  add_zero x := ext fun i ↦ add_zero (x.ofWeight i)
  nsmul := (· • ·)
  nsmul_zero x := ext fun i ↦ zero_smul ℕ (x.ofWeight i)
  nsmul_succ n x := ext fun i ↦ succ_nsmul (x.ofWeight i) n
  zsmul := (· • ·)
  zsmul_zero' x := ext fun i ↦ zero_smul ℤ (x.ofWeight i)
  zsmul_succ' n x := ext fun i ↦ SubNegMonoid.zsmul_succ' n (x.ofWeight i)
  zsmul_neg' n x := ext fun i ↦ SubNegMonoid.zsmul_neg' n (x.ofWeight i)
  neg_add_cancel x := ext fun i ↦ neg_add_cancel (x.ofWeight i)
  add_comm x y := ext fun i ↦ add_comm (x.ofWeight i) (y.ofWeight i)
  sub_eq_add_neg x y := ext fun i ↦ sub_eq_add_neg (x.ofWeight i) (y.ofWeight i)
  dist x y := weightedSupNorm α hα (-x.ofWeight + y.ofWeight)
  dist_self x := by simp
  dist_comm x y := by
    rw [← weightedSupNorm_neg, show -(-x.ofWeight + y.ofWeight) = -y.ofWeight + x.ofWeight by abel]
  dist_triangle x y z := by
    rw [show -x.ofWeight + z.ofWeight =
      (-x.ofWeight + y.ofWeight) + (-y.ofWeight + z.ofWeight) by abel]
    exact weightedSupNorm_add_le α hα _ _
  eq_of_dist_eq_zero {x y} h := by
    change weightedSupNorm α hα (-x.ofWeight + y.ofWeight) = 0 at h
    rw [weightedSupNorm_eq_zero_iff, neg_add_eq_zero] at h
    exact ext (congrFun h)
  dist_eq _ _ := rfl

/-- `K`-normed vector space structure on `WeightedSupSpace K α hα`. -/
noncomputable instance instNormedSpace : NormedSpace K (WeightedSupSpace K α hα) where
  one_smul x := ext fun i ↦ one_smul K (x.ofWeight i)
  mul_smul c d x := ext fun i ↦ mul_smul c d (x.ofWeight i)
  smul_zero c := ext fun i ↦ smul_zero c
  smul_add c x y := ext fun i ↦ smul_add c (x.ofWeight i) (y.ofWeight i)
  add_smul c d x := ext fun i ↦ add_smul c d (x.ofWeight i)
  zero_smul x := ext fun i ↦ zero_smul K (x.ofWeight i)
  norm_smul_le c x := by
    rw [norm_def, norm_def, ofWeight_smul]
    exact (weightedSupNorm_smul α hα c x.ofWeight).le

/-- Ultrametric distance instance on `WeightedSupSpace K α hα` over an ultrametric field `K`. -/
instance instIsUltrametricDist [IsUltrametricDist K] :
    IsUltrametricDist (WeightedSupSpace K α hα) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ by
    rw [norm_def, norm_def, norm_def, ofWeight_add]
    exact weightedSupNorm_add_le_max α hα x.ofWeight y.ofWeight

variable (K) in
/-- Canonical `K`-linear equivalence between `WeightedSupSpace K α hα` and `ι → K`. -/
def equivFun (α : ι → ℝ) (hα : ∀ i, 0 < α i) :
    WeightedSupSpace K α hα ≃ₗ[K] (ι → K) where
  toFun := ofWeight
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by rfl

variable (K) in
/-- Forward evaluation of `WeightedSupSpace.equivFun`. -/
@[simp, grind =]
theorem equivFun_apply (α : ι → ℝ) (hα : ∀ i, 0 < α i) (x : WeightedSupSpace K α hα) :
    equivFun K α hα x = x.ofWeight := by
  rfl

variable (K) in
/-- Inverse evaluation of `(WeightedSupSpace.equivFun K α hα).symm`. -/
@[simp, grind =]
theorem equivFun_symm_apply (α : ι → ℝ) (hα : ∀ i, 0 < α i) (v : ι → K) :
    (equivFun K α hα).symm v = ⟨v⟩ := by
  rfl

variable (K) in
/-- Coordinate projection of `(WeightedSupSpace.equivFun K α hα).symm v`. -/
theorem ofWeight_equivFun_symm (α : ι → ℝ) (hα : ∀ i, 0 < α i) (v : ι → K) :
    ((equivFun K α hα).symm v).ofWeight = v := by
  rfl

end NormedSpace

end WeightedSupSpace

/-- For every prime `p`, `1 / √2` does not lie in the `p`-adic value group `p^ℤ`. -/
theorem one_div_sqrt_two_notMem_range_padic_zpow (p : ℕ) [hp : Fact p.Prime] :
    1 / √2 ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z) := by
  rintro ⟨z, hz⟩
  have hsq : ((p : ℝ) ^ z) ^ (2 : ℤ) = (1 / √2) ^ (2 : ℤ) := congrArg (· ^ (2 : ℤ)) hz
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_ge2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  rw [← zpow_mul, zpow_two, one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two] at hsq
  have hinv : (p : ℝ) ^ (-(z * 2)) = 2 := by
    rw [zpow_neg, hsq, inv_inv]
  set m : ℤ := -(z * 2)
  have hm_even : m % 2 = 0 := by omega
  rcases le_or_gt m 0 with hm0 | hm0
  · have hle1 : (p : ℝ) ^ m ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) hm0
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hge4 : (4 : ℝ) ≤ (p : ℝ) ^ m := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        _ ≤ (p : ℝ) ^ (2 : ℤ) := by
          simpa using pow_le_pow_left₀ zero_le_two hp_ge2 2
        _ ≤ (p : ℝ) ^ m := zpow_le_zpow_right₀ (by linarith) hm2
    linarith

/-- Non-vacuous benchmark on `ℚ_[p] × ℚ_[p]` for every prime `p`: equipping `ℚ_[p]^2` with
`WeightedSupSpace ℚ_[p] ![1, √2]`, the basis norm ratio `1 / √2` avoids `p^ℤ`, instantiating all
hypotheses of `padic_plane_ultrametric_norm_eq_max`. -/
theorem padic_plane_weightedSup_sqrt_two_eq_max (p : ℕ) [Fact p.Prime] :
    ∃ (hα : ∀ i : Fin 2, 0 < (![1, √2] : Fin 2 → ℝ) i)
      (e : (ℚ_[p] × ℚ_[p]) ≃ₗ[ℚ_[p]] WeightedSupSpace ℚ_[p] ![1, √2] hα),
      ‖e (1, 0)‖ / ‖e (0, 1)‖ ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z) ∧
      ∀ a b : ℚ_[p], ‖e (a, b)‖ = max ‖a‖ (√2 * ‖b‖) := by
  have hα : ∀ i : Fin 2, 0 < (![1, √2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simp [Real.sqrt_pos]
  let e : (ℚ_[p] × ℚ_[p]) ≃ₗ[ℚ_[p]] WeightedSupSpace ℚ_[p] ![1, √2] hα :=
    (LinearEquiv.finTwoArrow ℚ_[p] ℚ_[p]).symm.trans
      (WeightedSupSpace.equivFun ℚ_[p] ![1, √2] hα).symm
  have he1 : ‖e (1, 0)‖ = 1 := by
    have hsingle : (e (1, 0)).ofWeight = Pi.single 0 (1 : ℚ_[p]) := by
      ext i
      fin_cases i <;> simp [e]
    rw [WeightedSupSpace.norm_def, hsingle, weightedSupNorm_single]
    simp
  have he2 : ‖e (0, 1)‖ = √2 := by
    have hsingle : (e (0, 1)).ofWeight = Pi.single 1 (1 : ℚ_[p]) := by
      ext i
      fin_cases i <;> simp [e]
    rw [WeightedSupSpace.norm_def, hsingle, weightedSupNorm_single]
    simp
  have hnotMem : ‖e (1, 0)‖ / ‖e (0, 1)‖ ∉ Set.range (fun z : ℤ ↦ (p : ℝ) ^ z) := by
    rw [he1, he2]
    exact one_div_sqrt_two_notMem_range_padic_zpow p
  refine ⟨hα, e, hnotMem, fun a b ↦ ?_⟩
  rw [padic_plane_ultrametric_norm_eq_max p e hnotMem a b, he1, he2, mul_one, mul_comm ‖b‖ √2]

/-! ### Valued fields, non-Archimedean valued fields, and ultrametric valued fields -/

/-- A `NormedField K` satisfies the three defining axioms of a valued field: definite vanishing,
exact multiplicativity, and subadditivity. -/
theorem valuedField_axioms (K : Type*) [NormedField K] :
    (∀ x : K, ‖x‖ = 0 ↔ x = 0) ∧
      (∀ x y : K, ‖x * y‖ = ‖x‖ * ‖y‖) ∧
      (∀ x y : K, ‖x + y‖ ≤ ‖x‖ + ‖y‖) :=
  ⟨fun _ ↦ norm_eq_zero, norm_mul, norm_add_le⟩

/-- The norm of a `NormedField K` bundled as an `AbsoluteValue K ℝ`. -/
def normAbsoluteValue (K : Type*) [NormedField K] : AbsoluteValue K ℝ where
  toFun x := ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

/-- Pointwise evaluation of `normAbsoluteValue`. -/
@[simp, grind =]
theorem normAbsoluteValue_apply {K : Type*} [NormedField K] (x : K) :
    normAbsoluteValue K x = ‖x‖ := by
  rfl

/-- A valued field `K` is *non-Archimedean* if for every `α : K`, the sequence `n ↦ ‖(n : K) * α‖`
(`n : ℕ`) is bounded above in `ℝ`. -/
def IsNonArchimedeanValuedField (K : Type*) [NormedField K] : Prop :=
  ∀ α : K, BddAbove (Set.range fun n : ℕ ↦ ‖(n : K) * α‖)

/-- Unfolding lemma for `IsNonArchimedeanValuedField`. -/
theorem isNonArchimedeanValuedField_def (K : Type*) [NormedField K] :
    IsNonArchimedeanValuedField K ↔
      ∀ α : K, BddAbove (Set.range fun n : ℕ ↦ ‖(n : K) * α‖) := by
  rfl

/-- Characterization of `IsNonArchimedeanValuedField` via boundedness of `n ↦ ‖(n : K) * α‖`. -/
@[simp, grind =]
theorem isNonArchimedeanValuedField_iff (K : Type*) [NormedField K] :
    IsNonArchimedeanValuedField K ↔
      ∀ α : K, BddAbove (Set.range fun n : ℕ ↦ ‖(n : K) * α‖) := by
  rfl

/-- Formulation of `IsNonArchimedeanValuedField` using natural-number scalar multiples `n • α`. -/
theorem isNonArchimedeanValuedField_iff_bddAbove_nsmul (K : Type*) [NormedField K] :
    IsNonArchimedeanValuedField K ↔
      ∀ α : K, BddAbove (Set.range fun n : ℕ ↦ ‖n • α‖) := by
  simp [nsmul_eq_mul]

/-- Characterization of an ultrametric valued field by the strong triangle inequality
`‖x + y‖ ≤ max ‖x‖ ‖y‖` for all `x, y : K`. -/
theorem isUltrametricDist_iff_norm_add_le_max (K : Type*) [NormedField K] :
    IsUltrametricDist K ↔ ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm

/-- Equivalence of non-Archimedean valued fields and ultrametric valued fields: `n ↦ ‖(n : K) * α‖`
is bounded above for all `α : K` if and only if `K` satisfies `IsUltrametricDist K`. -/
theorem isNonArchimedeanValuedField_iff_isUltrametricDist (K : Type*) [NormedField K] :
    IsNonArchimedeanValuedField K ↔ IsUltrametricDist K := by
  refine ⟨fun h ↦ ?_, fun h α ↦ ?_⟩
  · rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
    obtain ⟨C, hC⟩ := h 1
    have hnat : ∀ m : ℕ, ‖(m : K)‖ ≤ C := fun m ↦ by
      simpa using hC ⟨m, rfl⟩
    intro n
    by_contra! hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hn
    have hpow : ‖(n : K)‖ ^ k ≤ C := by
      calc
        ‖(n : K)‖ ^ k = ‖((n ^ k : ℕ) : K)‖ := by rw [Nat.cast_pow, norm_pow]
        _ ≤ C := hnat (n ^ k)
    exact hk.not_ge hpow
  · refine ⟨‖α‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg α) (IsUltrametricDist.norm_natCast_le_one K n)

/-- Every non-Archimedean valued field is ultrametric. -/
theorem IsUltrametricDist.of_isNonArchimedeanValuedField {K : Type*} [NormedField K]
    (h : IsNonArchimedeanValuedField K) : IsUltrametricDist K :=
  (isNonArchimedeanValuedField_iff_isUltrametricDist K).mp h

/-! ### Ostrowski's theorem on `ℚ` and ultrametricity of non-Archimedean valuations -/

/-- **Ostrowski's theorem**: every nontrivial real-valued absolute value on `ℚ` is equivalent
either to the standard Euclidean absolute value `Rat.AbsoluteValue.real` or to the `p`-adic
absolute value `Rat.AbsoluteValue.padic p` for a unique prime `p`. -/
theorem ostrowski_rat (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    f ≈ Rat.AbsoluteValue.real ∨ ∃! p : ℕ, ∃ (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p :=
  Rat.AbsoluteValue.equiv_real_or_padic f hf

/-- Deduction on `ℚ` via Ostrowski's theorem: if `n ↦ f ((n : ℚ) * α)` is bounded above for every
`α : ℚ`, then `f` cannot be equivalent to `Rat.AbsoluteValue.real`, hence is either trivial or
equivalent to `Rat.AbsoluteValue.padic p`, and in both cases satisfies the ultrametric inequality
`IsNonarchimedean f`. -/
theorem isNonarchimedean_of_bddAbove_rat_via_ostrowski (f : AbsoluteValue ℚ ℝ)
    (hbdd : ∀ α : ℚ, BddAbove (Set.range fun n : ℕ ↦ f ((n : ℚ) * α))) :
    IsNonarchimedean f := by
  by_cases hf : f.IsNontrivial
  · rcases ostrowski_rat f hf with hreal | ⟨p, ⟨hp, hpadic⟩, _⟩
    · exfalso
      obtain ⟨c, hc, hpow⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hreal
      obtain ⟨C, hC⟩ := hbdd 1
      have hfn : ∀ n : ℕ, f n ≤ max C 0 := fun n ↦ by
        have hn1 : f ((n : ℚ) * 1) ≤ C := hC ⟨n, rfl⟩
        rw [mul_one] at hn1
        exact hn1.trans (le_max_left C 0)
      set M : ℝ := max C 0 ^ c
      obtain ⟨n, hn⟩ := exists_nat_gt M
      have hle : (n : ℝ) ≤ M := by
        have happ := congrArg (· (n : ℚ)) hpow
        dsimp only at happ
        simp only [Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs, Rat.cast_natCast] at happ
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at happ
        rw [← happ]
        exact Real.rpow_le_rpow (f.nonneg n) (hfn n) hc.le
      exact hn.not_ge hle
    · obtain ⟨c, hc, hpow⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hpadic
      intro x y
      have hxy : (f (x + y)) ^ c ≤ (max (f x) (f y)) ^ c := by
        have hx := congrArg (· x) hpow
        have hy := congrArg (· y) hpow
        have hsum := congrArg (· (x + y)) hpow
        dsimp at hx hy hsum
        rw [Real.rpow_max (f.nonneg x) (f.nonneg y) hc.le, hx, hy, hsum]
        simpa only [Rat.AbsoluteValue.padic_eq_padicNorm, ← Rat.cast_max] using
          Rat.cast_le.mpr (padicNorm.nonarchimedean (p := p) (q := x) (r := y))
      exact (Real.rpow_le_rpow_iff (f.nonneg (x + y))
        (le_max_of_le_left (f.nonneg x)) hc).mp hxy
  · rw [AbsoluteValue.not_isNontrivial_iff] at hf
    intro x y
    rcases eq_or_ne (x + y) 0 with h0 | h0
    · rw [h0, f.map_zero]
      exact le_max_of_le_left (f.nonneg x)
    · rw [hf (x + y) h0]
      rcases eq_or_ne x 0 with rfl | hx
      · rw [zero_add] at h0
        exact le_max_of_le_right (hf y h0).ge
      · exact le_max_of_le_left (hf x hx).ge

/-- Exact equivalence on `ℚ` between boundedness of `n ↦ f ((n : ℚ) * α)` for all `α : ℚ` and
`IsNonarchimedean f`. -/
theorem isNonarchimedean_rat_iff_forall_bddAbove (f : AbsoluteValue ℚ ℝ) :
    (∀ α : ℚ, BddAbove (Set.range fun n : ℕ ↦ f ((n : ℚ) * α))) ↔ IsNonarchimedean f := by
  refine ⟨isNonarchimedean_of_bddAbove_rat_via_ostrowski f, fun hf α ↦ ⟨f α, ?_⟩⟩
  have hnat : ∀ n : ℕ, f n ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      exact (hf n 1).trans (max_le ih f.map_one.le)
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [f.map_mul]
  exact mul_le_of_le_one_left (f.nonneg α) (hnat n)

/-! ### Normed linear spaces over valued fields, `ℓ^∞` spaces, and non-ultrametric `ℓ^1` spaces -/

/-- A normed space `X` over a normed field `K` satisfies the three norm axioms: definite
vanishing, scalar homogeneity `‖c • x‖ = ‖c‖ * ‖x‖`, and subadditivity `‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
theorem normedSpace_axioms (K X : Type*) [NormedField K] [NormedAddCommGroup X]
    [NormedSpace K X] :
    (∀ x : X, ‖x‖ = 0 ↔ x = 0) ∧
      (∀ (c : K) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
      (∀ x y : X, ‖x + y‖ ≤ ‖x‖ + ‖y‖) :=
  ⟨fun _ ↦ norm_eq_zero, norm_smul, norm_add_le⟩

/-- Canonical carrier for `(K^n, ‖·‖_∞)` modeled as `PiLp ∞ (fun _ : Fin n ↦ K)`. -/
abbrev SpaceLInfty (n : ℕ) (K : Type*) : Type _ :=
  PiLp ∞ (fun _ : Fin n ↦ K)

/-- Canonical carrier for `(K^n, ‖·‖_1)` modeled as `PiLp 1 (fun _ : Fin n ↦ K)`. -/
abbrev SpaceL1 (n : ℕ) (K : Type*) : Type _ :=
  PiLp 1 (fun _ : Fin n ↦ K)

/-- Canonical product carrier for `(K^2, ‖·‖_1)` modeled as `WithLp 1 (K × K)`. -/
abbrev PlaneL1 (K : Type*) : Type _ :=
  WithLp 1 (K × K)

/-- Explicit `K`-linear isometric equivalence between the product plane `WithLp 1 (K × K)` and the
coordinate space `PiLp 1 (fun _ : Fin 2 ↦ K)`. -/
noncomputable def planeL1EquivFin2 (K : Type*) [NormedField K] :
    WithLp 1 (K × K) ≃ₗᵢ[K] PiLp 1 (fun _ : Fin 2 ↦ K) where
  toFun x := WithLp.toLp 1 ![x.fst, x.snd]
  invFun y := WithLp.toLp 1 (y 0, y 1)
  left_inv x := WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    fin_cases i <;> rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, WithLp.prod_norm_eq_of_L1]
    rfl

/-- First coordinate of `planeL1EquivFin2 K x`. -/
@[simp, grind =]
theorem planeL1EquivFin2_apply_zero {K : Type*} [NormedField K] (x : WithLp 1 (K × K)) :
    planeL1EquivFin2 K x 0 = x.fst := by
  rfl

/-- Second coordinate of `planeL1EquivFin2 K x`. -/
@[simp, grind =]
theorem planeL1EquivFin2_apply_one {K : Type*} [NormedField K] (x : WithLp 1 (K × K)) :
    planeL1EquivFin2 K x 1 = x.snd := by
  rfl

/-- Evaluation of `planeL1EquivFin2 K` on `WithLp.toLp 1 (a, b)`. -/
@[simp, grind =]
theorem planeL1EquivFin2_toLp {K : Type*} [NormedField K] (a b : K) :
    planeL1EquivFin2 K (WithLp.toLp 1 (a, b)) = WithLp.toLp 1 ![a, b] := by
  rfl

/-- Inverse evaluation of `(planeL1EquivFin2 K).symm`. -/
@[simp, grind =]
theorem planeL1EquivFin2_symm_apply {K : Type*} [NormedField K]
    (y : PiLp 1 (fun _ : Fin 2 ↦ K)) :
    (planeL1EquivFin2 K).symm y = WithLp.toLp 1 (y 0, y 1) := by
  rfl

/-- On `PiLp ∞ (fun _ : Fin n ↦ K)`, the norm is the supremum `⨆ i, ‖x i‖`. -/
theorem norm_piLp_infty_eq_ciSup {K : Type*} [NormedField K] {n : ℕ}
    (x : PiLp ∞ (fun _ : Fin n ↦ K)) :
    ‖x‖ = ⨆ i : Fin n, ‖x i‖ :=
  PiLp.norm_eq_ciSup x

/-- For `n ≠ 0`, the supremum norm on `PiLp ∞ (fun _ : Fin n ↦ K)` equals the finite maximum
`Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i‖)`. -/
theorem norm_piLp_infty_eq_sup' {K : Type*} [NormedField K] {n : ℕ} [NeZero n]
    (x : PiLp ∞ (fun _ : Fin n ↦ K)) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖x i‖) := by
  rw [← PiLp.norm_ofLp, Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty _ fun _ _ ↦ rfl

/-- `PiLp ∞ (fun _ : Fin n ↦ K)` satisfies the three norm axioms over any normed field `K`. -/
theorem piLp_infty_norm_axioms (K : Type*) [NormedField K] (n : ℕ) :
    (∀ x : PiLp ∞ (fun _ : Fin n ↦ K), ‖x‖ = 0 ↔ x = 0) ∧
      (∀ (c : K) (x : PiLp ∞ (fun _ : Fin n ↦ K)), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
      (∀ x y : PiLp ∞ (fun _ : Fin n ↦ K), ‖x + y‖ ≤ ‖x‖ + ‖y‖) :=
  normedSpace_axioms K (PiLp ∞ (fun _ : Fin n ↦ K))

/-- Over an ultrametric normed field `K`, `PiLp ∞ (fun _ : ι ↦ K)` is an ultrametric space. -/
theorem isUltrametricDist_piLp_infty {K ι : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype ι] :
    IsUltrametricDist (PiLp ∞ (fun _ : ι ↦ K)) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_nnNorm_add_le_max_nnNorm fun x y ↦ ?_
  rw [← PiLp.nnNorm_ofLp, ← PiLp.nnNorm_ofLp, ← PiLp.nnNorm_ofLp, WithLp.ofLp_add]
  exact IsUltrametricDist.nnNorm_add_le_max (WithLp.ofLp x) (WithLp.ofLp y)

/-- Strong triangle inequality `‖x + y‖ ≤ max ‖x‖ ‖y‖` on `PiLp ∞ (fun _ : Fin n ↦ K)` when `K`
is an ultrametric normed field. -/
theorem norm_add_le_max_piLp_infty {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (x y : PiLp ∞ (fun _ : Fin n ↦ K)) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have := isUltrametricDist_piLp_infty (K := K) (ι := Fin n)
  exact IsUltrametricDist.norm_add_le_max x y

/-- On a nonempty finite index type `ι`, `PiLp ∞ (fun _ : ι ↦ K)` is ultrametric if and only if
the base normed field `K` is ultrametric. -/
theorem isUltrametricDist_piLp_infty_iff {K ι : Type*} [NormedField K] [Fintype ι] [Nonempty ι] :
    IsUltrametricDist (PiLp ∞ (fun _ : ι ↦ K)) ↔ IsUltrametricDist K := by
  refine ⟨fun hU ↦ ?_, fun _ ↦ isUltrametricDist_piLp_infty⟩
  classical
  let i₀ : ι := Classical.arbitrary ι
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  let x : PiLp ∞ (fun _ : ι ↦ K) := PiLp.single ∞ i₀ a
  let y : PiLp ∞ (fun _ : ι ↦ K) := PiLp.single ∞ i₀ b
  have hxy : x + y = PiLp.single ∞ i₀ (a + b) := by
    ext j
    by_cases hj : j = i₀ <;> simp [x, y, hj]
  have hmax := IsUltrametricDist.norm_add_le_max x y
  simpa [hxy, x, y] using hmax

private theorem exists_norm_add_gt_max_spaceLInfty_of_one_lt_norm_two {K : Type*} [NormedField K]
    (h2 : 1 < ‖(2 : K)‖) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : SpaceLInfty n K, max ‖x‖ ‖y‖ < ‖x + y‖ ∧ ¬ IsUltrametricDist (SpaceLInfty n K) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let x : SpaceLInfty n K := PiLp.single ∞ i₀ (1 : K)
  have hx : ‖x‖ = 1 := by simp [x]
  have hxx_eq : x + x = PiLp.single ∞ i₀ (2 : K) := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp [x]
      norm_num
    · simp [x, hj]
  have hlt : max ‖x‖ ‖x‖ < ‖x + x‖ := by
    rw [hx, max_self, hxx_eq]
    simpa using h2
  refine ⟨x, x, hlt, fun hU ↦ ?_⟩
  exact hlt.not_ge (IsUltrametricDist.norm_add_le_max x x)

/-- Over `ℚ` with its Euclidean absolute value, for every `n ≥ 1`, `SpaceLInfty n ℚ` fails the
strong triangle inequality: `x = y = e₀` satisfies `max ‖x‖ ‖y‖ = 1 < 2 = ‖x + y‖`, so
`SpaceLInfty n ℚ` is not ultrametric. -/
theorem exists_norm_add_gt_max_spaceLInfty_rat {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : SpaceLInfty n ℚ, max ‖x‖ ‖y‖ < ‖x + y‖ ∧ ¬ IsUltrametricDist (SpaceLInfty n ℚ) :=
  exists_norm_add_gt_max_spaceLInfty_of_one_lt_norm_two
    (by rw [← Rat.norm_cast_real]; norm_num) hn

/-- Over `ℝ` with its Euclidean absolute value, for every `n ≥ 1`, `SpaceLInfty n ℝ` fails the
strong triangle inequality: `x = y = e₀` satisfies `max ‖x‖ ‖y‖ = 1 < 2 = ‖x + y‖`, so
`SpaceLInfty n ℝ` is not ultrametric. -/
theorem exists_norm_add_gt_max_spaceLInfty_real {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : SpaceLInfty n ℝ, max ‖x‖ ‖y‖ < ‖x + y‖ ∧ ¬ IsUltrametricDist (SpaceLInfty n ℝ) :=
  exists_norm_add_gt_max_spaceLInfty_of_one_lt_norm_two (by norm_num) hn

/-- On `PiLp 1 (fun _ : Fin n ↦ K)`, the norm is the coordinate sum `∑ i, ‖x i‖`. -/
theorem norm_piLp_one_eq_sum {K : Type*} [NormedField K] {n : ℕ}
    (x : PiLp 1 (fun _ : Fin n ↦ K)) :
    ‖x‖ = ∑ i : Fin n, ‖x i‖ :=
  PiLp.norm_eq_of_L1 x

/-- On `WithLp 1 (K × K)`, the norm is `‖x.fst‖ + ‖x.snd‖`. -/
theorem norm_planeL1_eq_add {K : Type*} [NormedField K] (x : WithLp 1 (K × K)) :
    ‖x‖ = ‖x.fst‖ + ‖x.snd‖ :=
  WithLp.prod_norm_eq_of_L1 x

/-- `PiLp 1 (fun _ : Fin n ↦ K)` satisfies the three norm axioms over any normed field `K`. -/
theorem piLp_one_norm_axioms (K : Type*) [NormedField K] (n : ℕ) :
    (∀ x : PiLp 1 (fun _ : Fin n ↦ K), ‖x‖ = 0 ↔ x = 0) ∧
      (∀ (c : K) (x : PiLp 1 (fun _ : Fin n ↦ K)), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
      (∀ x y : PiLp 1 (fun _ : Fin n ↦ K), ‖x + y‖ ≤ ‖x‖ + ‖y‖) :=
  normedSpace_axioms K (PiLp 1 (fun _ : Fin n ↦ K))

/-- `WithLp 1 (K × K)` satisfies the three norm axioms over any normed field `K`. -/
theorem planeL1_norm_axioms (K : Type*) [NormedField K] :
    (∀ x : WithLp 1 (K × K), ‖x‖ = 0 ↔ x = 0) ∧
      (∀ (c : K) (x : WithLp 1 (K × K)), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
      (∀ x y : WithLp 1 (K × K), ‖x + y‖ ≤ ‖x‖ + ‖y‖) :=
  normedSpace_axioms K (WithLp 1 (K × K))

/-- For any normed field `K` and any dimension `n ≥ 2`, `PiLp 1 (fun _ : Fin n ↦ K)` fails the
ultrametric inequality: the first two standard basis vectors `e₀, e₁` have norm `1`, whereas
`‖e₀ + e₁‖ = 2 > max 1 1`. -/
theorem not_isUltrametricDist_piLp_one {K : Type*} [NormedField K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsUltrametricDist (PiLp 1 (fun _ : Fin n ↦ K)) := by
  intro hU
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : PiLp 1 (fun _ : Fin n ↦ K) := PiLp.single 1 i₀ (1 : K)
  let e₁ : PiLp 1 (fun _ : Fin n ↦ K) := PiLp.single 1 i₁ (1 : K)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hsum : ‖e₀ + e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1]
    have hsub : ({i₀, i₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp [e₀, e₁, hne, hne.symm]
      norm_num
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [e₀, e₁, hj.1, hj.2]
  have hmax := IsUltrametricDist.norm_add_le_max e₀ e₁
  rw [hsum, he₀, he₁, max_self] at hmax
  linarith

/-- Non-ultrametricity of `(ℚ_[p]^2, ‖·‖_1)`: even though `ℚ_[p]` is an ultrametric
non-Archimedean field for every prime `p`, `PiLp 1 (fun _ : Fin 2 ↦ ℚ_[p])` is not ultrametric. -/
theorem not_isUltrametricDist_piLp_one_padic (p : ℕ) [Fact p.Prime] :
    ¬ IsUltrametricDist (PiLp 1 (fun _ : Fin 2 ↦ ℚ_[p])) :=
  not_isUltrametricDist_piLp_one (K := ℚ_[p]) le_rfl

/-- Product-plane counterpart of `not_isUltrametricDist_piLp_one_padic`: `WithLp 1 (ℚ_[p] × ℚ_[p])`
is not ultrametric for any prime `p`. -/
theorem not_isUltrametricDist_planeL1_padic (p : ℕ) [Fact p.Prime] :
    ¬ IsUltrametricDist (WithLp 1 (ℚ_[p] × ℚ_[p])) := by
  intro hU
  let e₀ : WithLp 1 (ℚ_[p] × ℚ_[p]) := WithLp.toLp 1 (1, 0)
  let e₁ : WithLp 1 (ℚ_[p] × ℚ_[p]) := WithLp.toLp 1 (0, 1)
  have hmax := IsUltrametricDist.norm_add_le_max e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hsum : ‖e₀ + e₁‖ = 2 := by
    simp [e₀, e₁, WithLp.prod_norm_eq_of_L1]
    norm_num
  rw [hsum, he₀, he₁, max_self] at hmax
  linarith

/-! ### Norms absolute with respect to a basis -/

/-- A seminorm on `X` is *absolute with respect to a finite basis* `b : Module.Basis ι K X` if
vectors whose `b`-coordinates have equal scalar norms at every index have equal norm in `X`. -/
def IsAbsoluteWrtBasis {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X] [Module K X]
    [Fintype ι] (b : Module.Basis ι K X) : Prop :=
  ∀ α β : ι → K, (∀ i, ‖α i‖ = ‖β i‖) → ‖∑ i, α i • b i‖ = ‖∑ i, β i • b i‖

/-- Unfolding lemma for `IsAbsoluteWrtBasis`. -/
theorem isAbsoluteWrtBasis_def {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsAbsoluteWrtBasis b ↔
      ∀ α β : ι → K, (∀ i, ‖α i‖ = ‖β i‖) → ‖∑ i, α i • b i‖ = ‖∑ i, β i • b i‖ := by
  rfl

/-- Simp characterization of `IsAbsoluteWrtBasis`. -/
@[simp, grind =]
theorem isAbsoluteWrtBasis_iff {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsAbsoluteWrtBasis b ↔
      ∀ α β : ι → K, (∀ i, ‖α i‖ = ‖β i‖) → ‖∑ i, α i • b i‖ = ‖∑ i, β i • b i‖ := by
  rfl

/-- Formulation of `IsAbsoluteWrtBasis b` via the inverse coordinate map `b.equivFun.symm`. -/
theorem isAbsoluteWrtBasis_iff_equivFun_symm {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsAbsoluteWrtBasis b ↔
      ∀ α β : ι → K, (∀ i, ‖α i‖ = ‖β i‖) → ‖b.equivFun.symm α‖ = ‖b.equivFun.symm β‖ := by
  simp_rw [isAbsoluteWrtBasis_def, Module.Basis.equivFun_symm_apply]

/-- Formulation of `IsAbsoluteWrtBasis b` via coordinate representations `b.repr x` and
`b.repr y`. -/
theorem isAbsoluteWrtBasis_iff_repr {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsAbsoluteWrtBasis b ↔
      ∀ x y : X, (∀ i, ‖b.repr x i‖ = ‖b.repr y i‖) → ‖x‖ = ‖y‖ := by
  rw [isAbsoluteWrtBasis_iff_equivFun_symm]
  refine ⟨fun h x y hxy ↦ ?_, fun h α β hαβ ↦ h _ _ fun i ↦ ?_⟩
  · simpa [Module.Basis.equivFun_apply] using h (b.repr x) (b.repr y) hxy
  · have hα : b.repr (b.equivFun.symm α) i = α i :=
      congrFun (b.equivFun.apply_symm_apply α) i
    have hβ : b.repr (b.equivFun.symm β) i = β i :=
      congrFun (b.equivFun.apply_symm_apply β) i
    rw [hα, hβ, hαβ i]

/-- Coordinate-representation elimination rule for `IsAbsoluteWrtBasis`. -/
theorem IsAbsoluteWrtBasis.norm_eq_of_norm_repr_eq {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsAbsoluteWrtBasis b) {x y : X} (hxy : ∀ i, ‖b.repr x i‖ = ‖b.repr y i‖) :
    ‖x‖ = ‖y‖ :=
  (isAbsoluteWrtBasis_iff_repr b).mp hb x y hxy

/-- Every basis `b : Module.Basis ι K X` satisfying the orthogonal maximum identity
`‖∑ i, c i • b i‖ = sup_i (‖c i‖ * ‖b i‖)` renders the norm on `X` absolute with respect to `b`. -/
theorem isAbsoluteWrtBasis_of_norm_eq_sup {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] (b : Module.Basis ι K X)
    (hmax : ∀ c : ι → K, ‖∑ i, c i • b i‖ =
      ((Finset.univ.sup (fun i : ι ↦
        (⟨‖c i‖ * ‖b i‖, mul_nonneg (norm_nonneg (c i)) (norm_nonneg (b i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ)) :
    IsAbsoluteWrtBasis b := by
  intro α β hαβ
  rw [hmax α, hmax β]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  ext
  simp [hαβ i]

/-- For every `p : ℝ≥0∞` with `1 ≤ p`, the norm on `PiLp p (fun _ : ι ↦ K)` is absolute with
respect to its standard coordinate basis `PiLp.basisFun p K ι`. -/
theorem isAbsoluteWrtBasis_piLp_basisFun {K ι : Type*} [NormedField K] [Fintype ι] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    IsAbsoluteWrtBasis (PiLp.basisFun p K ι) := by
  rw [isAbsoluteWrtBasis_iff_equivFun_symm]
  intro α β hαβ
  rw [PiLp.basisFun_equivFun, WithLp.coe_symm_linearEquiv]
  rcases p.dichotomy with rfl | hp
  · simp only [PiLp.norm_eq_ciSup, hαβ]
  · simp only [PiLp.norm_eq_sum (zero_lt_one.trans_le hp), hαβ]

/-- The `ℓ^1` norm on `PiLp 1 (fun _ : ι ↦ K)` is absolute with respect to the standard basis
`PiLp.basisFun 1 K ι`. -/
theorem isAbsoluteWrtBasis_piLp_one_basisFun {K ι : Type*} [NormedField K] [Fintype ι] :
    IsAbsoluteWrtBasis (PiLp.basisFun 1 K ι) :=
  isAbsoluteWrtBasis_piLp_basisFun 1

/-- The `ℓ^∞` norm on `PiLp ∞ (fun _ : ι ↦ K)` is absolute with respect to the standard basis
`PiLp.basisFun ∞ K ι`. -/
theorem isAbsoluteWrtBasis_piLp_infty_basisFun {K ι : Type*} [NormedField K] [Fintype ι] :
    IsAbsoluteWrtBasis (PiLp.basisFun ∞ K ι) :=
  isAbsoluteWrtBasis_piLp_basisFun ∞

/-! ### Orthogonal max-bases and classification of finite-dimensional ultranormed spaces -/

/-- A finite basis `b : Module.Basis ι K X` is an *orthogonal max-basis* if every linear combination
`∑ i, c i • b i` has norm equal to `sup_i (‖c i‖ * ‖b i‖)`. -/
def IsOrthogonalMaxBasis {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X] [Module K X]
    [Fintype ι] (b : Module.Basis ι K X) : Prop :=
  ∀ c : ι → K, ‖∑ i, c i • b i‖ =
    ((Finset.univ.sup (fun i : ι ↦
      (⟨‖c i‖ * ‖b i‖, mul_nonneg (norm_nonneg (c i)) (norm_nonneg (b i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Unfolding lemma for `IsOrthogonalMaxBasis`. -/
theorem isOrthogonalMaxBasis_def {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsOrthogonalMaxBasis b ↔
      ∀ c : ι → K, ‖∑ i, c i • b i‖ =
        ((Finset.univ.sup (fun i : ι ↦
          (⟨‖c i‖ * ‖b i‖,
            mul_nonneg (norm_nonneg (c i)) (norm_nonneg (b i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
  rfl

/-- Simp characterization of `IsOrthogonalMaxBasis`. -/
@[simp, grind =]
theorem isOrthogonalMaxBasis_iff {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] (b : Module.Basis ι K X) :
    IsOrthogonalMaxBasis b ↔
      ∀ c : ι → K, ‖∑ i, c i • b i‖ =
        ((Finset.univ.sup (fun i : ι ↦
          (⟨‖c i‖ * ‖b i‖,
            mul_nonneg (norm_nonneg (c i)) (norm_nonneg (b i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
  rfl

/-- On a nonempty finite index type, `IsOrthogonalMaxBasis b` is equivalent to the finite maximum
identity `‖∑ i, c i • b i‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖c i‖ * ‖b i‖)`. -/
theorem isOrthogonalMaxBasis_iff_sup' {K X ι : Type*} [NormedField K] [SeminormedAddCommGroup X]
    [Module K X] [Fintype ι] [Nonempty ι] (b : Module.Basis ι K X) :
    IsOrthogonalMaxBasis b ↔
      ∀ c : ι → K,
        ‖∑ i, c i • b i‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖c i‖ * ‖b i‖) := by
  refine forall_congr' fun c ↦ ?_
  let f : ι → ℝ≥0 := fun i ↦ ⟨‖c i‖ * ‖b i‖, mul_nonneg (norm_nonneg (c i)) (norm_nonneg (b i))⟩
  have hsup : ((Finset.univ.sup f : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (f i : ℝ)) := by
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
    exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty _ fun _ _ ↦ rfl
  change ‖∑ i, c i • b i‖ = ((Finset.univ.sup f : ℝ≥0) : ℝ) ↔
    ‖∑ i, c i • b i‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (f i : ℝ))
  rw [hsup]

/-- Every orthogonal max-basis renders the seminorm on `X` absolute with respect to that basis. -/
theorem IsOrthogonalMaxBasis.isAbsoluteWrtBasis {K X ι : Type*} [NormedField K]
    [SeminormedAddCommGroup X] [Module K X] [Fintype ι] {b : Module.Basis ι K X}
    (hb : IsOrthogonalMaxBasis b) :
    IsAbsoluteWrtBasis b :=
  isAbsoluteWrtBasis_of_norm_eq_sup b hb

/-- Every basis vector of a normed space over a normed field has strictly positive norm. -/
theorem pos_norm_basis {K X ι : Type*} [NormedField K] [NormedAddCommGroup X] [NormedSpace K X]
    (b : Module.Basis ι K X) (i : ι) :
    0 < ‖b i‖ :=
  norm_pos_iff.mpr (b.ne_zero i)

/-- An orthogonal max-basis `b : Module.Basis ι K X` induces an explicit `K`-linear isometric
equivalence between `X` and `WeightedSupSpace K (fun i ↦ ‖b i‖) (pos_norm_basis b)`. -/
noncomputable def IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace {K X ι : Type*}
    [NormedField K] [NormedAddCommGroup X] [NormedSpace K X] [Fintype ι]
    {b : Module.Basis ι K X} (hb : IsOrthogonalMaxBasis b) :
    X ≃ₗᵢ[K] WeightedSupSpace K (fun i ↦ ‖b i‖) (pos_norm_basis b) :=
  { b.equivFun.trans (WeightedSupSpace.equivFun K (fun i ↦ ‖b i‖) (pos_norm_basis b)).symm with
    norm_map' x := by
      change weightedSupNorm (fun i ↦ ‖b i‖) (pos_norm_basis b) (b.equivFun x) = ‖x‖
      have hx : x = ∑ i, b.equivFun x i • b i := (b.sum_equivFun x).symm
      conv_rhs => rw [hx]
      rw [hb (b.equivFun x), weightedSupNorm_def]
      congr 1
      refine Finset.sup_congr rfl fun i _ ↦ ?_
      ext
      exact mul_comm ‖b i‖ ‖b.equivFun x i‖ }

/-- Forward evaluation of `IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace`. -/
@[simp, grind =]
theorem IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace_apply {K X ι : Type*}
    [NormedField K] [NormedAddCommGroup X] [NormedSpace K X] [Fintype ι]
    {b : Module.Basis ι K X} (hb : IsOrthogonalMaxBasis b) (x : X) :
    hb.linearIsometryEquivWeightedSupSpace x = ⟨b.equivFun x⟩ := by
  rfl

/-- Inverse evaluation of `IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace.symm`. -/
@[simp, grind =]
theorem IsOrthogonalMaxBasis.linearIsometryEquivWeightedSupSpace_symm_apply {K X ι : Type*}
    [NormedField K] [NormedAddCommGroup X] [NormedSpace K X] [Fintype ι]
    {b : Module.Basis ι K X} (hb : IsOrthogonalMaxBasis b)
    (y : WeightedSupSpace K (fun i ↦ ‖b i‖) (pos_norm_basis b)) :
    hb.linearIsometryEquivWeightedSupSpace.symm y = ∑ i, y.ofWeight i • b i :=
  b.equivFun_symm_apply y.ofWeight

private theorem exists_orthogonal_sub_of_notMem {K X : Type*} [NontriviallyNormedField K]
    [ProperSpace K] [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    [FiniteDimensional K X] (W : Submodule K X) {x : X} (hx : x ∉ W) :
    ∃ v : X, v ∉ W ∧ ∀ (c : K) (w : X), w ∈ W → ‖c • v + w‖ = max (‖c‖ * ‖v‖) ‖w‖ := by
  have : ProperSpace X := FiniteDimensional.proper K X
  have hW_closed : IsClosed (W : Set X) := W.isClosed_of_finiteDimensional
  have hW_ne : (W : Set X).Nonempty := ⟨0, W.zero_mem⟩
  obtain ⟨w₀, hw₀, hdist⟩ := hW_closed.exists_infDist_eq_dist hW_ne x
  let v : X := x - w₀
  have hv_notMem : v ∉ W := by
    intro hv
    exact hx (by simpa [v] using W.add_mem hv hw₀)
  have hv_le : ∀ w ∈ W, ‖v‖ ≤ ‖v + w‖ := by
    intro w hw
    have hmem : w₀ - w ∈ (W : Set X) := W.sub_mem hw₀ hw
    calc
      ‖v‖ = dist x w₀ := (dist_eq_norm x w₀).symm
      _ = Metric.infDist x (W : Set X) := hdist.symm
      _ ≤ dist x (w₀ - w) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖x - (w₀ - w)‖ := dist_eq_norm x (w₀ - w)
      _ = ‖v + w‖ := by
        congr 1
        dsimp only [v]
        abel
  refine ⟨v, hv_notMem, fun c w hw ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · apply le_antisymm
    · simpa [norm_smul] using IsUltrametricDist.norm_add_le_max (c • v) w
    · have hcv : ‖c‖ * ‖v‖ ≤ ‖c • v + w‖ := by
        calc
          ‖c‖ * ‖v‖ ≤ ‖c‖ * ‖v + c⁻¹ • w‖ :=
            mul_le_mul_of_nonneg_left (hv_le (c⁻¹ • w) (W.smul_mem c⁻¹ hw)) (norm_nonneg c)
          _ = ‖c • (v + c⁻¹ • w)‖ := (norm_smul c _).symm
          _ = ‖c • v + w‖ := by rw [smul_add, smul_inv_smul₀ hc]
      have hw_le : ‖w‖ ≤ ‖c • v + w‖ := by
        calc
          ‖w‖ = ‖(c • v + w) + -(c • v)‖ := by
            congr 1
            abel
          _ ≤ max ‖c • v + w‖ ‖-(c • v)‖ := IsUltrametricDist.norm_add_le_max _ _
          _ = max ‖c • v + w‖ (‖c‖ * ‖v‖) := by rw [norm_neg, norm_smul]
          _ = ‖c • v + w‖ := max_eq_left hcv
      exact max_le hcv hw_le

/-- Over any proper nontrivially normed field `K`, every `n`-dimensional ultrametric normed space
`X` admits an orthogonal max-basis `b : Module.Basis (Fin n) K X`. -/
theorem exists_isOrthogonalMaxBasis_of_finrank_eq {K : Type*} [NontriviallyNormedField K]
    [ProperSpace K] {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    [IsUltrametricDist X] [FiniteDimensional K X] (hn : Module.finrank K X = n) :
    ∃ b : Module.Basis (Fin n) K X, IsOrthogonalMaxBasis b := by
  induction n generalizing X with
  | zero =>
    refine ⟨Module.finBasisOfFinrankEq K X hn, fun c ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    rfl
  | succ n ih =>
    let e₀ : Module.Basis (Fin (n + 1)) K X := Module.finBasisOfFinrankEq K X hn
    let b₀ : Fin n → X := fun j ↦ e₀ j.castSucc
    let W : Submodule K X := Submodule.span K (Set.range b₀)
    have hb₀_li : LinearIndependent K b₀ :=
      e₀.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective n)
    let bW₀ : Module.Basis (Fin n) K W := Module.Basis.span hb₀_li
    have hfinrank_W : Module.finrank K W = n := by
      rw [Module.finrank_eq_card_basis bW₀, Fintype.card_fin]
    have hx_notMem : e₀ (Fin.last n) ∉ W := by
      have hker : W ≤ LinearMap.ker (e₀.coord (Fin.last n)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change e₀.coord (Fin.last n) (e₀ j.castSucc) = 0
        simp [Fin.castSucc_ne_last]
      intro hmem
      have h0 : e₀.coord (Fin.last n) (e₀ (Fin.last n)) = 0 := hker hmem
      simp at h0
    have : IsUltrametricDist W :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun u₁ u₂ ↦
        IsUltrametricDist.norm_add_le_max (u₁ : X) (u₂ : X)
    obtain ⟨bW, hbW⟩ := ih (X := W) hfinrank_W
    obtain ⟨v, hv_notMem, hv_max⟩ := exists_orthogonal_sub_of_notMem W hx_notMem
    let f : Fin (n + 1) → X := Fin.snoc (fun j : Fin n ↦ (bW j : X)) v
    have hf_pos : ∀ i : Fin (n + 1), 0 < ‖f i‖ := by
      refine Fin.lastCases ?_ ?_
      · simp only [f, Fin.snoc_last, norm_pos_iff]
        rintro rfl
        exact hv_notMem W.zero_mem
      · intro j
        simp only [f, Fin.snoc_castSucc]
        exact pos_norm_basis bW j
    have hf_norm : ∀ c : Fin (n + 1) → K,
        ‖∑ i : Fin (n + 1), c i • f i‖ =
          ((Finset.univ.sup (fun i : Fin (n + 1) ↦
            (⟨‖c i‖ * ‖f i‖,
              mul_nonneg (norm_nonneg (c i)) (norm_nonneg (f i))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
      intro c
      let w : W := ∑ j : Fin n, c j.castSucc • bW j
      have hw_coe : (w : X) = ∑ j : Fin n, c j.castSucc • (bW j : X) := by
        simp [w]
      have hsum : ∑ i : Fin (n + 1), c i • f i = c (Fin.last n) • v + (w : X) := by
        rw [Fin.sum_univ_castSucc, add_comm]
        simp [f, hw_coe]
      have hw_norm : ‖(w : X)‖ =
          ((Finset.univ.sup (fun j : Fin n ↦
            (⟨‖c j.castSucc‖ * ‖(bW j : X)‖,
              mul_nonneg (norm_nonneg (c j.castSucc))
                (norm_nonneg (bW j : X))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) :=
        hbW (fun j ↦ c j.castSucc)
      let g : Fin (n + 1) → ℝ≥0 := fun i ↦
        ⟨‖c i‖ * ‖f i‖, mul_nonneg (norm_nonneg (c i)) (norm_nonneg (f i))⟩
      have hsup : ((Finset.univ.sup g : ℝ≥0) : ℝ) =
          max (‖c (Fin.last n)‖ * ‖v‖)
            ((Finset.univ.sup (fun j : Fin n ↦
              (⟨‖c j.castSucc‖ * ‖(bW j : X)‖,
                mul_nonneg (norm_nonneg (c j.castSucc))
                  (norm_nonneg (bW j : X))⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by
        rw [Fin.univ_castSuccEmb n, Finset.sup_cons, Finset.sup_map, NNReal.coe_max]
        congr 1
        · change ‖c (Fin.last n)‖ * ‖f (Fin.last n)‖ = ‖c (Fin.last n)‖ * ‖v‖
          simp [f]
        · congr 1
          refine Finset.sup_congr rfl fun j _ ↦ ?_
          ext
          change ‖c j.castSucc‖ * ‖f j.castSucc‖ = ‖c j.castSucc‖ * ‖(bW j : X)‖
          simp [f]
      rw [hsum, hv_max (c (Fin.last n)) (w : X) w.2, hw_norm]
      exact hsup.symm
    have hf_li : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : ‖∑ k, c k • f k‖ = 0 := by rw [hc, norm_zero]
      rw [hf_norm c] at h0
      let g : Fin (n + 1) → ℝ≥0 := fun k ↦
        ⟨‖c k‖ * ‖f k‖, mul_nonneg (norm_nonneg (c k)) (norm_nonneg (f k))⟩
      have hle : (g i : ℝ) ≤ ((Finset.univ.sup g : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := g) (Finset.mem_univ i))
      have hi : ‖c i‖ * ‖f i‖ ≤ 0 := hle.trans_eq h0
      have hmul0 : ‖c i‖ * ‖f i‖ = 0 :=
        le_antisymm hi (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (f i)))
      rcases mul_eq_zero.mp hmul0 with hc0 | hf0
      · exact norm_eq_zero.mp hc0
      · exact False.elim ((hf_pos i).ne' hf0)
    let b : Module.Basis (Fin (n + 1)) K X :=
      basisOfLinearIndependentOfCardEqFinrank hf_li (by rw [Fintype.card_fin, hn])
    refine ⟨b, fun c ↦ ?_⟩
    simpa [b] using hf_norm c

/-- **Goldman–Iwahori orthogonal max-basis theorem** over proper ultrametric fields: every
finite-dimensional ultrametric normed vector space `X` over a proper nontrivially normed field `K`
admits a basis `b : Module.Basis (Fin (Module.finrank K X)) K X` satisfying
`IsOrthogonalMaxBasis b`. -/
theorem exists_isOrthogonalMaxBasis_of_properSpace {K X : Type*} [NontriviallyNormedField K]
    [ProperSpace K] [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    [FiniteDimensional K X] :
    ∃ b : Module.Basis (Fin (Module.finrank K X)) K X, IsOrthogonalMaxBasis b :=
  exists_isOrthogonalMaxBasis_of_finrank_eq rfl

/-- Isometric classification of finite-dimensional ultrametric normed spaces over a proper
nontrivially normed field `K`: every such space `X` is `K`-linearly isometrically equivalent to
`WeightedSupSpace K α hα` for positive real weights `α`. -/
theorem exists_linearIsometryEquiv_weightedSupSpace_of_properSpace {K X : Type*}
    [NontriviallyNormedField K] [ProperSpace K] [NormedAddCommGroup X] [NormedSpace K X]
    [IsUltrametricDist X] [FiniteDimensional K X] :
    ∃ (α : Fin (Module.finrank K X) → ℝ) (hα : ∀ i, 0 < α i),
      Nonempty (X ≃ₗᵢ[K] WeightedSupSpace K α hα) := by
  obtain ⟨b, hb⟩ := exists_isOrthogonalMaxBasis_of_properSpace (K := K) (X := X)
  exact ⟨fun i ↦ ‖b i‖, pos_norm_basis b, ⟨hb.linearIsometryEquivWeightedSupSpace⟩⟩

/-- Over a proper nontrivially normed field `K`, every ultrametric norm on a finite-dimensional
`K`-vector space `X` is absolute with respect to some basis of `X`. -/
theorem exists_isAbsoluteWrtBasis_of_properSpace {K X : Type*} [NontriviallyNormedField K]
    [ProperSpace K] [NormedAddCommGroup X] [NormedSpace K X] [IsUltrametricDist X]
    [FiniteDimensional K X] :
    ∃ b : Module.Basis (Fin (Module.finrank K X)) K X, IsAbsoluteWrtBasis b := by
  obtain ⟨b, hb⟩ := exists_isOrthogonalMaxBasis_of_properSpace (K := K) (X := X)
  exact ⟨b, hb.isAbsoluteWrtBasis⟩

/-- Over `ℚ_[p]`, every finite-dimensional ultrametric normed space `X` admits an orthogonal
max-basis `b : Module.Basis (Fin (Module.finrank ℚ_[p] X)) ℚ_[p] X`. -/
theorem padic_exists_isOrthogonalMaxBasis (p : ℕ) [Fact p.Prime] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    [FiniteDimensional ℚ_[p] X] :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] X)) ℚ_[p] X, IsOrthogonalMaxBasis b :=
  exists_isOrthogonalMaxBasis_of_properSpace

/-- Over `ℚ_[p]`, every ultrametric normed space `X` `ℚ_[p]`-linearly equivalent to
`Fin n → ℚ_[p]` admits an orthogonal max-basis `b : Module.Basis (Fin n) ℚ_[p] X`. -/
theorem padic_exists_isOrthogonalMaxBasis_fin (p : ℕ) [Fact p.Prime] {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    (e : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] X) :
    ∃ b : Module.Basis (Fin n) ℚ_[p] X, IsOrthogonalMaxBasis b := by
  have : FiniteDimensional ℚ_[p] X := Module.Finite.equiv e
  have hn : Module.finrank ℚ_[p] X = n := e.symm.finrank_eq.trans (Module.finrank_fin_fun ℚ_[p])
  exact exists_isOrthogonalMaxBasis_of_finrank_eq hn

/-- Every finite-dimensional ultrametric normed space `X` over `ℚ_[p]` is `ℚ_[p]`-linearly
isometrically isomorphic to `WeightedSupSpace ℚ_[p] α hα` for positive real weights `α`. -/
theorem padic_exists_linearIsometryEquiv_weightedSupSpace (p : ℕ) [Fact p.Prime] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    [FiniteDimensional ℚ_[p] X] :
    ∃ (α : Fin (Module.finrank ℚ_[p] X) → ℝ) (hα : ∀ i, 0 < α i),
      Nonempty (X ≃ₗᵢ[ℚ_[p]] WeightedSupSpace ℚ_[p] α hα) :=
  exists_linearIsometryEquiv_weightedSupSpace_of_properSpace

/-- Coordinate-dimension form of `padic_exists_linearIsometryEquiv_weightedSupSpace`: every
ultrametric `ℚ_[p]`-normed space `X` linearly equivalent to `Fin n → ℚ_[p]` is `ℚ_[p]`-linearly
isometrically isomorphic to `WeightedSupSpace ℚ_[p] α hα` for positive real weights
`α : Fin n → ℝ`. -/
theorem padic_exists_linearIsometryEquiv_weightedSupSpace_fin (p : ℕ) [Fact p.Prime] {n : ℕ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    (e : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] X) :
    ∃ (α : Fin n → ℝ) (hα : ∀ i, 0 < α i),
      Nonempty (X ≃ₗᵢ[ℚ_[p]] WeightedSupSpace ℚ_[p] α hα) := by
  obtain ⟨b, hb⟩ := padic_exists_isOrthogonalMaxBasis_fin p e
  exact ⟨fun i ↦ ‖b i‖, pos_norm_basis b, ⟨hb.linearIsometryEquivWeightedSupSpace⟩⟩

/-- Unconditional existence of an absolute basis for every ultranorm on a finite-dimensional
`ℚ_[p]`-vector space `X`. -/
theorem padic_exists_isAbsoluteWrtBasis (p : ℕ) [Fact p.Prime] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    [FiniteDimensional ℚ_[p] X] :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ_[p] X)) ℚ_[p] X, IsAbsoluteWrtBasis b :=
  exists_isAbsoluteWrtBasis_of_properSpace

/-- Unconditional existence of an absolute basis `b : Module.Basis (Fin n) ℚ_[p] X` for every
ultrametric `ℚ_[p]`-normed space `X` linearly equivalent to `Fin n → ℚ_[p]`. -/
theorem padic_exists_isAbsoluteWrtBasis_fin (p : ℕ) [Fact p.Prime] {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [IsUltrametricDist X]
    (e : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] X) :
    ∃ b : Module.Basis (Fin n) ℚ_[p] X, IsAbsoluteWrtBasis b := by
  obtain ⟨b, hb⟩ := padic_exists_isOrthogonalMaxBasis_fin p e
  exact ⟨b, hb.isAbsoluteWrtBasis⟩

/-! ### Bijective isometries and centred isometries -/

/-- A bijective distance-preserving map `ϕ : X ≃ᵢ Y` is a *centred isometry* if `ϕ 0 = 0`. -/
def IsCentredIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Zero X] [Zero Y]
    (ϕ : X ≃ᵢ Y) : Prop :=
  ϕ 0 = 0

/-- Unfolding lemma for `IsCentredIsometry`. -/
theorem isCentredIsometry_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Zero X] [Zero Y] (ϕ : X ≃ᵢ Y) :
    IsCentredIsometry ϕ ↔ ϕ 0 = 0 := by
  rfl

/-- Simp characterization of `IsCentredIsometry`. -/
@[simp, grind =]
theorem isCentredIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Zero X] [Zero Y] (ϕ : X ≃ᵢ Y) :
    IsCentredIsometry ϕ ↔ ϕ 0 = 0 := by
  rfl

/-- Zero preservation of a centred isometry. -/
theorem IsCentredIsometry.map_zero {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Zero X] [Zero Y] {ϕ : X ≃ᵢ Y} (hϕ : IsCentredIsometry ϕ) :
    ϕ 0 = 0 :=
  hϕ

/-- The identity isometric equivalence is a centred isometry. -/
theorem IsCentredIsometry.refl (X : Type*) [PseudoMetricSpace X] [Zero X] :
    IsCentredIsometry (IsometryEquiv.refl X) := by
  rfl

/-- The inverse of a centred isometry is a centred isometry. -/
theorem IsCentredIsometry.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Zero X] [Zero Y] {ϕ : X ≃ᵢ Y} (hϕ : IsCentredIsometry ϕ) :
    IsCentredIsometry ϕ.symm := by
  change ϕ.symm 0 = 0
  rw [← hϕ.map_zero, ϕ.symm_apply_apply]

/-- The composition of two centred isometries is a centred isometry. -/
theorem IsCentredIsometry.trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] [Zero X] [Zero Y] [Zero Z] {ϕ : X ≃ᵢ Y} {ψ : Y ≃ᵢ Z}
    (hϕ : IsCentredIsometry ϕ) (hψ : IsCentredIsometry ψ) :
    IsCentredIsometry (ϕ.trans ψ) := by
  change ψ (ϕ 0) = 0
  rw [hϕ.map_zero, hψ.map_zero]

/-- Every centred isometry between seminormed additive commutative groups preserves norms. -/
theorem norm_map_of_isCentredIsometry {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {ϕ : X ≃ᵢ Y} (hϕ : IsCentredIsometry ϕ) (x : X) :
    ‖ϕ x‖ = ‖x‖ := by
  calc
    ‖ϕ x‖ = dist (ϕ x) 0 := (dist_zero_right (ϕ x)).symm
    _ = dist (ϕ x) (ϕ 0) := by rw [hϕ.map_zero]
    _ = dist x 0 := ϕ.dist_eq x 0
    _ = ‖x‖ := dist_zero_right x

/-- Dot-notation alias for `norm_map_of_isCentredIsometry`. -/
theorem IsCentredIsometry.norm_map {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {ϕ : X ≃ᵢ Y} (hϕ : IsCentredIsometry ϕ) (x : X) :
    ‖ϕ x‖ = ‖x‖ :=
  norm_map_of_isCentredIsometry hϕ x

/-- Every linear isometric equivalence induces a centred isometry. -/
theorem isCentredIsometry_toIsometryEquiv {K X Y : Type*} [Semiring K] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [Module K X] [Module K Y] (e : X ≃ₗᵢ[K] Y) :
    IsCentredIsometry e.toIsometryEquiv :=
  e.map_zero

end Papers.arxiv_2108_12400
