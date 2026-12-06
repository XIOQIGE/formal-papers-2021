module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.MomentBallGeometry
public import Papers.arxiv_2112_09959.SubGaussianFiniteSample

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Constructive Counterexample Witnesses for Errata 1–2 (`arXiv:2112.09959v3`)

Machine-checked counterexamples on canonical carriers witnessing the structural-generation and
matrix square-root errata in Sections 2 and 3 of `arXiv:2112.09959v3` (Errata 3–4 live in
`ErrataWitnessesConcentration.lean`; Errata 5–9 live in `ErrataWitnessesRisk.lean`), plus shared
finite-support probability helpers:

1. **`errata1_generatedPreStructuralSet_not_structural_fin2`** &
   **`errata1b_generatedStructuralSet_wasserstein_strict_subset_gelbrich`**: single-step PSD affine
   pushforwards (`Definition 6`, `arxiv.tex:337–343`) fail to form a structural ambiguity set in
   `ℝ²`, and for the iterated structural closure `generatedStructuralSet` (`Theorem 3`,
   `arxiv.tex:461–466`), `W_ρ(P_hat)` can be a strict subset of `G_ρ(μHat, SHat)` even when
   `SHat ≻ 0`.
2. **`errata2_schmitt_bound_without_sqrt_false`**: the un-square-rooted matrix square-root bound
   `‖A^(1/2) - B^(1/2)‖_F ≤ (1 / λ_min(B)) ‖A - B‖_F` (`arxiv.tex:1668–1672`) fails at
   `B = !![4]`.
3. Shared finite-support helpers used across the witness modules: `memLp_dirac_two`,
   `nnreal_sum2_eq_one`, `mem_M2_two_point`, `integral_two_point`, `integral_two_point_real`,
   `dirac_covMatrix_zero`, and `fin1_coord_*`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### Shared Finite-Support Probability Helpers -/

/-- Dirac point mass has finite second moment (`MemLp id 2`). -/
lemma memLp_dirac_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    MemLp id 2 (Measure.dirac x) :=
  (memLp_congr_ae ((ae_dirac_iff isClosed_singleton.measurableSet).mpr rfl)).mpr (memLp_const x)

/-- Two `NNReal` weights summing to `1` in `ℝ` sum to `1` in `ℝ≥0∞`. -/
lemma nnreal_sum2_eq_one {a b : ℝ≥0} (h : (a : ℝ) + b = 1) : (a : ℝ≥0∞) + b = 1 := by
  rw [← ENNReal.coe_add, ← ENNReal.coe_one]; exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq h)

/-- Two-point mixture on `EuclideanSpace ℝ (Fin n)` belongs to `M2 n`. -/
lemma mem_M2_two_point {n : ℕ} {p q : ℝ≥0} (hpq : (p : ℝ≥0∞) + q = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y) ∈ M2 n :=
  ⟨⟨by simp [hpq]⟩, ((memLp_dirac_two x).smul_measure ENNReal.coe_ne_top).add_measure
    ((memLp_dirac_two y).smul_measure ENNReal.coe_ne_top)⟩

/-- Bochner integral against a two-point `NNReal` mixture. -/
lemma integral_two_point {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p q : ℝ≥0) (x y : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ z, f z ∂((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y) =
      (p : ℝ) • f x + (q : ℝ) • f y := by
  have hi : ∀ (a : EuclideanSpace ℝ (Fin n)) (c : ℝ≥0),
      Integrable f ((c : ℝ≥0∞) • Measure.dirac a) :=
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure (hi x p) (hi y q), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Real-valued integral against a two-point `NNReal` mixture. -/
lemma integral_two_point_real {n : ℕ} (p q : ℝ≥0) (x y : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ z, f z ∂((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y) =
      (p : ℝ) * f x + (q : ℝ) * f y := by
  simpa [smul_eq_mul] using integral_two_point p q x y f

/-- Covariance matrix of a Dirac measure vanishes. -/
lemma dirac_covMatrix_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.covMatrix (Measure.dirac x₀) = 0 := by
  ext i j; simp [TauCeti.covMatrix_apply, covariance]

/-- Coordinate `0` on `EuclideanSpace ℝ (Fin 1)` is `MemLp 2` for `Q ∈ M2 1`. -/
lemma fin1_coord_memLp {Q : Measure (EuclideanSpace ℝ (Fin 1))} (hQ : Q ∈ M2 1) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2 Q :=
  MemLp.mono' hQ.2.norm (by fun_prop)
    (ae_of_all Q fun x ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)

/-- Coordinate `0` integral equals component `0` of the Bochner mean on `M2 1`. -/
lemma fin1_coord_integral {Q : Measure (EuclideanSpace ℝ (Fin 1))} (hQ : Q ∈ M2 1) :
    ∫ x : EuclideanSpace ℝ (Fin 1), x 0 ∂Q = (∫ x, x ∂Q) 0 := by
  have _ := hQ.1
  exact (eval_integral_piLp (fun i ↦ by
    fin_cases i; exact (fin1_coord_memLp hQ).integrable one_le_two) 0).symm

/-- Variance of coordinate `0` equals `(covMatrix Q) 0 0` on `M2 1`. -/
lemma fin1_coord_var {Q : Measure (EuclideanSpace ℝ (Fin 1))} (hQ : Q ∈ M2 1) :
    ∫ x : EuclideanSpace ℝ (Fin 1), (x 0 - (∫ y, y ∂Q) 0) ^ 2 ∂Q =
      (TauCeti.covMatrix Q) 0 0 := by
  rw [TauCeti.covMatrix_apply, covariance, ← fin1_coord_integral hQ]; simp only [sq]

/-- Exact `1 × 1` covariance matrix formula on `M2 1`. -/
lemma fin1_covMatrix_eq {Q : Measure (EuclideanSpace ℝ (Fin 1))} (hQ : Q ∈ M2 1) :
    TauCeti.covMatrix Q =
      Matrix.of fun _ _ ↦ ∫ x : EuclideanSpace ℝ (Fin 1), (x 0 - (∫ y, y ∂Q) 0) ^ 2 ∂Q := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.of_apply, ← fin1_coord_var hQ]

/-- Second moment of coordinate `0` on `M2 1`. -/
lemma fin1_coord_secondMoment {Q : Measure (EuclideanSpace ℝ (Fin 1))} (hQ : Q ∈ M2 1) :
    ∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ 2 ∂Q =
      (TauCeti.covMatrix Q) 0 0 + ((∫ x, x ∂Q) 0) ^ 2 := by
  have _ := hQ.1; have hX := (fin1_coord_memLp hQ).integrable one_le_two
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - (∫ y, y ∂Q) 0) ^ 2) Q :=
    ((fin1_coord_memLp hQ).sub (memLp_const _)).integrable_sq
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      2 * (∫ y, y ∂Q) 0 * (x 0 - (∫ y, y ∂Q) 0)) Q := (hX.sub (integrable_const _)).const_mul _
  have h12 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0 - (∫ y, y ∂Q) 0) ^ 2 + 2 * (∫ y, y ∂Q) 0 * (x 0 - (∫ y, y ∂Q) 0)) Q := h1.add h2
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) = fun x ↦
      ((x 0 - (∫ y, y ∂Q) 0) ^ 2 + 2 * (∫ y, y ∂Q) 0 * (x 0 - (∫ y, y ∂Q) 0)) +
        ((∫ y, y ∂Q) 0) ^ 2 by ext x; ring,
    integral_add h12 (integrable_const _), integral_add h1 h2, fin1_coord_var hQ,
    integral_const_mul, integral_sub hX (integrable_const _), fin1_coord_integral hQ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero]

/-- Symmetry center of a centrally symmetric distribution in `M2 n` equals its mean. -/
lemma symmetricDist_center_eq_mean {n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ M2 n) {μ : EuclideanSpace ℝ (Fin n)}
    (hsym : Q.map (fun x ↦ x - μ) = Q.map (fun x ↦ μ - x)) : μ = ∫ x, x ∂Q := by
  have _ := hQ.1; have hI : Integrable (fun x ↦ x) Q := hQ.2.integrable one_le_two
  have hEq : ∫ y, id y ∂(Q.map (fun x ↦ x - μ)) = ∫ y, id y ∂(Q.map (fun x ↦ μ - x)) := by
    rw [hsym]
  rw [integral_map (by fun_prop) continuous_id.aestronglyMeasurable,
    integral_map (by fun_prop) continuous_id.aestronglyMeasurable] at hEq
  change ∫ x, x - μ ∂Q = ∫ x, μ - x ∂Q at hEq
  rw [integral_sub hI (integrable_const μ), integral_sub (integrable_const μ) hI,
    integral_const, probReal_univ, one_smul] at hEq
  ext i; have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hEq
  simp only [PiLp.sub_apply] at this; linarith

/-! ### Erratum 1: Single-step PSD affine pushforwards are not closed (`Definition 6`) -/

/-- **Erratum 1 (`def:element`, `arxiv.tex:337–343`)**:
In dimension `n = 2`, there exists `P_hat ∈ M2 2` such that `generatedPreStructuralSet P_hat` is
not a structural ambiguity set: applying two positive semidefinite linear maps `A₁, A₂` moves the
unique mass-`2/3` atom to `(-3, 2)`, whose negative first coordinate cannot be produced by any
single PSD affine map `x ↦ A x + b` matching the zero mean. -/
theorem errata1_generatedPreStructuralSet_not_structural_fin2 :
    ∃ P_hat : Measure (EuclideanSpace ℝ (Fin 2)),
      P_hat ∈ M2 2 ∧ ¬ IsStructuralAmbiguitySet (generatedPreStructuralSet P_hat) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  let P_hat : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₁ + ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₂
  have hpq : (((2 / 3 : ℝ≥0) : ℝ≥0∞) + ((1 / 3 : ℝ≥0) : ℝ≥0∞)) = 1 :=
    nnreal_sum2_eq_one (by norm_num)
  have hM2 : P_hat ∈ M2 2 := mem_M2_two_point hpq x₁ x₂
  refine ⟨P_hat, hM2, fun hstruct ↦ ?_⟩
  let u₁ : Fin 2 → ℝ := ![1, 2]
  let u₂ : Fin 2 → ℝ := ![3, -2]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ u₁ i * u₁ j
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ u₂ i * u₂ j
  have hpsd : ∀ v : Fin 2 → ℝ, (Matrix.of fun i j ↦ v i * v j).PosSemidef := fun v ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [mul_comm], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ (Matrix.of fun i j ↦ v i * v j) *ᵥ x = (∑ i : Fin 2, x i * v i) ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec]; ring
    rw [hsq]; exact sq_nonneg _
  have hQ₁ : P_hat.map (fun x ↦ A₁.toEuclideanLin x + 0) ∈ generatedPreStructuralSet P_hat :=
    ⟨A₁, 0, hpsd u₁, rfl⟩
  have hQ₂ := hstruct.2 _ hQ₁ A₂ 0 (hpsd u₂)
  rcases hQ₂ with ⟨A, b, hA, hEq⟩
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₁.toEuclideanLin x + 0
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₂.toEuclideanLin x + 0
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x + b
  have hf₁ : Measurable f₁ := (by fun_prop : Continuous f₁).measurable
  have hf₂ : Measurable f₂ := (by fun_prop : Continuous f₂).measurable
  have hg : Measurable g := (by fun_prop : Continuous g).measurable
  have hmap_lhs : (P_hat.map f₁).map f₂ =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (f₂ (f₁ x₁)) +
        ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (f₂ (f₁ x₂)) := by
    rw [Measure.map_map hf₂ hf₁]
    dsimp only [P_hat]
    rw [Measure.map_add _ _ (hf₂.comp hf₁), Measure.map_smul _ (hf₂.comp hf₁).aemeasurable,
      Measure.map_smul _ (hf₂.comp hf₁).aemeasurable,
      Measure.map_dirac' (hf₂.comp hf₁), Measure.map_dirac' (hf₂.comp hf₁)]
    rfl
  have hmap_rhs : P_hat.map g =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (g x₁) +
        ((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (g x₂) := by
    dsimp only [P_hat]
    rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
      Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, Measure.map_dirac' hg]
  rw [hmap_lhs, hmap_rhs] at hEq
  let y₁ : EuclideanSpace ℝ (Fin 2) := f₂ (f₁ x₁)
  let y₂ : EuclideanSpace ℝ (Fin 2) := f₂ (f₁ x₂)
  have hy₁ : y₁ 0 = -3 := by
    simp [y₁, f₁, f₂, A₁, A₂, u₁, u₂, x₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead]
    norm_num
  have hy₂ : y₂ 0 = 6 := by
    simp [y₂, f₁, f₂, A₁, A₂, u₁, u₂, x₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead]
    norm_num
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; linarith
  have heval1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {y₁}) hEq
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ isClosed_singleton.measurableSet] at heval1
  have hgx₁ : g x₁ = y₁ := by
    by_contra hne
    dsimp only [y₁, y₂] at heval1 hy_ne hne
    rw [Set.indicator_of_mem (Set.mem_singleton (f₂ (f₁ x₁))),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy_ne.symm),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at heval1
    by_cases hgx₂ : g x₂ = f₂ (f₁ x₁)
    · rw [hgx₂, Set.indicator_of_mem (Set.mem_singleton (f₂ (f₁ x₁)))] at heval1
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at heval1
      have hreal := congrArg ENNReal.toReal heval1
      norm_num at hreal
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgx₂)] at heval1
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at heval1
      have hreal := congrArg ENNReal.toReal heval1
      norm_num at hreal
  have heval2 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {y₂}) hEq
  have hgx₂ : g x₂ = y₂ := by
    by_contra hne
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet] at heval2
    dsimp only [y₁, y₂] at heval2 hy_ne hgx₁ hne
    rw [Set.indicator_of_mem (Set.mem_singleton (f₂ (f₁ x₂))),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy_ne),
      hgx₁, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy_ne),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at heval2
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero, zero_add] at heval2
    have hreal := congrArg ENNReal.toReal heval2
    norm_num at hreal
  have hA00_neg : A 0 0 = -3 := by
    have h1 : (g x₁) 0 = A 0 0 + b 0 := by
      simp [g, x₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : (g x₂) 0 = -2 * A 0 0 + b 0 := by
      simp [g, x₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hgx₁, hy₁] at h1; rw [hgx₂, hy₂] at h2
    linarith
  have hA00_nn : 0 ≤ A 0 0 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ![1, 0]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  linarith

private lemma mem_M2_three_point {n : ℕ} {p q r : ℝ≥0}
    (hpqr : (p : ℝ≥0∞) + q + r = 1) (x y z : EuclideanSpace ℝ (Fin n)) :
    ((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y +
      (r : ℝ≥0∞) • Measure.dirac z) ∈ M2 n :=
  ⟨⟨by simp [hpqr]⟩,
    (((memLp_dirac_two x).smul_measure ENNReal.coe_ne_top).add_measure
      ((memLp_dirac_two y).smul_measure ENNReal.coe_ne_top)).add_measure
      ((memLp_dirac_two z).smul_measure ENNReal.coe_ne_top)⟩

private lemma integral_three_point {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p q r : ℝ≥0) (x y z : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) :
    ∫ t, f t ∂((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y +
      (r : ℝ≥0∞) • Measure.dirac z) = (p : ℝ) • f x + (q : ℝ) • f y + (r : ℝ) • f z := by
  have hint : ∀ (c : ℝ≥0) (u : EuclideanSpace ℝ (Fin n)),
      Integrable f ((c : ℝ≥0∞) • Measure.dirac u) := fun c u ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure ((hint p x).add_measure (hint q y)) (hint r z),
    integral_add_measure (hint p x) (hint q y),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Erratum 1b (`def:element`, `theorem:gelbrich:amb`, `arxiv.tex:337–343, 461–466`)**:
In dimension `n = 2`, there exist a non-Gaussian `P_hat ∈ M2 2` with
`(TauCeti.covMatrix P_hat).PosDef` and `ρ > 0` such that on the smallest structural ambiguity set
`generatedStructuralSet P_hat`, the 2-Wasserstein ball is strictly contained in the Gelbrich
ambiguity set. -/
theorem errata1b_generatedStructuralSet_wasserstein_strict_subset_gelbrich :
    ∃ P_hat : Measure (EuclideanSpace ℝ (Fin 2)),
      P_hat ∈ M2 2 ∧ (TauCeti.covMatrix P_hat).PosDef ∧ ∃ ρ > 0,
        wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat ⊂
          gelbrichAmbiguitySet (generatedStructuralSet P_hat) ρ
            (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
  let x₃ : EuclideanSpace ℝ (Fin 2) := !₂[-2, -1]
  let p₁ : ℝ≥0 := 1 / 2
  let p₂ : ℝ≥0 := 1 / 3
  let p₃ : ℝ≥0 := 1 / 6
  have hpqr : (p₁ : ℝ≥0∞) + p₂ + p₃ = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.eq (by norm_num [p₁, p₂, p₃]))
  let P_hat : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (p₁ : ℝ≥0∞) • Measure.dirac x₁ + (p₂ : ℝ≥0∞) • Measure.dirac x₂ +
      (p₃ : ℝ≥0∞) • Measure.dirac x₃
  have hP_M2 : P_hat ∈ M2 2 := mem_M2_three_point hpqr x₁ x₂ x₃
  have _ : IsProbabilityMeasure P_hat := hP_M2.1
  have hP_mean : ∫ x, x ∂P_hat = 0 := by
    rw [integral_three_point]
    ext i; fin_cases i <;> simp [p₁, p₂, p₃, x₁, x₂, x₃] <;> norm_num
  have hP_mean_i : ∀ k : Fin 2, ∫ x, x k ∂P_hat = 0 := fun k ↦ by
    rw [integral_three_point]
    fin_cases k <;> simp [p₁, p₂, p₃, x₁, x₂, x₃] <;> norm_num
  have hP_cov : TauCeti.covMatrix P_hat = 1 := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance, hP_mean_i i, hP_mean_i j]
    simp only [sub_zero]
    rw [integral_three_point]
    fin_cases i <;> fin_cases j <;> simp [p₁, p₂, p₃, x₁, x₂, x₃] <;> norm_num
  have hP_pd : (TauCeti.covMatrix P_hat).PosDef := by
    rw [hP_cov]; exact Matrix.PosDef.one
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![7, 10; 10, 50]
  have hA₁ : A₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₁], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ A₁ *ᵥ x = (x 0 - x 1) ^ 2 + (x 0) ^ 2 := by
      simp [A₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]; positivity
  have hA₂ : A₂.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ A₂ *ᵥ x = 5 * (x 0 + 2 * x 1) ^ 2 + 2 * (x 0) ^ 2 + 30 * (x 1) ^ 2 := by
      simp [A₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]; positivity
  let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₁.toEuclideanLin x + 0
  let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₂.toEuclideanLin x + 0
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := (P_hat.map f₁).map f₂
  have hQ_gen : Q ∈ generatedStructuralSet P_hat :=
    GeneratedStructuralMem.step (GeneratedStructuralMem.step .base A₁ 0 hA₁) A₂ 0 hA₂
  have hQ_M2 : Q ∈ M2 2 :=
    (isStructuralAmbiguitySet_generatedStructuralSet hP_M2).mem_M2 hQ_gen
  have _ : IsProbabilityMeasure Q := hQ_M2.1
  let B : Matrix (Fin 2) (Fin 2) ℝ := A₂ * A₁
  let y₁ : EuclideanSpace ℝ (Fin 2) := B.toEuclideanLin x₁
  let y₂ : EuclideanSpace ℝ (Fin 2) := B.toEuclideanLin x₂
  let y₃ : EuclideanSpace ℝ (Fin 2) := B.toEuclideanLin x₃
  have hf₁m : Measurable f₁ := (by fun_prop : Continuous f₁).measurable
  have hf₂m : Measurable f₂ := (by fun_prop : Continuous f₂).measurable
  have hfB : f₂ ∘ f₁ = B.toEuclideanLin := by
    funext x; ext i; fin_cases i <;>
      simp [f₁, f₂, B, A₁, A₂, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> ring
  have hQ_eq : Q = (p₁ : ℝ≥0∞) • Measure.dirac y₁ + (p₂ : ℝ≥0∞) • Measure.dirac y₂ +
      (p₃ : ℝ≥0∞) • Measure.dirac y₃ := by
    dsimp only [Q]
    rw [Measure.map_map hf₂m hf₁m, hfB]
    have hBm : Measurable B.toEuclideanLin := (by fun_prop : Continuous B.toEuclideanLin).measurable
    dsimp only [P_hat]
    rw [Measure.map_add _ _ hBm, Measure.map_add _ _ hBm,
      Measure.map_smul _ hBm.aemeasurable, Measure.map_smul _ hBm.aemeasurable,
      Measure.map_smul _ hBm.aemeasurable,
      Measure.map_dirac' hBm, Measure.map_dirac' hBm, Measure.map_dirac' hBm]
  have hy₁0 : y₁ 0 = 3 := by
    simp [y₁, B, A₁, A₂, x₁, Matrix.toLpLin_apply]; norm_num
  have hy₂0 : y₂ 0 = 1 := by
    simp [y₂, B, A₁, A₂, x₂, Matrix.toLpLin_apply]; norm_num
  have hy₃0 : y₃ 0 = -11 := by
    simp [y₃, B, A₁, A₂, x₃, Matrix.toLpLin_apply]; norm_num
  have hy₁ : y₁ = !₂[3, 40] := by
    ext i; fin_cases i
    · exact hy₁0
    · simp [y₁, B, A₁, A₂, x₁, Matrix.toLpLin_apply]; norm_num
  have hy₂ : y₂ = !₂[1, -70] := by
    ext i; fin_cases i
    · exact hy₂0
    · simp [y₂, B, A₁, A₂, x₂, Matrix.toLpLin_apply]; norm_num
  have hy₃ : y₃ = !₂[-11, 20] := by
    ext i; fin_cases i
    · exact hy₃0
    · simp [y₃, B, A₁, A₂, x₃, Matrix.toLpLin_apply]; norm_num
  have hQ_mean : ∫ y, y ∂Q = 0 := by
    rw [hQ_eq, integral_three_point]
    ext i; fin_cases i <;> simp [p₁, p₂, p₃, hy₁, hy₂, hy₃] <;> norm_num
  have hQ_mean_i : ∀ k : Fin 2, ∫ y, y k ∂Q = 0 := fun k ↦ by
    rw [hQ_eq, integral_three_point]
    fin_cases k <;> simp [p₁, p₂, p₃, hy₁, hy₂, hy₃] <;> norm_num
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![25, 0; 0, 2500]
  have hQ_cov : TauCeti.covMatrix Q = S₂ := by
    ext i j
    rw [TauCeti.covMatrix_apply, covariance, hQ_mean_i i, hQ_mean_i j]
    simp only [sub_zero]
    rw [hQ_eq, integral_three_point]
    fin_cases i <;> fin_cases j <;> simp [S₂, p₁, p₂, p₃, hy₁, hy₂, hy₃] <;> norm_num
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 50]
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [D], fun x ↦ ?_⟩
    have hsq : star x ⬝ᵥ D *ᵥ x = 5 * (x 0) ^ 2 + 50 * (x 1) ^ 2 := by
      simp [D, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsq]; positivity
  have hS₂_psd : S₂.PosSemidef := by
    rw [← hQ_cov]; exact posSemidef_covMatrix_of_mem_M2 hQ_M2
  have hDD : D * D = S₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, S₂, Matrix.mul_apply, Fin.sum_univ_two]
      <;> norm_num
  have hsqrt_S₂ : CFC.sqrt S₂ = D :=
    (CFC.sqrt_eq_iff S₂ D hS₂_psd.nonneg hD_psd.nonneg).mpr hDD
  let ρ : ℝ := Real.sqrt 2417
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨P_hat, hP_M2, hP_pd, ρ, hρ, ?_⟩
  refine ssubset_iff_subset_ne.mpr ⟨wassersteinAmbiguitySet_subset_gelbrichAmbiguitySet
    (isStructuralAmbiguitySet_generatedStructuralSet hP_M2).subset_M2
    (self_mem_generatedStructuralSet P_hat) ρ, ?_⟩
  intro hEq
  have hQ_gel : Q ∈ gelbrichAmbiguitySet (generatedStructuralSet P_hat) ρ
      (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
    refine ⟨hQ_gen, hQ_cov ▸ hS₂_psd, ?_⟩
    rw [gelbrichDist_def, gelbrichDistSq_def, hQ_mean, hP_mean, hQ_cov, hP_cov, sub_self,
      norm_zero, zero_pow two_ne_zero, zero_add]
    have htr_D : Matrix.trace (CFC.sqrt (CFC.sqrt S₂ * 1 * CFC.sqrt S₂)) = 55 := by
      rw [Matrix.mul_one, hsqrt_S₂, hDD, hsqrt_S₂]
      simp [D, Matrix.trace, Fin.sum_univ_two]; norm_num
    have htr_S₂ : S₂.trace = 2525 := by
      simp [S₂, Matrix.trace, Fin.sum_univ_two]; norm_num
    have htr_1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      simp [Matrix.trace]
    rw [htr_S₂, htr_1, htr_D]
    norm_num [ρ]
  have hQ_wass : Q ∈ wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat := by
    rw [hEq]; exact hQ_gel
  have hW_le : wassersteinDist2 P_hat Q ^ 2 ≤ 2417 := by
    have := hQ_wass.2
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg this 2
    simpa [wassersteinDist2_def, ρ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2417)] using hsq
  have hcost_lb : ∀ (π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      TauCeti.IsCoupling π P_hat Q →
      ENNReal.ofReal (2417 + 1 / 100) ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    intro π hπ
    have hπ_prob : IsProbabilityMeasure π := ⟨by
      rw [← Set.preimage_univ (f := Prod.fst),
        ← Measure.map_apply measurable_fst MeasurableSet.univ,
        ← Measure.fst, hπ.fst_eq, measure_univ]⟩
    have hsubLp : MemLp (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        z.1 - z.2) 2 π :=
      (hP_M2.2.comp_measurePreserving hπ.measurePreserving_fst).sub
        (hQ_M2.2.comp_measurePreserving hπ.measurePreserving_snd)
    have hint_norm : Integrable
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖z.1 - z.2‖ ^ 2) π :=
      (memLp_two_iff_integrable_sq_norm hsubLp.aestronglyMeasurable).mp hsubLp
    rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    let C := crossCovMatrix π Prod.fst Prod.snd
    have hblk := MeasureTheory.posSemidef_fromBlocks_covMatrix_of_isCoupling hπ hP_M2.2 hQ_M2.2
    rw [hP_cov, hQ_cov] at hblk
    have hC00 : C 0 0 ≤ 5 := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim ![-5, 0] ![1, 0])
      simp only [dotProduct, star_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.one_apply, S₂, Matrix.of_apply] at hv
      dsimp only [C]; rw [crossCovMatrix_apply]; norm_num at hv; linarith
    have hC11 : C 1 1 ≤ 50 := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim ![0, -50] ![0, 1])
      simp only [dotProduct, star_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.one_apply, S₂, Matrix.of_apply] at hv
      dsimp only [C]; rw [crossCovMatrix_apply]; norm_num at hv; linarith
    have hres_lp : MemLp (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        z.2 - D.toEuclideanLin z.1) 2 π :=
      (hQ_M2.2.comp_measurePreserving hπ.measurePreserving_snd).sub
        ((D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hP_M2.2).comp_measurePreserving
          hπ.measurePreserving_fst)
    have hint_res : Integrable
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.2 - D.toEuclideanLin z.1‖ ^ 2) π :=
      (memLp_two_iff_integrable_sq_norm hres_lp.aestronglyMeasurable).mp hres_lp
    have hE1 : π {z | z.1 = x₁} = (1 / 2 : ℝ≥0∞) := by
      have hset : {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 = x₁} =
          Prod.fst ⁻¹' {x₁} := rfl
      rw [hset, ← Measure.map_apply measurable_fst isClosed_singleton.measurableSet, ← Measure.fst,
        hπ.fst_eq]
      have hx12 : x₁ ≠ x₂ := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp [x₁, x₂] at this; norm_num at this
      have hx13 : x₁ ≠ x₃ := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
        simp [x₁, x₃] at this; norm_num at this
      simp [P_hat, Measure.dirac_apply' _ isClosed_singleton.measurableSet, hx12, hx13, p₁]
    have hY_fin : MeasurableSet ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Set.toFinite ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 2)))).isClosed.measurableSet
    have hS_supp : Q ({y₁, y₂, y₃}ᶜ) = 0 := by
      simp [hQ_eq, Measure.dirac_apply' _ hY_fin.compl]
    let E : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      {z | z.1 = x₁ ∧ z.2 ∈ ({y₁, y₂, y₃} : Set (EuclideanSpace ℝ (Fin 2)))}
    have hEm : MeasurableSet E :=
      (measurable_fst isClosed_singleton.measurableSet).inter (measurable_snd hY_fin)
    have hE_meas : π E = (1 / 2 : ℝ≥0∞) := by
      have hdiff_sub : {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 = x₁} \ E ⊆
          Prod.snd ⁻¹' ({y₁, y₂, y₃}ᶜ) := fun z ⟨hz, hn⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        exact fun hmem ↦ hn ⟨hz, hmem⟩
      have hnull : π ({z | z.1 = x₁} \ E) = 0 := by
        refine measure_mono_null hdiff_sub ?_
        rw [← Measure.map_apply measurable_snd hY_fin.compl, ← Measure.snd, hπ.snd_eq, hS_supp]
      have hsub : E ⊆ {z | z.1 = x₁} := fun _ hz ↦ hz.1
      have hadd := measure_inter_add_sdiff (μ := π)
        {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 = x₁} hEm
      rw [Set.inter_eq_right.mpr hsub, hnull, add_zero] at hadd
      rw [hadd, hE1]
    have hD_0 : ∀ x : EuclideanSpace ℝ (Fin 2), (D.toEuclideanLin x) 0 = 5 * x 0 := fun x ↦ by
      simp [D, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hD_1 : ∀ x : EuclideanSpace ℝ (Fin 2), (D.toEuclideanLin x) 1 = 50 * x 1 := fun x ↦ by
      simp [D, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hres_ae : (1 / 2 : ℝ) ≤ ∫ z, ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 ∂π := by
      have hset_le : ∫ z in E, (1 : ℝ) ∂π ≤ ∫ z in E, ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 ∂π := by
        refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
          hint_res.integrableOn hEm ?_
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        rw [hx]
        have hDx0 : (D.toEuclideanLin x₁) 0 = 0 := by rw [hD_0]; simp [x₁]
        have hcomp : 1 ≤ |(y - D.toEuclideanLin x₁) 0| := by
          simp only [PiLp.sub_apply, hDx0, sub_zero]
          rcases hy with rfl | rfl | rfl
          · rw [hy₁0]; norm_num
          · rw [hy₂0]; norm_num
          · rw [hy₃0]; norm_num
        have hnorm_ge : |(y - D.toEuclideanLin x₁) 0| ≤ ‖y - D.toEuclideanLin x₁‖ := by
          have := PiLp.norm_apply_le (y - D.toEuclideanLin x₁) 0
          simpa using this
        nlinarith [norm_nonneg (y - D.toEuclideanLin x₁)]
      have hconst : ∫ _ in E, (1 : ℝ) ∂π = (1 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hE_meas]
        norm_num
      have hle_full : ∫ z in E, ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 ∂π ≤
          ∫ z, ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 ∂π :=
        setIntegral_le_integral hint_res (.of_forall fun _ ↦ sq_nonneg _)
      linarith
    have hres_eq : ∫ z, ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 ∂π =
        5050 - 10 * C 0 0 - 100 * C 1 1 := by
      have hpt : ∀ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          ‖z.2 - D.toEuclideanLin z.1‖ ^ 2 =
            ‖z.2‖ ^ 2 + ‖D.toEuclideanLin z.1‖ ^ 2 -
              2 * (5 * (z.1 0 * z.2 0) + 50 * (z.1 1 * z.2 1)) := by
        intro z
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, hD_0, hD_1, Real.norm_eq_abs, sq_abs]
        ring
      simp_rw [hpt]
      have hz2_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.2‖ ^ 2) π :=
        (memLp_two_iff_integrable_sq_norm
          (hQ_M2.2.comp_measurePreserving hπ.measurePreserving_snd).aestronglyMeasurable).mp
          (hQ_M2.2.comp_measurePreserving hπ.measurePreserving_snd)
      have hDz1_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖D.toEuclideanLin z.1‖ ^ 2) π :=
        (memLp_two_iff_integrable_sq_norm
          ((D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hP_M2.2).comp_measurePreserving
            hπ.measurePreserving_fst).aestronglyMeasurable).mp
          ((D.toEuclideanLin.toContinuousLinearMap.comp_memLp' hP_M2.2).comp_measurePreserving
            hπ.measurePreserving_fst)
      have hcoord1 : ∀ k : Fin 2,
          MemLp (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            z.1 k) 2 π := fun k ↦
        (hP_M2.2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)).comp_measurePreserving
          hπ.measurePreserving_fst
      have hcoord2 : ∀ k : Fin 2,
          MemLp (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            z.2 k) 2 π := fun k ↦
        (hQ_M2.2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)).comp_measurePreserving
          hπ.measurePreserving_snd
      have hm01 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          z.1 0 * z.2 0) π := (hcoord1 0).integrable_mul (hcoord2 0)
      have hm11 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          z.1 1 * z.2 1) π := (hcoord1 1).integrable_mul (hcoord2 1)
      have hlin_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          2 * (5 * (z.1 0 * z.2 0) + 50 * (z.1 1 * z.2 1))) π :=
        ((hm01.const_mul 5).add (hm11.const_mul 50)).const_mul 2
      have hsub_int := integral_sub (hz2_int.add hDz1_int) hlin_int
      have hadd_int := integral_add hz2_int hDz1_int
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
      rw [hsub_int, hadd_int, integral_const_mul,
        integral_add (hm01.const_mul 5) (hm11.const_mul 50),
        integral_const_mul, integral_const_mul]
      have hQ_sq : ∫ z, ‖z.2‖ ^ 2 ∂π = 2525 := by
        have hcomp : ∫ y, ‖y‖ ^ 2 ∂(π.map Prod.snd) = ∫ z, ‖z.2‖ ^ 2 ∂π :=
          integral_map measurable_snd.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
        rw [← Measure.snd, hπ.snd_eq] at hcomp
        rw [← hcomp, hQ_eq, integral_three_point]
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          p₁, p₂, p₃, hy₁, hy₂, hy₃]
        norm_num
      have hP_Dsq : ∫ z, ‖D.toEuclideanLin z.1‖ ^ 2 ∂π = 2525 := by
        have hcomp : ∫ x, ‖D.toEuclideanLin x‖ ^ 2 ∂(π.map Prod.fst) =
            ∫ z, ‖D.toEuclideanLin z.1‖ ^ 2 ∂π :=
          integral_map measurable_fst.aemeasurable
            ((continuous_norm.comp
              D.toEuclideanLin.toContinuousLinearMap.continuous).pow 2).aestronglyMeasurable
        rw [← Measure.fst, hπ.fst_eq] at hcomp
        rw [← hcomp, integral_three_point]
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hD_0, hD_1,
          Real.norm_eq_abs, sq_abs]
        simp [x₁, x₂, x₃, p₁, p₂, p₃]
        norm_num
      have hC_coord : ∀ k : Fin 2, ∫ z, z.1 k * z.2 k ∂π = C k k := fun k ↦ by
        have hf1 : ∫ z, z.1 k ∂π = 0 := by
          rw [show ∫ z, z.1 k ∂π = ∫ x : EuclideanSpace ℝ (Fin 2), x k ∂(π.map Prod.fst) from
              (integral_map measurable_fst.aemeasurable
                (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable).symm,
            ← Measure.fst, hπ.fst_eq, integral_three_point]
          fin_cases k <;> simp [p₁, p₂, p₃, x₁, x₂, x₃] <;> norm_num
        have hf2 : ∫ z, z.2 k ∂π = 0 := by
          rw [show ∫ z, z.2 k ∂π = ∫ y : EuclideanSpace ℝ (Fin 2), y k ∂(π.map Prod.snd) from
              (integral_map measurable_snd.aemeasurable
                (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable).symm,
            ← Measure.snd, hπ.snd_eq, hQ_eq, integral_three_point]
          fin_cases k <;> simp [p₁, p₂, p₃, hy₁, hy₂, hy₃] <;> norm_num
        have hcovk : C k k = ∫ z, (z.1 k - ∫ w, w.1 k ∂π) * (z.2 k - ∫ w, w.2 k ∂π) ∂π := by
          dsimp only [C]; rw [crossCovMatrix_apply, covariance]
        rw [hf1, hf2] at hcovk
        simpa using hcovk.symm
      rw [hQ_sq, hP_Dsq, hC_coord 0, hC_coord 1]
      ring
    have hC_sum : C 0 0 + C 1 1 ≤ 55 - 1 / 200 := by linarith
    have hcost_eq := MeasureTheory.integral_norm_sub_sq_eq_of_isCoupling hπ hP_M2.2 hQ_M2.2
    rw [hP_mean, hQ_mean, hP_cov, hQ_cov] at hcost_eq
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      simp [Matrix.trace]
    have htrS2 : S₂.trace = 2525 := by
      simp [S₂, Matrix.trace, Fin.sum_univ_two]; norm_num
    have htrC : C.trace = C 0 0 + C 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, htr1, htrS2, htrC] at hcost_eq
    linarith
  have hW_lb_enn : ENNReal.ofReal (2417 + 1 / 100) ≤
      TauCeti.wassersteinEDist 2 P_hat Q ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top]
    exact TauCeti.le_transportCost fun π hπ ↦ by simpa using hcost_lb π hπ
  have hW_lb : 2417 + 1 / 100 ≤ wassersteinDist2 P_hat Q ^ 2 := by
    have hpow : TauCeti.wassersteinEDist 2 P_hat Q ^ (2 : ℝ) =
        ENNReal.ofReal (wassersteinDist2 P_hat Q ^ 2) := by
      rw [wassersteinDist2_def, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (MeasureTheory.wassersteinEDist_two_ne_top_of_memLp hP_M2.2 hQ_M2.2)]
    rw [hpow] at hW_lb_enn
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hW_lb_enn
  linarith

/-! ### Erratum 2: Un-square-rooted Schmitt bound in Theorem 4 proof (`arxiv.tex:1668–1672`) -/

/-- **Erratum 2 (`theorem:finite-sample` proof, `arxiv.tex:1668–1672`)**:
In dimension `n = 1`, `A = 0 ⪰ 0` and `B = !![4] ≻ 0` satisfy `λ_min(B) = 4` and
`frobeniusNorm (CFC.sqrt A - CFC.sqrt B) = 2 > 1 = (1 / λ_min(B)) * frobeniusNorm (A - B)`,
refuting the paper's missing-square-root coefficient `1 / λ_min(S)`. -/
theorem errata2_schmitt_bound_without_sqrt_false :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (hB : B.PosDef),
      A.PosSemidef ∧
      let lamMin := hB.posSemidef.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      (1 / lamMin) * frobeniusNorm (A - B) < frobeniusNorm (CFC.sqrt A - CFC.sqrt B) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
  have hA : A.PosSemidef := Matrix.PosSemidef.zero
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [B], fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
    simp only [B, dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
    nlinarith
  refine ⟨A, B, hB, hA, ?_⟩
  let idxMin : Fin (Fintype.card (Fin 1)) :=
    ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hBh : B.IsHermitian := hB.posSemidef.isHermitian
  have hlam : hBh.eigenvalues₀ idxMin = 4 := by
    have heq := (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hBh idxMin).symm
    have hi0 : (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))) idxMin = 0 :=
      Subsingleton.elim _ _
    rw [heq, hi0]
    have hv := Matrix.IsHermitian.mulVec_eigenvectorBasis hBh 0
    have hnorm : ‖hBh.eigenvectorBasis 0‖ = 1 := hBh.eigenvectorBasis.orthonormal.1 0
    have hne : (hBh.eigenvectorBasis 0) 0 ≠ 0 := by
      intro h0
      have : hBh.eigenvectorBasis 0 = 0 := by ext i; fin_cases i; exact h0
      rw [this, norm_zero] at hnorm; norm_num at hnorm
    have h0 := congrFun hv 0
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hne (by linarith)
  have hsqrtA : CFC.sqrt A = 0 := by simp [A]
  have hsqrtB_entry : (CFC.sqrt B) 0 0 = 2 := by
    have hsq := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
    have hnn : 0 ≤ (CFC.sqrt B) 0 0 := by
      have hpsd := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1]
      simpa [dotProduct, Matrix.mulVec] using h1
    have h00 := congrFun (congrFun hsq 0) 0
    simp only [B, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at h00
    nlinarith
  have hFA : frobeniusNorm (A - B) = 4 := by
    rw [frobeniusNorm_def]
    simp only [A, B, Fin.sum_univ_one, Matrix.sub_apply, Matrix.zero_apply, Matrix.of_apply]
    rw [show ((0 : ℝ) - 4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hFB : frobeniusNorm (CFC.sqrt A - CFC.sqrt B) = 2 := by
    rw [frobeniusNorm_def, hsqrtA]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.zero_apply, hsqrtB_entry]
    rw [show ((0 : ℝ) - 2) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change (1 / hBh.eigenvalues₀ idxMin) * frobeniusNorm (A - B) <
    frobeniusNorm (CFC.sqrt A - CFC.sqrt B)
  rw [hlam, hFA, hFB]
  norm_num

end Papers.arxiv_2112_09959

end
