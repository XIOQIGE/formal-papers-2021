module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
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
# Constructive Counterexample Witnesses for Errata 1–2 (`arXiv:2112.09959v1`)

Machine-checked counterexamples on canonical carriers witnessing the structural-generation and
matrix square-root errata in Sections 2 and 3 of `arXiv:2112.09959v1` (Errata 3–4 live in
`ErrataWitnessesConcentration.lean`; Errata 5–9 live in `ErrataWitnessesRisk.lean`), plus shared
finite-support probability helpers:

1. **`errata1_generatedPreStructuralSet_not_structural_fin2`**: single-step PSD affine pushforwards
   (`Definition 6`, `arxiv.tex:281–283`) fail to form a structural ambiguity set in `ℝ²`.
2. **`errata2_schmitt_bound_without_sqrt_false`**: the un-square-rooted matrix square-root bound
   `‖A^(1/2) - B^(1/2)‖_F ≤ (1 / λ_min(B)) ‖A - B‖_F` (`arxiv.tex:1371–1372, 1398`) fails at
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

/-- **Erratum 1 (`def:element`, `arxiv.tex:281–283`)**:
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

/-! ### Erratum 2: Un-square-rooted Schmitt bound in Theorem 4 proof (`arxiv.tex:1371–1372`) -/

/-- **Erratum 2 (`theorem:finite-sample` proof, `arxiv.tex:1371–1372, 1398`)**:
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
