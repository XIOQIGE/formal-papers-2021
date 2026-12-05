module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Liang Wu, Cui-Xia Li, "Sufficient
   conditions for the unique solution of a class of new Sylvester-like absolute value equation",
   arXiv:2101.12575 (v1), https://arxiv.org/abs/2101.12575. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12575.Theorems

import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Intended-Domain Witnesses, Counterexamples, and Negated Universal Disproofs

This module collects intended-domain non-vacuity and separation witnesses for the main results of
`arXiv:2101.12575v1` (Wu & Li, 2021) together with compiling counterexamples and negated universal
disproofs:

* `exists_nonSymm_fin_two_satisfies_ngave_lemmas`: non-symmetric `Fin 2` witness jointly
  inhabiting the NGAVE spectral, singular-value, and nonsingularity criteria of Lemmas 2.1, 2.2,
  and 2.4.
* `exists_nonSymm_fin_two_satisfies_all_theorem_2_5_conditions`: non-symmetric `Fin 2` witness
  jointly inhabiting all five conditions of Theorem 2.5 and Theorem 2.2.
* `exists_nonSymm_rectangular_satisfies_theorem_2_4`: non-symmetric rectangular-unknown (`2 × 3`)
  witness with nonzero `C, D` inhabiting the repaired Theorem 2.4.
* `exists_theorem_2_2_holds_theorem_2_3_fails` and `exists_theorem_2_3_holds_theorem_2_2_fails`:
  `Fin 2` witnesses demonstrating the mutual independence of Theorems 2.2 and 2.3.
* `counterexample_lemma_2_2_necessity`, `counterexample_theorem_2_4_rectangular`, and
  `counterexample_theorem_2_5_necessity`: compiling counterexamples refuting the unconditioned
  necessity statements of Lemma 2.2 and Theorem 2.5 and the non-square rectangular reading of
  Theorem 2.4.
* `not_forall_lemma_2_2_necessity`, `not_forall_theorem_2_4_rectangular`, and
  `not_forall_theorem_2_5_necessity`: explicit negated universal disproofs derived from the three
  counterexamples.
-/

public section

namespace Papers.arxiv_2101_12575

open Filter Matrix
open scoped BigOperators Kronecker Matrix NNReal Topology

/-! ### 1. Intended-domain non-vacuity and separation witnesses -/

section Witnesses

private lemma perronRoot_fin_two_of_upper_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hnn : ∀ i j, 0 ≤ M i j) (h01 : M 0 1 = 0) :
    perronRoot M = max (M 0 0) (M 1 1) := by
  have htri : M.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact h01
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  rw [Matrix.perronRoot_of_isLowerTriangular hnn htri]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finset.le_sup' (f := fun i : Fin 2 ↦ M i i) (Finset.mem_univ 0)
  · exact Finset.le_sup' (f := fun i : Fin 2 ↦ M i i) (Finset.mem_univ 1)

private noncomputable def rot345 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 5 : ℝ), -4 / 5], ![4 / 5, 3 / 5]]

private lemma rot345_mem_unitaryGroup : rot345 ∈ unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot345, Matrix.mul_apply]

private lemma rot345_transpose_mem_unitaryGroup : rot345ᵀ ∈ unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rot345, Matrix.mul_apply]

private lemma singularValues_smul_unitary_fin_two (U : unitaryGroup (Fin 2) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (k : Fin 2) :
    (toEuclideanLin (c • (U : Matrix (Fin 2) (Fin 2) ℝ))).singularValues k = c := by
  refine Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (c • (U : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ c) (fun _ ↦ hc)
    (fun _ _ _ ↦ le_rfl) U 1 ?_ k
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

private lemma singularValues_zero_one_fin_two :
    (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).singularValues 0 = 1 := by
  simpa using singularValues_smul_unitary_fin_two (1 : unitaryGroup (Fin 2) ℝ) zero_le_one 0

/-- Concrete non-symmetric `2 × 2` intended-domain witness jointly satisfying `IsUnit A`,
`IsUnit B`, `B ≠ 0`, `σ₀(B) < σ₁(A)`, `perronRoot ((1 - 2 • diagonal D) * B * A⁻¹) < 1` and
`IsUnit (A + (1 - 2 • diagonal D) * B)` for all `[0, 1]`-diagonal `D`, and unique NGAVE
solvability for every right-hand side `d`. -/
theorem exists_nonSymm_fin_two_satisfies_ngave_lemmas :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ A.IsSymm ∧ B ≠ 0 ∧ IsUnit A ∧ IsUnit B ∧
      (toEuclideanLin B).singularValues 0 < (toEuclideanLin A).singularValues 1 ∧
      (∀ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
        perronRoot ((1 - (2 : ℝ) • diagonal D) * B * A⁻¹) < 1) ∧
      (∀ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
        IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B)) ∧
      (∀ d : Fin 2 → ℝ, ∃! x : Fin 2 → ℝ, IsNGAVESolution A B d x) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • rot345
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • rot345ᵀ
  have hAAinv : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, rot345, Matrix.mul_apply]
  have hAinvA : Ainv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, rot345, Matrix.mul_apply]
  have hA : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hB : IsUnit B := isUnit_one
  have hAinv_eq : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hAAinv
  have hσA : (toEuclideanLin A).singularValues 1 = 3 :=
    singularValues_smul_unitary_fin_two ⟨rot345, rot345_mem_unitaryGroup⟩ (by norm_num) 1
  have hσB : (toEuclideanLin B).singularValues 0 = 1 := singularValues_zero_one_fin_two
  have hσ : (toEuclideanLin B).singularValues 0 < (toEuclideanLin A).singularValues 1 := by
    rw [hσB, hσA]; norm_num
  have hσAinv : (toEuclideanLin Ainv).singularValues 0 = 1 / 3 :=
    singularValues_smul_unitary_fin_two ⟨rot345ᵀ, rot345_transpose_mem_unitaryGroup⟩
      (by norm_num) 0
  have hρ : ∀ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
      perronRoot ((1 - (2 : ℝ) • diagonal D) * B * A⁻¹) < 1 := by
    intro D hD
    calc perronRoot ((1 - (2 : ℝ) • diagonal D) * B * A⁻¹)
        ≤ (toEuclideanLin ((1 - (2 : ℝ) • diagonal D) * B * A⁻¹)).singularValues 0 :=
          perronRoot_le_singularValues_zero _
      _ = (toEuclideanLin ((1 - (2 : ℝ) • diagonal D) * (B * A⁻¹))).singularValues 0 := by
          rw [Matrix.mul_assoc]
      _ ≤ (toEuclideanLin (B * A⁻¹)).singularValues 0 :=
          singularValues_one_sub_two_smul_diagonal_mul_le hD (B * A⁻¹) 0
      _ = 1 / 3 := by simp only [B, Matrix.one_mul, hAinv_eq, hσAinv]
      _ < 1 := by norm_num
  have huniq : ∀ d : Fin 2 → ℝ, ∃! x : Fin 2 → ℝ, IsNGAVESolution A B d x :=
    existsUnique_isNGAVESolution_of_singularValues_lt_fin hσ
  have hunit : ∀ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
      IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B) :=
    (forall_existsUnique_isNGAVESolution_iff_of_isUnit hB).mp huniq
  refine ⟨A, B, ?_, ?_, hA, hB, hσ, hρ, hunit, huniq⟩
  · intro hsym
    have h01 := congr_fun₂ hsym 0 1
    norm_num [A, rot345] at h01
  · intro hB0
    have h00 := congr_fun₂ hB0 0 0
    norm_num [B] at h00

/-- Concrete non-symmetric `2 × 2` intended-domain witness jointly satisfying `IsUnit A`,
`IsUnit B`, `IsUnit C`, `IsUnit D`, `perronRoot |B⁻¹ * D| * perronRoot |C * A⁻¹| < 1`, unique
NSAVE solvability for all right-hand sides `F`, and all four equivalent Kronecker matrix
criteria for `S = Bᵀ ⊗ₖ A` and `T = Dᵀ ⊗ₖ C`. -/
theorem exists_nonSymm_fin_two_satisfies_all_theorem_2_5_conditions :
    ∃ (A C B D : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ A.IsSymm ∧ ¬ B.IsSymm ∧ IsUnit A ∧ IsUnit B ∧ IsUnit C ∧ IsUnit D ∧
      perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1 ∧
      (∀ F : Matrix (Fin 2) (Fin 2) ℝ,
        ∃! X : Matrix (Fin 2) (Fin 2) ℝ, IsNSAVESolution A C B D F X) ∧
      HasRowWProperty (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) ∧
      (∀ f₁ f₂ : Fin 2 × Fin 2 → ℝ,
        (∀ i, 0 ≤ f₁ i) → (∀ i, 0 ≤ f₂ i) → (∀ i, 0 < f₁ i + f₂ i) →
          (diagonal f₁ * (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) +
            diagonal f₂ * (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C)).det ≠ 0) ∧
      (IsUnit (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C) ∧
        ((Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) * (Bᵀ ⊗ₖ A + Dᵀ ⊗ₖ C)⁻¹).IsPMatrix) ∧
      (∀ Λ : Fin 2 × Fin 2 → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
        IsUnit ((Bᵀ ⊗ₖ A) + (1 - (2 : ℝ) • diagonal Λ) * (Dᵀ ⊗ₖ C))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![0, 3]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![1, 2]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 3 : ℝ), -1 / 9], ![0, 1 / 3]]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![-1 / 4, 1 / 2]]
  have hAAinv : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, Matrix.mul_apply]
  have hAinvA : Ainv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, Matrix.mul_apply]
  have hBBinv : B * Binv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Binv, Matrix.mul_apply]
  have hBinvB : Binv * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Binv, Matrix.mul_apply]
  have hA : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hB : IsUnit B := ⟨⟨B, Binv, hBBinv, hBinvB⟩, rfl⟩
  have hC : IsUnit C := isUnit_one
  have hD : IsUnit D := isUnit_one
  have hAinv_eq : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hAAinv
  have hBinv_eq : B⁻¹ = Binv := Matrix.inv_eq_right_inv hBBinv
  have hρB : perronRoot (B⁻¹ * D).entrywiseAbs = 1 / 2 := by
    rw [hBinv_eq, perronRoot_fin_two_of_upper_zero (Binv * D).entrywiseAbs
      (fun _ _ ↦ norm_nonneg _)
      (by norm_num [Binv, D, Matrix.entrywiseAbs_apply, Matrix.mul_apply])]
    norm_num [Binv, D, Matrix.entrywiseAbs_apply]
  have hρA : perronRoot (C * A⁻¹).entrywiseAbs = 1 / 3 := by
    rw [hAinv_eq, ← perronRoot_transpose, perronRoot_fin_two_of_upper_zero
      (C * Ainv).entrywiseAbsᵀ (C * Ainv).entrywiseAbs_isEntrywiseNonneg.transpose
      (by norm_num [C, Ainv, Matrix.entrywiseAbs_apply, Matrix.mul_apply])]
    norm_num [C, Ainv, Matrix.entrywiseAbs_apply]
  have hρ : perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1 := by
    rw [hρB, hρA]; norm_num
  have h1 : ∀ F : Matrix (Fin 2) (Fin 2) ℝ,
      ∃! X : Matrix (Fin 2) (Fin 2) ℝ, IsNSAVESolution A C B D F X :=
    existsUnique_isNSAVESolution_of_perronRoot_entrywiseAbs_mul_lt_one hA hB hρ
  have hTFAE := tfae_existsUnique_isNSAVESolution_of_isUnit (A := A) (B := B) hC hD
  refine ⟨A, C, B, D, ?_, ?_, hA, hB, hC, hD, hρ, h1, (hTFAE.out 1 2).mp h1,
    (hTFAE.out 1 3).mp h1, (hTFAE.out 1 4).mp h1, (hTFAE.out 1 5).mp h1⟩
  · intro hsym
    have h01 := congr_fun₂ hsym 0 1
    norm_num [A] at h01
  · intro hsym
    have h01 := congr_fun₂ hsym 0 1
    norm_num [B] at h01

/-- Concrete non-symmetric rectangular-unknown (`2 × 3`) intended-domain witness for the
singular-value criterion: `A = 3 • Q` (with `Q` a `3-4-5` rotation matrix, so `¬ A.IsSymm` and
`σ₁(A) = 3`), `B = 2 • 1` (`σ₂(B) = 2`), `C = 1 ≠ 0` (`σ₀(C) = 1`), and `D = 1 ≠ 0` (`σ₀(D) = 1`)
satisfy `σ₀(C) * σ₀(D) < σ₁(A) * σ₂(B)` and unique solvability for every
`F : Matrix (Fin 2) (Fin 3) ℝ`. -/
theorem exists_nonSymm_rectangular_satisfies_theorem_2_4 :
    ∃ (A C : Matrix (Fin 2) (Fin 2) ℝ) (B D : Matrix (Fin 3) (Fin 3) ℝ),
      ¬ A.IsSymm ∧ C ≠ 0 ∧ D ≠ 0 ∧
      (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
        (toEuclideanLin A).singularValues 1 * (toEuclideanLin B).singularValues 2 ∧
      ∀ F : Matrix (Fin 2) (Fin 3) ℝ,
        ∃! X : Matrix (Fin 2) (Fin 3) ℝ, IsNSAVESolution A C B D F X := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • rot345
  let B : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hσA : (toEuclideanLin A).singularValues 1 = 3 :=
    singularValues_smul_unitary_fin_two ⟨rot345, rot345_mem_unitaryGroup⟩ (by norm_num) 1
  have hBfac : B = (1 : unitaryGroup (Fin 3) ℝ).1 *
      diagonal (fun _ : Fin 3 ↦ (2 : ℝ)) * (1 : unitaryGroup (Fin 3) ℝ).1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [B]
    · simp [B, hij]
  have hσB : (toEuclideanLin B).singularValues 2 = 2 :=
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary B
      (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) 1 1 hBfac 2
  have hDfac : D = (1 : unitaryGroup (Fin 3) ℝ).1 *
      diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * (1 : unitaryGroup (Fin 3) ℝ).1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  have hσD : (toEuclideanLin D).singularValues 0 = 1 :=
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary D
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) 1 1 hDfac 0
  have hσ : (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
      (toEuclideanLin A).singularValues 1 * (toEuclideanLin B).singularValues 2 := by
    rw [show C = 1 from rfl, singularValues_zero_one_fin_two, hσD, hσA, hσB]
    norm_num
  refine ⟨A, C, B, D, ?_, ?_, ?_, hσ,
    existsUnique_isNSAVESolution_of_singularValues_lt hσ⟩
  · intro hsym
    have h01 := congr_fun₂ hsym 0 1
    norm_num [A, rot345] at h01
  · intro hC0
    have h00 := congr_fun₂ hC0 0 0
    norm_num [C] at h00
  · intro hD0
    have h00 := congr_fun₂ hD0 0 0
    norm_num [D] at h00

/-- Separation witness showing that the entrywise-modulus Perron-root product criterion can hold
while the largest singular-value product criterion fails: for `A = B = C = 1` and
`D = Matrix.of ![![0, 2], ![0, 0]]`, `perronRoot |B⁻¹ * D| * perronRoot |C * A⁻¹| = 0 < 1`, whereas
`σ₀(B⁻¹ * D) * σ₀(C * A⁻¹) ≥ 2 ≥ 1`. -/
theorem exists_theorem_2_2_holds_theorem_2_3_fails :
    ∃ (A C B D : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ IsUnit B ∧
      perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1 ∧
      ¬ ((toEuclideanLin (B⁻¹ * D)).singularValues 0 *
        (toEuclideanLin (C * A⁻¹)).singularValues 0 < 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![0, 0]]
  have hρD : perronRoot D.entrywiseAbs = 0 := by
    rw [← perronRoot_transpose, perronRoot_fin_two_of_upper_zero D.entrywiseAbsᵀ
      D.entrywiseAbs_isEntrywiseNonneg.transpose (by norm_num [D, Matrix.entrywiseAbs_apply])]
    norm_num [D, Matrix.entrywiseAbs_apply]
  have hρ : perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1 := by
    simp only [A, B, inv_one, one_mul, hρD, zero_mul, zero_lt_one]
  have hσD : 2 ≤ (toEuclideanLin D).singularValues 0 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hv : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
      norm_num [v]
    have hDv : ‖LinearMap.toContinuousLinearMap (toEuclideanLin D) v‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
      norm_num [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v]
    have hle := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (toEuclideanLin D)) v
    rwa [hv, mul_one, hDv] at hle
  refine ⟨A, C, B, D, isUnit_one, isUnit_one, hρ, ?_⟩
  simp only [A, B, C, inv_one, one_mul, mul_one, singularValues_zero_one_fin_two]
  linarith

/-- Separation witness showing that the largest singular-value product criterion can hold while the
entrywise-modulus Perron-root product criterion fails: for `A = B = C = 1` and the scaled `3-4-5`
rotation matrix `D = Matrix.of ![![12/25, -16/25], ![16/25, 12/25]]`,
`σ₀(B⁻¹ * D) * σ₀(C * A⁻¹) = 4/5 < 1`, whereas
`perronRoot |B⁻¹ * D| * perronRoot |C * A⁻¹| ≥ 28/25 ≥ 1`. -/
theorem exists_theorem_2_3_holds_theorem_2_2_fails :
    ∃ (A C B D : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ IsUnit B ∧
      (toEuclideanLin (B⁻¹ * D)).singularValues 0 *
        (toEuclideanLin (C * A⁻¹)).singularValues 0 < 1 ∧
      ¬ (perronRoot (B⁻¹ * D).entrywiseAbs * perronRoot (C * A⁻¹).entrywiseAbs < 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := (4 / 5 : ℝ) • rot345
  have hσD : (toEuclideanLin D).singularValues 0 = 4 / 5 :=
    singularValues_smul_unitary_fin_two ⟨rot345, rot345_mem_unitaryGroup⟩ (by norm_num) 0
  have hσ : (toEuclideanLin (B⁻¹ * D)).singularValues 0 *
      (toEuclideanLin (C * A⁻¹)).singularValues 0 < 1 := by
    simp only [A, B, C, inv_one, one_mul, mul_one, hσD, singularValues_zero_one_fin_two]
    norm_num
  have hroot : (D.entrywiseAbs.map Complex.ofReal).charpoly.IsRoot (28 / 25 : ℂ) := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply,
      Matrix.entrywiseAbs_apply, Real.norm_eq_abs]
    norm_num [D, rot345]
  have hmem : (28 / 25 : ℂ) ∈ (D.entrywiseAbs.map Complex.ofReal).charpoly.roots.toFinset :=
    Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot)
  have hρD : (28 / 25 : ℝ) ≤ perronRoot D.entrywiseAbs := by
    rw [Matrix.perronRoot_def, Matrix.spectralRadius_eq_ofReal_maxEigenModulus,
      ENNReal.toReal_ofReal (Matrix.maxEigenModulus_nonneg _), Matrix.maxEigenModulus_def]
    have hle := Finset.le_sup (f := fun z : ℂ ↦ ‖z‖₊) hmem
    have hle' : ((‖(28 / 25 : ℂ)‖₊ : ℝ≥0) : ℝ) ≤
        (((D.entrywiseAbs.map Complex.ofReal).charpoly.roots.toFinset.sup
          (fun z : ℂ ↦ ‖z‖₊) : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hle
    simpa [coe_nnNorm] using hle'
  have hρ1 : perronRoot (1 : Matrix (Fin 2) (Fin 2) ℝ).entrywiseAbs = 1 := by
    rw [perronRoot_fin_two_of_upper_zero (1 : Matrix (Fin 2) (Fin 2) ℝ).entrywiseAbs
      (fun _ _ ↦ norm_nonneg _) (by norm_num [Matrix.entrywiseAbs_apply])]
    norm_num [Matrix.entrywiseAbs_apply]
  refine ⟨A, C, B, D, isUnit_one, isUnit_one, hσ, ?_⟩
  simp only [A, B, C, inv_one, one_mul, mul_one, hρ1]
  linarith

end Witnesses

/-! ### 2. Compiling counterexamples and negated universal disproofs -/

section Counterexamples

/-- Counterexample showing that unique NGAVE solvability for all right-hand sides does not imply
nonsingularity of `A + (1 - 2 • diagonal D) * B` for all `[0, 1]`-diagonal `D` when `B` is
singular: take `A = 1` and `B = Matrix.of ![![2, -2], ![2, -2]]`, which is globally uniquely
solvable yet singular at `D = ![1/4, 0]`. -/
theorem counterexample_lemma_2_2_necessity :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ d : Fin 2 → ℝ, ∃! x : Fin 2 → ℝ, IsNGAVESolution A B d x) ∧
      ∃ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) ∧
        ¬ IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![2, -2]]
  refine ⟨A, B, fun d ↦ ?_, ![(1 / 4 : ℝ), 0], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  · let x : Fin 2 → ℝ := ![d 0 + 2 * |d 0 - d 1|, d 1 + 2 * |d 0 - d 1|]
    have hBx : ∀ v : Fin 2 → ℝ, (B *ᵥ v) 0 = 2 * (v 0 - v 1) ∧ (B *ᵥ v) 1 = 2 * (v 0 - v 1) :=
      fun v ↦ ⟨by norm_num [B, Matrix.mulVec, dotProduct]; ring,
        by norm_num [B, Matrix.mulVec, dotProduct]; ring⟩
    have hx_diff : x 0 - x 1 = d 0 - d 1 := by simp [x]
    refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [isNGAVESolution_iff]
      intro i
      rw [Matrix.one_mulVec]
      fin_cases i <;> dsimp
      · rw [(hBx x).1, hx_diff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        simp [x]
      · rw [(hBx x).2, hx_diff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        simp [x]
    · dsimp only at hy
      rw [isNGAVESolution_iff] at hy
      have hy0 := hy 0
      have hy1 := hy 1
      rw [Matrix.one_mulVec, (hBx y).1] at hy0
      rw [Matrix.one_mulVec, (hBx y).2] at hy1
      have hydiff : y 0 - y 1 = d 0 - d 1 := by linarith
      have habsy : |2 * (y 0 - y 1)| = 2 * |d 0 - d 1| := by
        rw [hydiff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      ext i
      fin_cases i <;> simp [x] <;> linarith
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp only [A, B, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num

/-- Counterexample showing that `σ₀(C) * σ₀(D) < σ₀(A) * σ₀(B)` does not imply unique NSAVE
solvability for non-square rectangular coefficient matrices even with nonzero `C` and `D`: for
`A = B = Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) ℝ` and
`C = D = Matrix.of ![![1 / 2], ![0]]`, we have `C ≠ 0`, `D ≠ 0`, and
`σ₀(C) * σ₀(D) ≤ 1 / 4 < 1 ≤ σ₀(A) * σ₀(B)`, yet `A * X * B - |C * X * D| = F` has no solution
for `F = Matrix.of ![![0], ![1]]`. -/
theorem counterexample_theorem_2_4_rectangular :
    ∃ (A C : Matrix (Fin 2) (Fin 1) ℝ) (B D : Matrix (Fin 2) (Fin 1) ℝ),
      C ≠ 0 ∧ D ≠ 0 ∧
      (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
        (toEuclideanLin A).singularValues 0 * (toEuclideanLin B).singularValues 0 ∧
      ¬ (∀ F : Matrix (Fin 2) (Fin 1) ℝ,
          ∃! X : Matrix (Fin 1) (Fin 2) ℝ, IsNSAVESolution A C B D F X) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![0]]
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![0]]
  have hσA : 1 ≤ (toEuclideanLin A).singularValues 0 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    have hv : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
      norm_num [v]
    have hAv : ‖LinearMap.toContinuousLinearMap (toEuclideanLin A) v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PiLp.norm_sq_eq_of_L2]
      norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v]
    have hle := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (toEuclideanLin A)) v
    rwa [hv, mul_one, hAv] at hle
  have hσB : 1 ≤ (toEuclideanLin B).singularValues 0 := hσA
  have hσC : (toEuclideanLin C).singularValues 0 ≤ 1 / 2 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    norm_num [C]
    ring_nf
    exact le_rfl
  have hσD : (toEuclideanLin D).singularValues 0 ≤ 1 / 2 := hσC
  have hσC0 : 0 ≤ (toEuclideanLin C).singularValues 0 := LinearMap.singularValues_nonneg _ 0
  have hσD0 : 0 ≤ (toEuclideanLin D).singularValues 0 := LinearMap.singularValues_nonneg _ 0
  have hCne : C ≠ 0 := by
    intro h0
    have h00 := congr_fun₂ h0 0 0
    norm_num [C] at h00
  have hDne : D ≠ 0 := hCne
  refine ⟨A, C, B, D, hCne, hDne, ?_, fun hF ↦ ?_⟩
  · nlinarith
  · obtain ⟨X, hX, _⟩ := hF (Matrix.of ![![(0 : ℝ)], ![1]])
    rw [isNSAVESolution_iff] at hX
    have h10 := hX 1 0
    simp only [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one] at h10
    norm_num at h10

/-- Counterexample showing that unique NSAVE solvability for all `F` does not imply
nonsingularity of `(Bᵀ ⊗ₖ A) + (1 - 2 • diagonal Λ) * (Dᵀ ⊗ₖ C)` for all `[0, 1]`-diagonal `Λ`
when `C` is singular: for `A = B = D = 1` and `C = Matrix.of ![![2, -2], ![2, -2]]`, every
`F : Matrix (Fin 2) (Fin 2) ℝ` has a unique NSAVE solution, yet the matrix is singular at
`Λ (0, 0) = 1/4` and `Λ (0, 1) = Λ (1, 0) = Λ (1, 1) = 0`. -/
theorem counterexample_theorem_2_5_necessity :
    ∃ (A C B D : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ F : Matrix (Fin 2) (Fin 2) ℝ,
        ∃! X : Matrix (Fin 2) (Fin 2) ℝ, IsNSAVESolution A C B D F X) ∧
      ∃ Λ : Fin 2 × Fin 2 → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) ∧
        ¬ IsUnit ((Bᵀ ⊗ₖ A) + (1 - (2 : ℝ) • diagonal Λ) * (Dᵀ ⊗ₖ C)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![2, -2]]
  let Λ : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij = (0, 0) then 1 / 4 else 0
  refine ⟨A, C, B, D, fun F ↦ ?_, Λ, fun i ↦ ?_, ?_⟩
  · let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ F i j + 2 * |F 0 j - F 1 j|
    have hCXD : ∀ (Y : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
        (C * Y * D) i j = 2 * (Y 0 j - Y 1 j) := fun Y i j ↦ by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [C, D] <;> ring
    refine ⟨X, ?_, fun Y hY ↦ ?_⟩
    · dsimp only
      rw [isNSAVESolution_iff]
      intro i j
      simp only [A, B, Matrix.one_mul, Matrix.mul_one, hCXD X i j]
      have hdiff : X 0 j - X 1 j = F 0 j - F 1 j := by simp [X]
      rw [hdiff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      simp [X]
    · dsimp only at hY
      rw [isNSAVESolution_iff] at hY
      ext i j
      have h0j := hY 0 j
      have h1j := hY 1 j
      simp only [A, B, Matrix.one_mul, Matrix.mul_one, hCXD Y] at h0j h1j
      have hydiff : Y 0 j - Y 1 j = F 0 j - F 1 j := by linarith
      have habsy : |2 * (Y 0 j - Y 1 j)| = 2 * |F 0 j - F 1 j| := by
        rw [hydiff, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      fin_cases i <;> simp [X] <;> linarith
  · fin_cases i <;> norm_num [Λ]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ?_
    let v : Fin 2 × Fin 2 → ℝ := fun ij ↦
      if ij = (0, 0) then 1 else if ij = (0, 1) then 2 else 0
    refine ⟨v, fun hv ↦ ?_, ?_⟩
    · have hv0 : v (0, 0) = 0 := congrFun hv (0, 0)
      norm_num [v] at hv0
    · ext ij
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
        smul_eq_mul, Pi.zero_apply]
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num [A, B, C, D, Λ, v]

/-- Negated universal disproof of the unconditioned necessity direction of the NGAVE
nonsingularity characterization: unique NGAVE solvability for all right-hand sides does not
universally imply `IsUnit (A + (1 - 2 • diagonal D) * B)` for all `[0, 1]`-diagonal `D`. -/
theorem not_forall_lemma_2_2_necessity :
    ¬ (∀ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ d : Fin 2 → ℝ, ∃! x : Fin 2 → ℝ, IsNGAVESolution A B d x) →
      ∀ D : Fin 2 → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
        IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B)) := by
  intro h
  obtain ⟨A, B, huniq, D, hD, hnot⟩ := counterexample_lemma_2_2_necessity
  exact hnot (h A B huniq D hD)

/-- Negated universal disproof of the non-square rectangular reading of the singular-value
criterion for the NSAVE: `σ₀(C) * σ₀(D) < σ₀(A) * σ₀(B)` does not universally imply unique NSAVE
solvability for all right-hand sides `F`. -/
theorem not_forall_theorem_2_4_rectangular :
    ¬ (∀ (A C : Matrix (Fin 2) (Fin 1) ℝ) (B D : Matrix (Fin 2) (Fin 1) ℝ),
      (toEuclideanLin C).singularValues 0 * (toEuclideanLin D).singularValues 0 <
        (toEuclideanLin A).singularValues 0 * (toEuclideanLin B).singularValues 0 →
      ∀ F : Matrix (Fin 2) (Fin 1) ℝ,
        ∃! X : Matrix (Fin 1) (Fin 2) ℝ, IsNSAVESolution A C B D F X) := by
  intro h
  obtain ⟨A, C, B, D, _, _, hσ, hnot⟩ := counterexample_theorem_2_4_rectangular
  exact hnot (h A C B D hσ)

/-- Negated universal disproof of the unconditioned necessity direction of the Kronecker
nonsingularity characterization for the NSAVE: unique NSAVE solvability for all right-hand sides
does not universally imply `IsUnit ((Bᵀ ⊗ₖ A) + (1 - 2 • diagonal Λ) * (Dᵀ ⊗ₖ C))` for all
`[0, 1]`-diagonal `Λ`. -/
theorem not_forall_theorem_2_5_necessity :
    ¬ (∀ (A C B D : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ F : Matrix (Fin 2) (Fin 2) ℝ,
        ∃! X : Matrix (Fin 2) (Fin 2) ℝ, IsNSAVESolution A C B D F X) →
      ∀ Λ : Fin 2 × Fin 2 → ℝ, (∀ i, Λ i ∈ Set.Icc (0 : ℝ) 1) →
        IsUnit ((Bᵀ ⊗ₖ A) + (1 - (2 : ℝ) • diagonal Λ) * (Dᵀ ⊗ₖ C))) := by
  intro h
  obtain ⟨A, C, B, D, huniq, Λ, hΛ, hnot⟩ := counterexample_theorem_2_5_necessity
  exact hnot (h A C B D huniq Λ hΛ)

end Counterexamples

end Papers.arxiv_2101_12575
