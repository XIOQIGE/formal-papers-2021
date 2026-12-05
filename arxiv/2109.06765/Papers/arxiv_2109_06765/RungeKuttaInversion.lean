module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2109_06765.LinearRungeKutta

/-!
# Canonical Runge–Kutta Step Matrices, One-Stage Generator Inversion, and Non-Uniqueness

Formalization of Example 2.2, the 1-stage algebraic inversion formula of Section 3.3
(`\eqref{eq:reverseRKs1}`, Table 1 ``), and Example 3.12
(Heun 2-stage non-uniqueness) from Jan Heiland and Benjamin Unger, *Identification of linear
time-invariant systems with Dynamic Mode Decomposition* (`arXiv:2109.06765`,
`HeiU21-ArXiv.tex`), using the canonical `forwardEulerTableau`,
`backwardEulerTableau`, `implicitMidpointTableau`, and `heunTableau` Butcher tableaus from
`PaperLib.NumericalAnalysis.TimeIntegration.{RungeKutta,ExplicitHeun}`.

## Main declarations

- `Papers.arxiv_2109_06765.isSuitableStepsize_forwardEuler`,
  `Papers.arxiv_2109_06765.rkStepMatrix_forwardEuler`,
  `Papers.arxiv_2109_06765.isSuitableStepsize_oneStage_iff`,
  `Papers.arxiv_2109_06765.rkStepMatrix_oneStage`,
  `Papers.arxiv_2109_06765.isSuitableStepsize_backwardEuler_iff`,
  `Papers.arxiv_2109_06765.rkStepMatrix_backwardEuler`,
  `Papers.arxiv_2109_06765.isSuitableStepsize_implicitMidpoint_iff`,
  `Papers.arxiv_2109_06765.rkStepMatrix_implicitMidpoint`: closed-form step matrices for general
  1-stage methods, explicit Euler, implicit Euler, and the implicit midpoint rule.
- `Papers.arxiv_2109_06765.recover_generator_of_oneStage`,
  `Papers.arxiv_2109_06765.recover_generator_forwardEuler`,
  `Papers.arxiv_2109_06765.recover_generator_backwardEuler`,
  `Papers.arxiv_2109_06765.recover_generator_implicitMidpoint`,
  `Papers.arxiv_2109_06765.table1_implicitMidpoint_factor_counterexample`: algebraic 1-stage
  generator recovery (`\eqref{eq:reverseRKs1}` and Table 1) and the implicit-midpoint prefactor
  counterexample.
- `Papers.arxiv_2109_06765.rkWeightKronecker_mul_kronecker_mul_rkOnesKronecker`,
  `Papers.arxiv_2109_06765.isSuitableStepsize_heun`,
  `Papers.arxiv_2109_06765.rkStepMatrix_heun`,
  `Papers.arxiv_2109_06765.example312_heun_nonuniqueness`: closed-form 2-stage Heun step matrix
  and Example 3.12 non-uniqueness witness.

## Source correspondence

- `HeiU21-ArXiv.tex`:
  - Example 2.2 (lines 307–313): `rkStepMatrix_forwardEuler`, `rkStepMatrix_backwardEuler`.
  - Section 3.3 (`\eqref{eq:reverseRKs1}` lines 698–707, Table 1
    `` lines 724–735): `rkStepMatrix_oneStage`,
    `rkStepMatrix_implicitMidpoint`, `recover_generator_of_oneStage`,
    `recover_generator_forwardEuler`, `recover_generator_backwardEuler`,
    `recover_generator_implicitMidpoint`, `table1_implicitMidpoint_factor_counterexample`.
  - Example 3.12 (lines 741–743): `isSuitableStepsize_heun`, `rkStepMatrix_heun`,
    `example312_heun_nonuniqueness`.

## Formalization Notes

- Table 1 (`HeiU21-ArXiv.tex`, line 733): the implicit midpoint inversion formula lists factor
  `1 / (2 * h)` instead of `2 / h`; formalized negatively in
  `table1_implicitMidpoint_factor_counterexample` and positively in
  `recover_generator_implicitMidpoint`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix Kronecker

section CanonicalMethods

/-- Every step size `h : ℝ` is suitable for `forwardEulerTableau`. -/
theorem isSuitableStepsize_forwardEuler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    IsSuitableStepsize forwardEulerTableau F h := by
  have hcoeff : forwardEulerTableau.matrix = 0 := by ext i j; simp
  rw [isSuitableStepsize_iff, rkStageMatrix_eq_one_sub, hcoeff, Matrix.zero_kronecker,
    smul_zero, sub_zero]
  exact isUnit_one

/-- For explicit Euler (`forwardEulerTableau`), `rkStepMatrix forwardEulerTableau F h = 1 + h • F`.
-/
theorem rkStepMatrix_forwardEuler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    rkStepMatrix forwardEulerTableau F h = 1 + h • F := by
  have hcoeff : forwardEulerTableau.matrix = 0 := by ext i j; simp
  have hstage : rkStageMatrix forwardEulerTableau F h = 1 := by
    rw [rkStageMatrix_eq_one_sub, hcoeff, Matrix.zero_kronecker, smul_zero, sub_zero]
  have hinv1 : (1 : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have hprod : rkWeightKronecker forwardEulerTableau * rkOnesKronecker F = F := by
    ext i k
    simp [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [rkStepMatrix_def, hstage, hinv1, Matrix.mul_one, hprod]

private def oneStageEquiv (n : ℕ) : Fin 1 × Fin n ≃ Fin n where
  toFun p := p.2
  invFun i := (0, i)
  left_inv p := by ext <;> simp [Fin.eq_zero p.1]
  right_inv _ := rfl

private lemma reindex_rkStageMatrix_oneStage {n : ℕ} (T : ButcherTableau 1)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Matrix.reindex (oneStageEquiv n) (oneStageEquiv n) (rkStageMatrix T F h) =
      1 - (h * T.matrix 0 0) • F := by
  ext i j
  simp [oneStageEquiv, Matrix.one_apply, rkStageMatrix_apply]
  ring

/-- A step size `h` is suitable for a 1-stage tableau `T : ButcherTableau 1` if and only if
`1 - (h * T.matrix 0 0) • F` is a unit. -/
theorem isSuitableStepsize_oneStage_iff {n : ℕ} (T : ButcherTableau 1)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    IsSuitableStepsize T F h ↔ IsUnit (1 - (h * T.matrix 0 0) • F) := by
  rw [isSuitableStepsize_iff, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    ← reindex_rkStageMatrix_oneStage, Matrix.det_reindex_self]

/-- Closed-form step matrix for any 1-stage Butcher tableau under `IsSuitableStepsize`. -/
theorem rkStepMatrix_oneStage {n : ℕ} (T : ButcherTableau 1) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (hs : IsSuitableStepsize T F h) :
    rkStepMatrix T F h =
      1 + (h * T.weights 0) • ((1 - (h * T.matrix 0 0) • F)⁻¹ * F) := by
  have hdet : IsUnit (1 - (h * T.matrix 0 0) • F).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isSuitableStepsize_oneStage_iff T F h).mp hs)
  have hinv_re :
      (rkStageMatrix T F h)⁻¹ =
        Matrix.reindex (oneStageEquiv n).symm (oneStageEquiv n).symm
          (1 - (h * T.matrix 0 0) • F)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext p q
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Matrix.one_apply]
    have hre_entry (m : Fin n) :
        (Matrix.reindex (oneStageEquiv n).symm (oneStageEquiv n).symm
          (1 - (h * T.matrix 0 0) • F)⁻¹) (0, m) q =
          (1 - (h * T.matrix 0 0) • F)⁻¹ m q.2 := rfl
    simp_rw [hre_entry]
    have hmul := congr_fun₂ (Matrix.mul_nonsing_inv (1 - (h * T.matrix 0 0) • F) hdet) p.2 q.2
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    have hp : (if p = q then (1 : ℝ) else 0) = if p.2 = q.2 then 1 else 0 := by
      congr 1; exact propext ⟨congr_arg Prod.snd, fun h ↦ Prod.ext (Subsingleton.elim p.1 q.1) h⟩
    rw [hp, ← hmul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hp_iff : (p = (0, m)) ↔ (p.2 = m) :=
      ⟨fun h ↦ congr_arg Prod.snd h, fun h ↦ Prod.ext (Fin.eq_zero p.1) h⟩
    simp only [rkStageMatrix_apply, hp_iff, Fin.eq_zero p.1, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf
  rw [rkStepMatrix_def, hinv_re]
  ext i k
  have hre_entry2 (x y : Fin n) :
      (Matrix.reindex (oneStageEquiv n).symm (oneStageEquiv n).symm
        (1 - (h * T.matrix 0 0) • F)⁻¹) (0, x) (0, y) =
        (1 - (h * T.matrix 0 0) • F)⁻¹ x y := rfl
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, rkWeightKronecker_apply, rkOnesKronecker_apply, hre_entry2]
  have hcol (m : Fin n) :
      (∑ x : Fin n, (if i = x then T.weights 0 else 0) *
        (1 - (h * T.matrix 0 0) • F)⁻¹ x m) =
        T.weights 0 * (1 - (h * T.matrix 0 0) • F)⁻¹ i m := by
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  simp_rw [hcol, mul_assoc, ← Finset.mul_sum]

/-- Suitability criterion for implicit Euler (`backwardEulerTableau`): `IsUnit (1 - h • F)`. -/
theorem isSuitableStepsize_backwardEuler_iff {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    IsSuitableStepsize backwardEulerTableau F h ↔ IsUnit (1 - h • F) := by
  rw [isSuitableStepsize_oneStage_iff]; simp

/-- For implicit Euler (`backwardEulerTableau`),
`rkStepMatrix backwardEulerTableau F h = (1 - h • F)⁻¹` whenever `1 - h • F` is a unit. -/
theorem rkStepMatrix_backwardEuler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (hu : IsUnit (1 - h • F)) :
    rkStepMatrix backwardEulerTableau F h = (1 - h • F)⁻¹ := by
  have hs : IsSuitableStepsize backwardEulerTableau F h :=
    (isSuitableStepsize_backwardEuler_iff F h).mpr hu
  have hdet : IsUnit (1 - h • F).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [rkStepMatrix_oneStage backwardEulerTableau F h hs]
  simp only [backwardEulerTableau_weights_apply, backwardEulerTableau_matrix_apply, mul_one]
  calc 1 + h • ((1 - h • F)⁻¹ * F)
      = (1 - h • F)⁻¹ * (1 - h • F) + (1 - h • F)⁻¹ * (h • F) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_smul]
    _ = (1 - h • F)⁻¹ * ((1 - h • F) + h • F) := (Matrix.mul_add _ _ _).symm
    _ = (1 - h • F)⁻¹ := by simp

/-- Suitability criterion for the implicit midpoint rule (`implicitMidpointTableau`):
`IsUnit (1 - (h / 2) • F)`. -/
theorem isSuitableStepsize_implicitMidpoint_iff {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) :
    IsSuitableStepsize implicitMidpointTableau F h ↔ IsUnit (1 - (h / 2) • F) := by
  rw [isSuitableStepsize_oneStage_iff]
  simp [div_eq_mul_inv]

/-- Closed-form step matrix for the implicit midpoint rule (`implicitMidpointTableau`) whenever
`1 - (h / 2) • F` is a unit. -/
theorem rkStepMatrix_implicitMidpoint {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (hu : IsUnit (1 - (h / 2) • F)) :
    rkStepMatrix implicitMidpointTableau F h = 1 + h • ((1 - (h / 2) • F)⁻¹ * F) := by
  have hs : IsSuitableStepsize implicitMidpointTableau F h :=
    (isSuitableStepsize_implicitMidpoint_iff F h).mpr hu
  rw [rkStepMatrix_oneStage implicitMidpointTableau F h hs]
  simp [div_eq_mul_inv]

private lemma commute_inv_of_commute {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (hcomm : Commute A M) : Commute A M⁻¹ := by
  rw [Commute, SemiconjBy] at hcomm ⊢
  calc A * M⁻¹
      = M⁻¹ * M * (A * M⁻¹) := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
    _ = M⁻¹ * (M * A) * M⁻¹ := by simp only [Matrix.mul_assoc]
    _ = M⁻¹ * (A * M) * M⁻¹ := by rw [hcomm]
    _ = M⁻¹ * A * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M⁻¹ * A := by rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]

private lemma isUnit_smul_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : IsUnit (c • M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨⟨c • M, c⁻¹ • M⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hdet]

/-- Algebraic inversion formula for any 1-stage Butcher tableau: if `h ≠ 0`,
`IsSuitableStepsize T F h`, and `α A_h + (β - α) I_n` is invertible, then
`F = (-h⁻¹) • ((I_n - A_h) * (α A_h + (β - α) I_n)⁻¹)`. -/
theorem recover_generator_of_oneStage {n : ℕ} (T : ButcherTableau 1)
    (F : Matrix (Fin n) (Fin n) ℝ) {h : ℝ} (hh : h ≠ 0) (hs : IsSuitableStepsize T F h)
    (hD : IsUnit (T.matrix 0 0 • rkStepMatrix T F h +
      (T.weights 0 - T.matrix 0 0) • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    F = (-h⁻¹) • ((1 - rkStepMatrix T F h) *
      (T.matrix 0 0 • rkStepMatrix T F h +
        (T.weights 0 - T.matrix 0 0) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
  set α : ℝ := T.matrix 0 0
  set β : ℝ := T.weights 0
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (h * α) • F
  set D : Matrix (Fin n) (Fin n) ℝ :=
    α • rkStepMatrix T F h + (β - α) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM_unit : IsUnit M := (isSuitableStepsize_oneStage_iff T F h).mp hs
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hA : rkStepMatrix T F h = 1 + (h * β) • (M⁻¹ * F) :=
    rkStepMatrix_oneStage T F h hs
  have hMD : M * D = β • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc M * D
        = α • (M * rkStepMatrix T F h) + (β - α) • M := by
            simp only [D, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = α • (M + (h * β) • (M * (M⁻¹ * F))) + (β - α) • M := by
            rw [hA, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      _ = α • M + (α * h * β) • F + (β - α) • M := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mul,
              smul_add, smul_smul, mul_assoc, add_assoc]
      _ = β • M + (β * (h * α)) • F := by
            have hadd : α • M + (β - α) • M = β • M := by
              rw [← add_smul, add_sub_cancel]
            rw [add_right_comm, hadd, show α * h * β = β * (h * α) by ring]
      _ = β • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [M, smul_sub, smul_smul, sub_add_cancel]
  have hD_eq : D = β • M⁻¹ := by
    calc D = (M⁻¹ * M) * D := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
      _ = M⁻¹ * (M * D) := Matrix.mul_assoc _ _ _
      _ = β • M⁻¹ := by rw [hMD, Matrix.mul_smul, Matrix.mul_one]
  have hcomm_FM : Commute F M := by
    rw [Commute, SemiconjBy]
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hcomm_inv : F * M⁻¹ = M⁻¹ * F := (commute_inv_of_commute hM_det hcomm_FM).eq
  have h1subA : (1 : Matrix (Fin n) (Fin n) ℝ) - rkStepMatrix T F h = (-h) • (F * D) := by
    rw [hA, sub_add_cancel_left, ← neg_smul, hD_eq, Matrix.mul_smul, ← hcomm_inv,
      smul_smul, show -(h * β) = (-h) * β by ring]
  rw [h1subA, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD_det, Matrix.mul_one,
    smul_smul, show -h⁻¹ * -h = 1 by field_simp, one_smul]

/-- Explicit Euler generator recovery: for `h ≠ 0`,
`F = (-h⁻¹) • (1 - rkStepMatrix forwardEulerTableau F h)`. -/
theorem recover_generator_forwardEuler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    F = (-h⁻¹) • (1 - rkStepMatrix forwardEulerTableau F h) := by
  have hD : IsUnit (forwardEulerTableau.matrix 0 0 • rkStepMatrix forwardEulerTableau F h +
      (forwardEulerTableau.weights 0 - forwardEulerTableau.matrix 0 0) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by simp [isUnit_one]
  simpa using recover_generator_of_oneStage forwardEulerTableau F hh
    (isSuitableStepsize_forwardEuler F h) hD

/-- Implicit Euler generator recovery: for `h ≠ 0` and `IsUnit (1 - h • F)`,
`F = h⁻¹ • (1 - (rkStepMatrix backwardEulerTableau F h)⁻¹)`. -/
theorem recover_generator_backwardEuler {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) {h : ℝ}
    (hh : h ≠ 0) (hu : IsUnit (1 - h • F)) :
    F = h⁻¹ • (1 - (rkStepMatrix backwardEulerTableau F h)⁻¹) := by
  have hs : IsSuitableStepsize backwardEulerTableau F h :=
    (isSuitableStepsize_backwardEuler_iff F h).mpr hu
  have hAu : IsUnit (rkStepMatrix backwardEulerTableau F h) := by
    rw [rkStepMatrix_backwardEuler F h hu]
    exact (Matrix.isUnit_nonsing_inv_iff).mpr hu
  have hD : IsUnit (backwardEulerTableau.matrix 0 0 • rkStepMatrix backwardEulerTableau F h +
      (backwardEulerTableau.weights 0 - backwardEulerTableau.matrix 0 0) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by simpa using hAu
  have hrec := recover_generator_of_oneStage backwardEulerTableau F hh hs hD
  have hAdet : IsUnit (rkStepMatrix backwardEulerTableau F h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAu
  calc F = -(h⁻¹ • ((1 - rkStepMatrix backwardEulerTableau F h) *
        (rkStepMatrix backwardEulerTableau F h)⁻¹)) := by simpa [neg_smul] using hrec
    _ = -(h⁻¹ • ((rkStepMatrix backwardEulerTableau F h)⁻¹ - 1)) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hAdet]
    _ = h⁻¹ • (1 - (rkStepMatrix backwardEulerTableau F h)⁻¹) := by
        rw [← smul_neg, neg_sub]

/-- Implicit midpoint generator recovery: for `h ≠ 0`, `IsUnit (1 - (h / 2) • F)`, and
`IsUnit (rkStepMatrix implicitMidpointTableau F h + 1)`,
`F = (2 / h) • ((A_h - 1) * (A_h + 1)⁻¹)` where `A_h = rkStepMatrix implicitMidpointTableau F h`.
-/
theorem recover_generator_implicitMidpoint {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) {h : ℝ}
    (hh : h ≠ 0) (hu₁ : IsUnit (1 - (h / 2) • F))
    (hu₂ : IsUnit (rkStepMatrix implicitMidpointTableau F h + 1)) :
    F = (2 / h) • ((rkStepMatrix implicitMidpointTableau F h - 1) *
      (rkStepMatrix implicitMidpointTableau F h + 1)⁻¹) := by
  set A : Matrix (Fin n) (Fin n) ℝ := rkStepMatrix implicitMidpointTableau F h
  have hs : IsSuitableStepsize implicitMidpointTableau F h :=
    (isSuitableStepsize_implicitMidpoint_iff F h).mpr hu₁
  have hD_eq : implicitMidpointTableau.matrix 0 0 • A +
      (implicitMidpointTableau.weights 0 - implicitMidpointTableau.matrix 0 0) •
        (1 : Matrix (Fin n) (Fin n) ℝ) = (1 / 2 : ℝ) • (A + 1) := by
    simp only [implicitMidpointTableau_matrix_apply, implicitMidpointTableau_weights_apply]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add]
  have hD : IsUnit (implicitMidpointTableau.matrix 0 0 • A +
      (implicitMidpointTableau.weights 0 - implicitMidpointTableau.matrix 0 0) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    hD_eq ▸ isUnit_smul_matrix (by norm_num) hu₂
  have hrec := recover_generator_of_oneStage implicitMidpointTableau F hh hs hD
  rw [hD_eq] at hrec
  have hA1det : IsUnit (A + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hu₂
  have hinv_half : ((1 / 2 : ℝ) • (A + 1))⁻¹ = (2 : ℝ) • (A + 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul, Matrix.mul_nonsing_inv _ hA1det]
  rw [hinv_half, Matrix.mul_smul, smul_smul] at hrec
  calc F = ((-h⁻¹) * 2) • ((1 - A) * (A + 1)⁻¹) := hrec
    _ = ((-h⁻¹) * 2) • (-((A - 1) * (A + 1)⁻¹)) := by rw [← Matrix.neg_mul, neg_sub]
    _ = (2 / h) • ((A - 1) * (A + 1)⁻¹) := by
        rw [smul_neg, ← neg_smul]; congr 1; ring

/-- Counterexample for the implicit midpoint inversion factor: for `n = 1`, `F = 1`, `h = 1`,
we have `A_h = rkStepMatrix implicitMidpointTableau F 1 = 3 • 1`, `IsUnit (A_h + 1)`,
`IsSuitableStepsize implicitMidpointTableau F 1`, and `(2 / h) • ((A_h - 1) * (A_h + 1)⁻¹) = F`,
whereas `(1 / (2 * h)) • ((A_h - 1) * (A_h + 1)⁻¹) ≠ F`. -/
theorem table1_implicitMidpoint_factor_counterexample :
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : ℝ := 1
    let A_h : Matrix (Fin 1) (Fin 1) ℝ := rkStepMatrix implicitMidpointTableau F h
    A_h = (3 : ℝ) • 1 ∧
      IsSuitableStepsize implicitMidpointTableau F h ∧
      IsUnit (A_h + 1) ∧
      (2 / h) • ((A_h - 1) * (A_h + 1)⁻¹) = F ∧
      (1 / (2 * h)) • ((A_h - 1) * (A_h + 1)⁻¹) ≠ F := by
  intro F h A_h
  have hu₁ : IsUnit (1 - (h / 2) • F) := by
    have heq : 1 - (h / 2) • F = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [F, h]; norm_num
    rw [heq]; exact isUnit_smul_matrix (by norm_num) isUnit_one
  have hs : IsSuitableStepsize implicitMidpointTableau F h :=
    (isSuitableStepsize_implicitMidpoint_iff F h).mpr hu₁
  have hinv12 : (1 - (h / 2) • F)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [F, h]; norm_num
  have hA : A_h = (3 : ℝ) • 1 := by
    dsimp [A_h]; rw [rkStepMatrix_implicitMidpoint F h hu₁, hinv12]
    ext i j; fin_cases i; fin_cases j; simp [F, h]; norm_num
  have hA1 : A_h + 1 = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hA]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hu₂ : IsUnit (A_h + 1) := hA1 ▸ isUnit_smul_matrix (by norm_num) isUnit_one
  have htrue : (2 / h) • ((A_h - 1) * (A_h + 1)⁻¹) = F :=
    (recover_generator_implicitMidpoint F one_ne_zero hu₁ hu₂).symm
  have hinv4 : (A_h + 1)⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hA1]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have hfalse : (1 / (2 * h)) • ((A_h - 1) * (A_h + 1)⁻¹) ≠ F := by
    intro hbad
    rw [hinv4, hA] at hbad
    have h00 := congr_fun₂ hbad 0 0
    simp [F, h] at h00
    norm_num at h00
  exact ⟨hA, hs, hu₂, htrue, hfalse⟩

/-- Kronecker contraction identity:
`rkWeightKronecker T * (A ⊗ₖ B) * rkOnesKronecker F = (b^T (A e)) • (B * F)`. -/
theorem rkWeightKronecker_mul_kronecker_mul_rkOnesKronecker {s n : ℕ} (T : ButcherTableau s)
    (A : Matrix (Fin s) (Fin s) ℝ) (B F : Matrix (Fin n) (Fin n) ℝ) :
    rkWeightKronecker T * (A ⊗ₖ B) * rkOnesKronecker F =
      (dotProduct T.weights (A *ᵥ fun _ ↦ 1)) • (B * F) := by
  ext i k
  have hleft (q₁ : Fin s) (q₂ : Fin n) :
      (∑ x : Fin s, ∑ y : Fin n,
          (if i = y then T.weights x else 0) * (A x q₁ * B y q₂)) =
        (∑ x : Fin s, T.weights x * A x q₁) * B i q₂ := by
    have hinner (x : Fin s) :
        (∑ y : Fin n, (if i = y then T.weights x else 0) * (A x q₁ * B y q₂)) =
          T.weights x * A x q₁ * B i q₂ := by
      rw [Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy.symm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp [mul_assoc]
    simp_rw [hinner, ← Finset.sum_mul]
  calc ((rkWeightKronecker T * (A ⊗ₖ B) * rkOnesKronecker F : Matrix (Fin n) (Fin n) ℝ) i k)
      = ∑ q₁ : Fin s, ∑ q₂ : Fin n, (∑ x : Fin s, T.weights x * A x q₁) * B i q₂ * F q₂ k := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, rkWeightKronecker_apply,
            Matrix.kronecker_apply, rkOnesKronecker_apply]
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [hleft q₁ q₂]
    _ = (∑ q₁ : Fin s, ∑ x : Fin s, T.weights x * A x q₁) * ∑ q₂ : Fin n, B i q₂ * F q₂ k := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ((dotProduct T.weights (A *ᵥ fun _ ↦ 1)) • (B * F)) i k := by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dotProduct, Matrix.mulVec]
          congr 1
          rw [Finset.sum_comm]
          simp [Finset.mul_sum]

private lemma heun_stage_sq_zero {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    (h • (heunTableau.matrix ⊗ₖ F)) ^ 2 = 0 := by
  have hsq_A : heunTableau.matrix ^ 2 = 0 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [smul_pow, sq (heunTableau.matrix ⊗ₖ F), ← Matrix.mul_kronecker_mul, ← sq, hsq_A,
    Matrix.zero_kronecker, smul_zero]

/-- Every step size `h : ℝ` is suitable for Heun's 2-stage explicit method (`heunTableau`). -/
theorem isSuitableStepsize_heun {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    IsSuitableStepsize heunTableau F h := by
  have hsq_N := heun_stage_sq_zero F h
  have hmul : rkStageMatrix heunTableau F h * (1 + h • (heunTableau.matrix ⊗ₖ F)) = 1 := by
    rw [rkStageMatrix_eq_one_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      ← sq, hsq_N, add_zero, add_sub_cancel_right]
  have hmul' : (1 + h • (heunTableau.matrix ⊗ₖ F)) * rkStageMatrix heunTableau F h = 1 := by
    rw [rkStageMatrix_eq_one_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      ← sq, hsq_N, add_zero, add_sub_cancel_right]
  exact ⟨⟨rkStageMatrix heunTableau F h, 1 + h • (heunTableau.matrix ⊗ₖ F), hmul, hmul'⟩, rfl⟩

/-- Closed-form step matrix for Heun's method (`heunTableau`):
`rkStepMatrix heunTableau F h = 1 + h • F + (h ^ 2 / 2) • F ^ 2`. -/
theorem rkStepMatrix_heun {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    rkStepMatrix heunTableau F h = 1 + h • F + (h ^ 2 / 2) • F ^ 2 := by
  have hsq_N := heun_stage_sq_zero F h
  have hinv : (rkStageMatrix heunTableau F h)⁻¹ = 1 + h • (heunTableau.matrix ⊗ₖ F) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [rkStageMatrix_eq_one_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      ← sq, hsq_N, add_zero, add_sub_cancel_right]
  have h0 : rkWeightKronecker heunTableau *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      rkOnesKronecker F = F := by
    rw [rkWeightKronecker_mul_kronecker_mul_rkOnesKronecker, Matrix.one_mulVec, Matrix.one_mul]
    have hdot : dotProduct heunTableau.weights (fun _ ↦ 1) = 1 := by simp [dotProduct]
    rw [hdot, one_smul]
  have h1 : rkWeightKronecker heunTableau * (heunTableau.matrix ⊗ₖ F) * rkOnesKronecker F =
      (1 / 2 : ℝ) • F ^ 2 := by
    rw [rkWeightKronecker_mul_kronecker_mul_rkOnesKronecker, ← sq]
    have hdot : dotProduct heunTableau.weights (heunTableau.matrix *ᵥ fun _ ↦ 1) = 1 / 2 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hdot]
  rw [rkStepMatrix_def, hinv, Matrix.mul_add, Matrix.add_mul, ← Matrix.one_kronecker_one,
    Matrix.mul_smul, Matrix.smul_mul, h0, h1, smul_add, smul_smul, smul_smul, ← add_assoc]
  congr 2
  rw [show h * h * (1 / 2 : ℝ) = h ^ 2 / 2 by ring]

/-- For every `h > 0`, Heun's method (`heunTableau`) maps two distinct scalar generators `F₁ = 0`
and `F₂ = (-2 / h) • 1` to the exact same discrete step matrix
`rkStepMatrix heunTableau F₁ h`. -/
theorem example312_heun_nonuniqueness {h : ℝ} (hh : 0 < h) :
    let F₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let F₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -2 / h
    F₁ ≠ F₂ ∧ rkStepMatrix heunTableau F₁ h = rkStepMatrix heunTableau F₂ h := by
  intro F₁ F₂
  have hh_ne : h ≠ 0 := hh.ne'
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h00 := congr_fun₂ heq 0 0
    simp [F₁, F₂] at h00
    exact (div_ne_zero (by norm_num) hh_ne) h00.symm
  · rw [rkStepMatrix_heun, rkStepMatrix_heun]
    ext i j
    simp only [F₁, F₂, sq, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    field_simp
    ring

end CanonicalMethods

end Papers.arxiv_2109_06765
