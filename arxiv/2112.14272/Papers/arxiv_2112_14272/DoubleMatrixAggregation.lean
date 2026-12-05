module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.DoubleMatrixCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real `SO(d₁) × SO(d₂)` Double Matrix Cauchy Theory and Repaired Proposition 2.3

Formalization of the real `SO(d₁) × SO(d₂)` Cauchy well-posedness, the `SO(2) × SO(2)`
constant-`P` drift counterexample to literal Proposition 2.4, and the repaired homogeneous
aggregation theorem from Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`, `main.tex` lines 295–349).

## Main declarations

- **Real `SO(d₁) × SO(d₂)` model**: `IsRealDoubleMatrixSol`,
  `IsRealDoubleMatrixSol.mem_specialOrthogonalGroup`, `IsRealDoubleMatrixSol.to_isDoubleMatrixSol`,
  `existsUnique_realDoubleMatrixSol`, `rot2`, `skewJ2`.
- **`SO(2) × SO(2)` drift counterexample**: `prop24_stateLocking_so_drift_counterexample`.
- **Repaired Proposition 2.3**: `realDoubleMatrix_complete_aggregation`,
  `realDoubleMatrix_complete_aggregation_of_lyap`, `realDoubleMatrix_complete_aggregation_witness`.

## Source correspondence & discrepancy notes

- `main.tex` lines 316–349 (`arXiv:2112.14272v1`): Proposition 2.3 (`\label{P2.3}`, 325–335) and
  Proposition 2.4 (`\label{P2.4}`, 337–349).
- On `SO(d₁) × SO(d₂)` with skew-symmetric drift, constant-`P` state-locking fails
  (`prop24_stateLocking_so_drift_counterexample`).
-/

@[expose] public section

open Filter Metric Set Topology
open Complex (I)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

private lemma hasDerivAt_real_trace {m : Type*} [Fintype m]
    {f : ℝ → Matrix m m ℝ} {f' : Matrix m m ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).trace) f'.trace t :=
  HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_mat_entry hf i i

private lemma frobenius_inner_ofReal_map {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A.map Complex.ofReal, B.map Complex.ofReal⟫_ℂ = (⟪A, B⟫_ℝ : ℂ) := by
  simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.map_apply, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]; rfl

/-! ### 3. Real `SO(d₁) × SO(d₂)` Double Matrix Model and Well-Posedness -/

section RealDoubleMatrixModel

/-- Global Cauchy-problem solution predicate for the weakly coupled double matrix model on
`SO(d₁) × SO(d₂)` with real skew-symmetric natural-frequency matrices `A, B`. -/
def IsRealDoubleMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) : Prop :=
  (∀ j, (A j)ᵀ = -A j) ∧ (∀ j, (B j)ᵀ = -B j) ∧
  (∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ) ∧
  (∀ j, V₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ) ∧
  (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j)
    (A j * U t j + (κ / (N : ℝ)) • ∑ k : Fin N,
      (⟪V t j, V t k⟫_ℝ • (U t k * (U t j)ᵀ * U t j) -
       ⟪V t k, V t j⟫_ℝ • (U t j * (U t k)ᵀ * U t j))) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ V s j)
    (B j * V t j + (κ / (N : ℝ)) • ∑ k : Fin N,
      (⟪U t j, U t k⟫_ℝ • (V t k * (V t j)ᵀ * V t j) -
       ⟪U t k, U t j⟫_ℝ • (V t j * (V t k)ᵀ * V t j))) t)

@[simp, grind =]
theorem isRealDoubleMatrixSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) :
    IsRealDoubleMatrixSol κ A B U₀ V₀ U V ↔
      (∀ j, (A j)ᵀ = -A j) ∧ (∀ j, (B j)ᵀ = -B j) ∧
      (∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ) ∧
      (∀ j, V₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ) ∧
      (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j)
        (A j * U t j + (κ / (N : ℝ)) • ∑ k : Fin N,
          (⟪V t j, V t k⟫_ℝ • (U t k * (U t j)ᵀ * U t j) -
           ⟪V t k, V t j⟫_ℝ • (U t j * (U t k)ᵀ * U t j))) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ V s j)
        (B j * V t j + (κ / (N : ℝ)) • ∑ k : Fin N,
          (⟪U t j, U t k⟫_ℝ • (V t k * (V t j)ᵀ * V t j) -
           ⟪U t k, U t j⟫_ℝ • (V t j * (V t k)ᵀ * V t j))) t) := Iff.rfl

/-- Symmetry swapping the first and second matrix ensembles in `IsRealDoubleMatrixSol`. -/
theorem IsRealDoubleMatrixSol.symm {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    IsRealDoubleMatrixSol κ B A V₀ U₀ V U :=
  ⟨hsol.2.1, hsol.1, hsol.2.2.2.1, hsol.2.2.1, hsol.2.2.2.2.2.1, hsol.2.2.2.2.1,
    hsol.2.2.2.2.2.2.2, hsol.2.2.2.2.2.2.1⟩

private lemma mem_specialOrthogonalGroup_of_hasDerivAt_skew_mul {d : ℕ}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {U K : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hU₀ : U₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) (h0 : U 0 = U₀)
    (hK : ∀ t, (K t)ᵀ = -K t) (hd : ∀ t, HasDerivAt U (K t * U t) t) :
    ∀ t, U t ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ (U s)ᵀ * U s) 0 t := fun t ↦ by
    refine (hasDerivAt_real_mul (hasDerivAt_real_transpose (hd t)) (hd t)).congr_deriv ?_
    simp [Matrix.transpose_mul, hK t, Matrix.mul_assoc]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv)
  have hcont : Continuous U := continuous_iff_continuousAt.2 fun s ↦ (hd s).continuousAt
  have h0_orth : U₀ᵀ * U₀ = 1 := mul_eq_one_comm.1 (so_orth hU₀)
  have hdet_sq : ∀ s, (U s).det ^ 2 = 1 := fun s ↦ by
    calc (U s).det ^ 2 = ((U s)ᵀ * U s).det := by rw [sq, Matrix.det_mul, Matrix.det_transpose]
      _ = 1 := by rw [hconst s 0, h0, h0_orth, Matrix.det_one]
  intro t
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2 (by rw [hconst t 0, h0, h0_orth]), ?_⟩
  rcases sq_eq_one_iff.1 (hdet_sq t) with h1 | hm1
  · exact h1
  · exfalso
    have h0det : (U 0).det = 1 := by
      rw [h0]; exact (Matrix.mem_specialOrthogonalGroup_iff.1 hU₀).2
    have hmem : (0 : ℝ) ∈ Set.Icc (U t).det (U 0).det := by rw [hm1, h0det]; norm_num
    obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
      (f := fun r ↦ (U r).det) hcont.matrix_det.continuousOn (by
        rw [Set.uIcc_comm]; exact Set.Icc_subset_uIcc hmem)
    have hsq := hdet_sq s; dsimp only at hs0; rw [hs0] at hsq; norm_num at hsq

/-- Special-orthogonal invariance `U t j ∈ SO(d₁)` and `V t j ∈ SO(d₂)` for all `t : ℝ`. -/
theorem IsRealDoubleMatrixSol.mem_specialOrthogonalGroup {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    ∀ t j, U t j ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ ∧
      V t j ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ := by
  have hskew : ∀ {da db : ℕ} {M : Matrix (Fin da) (Fin da) ℝ} (hM : Mᵀ = -M)
      (X : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ)
      (Y : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ) (j : Fin N) (t : ℝ),
      (M + (κ / (N : ℝ)) • ∑ k : Fin N,
        (⟪Y t j, Y t k⟫_ℝ • (X t k * (X t j)ᵀ) - ⟪Y t k, Y t j⟫_ℝ • (X t j * (X t k)ᵀ)))ᵀ =
        -(M + (κ / (N : ℝ)) • ∑ k : Fin N,
          (⟪Y t j, Y t k⟫_ℝ • (X t k * (X t j)ᵀ) - ⟪Y t k, Y t j⟫_ℝ • (X t j * (X t k)ᵀ))) := by
    intro da db M hM X Y j t
    rw [Matrix.transpose_add, hM, Matrix.transpose_smul, Matrix.transpose_sum]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, real_inner_comm (Y t j)]
    rw [neg_add, ← smul_neg, ← Finset.sum_neg_distrib]; simp_rw [neg_sub]
  intro t j
  refine ⟨mem_specialOrthogonalGroup_of_hasDerivAt_skew_mul (hsol.2.2.1 j) (hsol.2.2.2.2.1 j)
      (hskew (hsol.1 j) U V j) (fun s ↦ (hsol.2.2.2.2.2.2.1 s j).congr_deriv ?_) t,
    mem_specialOrthogonalGroup_of_hasDerivAt_skew_mul (hsol.2.2.2.1 j) (hsol.2.2.2.2.2.1 j)
      (hskew (hsol.2.1 j) V U j) (fun s ↦ (hsol.2.2.2.2.2.2.2 s j).congr_deriv ?_) t⟩ <;>
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc]

private lemma skew_map_ofReal_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) :
    (I • A.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
  ext i j; have h := congrFun (congrFun hA j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, h]

private lemma mem_unitaryGroup_of_mem_specialOrthogonalGroup {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have horth : Uᵀ * U = 1 := mul_eq_one_comm.1 (so_orth hU)
  ext i j; have h := congrFun (congrFun horth i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hc : (∑ k, (U k i : ℂ) * (U k j : ℂ)) = if i = j then 1 else 0 := by
    have hc' := congrArg Complex.ofReal h
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite,
      Complex.ofReal_one, Complex.ofReal_zero] using hc'
  simpa only [mul_comm] using hc

/-- Embedding of any `SO(d₁) × SO(d₂)` solution into `IsDoubleMatrixSol` on `U(d₁) × U(d₂)`. -/
theorem IsRealDoubleMatrixSol.to_isDoubleMatrixSol {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) :
    IsDoubleMatrixSol κ (fun j ↦ I • (A j).map Complex.ofReal)
      (fun j ↦ I • (B j).map Complex.ofReal)
      (fun j ↦ (U₀ j).map Complex.ofReal) (fun j ↦ (V₀ j).map Complex.ofReal)
      (fun t j ↦ (U t j).map Complex.ofReal) (fun t j ↦ (V t j).map Complex.ofReal) := by
  have hemb : ∀ {da db : ℕ} (M : Matrix (Fin da) (Fin da) ℝ)
      (X : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ)
      (Y : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ) (j : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ X s j) (M * X t j + (κ / (N : ℝ)) • ∑ k : Fin N,
        (⟪Y t j, Y t k⟫_ℝ • (X t k * (X t j)ᵀ * X t j) -
         ⟪Y t k, Y t j⟫_ℝ • (X t j * (X t k)ᵀ * X t j))) t →
      HasDerivAt (fun s ↦ (X s j).map Complex.ofReal)
        (-I • ((I • M.map Complex.ofReal) * (X t j).map Complex.ofReal) +
          (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
            (⟪(Y t j).map Complex.ofReal, (Y t k).map Complex.ofReal⟫_ℂ •
              ((X t k).map Complex.ofReal * ((X t j).map Complex.ofReal)ᴴ *
                (X t j).map Complex.ofReal) -
             ⟪(Y t k).map Complex.ofReal, (Y t j).map Complex.ofReal⟫_ℂ •
              ((X t j).map Complex.ofReal * ((X t k).map Complex.ofReal)ᴴ *
                (X t j).map Complex.ofReal))) t := fun M X Y j t hd ↦ by
    refine (hasDerivAt_mat_of_entries fun a b ↦
      (hasDerivAt_mat_entry hd a b).ofReal_comp).congr_deriv ?_
    ext a b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      smul_eq_mul, Complex.real_smul, Complex.star_def, Complex.conj_ofReal,
      frobenius_inner_ofReal_map, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc (-I), neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [isDoubleMatrixSol_iff]
  refine ⟨fun j ↦ by simp [hsol.2.2.2.2.1 j], fun j ↦ by simp [hsol.2.2.2.2.2.1 j],
    fun j ↦ mem_unitaryGroup_of_mem_specialOrthogonalGroup (hsol.2.2.1 j),
    fun j ↦ mem_unitaryGroup_of_mem_specialOrthogonalGroup (hsol.2.2.2.1 j),
    fun t j ↦ hemb (A j) U V j t (hsol.2.2.2.2.2.2.1 t j),
    fun t j ↦ hemb (B j) V U j t (hsol.2.2.2.2.2.2.2 t j)⟩

/-- Global existence and uniqueness on `ℝ` for the `SO(d₁) × SO(d₂)` double matrix system. -/
theorem existsUnique_realDoubleMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (hA : ∀ j, (A j)ᵀ = -A j) (hB : ∀ j, (B j)ᵀ = -B j)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : ∀ j, U₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₁) ℝ)
    (hV₀ : ∀ j, V₀ j ∈ Matrix.specialOrthogonalGroup (Fin d₂) ℝ) :
    ∃! p : (ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) ×
        (ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ),
      IsRealDoubleMatrixSol κ A B U₀ V₀ p.1 p.2 := by
  let H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ := fun j ↦ I • (A j).map Complex.ofReal
  let G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ := fun j ↦ I • (B j).map Complex.ofReal
  obtain ⟨⟨Uc, Vc⟩, hc_sol, hc_uniq⟩ := existsUnique_doubleMatrixSol κ H G
    (fun j ↦ skew_map_ofReal_isHermitian (hA j)) (fun j ↦ skew_map_ofReal_isHermitian (hB j))
    (fun j ↦ mem_unitaryGroup_of_mem_specialOrthogonalGroup (hU₀ j))
    (fun j ↦ mem_unitaryGroup_of_mem_specialOrthogonalGroup (hV₀ j))
  dsimp only at hc_sol
  have hc_conj_step : ∀ {da db : ℕ} (M : Matrix (Fin da) (Fin da) ℝ)
      (X : ℝ → Fin N → Matrix (Fin da) (Fin da) ℂ)
      (Y : ℝ → Fin N → Matrix (Fin db) (Fin db) ℂ) (j : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ X s j) (-I • ((I • M.map Complex.ofReal) * X t j) +
        (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪Y t j, Y t k⟫_ℂ • (X t k * (X t j)ᴴ * X t j) -
           ⟪Y t k, Y t j⟫_ℂ • (X t j * (X t k)ᴴ * X t j))) t →
      HasDerivAt (fun s ↦ (X s j).map star)
        (-I • ((I • M.map Complex.ofReal) * (X t j).map star) +
          (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
            (⟪(Y t j).map star, (Y t k).map star⟫_ℂ •
              ((X t k).map star * ((X t j).map star)ᴴ * (X t j).map star) -
             ⟪(Y t k).map star, (Y t j).map star⟫_ℂ •
              ((X t j).map star * ((X t k).map star)ᴴ * (X t j).map star))) t :=
    fun M X Y j t hd ↦ by
      refine (hasDerivAt_mat_of_entries fun a b ↦
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mat_entry hd a b)).congr_deriv ?_
      ext a b; change (starRingEnd ℂ) _ = _
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        Complex.real_smul, Matrix.frobenius_inner_eq_sum_conj_mul, Complex.star_def, map_add,
        map_sub, map_mul, map_neg, map_sum, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [isDoubleMatrixSol_iff] at hc_sol
  have hconj_eq := hc_uniq (fun t j ↦ (Uc t j).map star, fun t j ↦ (Vc t j).map star)
    ⟨fun j ↦ by ext a b; simp [hc_sol.1 j], fun j ↦ by ext a b; simp [hc_sol.2.1 j],
     hc_sol.2.2.1, hc_sol.2.2.2.1,
     fun t j ↦ hc_conj_step (A j) Uc Vc j t (hc_sol.2.2.2.2.1 t j),
     fun t j ↦ hc_conj_step (B j) Vc Uc j t (hc_sol.2.2.2.2.2 t j)⟩
  let Ur : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ := fun t j ↦ (Uc t j).map Complex.re
  let Vr : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ := fun t j ↦ (Vc t j).map Complex.re
  have hUr_map : ∀ t j, (Ur t j).map Complex.ofReal = Uc t j := fun t j ↦ by
    ext a b
    have h := congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst hconj_eq) t) j) a) b
    simp only [Matrix.map_apply, Complex.star_def] at h; exact Complex.conj_eq_iff_re.1 h
  have hVr_map : ∀ t j, (Vr t j).map Complex.ofReal = Vc t j := fun t j ↦ by
    ext a b
    have h := congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd hconj_eq) t) j) a) b
    simp only [Matrix.map_apply, Complex.star_def] at h; exact Complex.conj_eq_iff_re.1 h
  have hre_step : ∀ {da db : ℕ} (M : Matrix (Fin da) (Fin da) ℝ)
      (X : ℝ → Fin N → Matrix (Fin da) (Fin da) ℂ) (Y : ℝ → Fin N → Matrix (Fin db) (Fin db) ℂ)
      (Xr : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ) (Yr : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ),
      (∀ t j, (Xr t j).map Complex.ofReal = X t j) → (∀ t j, (Yr t j).map Complex.ofReal = Y t j) →
      ∀ j t, HasDerivAt (fun s ↦ X s j) (-I • ((I • M.map Complex.ofReal) * X t j) +
        (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪Y t j, Y t k⟫_ℂ • (X t k * (X t j)ᴴ * X t j) -
           ⟪Y t k, Y t j⟫_ℂ • (X t j * (X t k)ᴴ * X t j))) t →
      HasDerivAt (fun s ↦ Xr s j)
        (M * Xr t j + (κ / (N : ℝ)) • ∑ k : Fin N,
          (⟪Yr t j, Yr t k⟫_ℝ • (Xr t k * (Xr t j)ᵀ * Xr t j) -
           ⟪Yr t k, Yr t j⟫_ℝ • (Xr t j * (Xr t k)ᵀ * Xr t j))) t :=
    fun M X Y Xr Yr hXm hYm j t hd ↦ by
      refine ((hasDerivAt_mat_of_entries fun a b ↦
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_mat_entry hd a b)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ext a b; simp [← hXm s j])).congr_deriv ?_
      ext a b; rw [← hXm t j, ← hYm t j]
      simp_rw [fun k ↦ (hYm t k).symm, fun k ↦ (hXm t k).symm, frobenius_inner_ofReal_map]
      simp only [Complex.reCLM_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, smul_eq_mul, Complex.real_smul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum, Complex.add_re]
      congr 1
      · have ht : ∀ c, -I * (I * (M a c : ℂ) * (Xr t j c b : ℂ)) =
            ((M a c * Xr t j c b : ℝ) : ℂ) := fun c ↦ by
          rw [← mul_assoc, ← mul_assoc (-I), neg_mul, Complex.I_mul_I, neg_neg, one_mul,
            Complex.ofReal_mul]
        simp_rw [ht, ← Complex.ofReal_sum, Complex.ofReal_re]
      · simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
          Complex.ofReal_re]
  refine ⟨(Ur, Vr),
    ⟨hA, hB, hU₀, hV₀, fun j ↦ by ext a b; simp [Ur, hc_sol.1 j],
      fun j ↦ by ext a b; simp [Vr, hc_sol.2.1 j],
      fun t j ↦ hre_step (A j) Uc Vc Ur Vr hUr_map hVr_map j t (hc_sol.2.2.2.2.1 t j),
      fun t j ↦ hre_step (B j) Vc Uc Vr Ur hVr_map hUr_map j t (hc_sol.2.2.2.2.2 t j)⟩, ?_⟩
  rintro ⟨U', V'⟩ hsol'
  have huniq := hc_uniq (fun t j ↦ (U' t j).map Complex.ofReal,
    fun t j ↦ (V' t j).map Complex.ofReal) hsol'.to_isDoubleMatrixSol
  ext t j a b
  · simpa [Ur] using congrArg Complex.re
      (congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst huniq) t) j) a) b)
  · simpa [Vr] using congrArg Complex.re
      (congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd huniq) t) j) a) b)

end RealDoubleMatrixModel

/-! ### 4. Heterogeneous `SO(2) × SO(2)` Constant-`P` Counterexample -/

section SO2DriftCounterexample

/-- Counterclockwise `2 × 2` rotation matrix `rot2 θ` in `SO(2)`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

/-- Entrywise evaluation lemma for `rot2`. -/
@[simp] lemma rot2_apply (θ : ℝ) (i j : Fin 2) :
    rot2 θ i j = match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ := rfl

/-- Canonical `2 × 2` skew-symmetric generator `J` of `so(2)`. -/
def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

/-- Entrywise evaluation lemma for `skewJ2`. -/
@[simp] lemma skewJ2_apply (i j : Fin 2) :
    skewJ2 i j = match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := rfl

/-- Canonical generator `skewJ2` is skew-symmetric. -/
lemma skewJ2_transpose : skewJ2ᵀ = -skewJ2 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Planar rotation `rot2 θ` lies in `SO(2)`. -/
lemma rot2_mem_so2 (θ : ℝ) : rot2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp [Real.cos_sq_add_sin_sq]

private lemma rot2_zero : rot2 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma rot2_pi : rot2 Real.pi = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma rot2_add (α β : ℝ) : rot2 (α + β) = rot2 α * rot2 β := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma hasDerivAt_rot2 (c t : ℝ) :
    HasDerivAt (fun s ↦ rot2 (c * s)) ((c • skewJ2) * rot2 (c * t)) t := by
  refine hasDerivAt_mat_of_entries fun i j ↦ ?_
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  have hcos := (Real.hasDerivAt_cos (c * t)).comp t hlin
  have hsin := (Real.hasDerivAt_sin (c * t)).comp t hlin
  fin_cases i <;> fin_cases j
  · exact hcos.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact hsin.neg.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact hsin.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact hcos.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

private lemma so2_comm {R S : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : R * S = S * R := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR hS
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hR.1, hR.2.1, hS.1, hS.2.1] <;> ring

private lemma so2_mul_skewJ2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : R * skewJ2 = skewJ2 * R := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hR
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hR.1, hR.2.1]

/-- Even on `SO(2) × SO(2)`, heterogeneous skew-symmetric drift with `A₀ + A₁ ≠ 0` drives
persistent rotation `U₀(t) U₁(t) = rot2 (3t)`, refuting constant-`P` state-locking. -/
theorem prop24_stateLocking_so_drift_counterexample (κ : ℝ) :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![skewJ2, (2 : ℝ) • skewJ2]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, skewJ2]
    let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let V₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    ∃ (U V : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      0 < matRealFreqDiam (by decide : 0 < 2) B ∧
      matRealFreqDiam (by decide : 0 < 2) B ≤ matRealFreqDiam (by decide : 0 < 2) A ∧
      matRealLyap (by decide : 0 < 2) U₀ V₀ = 0 ∧
      IsRealDoubleMatrixSol κ A B U₀ V₀ U V ∧
      (∀ t, U t 0 * U t 1 = rot2 (3 * t)) ∧
      ¬ ∃ (X₀ X₁ P : Matrix (Fin 2) (Fin 2) ℝ),
        Tendsto (fun t ↦ ‖U t 0 - X₀ * P‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ ‖U t 1 - X₁ * P‖) atTop (𝓝 0) := by
  intro A B U₀ V₀
  obtain ⟨⟨U, V⟩, hsol, -⟩ := existsUnique_realDoubleMatrixSol κ A B
    (fun j ↦ by fin_cases j <;> simp [A, skewJ2_transpose])
    (fun j ↦ by fin_cases j <;> simp [B, skewJ2_transpose])
    (fun _ ↦ one_mem _) (fun _ ↦ one_mem _)
  dsimp only at hsol
  have hfreq_eq : ∀ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, ‖M i - M j‖ ≤ ‖skewJ2‖) → ‖M 1 - M 0‖ = ‖skewJ2‖ →
      matRealFreqDiam (by decide : 0 < 2) M = ‖skewJ2‖ := fun M hle h10 ↦ by
    rw [matRealFreqDiam_def, matRealDiam_def]
    exact le_antisymm (Finset.sup'_le _ _ fun p _ ↦ hle p.1 p.2)
      (h10 ▸ Finset.le_sup' (f := fun p : Fin 2 × Fin 2 ↦ ‖M p.1 - M p.2‖)
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))))
  have hfreqA := hfreq_eq A
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, two_smul, norm_neg])
    (by simp [A, two_smul])
  have hfreqB := hfreq_eq B (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B, norm_neg])
    (by simp [B])
  have hskew_pos : 0 < ‖skewJ2‖ := norm_pos_iff.2 fun h0 ↦ by
    have h := congrFun (congrFun h0 1) 0; simp at h
  have hlyap0 : matRealLyap (by decide : 0 < 2) U₀ V₀ = 0 := by
    rw [matRealLyap_def, matRealDiam_const (by decide : 0 < 2) (1 : Matrix (Fin 2) (Fin 2) ℝ),
      matRealGap_one (by decide : 0 < 2)]; norm_num
  have hso := hsol.mem_specialOrthogonalGroup
  have hW_deriv : ∀ t, HasDerivAt (fun s ↦ U s 0 * U s 1)
      (((3 : ℝ) • skewJ2) * (U t 0 * U t 1)) t := fun t ↦ by
    refine (hasDerivAt_real_mul (hsol.2.2.2.2.2.2.1 t 0) (hsol.2.2.2.2.2.2.1 t 1)).congr_deriv ?_
    have ho0 : (U t 0)ᵀ * U t 0 = 1 := mul_eq_one_comm.1 (so_orth (hso t 0).1)
    have ho1 : (U t 1)ᵀ * U t 1 = 1 := mul_eq_one_comm.1 (so_orth (hso t 1).1)
    have hc01 := so2_comm (hso t 0).1 (hso t 1).1; have hJ0 := so2_mul_skewJ2 (hso t 0).1
    have hcomm := real_inner_comm (V t 0) (V t 1)
    have hcp1 : U t 1 * (U t 0)ᵀ * U t 0 * U t 1 = U t 1 * U t 1 := by
      rw [Matrix.mul_assoc (U t 1) (U t 0)ᵀ, ho0, Matrix.mul_one]
    have hcp2 : U t 0 * (U t 1)ᵀ * U t 0 * U t 1 = U t 0 * U t 0 := by
      rw [Matrix.mul_assoc (U t 0 * (U t 1)ᵀ), hc01, Matrix.mul_assoc (U t 0) (U t 1)ᵀ,
        ← Matrix.mul_assoc (U t 1)ᵀ, ho1, Matrix.one_mul]
    have hcp3 : U t 0 * U t 0 * (U t 1)ᵀ * U t 1 = U t 0 * U t 0 := by
      rw [Matrix.mul_assoc (U t 0 * U t 0), ho1, Matrix.mul_one]
    have hcp4 : U t 0 * U t 1 * (U t 0)ᵀ * U t 1 = U t 1 * U t 1 := by
      rw [hc01, Matrix.mul_assoc (U t 1) (U t 0) (U t 0)ᵀ, so_orth (hso t 0).1, Matrix.mul_one]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, sub_self,
      zero_add, add_zero, hcomm, two_smul, ← Matrix.mul_assoc]
    rw [hcp1, hcp2, hcp3, hcp4, ← hJ0]; simp only [Matrix.mul_assoc]; module
  have hprod : ∀ t, U t 0 * U t 1 = rot2 (3 * t) := fun t ↦ by
    have hinv_d : ∀ s, HasDerivAt (fun r ↦ rot2 ((-3 : ℝ) * r) * (U r 0 * U r 1)) 0 s :=
      fun s ↦ (hasDerivAt_real_mul (hasDerivAt_rot2 (-3) s) (hW_deriv s)).congr_deriv <| by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
        have hcom : rot2 ((-3 : ℝ) * s) * (skewJ2 * (U s 0 * U s 1)) =
            skewJ2 * (rot2 ((-3 : ℝ) * s) * (U s 0 * U s 1)) := by
          rw [← Matrix.mul_assoc, so2_mul_skewJ2 (rot2_mem_so2 _), Matrix.mul_assoc]
        rw [hcom, Matrix.mul_assoc skewJ2 (rot2 ((-3 : ℝ) * s))]; module
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hinv_d s).differentiableAt)
      (fun s ↦ (hinv_d s).deriv) t 0
    have h0val : rot2 ((-3 : ℝ) * 0) * (U 0 0 * U 0 1) = 1 := by
      rw [mul_zero, rot2_zero, hsol.2.2.2.2.1 0, hsol.2.2.2.2.1 1]; simp
    rw [h0val] at hconst
    calc U t 0 * U t 1 = (rot2 (3 * t) * rot2 ((-3 : ℝ) * t)) * (U t 0 * U t 1) := by
          rw [← rot2_add, show 3 * t + (-3 : ℝ) * t = 0 by ring, rot2_zero, Matrix.one_mul]
      _ = rot2 (3 * t) * (rot2 ((-3 : ℝ) * t) * (U t 0 * U t 1)) := Matrix.mul_assoc _ _ _
      _ = rot2 (3 * t) := by rw [hconst, Matrix.mul_one]
  refine ⟨U, V, hfreqB ▸ hskew_pos, by rw [hfreqB, hfreqA], hlyap0, hsol, hprod, ?_⟩
  rintro ⟨X₀, X₁, P, h0lim, h1lim⟩
  have hprod_lim : Tendsto (fun t ↦ ‖U t 0 * U t 1 - (X₀ * P) * (X₁ * P)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
      have hsplit : U t 0 * U t 1 - (X₀ * P) * (X₁ * P) =
          (U t 0 - X₀ * P) * U t 1 + (X₀ * P) * (U t 1 - X₁ * P) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      calc ‖U t 0 * U t 1 - (X₀ * P) * (X₁ * P)‖
          ≤ ‖(U t 0 - X₀ * P) * U t 1‖ + ‖(X₀ * P) * (U t 1 - X₁ * P)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ ‖U t 0 - X₀ * P‖ * Real.sqrt 2 + ‖X₀ * P‖ * ‖U t 1 - X₁ * P‖ := by
            rw [← show ‖U t 1‖ = Real.sqrt 2 by simpa using orth_norm (so_orth (hso t 1).1)]
            exact add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
      (by simpa using (h0lim.mul_const (Real.sqrt 2)).add (tendsto_const_nhds.mul h1lim))
  let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi / 3
  let b : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * Real.pi / 3
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_mul_const
      Real.pi_pos).atTop_div_const (by norm_num)
  have hb_top : Tendsto b atTop atTop :=
    (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos).atTop_div_const (by norm_num)
  have ha_val : ∀ n : ℕ, rot2 (3 * a n) = 1 := fun n ↦ by
    induction n with
    | zero => simp [a, rot2_zero]
    | succ n ih =>
      rw [show 3 * a (n + 1) = 3 * a n + (Real.pi + Real.pi) by dsimp [a]; push_cast; ring,
        rot2_add, ih, Matrix.one_mul, rot2_add, rot2_pi]; norm_num
  have hb_val : ∀ n : ℕ, rot2 (3 * b n) = -1 := fun n ↦ by
    rw [show 3 * b n = 3 * a n + Real.pi by dsimp [a, b]; ring,
      rot2_add, ha_val n, Matrix.one_mul, rot2_pi]
  have hle2 : ∀ n : ℕ, ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      ‖U (a n) 0 * U (a n) 1 - (X₀ * P) * (X₁ * P)‖ +
      ‖U (b n) 0 * U (b n) 1 - (X₀ * P) * (X₁ * P)‖ := fun n ↦ by
    rw [hprod (a n), hprod (b n), ha_val n, hb_val n]
    calc ‖(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖
        = ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) - (X₀ * P) * (X₁ * P)) -
            ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - (X₀ * P) * (X₁ * P))‖ := by
          congr 1; rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ]
      _ ≤ _ := norm_sub_le _ _
  have hlim2 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (hprod_lim.comp ha_top).add (hprod_lim.comp hb_top)) (Eventually.of_forall hle2)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), orth_norm (so_orth (one_mem _))] at hlim2
  simp only [Nat.cast_ofNat] at hlim2
  have hpos : 0 < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.2 (by norm_num))
  linarith

end SO2DriftCounterexample

/-! ### 5. Repaired Homogeneous Complete Aggregation on `SO(d₁) × SO(d₂)` -/

section RealEstimatesAndProp23

/-- Real Frobenius inner product equals `(U * Vᵀ).trace`. -/
lemma real_inner_orthogonal_eq_trace_mul_transpose {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℝ) : ⟪U, V⟫_ℝ = (U * Vᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm,
    ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Inner product identity `⟪U, V⟫_ℝ = d - ‖U - V‖² / 2` for orthogonal matrices. -/
lemma real_inner_eq_dim_sub_half_norm_sq {d : ℕ}
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) :
    ⟪U, V⟫_ℝ = (d : ℝ) - ‖U - V‖ ^ 2 / 2 := by
  have hsq := frobenius_norm_one_sub_sq (orth_mul_transpose hU hV)
  rw [Fintype.card_fin, ← frobenius_norm_sub_eq_one_sub_mul_transpose U hV,
    ← real_inner_orthogonal_eq_trace_mul_transpose] at hsq
  linarith

private lemma matRealGap_eq_half_matRealDiam_sq {N d : ℕ} (hN : 0 < N)
    {U : Fin N → Matrix (Fin d) (Fin d) ℝ} (hU : ∀ j, U j * (U j)ᵀ = 1) :
    matRealGap hN U = matRealDiam hN U ^ 2 / 2 := by
  rw [matRealGap_def, matRealDiam_def]
  have hterm : ∀ p : Fin N × Fin N, |(d : ℝ) - ⟪U p.1, U p.2⟫_ℝ| = ‖U p.1 - U p.2‖ ^ 2 / 2 :=
    fun p ↦ by rw [real_inner_eq_dim_sub_half_norm_sq (hU p.1) (hU p.2), sub_sub_cancel,
      abs_of_nonneg (by positivity)]
  simp_rw [hterm]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by
    have hle := Finset.le_sup' (f := fun q : Fin N × Fin N ↦ ‖U q.1 - U q.2‖) (Finset.mem_univ p)
    gcongr) ?_
  rw [div_le_iff₀ two_pos]
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun p ↦ ‖U p.1 - U p.2‖)
  have hle := Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖ ^ 2 / 2)
    (Finset.mem_univ p₀)
  rw [← hp₀] at hle; linarith

/-- Derivative of the pairwise Gram matrix `U_i(t) U_j(t)ᵀ` along `IsRealDoubleMatrixSol`. -/
lemma realGram_hasDerivAt {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) (i j : Fin N) (t : ℝ) :
    let G : ℝ → Fin N → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ := fun s p q ↦ U s p * (U s q)ᵀ
    HasDerivAt (fun s ↦ G s i j)
      ((A i * G t i j - G t i j * A j) + (κ / (N : ℝ)) • ∑ k : Fin N,
        (⟪V t i, V t k⟫_ℝ • (G t k j - G t i k * G t i j) +
         ⟪V t j, V t k⟫_ℝ • (G t i k - G t i j * G t k j))) t := by
  intro G
  have hso := hsol.mem_specialOrthogonalGroup t
  have ho : ∀ p, (U t p)ᵀ * U t p = 1 := fun p ↦ mul_eq_one_comm.1 (so_orth (hso p).1)
  refine (hasDerivAt_real_mul (hsol.2.2.2.2.2.2.1 t i)
    (hasDerivAt_real_transpose (hsol.2.2.2.2.2.2.1 t j))).congr_deriv ?_
  have hU_mul : ∀ p, (A p * U t p + (κ / (N : ℝ)) • ∑ k : Fin N,
      (⟪V t p, V t k⟫_ℝ • (U t k * (U t p)ᵀ * U t p) -
       ⟪V t k, V t p⟫_ℝ • (U t p * (U t k)ᵀ * U t p))) =
      A p * U t p + (κ / (N : ℝ)) • ∑ k : Fin N,
        ⟪V t p, V t k⟫_ℝ • (U t k - U t p * (U t k)ᵀ * U t p) := fun p ↦ by
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc (U t k), ho p, Matrix.mul_one, real_inner_comm (V t k), ← smul_sub]
  rw [hU_mul i, hU_mul j, Matrix.transpose_add, Matrix.transpose_mul, hsol.1 j,
    Matrix.transpose_smul, Matrix.transpose_sum, Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_neg, sub_eq_add_neg (A i * G t i j)]
  have hs1 : ∑ k : Fin N, ⟪V t i, V t k⟫_ℝ • ((U t k - U t i * (U t k)ᵀ * U t i) * (U t j)ᵀ) =
      ∑ k : Fin N, ⟪V t i, V t k⟫_ℝ • (G t k j - G t i k * G t i j) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [G, Matrix.sub_mul, Matrix.mul_assoc]
  have hs2 : ∑ k : Fin N, ⟪V t j, V t k⟫_ℝ •
      (U t i * ((U t k)ᵀ - (U t j)ᵀ * (U t k * (U t j)ᵀ))) =
      ∑ k : Fin N, ⟪V t j, V t k⟫_ℝ • (G t i k - G t i j * G t k j) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [G, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hs1, hs2]; simp only [G, Matrix.mul_assoc]; rw [Finset.sum_add_distrib, smul_add]; abel

/-- Derivative of `‖U_i(t) - U_j(t)‖²` along `IsRealDoubleMatrixSol`. -/
lemma realDiamSq_hasDerivAt {N d₁ d₂ : ℕ} {κ : ℝ}
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) (i j : Fin N) (t : ℝ) :
    let G : ℝ → Fin N → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ := fun s p q ↦ U s p * (U s q)ᵀ
    HasDerivAt (fun s ↦ ‖U s i - U s j‖ ^ 2)
      (-2 * (G t i j * (A i - A j)).trace - (2 * κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪V t i, V t k⟫_ℝ * (G t k j - G t i k * G t i j).trace +
         ⟪V t j, V t k⟫_ℝ * (G t i k - G t i j * G t k j).trace)) t := by
  intro G
  have heq : (fun s ↦ ‖U s i - U s j‖ ^ 2) = fun s ↦ 2 * (d₁ : ℝ) - 2 * (G s i j).trace := by
    ext s; have hs := hsol.mem_specialOrthogonalGroup s
    rw [frobenius_norm_sub_eq_one_sub_mul_transpose (U s i) (so_orth (hs j).1),
      frobenius_norm_one_sub_sq (orth_mul_transpose (so_orth (hs i).1) (so_orth (hs j).1)),
      Fintype.card_fin]
  rw [heq]
  refine ((hasDerivAt_const t (2 * (d₁ : ℝ))).sub
    ((hasDerivAt_real_trace (realGram_hasDerivAt hsol i j t)).const_mul 2)).congr_deriv ?_
  have htr : (A i * G t i j - G t i j * A j).trace = (G t i j * (A i - A j)).trace := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (A i), Matrix.mul_sub, Matrix.trace_sub]
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, zero_sub]
  rw [htr]; ring

/-- Upper bound on `(‖U_i - U_j‖²)′` at a maximizing pair `(i, j)`. -/
lemma realDiamSq_deriv_le_at_max {N d₁ d₂ : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 ≤ κ)
    {A : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {B : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hsol : IsRealDoubleMatrixSol κ A B U₀ V₀ U V) {t : ℝ} {i j : Fin N}
    {BV : ℝ} (hBV : ∀ p q, ‖V t p - V t q‖ ^ 2 ≤ BV) (hdV : 0 ≤ (d₂ : ℝ) - BV / 2)
    (hmaxU : ∀ p q, ‖U t p - U t q‖ ^ 2 ≤ ‖U t i - U t j‖ ^ 2)
    (hle2 : ‖U t i - U t j‖ ^ 2 ≤ 2) :
    let G : ℝ → Fin N → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ := fun s p q ↦ U s p * (U s q)ᵀ;
    -2 * (G t i j * (A i - A j)).trace - (2 * κ / (N : ℝ)) * ∑ k : Fin N,
      (⟪V t i, V t k⟫_ℝ * (G t k j - G t i k * G t i j).trace +
       ⟪V t j, V t k⟫_ℝ * (G t i k - G t i j * G t k j).trace) ≤
      2 * ‖U t i - U t j‖ * ‖A i - A j‖ -
        2 * κ * ((d₂ : ℝ) - BV / 2) * (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2 := by
  intro G; have hs := hsol.mem_specialOrthogonalGroup t
  have hGo : ∀ p q, G t p q * (G t p q)ᵀ = 1 :=
    fun p q ↦ orth_mul_transpose (so_orth (hs p).1) (so_orth (hs q).1)
  have hy_eq : ∀ p q, ‖(1 : Matrix (Fin d₁) (Fin d₁) ℝ) - G t p q‖ ^ 2 = ‖U t p - U t q‖ ^ 2 :=
    fun p q ↦ by rw [frobenius_norm_sub_eq_one_sub_mul_transpose (U t p) (so_orth (hs q).1)]
  have hfree : -2 * (G t i j * (A i - A j)).trace ≤ 2 * ‖U t i - U t j‖ * ‖A i - A j‖ := by
    have hAij : (A i - A j)ᵀ = -(A i - A j) := by
      rw [Matrix.transpose_sub, hsol.1 i, hsol.1 j]; abel
    have h1 := abs_trace_mul_skew_le (G t i j) hAij
    rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U t i) (so_orth (hs j).1)] at h1
    linarith [neg_le_abs (G t i j * (A i - A j)).trace]
  have hk_term : ∀ k : Fin N,
      ((d₂ : ℝ) - BV / 2) * (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2 ≤
        ⟪V t i, V t k⟫_ℝ * (G t k j - G t i k * G t i j).trace +
        ⟪V t j, V t k⟫_ℝ * (G t i k - G t i j * G t k j).trace := fun k ↦ by
    have hmulG : G t i k * G t k j = G t i j := by
      dsimp [G]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U t k)ᵀ,
        mul_eq_one_comm.1 (so_orth (hs k).1), Matrix.one_mul]
    have hlhs1 := trace_sub_mul_sq_ge_haRyoo (hGo i k) (hGo k j)
    have hlhs2 := trace_sub_mul_sq_ge_haRyoo_right (hGo i k) (hGo k j)
    rw [hmulG, hy_eq i k, hy_eq k j, hy_eq i j] at hlhs1 hlhs2
    have h1nn : 0 ≤ (‖U t i - U t j‖ ^ 2 - ‖U t k - U t j‖ ^ 2) +
        (1 - ‖U t i - U t j‖ ^ 2 / 2) * ‖U t i - U t k‖ ^ 2 := by
      have := hmaxU k j; have : 0 ≤ ‖U t i - U t k‖ ^ 2 := sq_nonneg _; nlinarith
    have h2nn : 0 ≤ (‖U t i - U t j‖ ^ 2 - ‖U t i - U t k‖ ^ 2) +
        (1 - ‖U t i - U t j‖ ^ 2 / 2) * ‖U t k - U t j‖ ^ 2 := by
      have := hmaxU i k; have : 0 ≤ ‖U t k - U t j‖ ^ 2 := sq_nonneg _; nlinarith
    have hVik : (d₂ : ℝ) - BV / 2 ≤ ⟪V t i, V t k⟫_ℝ := by
      rw [real_inner_eq_dim_sub_half_norm_sq (so_orth (hs i).2) (so_orth (hs k).2)]
      linarith [hBV i k]
    have hVjk : (d₂ : ℝ) - BV / 2 ≤ ⟪V t j, V t k⟫_ℝ := by
      rw [real_inner_eq_dim_sub_half_norm_sq (so_orth (hs j).2) (so_orth (hs k).2)]
      linarith [hBV j k]
    have hm1 := (mul_le_mul_of_nonneg_right hVik h1nn).trans
      (mul_le_mul_of_nonneg_left hlhs1 (hdV.trans hVik))
    have hm2 := (mul_le_mul_of_nonneg_right hVjk h2nn).trans
      (mul_le_mul_of_nonneg_left hlhs2 (hdV.trans hVjk))
    have hsq_sum : ‖U t i - U t k‖ ^ 2 + ‖U t k - U t j‖ ^ 2 ≤ 2 * ‖U t i - U t j‖ ^ 2 := by
      linarith [hmaxU i k, hmaxU k j]
    have h2y : 0 ≤ ((d₂ : ℝ) - BV / 2) * (‖U t i - U t j‖ ^ 2 / 2) := mul_nonneg hdV (by positivity)
    have hcomb := mul_le_mul_of_nonneg_left hsq_sum h2y; nlinarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun k _ ↦ hk_term k
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * κ / (N : ℝ))
  have hsimp : (2 * κ / (N : ℝ)) * ((N : ℝ) * (((d₂ : ℝ) - BV / 2) *
      (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2)) =
      2 * κ * ((d₂ : ℝ) - BV / 2) * (2 - ‖U t i - U t j‖ ^ 2) * ‖U t i - U t j‖ ^ 2 := by
    field_simp [hN_pos.ne']
  linarith

private lemma realDoubleMatrix_lt_two_invariant {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : matRealDiam hN U₀ < Real.sqrt 2) (hV₀ : matRealDiam hN V₀ < Real.sqrt 2)
    (hsol : IsRealDoubleMatrixSol κ (fun _ ↦ A) (fun _ ↦ B) U₀ V₀ U V) :
    ∀ t ≥ 0, (∀ p q, ‖U t p - U t q‖ ^ 2 < 2) ∧ (∀ p q, ‖V t p - V t q‖ ^ 2 < 2) := by
  let f : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => ‖U t p.1 - U t p.2‖ ^ 2 | .inr p, t => ‖V t p.1 - V t p.2‖ ^ 2
  let f' : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ → ℝ
    | .inl p, t => -(2 * κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪V t p.1, V t k⟫_ℝ *
            (U t k * (U t p.2)ᵀ - U t p.1 * (U t k)ᵀ * (U t p.1 * (U t p.2)ᵀ)).trace +
         ⟪V t p.2, V t k⟫_ℝ *
            (U t p.1 * (U t k)ᵀ - U t p.1 * (U t p.2)ᵀ * (U t k * (U t p.2)ᵀ)).trace)
    | .inr p, t => -(2 * κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪U t p.1, U t k⟫_ℝ *
            (V t k * (V t p.2)ᵀ - V t p.1 * (V t k)ᵀ * (V t p.1 * (V t p.2)ᵀ)).trace +
         ⟪U t p.2, U t k⟫_ℝ *
            (V t p.1 * (V t k)ᵀ - V t p.1 * (V t p.2)ᵀ * (V t k * (V t p.2)ᵀ)).trace)
  have hcont : ∀ c, ContinuousOn (f c) (Ici 0) := fun c ↦ by
    rcases c with ⟨p, q⟩ | ⟨p, q⟩ <;> exact Continuous.continuousOn <| Continuous.pow
      (continuous_iff_continuousAt.2 fun s ↦ by
        first
        | exact (hsol.2.2.2.2.2.2.1 s p).continuousAt.sub (hsol.2.2.2.2.2.2.1 s q).continuousAt
        | exact (hsol.2.2.2.2.2.2.2 s p).continuousAt.sub
            (hsol.2.2.2.2.2.2.2 s q).continuousAt).norm 2
  have hderiv : ∀ c, ∀ t > 0, HasDerivAt (f c) (f' c t) t := fun c t _ ↦ by
    rcases c with ⟨p, q⟩ | ⟨p, q⟩
    · have hd := realDiamSq_hasDerivAt hsol p q t
      simp only [sub_self, Matrix.trace_zero, mul_zero, zero_sub] at hd
      simpa only [f, f', neg_mul] using hd
    · have hd := realDiamSq_hasDerivAt hsol.symm p q t
      simp only [sub_self, Matrix.trace_zero, mul_zero, zero_sub] at hd
      simpa only [f, f', neg_mul] using hd
  have hf0 : ∀ c, f c 0 < 2 := fun c ↦ by
    rcases c with ⟨p, q⟩ | ⟨p, q⟩
    · simp only [f, hsol.2.2.2.2.1 p, hsol.2.2.2.2.1 q]
      calc ‖U₀ p - U₀ q‖ ^ 2 ≤ matRealDiam hN U₀ ^ 2 := by
            gcongr; exact norm_sub_le_matRealDiam hN U₀ p q
        _ < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [matRealDiam_nonneg hN U₀]) hU₀
        _ = 2 := Real.sq_sqrt zero_le_two
    · simp only [f, hsol.2.2.2.2.2.1 p, hsol.2.2.2.2.2.1 q]
      calc ‖V₀ p - V₀ q‖ ^ 2 ≤ matRealDiam hN V₀ ^ 2 := by
            gcongr; exact norm_sub_le_matRealDiam hN V₀ p q
        _ < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [matRealDiam_nonneg hN V₀]) hV₀
        _ = 2 := Real.sq_sqrt zero_le_two
  have hneg_step : ∀ {da db : ℕ} (hd : 2 ≤ db)
      {X : Fin N → Matrix (Fin da) (Fin da) ℝ} {Y : Fin N → Matrix (Fin db) (Fin db) ℝ}
      (hX : ∀ p, X p * (X p)ᵀ = 1) (hY : ∀ p, Y p * (Y p)ᵀ = 1)
      (hX_le : ∀ p q, ‖X p - X q‖ ^ 2 ≤ 2) (hY_le : ∀ p q, ‖Y p - Y q‖ ^ 2 ≤ 2)
      {i j : Fin N} (hij : ‖X i - X j‖ ^ 2 = 2),
      -(2 * κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪Y i, Y k⟫_ℝ * (X k * (X j)ᵀ - X i * (X k)ᵀ * (X i * (X j)ᵀ)).trace +
         ⟪Y j, Y k⟫_ℝ * (X i * (X k)ᵀ - X i * (X j)ᵀ * (X k * (X j)ᵀ)).trace) < 0 := by
    intro da db hd X Y hX hY hX_le hY_le i j hij
    let G : Fin N → Fin N → Matrix (Fin da) (Fin da) ℝ := fun p q ↦ X p * (X q)ᵀ
    have hGo : ∀ p q, G p q * (G p q)ᵀ = 1 := fun p q ↦ orth_mul_transpose (hX p) (hX q)
    have hy_eq : ∀ p q, ‖(1 : Matrix (Fin da) (Fin da) ℝ) - G p q‖ ^ 2 = ‖X p - X q‖ ^ 2 :=
      fun p q ↦ by rw [frobenius_norm_sub_eq_one_sub_mul_transpose (X p) (hX q)]
    have hYge : ∀ p q, 1 ≤ ⟪Y p, Y q⟫_ℝ := fun p q ↦ by
      rw [real_inner_eq_dim_sub_half_norm_sq (hY p) (hY q)]
      have : (2 : ℝ) ≤ db := by exact_mod_cast hd
      linarith [hY_le p q]
    have hterm_nn : ∀ k : Fin N, 0 ≤
        ⟪Y i, Y k⟫_ℝ * (G k j - G i k * G i j).trace +
        ⟪Y j, Y k⟫_ℝ * (G i k - G i j * G k j).trace := fun k ↦ by
      have hmulG : G i k * G k j = G i j := by
        dsimp [G]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X k)ᵀ, mul_eq_one_comm.1 (hX k),
          Matrix.one_mul]
      have hl1 := trace_sub_mul_sq_ge_haRyoo (hGo i k) (hGo k j)
      have hl2 := trace_sub_mul_sq_ge_haRyoo_right (hGo i k) (hGo k j)
      rw [hmulG, hy_eq i k, hy_eq k j, hy_eq i j, hij] at hl1 hl2
      exact add_nonneg (mul_nonneg (by linarith [hYge i k]) (by linarith [hX_le k j]))
        (mul_nonneg (by linarith [hYge j k]) (by linarith [hX_le i k]))
    have hi_pos : 2 ≤
        ⟪Y i, Y i⟫_ℝ * (G i j - G i i * G i j).trace +
        ⟪Y j, Y i⟫_ℝ * (G i i - G i j * G i j).trace := by
      have hmulG : G i i * G i j = G i j := by
        dsimp [G]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X i)ᵀ, mul_eq_one_comm.1 (hX i),
          Matrix.one_mul]
      have hl1 := trace_sub_mul_sq_ge_haRyoo (hGo i i) (hGo i j)
      have hl2 := trace_sub_mul_sq_ge_haRyoo_right (hGo i i) (hGo i j)
      have h0 : ‖X i - X i‖ ^ 2 = 0 := by simp
      rw [hmulG, hy_eq i i, hy_eq i j, hij, h0] at hl1 hl2; nlinarith [hYge i i, hYge j i]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos two_pos hκ) (Nat.cast_pos.2 hN)))
      (Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨i, Finset.mem_univ i, by linarith⟩)
  have hmax : ∀ t > 0, ∀ c, (∀ c', f c' t ≤ 2) → f c t = 2 → f' c t < 0 := fun t _ c hle heq ↦ by
    have hs := hsol.mem_specialOrthogonalGroup t
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · exact hneg_step hd₂ (fun p ↦ so_orth (hs p).1) (fun p ↦ so_orth (hs p).2)
        (fun p q ↦ hle (.inl (p, q))) (fun p q ↦ hle (.inr (p, q))) heq
    · exact hneg_step hd₁ (fun p ↦ so_orth (hs p).2) (fun p ↦ so_orth (hs p).1)
        (fun p q ↦ hle (.inr (p, q))) (fun p q ↦ hle (.inl (p, q))) heq
  have hinv := forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 hmax
  exact fun t ht ↦ ⟨fun p q ↦ hinv t ht (.inl (p, q)), fun p q ↦ hinv t ht (.inr (p, q))⟩

/-- Repaired complete aggregation for the homogeneous `SO(d₁) × SO(d₂)` double matrix model:
when `0 < N`, `2 ≤ d₁, d₂`, `0 < κ`, `A_j = A` and `B_j = B` are skew-symmetric, and both initial
diameters are strictly below `√2`, all pairwise differences decay exponentially to `0` and
`matRealLyap` tends to `0`. -/
theorem realDoubleMatrix_complete_aggregation {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hU₀ : matRealDiam hN U₀ < Real.sqrt 2) (hV₀ : matRealDiam hN V₀ < Real.sqrt 2)
    (hsol : IsRealDoubleMatrixSol κ (fun _ ↦ A) (fun _ ↦ B) U₀ V₀ U V) :
    (∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j,
      ‖U t i - U t j‖ ≤ C * Real.exp (-lam * t) ∧
      ‖V t i - V t j‖ ≤ C * Real.exp (-lam * t)) ∧
    Tendsto (fun t ↦ matRealLyap hN (U t) (V t)) atTop (𝓝 0) := by
  have hinv := realDoubleMatrix_lt_two_invariant hN hd₁ hd₂ hκ hU₀ hV₀ hsol
  have hexp_one : ∀ {da db : ℕ} (hd : 2 ≤ db)
      {M₁ : Matrix (Fin da) (Fin da) ℝ} {M₂ : Matrix (Fin db) (Fin db) ℝ}
      {X₀ : Fin N → Matrix (Fin da) (Fin da) ℝ} {Y₀ : Fin N → Matrix (Fin db) (Fin db) ℝ}
      {X : ℝ → Fin N → Matrix (Fin da) (Fin da) ℝ}
      {Y : ℝ → Fin N → Matrix (Fin db) (Fin db) ℝ}
      (hX₀ : matRealDiam hN X₀ < Real.sqrt 2)
      (hXY : IsRealDoubleMatrixSol κ (fun _ ↦ M₁) (fun _ ↦ M₂) X₀ Y₀ X Y)
      (hY_lt : ∀ t ≥ 0, ∀ p q, ‖Y t p - Y t q‖ ^ 2 < 2),
      ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j, ‖X t i - X t j‖ ≤ C * Real.exp (-lam * t) := by
    intro da db hd M₁ M₂ X₀ Y₀ X Y hX₀ hXY hY_lt
    let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
    let M0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ ‖X 0 p.1 - X 0 p.2‖ ^ 2
    have hM0_lt : M0 < 2 := (Finset.sup'_lt_iff _).2 fun p _ ↦ by
      rw [hXY.2.2.2.2.1 p.1, hXY.2.2.2.2.1 p.2]
      calc ‖X₀ p.1 - X₀ p.2‖ ^ 2 ≤ matRealDiam hN X₀ ^ 2 := by
            gcongr; exact norm_sub_le_matRealDiam hN X₀ p.1 p.2
        _ < (Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith [matRealDiam_nonneg hN X₀]) hX₀
        _ = 2 := Real.sq_sqrt zero_le_two
    have hM0_nn : 0 ≤ M0 := (sq_nonneg _).trans
      (Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X 0 p.1 - X 0 p.2‖ ^ 2) (Finset.mem_univ p₀))
    let B : ℝ := (M0 + 2) / 2
    have hB_pos : 0 < B := by dsimp [B]; linarith
    have hM0_B : M0 < B := by dsimp [B]; linarith
    have hB_lt : B < 2 := by dsimp [B]; linarith
    let f : Fin N × Fin N → ℝ → ℝ := fun p t ↦ ‖X t p.1 - X t p.2‖ ^ 2
    let f' : Fin N × Fin N → ℝ → ℝ := fun p t ↦ -(2 * κ / (N : ℝ)) * ∑ k : Fin N,
      (⟪Y t p.1, Y t k⟫_ℝ *
          (X t k * (X t p.2)ᵀ - X t p.1 * (X t k)ᵀ * (X t p.1 * (X t p.2)ᵀ)).trace +
       ⟪Y t p.2, Y t k⟫_ℝ *
          (X t p.1 * (X t k)ᵀ - X t p.1 * (X t p.2)ᵀ * (X t k * (X t p.2)ᵀ)).trace)
    let a : ℝ := 2 * κ * ((db : ℝ) - 1) * (2 - B)
    have hdb : (2 : ℝ) ≤ db := by exact_mod_cast hd
    have ha : 0 < a := mul_pos (mul_pos (mul_pos two_pos hκ) (by linarith)) (by linarith)
    have hcont : ∀ p, ContinuousOn (f p) (Ici 0) := fun p ↦ Continuous.continuousOn <|
      Continuous.pow (continuous_iff_continuousAt.2 fun s ↦
        (hXY.2.2.2.2.2.2.1 s p.1).continuousAt.sub
          (hXY.2.2.2.2.2.2.1 s p.2).continuousAt).norm 2
    have hderiv : ∀ p, ∀ t > 0, HasDerivAt (f p) (f' p t) t := fun p t _ ↦ by
      have hd0 := realDiamSq_hasDerivAt hXY p.1 p.2 t
      simp only [sub_self, Matrix.trace_zero, mul_zero, zero_sub] at hd0
      simpa only [f, f', neg_mul] using hd0
    have hf0 : ∀ p, f p 0 < B := fun p ↦
      (Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖X 0 q.1 - X 0 q.2‖ ^ 2)
        (Finset.mem_univ p)).trans_lt hM0_B
    have hB_inv : ∀ t ≥ 0, ∀ p : Fin N × Fin N, f p t < B :=
      forall_lt_of_hasDerivAt_at_max_Ici hcont hderiv hf0 fun t ht p hle heq ↦ by
        have hmaxX : ∀ r s, ‖X t r - X t s‖ ^ 2 ≤ ‖X t p.1 - X t p.2‖ ^ 2 :=
          fun r s ↦ (hle (r, s)).trans_eq heq.symm
        have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hXY
          (fun r s ↦ (hY_lt t ht.le r s).le) (by linarith) hmaxX ((hle p).trans hB_lt.le)
        simp only [sub_self, norm_zero, mul_zero, zero_sub] at hd_est
        have h2_eq : (db : ℝ) - 2 / 2 = (db : ℝ) - 1 := by ring
        rw [h2_eq] at hd_est
        have hfp : ‖X t p.1 - X t p.2‖ ^ 2 = B := heq
        rw [hfp] at hd_est
        have hd_est' : f' p t ≤ -(2 * κ * ((db : ℝ) - 1) * (2 - B) * B) := by
          simpa only [f', neg_mul, Matrix.trace_zero, mul_zero, zero_sub] using hd_est
        exact hd_est'.trans_lt (neg_neg_of_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hκ)
          (by linarith)) (by linarith)) hB_pos))
    have hmax : ∀ t > 0, ∀ p : Fin N × Fin N,
        f p t = Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ (fun q ↦ f q t) →
        f' p t ≤ -a * f p t + 0 := fun t ht p hp_max ↦ by
      rw [add_zero]
      have hmaxX : ∀ r s, ‖X t r - X t s‖ ^ 2 ≤ ‖X t p.1 - X t p.2‖ ^ 2 := fun r s ↦ by
        change f (r, s) t ≤ f p t; rw [hp_max]
        exact Finset.le_sup' (fun q ↦ f q t) (Finset.mem_univ (r, s))
      have hf_B : ‖X t p.1 - X t p.2‖ ^ 2 ≤ B := (hB_inv t ht.le p).le
      have hd_est := realDiamSq_deriv_le_at_max hN hκ.le hXY
        (fun r s ↦ (hY_lt t ht.le r s).le) (by linarith) hmaxX (hf_B.trans hB_lt.le)
      simp only [sub_self, norm_zero, mul_zero, zero_sub] at hd_est
      have h2_eq : (db : ℝ) - 2 / 2 = (db : ℝ) - 1 := by ring
      rw [h2_eq] at hd_est
      have hmin : a * ‖X t p.1 - X t p.2‖ ^ 2 ≤
          2 * κ * ((db : ℝ) - 1) * (2 - ‖X t p.1 - X t p.2‖ ^ 2) * ‖X t p.1 - X t p.2‖ ^ 2 := by
        dsimp [a]
        have h1 : 2 - B ≤ 2 - ‖X t p.1 - X t p.2‖ ^ 2 := by linarith
        have h2 : 0 ≤ 2 * κ * ((db : ℝ) - 1) :=
          mul_nonneg (mul_nonneg two_pos.le hκ.le) (by linarith)
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2)
          (sq_nonneg ‖X t p.1 - X t p.2‖)
        nlinarith
      have hd_est' : f' p t ≤ -(2 * κ * ((db : ℝ) - 1) *
          (2 - ‖X t p.1 - X t p.2‖ ^ 2) * ‖X t p.1 - X t p.2‖ ^ 2) := by
        simpa only [f', neg_mul, Matrix.trace_zero, mul_zero, zero_sub] using hd_est
      exact hd_est'.trans (by dsimp [f]; linarith)
    have hexp := @forall_le_exp_of_hasDerivAt_at_max (Fin N × Fin N) _ ⟨p₀⟩ f f' a 0 ha
      hcont hderiv hmax
    refine ⟨Real.sqrt (M0 + 1), Real.sqrt_pos.2 (by linarith), a / 2, half_pos ha,
      fun t ht i j ↦ ?_⟩
    have hle_t := hexp t ht (i, j); simp only [zero_div, zero_mul, add_zero] at hle_t
    have hsq_le : ‖X t i - X t j‖ ^ 2 ≤ (Real.sqrt (M0 + 1) * Real.exp (-(a / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul,
        show (2 : ℕ) * (-(a / 2) * t) = -a * t by push_cast; ring]
      exact hle_t.trans (mul_le_mul_of_nonneg_right (by change M0 ≤ M0 + 1; linarith)
        (Real.exp_nonneg _))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_le
  obtain ⟨CU, hCU, lamU, hlamU, hU_exp⟩ :=
    hexp_one hd₂ hU₀ hsol (fun t ht ↦ (hinv t ht).2)
  obtain ⟨CV, hCV, lamV, hlamV, hV_exp⟩ :=
    hexp_one hd₁ hV₀ hsol.symm (fun t ht ↦ (hinv t ht).1)
  refine ⟨⟨max CU CV, lt_max_of_lt_left hCU, min lamU lamV, lt_min hlamU hlamV,
    fun t ht i j ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact (hU_exp t ht i j).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht))
      (Real.exp_nonneg _) (le_trans hCU.le (le_max_left _ _)))
  · exact (hV_exp t ht i j).trans (mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht))
      (Real.exp_nonneg _) (le_trans hCV.le (le_max_right _ _)))
  · have hbound : ∀ t ≥ 0, 0 ≤ matRealLyap hN (U t) (V t) ∧
        matRealLyap hN (U t) (V t) ≤
          (CU * Real.exp (-lamU * t) + CV * Real.exp (-lamV * t)) +
            ((CU * Real.exp (-lamU * t)) ^ 2 / 2 + (CV * Real.exp (-lamV * t)) ^ 2 / 2) := by
      intro t ht; have hs := hsol.mem_specialOrthogonalGroup t
      have hdU : matRealDiam hN (U t) ≤ CU * Real.exp (-lamU * t) :=
        Finset.sup'_le _ _ fun p _ ↦ hU_exp t ht p.1 p.2
      have hdV : matRealDiam hN (V t) ≤ CV * Real.exp (-lamV * t) :=
        Finset.sup'_le _ _ fun p _ ↦ hV_exp t ht p.1 p.2
      rw [matRealLyap_def, matRealGap_eq_half_matRealDiam_sq hN fun p ↦ so_orth (hs p).1,
        matRealGap_eq_half_matRealDiam_sq hN fun p ↦ so_orth (hs p).2]
      refine ⟨add_nonneg (add_nonneg (add_nonneg (matRealDiam_nonneg hN (U t))
        (matRealDiam_nonneg hN (V t))) (div_nonneg (sq_nonneg _) zero_le_two))
        (div_nonneg (sq_nonneg _) zero_le_two), ?_⟩
      have hsqU : matRealDiam hN (U t) ^ 2 / 2 ≤ (CU * Real.exp (-lamU * t)) ^ 2 / 2 := by
        have := matRealDiam_nonneg hN (U t); gcongr
      have hsqV : matRealDiam hN (V t) ^ 2 / 2 ≤ (CV * Real.exp (-lamV * t)) ^ 2 / 2 := by
        have := matRealDiam_nonneg hN (V t); gcongr
      linarith
    have h1 : Tendsto (fun t ↦ CU * Real.exp (-lamU * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hlamU))).const_mul CU
    have h2 : Tendsto (fun t ↦ CV * Real.exp (-lamV * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hlamV))).const_mul CV
    have hlim_rhs : Tendsto (fun t ↦
        (CU * Real.exp (-lamU * t) + CV * Real.exp (-lamV * t)) +
          ((CU * Real.exp (-lamU * t)) ^ 2 / 2 + (CV * Real.exp (-lamV * t)) ^ 2 / 2))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (0 + 0) + (0 ^ 2 / 2 + 0 ^ 2 / 2) by ring]
      exact (h1.add h2).add ((h1.pow 2 |>.div_const 2).add (h2.pow 2 |>.div_const 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (eventually_atTop.2 ⟨0, fun t ht ↦ (hbound t ht).1⟩)
      (eventually_atTop.2 ⟨0, fun t ht ↦ (hbound t ht).2⟩)

/-- Corollary of `realDoubleMatrix_complete_aggregation` under the `prop23Threshold` initial
Lyapunov bound on `SO(d₁) × SO(d₂)` when `d₁ ≥ d₂ > 4 √d₁`. -/
theorem realDoubleMatrix_complete_aggregation_of_lyap {N d₁ d₂ : ℕ} (hN : 0 < N)
    (hd₁₂ : d₂ ≤ d₁) (hd₂_gt : 4 * Real.sqrt (d₁ : ℝ) < (d₂ : ℝ))
    {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d₁) (Fin d₁) ℝ} {B : Matrix (Fin d₂) (Fin d₂) ℝ}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hL₀ : matRealLyap hN U₀ V₀ < prop23Threshold d₁ d₂)
    (hsol : IsRealDoubleMatrixSol κ (fun _ ↦ A) (fun _ ↦ B) U₀ V₀ U V) :
    (∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j,
      ‖U t i - U t j‖ ≤ C * Real.exp (-lam * t) ∧
      ‖V t i - V t j‖ ≤ C * Real.exp (-lam * t)) ∧
    Tendsto (fun t ↦ matRealLyap hN (U t) (V t)) atTop (𝓝 0) := by
  have hd₁_pos : 0 < d₁ := by
    by_contra h0; have : d₁ = 0 := by omega
    subst this; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero] at hd₂_gt
    have : (d₂ : ℝ) ≤ 0 := by exact_mod_cast hd₁₂
    linarith
  have hd₂ : 2 ≤ d₂ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (d₁ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd₁_pos)
    have : (4 : ℕ) < d₂ := by exact_mod_cast (by linarith : (4 : ℝ) < d₂)
    omega
  have hthr := prop23Threshold_lt_half hd₁₂ hd₂_gt
  have hhalf : (1 / 2 : ℝ) < Real.sqrt 2 := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hU₀ : matRealDiam hN U₀ < Real.sqrt 2 := by
    rw [matRealLyap_def] at hL₀
    linarith [matRealDiam_nonneg hN V₀, matRealGap_nonneg hN U₀, matRealGap_nonneg hN V₀]
  have hV₀ : matRealDiam hN V₀ < Real.sqrt 2 := by
    rw [matRealLyap_def] at hL₀
    linarith [matRealDiam_nonneg hN U₀, matRealGap_nonneg hN U₀, matRealGap_nonneg hN V₀]
  exact realDoubleMatrix_complete_aggregation hN (hd₂.trans hd₁₂) hd₂ hκ hU₀ hV₀ hsol

/-- Non-degenerate witness (`N = 2, d₁ = 2, d₂ = 3, κ = 1`, `A ≠ 0`, `B ≠ 0`, `U₀ 0 ≠ U₀ 1`)
for `realDoubleMatrix_complete_aggregation`. -/
theorem realDoubleMatrix_complete_aggregation_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
      (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (V₀ : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (V : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ U₀ 0 ≠ U₀ 1 ∧
      IsRealDoubleMatrixSol (1 : ℝ) (fun _ ↦ A) (fun _ ↦ B) U₀ V₀ U V ∧
      (∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j,
        ‖U t i - U t j‖ ≤ C * Real.exp (-lam * t) ∧
        ‖V t i - V t j‖ ≤ C * Real.exp (-lam * t)) ∧
      Tendsto (fun t ↦ matRealLyap (by decide : 0 < 2) (U t) (V t)) atTop (𝓝 0) := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, rot2 (1 / 4)]
  let V₀ : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  obtain ⟨⟨U, V⟩, hsol, -⟩ := existsUnique_realDoubleMatrixSol (N := 2) (1 : ℝ)
    (fun _ ↦ skewJ2) (fun _ ↦ B) (fun _ ↦ skewJ2_transpose)
    (fun _ ↦ by ext i k; fin_cases i <;> fin_cases k <;> simp [B]) (U₀ := U₀) (V₀ := V₀)
    (fun j ↦ by fin_cases j <;> · first | exact one_mem _ | exact rot2_mem_so2 _)
    (fun _ ↦ one_mem _)
  dsimp only at hsol
  have hU₀_diam : matRealDiam (by decide : 0 < 2) U₀ < Real.sqrt 2 := by
    have hsq_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 (1 / 4)‖ ^ 2 < 2 := by
      have ho := so_orth (rot2_mem_so2 (1 / 4))
      rw [frobenius_norm_sub_eq_one_sub_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ) ho,
        Matrix.one_mul, frobenius_norm_one_sub_sq (mul_eq_one_comm.1 ho), Fintype.card_fin,
        Matrix.trace_transpose]
      have htr : (rot2 (1 / 4)).trace = 2 * Real.cos (1 / 4) := by
        simp [Matrix.trace, Fin.sum_univ_two]; ring
      have hsin_le := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hsin_nn : 0 ≤ Real.sin (1 / 4) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
      have hcs := Real.cos_sq_add_sin_sq (1 / 4)
      have hsq : Real.sin (1 / 4) ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      have hcos_nn : 0 ≤ Real.cos (1 / 4) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      have hcos_gt : 3 / 4 < Real.cos (1 / 4) := by nlinarith
      rw [htr]; push_cast; linarith
    have hrt : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 (1 / 4)‖ < Real.sqrt 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
        (hsq_le.trans_eq (Real.sq_sqrt zero_le_two).symm)
    refine (Finset.sup'_lt_iff _).2 fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [U₀, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
      norm_sub_rev (rot2 (1 / 4)) 1, hrt, Real.sqrt_pos.2 zero_lt_two]
  have hV₀_diam : matRealDiam (by decide : 0 < 2) V₀ < Real.sqrt 2 := by
    rw [matRealDiam_const]; exact Real.sqrt_pos.2 zero_lt_two
  have hA_ne : skewJ2 ≠ 0 := fun h ↦ by have := congr_fun (congr_fun h 0) 1; simp at this
  have hB_ne : B ≠ 0 := fun h ↦ by have := congr_fun (congr_fun h 0) 1; simp [B] at this
  have hU₀_ne : U₀ 0 ≠ U₀ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [U₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne
      (by decide : (0 : Fin 2) ≠ 1), rot2_apply] at h01
    have := Real.sin_pos_of_pos_of_lt_pi
      (by norm_num : (0 : ℝ) < 1 / 4) (by linarith [Real.two_le_pi])
    linarith
  obtain ⟨h1, h2⟩ := realDoubleMatrix_complete_aggregation (by decide : 0 < 2) le_rfl (by decide)
    zero_lt_one (A := skewJ2) (B := B) (U₀ := U₀) (V₀ := V₀) hU₀_diam hV₀_diam hsol
  exact ⟨skewJ2, B, U₀, V₀, U, V, hA_ne, hB_ne, hU₀_ne, hsol, h1, h2⟩

end RealEstimatesAndProp23

end Papers.arxiv_2112_14272

end

end
