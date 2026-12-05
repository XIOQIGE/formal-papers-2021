module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2103_03613.AlgorithmLP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Section 4 (Part II): Sensitivity Jacobian, IFT, Persistence, Fast Step LP, and Verification

Formalizes the second half of Section 4 of Kousoulidis and Forni, *Polyhedral Lyapunov Functions
with Fixed Complexity* (`arXiv:2103.03613v1`), under standard Lean axioms:

1. **Constraint gradient and Implicit Function Theorem**: `gradConstraintMat A M` (`Ĝ`),
   Kronecker identity `gradConstraintMat A M *ᵥ V.vec = Sum.elim (V * M - A * V).vec 0`,
   `bfsJacobian` (`-B̂⁻¹ * Ĝ`), `basicVarImplicit`, and full `C^∞` / strict-Fréchet IFT
   differentiability of basic variables with respect to `V`.
2. **Directional BFS derivatives, persistence, and fast-step LP**: `bfsDirDerivX`,
   `bfsDirDerivEta`, `bfsDirDerivM`, proof that the BFS directional derivative satisfies the
   linearized rate equations, local neighborhood persistence of both invertibility and positivity
   (`HasZeroMemInterior` and BFS feasibility), compactness and attainment for the fast-step LP
   `IsFastStepFeasible`, and local strict increase of `contractingGap (V₀ + t • δV) A` whenever
   `0 < bfsDirDerivEta ... δV`.
3. **Iterative stability verification algorithm**: `verifyAlgorithmStep` and `verifyAlgorithm`,
   unconditional soundness `verifyAlgorithm_sound` (returned `some V` certifies `HasZeroMemInterior
   V`, `0 < contractingGap V A`, a Metzler certificate, `IsGeoContracting V A`, and uniform
   exponential decay of ODE trajectories), and exact behavior on contracting / non-contracting
   inputs.
4. **Non-vacuity and sharpness witnesses (`Fin 2`)**: concrete optimal BFS, feasible linearized
   step, and verification termination / `none` sharpness witnesses on `crossPolytopeMatrix`.

## Main declarations

- `gradConstraintMat`, `gradConstraintMat_mulVec_vec`,
  `sfMat_mulVec_sub_sfRhs_eq_gradConstraintMat_mulVec`, `bfsJacobian`, `basicVarImplicit`,
  `unvecMat`, `exists_implicitFunction_bfs`, `hasStrictFDerivAt_basicVarImplicit`.
- `bfsDirDerivX`, `bfsDirDerivEta`, `bfsDirDerivM`, `bfsDirDeriv_satisfies_linearized_eq`,
  `isBasicFeasibleSol_extendBasic_basicVarImplicit`,
  `exists_pos_forall_isBasicFeasibleSol_and_hasZeroMemInterior_add`.
- `IsFastStepFeasible`, `exists_optimal_fastStep`,
  `exists_pos_step_contractingGap_gt_of_bfsDirDerivEta_pos`.
- `verifyAlgorithmStep`, `verifyAlgorithm`, `verifyAlgorithm_sound`,
  `verifyAlgorithm_eq_some_of_isGeoContracting`,
  `verifyAlgorithm_eq_none_of_not_isGeoContracting_zero`.
- `exists_fin_two_algorithm_witness`, `verifyAlgorithm_crossPolytope_one_none`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`),
  Section ``:
  - ``, ``, ``,
    ``: `gradConstraintMat`, `gradConstraintMat_mulVec_vec`, `bfsJacobian`,
    `basicVarImplicit`, `exists_implicitFunction_bfs`, `hasStrictFDerivAt_basicVarImplicit`,
    `bfsDirDerivX`, `bfsDirDerivEta`, `bfsDirDerivM`, `bfsDirDeriv_satisfies_linearized_eq`.
  - ``: `IsFastStepFeasible`, `exists_optimal_fastStep`,
    `exists_pos_step_contractingGap_gt_of_bfsDirDerivEta_pos`.
  - ``: `verifyAlgorithmStep`, `verifyAlgorithm`,
    `verifyAlgorithm_sound`, `verifyAlgorithm_eq_some_of_isGeoContracting`,
    `verifyAlgorithm_eq_none_of_not_isGeoContracting_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Kronecker Matrix NNReal Pointwise Topology ContDiff

namespace Papers.arxiv_2103_03613

/-! ### 5. Sensitivity Jacobian, IFT, Persistence, Fast Step LP, and Verification -/

section SensitivityAndVerification

/-- Constraint gradient matrix `Ĝ(A, M)` stacking `Mᵀ ⊗ₖ I_n - I_m ⊗ₖ A` above `0`. -/
def gradConstraintMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (SfRow n m) (Fin m × Fin n) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl r' =>
        (Mᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) r' c
    | .inr _ => 0

/-- Evaluation of `gradConstraintMat` on upper rows. -/
@[simp, grind =]
theorem gradConstraintMat_inl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (r' c : Fin m × Fin n) : gradConstraintMat A M (.inl r') c =
      (Mᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) r' c :=
  rfl

/-- Evaluation of `gradConstraintMat` on lower column-sum rows vanishes. -/
@[simp, grind =]
theorem gradConstraintMat_inr {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) (c : Fin m × Fin n) :
    gradConstraintMat A M (.inr j) c = 0 :=
  rfl

/-- Kronecker action identity `gradConstraintMat A M *ᵥ V.vec = Sum.elim (V * M - A * V).vec 0`. -/
theorem gradConstraintMat_mulVec_vec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin m) ℝ) :
    gradConstraintMat A M *ᵥ V.vec = Sum.elim (V * M - A * V).vec (fun _ ↦ 0) := by
  have hkron :
      (Mᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) *ᵥ V.vec =
        (V * M - A * V).vec := by
    rw [Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
      Matrix.transpose_transpose, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
      Matrix.mul_one, Matrix.vec_sub]
  ext r; cases r with
  | inl r' => exact congrFun hkron r'
  | inr j => simp [Matrix.mulVec, dotProduct]

/-- Residual identity factoring `sfMat V *ᵥ x - sfRhs A V` as `gradConstraintMat A (sfExtractM x)
*ᵥ V.vec` whenever column sums equal `-sfExtractEta x`. -/
theorem sfMat_mulVec_sub_sfRhs_eq_gradConstraintMat_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin m) ℝ) {x : SfCol m → ℝ}
    (hsum : ∀ j : Fin m, (∑ i : Fin m, sfExtractM x i j) + sfExtractEta x = 0) :
    sfMat V *ᵥ x - sfRhs A V = gradConstraintMat A (sfExtractM x) *ᵥ V.vec := by
  rw [gradConstraintMat_mulVec_vec]; ext r; cases r <;>
    simp [sfMat_mulVec_inl, sfRhs_inl, sfMat_mulVec_inr, sfRhs_inr, Matrix.vec_sub, hsum]

/-- Implicit-function sensitivity Jacobian `-(basisMatrix (sfMat V) σ)⁻¹ * gradConstraintMat A M`
expressing `∇_{vec V} ŷ` along a fixed basis `σ`. -/
noncomputable def bfsJacobian {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (SfRow n m) (Fin m × Fin n) ℝ :=
  -(basisMatrix (sfMat V) σ)⁻¹ * gradConstraintMat A M

/-- Definitional unfolding of `bfsJacobian`. -/
theorem bfsJacobian_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    bfsJacobian A V σ M = -(basisMatrix (sfMat V) σ)⁻¹ * gradConstraintMat A M :=
  rfl

/-- Explicit basis-fixed implicit basic variables `(basisMatrix (sfMat V) σ)⁻¹ *ᵥ sfRhs A V`. -/
noncomputable def basicVarImplicit {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Finset (SfCol m)} (σ : SfRow n m ≃ B) (V : Matrix (Fin n) (Fin m) ℝ) :
    SfRow n m → ℝ :=
  (basisMatrix (sfMat V) σ)⁻¹ *ᵥ sfRhs A V

/-- Definitional unfolding of `basicVarImplicit`. -/
theorem basicVarImplicit_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : Finset (SfCol m)} (σ : SfRow n m ≃ B) (V : Matrix (Fin n) (Fin m) ℝ) :
    basicVarImplicit A σ V = (basisMatrix (sfMat V) σ)⁻¹ *ᵥ sfRhs A V :=
  rfl

/-- Inverse of `Matrix.vec`, reshaping `v : Fin m × Fin n → ℝ` into `Matrix (Fin n) (Fin m) ℝ`. -/
def unvecMat {n m : ℕ} (v : Fin m × Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional unfolding of `unvecMat`. -/
theorem unvecMat_def {n m : ℕ} (v : Fin m × Fin n → ℝ) :
    unvecMat v = Matrix.of fun i j ↦ v (j, i) :=
  rfl

/-- Entrywise evaluation of `unvecMat`. -/
@[simp, grind =]
theorem unvecMat_apply {n m : ℕ} (v : Fin m × Fin n → ℝ) (i : Fin n)
    (j : Fin m) : unvecMat v i j = v (j, i) :=
  rfl

/-- Left inverse `unvecMat V.vec = V`. -/
@[simp]
theorem unvecMat_vec {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : unvecMat V.vec = V :=
  rfl

/-- Right inverse `(unvecMat v).vec = v`. -/
@[simp]
theorem vec_unvecMat {n m : ℕ} (v : Fin m × Fin n → ℝ) : (unvecMat v).vec = v :=
  rfl

private def sfMatLin {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : Matrix (SfRow n m) (SfCol m) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (j, i), .inl (j', i') => if j = j' then V i i' else 0
    | .inl (j, i), .inr 0 => -V i j | _, _ => 0

private lemma sfMat_eq_sfMat0_add_sfMatLin {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    sfMat V = sfMat (0 : Matrix (Fin n) (Fin m) ℝ) + sfMatLin V := by
  ext r c; rcases r with ⟨j, i⟩ | j <;> rcases c with ⟨j', i'⟩ | k
  · simp only [Matrix.add_apply, sfMat_inl_inl_apply, sfMatLin, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  · fin_cases k <;> simp [sfMat_inl_inr_zero, sfMat_inl_inr_one, sfMat_inl_inr_two, sfMatLin]
  · simp only [Matrix.add_apply, sfMat_inr_inl_apply, sfMatLin, Matrix.of_apply, add_zero]
  · fin_cases k <;> simp [sfMat_inr_inr_zero, sfMat_inr_inr_one, sfMat_inr_inr_two, sfMatLin]

private lemma basisMatrix_sub_mulVec {n m : ℕ} {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (V W : Matrix (Fin n) (Fin m) ℝ) (y : SfRow n m → ℝ) :
    basisMatrix (sfMat V) σ *ᵥ y - basisMatrix (sfMat W) σ *ᵥ y =
      basisMatrix (sfMatLin (V - W)) σ *ᵥ y := by
  ext r; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, basisMatrix_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← sub_mul]; congr 1
  rw [sfMat_eq_sfMat0_add_sfMatLin V, sfMat_eq_sfMat0_add_sfMatLin W]
  simp only [Matrix.add_apply, add_sub_add_left_eq_sub]
  rcases r with ⟨j, i⟩ | j <;> rcases (σ c).1 with ⟨j', i'⟩ | k
  · simp [sfMatLin]; split_ifs <;> simp
  · fin_cases k <;> simp [sfMatLin]; ring
  · simp [sfMatLin]
  · fin_cases k <;> simp [sfMatLin]

private lemma norm_sfMatLin_entry_le {n m : ℕ} (dv : Fin m × Fin n → ℝ)
    (r : SfRow n m) (c : SfCol m) : ‖sfMatLin (unvecMat dv) r c‖ ≤ ‖dv‖ := by
  simp only [sfMatLin, Matrix.of_apply]; rcases r with ⟨j, i⟩ | j <;> rcases c with ⟨j', i'⟩ | k
  · by_cases h : j = j'
    · simp only [h, ↓reduceIte, unvecMat_apply]; exact norm_le_pi_norm dv (i', i)
    · simp [h]
  · fin_cases k <;> first | (simp; done) | (simpa using norm_le_pi_norm dv (j, i))
  · simp
  · fin_cases k <;> simp

private lemma norm_basisMatrix_sfMatLin_le {n m : ℕ} {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (dv : Fin m × Fin n → ℝ) (dy : SfRow n m → ℝ) :
    ‖basisMatrix (sfMatLin (unvecMat dv)) σ *ᵥ dy‖ ≤
      (Fintype.card (SfRow n m) : ℝ) * (‖dv‖ * ‖dy‖) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (norm_nonneg dv) (norm_nonneg dy)))]
  intro r; simp only [Matrix.mulVec, dotProduct, basisMatrix_apply]
  have hle : ∑ c : SfRow n m, ‖sfMatLin (unvecMat dv) r (σ c).1 * dy c‖ ≤
      ∑ _c : SfRow n m, ‖dv‖ * ‖dy‖ := Finset.sum_le_sum fun c _ ↦ by
    rw [norm_mul]; exact mul_le_mul (norm_sfMatLin_entry_le dv r (σ c).1) (norm_le_pi_norm dy c)
      (norm_nonneg _) (norm_nonneg _)
  exact (norm_sum_le _ _).trans (hle.trans (by simp))

private lemma contDiff_basisMatrix_apply {n m : ℕ} {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (r c : SfRow n m) :
    ContDiff ℝ ⊤ (fun v : Fin m × Fin n → ℝ ↦ basisMatrix (sfMat (unvecMat v)) σ r c) := by
  simp only [basisMatrix_apply]
  rcases r with ⟨j, i⟩ | j <;> rcases (σ c).1 with ⟨j', i'⟩ | k
  · simp only [sfMat_inl_inl_apply, unvecMat_apply]
    split_ifs
    · exact contDiff_apply ℝ (fun _ ↦ ℝ) (i', i)
    · exact contDiff_const
  · match k with
    | 0 =>
      simp only [sfMat_inl_inr_zero, unvecMat_apply]
      exact (contDiff_apply ℝ (fun _ ↦ ℝ) (j, i)).neg
    | 1 => simp only [sfMat_inl_inr_one]; exact contDiff_const
    | 2 => simp only [sfMat_inl_inr_two]; exact contDiff_const
  · simp only [sfMat_inr_inl_apply]; exact contDiff_const
  · match k with
    | 0 => simp only [sfMat_inr_inr_zero]; exact contDiff_const
    | 1 => simp only [sfMat_inr_inr_one]; exact contDiff_const
    | 2 => simp only [sfMat_inr_inr_two]; exact contDiff_const

/-- **Implicit Function Theorem for BFS Sensitivity**: around any BFS `(B, x₀)` of `sfMat V₀`,
there exists a `C^∞` implicit basic-variable map agreeing locally with `basicVarImplicit A σ` and
having strict Fréchet derivative `bfsJacobian A V₀ σ (sfExtractM x₀)` at `V₀.vec`. -/
theorem exists_implicitFunction_bfs {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V₀ : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {x₀ : SfCol m → ℝ} (hBFS : IsBasicFeasibleSol (sfMat V₀) (sfRhs A V₀) B x₀) :
    ∃ ψ : (Fin m × Fin n → ℝ) → (SfRow n m → ℝ), ψ V₀.vec = basicPart σ x₀ ∧
      (∀ᶠ v in 𝓝 V₀.vec, basisMatrix (sfMat (unvecMat v)) σ *ᵥ ψ v = sfRhs A (unvecMat v)) ∧
      (∀ᶠ v in 𝓝 V₀.vec, ψ v = basicVarImplicit A σ (unvecMat v)) ∧
      ContDiffAt ℝ ⊤ ψ V₀.vec ∧ HasStrictFDerivAt ψ
        (bfsJacobian A V₀ σ (sfExtractM x₀)).mulVecLin.toContinuousLinearMap V₀.vec := by
  let v₀ : Fin m × Fin n → ℝ := V₀.vec; let y₀ : SfRow n m → ℝ := basicPart σ x₀
  let M₀ : Matrix (Fin m) (Fin m) ℝ := sfExtractM x₀
  let F : (Fin m × Fin n → ℝ) × (SfRow n m → ℝ) → (SfRow n m → ℝ) :=
    fun p ↦ basisMatrix (sfMat (unvecMat p.1)) σ *ᵥ p.2 - sfRhs A (unvecMat p.1)
  have hF₀ : F (v₀, y₀) = 0 := by
    dsimp [F, v₀, y₀]; rw [hBFS.basisMatrix_mulVec_basicPart σ, sub_self]
  let B₀L : (SfRow n m → ℝ) →L[ℝ] (SfRow n m → ℝ) :=
    (basisMatrix (sfMat V₀) σ).mulVecLin.toContinuousLinearMap
  let G₀L : (Fin m × Fin n → ℝ) →L[ℝ] (SfRow n m → ℝ) :=
    (gradConstraintMat A M₀).mulVecLin.toContinuousLinearMap
  let F' : (Fin m × Fin n → ℝ) × (SfRow n m → ℝ) →L[ℝ] (SfRow n m → ℝ) :=
    G₀L.comp (ContinuousLinearMap.fst ℝ _ _) + B₀L.comp (ContinuousLinearMap.snd ℝ _ _)
  have hsum_x₀ : ∀ j : Fin m, (∑ i : Fin m, M₀ i j) + sfExtractEta x₀ = 0 := fun j ↦ by
    have hj := congrFun hBFS.isPrimalFeasible.mulVec_eq (.inr j)
    rwa [sfMat_mulVec_inr, sfRhs_inr] at hj
  have hV_y₀ : ∀ v, F (v, y₀) = G₀L v := fun v ↦ by
    dsimp [F, G₀L]; rw [← mulVec_extendBasic (sfMat (unvecMat v)) σ y₀,
      show extendBasic σ y₀ = x₀ from extendBasic_basicPart σ hBFS.2.2.1]
    exact sfMat_mulVec_sub_sfRhs_eq_gradConstraintMat_mulVec A (unvecMat v) hsum_x₀
  have hG_v₀ : G₀L v₀ = 0 := (hV_y₀ v₀).symm.trans hF₀
  have hF_contDiff : ContDiff ℝ ⊤ F := by
    rw [contDiff_pi]; intro r; refine (ContDiff.sum fun c _ ↦ ?_).sub ?_
    · exact ((contDiff_basisMatrix_apply σ r c).comp contDiff_fst).mul
        ((contDiff_apply ℝ (fun _ ↦ ℝ) c).comp contDiff_snd)
    · cases r with
      | inl ji =>
        simp only [sfRhs_inl, Matrix.vec, Matrix.mul_apply]
        exact ContDiff.sum fun k _ ↦
          contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) (ji.1, k)).comp contDiff_fst)
      | inr _ => simp only [sfRhs_inr]; exact contDiff_const
  have hF_fderiv : HasFDerivAt F F' (v₀, y₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    let C : ℝ := Fintype.card (SfRow n m); have hC0 : 0 ≤ C := Nat.cast_nonneg _
    intro ε hε; let δ : ℝ := if C = 0 then 1 else ε / C
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs with h
      · exact zero_lt_one
      · exact div_pos hε (lt_of_le_of_ne hC0 (Ne.symm h))
    filter_upwards [Metric.ball_mem_nhds (0 : (Fin m × Fin n → ℝ) × (SfRow n m → ℝ)) hδ] with h hh
    have hnorm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hrem : F ((v₀, y₀) + h) - F (v₀, y₀) - F' h =
        basisMatrix (sfMatLin (unvecMat h.1)) σ *ᵥ h.2 := by
      have hsplit : F (v₀ + h.1, y₀ + h.2) = F (v₀ + h.1, y₀) +
          (basisMatrix (sfMat (unvecMat (v₀ + h.1))) σ *ᵥ h.2) := by
        dsimp [F]; rw [Matrix.mulVec_add]; abel
      change F (v₀ + h.1, y₀ + h.2) - F (v₀, y₀) - F' h = _
      rw [hsplit, hV_y₀ (v₀ + h.1), hF₀, sub_zero, show F' h = G₀L h.1 + B₀L h.2 from rfl,
        map_add, hG_v₀, zero_add, add_sub_add_left_eq_sub]
      dsimp [B₀L]; rw [show unvecMat h.1 = unvecMat (v₀ + h.1) - V₀ by ext i j; simp [v₀]]
      exact basisMatrix_sub_mulVec σ (unvecMat (v₀ + h.1)) V₀ h.2
    rw [hrem]; refine (norm_basisMatrix_sfMatLin_le σ h.1 h.2).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul (norm_fst_le h) (norm_snd_le h)
        (norm_nonneg _) (norm_nonneg _)) hC0).trans ?_)
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hCzero : C = 0; · simp [hCzero, hε.le]
    · have hlt := mul_lt_mul_of_pos_left (by simpa [δ, hCzero] using hnorm)
        (lt_of_le_of_ne hC0 (Ne.symm hCzero))
      rw [mul_div_cancel₀ _ hCzero] at hlt; exact hlt.le
  have hdetB₀ : IsUnit (basisMatrix (sfMat V₀) σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hBFS.isUnit_basisMatrix σ)
  let B₀Equiv : (SfRow n m → ℝ) ≃L[ℝ] (SfRow n m → ℝ) :=
    { toLinearMap := (basisMatrix (sfMat V₀) σ).mulVecLin
      invFun := (basisMatrix (sfMat V₀) σ)⁻¹.mulVecLin
      left_inv := fun y ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB₀]
      right_inv := fun y ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetB₀]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  let T := fderiv ℝ F (v₀, y₀) ∘L ContinuousLinearMap.inr ℝ (Fin m × Fin n → ℝ) (SfRow n m → ℝ)
  have hT_eq : T = (B₀Equiv : (SfRow n m → ℝ) →L[ℝ] (SfRow n m → ℝ)) := by
    ext y; simp [T, hF_fderiv.fderiv, F', B₀Equiv, B₀L]
  have hinv₂ : T.IsInvertible := ⟨B₀Equiv, hT_eq.symm⟩
  have hcdf : ContDiffAt ℝ ⊤ F (v₀, y₀) := hF_contDiff.contDiffAt
  let ψ := hcdf.implicitFunction (by simp) hinv₂
  have hψ_eq : ∀ᶠ v in 𝓝 v₀, F (v, ψ v) = 0 := by
    filter_upwards [hcdf.eventually_apply_implicitFunction (by simp) hinv₂] with v hv
    simpa [hF₀] using hv
  have hψ_deriv : HasStrictFDerivAt ψ
      (bfsJacobian A V₀ σ M₀).mulVecLin.toContinuousLinearMap v₀ := by
    have hinv_apply : ∀ z, T.inverse z = B₀Equiv.symm z := fun z ↦ by
      have h1 : T (T.inverse z) = z := by simp [hinv₂]
      conv_lhs at h1 => arg 1; rw [hT_eq]
      exact B₀Equiv.injective (h1.trans (B₀Equiv.apply_symm_apply z).symm)
    refine (hcdf.hasStrictFDerivAt_implicitFunction (by simp) hinv₂).congr_fderiv ?_; ext dv i
    change -(T.inverse ((fderiv ℝ F (v₀, y₀)) (dv, 0))) i = (bfsJacobian A V₀ σ M₀ *ᵥ dv) i
    rw [hF_fderiv.fderiv, hinv_apply, show F' (dv, 0) = G₀L dv by simp [F', B₀L]]
    dsimp only [B₀Equiv, G₀L, bfsJacobian]
    change -((basisMatrix (sfMat V₀) σ)⁻¹ *ᵥ (gradConstraintMat A M₀ *ᵥ dv)) i =
      ((-(basisMatrix (sfMat V₀) σ)⁻¹ * gradConstraintMat A M₀) *ᵥ dv) i
    rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; rfl
  have hdet_open : ∀ᶠ v in 𝓝 v₀, (basisMatrix (sfMat (unvecMat v)) σ).det ≠ 0 :=
    (Continuous.matrix_det (continuous_matrix fun r c ↦
      (contDiff_basisMatrix_apply σ r c).continuous)).continuousAt.eventually_ne
        (by simpa [v₀] using hdetB₀.ne_zero)
  refine ⟨ψ, hcdf.implicitFunction_apply_self (by simp) hinv₂, ?_, ?_,
    hcdf.contDiffAt_implicitFunction (by simp) hinv₂, hψ_deriv⟩
  · filter_upwards [hψ_eq] with v hv; exact sub_eq_zero.mp hv
  · filter_upwards [hψ_eq, hdet_open] with v hv hdetv
    have hv_eq : basisMatrix (sfMat (unvecMat v)) σ *ᵥ ψ v = sfRhs A (unvecMat v) :=
      sub_eq_zero.mp hv
    calc ψ v = 1 *ᵥ ψ v := (Matrix.one_mulVec _).symm
      _ = ((basisMatrix (sfMat (unvecMat v)) σ)⁻¹ * basisMatrix (sfMat (unvecMat v)) σ) *ᵥ ψ v := by
          rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hdetv)]
      _ = basicVarImplicit A σ (unvecMat v) := by rw [← Matrix.mulVec_mulVec, hv_eq]; rfl

/-- Exact strict Fréchet differentiability and `C^∞` regularity of `basicVarImplicit A σ`
at `V₀.vec` for any BFS `(B, x₀)` of `sfMat V₀`. -/
theorem hasStrictFDerivAt_basicVarImplicit {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V₀ : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {x₀ : SfCol m → ℝ} (hBFS : IsBasicFeasibleSol (sfMat V₀) (sfRhs A V₀) B x₀) :
    HasStrictFDerivAt (fun v ↦ basicVarImplicit A σ (unvecMat v))
        (bfsJacobian A V₀ σ (sfExtractM x₀)).mulVecLin.toContinuousLinearMap V₀.vec ∧
      ContDiffAt ℝ ⊤ (fun v ↦ basicVarImplicit A σ (unvecMat v)) V₀.vec := by
  obtain ⟨ψ, -, -, hev, hcdf, hstrict⟩ := exists_implicitFunction_bfs A V₀ σ hBFS
  exact ⟨hstrict.congr_of_eventuallyEq hev,
    hcdf.congr_of_eventuallyEq (Filter.Eventually.mono hev fun _ h ↦ h.symm)⟩

/-- Directional derivative `(D_V x̂)(δV)` of the standard-form vector obtained by extending
`bfsJacobian A V σ M *ᵥ δV.vec` by `0` outside the basis `B`. -/
noncomputable def bfsDirDerivX {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) : SfCol m → ℝ :=
  extendBasic σ (bfsJacobian A V σ M *ᵥ δV.vec)

/-- Definitional unfolding of `bfsDirDerivX`. -/
theorem bfsDirDerivX_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) :
    bfsDirDerivX A V σ M δV = extendBasic σ (bfsJacobian A V σ M *ᵥ δV.vec) :=
  rfl

/-- Directional derivative `(D_V η)(δV)` extracted from `bfsDirDerivX`. -/
noncomputable def bfsDirDerivEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sfExtractEta (bfsDirDerivX A V σ M δV)

/-- Definitional unfolding of `bfsDirDerivEta`. -/
theorem bfsDirDerivEta_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) :
    bfsDirDerivEta A V σ M δV = sfExtractEta (bfsDirDerivX A V σ M δV) :=
  rfl

/-- Directional derivative `(D_V M)(δV)` extracted from `bfsDirDerivX`. -/
noncomputable def bfsDirDerivM {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  sfExtractM (bfsDirDerivX A V σ M δV)

/-- Definitional unfolding of `bfsDirDerivM`. -/
theorem bfsDirDerivM_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) :
    bfsDirDerivM A V σ M δV = sfExtractM (bfsDirDerivX A V σ M δV) :=
  rfl

/-- Nonbasic entries of `bfsDirDerivX` vanish. -/
@[simp]
theorem bfsDirDerivX_eq_zero_of_notMem {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) {c : SfCol m}
    (hc : c ∉ B) : bfsDirDerivX A V σ M δV c = 0 :=
  extendBasic_apply_notMem σ _ hc

/-- Basic entries of `bfsDirDerivX` equal the corresponding component of `bfsJacobian *ᵥ δV.vec`.
-/
@[simp]
theorem bfsDirDerivX_apply_basic {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) (j : SfRow n m) :
    bfsDirDerivX A V σ M δV (σ j).1 = (bfsJacobian A V σ M *ᵥ δV.vec) j :=
  extendBasic_apply_mem σ _ j

/-- Off-diagonal entries of `bfsDirDerivM` agree with the corresponding `P`-entries of
`bfsDirDerivX`. -/
@[simp]
theorem bfsDirDerivM_apply_ne {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) {i j : Fin m}
    (hij : i ≠ j) : bfsDirDerivM A V σ M δV i j = bfsDirDerivX A V σ M δV (.inl (j, i)) :=
  sfExtractM_apply_ne _ hij

private lemma continuous_bfsDirDerivX_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (c : SfCol m) :
    Continuous (fun δV ↦ bfsDirDerivX A V σ M δV c) := by
  by_cases hc : c ∈ B
  · simp only [bfsDirDerivX, extendBasic_apply, hc, ↓reduceDIte, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply_apply k.2 k.1)
  · simp only [bfsDirDerivX, extendBasic_apply, hc, ↓reduceDIte]; exact continuous_const

/-- Continuity of `δV ↦ bfsDirDerivEta A V σ M δV`. -/
theorem continuous_bfsDirDerivEta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) : Continuous (bfsDirDerivEta A V σ M) :=
  (continuous_bfsDirDerivX_apply A V σ M (.inr 1)).sub
    (continuous_bfsDirDerivX_apply A V σ M (.inr 2))

/-- Entrywise continuity of `δV ↦ bfsDirDerivM A V σ M δV i j`. -/
theorem continuous_bfsDirDerivM_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Continuous (fun δV ↦ bfsDirDerivM A V σ M δV i j) := by
  by_cases hij : i = j
  · subst hij; rw [show (fun δV ↦ bfsDirDerivM A V σ M δV i i) =
      fun δV ↦ bfsDirDerivX A V σ M δV (.inl (i, i)) + -bfsDirDerivX A V σ M δV (.inr 0) by
      funext δV; simp [bfsDirDerivM, sub_eq_add_neg]]
    exact (continuous_bfsDirDerivX_apply A V σ M (.inl (i, i))).add
      (continuous_bfsDirDerivX_apply A V σ M (.inr 0)).neg
  · simpa [bfsDirDerivM_apply_ne A V σ M _ hij] using
      continuous_bfsDirDerivX_apply A V σ M (.inl (j, i))

/-- Whenever `basisMatrix (sfMat V) σ` is invertible, `(bfsDirDerivM, bfsDirDerivEta)` solves the
linearized rate-step equations `A * δV = δV * M + V * δM` and `∑ i, δM i j = -δη`. -/
theorem bfsDirDeriv_satisfies_linearized_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (hunit : IsUnit (basisMatrix (sfMat V) σ))
    (δV : Matrix (Fin n) (Fin m) ℝ) :
    A * δV = δV * M + V * bfsDirDerivM A V σ M δV ∧
      ∀ j : Fin m, ∑ i : Fin m, bfsDirDerivM A V σ M δV i j = -bfsDirDerivEta A V σ M δV := by
  have hdet : IsUnit (basisMatrix (sfMat V) σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hAx : sfMat V *ᵥ bfsDirDerivX A V σ M δV = -(gradConstraintMat A M *ᵥ δV.vec) := by
    rw [bfsDirDerivX, mulVec_extendBasic, bfsJacobian, Matrix.neg_mul, Matrix.neg_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [gradConstraintMat_mulVec_vec] at hAx
  refine ⟨Matrix.ext fun i j ↦ ?_, fun j ↦ ?_⟩
  · have h := congrFun hAx (.inl (j, i)); rw [sfMat_mulVec_inl] at h
    change (V * bfsDirDerivM A V σ M δV) i j = -((δV * M) i j - (A * δV) i j) at h
    simp only [Matrix.add_apply]; linarith
  · have h := congrFun hAx (.inr j); rw [sfMat_mulVec_inr] at h
    change (∑ i : Fin m, bfsDirDerivM A V σ M δV i j) + bfsDirDerivEta A V σ M δV = -0 at h
    linarith

/-- If `basisMatrix (sfMat V') σ` is invertible and `basicVarImplicit A σ V'` is nonnegative, then
`extendBasic σ (basicVarImplicit A σ V')` is a BFS of `sfMat V'`. -/
theorem isBasicFeasibleSol_extendBasic_basicVarImplicit {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {V' : Matrix (Fin n) (Fin m) ℝ} {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (hcard : B.card = Fintype.card (SfRow n m)) (hunit : IsUnit (basisMatrix (sfMat V') σ))
    (hnonneg : ∀ r : SfRow n m, 0 ≤ basicVarImplicit A σ V' r) :
    IsBasicFeasibleSol (sfMat V') (sfRhs A V') B (extendBasic σ (basicVarImplicit A σ V')) := by
  have hdet : IsUnit (basisMatrix (sfMat V') σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨⟨?_, fun c ↦ by by_cases hc : c ∈ B <;> simp [extendBasic_apply, hc, hnonneg]⟩,
    hcard, fun c hc ↦ extendBasic_apply_notMem σ _ hc, ?_⟩
  · rw [mulVec_extendBasic, basicVarImplicit, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [show ((sfMat V').submatrix id (Subtype.val : B → SfCol m)).mulVec =
      (basisMatrix (sfMat V') σ).mulVec ∘ (Equiv.piCongrLeft' (fun _ ↦ ℝ) σ).symm by
      rw [basisMatrix_mulVec_eq_submatrix_comp]; ext z i; simp]
    have hbij : Function.Bijective (basisMatrix (sfMat V') σ).mulVec :=
      ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit, fun y ↦ ⟨(basisMatrix (sfMat V') σ)⁻¹ *ᵥ y,
        by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩⟩
    exact hbij.comp (Equiv.piCongrLeft' (fun _ ↦ ℝ) σ).symm.bijective

/-- **Local persistence of BFS and `HasZeroMemInterior`**: around any nondegenerate BFS
(`∀ r, 0 < basicPart σ x₀ r`) with `HasZeroMemInterior V₀`, sufficiently small `matrixL1Norm`
perturbations preserve `HasZeroMemInterior`, basis invertibility, strict positivity of basic
variables, and BFS feasibility. -/
theorem exists_pos_forall_isBasicFeasibleSol_and_hasZeroMemInterior_add {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {V₀ : Matrix (Fin n) (Fin m) ℝ}
    (hV₀ : HasZeroMemInterior V₀) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {x₀ : SfCol m → ℝ} (hBFS : IsBasicFeasibleSol (sfMat V₀) (sfRhs A V₀) B x₀)
    (hpos : ∀ r : SfRow n m, 0 < basicPart σ x₀ r) :
    ∃ ε > 0, ∀ δV : Matrix (Fin n) (Fin m) ℝ, matrixL1Norm δV ≤ ε →
      HasZeroMemInterior (V₀ + δV) ∧ IsUnit (basisMatrix (sfMat (V₀ + δV)) σ) ∧
        IsBasicFeasibleSol (sfMat (V₀ + δV)) (sfRhs A (V₀ + δV)) B
          (extendBasic σ (basicVarImplicit A σ (V₀ + δV))) ∧
        (∀ r : SfRow n m, 0 < basicVarImplicit A σ (V₀ + δV) r) := by
  obtain ⟨ε₁, hε₁, hV_ball⟩ := exists_pos_forall_hasZeroMemInterior_add hV₀
  have hdet₀ : IsUnit (basisMatrix (sfMat V₀) σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hBFS.isUnit_basisMatrix σ)
  have hdet_nhds : ∀ᶠ v in 𝓝 V₀.vec, (basisMatrix (sfMat (unvecMat v)) σ).det ≠ 0 :=
    (Continuous.matrix_det (continuous_matrix fun r c ↦
      (contDiff_basisMatrix_apply σ r c).continuous)).continuousAt.eventually_ne
        (by simpa using hdet₀.ne_zero)
  have hcont_y : ContinuousAt (fun v ↦ basicVarImplicit A σ (unvecMat v)) V₀.vec :=
    (hasStrictFDerivAt_basicVarImplicit A V₀ σ hBFS).1.continuousAt
  have hy₀ : basicVarImplicit A σ V₀ = basicPart σ x₀ := by
    rw [basicVarImplicit, ← hBFS.basisMatrix_mulVec_basicPart σ, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet₀, Matrix.one_mulVec]
  have hy_nhds : ∀ᶠ v in 𝓝 V₀.vec, ∀ r : SfRow n m, 0 < basicVarImplicit A σ (unvecMat v) r :=
    Filter.eventually_all.mpr fun r ↦ ((continuous_apply r).continuousAt.comp hcont_y
      ).preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa [hy₀] using hpos r))
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhds_iff.mp (hdet_nhds.and hy_nhds)
  refine ⟨min ε₁ (r₂ / 2), lt_min hε₁ (half_pos hr₂_pos), fun δV hδV ↦ ?_⟩
  obtain ⟨hdetV', hposV'⟩ := hr₂_ball (show (V₀ + δV).vec ∈ Metric.ball V₀.vec r₂ by
    rw [Metric.mem_ball, dist_eq_norm, ← Matrix.vec_sub, add_sub_cancel_left,
      pi_norm_lt_iff hr₂_pos]
    rintro ⟨j, i⟩; exact ((abs_apply_le_matrixL1Norm δV i j).trans
      (hδV.trans (min_le_right _ _))).trans_lt (half_lt_self hr₂_pos))
  have hunitV' : IsUnit (basisMatrix (sfMat (V₀ + δV)) σ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetV')
  exact ⟨hV_ball δV (hδV.trans (min_le_left _ _)), hunitV',
    isBasicFeasibleSol_extendBasic_basicVarImplicit A σ hBFS.card_eq hunitV'
      fun r ↦ (hposV' r).le, hposV'⟩

/-- Feasible set constraint predicate for the fast BFS-based rate-improvement step LP:
`matrixL1Norm δV ≤ ε` and `(M + bfsDirDerivM A V σ M δV).IsMetzler`. -/
def IsFastStepFeasible {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  matrixL1Norm δV ≤ ε ∧ (M + bfsDirDerivM A V σ M δV).IsMetzler

/-- Definitional unfolding of `IsFastStepFeasible`. -/
theorem isFastStepFeasible_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    (M : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) (δV : Matrix (Fin n) (Fin m) ℝ) :
    IsFastStepFeasible A V σ M ε δV =
      (matrixL1Norm δV ≤ ε ∧ (M + bfsDirDerivM A V σ M δV).IsMetzler) :=
  rfl

/-- Characterization of `IsFastStepFeasible`. -/
@[simp, grind =]
theorem isFastStepFeasible_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} {B : Finset (SfCol m)} {σ : SfRow n m ≃ B}
    {M : Matrix (Fin m) (Fin m) ℝ} {ε : ℝ} {δV : Matrix (Fin n) (Fin m) ℝ} :
    IsFastStepFeasible A V σ M ε δV ↔
      matrixL1Norm δV ≤ ε ∧ (M + bfsDirDerivM A V σ M δV).IsMetzler :=
  Iff.rfl

/-- Zero step `δV = 0` is always feasible for `IsFastStepFeasible` whenever `M.IsMetzler` and
`0 ≤ ε`. -/
theorem isFastStepFeasible_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFastStepFeasible A V σ M ε 0 := by
  refine ⟨by rw [matrixL1Norm_zero]; exact hε, ?_⟩
  have hzero : bfsDirDerivM A V σ M 0 = 0 := by
    rw [bfsDirDerivM, bfsDirDerivX, show (0 : Matrix (Fin n) (Fin m) ℝ).vec = 0 from rfl,
      Matrix.mulVec_zero, extendBasic_zero, sfExtractM_zero]
  simpa [hzero] using hM

/-- Existence and optimality attainment for the compact fast-step LP whenever `M.IsMetzler` and
`0 ≤ ε`, yielding an optimal direction `δVStar` with `0 ≤ bfsDirDerivEta A V σ M δVStar`. -/
theorem exists_optimal_fastStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δVStar : Matrix (Fin n) (Fin m) ℝ, IsFastStepFeasible A V σ M ε δVStar ∧
      (∀ δV, IsFastStepFeasible A V σ M ε δV →
        bfsDirDerivEta A V σ M δV ≤ bfsDirDerivEta A V σ M δVStar) ∧
      0 ≤ bfsDirDerivEta A V σ M δVStar := by
  let S : Set (Matrix (Fin n) (Fin m) ℝ) := {δV | IsFastStepFeasible A V σ M ε δV}
  have hS_closed : IsClosed S := by
    rw [show S = (matrixL1Norm ⁻¹' Set.Iic ε) ∩ ⋂ i : Fin m, ⋂ j : Fin m,
        (if i = j then Set.univ
         else (fun δV ↦ (M + bfsDirDerivM A V σ M δV) i j) ⁻¹' Set.Ici 0) by
      ext δV; simp only [S, mem_ofPred_eq, isFastStepFeasible_iff, mem_inter_iff, mem_preimage,
        mem_Iic, mem_iInter, Matrix.isMetzler_iff]
      exact and_congr Iff.rfl (forall₂_congr fun i j ↦ by by_cases hij : i = j <;> simp [hij])]
    refine (isClosed_Iic.preimage continuous_matrixL1Norm).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    by_cases hij : i = j; · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact isClosed_Ici.preimage (continuous_const.add (continuous_bfsDirDerivM_apply A V σ M i j))
  have hS_compact : IsCompact S :=
    (IsCompact.matrix (isCompact_Icc (a := -ε) (b := ε))).of_isClosed_subset hS_closed
      fun δV hδV _ _ ↦ abs_le.mp ((abs_apply_le_matrixL1Norm δV _ _).trans hδV.1)
  obtain ⟨δVStar, hδVStar_mem, hδVStar_max⟩ := hS_compact.exists_isMaxOn
    ⟨0, isFastStepFeasible_zero A V σ hM hε⟩ (continuous_bfsDirDerivEta A V σ M).continuousOn
  have h0_obj : bfsDirDerivEta A V σ M 0 = 0 := by
    rw [bfsDirDerivEta, bfsDirDerivX, show (0 : Matrix (Fin n) (Fin m) ℝ).vec = 0 from rfl,
      Matrix.mulVec_zero, extendBasic_zero, sfExtractEta_zero]
  refine ⟨δVStar, hδVStar_mem, fun δV hδV ↦ hδVStar_max hδV, ?_⟩
  rw [← h0_obj]; exact hδVStar_max (isFastStepFeasible_zero A V σ hM hε)

/-- **Local strict contraction-rate improvement**: around a nondegenerate BFS `(B, x₀)` with
`HasZeroMemInterior V₀`, any direction `δV` satisfying `0 < bfsDirDerivEta A V₀ σ (sfExtractM x₀)
δV` preserves `HasZeroMemInterior (V₀ + t • δV)` and strictly increases `contractingGap (V₀ + t •
δV) A` above `sfCost m ⬝ᵥ x₀` for sufficiently small `t > 0`. -/
theorem exists_pos_step_contractingGap_gt_of_bfsDirDerivEta_pos {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {V₀ : Matrix (Fin n) (Fin m) ℝ}
    (hV₀ : HasZeroMemInterior V₀) {B : Finset (SfCol m)} (σ : SfRow n m ≃ B)
    {x₀ : SfCol m → ℝ} (hBFS : IsBasicFeasibleSol (sfMat V₀) (sfRhs A V₀) B x₀)
    (hpos : ∀ r : SfRow n m, 0 < basicPart σ x₀ r) {δV : Matrix (Fin n) (Fin m) ℝ}
    (hderiv : 0 < bfsDirDerivEta A V₀ σ (sfExtractM x₀) δV) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      HasZeroMemInterior (V₀ + t • δV) ∧ sfCost m ⬝ᵥ x₀ < contractingGap (V₀ + t • δV) A := by
  obtain ⟨ε, hε_pos, hpers⟩ :=
    exists_pos_forall_isBasicFeasibleSol_and_hasZeroMemInterior_add A hV₀ σ hBFS hpos
  let L : (SfRow n m → ℝ) →L[ℝ] ℝ :=
    (if h1 : (.inr 1 : SfCol m) ∈ B then
      ContinuousLinearMap.proj (R := ℝ) (σ.symm ⟨.inr 1, h1⟩) else 0) -
    (if h2 : (.inr 2 : SfCol m) ∈ B then
      ContinuousLinearMap.proj (R := ℝ) (σ.symm ⟨.inr 2, h2⟩) else 0)
  let g : (Fin m × Fin n → ℝ) → ℝ := fun v ↦ L (basicVarImplicit A σ (unvecMat v))
  have hg_eq : ∀ W, g W.vec = sfCost m ⬝ᵥ extendBasic σ (basicVarImplicit A σ W) := fun W ↦ by
    rw [sfCost_dotProduct, sfExtractEta_def, sfExtractEtaPos_def, sfExtractEtaNeg_def]
    dsimp [g, L]; rw [extendBasic_apply, extendBasic_apply]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    split_ifs <;> simp
  have hL_deriv : L (bfsJacobian A V₀ σ (sfExtractM x₀) *ᵥ δV.vec) =
      bfsDirDerivEta A V₀ σ (sfExtractM x₀) δV := by
    rw [bfsDirDerivEta, sfExtractEta_def, sfExtractEtaPos_def, sfExtractEtaNeg_def,
      bfsDirDerivX, extendBasic_apply, extendBasic_apply]
    dsimp [L]; simp only [FunLike.coe_sub, Pi.sub_apply]
    split_ifs <;> simp
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ g (V₀.vec + t • δV.vec))
      (bfsDirDerivEta A V₀ σ (sfExtractM x₀) δV) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ V₀.vec + t • δV.vec) δV.vec 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const δV.vec |>.const_add V₀.vec
    have hg_fderiv : HasFDerivAt g
        (L.comp (bfsJacobian A V₀ σ (sfExtractM x₀)).mulVecLin.toContinuousLinearMap)
        (V₀.vec + (0 : ℝ) • δV.vec) := by
      simpa only [zero_smul, add_zero] using (L.hasStrictFDerivAt.comp V₀.vec
        (hasStrictFDerivAt_basicVarImplicit A V₀ σ hBFS).1).hasFDerivAt
    simpa [g, Function.comp_def, hL_deriv] using hg_fderiv.comp_hasDerivAt 0 hline
  have hquot : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (V₀.vec + t • δV.vec) - g V₀.vec))
      (𝓝[>] 0) (𝓝 (bfsDirDerivEta A V₀ σ (sfExtractM x₀) δV)) := by
    simpa [hasDerivAt_iff_tendsto_slope, slope_def_module] using hg_deriv.tendsto_slope_zero_right
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hquot.eventually (Ioi_mem_nhds hderiv))
  let tMax : ℝ := if matrixL1Norm δV = 0 then r₁ / 2 else min (r₁ / 2) (ε / matrixL1Norm δV)
  have htMax_pos : 0 < tMax := by
    dsimp [tMax]; split_ifs with h; · exact half_pos hr₁_pos
    · exact lt_min (half_pos hr₁_pos) (div_pos hε_pos
        (lt_of_le_of_ne (matrixL1Norm_nonneg δV) (Ne.symm h)))
  refine ⟨tMax, htMax_pos, fun t ht_pos ht_le ↦ ?_⟩
  have hnorm_le : matrixL1Norm (t • δV) ≤ ε := by
    rw [matrixL1Norm_smul, abs_of_pos ht_pos]; by_cases h0 : matrixL1Norm δV = 0
    · simp [h0, hε_pos.le]
    · exact (le_div_iff₀ (lt_of_le_of_ne (matrixL1Norm_nonneg δV) (Ne.symm h0))).mp
        (ht_le.trans (by simp [tMax, h0]))
  obtain ⟨hVt, -, hBFSt, -⟩ := hpers (t • δV) hnorm_le
  have ht_lt_r₁ : t < r₁ := ht_le.trans_lt (by
    dsimp [tMax]; split_ifs; · exact half_lt_self hr₁_pos
    · exact (min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
  have hg_lt : g V₀.vec < g (V₀.vec + t • δV.vec) := by
    have hslope := hr₁ ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht_pos] using ht_lt_r₁,
      ht_pos⟩
    have := mul_pos ht_pos hslope; rw [mul_inv_cancel_left₀ ht_pos.ne'] at this; linarith
  have hdet₀ : IsUnit (basisMatrix (sfMat V₀) σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hBFS.isUnit_basisMatrix σ)
  have hg₀ : g V₀.vec = sfCost m ⬝ᵥ x₀ := by
    rw [hg_eq, basicVarImplicit, ← hBFS.basisMatrix_mulVec_basicPart σ, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet₀, Matrix.one_mulVec, extendBasic_basicPart σ hBFS.2.2.1]
  have hx_M : IsContractingMatrix (V₀ + t • δV) A
      (sfCost m ⬝ᵥ extendBasic σ (basicVarImplicit A σ (V₀ + t • δV)))
      (sfExtractM (extendBasic σ (basicVarImplicit A σ (V₀ + t • δV)))) := by
    have h1 := (isPrimalFeasible_sf_iff A (V₀ + t • δV) _).mp hBFSt.isPrimalFeasible
    exact ⟨fun j ↦ by simpa [sfCost_dotProduct] using h1.2.1 j, h1.1,
      isMetzler_sfExtractM_of_nonneg hBFSt.isPrimalFeasible.nonneg⟩
  have hg_le_gap : g (V₀.vec + t • δV.vec) ≤ contractingGap (V₀ + t • δV) A := by
    rw [show V₀.vec + t • δV.vec = (V₀ + t • δV).vec by ext ⟨j, i⟩; simp, hg_eq]
    exact le_contractingGap_of_isContractingMatrix (NeZero.pos n) hVt hx_M
  exact ⟨hVt, hg₀ ▸ hg_lt.trans_le hg_le_gap⟩

/-- Single outer iteration of the stability verification algorithm: computes an optimal BFS for
`V` and updates `V` by an optimal fast-step direction within trust-region radius `ε`. -/
noncomputable def verifyAlgorithmStep {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) : Matrix (Fin n) (Fin m) ℝ := by
  classical
  exact if h : HasZeroMemInterior V ∧ 0 ≤ ε then
    let hEx := exists_optimal_bfs_sf_of_hasZeroMemInterior (A := A) h.1
    let hBFS := hEx.choose_spec.choose_spec.1
    let σ : SfRow n m ≃ hEx.choose :=
      (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hBFS.card_eq])).symm
    V + (exists_optimal_fastStep A V σ
      (isMetzler_sfExtractM_of_nonneg hBFS.isPrimalFeasible.nonneg) h.2).choose
  else V

/-- Bounded-horizon stability verification procedure returning `some V` when `HasZeroMemInterior V`
and `0 < contractingGap V A` are reached within `maxIter` steps, and `none` otherwise. -/
noncomputable def verifyAlgorithm {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (V₀ : Matrix (Fin n) (Fin m) ℝ) (ε : ℕ → ℝ) : ℕ → Option (Matrix (Fin n) (Fin m) ℝ)
  | 0 => by
      classical exact if HasZeroMemInterior V₀ ∧ 0 < contractingGap V₀ A then some V₀ else none
  | step + 1 => by
      classical exact if HasZeroMemInterior V₀ ∧ 0 < contractingGap V₀ A then some V₀
        else if HasZeroMemInterior V₀ ∧ 0 ≤ ε 0 then
          verifyAlgorithm A (verifyAlgorithmStep A V₀ (ε 0)) (fun k ↦ ε (k + 1)) step else none

/-- **Soundness of the stability verification algorithm**: any returned `some V` certifies
`HasZeroMemInterior V`, `0 < contractingGap V A`, a positive-rate Metzler certificate,
`IsGeoContracting V A`, and uniform exponential decay along all trajectories of `dx/dt = A x`. -/
theorem verifyAlgorithm_sound {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {V₀ : Matrix (Fin n) (Fin m) ℝ} {ε : ℕ → ℝ} {maxIter : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hres : verifyAlgorithm A V₀ ε maxIter = some V) :
    HasZeroMemInterior V ∧ 0 < contractingGap V A ∧
      (∃ η > 0, ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M) ∧
      IsGeoContracting V A ∧ ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
        ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
          (∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) →
            ‖x t‖ ≤ K * Real.exp (-η * t) * ‖x 0‖ := by
  have hbase : ∀ (k : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) (δ : ℕ → ℝ),
      verifyAlgorithm A W δ k = some V → HasZeroMemInterior V ∧ 0 < contractingGap V A := by
    intro k; induction k with
    | zero =>
      intro W δ hW; dsimp only [verifyAlgorithm] at hW; split_ifs at hW with h; cases hW; exact h
    | succ step ih =>
      intro W δ hW; dsimp only [verifyAlgorithm] at hW; split_ifs at hW with h1 h2
      · cases hW; exact h1
      · exact ih _ _ hW
  obtain ⟨hV, hgap⟩ := hbase maxIter V₀ ε hres
  have hgeo := (isGeoContracting_iff_zero_lt_contractingGap (NeZero.pos n) hV A).mpr hgap
  exact ⟨hV, hgap, (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mp hgeo,
    hgeo, exists_pos_exp_decay_of_isGeoContracting hV hgeo⟩

/-- When `V₀` is already geometrically contracting (`IsGeoContracting V₀ A`) and satisfies
`HasZeroMemInterior V₀`, `verifyAlgorithm` terminates immediately at `some V₀`. -/
theorem verifyAlgorithm_eq_some_of_isGeoContracting {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {V₀ : Matrix (Fin n) (Fin m) ℝ}
    (hV₀ : HasZeroMemInterior V₀) (hgeo : IsGeoContracting V₀ A) (ε : ℕ → ℝ) (maxIter : ℕ) :
    verifyAlgorithm A V₀ ε maxIter = some V₀ := by
  have hgap : 0 < contractingGap V₀ A :=
    (isGeoContracting_iff_zero_lt_contractingGap (NeZero.pos n) hV₀ A).mp hgeo
  cases maxIter <;> (dsimp only [verifyAlgorithm]; split_ifs <;> simp_all)

/-- When `V₀` satisfies `HasZeroMemInterior V₀` but is not geometrically contracting (`¬
IsGeoContracting V₀ A`), running `verifyAlgorithm` with zero trust-region budget returns `none` at
every horizon `maxIter`. -/
theorem verifyAlgorithm_eq_none_of_not_isGeoContracting_zero {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {V₀ : Matrix (Fin n) (Fin m) ℝ}
    (hV₀ : HasZeroMemInterior V₀) (hnot : ¬ IsGeoContracting V₀ A) (maxIter : ℕ) :
    verifyAlgorithm A V₀ (fun _ ↦ 0) maxIter = none := by
  have hnot_gap : ¬ 0 < contractingGap V₀ A := fun hgap ↦
    hnot ((isGeoContracting_iff_zero_lt_contractingGap (NeZero.pos n) hV₀ A).mpr hgap)
  have hchoose0 : ∀ {P : Matrix (Fin n) (Fin m) ℝ → Prop}
      (hP : ∀ δV, P δV → matrixL1Norm δV ≤ 0) (hex : ∃ δV, P δV), hex.choose = 0 :=
    fun hP hex ↦ matrixL1Norm_eq_zero_iff.mp
      (le_antisymm (hP _ hex.choose_spec) (matrixL1Norm_nonneg _))
  have hstep0 : verifyAlgorithmStep A V₀ 0 = V₀ := by
    dsimp only [verifyAlgorithmStep]; split_ifs with h
    · rw [hchoose0 fun _ hδ ↦ hδ.1.1, add_zero]
    · exact absurd ⟨hV₀, le_rfl⟩ h
  induction maxIter with
  | zero =>
    dsimp only [verifyAlgorithm]; split_ifs with h
    · exact absurd h.2 hnot_gap
    · rfl
  | succ k ih =>
    dsimp only [verifyAlgorithm] at ih ⊢; split_ifs with h1 h2
    · exact absurd h1.2 hnot_gap
    · simpa [hstep0] using ih
    · rfl

/-! ### 6. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

/-- **Non-vacuity witness (`Fin 2`)**: on `crossPolytopeMatrix`, the stable matrix
`[[ -2, 1 ], [ 0, -3 ]]` achieves `verifyAlgorithm ... = some crossPolytopeMatrix`, admits an
optimal BFS `(B, xBFS)` attaining `contractingGap = 2`, and has a feasible `IsLinearizedRateStep`.
-/
theorem exists_fin_two_algorithm_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
      (B : Finset (SfCol 4)) (xBFS : SfCol 4 → ℝ),
      IsBasicFeasibleSol (sfMat crossPolytopeMatrix) (sfRhs A crossPolytopeMatrix) B xBFS ∧
        sfCost 4 ⬝ᵥ xBFS = 2 ∧
        IsLinearizedRateStep A crossPolytopeMatrix M (1 / 10) 0 0 0 ∧
        verifyAlgorithm A crossPolytopeMatrix (fun _ ↦ 1 / 10) 3 = some crossPolytopeMatrix := by
  obtain ⟨A, M, hM, hgeo, hgap, -⟩ := exists_fin_two_isGeoContracting_witness
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  obtain ⟨B, xBFS, hBFS, -, -, hx_gap⟩ := exists_optimal_bfs_sf_of_hasZeroMemInterior (A := A) hV
  exact ⟨A, M, B, xBFS, hBFS, hx_gap.trans hgap,
    isLinearizedRateStep_zero A crossPolytopeMatrix hM.isMetzler (by norm_num),
    verifyAlgorithm_eq_some_of_isGeoContracting hV hgeo (fun _ ↦ 1 / 10) 3⟩

/-- **Sharpness witness (`Fin 2`)**: for `A = 1` on `crossPolytopeMatrix`, `verifyAlgorithm` with
zero step budget returns `none` at every horizon `maxIter`. -/
theorem verifyAlgorithm_crossPolytope_one_none (maxIter : ℕ) :
    verifyAlgorithm (1 : Matrix (Fin 2) (Fin 2) ℝ) crossPolytopeMatrix (fun _ ↦ 0) maxIter = none :=
  verifyAlgorithm_eq_none_of_not_isGeoContracting_zero hasZeroMemInterior_crossPolytopeMatrix
    not_isGeoContracting_crossPolytopeMatrix_one.1 maxIter

end SensitivityAndVerification

end Papers.arxiv_2103_03613

end
