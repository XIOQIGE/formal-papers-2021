module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.Geometry.Diffeomorphism.Conjugacy
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Problem Formulation, OC-KO Representations, Conjugacy, and OC-DMD Objectives

Core definitions and mathematical preliminaries for *The Effect of Sensor Fusion on Data-Driven
Learning of Koopman Operators* (`arXiv:2106.15091`, Sections 2–3 and 5):

1. **Discrete-time nonlinear systems with output and OC-KO representations**:
   state and output trajectories (`stateTrajectory`, `outputTrajectory`), finite-dimensional
   Koopman operator representations (`KoopmanRep`), output-constrained Koopman operator
   representations (`OCKoopmanRep`), and state-inclusive dictionaries (`stateInclusiveObs`,
   `IsStateInclusive`).
2. **Discrete-time Koopman operators, eigenfunctions, modal decomposition, and conjugacy**:
   bridges to `Dynamics.Semigroup.discreteKoopmanOp`, eigenfunctions on a domain
   (`IsKoopmanEigenfunctionOn`), modal decomposition (`koopman_modal_decomposition`,
   `koopman_matrix_modal_decomposition`), factor conjugacy (`IsFactorConjugate`) with eigenfunction
   pullback, and smooth diffeomorphic conjugacy via `Diffeomorph.IsSmoothConjugacy` with exact
   eigenfunction bijection (`eigenfunctionEquivOfDiffeoConjugate`).
3. **Snapshot data matrices and Direct / Sequential OC-DMD objectives**:
   snapshot trajectories (`SnapshotMatrices`), Frobenius-norm residuals (`directOCDMDLoss`,
   `seqOCDMDStateLoss`, `seqOCDMDOutputLoss`, `seqOCDMDClosureLoss`), and the sequential
   output-constrained Koopman block structure (`SeqOCKoopmanRep`).

## Main declarations

- `Papers.arxiv_2106_15091.stateTrajectory`,
  `Papers.arxiv_2106_15091.outputTrajectory`,
  `Papers.arxiv_2106_15091.KoopmanRep`,
  `Papers.arxiv_2106_15091.OCKoopmanRep`,
  `Papers.arxiv_2106_15091.stateInclusiveObs`.
- `Papers.arxiv_2106_15091.IsKoopmanEigenfunctionOn`,
  `Papers.arxiv_2106_15091.koopman_modal_decomposition`,
  `Papers.arxiv_2106_15091.koopman_matrix_modal_decomposition`,
  `Papers.arxiv_2106_15091.IsFactorConjugate`,
  `Papers.arxiv_2106_15091.eigenfunction_pullback_of_factorConjugate`,
  `Papers.arxiv_2106_15091.eigenfunctionEquivOfDiffeoConjugate`,
  `Papers.arxiv_2106_15091.linearEquivToSmoothDiffeo`.
- `Papers.arxiv_2106_15091.frobenius_norm_sq_eq_sum_sq`,
  `Papers.arxiv_2106_15091.frobenius_norm_sq_fromRows`,
  `Papers.arxiv_2106_15091.directOCDMDLoss`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep.fullObs`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep.fullK`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep.fullWh`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep.toOCKoopmanRep`,
  `Papers.arxiv_2106_15091.SeqOCKoopmanRep.seqOCDMD_losses_zero`.

## Source correspondence

- `sections/2_BasicIdea.tex`: Eq. (`eq: nonlinear system with output`),
  (`eq: Koopman system with output`), (`eq: data matrices x`).
- `sections/3_MathematicalPreliminaries.tex`: Koopman operator,
  (`eq: definition state inclusive observable function`),
  (`eq: Koopman operator dynamics only`), (`eq: sensor fusion KO eigenfunction map`),
  (`eq: diffeomorphic conjugacy eigenfunction map`), (`eq: modal decomposition practical`).
- `sections/5_ocdeepDMD.tex`: (`eq: direct oc-deepDMD`), (`eq: sequential_optimization`),
  (`eq: sequential optimization model structure`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_15091

/-! ### 1. Nonlinear Systems with Output and OC-KO Representations -/

section SystemsAndOCKO

/-- Discrete-time state trajectory `x_k = f^[k] x₀` of `x_{k+1} = f(x_k)`. -/
def stateTrajectory {X : Type*} (f : X → X) (x₀ : X) (k : ℕ) : X := f^[k] x₀

/-- Definitional unfolding of `stateTrajectory`. -/
theorem stateTrajectory_def {X : Type*} (f : X → X) (x₀ : X) (k : ℕ) :
    stateTrajectory f x₀ k = f^[k] x₀ := rfl

/-- At `k = 0`, `stateTrajectory f x₀ 0 = x₀`. -/
@[simp, grind =]
theorem stateTrajectory_zero {X : Type*} (f : X → X) (x₀ : X) :
    stateTrajectory f x₀ 0 = x₀ := rfl

/-- One-step state recurrence `x_{k+1} = f(x_k)`. -/
@[simp, grind =]
theorem stateTrajectory_succ {X : Type*} (f : X → X) (x₀ : X) (k : ℕ) :
    stateTrajectory f x₀ (k + 1) = f (stateTrajectory f x₀ k) :=
  Function.iterate_succ_apply' f k x₀

/-- Forward invariance of a set `M` implies the trajectory stays in `M`. -/
theorem stateTrajectory_mem {X : Type*} {M : Set X} {f : X → X}
    (hf : Set.MapsTo f M M) {x₀ : X} (hx₀ : x₀ ∈ M) (k : ℕ) :
    stateTrajectory f x₀ k ∈ M := by
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [stateTrajectory_succ]; exact hf ih

/-- Discrete-time output trajectory `y_k = h(x_k)` of a system `(f, h)`. -/
def outputTrajectory {X Y : Type*} (f : X → X) (h : X → Y) (x₀ : X) (k : ℕ) : Y :=
  h (stateTrajectory f x₀ k)

/-- Definitional unfolding of `outputTrajectory`. -/
theorem outputTrajectory_def {X Y : Type*} (f : X → X) (h : X → Y) (x₀ : X) (k : ℕ) :
    outputTrajectory f h x₀ k = h (stateTrajectory f x₀ k) := rfl

/-- At `k = 0`, `outputTrajectory f h x₀ 0 = h x₀`. -/
@[simp, grind =]
theorem outputTrajectory_zero {X Y : Type*} (f : X → X) (h : X → Y) (x₀ : X) :
    outputTrajectory f h x₀ 0 = h x₀ := rfl

/-- One-step output evaluation `y_{k+1} = h(f(x_k))`. -/
@[simp, grind =]
theorem outputTrajectory_succ {X Y : Type*} (f : X → X) (h : X → Y) (x₀ : X) (k : ℕ) :
    outputTrajectory f h x₀ (k + 1) = h (f (stateTrajectory f x₀ k)) := by
  simp [outputTrajectory]

/-- Finite-dimensional Koopman operator representation `ψ(f(x)) = K *ᵥ ψ(x)` on `M ⊆ ℝⁿ`. -/
@[ext]
structure KoopmanRep {n : ℕ} (M : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (nL : ℕ) where
  /-- Vector-valued dictionary of scalar observables `ψ : ℝⁿ → ℝ^{nL}`. -/
  ψ : (Fin n → ℝ) → (Fin nL → ℝ)
  /-- Finite-dimensional Koopman matrix `K ∈ ℝ^{nL × nL}`. -/
  K : Matrix (Fin nL) (Fin nL) ℝ
  /-- Invariance equation `ψ(f(x)) = K ψ(x)` on `M`. -/
  koopman_eq : ∀ x ∈ M, ψ (f x) = K *ᵥ ψ x

/-- Along any trajectory starting in `M`, a `KoopmanRep` advances linearly by `K^k`. -/
theorem KoopmanRep.eval_stateTrajectory {n nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (R : KoopmanRep M f nL)
    (hf : Set.MapsTo f M M) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ M) (k : ℕ) :
    R.ψ (stateTrajectory f x₀ k) = (R.K ^ k) *ᵥ R.ψ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stateTrajectory_succ, R.koopman_eq _ (stateTrajectory_mem hf hx₀ k), ih,
      Matrix.mulVec_mulVec, pow_succ']

/-- Output-constrained Koopman operator representation (OC-KO): a `KoopmanRep` together with
a linear projection matrix `Wh ∈ ℝ^{p × nL}` satisfying `h(x) = Wh *ᵥ ψ(x)` on `M`. -/
@[ext]
structure OCKoopmanRep {n p : ℕ} (M : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin p → ℝ)) (nL : ℕ)
    extends KoopmanRep M f nL where
  /-- Output projection matrix `W_h ∈ ℝ^{p × nL}`. -/
  Wh : Matrix (Fin p) (Fin nL) ℝ
  /-- Output constraint `h(x) = W_h ψ(x)` on `M`. -/
  output_eq : ∀ x ∈ M, h x = Wh *ᵥ ψ x

/-- Along any trajectory in `M`, outputs of an `OCKoopmanRep` satisfy `y_k = W_h K^k ψ(x₀)`. -/
theorem OCKoopmanRep.outputTrajectory_eq {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ M)
    (k : ℕ) :
    outputTrajectory f h x₀ k = R.Wh *ᵥ ((R.K ^ k) *ᵥ R.ψ x₀) := by
  rw [outputTrajectory_def, R.output_eq _ (stateTrajectory_mem hf hx₀ k),
    R.toKoopmanRep.eval_stateTrajectory hf hx₀ k]

/-- State-inclusive dictionary `[xᵀ, φ(x)ᵀ]ᵀ : ℝⁿ → ℝ^{n + m}` obtained by appending nonlinear
observables `φ` to the base state `x`. -/
def stateInclusiveObs {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Fin (n + m) → ℝ :=
  Fin.append x (φ x)

/-- Definitional unfolding of `stateInclusiveObs`. -/
theorem stateInclusiveObs_def {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    stateInclusiveObs φ x = Fin.append x (φ x) := rfl

/-- Leading state coordinates of `stateInclusiveObs φ x`. -/
@[simp, grind =]
theorem stateInclusiveObs_castAdd {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin n) :
    stateInclusiveObs φ x (Fin.castAdd m i) = x i :=
  Fin.append_left x (φ x) i

/-- Trailing observable coordinates of `stateInclusiveObs φ x`. -/
@[simp, grind =]
theorem stateInclusiveObs_natAdd {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (j : Fin m) :
    stateInclusiveObs φ x (Fin.natAdd n j) = φ x j :=
  Fin.append_right x (φ x) j

/-- A dictionary `ψ : ℝⁿ → ℝ^{n + m}` is state-inclusive if it equals `stateInclusiveObs φ`
for some nonlinear observable dictionary `φ : ℝⁿ → ℝᵐ`. -/
def IsStateInclusive {n m : ℕ} (ψ : (Fin n → ℝ) → (Fin (n + m) → ℝ)) : Prop :=
  ∃ φ : (Fin n → ℝ) → (Fin m → ℝ), ψ = stateInclusiveObs φ

/-- Definitional unfolding of `IsStateInclusive`. -/
theorem isStateInclusive_def {n m : ℕ} (ψ : (Fin n → ℝ) → (Fin (n + m) → ℝ)) :
    IsStateInclusive ψ = ∃ φ : (Fin n → ℝ) → (Fin m → ℝ), ψ = stateInclusiveObs φ := rfl

/-- Characterization of `IsStateInclusive`. -/
@[simp, grind =]
theorem isStateInclusive_iff {n m : ℕ} {ψ : (Fin n → ℝ) → (Fin (n + m) → ℝ)} :
    IsStateInclusive ψ ↔ ∃ φ : (Fin n → ℝ) → (Fin m → ℝ), ψ = stateInclusiveObs φ :=
  Iff.rfl

/-- Equivalence characterization: `ψ` is state-inclusive iff its first `n` coordinates equal `x`. -/
theorem isStateInclusive_iff_castAdd {n m : ℕ} {ψ : (Fin n → ℝ) → (Fin (n + m) → ℝ)} :
    IsStateInclusive ψ ↔ ∀ x (i : Fin n), ψ x (Fin.castAdd m i) = x i := by
  constructor
  · rintro ⟨φ, rfl⟩ x i
    exact stateInclusiveObs_castAdd φ x i
  · intro h
    refine ⟨fun x j ↦ ψ x (Fin.natAdd n j), ?_⟩
    ext x k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [stateInclusiveObs_castAdd]; exact h x i
    · simp [stateInclusiveObs]

end SystemsAndOCKO

/-! ### 2. Koopman Eigenfunctions, Modal Decomposition, and Conjugacy -/

section KoopmanPrelims

/-- The discrete-time Koopman composition operator on scalar observables `X → 𝕜` coincides with
`Dynamics.Semigroup.discreteKoopmanLinearMap`. -/
def koopmanCompositionOp (X 𝕜 : Type*) [Semiring 𝕜] (f : X → X) :
    (X → 𝕜) →ₗ[𝕜] (X → 𝕜) :=
  Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 f

/-- Definitional unfolding of `koopmanCompositionOp`. -/
theorem koopmanCompositionOp_def (X 𝕜 : Type*) [Semiring 𝕜] (f : X → X) :
    koopmanCompositionOp X 𝕜 f = Dynamics.Semigroup.discreteKoopmanLinearMap 𝕜 f := rfl

/-- Evaluation of `koopmanCompositionOp`. -/
@[simp, grind =]
theorem koopmanCompositionOp_apply {X 𝕜 : Type*} [Semiring 𝕜] (f : X → X)
    (φ : X → 𝕜) (x : X) :
    koopmanCompositionOp X 𝕜 f φ x = φ (f x) := rfl

/-- Scalar Koopman eigenfunction on `M`: `φ` does not vanish identically on `M` and satisfies
`φ(f(x)) = lam * φ(x)` for all `x ∈ M`. -/
def IsKoopmanEigenfunctionOn {X 𝕜 : Type*} [Field 𝕜] (M : Set X) (f : X → X)
    (lam : 𝕜) (φ : X → 𝕜) : Prop :=
  (∃ x ∈ M, φ x ≠ 0) ∧ ∀ x ∈ M, φ (f x) = lam * φ x

/-- Definitional unfolding of `IsKoopmanEigenfunctionOn`. -/
theorem isKoopmanEigenfunctionOn_def {X 𝕜 : Type*} [Field 𝕜] (M : Set X) (f : X → X)
    (lam : 𝕜) (φ : X → 𝕜) :
    IsKoopmanEigenfunctionOn M f lam φ =
      ((∃ x ∈ M, φ x ≠ 0) ∧ ∀ x ∈ M, φ (f x) = lam * φ x) := rfl

/-- Characterization of `IsKoopmanEigenfunctionOn`. -/
@[simp, grind =]
theorem isKoopmanEigenfunctionOn_iff {X 𝕜 : Type*} [Field 𝕜] {M : Set X} {f : X → X}
    {lam : 𝕜} {φ : X → 𝕜} :
    IsKoopmanEigenfunctionOn M f lam φ ↔
      (∃ x ∈ M, φ x ≠ 0) ∧ ∀ x ∈ M, φ (f x) = lam * φ x :=
  Iff.rfl

/-- Modal decomposition of a finite linear combination of Koopman eigenfunctions. -/
theorem koopman_modal_decomposition {X 𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {ι : Type*} (s : Finset ι) {M : Set X} {f : X → X}
    {lam : ι → 𝕜} {φ : ι → X → 𝕜} (b : ι → V)
    (heig : ∀ i ∈ s, IsKoopmanEigenfunctionOn M f (lam i) (φ i))
    {g : X → V} (hg : ∀ x, g x = ∑ i ∈ s, φ i x • b i) {x : X} (hx : x ∈ M) :
    g (f x) = ∑ i ∈ s, (lam i * φ i x) • b i := by
  rw [hg (f x)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(heig i hi).2 x hx]

/-- Finite-dimensional matrix modal decomposition: if `K = V * diagonal lam * V⁻¹` and
`ψ(f(x)) = K *ᵥ ψ(x)` on `M`, then `φ(x) := V⁻¹ *ᵥ ψ(x)` satisfies
`ψ(f(x)) = ∑ i, (lam i * φ x i) • Vᵀ i` and each `φ_i` satisfies `φ_i(f(x)) = lam i * φ_i(x)`. -/
theorem koopman_matrix_modal_decomposition {n nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (R : KoopmanRep M f nL)
    (V : Matrix (Fin nL) (Fin nL) ℝ) (hV : IsUnit V.det) (lam : Fin nL → ℝ)
    (hdiag : R.K = V * Matrix.diagonal lam * V⁻¹) :
    let φ : (Fin n → ℝ) → (Fin nL → ℝ) := fun x ↦ V⁻¹ *ᵥ R.ψ x
    (∀ x ∈ M, ∀ i : Fin nL, φ (f x) i = lam i * φ x i) ∧
      ∀ x ∈ M, R.ψ (f x) = ∑ i : Fin nL, (lam i * φ x i) • (fun j ↦ V j i) := by
  intro φ
  have hVV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  refine ⟨fun x hx i ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [φ]
    rw [R.koopman_eq x hx, hdiag, Matrix.mulVec_mulVec, ← Matrix.mul_assoc V⁻¹,
      ← Matrix.mul_assoc V⁻¹, hVV, Matrix.one_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal]
  · rw [R.koopman_eq x hx, hdiag, Matrix.mul_assoc V (Matrix.diagonal lam) V⁻¹,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmul : V *ᵥ (Matrix.diagonal lam *ᵥ φ x) =
        ∑ i : Fin nL, (lam i * φ x i) • (fun j ↦ V j i) := by
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    exact hmul

/-- Factor conjugacy of discrete-time maps: `H ∘ f₁ = f₂ ∘ H` everywhere. -/
def IsFactorConjugate {E₁ E₂ : Type*} (f₁ : E₁ → E₁) (f₂ : E₂ → E₂) (H : E₁ → E₂) : Prop :=
  Function.Semiconj H f₁ f₂

/-- Definitional unfolding of `IsFactorConjugate`. -/
theorem isFactorConjugate_def {E₁ E₂ : Type*} (f₁ : E₁ → E₁) (f₂ : E₂ → E₂) (H : E₁ → E₂) :
    IsFactorConjugate f₁ f₂ H = Function.Semiconj H f₁ f₂ := rfl

/-- Characterization of `IsFactorConjugate`. -/
@[simp, grind =]
theorem isFactorConjugate_iff {E₁ E₂ : Type*} {f₁ : E₁ → E₁} {f₂ : E₂ → E₂} {H : E₁ → E₂} :
    IsFactorConjugate f₁ f₂ H ↔ ∀ x, H (f₁ x) = f₂ (H x) :=
  Iff.rfl

/-- Pullback of Koopman eigenfunctions under a factor conjugacy: if `H ∘ f₁ = f₂ ∘ H` and `φ₂` is
an eigenfunction of `f₂` on `H '' M₁` with eigenvalue `lam`, then `φ₂ ∘ H` is an eigenfunction
of `f₁` on `M₁` with eigenvalue `lam`. -/
theorem eigenfunction_pullback_of_factorConjugate {E₁ E₂ 𝕜 : Type*} [Field 𝕜]
    {M₁ : Set E₁} {f₁ : E₁ → E₁} {f₂ : E₂ → E₂} {H : E₁ → E₂}
    (hconj : IsFactorConjugate f₁ f₂ H) {lam : 𝕜} {φ₂ : E₂ → 𝕜}
    (heig : IsKoopmanEigenfunctionOn (H '' M₁) f₂ lam φ₂) :
    IsKoopmanEigenfunctionOn M₁ f₁ lam (φ₂ ∘ H) := by
  rcases heig with ⟨⟨y, ⟨x₀, hx₀, rfl⟩, hy⟩, heq⟩
  refine ⟨⟨x₀, hx₀, hy⟩, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, hconj x]
  exact heq (H x) ⟨x, hx, rfl⟩

/-- Lift a real linear equivalence between finite-dimensional normed spaces to a `C^∞`
diffeomorphism `E₁ ≃ₘ^⊤⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂`. -/
noncomputable def linearEquivToSmoothDiffeo {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) :
    E₁ ≃ₘ^⊤⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂ :=
  let _ : FiniteDimensional ℝ E₂ := e.finiteDimensional
  let cle : E₁ ≃L[ℝ] E₂ :=
    { e with
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  cle.toContDiffDiffeomorph ⊤

/-- Pointwise evaluation of `linearEquivToSmoothDiffeo`. -/
@[simp, grind =]
theorem linearEquivToSmoothDiffeo_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (x : E₁) :
    linearEquivToSmoothDiffeo e x = e x := by
  rw [linearEquivToSmoothDiffeo]
  exact congrFun (ContinuousLinearEquiv.coe_toContDiffDiffeomorph _ ⊤) x

/-- Inverse evaluation of `linearEquivToSmoothDiffeo`. -/
@[simp, grind =]
theorem linearEquivToSmoothDiffeo_symm_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (y : E₂) :
    (linearEquivToSmoothDiffeo e).symm y = e.symm y := by
  rw [linearEquivToSmoothDiffeo]
  exact congrFun (ContinuousLinearEquiv.coe_toContDiffDiffeomorph_symm _ ⊤) y

/-- Bijection between Koopman eigenfunctions (with eigenvalue `lam`) under a `C^r`
diffeomorphic conjugacy `H.IsSmoothConjugacy f₁ f₂` (with `r : ℕ∞ω`). -/
noncomputable def eigenfunctionEquivOfDiffeoConjugate {E₁ E₂ 𝕜 : Type*} [Field 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f₁ : E₁ → E₁} {f₂ : E₂ → E₂} {r : ℕ∞ω}
    {H : E₁ ≃ₘ^r⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂}
    (hconj : H.IsSmoothConjugacy f₁ f₂) (lam : 𝕜) :
    {φ₂ : E₂ → 𝕜 // IsKoopmanEigenfunctionOn Set.univ f₂ lam φ₂} ≃
      {φ₁ : E₁ → 𝕜 // IsKoopmanEigenfunctionOn Set.univ f₁ lam φ₁} where
  toFun φ₂ :=
    ⟨φ₂.1 ∘ H, by
      have himg : H '' Set.univ = Set.univ := by
        rw [Set.image_univ]
        exact Set.range_eq_univ.mpr fun y ↦ ⟨H.symm y, H.apply_symm_apply y⟩
      exact eigenfunction_pullback_of_factorConjugate hconj.semiconj
        (himg.symm ▸ φ₂.2)⟩
  invFun φ₁ :=
    ⟨φ₁.1 ∘ H.symm, by
      have himg : H.symm '' Set.univ = Set.univ := by
        rw [Set.image_univ]
        exact Set.range_eq_univ.mpr fun x ↦ ⟨H x, H.symm_apply_apply x⟩
      exact eigenfunction_pullback_of_factorConjugate hconj.symm.semiconj
        (himg.symm ▸ φ₁.2)⟩
  left_inv φ₂ := by
    ext y
    simp
  right_inv φ₁ := by
    ext x
    simp

/-- Forward evaluation of `eigenfunctionEquivOfDiffeoConjugate`. -/
@[simp, grind =]
theorem eigenfunctionEquivOfDiffeoConjugate_apply {E₁ E₂ 𝕜 : Type*} [Field 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f₁ : E₁ → E₁} {f₂ : E₂ → E₂} {r : ℕ∞ω}
    {H : E₁ ≃ₘ^r⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂}
    (hconj : H.IsSmoothConjugacy f₁ f₂) (lam : 𝕜)
    (φ₂ : {φ₂ : E₂ → 𝕜 // IsKoopmanEigenfunctionOn Set.univ f₂ lam φ₂}) (x : E₁) :
    (eigenfunctionEquivOfDiffeoConjugate hconj lam φ₂).1 x = φ₂.1 (H x) := rfl

/-- Inverse evaluation of `eigenfunctionEquivOfDiffeoConjugate`. -/
@[simp, grind =]
theorem eigenfunctionEquivOfDiffeoConjugate_symm_apply {E₁ E₂ 𝕜 : Type*} [Field 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f₁ : E₁ → E₁} {f₂ : E₂ → E₂} {r : ℕ∞ω}
    {H : E₁ ≃ₘ^r⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ E₂}
    (hconj : H.IsSmoothConjugacy f₁ f₂) (lam : 𝕜)
    (φ₁ : {φ₁ : E₁ → 𝕜 // IsKoopmanEigenfunctionOn Set.univ f₁ lam φ₁}) (y : E₂) :
    ((eigenfunctionEquivOfDiffeoConjugate hconj lam).symm φ₁).1 y = φ₁.1 (H.symm y) := rfl

end KoopmanPrelims

/-! ### 3. Snapshot Data Matrices, OC-DMD Objectives, and Sequential OC-KO Structure -/

section OCDMDObjectives

/-- Evaluate a vector observable `ψ : ℝⁿ → ℝ^{nL}` columnwise on snapshot matrix
`X : Matrix (Fin n) (Fin N) ℝ`, producing `Matrix (Fin nL) (Fin N) ℝ`. -/
def evalObsSnapshots {n nL N : ℕ} (ψ : (Fin n → ℝ) → (Fin nL → ℝ))
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin nL) (Fin N) ℝ :=
  Matrix.of fun i k ↦ ψ (fun r ↦ X r k) i

/-- Definitional unfolding of `evalObsSnapshots`. -/
theorem evalObsSnapshots_def {n nL N : ℕ} (ψ : (Fin n → ℝ) → (Fin nL → ℝ))
    (X : Matrix (Fin n) (Fin N) ℝ) :
    evalObsSnapshots ψ X = Matrix.of fun i k ↦ ψ (fun r ↦ X r k) i := rfl

/-- Entrywise evaluation of `evalObsSnapshots`. -/
@[simp, grind =]
theorem evalObsSnapshots_apply {n nL N : ℕ} (ψ : (Fin n → ℝ) → (Fin nL → ℝ))
    (X : Matrix (Fin n) (Fin N) ℝ) (i : Fin nL) (k : Fin N) :
    evalObsSnapshots ψ X i k = ψ (fun r ↦ X r k) i := rfl

/-- Direct OC-DMD objective functional: `‖[ψ(X_F); Y_P] - [K; W_h] * ψ(X_P)‖_F²`. -/
noncomputable def directOCDMDLoss {n p nL N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (ψ : (Fin n → ℝ) → (Fin nL → ℝ))
    (K : Matrix (Fin nL) (Fin nL) ℝ) (Wh : Matrix (Fin p) (Fin nL) ℝ) : ℝ :=
  ‖Matrix.fromRows (evalObsSnapshots ψ Xf) Yp -
    Matrix.fromRows K Wh * evalObsSnapshots ψ Xp‖ ^ 2

/-- Definitional unfolding of `directOCDMDLoss`. -/
theorem directOCDMDLoss_def {n p nL N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (ψ : (Fin n → ℝ) → (Fin nL → ℝ))
    (K : Matrix (Fin nL) (Fin nL) ℝ) (Wh : Matrix (Fin p) (Fin nL) ℝ) :
    directOCDMDLoss Xp Xf Yp ψ K Wh =
      ‖Matrix.fromRows (evalObsSnapshots ψ Xf) Yp -
        Matrix.fromRows K Wh * evalObsSnapshots ψ Xp‖ ^ 2 := rfl

/-- Sequential OC-DMD step 1 objective: `‖ψ_x(X_F) - K_1 * ψ_x(X_P)‖_F²`. -/
noncomputable def seqOCDMDStateLoss {n nx N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ) : ℝ :=
  ‖evalObsSnapshots ψx Xf - K₁ * evalObsSnapshots ψx Xp‖ ^ 2

/-- Definitional unfolding of `seqOCDMDStateLoss`. -/
theorem seqOCDMDStateLoss_def {n nx N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ) :
    seqOCDMDStateLoss Xp Xf ψx K₁ =
      ‖evalObsSnapshots ψx Xf - K₁ * evalObsSnapshots ψx Xp‖ ^ 2 := rfl

/-- Sequential OC-DMD step 2 objective: `‖Y_P - W_{h1} * [ψ_x(X_P); φ_y(X_P)]‖_F²`. -/
noncomputable def seqOCDMDOutputLoss {n p nx ny N : ℕ}
    (Xp : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (φy : (Fin n → ℝ) → (Fin ny → ℝ))
    (Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ) : ℝ :=
  let ψxy : (Fin n → ℝ) → (Fin (n + nx + ny) → ℝ) := fun x ↦ Fin.append (ψx x) (φy x)
  ‖Yp - Wh₁ * evalObsSnapshots ψxy Xp‖ ^ 2

/-- Definitional unfolding of `seqOCDMDOutputLoss`. -/
theorem seqOCDMDOutputLoss_def {n p nx ny N : ℕ}
    (Xp : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (φy : (Fin n → ℝ) → (Fin ny → ℝ))
    (Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ) :
    seqOCDMDOutputLoss Xp Yp ψx φy Wh₁ =
      ‖Yp - Wh₁ * evalObsSnapshots (fun x ↦ Fin.append (ψx x) (φy x)) Xp‖ ^ 2 := rfl

/-- Sequential OC-DMD step 3 objective:
`‖[φ_y(X_F); φ_{xy}(X_F)] - K_2 * [ψ_x(X_P); φ_y(X_P); φ_{xy}(X_P)]‖_F²`. -/
noncomputable def seqOCDMDClosureLoss {n nx ny nxy N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (φy : (Fin n → ℝ) → (Fin ny → ℝ))
    (φxy : (Fin n → ℝ) → (Fin nxy → ℝ))
    (K₂ : Matrix (Fin (ny + nxy)) (Fin (n + nx + (ny + nxy))) ℝ) : ℝ :=
  let φ2 : (Fin n → ℝ) → (Fin (ny + nxy) → ℝ) := fun x ↦ Fin.append (φy x) (φxy x)
  let ψall : (Fin n → ℝ) → (Fin (n + nx + (ny + nxy)) → ℝ) :=
    fun x ↦ Fin.append (ψx x) (φ2 x)
  ‖evalObsSnapshots φ2 Xf - K₂ * evalObsSnapshots ψall Xp‖ ^ 2

/-- Definitional unfolding of `seqOCDMDClosureLoss`. -/
theorem seqOCDMDClosureLoss_def {n nx ny nxy N : ℕ}
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ)
    (ψx : (Fin n → ℝ) → (Fin (n + nx) → ℝ))
    (φy : (Fin n → ℝ) → (Fin ny → ℝ))
    (φxy : (Fin n → ℝ) → (Fin nxy → ℝ))
    (K₂ : Matrix (Fin (ny + nxy)) (Fin (n + nx + (ny + nxy))) ℝ) :
    seqOCDMDClosureLoss Xp Xf ψx φy φxy K₂ =
      ‖evalObsSnapshots (fun x ↦ Fin.append (φy x) (φxy x)) Xf -
        K₂ * evalObsSnapshots
          (fun x ↦ Fin.append (ψx x) (Fin.append (φy x) (φxy x))) Xp‖ ^ 2 := rfl

/-- Squared Frobenius norm of a real matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Splitting of the squared Frobenius norm of a row-stacked difference
`‖fromRows A B‖² = ‖A‖² + ‖B‖²`. -/
theorem frobenius_norm_sq_fromRows {m₁ m₂ k : ℕ}
    (A : Matrix (Fin m₁) (Fin k) ℝ) (B : Matrix (Fin m₂) (Fin k) ℝ) :
    ‖Matrix.fromRows A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
  simp

/-- For valid snapshots `X_f = f(X_p)`, `Y_p = h(X_p)`, any `OCKoopmanRep` achieves zero
`directOCDMDLoss`. -/
theorem directOCDMDLoss_eq_zero_of_ockoopmanRep {n p nL N : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)} (R : OCKoopmanRep M f h nL)
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (hXp : ∀ k : Fin N, (fun r ↦ Xp r k) ∈ M)
    (hXf : ∀ k : Fin N, (fun r ↦ Xf r k) = f (fun r ↦ Xp r k))
    (hYp : ∀ k : Fin N, (fun r ↦ Yp r k) = h (fun r ↦ Xp r k)) :
    directOCDMDLoss Xp Xf Yp R.ψ R.K R.Wh = 0 := by
  rw [directOCDMDLoss_def]
  have heq : Matrix.fromRows (evalObsSnapshots R.ψ Xf) Yp -
      Matrix.fromRows R.K R.Wh * evalObsSnapshots R.ψ Xp = 0 := by
    rw [Matrix.fromRows_mul]
    ext (i | j) k
    · simp only [Matrix.sub_apply, Matrix.fromRows_apply_inl, evalObsSnapshots_apply,
        Matrix.zero_apply, sub_eq_zero]
      rw [hXf k, R.koopman_eq _ (hXp k)]
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    · simp only [Matrix.sub_apply, Matrix.fromRows_apply_inr,
        Matrix.zero_apply, sub_eq_zero]
      have hcol := congrFun (hYp k) j
      rw [hcol, R.output_eq _ (hXp k)]
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  rw [heq, norm_zero, sq, mul_zero]

/-- Block-structured sequential OC-KO representation:
`ψ(x) = [x, φ_x(x), φ_y(x), φ_{xy}(x)]`, `K` block-lower-triangular with `K₁` in the top-left
`(n + n_x) × (n + n_x)` block and `0` in the top-right block, and
`W_h = [W_{h11}, W_{h12}, W_{h13}, 0]`. -/
@[ext]
structure SeqOCKoopmanRep {n p : ℕ} (M : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin p → ℝ))
    (nx ny nxy : ℕ) where
  /-- State-dynamics nonlinear observables `φ_x : ℝⁿ → ℝ^{n_x}`. -/
  φx : (Fin n → ℝ) → (Fin nx → ℝ)
  /-- Output-parameterization observables `φ_y : ℝⁿ → ℝ^{n_y}`. -/
  φy : (Fin n → ℝ) → (Fin ny → ℝ)
  /-- Closure observables `φ_{xy} : ℝⁿ → ℝ^{n_{xy}}`. -/
  φxy : (Fin n → ℝ) → (Fin nxy → ℝ)
  /-- Top-left state Koopman block `K₁ = [[K₁₁, K₁₂], [K₂₁, K₂₂]]`. -/
  K₁ : Matrix (Fin (n + nx)) (Fin (n + nx)) ℝ
  /-- Bottom closure block `K₂ = [K₃₁ K₃₂ K₃₃ K₃₄; K₄₁ K₄₂ K₄₃ K₄₄]`. -/
  K₂ : Matrix (Fin (ny + nxy)) (Fin (n + nx + (ny + nxy))) ℝ
  /-- Output projection block `W_{h1} = [W_{h11}, W_{h12}, W_{h13}]`. -/
  Wh₁ : Matrix (Fin p) (Fin (n + nx + ny)) ℝ
  /-- State Koopman invariance on `M` for `ψ_x(x) = [x, φ_x(x)]`. -/
  state_koopman_eq :
    ∀ x ∈ M, stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x
  /-- Output equation on `M` using `[ψ_x(x), φ_y(x)]`. -/
  output_param_eq :
    ∀ x ∈ M, h x = Wh₁ *ᵥ Fin.append (stateInclusiveObs φx x) (φy x)
  /-- Closure Koopman equation on `M` for `[φ_y(x), φ_{xy}(x)]`. -/
  closure_koopman_eq :
    ∀ x ∈ M,
      Fin.append (φy (f x)) (φxy (f x)) =
        K₂ *ᵥ Fin.append (stateInclusiveObs φx x) (Fin.append (φy x) (φxy x))

/-- Combined dictionary `[x, φ_x(x), φ_y(x), φ_{xy}(x)]` of a `SeqOCKoopmanRep`. -/
def SeqOCKoopmanRep.fullObs {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) (x : Fin n → ℝ) :
    Fin (n + nx + (ny + nxy)) → ℝ :=
  Fin.append (stateInclusiveObs S.φx x) (Fin.append (S.φy x) (S.φxy x))

/-- Definitional unfolding of `SeqOCKoopmanRep.fullObs`. -/
theorem SeqOCKoopmanRep.fullObs_def {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) (x : Fin n → ℝ) :
    S.fullObs x = Fin.append (stateInclusiveObs S.φx x) (Fin.append (S.φy x) (S.φxy x)) := rfl

/-- Block matrix `K` of a `SeqOCKoopmanRep` with top-right zero block. -/
def SeqOCKoopmanRep.fullK {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) :
    Matrix (Fin (n + nx + (ny + nxy))) (Fin (n + nx + (ny + nxy))) ℝ :=
  (Matrix.fromRows
    ((Matrix.fromCols S.K₁ (0 : Matrix (Fin (n + nx)) (Fin (ny + nxy)) ℝ)).submatrix
      id finSumFinEquiv.symm)
    S.K₂).submatrix finSumFinEquiv.symm id

/-- Definitional unfolding of `SeqOCKoopmanRep.fullK`. -/
theorem SeqOCKoopmanRep.fullK_def {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) :
    S.fullK =
      (Matrix.fromRows
        ((Matrix.fromCols S.K₁ (0 : Matrix (Fin (n + nx)) (Fin (ny + nxy)) ℝ)).submatrix
          id finSumFinEquiv.symm)
        S.K₂).submatrix finSumFinEquiv.symm id := rfl

/-- Block output matrix `W_h = [W_{h1}, 0]` of a `SeqOCKoopmanRep`. -/
def SeqOCKoopmanRep.fullWh {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) :
    Matrix (Fin p) (Fin (n + nx + (ny + nxy))) ℝ :=
  let e : Fin (n + nx + ny) ⊕ Fin nxy ≃ Fin (n + nx + (ny + nxy)) :=
    finSumFinEquiv.trans (finCongr (Nat.add_assoc (n + nx) ny nxy))
  (Matrix.fromCols S.Wh₁ (0 : Matrix (Fin p) (Fin nxy) ℝ)).submatrix id e.symm

/-- Definitional unfolding of `SeqOCKoopmanRep.fullWh`. -/
theorem SeqOCKoopmanRep.fullWh_def {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) :
    S.fullWh =
      let e : Fin (n + nx + ny) ⊕ Fin nxy ≃ Fin (n + nx + (ny + nxy)) :=
        finSumFinEquiv.trans (finCongr (Nat.add_assoc (n + nx) ny nxy))
      (Matrix.fromCols S.Wh₁ (0 : Matrix (Fin p) (Fin nxy) ℝ)).submatrix id e.symm := rfl

/-- Block multiplication law `S.fullK *ᵥ S.fullObs x` for a `SeqOCKoopmanRep`. -/
theorem SeqOCKoopmanRep.fullK_mulVec_fullObs {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) (x : Fin n → ℝ) :
    S.fullK *ᵥ S.fullObs x =
      Fin.append (S.K₁ *ᵥ stateInclusiveObs S.φx x) (S.K₂ *ᵥ S.fullObs x) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hrow : finSumFinEquiv.symm (Fin.castAdd (ny + nxy) i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [SeqOCKoopmanRep.fullK, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      hrow, Matrix.fromRows_apply_inl, Fin.append_left, Fin.sum_univ_add]
    have hL : ∀ r : Fin (n + nx),
        finSumFinEquiv.symm (Fin.castAdd (ny + nxy) r) = Sum.inl r :=
      fun r ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
    have hR : ∀ s : Fin (ny + nxy),
        finSumFinEquiv.symm (Fin.natAdd (n + nx) s) = Sum.inr s :=
      fun s ↦ finSumFinEquiv.symm_apply_eq.mpr rfl
    simp [SeqOCKoopmanRep.fullObs, hL, hR]
  · have hrow : finSumFinEquiv.symm (Fin.natAdd (n + nx) j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [SeqOCKoopmanRep.fullK, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      hrow, Matrix.fromRows_apply_inr, Fin.append_right]

/-- Block output action `S.fullWh *ᵥ S.fullObs x` for a `SeqOCKoopmanRep`. -/
theorem SeqOCKoopmanRep.fullWh_mulVec_fullObs {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) (x : Fin n → ℝ) :
    S.fullWh *ᵥ S.fullObs x =
      S.Wh₁ *ᵥ Fin.append (stateInclusiveObs S.φx x) (S.φy x) := by
  let e : Fin (n + nx + ny) ⊕ Fin nxy ≃ Fin (n + nx + (ny + nxy)) :=
    finSumFinEquiv.trans (finCongr (Nat.add_assoc (n + nx) ny nxy))
  ext r
  simp only [SeqOCKoopmanRep.fullWh, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hzero : (∑ j : Fin nxy,
      (Matrix.fromCols S.Wh₁ (0 : Matrix (Fin p) (Fin nxy) ℝ)).submatrix id e.symm r
        (e (Sum.inr j)) * S.fullObs x (e (Sum.inr j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwh : (Matrix.fromCols S.Wh₁ (0 : Matrix (Fin p) (Fin nxy) ℝ)).submatrix id e.symm r
      (e (Sum.inl k)) = S.Wh₁ r k := by
    simp [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hwh]
  congr 1
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · have hidx : e (Sum.inl (Fin.castAdd ny a)) = Fin.castAdd (ny + nxy) a := by
      ext; rfl
    simp [SeqOCKoopmanRep.fullObs, hidx]
  · have hidx : e (Sum.inl (Fin.natAdd (n + nx) b)) =
        Fin.natAdd (n + nx) (Fin.castAdd nxy b) := by
      ext; simp [e]
    simp [SeqOCKoopmanRep.fullObs, hidx]

/-- Every `SeqOCKoopmanRep` induces a direct `OCKoopmanRep` of dimension `n + nx + (ny + nxy)`. -/
def SeqOCKoopmanRep.toOCKoopmanRep {n p nx ny nxy : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy) :
    OCKoopmanRep M f h (n + nx + (ny + nxy)) where
  ψ := S.fullObs
  K := S.fullK
  Wh := S.fullWh
  koopman_eq x hx := by
    rw [S.fullK_mulVec_fullObs x, ← S.state_koopman_eq x hx]
    simp only [SeqOCKoopmanRep.fullObs]
    rw [← S.closure_koopman_eq x hx]
  output_eq x hx := by
    rw [S.fullWh_mulVec_fullObs x]
    exact S.output_param_eq x hx

/-- On valid snapshots, a `SeqOCKoopmanRep` achieves zero loss in all three sequential OC-DMD
subproblems as well as zero direct OC-DMD loss. -/
theorem SeqOCKoopmanRep.seqOCDMD_losses_zero {n p nx ny nxy N : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (S : SeqOCKoopmanRep M f h nx ny nxy)
    (Xp Xf : Matrix (Fin n) (Fin N) ℝ) (Yp : Matrix (Fin p) (Fin N) ℝ)
    (hXp : ∀ k : Fin N, (fun r ↦ Xp r k) ∈ M)
    (hXf : ∀ k : Fin N, (fun r ↦ Xf r k) = f (fun r ↦ Xp r k))
    (hYp : ∀ k : Fin N, (fun r ↦ Yp r k) = h (fun r ↦ Xp r k)) :
    seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
      seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0 ∧
      seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 ∧
      directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seqOCDMDStateLoss_def]
    have heq : evalObsSnapshots (stateInclusiveObs S.φx) Xf -
        S.K₁ * evalObsSnapshots (stateInclusiveObs S.φx) Xp = 0 := by
      ext i k
      simp only [Matrix.sub_apply, evalObsSnapshots_apply, Matrix.zero_apply, sub_eq_zero]
      rw [hXf k, S.state_koopman_eq _ (hXp k)]
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [heq, norm_zero, sq, mul_zero]
  · rw [seqOCDMDOutputLoss_def]
    have heq : Yp - S.Wh₁ * evalObsSnapshots
        (fun x ↦ Fin.append (stateInclusiveObs S.φx x) (S.φy x)) Xp = 0 := by
      ext i k
      simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero]
      have hcol := congrFun (hYp k) i
      rw [hcol, S.output_param_eq _ (hXp k)]
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [heq, norm_zero, sq, mul_zero]
  · rw [seqOCDMDClosureLoss_def]
    have heq : evalObsSnapshots (fun x ↦ Fin.append (S.φy x) (S.φxy x)) Xf -
        S.K₂ * evalObsSnapshots S.fullObs Xp = 0 := by
      ext i k
      simp only [Matrix.sub_apply, evalObsSnapshots_apply, Matrix.zero_apply, sub_eq_zero]
      rw [hXf k, S.closure_koopman_eq _ (hXp k)]
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, SeqOCKoopmanRep.fullObs]
    change ‖evalObsSnapshots (fun x ↦ Fin.append (S.φy x) (S.φxy x)) Xf -
        S.K₂ * evalObsSnapshots S.fullObs Xp‖ ^ 2 = 0
    rw [heq, norm_zero, sq, mul_zero]
  · exact directOCDMDLoss_eq_zero_of_ockoopmanRep S.toOCKoopmanRep Xp Xf Yp hXp hXf hYp

end OCDMDObjectives

end Papers.arxiv_2106_15091
