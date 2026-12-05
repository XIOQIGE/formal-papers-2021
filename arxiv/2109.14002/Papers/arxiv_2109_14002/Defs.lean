module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Probability.Moments.Variance

/-!
# Separable Deep Neural Network Objectives, Alternating Minimization, and Vector Moments

Foundational definitions and moment identities for Sections 1, 2.1, and Appendix A of
Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):

1. **Separable architectures and training objectives (`separableDNN`, `generalSeparableObj`,
   `separableLSObj`)**: linear-in-`W`, nonlinear-in-`θ` forward map `G(y, W, θ) = W F(y, θ)` and
   general versus Tikhonov-regularized stochastic least-squares objectives.
2. **Alternating minimization and block coordinate descent (`IsAlternatingMinStep`,
   `IsBlockCoordDescentStep`)**: exact alternating updates and inexact iterative block coordinate
   descent updates with monotone objective descent.
3. **Euclidean random-vector moments (`popGram`, `TauCeti.covMatrix`, `secondMomentMatrix`)**:
   parallel-axis decomposition `Σ_δ + μ_δ μ_δᵀ = popGram`, positive semidefiniteness, and the
   Appendix A quadratic expectation–trace identity
   `E[δᵀ Λ δ] = tr(Λ Σ_δ) + μ_δᵀ Λ μ_δ`.

## Main declarations

- `Papers.arxiv_2109_14002.separableDNN`,
  `Papers.arxiv_2109_14002.generalSeparableObj`,
  `Papers.arxiv_2109_14002.separableLSObj`,
  `Papers.arxiv_2109_14002.separableLSObj_eq_generalSeparableObj`,
  `Papers.arxiv_2109_14002.separableLSObj_nonneg`.
- `Papers.arxiv_2109_14002.IsAlternatingMinStep`,
  `Papers.arxiv_2109_14002.monotone_descent_of_isAlternatingMinStep`,
  `Papers.arxiv_2109_14002.IsBlockCoordDescentStep`,
  `Papers.arxiv_2109_14002.IsAlternatingMinStep.toIsBlockCoordDescentStep`,
  `Papers.arxiv_2109_14002.monotone_descent_of_isBlockCoordDescentStep`.
- `Papers.arxiv_2109_14002.popGram_eq_secondMomentMatrix`,
  `Papers.arxiv_2109_14002.covMatrix_map_add_outer_eq_popGram`,
  `Papers.arxiv_2109_14002.posSemidef_popGram`,
  `Papers.arxiv_2109_14002.integral_dotProduct_mulVec_eq_trace_covMatrix_add`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 1 (`\label{eq:separableDNN}`, lines 118–121) & Section 2 (`\label{eq:objFull}`, lines
  132–147): `separableDNN`, `generalSeparableObj`,
  `separableLSObj`, `separableLSObj_eq_generalSeparableObj`, `separableLSObj_nonneg`.
- Section 2.1 (`\label{eq:optW}`, lines 152–168): `IsAlternatingMinStep`,
  `monotone_descent_of_isAlternatingMinStep`, `IsBlockCoordDescentStep`,
  `monotone_descent_of_isBlockCoordDescentStep`, `exists_isAlternatingMinStep_and_not`.
- Appendix A (`\label{sec:stochlinearTik}`, line 659): `popGram_eq_secondMomentMatrix`,
  `covMatrix_map_add_outer_eq_popGram`, `posSemidef_popGram`,
  `integral_dotProduct_mulVec_eq_trace_covMatrix_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_14002

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Separable Architecture and Stochastic Training Objectives -/

section SeparableArchitecture

variable {Y Θ nTarget nOut : Type*} [Fintype nOut] [DecidableEq nOut]

/-- Separable neural-network forward map `G(y, W, θ) = W F(y, θ)` applying linear output weights
`W : Matrix nTarget nOut ℝ` to a nonlinear feature extractor `F : Y → Θ → EuclideanSpace ℝ nOut`. -/
def separableDNN (W : Matrix nTarget nOut ℝ) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Y) (θ : Θ) : EuclideanSpace ℝ nTarget :=
  W.toEuclideanLin (F y θ)

theorem separableDNN_def (W : Matrix nTarget nOut ℝ) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Y) (θ : Θ) :
    separableDNN W F y θ = W.toEuclideanLin (F y θ) := by rfl

@[simp, grind =]
theorem separableDNN_apply (W : Matrix nTarget nOut ℝ) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Y) (θ : Θ) (i : nTarget) :
    separableDNN W F y θ i = ∑ j : nOut, W i j * F y θ j := by
  simp [separableDNN, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem separableDNN_zero_left (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Y) (θ : Θ) :
    separableDNN (0 : Matrix nTarget nOut ℝ) F y θ = 0 := by simp [separableDNN]

@[simp, grind =]
theorem separableDNN_add_left (W₁ W₂ : Matrix nTarget nOut ℝ)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Y) (θ : Θ) :
    separableDNN (W₁ + W₂) F y θ = separableDNN W₁ F y θ + separableDNN W₂ F y θ := by
  simp [separableDNN, map_add]

@[simp, grind =]
theorem separableDNN_sub_left (W₁ W₂ : Matrix nTarget nOut ℝ)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Y) (θ : Θ) :
    separableDNN (W₁ - W₂) F y θ = separableDNN W₁ F y θ - separableDNN W₂ F y θ := by
  simp [separableDNN, map_sub]

@[simp, grind =]
theorem separableDNN_neg_left (W : Matrix nTarget nOut ℝ)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Y) (θ : Θ) :
    separableDNN (-W) F y θ = -separableDNN W F y θ := by simp [separableDNN]

@[simp, grind =]
theorem separableDNN_smul_left (r : ℝ) (W : Matrix nTarget nOut ℝ)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Y) (θ : Θ) :
    separableDNN (r • W) F y θ = r • separableDNN W F y θ := by simp [separableDNN, map_smul]

end SeparableArchitecture

section GeneralSeparableObj

variable {Ω Y C Θ nTarget nOut : Type*} [MeasurableSpace Ω] [Fintype nOut] [DecidableEq nOut]

/-- General regularized stochastic objective `E[L(W F(y, θ), c)] + R(θ) + S(W)` for training a
separable network over input-target pairs `(y ω, c ω)` drawn from `(Ω, μ)`. -/
def generalSeparableObj (μ : Measure Ω) (y : Ω → Y) (c : Ω → C)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (loss : EuclideanSpace ℝ nTarget → C → ℝ)
    (regTheta : Θ → ℝ) (regW : Matrix nTarget nOut ℝ → ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : Θ) : ℝ :=
  (∫ ω, loss (separableDNN W F (y ω) θ) (c ω) ∂μ) + regTheta θ + regW W

theorem generalSeparableObj_def (μ : Measure Ω) (y : Ω → Y) (c : Ω → C)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (loss : EuclideanSpace ℝ nTarget → C → ℝ)
    (regTheta : Θ → ℝ) (regW : Matrix nTarget nOut ℝ → ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : Θ) :
    generalSeparableObj μ y c F loss regTheta regW W θ =
      (∫ ω, loss (separableDNN W F (y ω) θ) (c ω) ∂μ) + regTheta θ + regW W := by rfl

@[simp, grind =]
theorem generalSeparableObj_zero_measure (y : Ω → Y) (c : Ω → C)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (loss : EuclideanSpace ℝ nTarget → C → ℝ)
    (regTheta : Θ → ℝ) (regW : Matrix nTarget nOut ℝ → ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : Θ) :
    generalSeparableObj (0 : Measure Ω) y c F loss regTheta regW W θ = regTheta θ + regW W := by
  simp [generalSeparableObj]

/-- Pointwise nonnegativity of the loss and regularizers implies nonnegativity of
`generalSeparableObj`. -/
theorem generalSeparableObj_nonneg {μ : Measure Ω} {y : Ω → Y} {c : Ω → C}
    {F : Y → Θ → EuclideanSpace ℝ nOut} {loss : EuclideanSpace ℝ nTarget → C → ℝ}
    {regTheta : Θ → ℝ} {regW : Matrix nTarget nOut ℝ → ℝ}
    {W : Matrix nTarget nOut ℝ} {θ : Θ}
    (hloss : ∀ u z, 0 ≤ loss u z) (hθ : 0 ≤ regTheta θ) (hW : 0 ≤ regW W) :
    0 ≤ generalSeparableObj μ y c F loss regTheta regW W θ :=
  add_nonneg (add_nonneg (integral_nonneg fun ω ↦ hloss _ (c ω)) hθ) hW

end GeneralSeparableObj

section SeparableLSObj

variable {Ω Y nTarget nOut nTheta nReg : Type*} [MeasurableSpace Ω]
  [Fintype nTarget] [Fintype nOut] [DecidableEq nOut] [Fintype nReg]

/-- Stochastic Tikhonov-regularized least-squares objective
`Φ(W, θ) = E[(1 / 2) * ‖W F(y, θ) - c‖₂²] + (α / 2) * ‖L θ‖₂² + (lam / 2) * ‖W‖_F²`
for training a separable architecture. -/
def separableLSObj (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) : ℝ :=
  (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2 ∂μ) +
    (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2

theorem separableLSObj_def (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    separableLSObj μ y c F L α lam W θ =
      (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2 ∂μ) +
        (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 := by rfl

@[simp, grind =]
theorem separableLSObj_zero_measure (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    separableLSObj (0 : Measure Ω) y c F L α lam W θ =
      (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 := by simp [separableLSObj]

/-- `separableLSObj` is the specialization of `generalSeparableObj` to the squared Euclidean loss
`(u, z) ↦ (1 / 2) * ‖u - z‖²`, nonlinear Tikhonov regularizer `θ ↦ (α / 2) * ‖L θ‖²`, and
Frobenius weight regularizer `M ↦ (lam / 2) * ‖M‖_F²`. -/
theorem separableLSObj_eq_generalSeparableObj (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    separableLSObj μ y c F L α lam W θ =
      generalSeparableObj μ y c F
        (fun u z ↦ (1 / 2 : ℝ) * ‖u - z‖ ^ 2)
        (fun τ ↦ (α / 2) * ‖L τ‖ ^ 2)
        (fun M ↦ (lam / 2) * ‖M‖ ^ 2) W θ := by rfl

/-- When the Tikhonov parameters satisfy `0 ≤ α` and `0 ≤ lam`, `separableLSObj` is nonnegative. -/
theorem separableLSObj_nonneg (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    0 ≤ separableLSObj μ y c F L α lam W θ := by
  rw [separableLSObj_eq_generalSeparableObj]
  exact generalSeparableObj_nonneg (fun _ _ ↦ by positivity) (by positivity) (by positivity)

end SeparableLSObj

/-! ### 2. Alternating Minimization and Block Coordinate Descent -/

section AlternatingMinimization

/-- One exact alternating-minimization step `(W_next, θ_next)` from previous nonlinear parameter
`θ_prev` for a two-block objective `Φ : W → Θ → ℝ`: `W_next` globally minimizes `W ↦ Φ W θ_prev`
and `θ_next` globally minimizes `θ ↦ Φ W_next θ`. -/
def IsAlternatingMinStep {W Θ : Type*} (Φ : W → Θ → ℝ)
    (θ_prev : Θ) (W_next : W) (θ_next : Θ) : Prop :=
  (∀ W' : W, Φ W_next θ_prev ≤ Φ W' θ_prev) ∧ (∀ θ' : Θ, Φ W_next θ_next ≤ Φ W_next θ')

theorem isAlternatingMinStep_def {W Θ : Type*} (Φ : W → Θ → ℝ)
    (θ_prev : Θ) (W_next : W) (θ_next : Θ) :
    IsAlternatingMinStep Φ θ_prev W_next θ_next ↔
      (∀ W' : W, Φ W_next θ_prev ≤ Φ W' θ_prev) ∧
        (∀ θ' : Θ, Φ W_next θ_next ≤ Φ W_next θ') := by rfl

@[simp, grind =]
theorem isAlternatingMinStep_iff {W Θ : Type*} {Φ : W → Θ → ℝ}
    {θ_prev : Θ} {W_next : W} {θ_next : Θ} :
    IsAlternatingMinStep Φ θ_prev W_next θ_next ↔
      (∀ W' : W, Φ W_next θ_prev ≤ Φ W' θ_prev) ∧
        (∀ θ' : Θ, Φ W_next θ_next ≤ Φ W_next θ') := by rfl

/-- Half-step descent: the `θ`-update in an alternating-minimization step satisfies
`Φ W_next θ_next ≤ Φ W_next θ_prev`. -/
theorem IsAlternatingMinStep.le_mid {W Θ : Type*} {Φ : W → Θ → ℝ}
    {θ_prev : Θ} {W_next : W} {θ_next : Θ}
    (h : IsAlternatingMinStep Φ θ_prev W_next θ_next) :
    Φ W_next θ_next ≤ Φ W_next θ_prev := h.2 θ_prev

/-- Half-step descent: the `W`-update in an alternating-minimization step satisfies
`Φ W_next θ_prev ≤ Φ W_prev θ_prev` for every previous weight `W_prev`. -/
theorem IsAlternatingMinStep.mid_le_prev {W Θ : Type*} {Φ : W → Θ → ℝ}
    {θ_prev : Θ} {W_next : W} {θ_next : Θ}
    (h : IsAlternatingMinStep Φ θ_prev W_next θ_next) (W_prev : W) :
    Φ W_next θ_prev ≤ Φ W_prev θ_prev := h.1 W_prev

/-- Full-step monotone descent: an exact alternating-minimization step satisfies
`Φ W_next θ_next ≤ Φ W_prev θ_prev` for every previous weight `W_prev`. -/
theorem IsAlternatingMinStep.le_prev {W Θ : Type*} {Φ : W → Θ → ℝ}
    {θ_prev : Θ} {W_next : W} {θ_next : Θ}
    (h : IsAlternatingMinStep Φ θ_prev W_next θ_next) (W_prev : W) :
    Φ W_next θ_next ≤ Φ W_prev θ_prev := h.le_mid.trans (h.mid_le_prev W_prev)

/-- Multi-step monotone descent along any sequence of exact alternating-minimization steps. -/
theorem monotone_descent_of_isAlternatingMinStep {W Θ : Type*} {Φ : W → Θ → ℝ}
    {W_seq : ℕ → W} {θ_seq : ℕ → Θ}
    (hstep : ∀ k, IsAlternatingMinStep Φ (θ_seq k) (W_seq (k + 1)) (θ_seq (k + 1)))
    {j k : ℕ} (hjk : j ≤ k) :
    Φ (W_seq k) (θ_seq k) ≤ Φ (W_seq j) (θ_seq j) := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih => exact (hstep m).le_prev (W_seq m) |>.trans ih

/-- One inexact block-coordinate-descent step `(W_next, θ_next)` from `(W_prev, θ_prev)`:
approximating the alternating minimizations via iterative block updates that do not increase `Φ`
on each block (`Φ W_next θ_prev ≤ Φ W_prev θ_prev` and `Φ W_next θ_next ≤ Φ W_next θ_prev`). -/
def IsBlockCoordDescentStep {W Θ : Type*} (Φ : W → Θ → ℝ)
    (W_prev : W) (θ_prev : Θ) (W_next : W) (θ_next : Θ) : Prop :=
  Φ W_next θ_prev ≤ Φ W_prev θ_prev ∧ Φ W_next θ_next ≤ Φ W_next θ_prev

theorem isBlockCoordDescentStep_def {W Θ : Type*} (Φ : W → Θ → ℝ)
    (W_prev : W) (θ_prev : Θ) (W_next : W) (θ_next : Θ) :
    IsBlockCoordDescentStep Φ W_prev θ_prev W_next θ_next ↔
      Φ W_next θ_prev ≤ Φ W_prev θ_prev ∧ Φ W_next θ_next ≤ Φ W_next θ_prev := by rfl

@[simp, grind =]
theorem isBlockCoordDescentStep_iff {W Θ : Type*} {Φ : W → Θ → ℝ}
    {W_prev : W} {θ_prev : Θ} {W_next : W} {θ_next : Θ} :
    IsBlockCoordDescentStep Φ W_prev θ_prev W_next θ_next ↔
      Φ W_next θ_prev ≤ Φ W_prev θ_prev ∧ Φ W_next θ_next ≤ Φ W_next θ_prev := by rfl

/-- Every exact alternating-minimization step is a block-coordinate-descent step from any
previous linear weight `W_prev`. -/
theorem IsAlternatingMinStep.toIsBlockCoordDescentStep {W Θ : Type*} {Φ : W → Θ → ℝ}
    {θ_prev : Θ} {W_next : W} {θ_next : Θ}
    (h : IsAlternatingMinStep Φ θ_prev W_next θ_next) (W_prev : W) :
    IsBlockCoordDescentStep Φ W_prev θ_prev W_next θ_next :=
  ⟨h.mid_le_prev W_prev, h.le_mid⟩

/-- Multi-step monotone descent along any sequence of block-coordinate-descent steps. -/
theorem monotone_descent_of_isBlockCoordDescentStep {W Θ : Type*} {Φ : W → Θ → ℝ}
    {W_seq : ℕ → W} {θ_seq : ℕ → Θ}
    (hstep : ∀ k, IsBlockCoordDescentStep Φ (W_seq k) (θ_seq k) (W_seq (k + 1)) (θ_seq (k + 1)))
    {j k : ℕ} (hjk : j ≤ k) :
    Φ (W_seq k) (θ_seq k) ≤ Φ (W_seq j) (θ_seq j) := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih => exact ((hstep m).2.trans (hstep m).1).trans ih

/-- Nontrivial positive and negative witnesses for `IsAlternatingMinStep` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isAlternatingMinStep_and_not :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w θ ↦ ‖w‖ ^ 2 + ‖θ‖ ^ 2
    (∃ w_next θ_next : EuclideanSpace ℝ (Fin 2),
      IsAlternatingMinStep Φ (PiLp.single 2 (0 : Fin 2) 1) w_next θ_next) ∧
    (∃ w_next θ_next : EuclideanSpace ℝ (Fin 2),
      ¬ IsAlternatingMinStep Φ (PiLp.single 2 (0 : Fin 2) 1) w_next θ_next) := by
  refine ⟨⟨0, 0, ⟨fun w' ↦ by simp, fun θ' ↦ by simp⟩⟩,
    ⟨PiLp.single 2 (0 : Fin 2) 1, 0, fun h ↦ ?_⟩⟩
  have h0 := h.1 0
  simp [PiLp.norm_single] at h0
  linarith

end AlternatingMinimization

/-! ### 3. Euclidean Random-Vector Means, Covariances, and Expectation–Trace Identity -/

section VectorMoments

variable {Ω m : Type*} [MeasurableSpace Ω]

/-- `ProbabilityTheory.popGram` coincides definitionally with
`ProbabilityTheory.secondMomentMatrix`. -/
theorem popGram_eq_secondMomentMatrix (μ : Measure Ω) (δ : Ω → EuclideanSpace ℝ m) :
    popGram μ δ = secondMomentMatrix μ δ := rfl

/-- Parallel-axis identity `TauCeti.covMatrix (μ.map δ) + μ_δ μ_δᵀ = E[δ δᵀ]` (`popGram μ δ`) on
a probability space. -/
theorem covMatrix_map_add_outer_eq_popGram [Fintype m] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ : Ω → EuclideanSpace ℝ m} (hδ : MemLp δ 2 μ) :
    TauCeti.covMatrix (μ.map δ) +
        Matrix.vecMulVec (∫ ω, δ ω ∂μ).ofLp (∫ ω, δ ω ∂μ).ofLp =
      popGram μ δ := by
  rw [popGram_eq_secondMomentMatrix, secondMomentMatrix_eq_covMatrix_add_outer hδ]

/-- The population second-moment matrix `popGram μ δ` is positive semidefinite for any
square-integrable Euclidean random vector `δ`. -/
theorem posSemidef_popGram [Fintype m] {μ : Measure Ω} {δ : Ω → EuclideanSpace ℝ m}
    (hδ : MemLp δ 2 μ) : (popGram μ δ).PosSemidef := by
  rw [popGram_eq_secondMomentMatrix]
  exact posSemidef_secondMomentMatrix hδ

/-- **Quadratic Expectation–Trace Identity**: for any square matrix `Λ : Matrix m m ℝ` and random
vector `δ : Ω → EuclideanSpace ℝ m` with finite second moment on a probability space,
`E[δᵀ Λ δ] = tr(Λ Σ_δ) + μ_δᵀ Λ μ_δ` where `Σ_δ = TauCeti.covMatrix (μ.map δ)` and
`μ_δ = (∫ ω, δ ω ∂μ).ofLp`. -/
theorem integral_dotProduct_mulVec_eq_trace_covMatrix_add [Fintype m] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Λ : Matrix m m ℝ) {δ : Ω → EuclideanSpace ℝ m}
    (hδ : MemLp δ 2 μ) :
    (∫ ω, (δ ω).ofLp ⬝ᵥ (Λ *ᵥ (δ ω).ofLp) ∂μ) =
      (Λ * TauCeti.covMatrix (μ.map δ)).trace +
        (∫ ω, δ ω ∂μ).ofLp ⬝ᵥ (Λ *ᵥ (∫ ω, δ ω ∂μ).ofLp) := by
  classical
  have hinner := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hδ hδ (1 : Matrix m m ℝ) Λ
  have hlhs : ∀ ω, ⟪(1 : Matrix m m ℝ).toEuclideanLin (δ ω), Λ.toEuclideanLin (δ ω)⟫_ℝ =
      (δ ω).ofLp ⬝ᵥ (Λ *ᵥ (δ ω).ofLp) := fun ω ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [hlhs] at hinner
  rw [hinner, Matrix.transpose_one, Matrix.one_mul,
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    secondMomentMatrix_eq_covMatrix_add_outer hδ, Matrix.mul_add, Matrix.trace_add]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end VectorMoments

end Papers.arxiv_2109_14002
