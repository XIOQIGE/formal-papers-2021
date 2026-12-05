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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2103_03613.Contraction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5: Feedback Design, Polytopic LDIs, and Nonlinear Differential Contraction

Formalization of Section 5 of Kousoulidis and Forni, *Polyhedral Lyapunov Functions with Fixed
Complexity* (`arXiv:2103.03613v1`), under standard Lean axioms:

1. **Output- and state-feedback contraction design**: `closedLoopMatrix A B K C`,
   `IsFeedbackContractingMatrix V A B C η K M`, `feedbackContractingRates`,
   `feedbackContractingGap`, fixed-`V` convexity in `(K, M, η)`, and closed-loop geometric
   contraction, `polyGauge` decay, norm bounds, and convergence to `0`.
2. **Polytopic contraction over convex hulls**: explicit convex-weight formula for `convexHull`,
   convexity of `{A | ∃ M, IsContractingMatrix V A η M}`, common contraction over `convexHull
   (Set.range A_)`, and bilinear output/state-feedback contraction over hulls of `A_`, `B_`.
3. **LTV, LPV, and switching polytopic LDI trajectories**: master AC subdifferential Grönwall
   theorem `polyGauge_le_exp_mul_of_ac_subdifferential` with applications to AC, Carathéodory
   (`AEStronglyMeasurable`), `HasDerivAt`, and `ODE.IsDiffInclusionSol` trajectories of
   open-loop and feedback-controlled polytopic LDIs.
4. **Nonlinear differential contraction**: `jacobianMatrix f x`, variational decay along
   `δx' = ∂f(x) δx`, and global incremental contraction `polyGauge V (x t - y t) ≤ exp (-η * t) *
   polyGauge V (x 0 - y 0)` when `∂f(z) ∈ convexHull ℝ (Set.range A_)` everywhere.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses on `crossPolytopeMatrix`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`), Section ``:
  - Subsection ``, ``:
    `closedLoopMatrix`, `closedLoopMatrix_one_right`, `IsFeedbackContractingMatrix`,
    `feedbackContractingRates`, `feedbackContractingGap`,
    `convex_setOf_isFeedbackContractingMatrix`,
    `polyGauge_le_exp_mul_of_isFeedbackContractingMatrix`, `polyGauge_le_exp_mul_of_stateFeedback`.
  - Subsection ``, ``:
    `mem_convexHull_range_iff_exists_weights`, `exists_isContractingMatrix_of_mem_convexHull`,
    `exists_isFeedbackContractingMatrix_of_mem_convexHull`, `polyGauge_le_exp_mul_of_ldi_ac`,
    `polyGauge_le_exp_mul_of_ldi_caratheodory`, `polyGauge_le_exp_mul_of_ldi_hasDerivAt`,
    `polyGauge_le_exp_mul_of_feedbackLDI_ac`, `polyGauge_le_exp_mul_of_feedbackLDI_hasDerivAt`.
  - Nonlinear differential contraction (``): `jacobianMatrix`,
    `polyGauge_variational_le_exp_mul_of_hasDerivAt`, `subdifferential_nonlinear_diff_le`,
    `polyGauge_sub_le_exp_mul_of_nonlinear_hasDerivAt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2103_03613

/-! ### 1. Output-Feedback and State-Feedback Contraction Design -/

section FeedbackDesign

/-- Closed-loop state matrix `A + B * K * C` for `dx/dt = A x + B u`, `y = C x`, `u = K y`. -/
def closedLoopMatrix {n p r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := A + B * K * C

/-- Definitional unfolding of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def {n p r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) : closedLoopMatrix A B K C = A + B * K * C := rfl

@[simp, grind =]
theorem closedLoopMatrix_one_right {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin n) ℝ) :
    closedLoopMatrix A B K (1 : Matrix (Fin n) (Fin n) ℝ) = A + B * K := by
  simp [closedLoopMatrix_def]

/-- Action of `closedLoopMatrix A B K C` on a vector, decomposing into `A x + B (K (C x))`. -/
theorem closedLoopMatrix_mulVec {n p r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (x : Fin n → ℝ) :
    closedLoopMatrix A B K C *ᵥ x = A *ᵥ x + B *ᵥ (K *ᵥ (C *ᵥ x)) := by
  rw [closedLoopMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Output-feedback Metzler contraction condition for `A + B * K * C`. -/
def IsFeedbackContractingMatrix {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (η : ℝ) (K : Matrix (Fin p) (Fin r) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsContractingMatrix V (closedLoopMatrix A B K C) η M

/-- Definitional unfolding of `IsFeedbackContractingMatrix`. -/
theorem isFeedbackContractingMatrix_def {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (η : ℝ) (K : Matrix (Fin p) (Fin r) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    IsFeedbackContractingMatrix V A B C η K M ↔
      IsContractingMatrix V (closedLoopMatrix A B K C) η M := Iff.rfl

@[simp, grind =]
theorem isFeedbackContractingMatrix_iff {n m p r : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} :
    IsFeedbackContractingMatrix V A B C η K M ↔
      IsContractingMatrix V (closedLoopMatrix A B K C) η M := Iff.rfl

/-- Explicit column-sum, intertwining, and Metzler equations for output-feedback contraction. -/
theorem isFeedbackContractingMatrix_iff_equations {n m p r : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} :
    IsFeedbackContractingMatrix V A B C η K M ↔
      (∀ j : Fin m, ∑ i : Fin m, M i j = -η) ∧ (A + B * K * C) * V = V * M ∧ M.IsMetzler := by
  rw [isFeedbackContractingMatrix_iff, isContractingMatrix_iff, closedLoopMatrix_def]

/-- State-feedback specialization (`C = 1`) of `IsFeedbackContractingMatrix`. -/
theorem isFeedbackContractingMatrix_one_right_iff {n m p : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {η : ℝ}
    {K : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin m) (Fin m) ℝ} :
    IsFeedbackContractingMatrix V A B (1 : Matrix (Fin n) (Fin n) ℝ) η K M ↔
      IsContractingMatrix V (A + B * K) η M := by
  rw [isFeedbackContractingMatrix_iff, closedLoopMatrix_one_right]

/-- Set of contraction rates achievable by some output-feedback gain `K` and certificate `M`. -/
def feedbackContractingRates {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) : Set ℝ :=
  {η | ∃ (K : Matrix (Fin p) (Fin r) ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
    IsFeedbackContractingMatrix V A B C η K M}

@[simp, grind =]
theorem mem_feedbackContractingRates_iff {n m p r : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} :
    η ∈ feedbackContractingRates V A B C ↔
      ∃ (K : Matrix (Fin p) (Fin r) ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
        IsFeedbackContractingMatrix V A B C η K M := Iff.rfl

/-- Supremal feedback contraction rate for `(V, A, B, C)`. -/
noncomputable def feedbackContractingGap {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) : ℝ := sSup (feedbackContractingRates V A B C)

/-- Definitional unfolding of `feedbackContractingGap`. -/
theorem feedbackContractingGap_def {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) :
    feedbackContractingGap V A B C = sSup (feedbackContractingRates V A B C) := rfl

/-- For fixed `K`, closed-loop contraction rates are bounded above (`0 < n`,
`HasZeroMemInterior V`). -/
theorem bddAbove_contractingRates_closedLoopMatrix {n m p r : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) :
    BddAbove (contractingRates V (closedLoopMatrix A B K C)) :=
  bddAbove_contractingRates hn hV (closedLoopMatrix A B K C)

/-- When `B = 1`, `C = 1`, any base certificate `(η₀, M₀)` extends to arbitrarily large rates
`η` via `K = (η₀ - η) • 1`. -/
theorem exists_isFeedbackContractingMatrix_of_rate {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η₀ : ℝ} {M₀ : Matrix (Fin m) (Fin m) ℝ}
    (hM₀ : IsContractingMatrix V A η₀ M₀) (η : ℝ) :
    ∃ (K : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      IsFeedbackContractingMatrix V A (1 : Matrix (Fin n) (Fin n) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) η K M := by
  let c : ℝ := η₀ - η
  refine ⟨c • 1, M₀ + c • 1, ?_⟩
  rw [isFeedbackContractingMatrix_iff_equations]
  refine ⟨fun j ↦ ?_, ?_, (Matrix.isMetzler_add_smul_one_iff M₀ c).mpr hM₀.isMetzler⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      hM₀.colSum_eq j, ← Finset.mul_sum]
    have hsum1 : ∑ i : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j = 1 := by simp [Matrix.one_apply]
    rw [hsum1, mul_one]; dsimp only [c]; ring
  · simp only [Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, hM₀.mul_eq]

/-- **Convexity of fixed-`V` feedback LP feasibility**: convex combinations of feasible triples
`(K, M, η)` remain feasible for `IsFeedbackContractingMatrix`. -/
theorem IsFeedbackContractingMatrix.convex_comb {n m p r : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin r) (Fin n) ℝ}
    {η₁ η₂ : ℝ} {K₁ K₂ : Matrix (Fin p) (Fin r) ℝ} {M₁ M₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : IsFeedbackContractingMatrix V A B C η₁ K₁ M₁)
    (h₂ : IsFeedbackContractingMatrix V A B C η₂ K₂ M₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeedbackContractingMatrix V A B C (a * η₁ + b * η₂) (a • K₁ + b • K₂) (a • M₁ + b • M₂) := by
  rw [isFeedbackContractingMatrix_iff_equations] at h₁ h₂ ⊢
  refine ⟨fun j ↦ ?_, ?_, (h₁.2.2.smul ha).add (h₂.2.2.smul hb)⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁.1 j, h₂.1 j]; ring
  · calc (A + B * (a • K₁ + b • K₂) * C) * V
        = a • ((A + B * K₁ * C) * V) + b • ((A + B * K₂ * C) * V) := by
          have hA : A = a • A + b • A := by rw [← add_smul, hab, one_smul]
          conv_lhs => rw [hA]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
          abel
      _ = V * (a • M₁ + b • M₂) := by
          rw [h₁.2.1, h₂.2.1]; simp only [Matrix.mul_add, Matrix.mul_smul]

/-- For fixed `(V, A, B, C)`, the joint feasibility set in `(K, M, η)` is convex. -/
theorem convex_setOf_isFeedbackContractingMatrix {n m p r : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) :
    Convex ℝ {q : Matrix (Fin p) (Fin r) ℝ × Matrix (Fin m) (Fin m) ℝ × ℝ |
      IsFeedbackContractingMatrix V A B C q.2.2 q.1 q.2.1} :=
  fun ⟨_, _, _⟩ h₁ ⟨_, _, _⟩ h₂ _ _ ha hb hab ↦ h₁.convex_comb h₂ ha hb hab

/-- Nonnegative cone scaling for homogeneous feedback contraction (`A = 0`). -/
theorem IsFeedbackContractingMatrix.smul_nonneg_of_zero {n m p r : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin r) (Fin n) ℝ}
    {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V 0 B C η K M) {c : ℝ} (hc : 0 ≤ c) :
    IsFeedbackContractingMatrix V 0 B C (c * η) (c • K) (c • M) := by
  rw [isFeedbackContractingMatrix_iff_equations] at hM ⊢
  refine ⟨fun j ↦ ?_, ?_, hM.2.2.smul hc⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hM.1 j]; ring
  · simpa [zero_add, Matrix.mul_smul, Matrix.smul_mul] using
      congrArg (fun X ↦ c • X) hM.2.1

/-- Equivalence between geometric contraction of `closedLoopMatrix A B K C` and existence of
`η > 0` and a Metzler certificate `M`. -/
theorem isGeoContracting_closedLoopMatrix_iff {n m p r : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (K : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ) :
    IsGeoContracting V (closedLoopMatrix A B K C) ↔
      ∃ η : ℝ, 0 < η ∧ ∃ M : Matrix (Fin m) (Fin m) ℝ,
        IsFeedbackContractingMatrix V A B C η K M := by
  simpa only [isFeedbackContractingMatrix_iff] using
    isGeoContracting_iff_exists_pos_isContractingMatrix hV (closedLoopMatrix A B K C)

/-- Closed-loop `polyGauge` exponential decay under output feedback `u = K * (C * x)`. -/
theorem polyGauge_le_exp_mul_of_isFeedbackContractingMatrix {n m p r : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ}
    {K : Matrix (Fin p) (Fin r) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V A B C η K M) {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
  polyGauge_le_exp_mul_of_hasDerivAt hV hM ht fun τ hτ ↦ by
    simpa only [closedLoopMatrix_mulVec] using hx τ hτ

/-- Closed-loop Euclidean-norm exponential decay bound under output feedback `u = K * (C * x)`. -/
theorem exists_const_pos_norm_le_exp_mul_of_isFeedbackContractingMatrix {n m p r : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ}
    {K : Matrix (Fin p) (Fin r) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V A B C η K M) :
    ∃ K_norm : ℝ, 0 < K_norm ∧ ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
      (∀ τ ∈ Set.Icc 0 t,
        HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ) →
        ‖x t‖ ≤ K_norm * Real.exp (-η * t) * ‖x 0‖ := by
  obtain ⟨K_norm, hK_pos, hK⟩ := exists_const_pos_norm_le_exp_mul_of_isContractingMatrix hV hM
  exact ⟨K_norm, hK_pos, fun x t ht hx ↦
    hK x t ht fun τ hτ ↦ by simpa only [closedLoopMatrix_mulVec] using hx τ hτ⟩

/-- Global asymptotic convergence `x t → 0` under output feedback with `η > 0`. -/
theorem tendsto_zero_of_isFeedbackContractingMatrix {n m p r : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {K : Matrix (Fin p) (Fin r) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V A B C η K M) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0,
      HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isContractingMatrix hV hη hM fun τ hτ ↦ by
    simpa only [closedLoopMatrix_mulVec] using hx τ hτ

/-- State-feedback specialization (`C = 1`): `polyGauge` decay along `dx/dt = A x + B (K x)`. -/
theorem polyGauge_le_exp_mul_of_stateFeedback {n m p : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {η : ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V A B (1 : Matrix (Fin n) (Fin n) ℝ) η K M) {t : ℝ}
    (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (x τ).ofLp))) τ) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
  polyGauge_le_exp_mul_of_isFeedbackContractingMatrix hV hM ht fun τ hτ ↦ by
    simpa only [Matrix.one_mulVec] using hx τ hτ

/-- State-feedback specialization (`C = 1`): asymptotic convergence `x t → 0` for `η > 0`. -/
theorem tendsto_zero_of_stateFeedback {n m p : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {η : ℝ} (hη : 0 < η) {K : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsFeedbackContractingMatrix V A B (1 : Matrix (Fin n) (Fin n) ℝ) η K M)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0,
      HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (x τ).ofLp))) τ) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isFeedbackContractingMatrix hV hη hM fun τ hτ ↦ by
    simpa only [Matrix.one_mulVec] using hx τ hτ

end FeedbackDesign

/-! ### 2. Polytopic Contraction Over Convex Hulls -/

section PolytopicHull

/-- Explicit convex-combination characterization of `convexHull ℝ (Set.range f)` for a finite
family `f : Fin N → E`. -/
theorem mem_convexHull_range_iff_exists_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (f : Fin N → E) {x : E} :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ p : Fin N → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k : Fin N, p k = 1 ∧ x = ∑ k : Fin N, p k • f k := by
  constructor
  · intro hx
    let S : Set E :=
      {y | ∃ p : Fin N → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k : Fin N, p k = 1 ∧ y = ∑ k : Fin N, p k • f k}
    have hsub : Set.range f ⊆ S := by
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply]⟩
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    have hconv : Convex ℝ S := by
      rintro _ ⟨p₁, hp₁0, hp₁1, rfl⟩ _ ⟨p₂, hp₂0, hp₂1, rfl⟩ a b ha hb hab
      refine ⟨fun k ↦ a * p₁ k + b * p₂ k,
        fun k ↦ add_nonneg (mul_nonneg ha (hp₁0 k)) (mul_nonneg hb (hp₂0 k)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁1, hp₂1, mul_one, hab]
      · simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    exact convexHull_min hsub hconv hx
  · rintro ⟨p, hp0, hp1, rfl⟩
    exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun k _ ↦ hp0 k) hp1
      fun k _ ↦ subset_convexHull ℝ (Set.range f) ⟨k, rfl⟩

/-- Convex combination of two `IsContractingMatrix` certificates. -/
theorem IsContractingMatrix.convex_comb {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℝ} {η₁ η₂ : ℝ} {M₁ M₂ : Matrix (Fin m) (Fin m) ℝ}
    (h₁ : IsContractingMatrix V A₁ η₁ M₁) (h₂ : IsContractingMatrix V A₂ η₂ M₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsContractingMatrix V (a • A₁ + b • A₂) (a * η₁ + b * η₂) (a • M₁ + b • M₂) := by
  rw [isContractingMatrix_iff]
  refine ⟨fun j ↦ ?_, ?_, (h₁.isMetzler.smul ha).add (h₂.isMetzler.smul hb)⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁.colSum_eq j, h₂.colSum_eq j]; ring
  · calc (a • A₁ + b • A₂) * V = a • (A₁ * V) + b • (A₂ * V) := by
          simp only [Matrix.add_mul, Matrix.smul_mul]
      _ = V * (a • M₁ + b • M₂) := by
          rw [h₁.mul_eq, h₂.mul_eq]; simp only [Matrix.mul_add, Matrix.mul_smul]

/-- For fixed `V` and rate `η`, the set of matrices `A` admitting a Metzler certificate `M` is
convex. -/
theorem convex_setOf_exists_isContractingMatrix {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (η : ℝ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ |
      ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M} := by
  rintro A₁ ⟨M₁, h₁⟩ A₂ ⟨M₂, h₂⟩ a b ha hb hab
  refine ⟨a • M₁ + b • M₂, ?_⟩
  have hη : a * η + b * η = η := by
    calc a * η + b * η = (a + b) * η := by ring
      _ = η := by rw [hab, one_mul]
  simpa only [hη] using h₁.convex_comb h₂ ha hb

/-- Finite-corner common polytopic contraction over `convexHull ℝ (Set.range A_)`. -/
theorem exists_isContractingMatrix_of_mem_convexHull {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_)) :
    ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact ⟨M_ k, hM k⟩)
    (convex_setOf_exists_isContractingMatrix V η) hA

/-- Common geometric contraction on `convexHull ℝ (Set.range A_)` when `η > 0` and
`HasZeroMemInterior V`. -/
theorem isGeoContracting_of_mem_convexHull {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_)) :
    IsGeoContracting V A := by
  obtain ⟨M, hMA⟩ := exists_isContractingMatrix_of_mem_convexHull hM hA
  exact (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mpr ⟨η, hη, M, hMA⟩

/-- Uniform Lyapunov subdifferential descent across every `A ∈ convexHull ℝ (Set.range A_)`. -/
theorem lyapunov_subdifferential_le_of_mem_convexHull {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_))
    (x h : EuclideanSpace ℝ (Fin n))
    (hh : h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) x) :
    ⟪h, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ ≤ -η * polyGauge V x :=
  (lyapunov_contracting_iff_exists_isContractingMatrix hV A η).mp
    (exists_isContractingMatrix_of_mem_convexHull hM hA) x h hh

/-- Bilinear hull preservation for closed-loop matrices over arbitrary sets `S_A`, `S_B`. -/
theorem closedLoopMatrix_mem_convexHull_of_mem {n p r : ℕ}
    {S_A : Set (Matrix (Fin n) (Fin n) ℝ)} {S_B : Set (Matrix (Fin n) (Fin p) ℝ)}
    (K : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ S_A)
    {B : Matrix (Fin n) (Fin p) ℝ} (hB : B ∈ convexHull ℝ S_B) :
    closedLoopMatrix A B K C ∈
      convexHull ℝ {X : Matrix (Fin n) (Fin n) ℝ |
        ∃ A' ∈ S_A, ∃ B' ∈ S_B, X = closedLoopMatrix A' B' K C} := by
  let H := convexHull ℝ {X : Matrix (Fin n) (Fin n) ℝ |
    ∃ A' ∈ S_A, ∃ B' ∈ S_B, X = closedLoopMatrix A' B' K C}
  have hfixA : ∀ A' ∈ S_A, closedLoopMatrix A' B K C ∈ H := fun A' hA' ↦ by
    let ψ : Matrix (Fin n) (Fin p) ℝ →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := fun B' ↦ closedLoopMatrix A' B' K C
        linear :=
          { toFun := fun B' ↦ B' * K * C
            map_add' := fun B₁ B₂ ↦ by simp only [Matrix.add_mul]
            map_smul' := fun c B' ↦ by simp only [Matrix.smul_mul, RingHom.id_apply] }
        map_vadd' := fun B₀ B' ↦ by
          simp only [closedLoopMatrix_def, vadd_eq_add, Matrix.add_mul, LinearMap.coe_mk,
            AddHom.coe_mk]
          abel }
    have hmem : closedLoopMatrix A' B K C ∈ ψ '' convexHull ℝ S_B := ⟨B, hB, rfl⟩
    rw [ψ.image_convexHull] at hmem
    exact convexHull_min
      (by rintro _ ⟨B', hB', rfl⟩; exact subset_convexHull ℝ _ ⟨A', hA', B', hB', rfl⟩)
      (convex_convexHull ℝ _) hmem
  let φ : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun A' ↦ closedLoopMatrix A' B K C
      linear := LinearMap.id
      map_vadd' := fun A₀ A' ↦ by
        simp only [closedLoopMatrix_def, vadd_eq_add, LinearMap.id_coe, id_eq]
        abel }
  have hmem : closedLoopMatrix A B K C ∈ φ '' convexHull ℝ S_A := ⟨A, hA, rfl⟩
  rw [φ.image_convexHull] at hmem
  exact convexHull_min (by rintro _ ⟨A', hA', rfl⟩; exact hfixA A' hA')
    (convex_convexHull ℝ _) hmem

/-- Finite-corner version of `closedLoopMatrix_mem_convexHull_of_mem` over `Fin N_A × Fin N_B`. -/
theorem closedLoopMatrix_mem_convexHull_range {n p r N_A N_B : ℕ}
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    (K : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_))
    {B : Matrix (Fin n) (Fin p) ℝ} (hB : B ∈ convexHull ℝ (Set.range B_)) :
    closedLoopMatrix A B K C ∈
      convexHull ℝ (Set.range fun q : Fin N_A × Fin N_B ↦
        closedLoopMatrix (A_ q.1) (B_ q.2) K C) := by
  have heq : {X : Matrix (Fin n) (Fin n) ℝ |
      ∃ A' ∈ Set.range A_, ∃ B' ∈ Set.range B_, X = closedLoopMatrix A' B' K C} =
      Set.range fun q : Fin N_A × Fin N_B ↦ closedLoopMatrix (A_ q.1) (B_ q.2) K C := by
    ext X; simp only [mem_ofPred_eq, mem_range, Prod.exists]
    exact ⟨by rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨i, j, rfl⟩,
      by rintro ⟨i, j, rfl⟩; exact ⟨A_ i, ⟨i, rfl⟩, B_ j, ⟨j, rfl⟩, rfl⟩⟩
  rw [← heq]; exact closedLoopMatrix_mem_convexHull_of_mem K C hA hB

private lemma closedLoopMatrix_mem_convexHull_finProd {n p r N_A N_B : ℕ}
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    (K : Matrix (Fin p) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_))
    {B : Matrix (Fin n) (Fin p) ℝ} (hB : B ∈ convexHull ℝ (Set.range B_)) :
    closedLoopMatrix A B K C ∈
      convexHull ℝ (Set.range fun k : Fin (N_A * N_B) ↦
        closedLoopMatrix (A_ (finProdFinEquiv.symm k).1)
          (B_ (finProdFinEquiv.symm k).2) K C) := by
  have hrg := finProdFinEquiv.symm.surjective.range_comp
    (fun q : Fin N_A × Fin N_B ↦ closedLoopMatrix (A_ q.1) (B_ q.2) K C)
  change Set.range (fun k : Fin (N_A * N_B) ↦
    closedLoopMatrix (A_ (finProdFinEquiv.symm k).1) (B_ (finProdFinEquiv.symm k).2) K C) =
    Set.range (fun q : Fin N_A × Fin N_B ↦ closedLoopMatrix (A_ q.1) (B_ q.2) K C) at hrg
  rw [hrg]; exact closedLoopMatrix_mem_convexHull_range K C hA hB

/-- Common polytopic output-feedback contraction across corners `(A_ i, B_ j)`. -/
theorem exists_isFeedbackContractingMatrix_of_mem_convexHull {n m p r N_A N_B : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ}
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ}
    {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, IsFeedbackContractingMatrix V (A_ i) (B_ j) C η K (M_ i j))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_))
    {B : Matrix (Fin n) (Fin p) ℝ} (hB : B ∈ convexHull ℝ (Set.range B_)) :
    ∃ M : Matrix (Fin m) (Fin m) ℝ, IsFeedbackContractingMatrix V A B C η K M :=
  exists_isContractingMatrix_of_mem_convexHull
    (fun k : Fin (N_A * N_B) ↦
      isFeedbackContractingMatrix_iff.mp (hM (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
    (closedLoopMatrix_mem_convexHull_finProd K C hA hB)

/-- Common geometric contraction of `closedLoopMatrix A B K C` across polytopic hulls. -/
theorem isGeoContracting_closedLoopMatrix_of_mem_convexHull {n m p r N_A N_B : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} (hη : 0 < η) {K : Matrix (Fin p) (Fin r) ℝ}
    {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, IsFeedbackContractingMatrix V (A_ i) (B_ j) C η K (M_ i j))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ convexHull ℝ (Set.range A_))
    {B : Matrix (Fin n) (Fin p) ℝ} (hB : B ∈ convexHull ℝ (Set.range B_)) :
    IsGeoContracting V (closedLoopMatrix A B K C) := by
  obtain ⟨M, hMA⟩ := exists_isFeedbackContractingMatrix_of_mem_convexHull hM hA hB
  exact (isGeoContracting_closedLoopMatrix_iff hV A B K C).mpr ⟨η, hη, M, hMA⟩

end PolytopicHull

/-! ### 3. LTV / LPV and Switching Polytopic LDI Trajectories -/

section PolytopicLDI

/-- **Master AC Lyapunov–subdifferential Grönwall inequality**: along any AC trajectory `x` on
`[0, t]` (`t ≥ 0`) with essentially bounded velocity `v`, if almost everywhere every subgradient
`h ∈ ∂(polyGauge V)(x τ)` obeys `⟪h, v τ⟫ ≤ -η * polyGauge V (x τ)`, then
`polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0)`. -/
theorem polyGauge_le_exp_mul_of_ac_subdifferential {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V) {η t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_bdd : ∃ M_v : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M_v)
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ)
    (hdesc : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)),
      ∀ h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) (x τ),
        ⟪h, v τ⟫_ℝ ≤ -η * polyGauge V (x τ)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  let f : ℝ → ℝ := fun τ ↦ polyGauge V (x τ)
  let f' : ℝ → ℝ := fun τ ↦ -η * f τ
  let φ : ℝ → ℝ := fun τ ↦ sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v τ⟫_ℝ) ''
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) (x τ))
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hv_int
      (by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩)
    rw [Set.uIcc_of_le ht] at hprim
    exact (continuousOn_const.add hprim).congr hx_rep
  have hf_cont : ContinuousOn f (Set.Icc 0 t) := (continuous_polyGauge hV).comp_continuousOn hx_cont
  have hf'_cont : ContinuousOn f' (Set.Icc 0 t) := continuousOn_const.mul hf_cont
  have hφ_int : IntervalIntegrable φ volume 0 t :=
    intervalIntegrable_sSup_subdifferential_polyGauge_of_ac hV ht hv_bdd hv_int hx_rep
  have hφ_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), φ τ ≤ f' τ :=
    hdesc.mono fun τ hτ ↦ (sSup_subdifferential_polyGauge_le_iff hV (x τ) (v τ) (f' τ)).mpr hτ
  have hf_sub : ∀ s z : ℝ, s ∈ Set.Ico 0 t → z ∈ Set.Ioo s t → f z - f s = ∫ τ in s..z, φ τ := by
    intro s z hs hz
    have hz_pos : 0 ≤ z := hs.1.trans hz.1.le
    obtain ⟨M_v, hM_v⟩ := hv_bdd
    have hfz := polyGauge_sub_eq_integral_sSup_subdifferential_of_ac hV hz_pos
      ⟨M_v, ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hz.2.le) le_rfl) hM_v⟩
      (hv_int.mono_set (by
        rw [Set.uIcc_of_le hz_pos, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_right hz.2.le))
      fun u hu ↦ hx_rep u ⟨hu.1, hu.2.trans hz.2.le⟩
    have hfs := polyGauge_sub_eq_integral_sSup_subdifferential_of_ac hV hs.1
      ⟨M_v, ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hs.2.le) le_rfl) hM_v⟩
      (hv_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_right hs.2.le))
      fun u hu ↦ hx_rep u ⟨hu.1, hu.2.trans hs.2.le⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_right hs.2.le))
      (hφ_int.mono_set (by
        rw [Set.uIcc_of_le hz.1.le, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc hs.1 hz.2.le))
    change f z - f 0 = ∫ τ in (0 : ℝ)..z, φ τ at hfz
    change f s - f 0 = ∫ τ in (0 : ℝ)..s, φ τ at hfs
    linarith
  have hliminf : ∀ s ∈ Set.Ico 0 t, ∀ r : ℝ, f' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r := by
    intro s hs r hr
    let ε : ℝ := (r - f' s) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hr)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hf'_cont s (Set.Ico_subset_Icc_self hs) ε hε
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs.2 (lt_add_of_pos_right s hδ_pos))] with z hz
    have hzt : z ∈ Set.Ioo s t := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
    have hsub_icc : Set.Icc s z ⊆ Set.Icc 0 t := Set.Icc_subset_Icc hs.1 hzt.2.le
    have hφ_sz : IntervalIntegrable φ volume s z :=
      hφ_int.mono_set (by rw [Set.uIcc_of_le hz.1.le, Set.uIcc_of_le ht]; exact hsub_icc)
    have hf'_sz : IntervalIntegrable f' volume s z :=
      (hf'_cont.mono hsub_icc).intervalIntegrable_of_Icc hz.1.le
    have hφ_le_f' : ∫ τ in s..z, φ τ ≤ ∫ τ in s..z, f' τ := by
      rw [intervalIntegral.integral_of_le hz.1.le, intervalIntegral.integral_of_le hz.1.le]
      exact MeasureTheory.integral_mono_ae hφ_sz.1 hf'_sz.1
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans hsub_icc) le_rfl) hφ_ae)
    have hf'_le_const : ∫ τ in s..z, f' τ ≤ ∫ _ in s..z, (f' s + ε) := by
      refine intervalIntegral.integral_mono_on hz.1.le hf'_sz intervalIntegrable_const
        fun τ hτ ↦ ?_
      have hτ_dist : dist τ s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        linarith [hτ.2, hz.2.trans_le (min_le_right _ _)]
      have hclose := hδ τ (hsub_icc hτ) hτ_dist; rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).2]
    have hmono := hφ_le_f'.trans hf'_le_const
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hf_sub s z hs hzt] at hmono
    have hzs_pos : 0 < z - s := sub_pos.mpr hz.1
    have hdiv : (z - s)⁻¹ * (f z - f s) ≤ f' s + ε := by
      calc (z - s)⁻¹ * (f z - f s) ≤ (z - s)⁻¹ * ((z - s) * (f' s + ε)) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hzs_pos.le)
        _ = f' s + ε := by rw [← mul_assoc, inv_mul_cancel₀ hzs_pos.ne', one_mul]
    exact hdiv.trans_lt (by dsimp only [ε]; linarith)
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f 0)
    (K := -η) (ε := 0) (a := 0) (b := t) hf_cont hliminf le_rfl
    (fun s _ ↦ by dsimp only [f']; linarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hgron
  simpa only [f, mul_comm] using hgron

/-- Conversion from `polyGauge` exponential decay to a uniform Euclidean-norm bound. -/
theorem exists_const_pos_norm_le_of_polyGauge_decay {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) :
    ∃ K_norm : ℝ, 0 < K_norm ∧ ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (η t : ℝ),
      polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) →
      ‖x t‖ ≤ K_norm * Real.exp (-η * t) * ‖x 0‖ := by
  obtain ⟨c, C, hc_pos, hC_pos, hequiv⟩ := exists_polyGauge_equiv_norm hV
  refine ⟨C / c, div_pos hC_pos hc_pos, fun x η t hdecay ↦ ?_⟩
  have h4 : c * ‖x t‖ ≤ Real.exp (-η * t) * (C * ‖x 0‖) :=
    (hequiv (x t)).1.trans (hdecay.trans (mul_le_mul_of_nonneg_left (hequiv (x 0)).2
      (Real.exp_pos _).le))
  have hdiv : ‖x t‖ ≤ (Real.exp (-η * t) * (C * ‖x 0‖)) / c :=
    (le_div_iff₀ hc_pos).mpr (by linarith)
  simpa [div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm] using hdiv

private lemma tendsto_zero_of_norm_exp_bound {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {K_norm η : ℝ} (hη : 0 < η) (hbound : ∀ t ≥ 0, ‖x t‖ ≤ K_norm * Real.exp (-η * t) * ‖x 0‖) :
    Tendsto x atTop (𝓝 0) := by
  have hexp_tend : Tendsto (fun t : ℝ ↦ (K_norm * ‖x 0‖) * Real.exp (-η * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (-η) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun t ↦ norm_nonneg (x t))
    ((eventually_ge_atTop 0).mono fun t ht ↦ by linarith [hbound t ht])

/-- Uniform operator-norm bound `‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ≤ L * ‖z‖` across
`convexHull ℝ (Set.range A_)`. -/
theorem exists_bound_toLp_mulVec_of_mem_convexHull {n N : ℕ}
    (A_ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A ∈ convexHull ℝ (Set.range A_), ∀ z : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖ ≤ L * ‖z‖ := by
  let B : ℝ := ∑ k : Fin N, ∑ i : Fin n, ∑ j : Fin n, |A_ k i j|
  have hB : 0 ≤ B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hentry_k : ∀ k : Fin N, ∀ i j : Fin n, |A_ k i j| ≤ B := fun k i j ↦
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (A_ k i j')) (Finset.mem_univ j)).trans <|
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (A_ k i' j'))
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ abs_nonneg (A_ k' i' j')) (Finset.mem_univ k))
  let L : ℝ := (n : ℝ) * (n : ℝ) * B
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun A hA z ↦ ?_⟩
  obtain ⟨p, hp0, hp1, rfl⟩ := (mem_convexHull_range_iff_exists_weights A_).mp hA
  have hAij : ∀ i j : Fin n, |(∑ k : Fin N, p k • A_ k) i j| ≤ B := fun i j ↦ by
    rw [Matrix.sum_apply]
    calc |∑ k : Fin N, (p k • A_ k) i j|
        ≤ ∑ k : Fin N, |(p k • A_ k) i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin N, p k * |A_ k i j| := Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hp0 k)]
      _ ≤ ∑ k : Fin N, p k * B :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hentry_k k i j) (hp0 k)
      _ = B := by rw [← Finset.sum_mul, hp1, one_mul]
  have hcoord : ∀ i : Fin n, |((∑ k : Fin N, p k • A_ k) *ᵥ z.ofLp) i| ≤ (n : ℝ) * B * ‖z‖ := by
    intro i
    have hzi : ∀ j : Fin n, |z j| ≤ ‖z‖ := fun j ↦ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z j
    rw [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, (∑ k : Fin N, p k • A_ k) i j * z j|
        ≤ ∑ j : Fin n, |(∑ k : Fin N, p k • A_ k) i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(∑ k : Fin N, p k • A_ k) i j| * |z j| := by simp only [abs_mul]
      _ ≤ ∑ _j : Fin n, B * ‖z‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hAij i j) (hzi j) (abs_nonneg _) hB
      _ = (n : ℝ) * B * ‖z‖ := by simp [mul_assoc]
  have hsq : ‖WithLp.toLp 2 ((∑ k : Fin N, p k • A_ k) *ᵥ z.ofLp)‖ ^ 2 ≤ (L * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, (((∑ k : Fin N, p k • A_ k) *ᵥ z.ofLp) i) ^ 2
        ≤ ∑ _i : Fin n, ((n : ℝ) * B * ‖z‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord i)
      _ = (n : ℝ) * ((n : ℝ) * B * ‖z‖) ^ 2 := by simp
      _ ≤ ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * B * ‖z‖) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)) (sq_nonneg _)
      _ = (L * ‖z‖) ^ 2 := by dsimp only [L]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg z))).mp hsq

/-- Continuity of `τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)` from `ContinuousOn A_t s` and
`ContinuousOn x s`. -/
theorem continuousOn_toLp_mulVec_time {n : ℕ} {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hA : ContinuousOn A_t s) (hx : ContinuousOn x s) :
    ContinuousOn (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) s := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply_apply i j).comp_continuousOn hA).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hx)

private lemma ae_norm_bdd_of_ac_mem_convexHull {n N : ℕ} {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (ht : 0 ≤ t) {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ)
    (hmem : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)),
      ∃ A ∈ convexHull ℝ (Set.range A_), v τ = WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) :
    ∃ M_v : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M_v := by
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hv_int
      (by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩)
    rw [Set.uIcc_of_le ht] at hprim
    exact (continuousOn_const.add hprim).congr hx_rep
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.bddAbove_image hx_cont.norm
  obtain ⟨L, hL, hLA⟩ := exists_bound_toLp_mulVec_of_mem_convexHull A_
  refine ⟨L * max M_x 0, ?_⟩
  filter_upwards [hmem, ae_restrict_mem measurableSet_Icc] with τ ⟨A, hA, hvτ⟩ hτ
  rw [hvτ]
  exact (hLA A hA (x τ)).trans
    (mul_le_mul_of_nonneg_left ((hM_x ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)) hL)

/-- **AC / switching polytopic LDI exponential decay**: along any AC trajectory on `[0, t]` with
velocity `v τ =ᵐ A_t τ *ᵥ x τ` and `A_t τ ∈ convexHull ℝ (Set.range A_)` a.e.,
`polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0)`. -/
theorem polyGauge_le_exp_mul_of_ldi_ac {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (ht : 0 ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)} (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ)
    (hv_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), v τ = WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp))
    (hA : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), A_t τ ∈ convexHull ℝ (Set.range A_)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  have hv_bdd := ae_norm_bdd_of_ac_mem_convexHull ht hv_int hx_rep
    (hv_ae.and hA |>.mono fun _ ⟨hv, hAt⟩ ↦ ⟨A_t _, hAt, hv⟩)
  refine polyGauge_le_exp_mul_of_ac_subdifferential hV ht hv_bdd hv_int hx_rep ?_
  filter_upwards [hv_ae, hA] with τ hvτ hAt h hh
  rw [hvτ]; exact lyapunov_subdifferential_le_of_mem_convexHull hV hM hAt (x τ) h hh

/-- Asymptotic convergence `x t → 0` for global AC / switching polytopic LDI trajectories. -/
theorem tendsto_zero_of_ldi_ac {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_int : ∀ t ≥ 0, IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ t ≥ 0, ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ)
    (hv_ae : ∀ t ≥ 0,
      ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), v τ = WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp))
    (hA : ∀ t ≥ 0,
      ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), A_t τ ∈ convexHull ℝ (Set.range A_)) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  exact tendsto_zero_of_norm_exp_bound hη fun t ht ↦ hK x η t
    (polyGauge_le_exp_mul_of_ldi_ac hV hM ht (hv_int t ht) (hx_rep t ht) (hv_ae t ht) (hA t ht))

/-- **Carathéodory / measurable switching LDI exponential decay**: when `x` is continuous and
`A_t` is `AEStronglyMeasurable` on `[0, t]` (`t ≥ 0`) with `A_t τ ∈ convexHull ℝ (Set.range A_)`
a.e., integrability holds automatically and `polyGauge V (x t) ≤ exp (-η * t) * polyGauge V (x 0)`.
-/
theorem polyGauge_le_exp_mul_of_ldi_caratheodory {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (ht : 0 ≤ t) (hx_cont : ContinuousOn x (Set.Icc 0 t))
    (hA_meas : AEStronglyMeasurable A_t (volume.restrict (Set.Icc 0 t)))
    (hA : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), A_t τ ∈ convexHull ℝ (Set.range A_))
    (hx_rep : ∀ s ∈ Set.Icc 0 t,
      x s = x 0 + ∫ τ in (0 : ℝ)..s, WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)
  have hF_cont : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp <| continuous_pi_iff.mpr fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply_apply i j).comp continuous_fst).mul
          ((EuclideanSpace.proj j).continuous.comp continuous_snd)
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc 0 t)) :=
    hF_cont.comp_aestronglyMeasurable
      (hA_meas.prodMk (hx_cont.aestronglyMeasurable measurableSet_Icc))
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.bddAbove_image hx_cont.norm
  obtain ⟨L, hL, hLA⟩ := exists_bound_toLp_mulVec_of_mem_convexHull A_
  have hv_bdd_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ L * max M_x 0 := by
    filter_upwards [hA, ae_restrict_mem measurableSet_Icc] with τ hAt hτ
    exact (hLA (A_t τ) hAt (x τ)).trans
      (mul_le_mul_of_nonneg_left ((hM_x ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)) hL)
  have hv_int_icc : IntegrableOn v (Set.Icc 0 t) volume :=
    Integrable.mono' (integrableOn_const (C := L * max M_x 0) (hs := measure_Icc_lt_top.ne))
      hv_meas (hv_bdd_ae.mono fun _ h ↦ h)
  have hv_int : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hv_int_icc.mono_set Set.Ioc_subset_Icc_self)
  exact polyGauge_le_exp_mul_of_ldi_ac hV hM ht hv_int hx_rep (Eventually.of_forall fun _ ↦ rfl) hA

/-- **Differentiable LTV/LPV polytopic LDI exponential decay**: if `HasDerivAt x (A_t τ *ᵥ x τ) τ`
with continuous velocity on `[0, t]` (`t ≥ 0`) and `A_t τ ∈ convexHull ℝ (Set.range A_)`, then
`polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0)`. -/
theorem polyGauge_le_exp_mul_of_ldi_hasDerivAt {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) τ)
    (hv_cont : ContinuousOn (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) (Set.Icc 0 t))
    (hA : ∀ τ ∈ Set.Icc 0 t, A_t τ ∈ convexHull ℝ (Set.range A_)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)
  have hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ := fun s hs ↦ by
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 t := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hx τ (hsub hτ))
      ((hv_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    rw [hftc, add_sub_cancel]
  exact polyGauge_le_exp_mul_of_ldi_ac hV hM ht (hv_cont.intervalIntegrable_of_Icc ht)
    hx_rep (Eventually.of_forall fun _ ↦ rfl) (ae_restrict_of_forall_mem measurableSet_Icc hA)

/-- Asymptotic convergence `x t → 0` for differentiable LTV/LPV polytopic LDI trajectories. -/
theorem tendsto_zero_of_ldi_hasDerivAt {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0, HasDerivAt x (WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) τ)
    (hv_cont : ContinuousOn (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) (Set.Ici 0))
    (hA : ∀ τ ≥ 0, A_t τ ∈ convexHull ℝ (Set.range A_)) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  exact tendsto_zero_of_norm_exp_bound hη fun t ht ↦ hK x η t
    (polyGauge_le_exp_mul_of_ldi_hasDerivAt hV hM ht (fun τ hτ ↦ hx τ hτ.1)
      (hv_cont.mono Set.Icc_subset_Ici_self) (fun τ hτ ↦ hA τ hτ.1))

/-- Set-valued field `H x := {-A x | A ∈ convexHull ℝ (Set.range A_)}` representing the
polytopic linear differential inclusion `dx/dt ∈ -H(x) = convexHull {A_i} x`. -/
def polytopicLDIField {n N : ℕ} (A_ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ A ∈ convexHull ℝ (Set.range A_), w = -WithLp.toLp 2 (A *ᵥ x.ofLp)}

@[simp, grind =]
theorem mem_polytopicLDIField_iff {n N : ℕ} {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x w : EuclideanSpace ℝ (Fin n)} :
    w ∈ polytopicLDIField A_ x ↔
      ∃ A ∈ convexHull ℝ (Set.range A_), w = -WithLp.toLp 2 (A *ᵥ x.ofLp) := Iff.rfl

/-- Exponential `polyGauge` decay for `ODE.IsDiffInclusionSolOn (polytopicLDIField A_) t x`. -/
theorem polyGauge_le_exp_mul_of_isDiffInclusionSolOn {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsDiffInclusionSolOn (polytopicLDIField A_) t x) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  obtain ⟨v, hv_int, hx_rep, hae⟩ := hx
  have hmem : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)),
      ∃ A ∈ convexHull ℝ (Set.range A_), v τ = WithLp.toLp 2 (A *ᵥ (x τ).ofLp) :=
    hae.mono fun _ ⟨A, hA, hneg⟩ ↦ ⟨A, hA, by simpa using congrArg Neg.neg hneg⟩
  have hv_bdd := ae_norm_bdd_of_ac_mem_convexHull ht hv_int hx_rep hmem
  refine polyGauge_le_exp_mul_of_ac_subdifferential hV ht hv_bdd hv_int hx_rep ?_
  filter_upwards [hmem] with τ ⟨A, hA, hvτ⟩ h hh
  rw [hvτ]; exact lyapunov_subdifferential_le_of_mem_convexHull hV hM hA (x τ) h hh

/-- Asymptotic convergence `x t → 0` for `ODE.IsDiffInclusionSol (polytopicLDIField A_) x`. -/
theorem tendsto_zero_of_isDiffInclusionSol {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsDiffInclusionSol (polytopicLDIField A_) x) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  refine tendsto_zero_of_norm_exp_bound (K_norm := K_norm) hη fun t ht ↦ ?_
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hK x η 0 (by simp)
  · exact hK x η t (polyGauge_le_exp_mul_of_isDiffInclusionSolOn hV hM ht (hx.2 t ht_pos))

/-- AC / switching feedback-controlled polytopic LDI exponential decay along
`dx/dt = A_t(τ) x + B_t(τ) (K C x)`. -/
theorem polyGauge_le_exp_mul_of_feedbackLDI_ac {n m p r N_A N_B : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V)
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ}
    {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, IsFeedbackContractingMatrix V (A_ i) (B_ j) C η K (M_ i j))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {B_t : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {t : ℝ} (ht : 0 ≤ t) {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_int : IntervalIntegrable v volume 0 t)
    (hx_rep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ)
    (hv_ae : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)),
      v τ = WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp))))
    (hA : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), A_t τ ∈ convexHull ℝ (Set.range A_))
    (hB : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), B_t τ ∈ convexHull ℝ (Set.range B_)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
  polyGauge_le_exp_mul_of_ldi_ac hV
    (fun k : Fin (N_A * N_B) ↦
      isFeedbackContractingMatrix_iff.mp (hM (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
    (A_t := fun τ ↦ closedLoopMatrix (A_t τ) (B_t τ) K C) ht hv_int hx_rep
    (hv_ae.mono fun _ hvτ ↦ by simpa only [closedLoopMatrix_mulVec] using hvτ)
    (hA.and hB |>.mono fun _ ⟨hAt, hBt⟩ ↦ closedLoopMatrix_mem_convexHull_finProd K C hAt hBt)

/-- Differentiable feedback-controlled polytopic LDI exponential decay along
`dx/dt = A_t(τ) x + B_t(τ) (K C x)`. -/
theorem polyGauge_le_exp_mul_of_feedbackLDI_hasDerivAt {n m p r N_A N_B : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} {K : Matrix (Fin p) (Fin r) ℝ}
    {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, IsFeedbackContractingMatrix V (A_ i) (B_ j) C η K (M_ i j))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {B_t : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp))))
      (Set.Icc 0 t))
    (hA : ∀ τ ∈ Set.Icc 0 t, A_t τ ∈ convexHull ℝ (Set.range A_))
    (hB : ∀ τ ∈ Set.Icc 0 t, B_t τ ∈ convexHull ℝ (Set.range B_)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
  polyGauge_le_exp_mul_of_ldi_hasDerivAt hV
    (fun k : Fin (N_A * N_B) ↦
      isFeedbackContractingMatrix_iff.mp (hM (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
    (A_t := fun τ ↦ closedLoopMatrix (A_t τ) (B_t τ) K C) ht
    (fun τ hτ ↦ by simpa only [closedLoopMatrix_mulVec] using hx τ hτ)
    (by simpa only [closedLoopMatrix_mulVec] using hv_cont)
    (fun τ hτ ↦ closedLoopMatrix_mem_convexHull_finProd K C (hA τ hτ) (hB τ hτ))

/-- Asymptotic convergence `x t → 0` for differentiable feedback-controlled polytopic LDIs. -/
theorem tendsto_zero_of_feedbackLDI_hasDerivAt {n m p r N_A N_B : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin n) ℝ} {η : ℝ} (hη : 0 < η) {K : Matrix (Fin p) (Fin r) ℝ}
    {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j, IsFeedbackContractingMatrix V (A_ i) (B_ j) C η K (M_ i j))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {B_t : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0,
      HasDerivAt x
        (WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp))))
      (Set.Ici 0))
    (hA : ∀ τ ≥ 0, A_t τ ∈ convexHull ℝ (Set.range A_))
    (hB : ∀ τ ≥ 0, B_t τ ∈ convexHull ℝ (Set.range B_)) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  exact tendsto_zero_of_norm_exp_bound hη fun t ht ↦ hK x η t
    (polyGauge_le_exp_mul_of_feedbackLDI_hasDerivAt hV hM ht (fun τ hτ ↦ hx τ hτ.1)
      (hv_cont.mono Set.Icc_subset_Ici_self) (fun τ hτ ↦ hA τ hτ.1) (fun τ hτ ↦ hB τ hτ.1))

/-- State-feedback specialization (`C = 1`, `u = K x`) of polytopic LDI exponential decay. -/
theorem polyGauge_le_exp_mul_of_stateFeedbackLDI_hasDerivAt {n m p N_A N_B : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N_A → Matrix (Fin n) (Fin n) ℝ} {B_ : Fin N_B → Matrix (Fin n) (Fin p) ℝ}
    {η : ℝ} {K : Matrix (Fin p) (Fin n) ℝ} {M_ : Fin N_A → Fin N_B → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j,
      IsFeedbackContractingMatrix V (A_ i) (B_ j) (1 : Matrix (Fin n) (Fin n) ℝ) η K (M_ i j))
    {A_t : ℝ → Matrix (Fin n) (Fin n) ℝ} {B_t : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x (WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (x τ).ofLp))) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp + B_t τ *ᵥ (K *ᵥ (x τ).ofLp))) (Set.Icc 0 t))
    (hA : ∀ τ ∈ Set.Icc 0 t, A_t τ ∈ convexHull ℝ (Set.range A_))
    (hB : ∀ τ ∈ Set.Icc 0 t, B_t τ ∈ convexHull ℝ (Set.range B_)) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
  polyGauge_le_exp_mul_of_feedbackLDI_hasDerivAt hV hM ht
    (by simpa only [Matrix.one_mulVec] using hx) (by simpa only [Matrix.one_mulVec] using hv_cont)
    hA hB

end PolytopicLDI

/-! ### 4. Nonlinear Differential and Incremental Contraction -/

section NonlinearContraction

/-- Jacobian matrix of `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`. -/
noncomputable def jacobianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x = Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap := rfl

/-- Action of `jacobianMatrix f x` coincides with `fderiv ℝ f x`. -/
theorem toLp_jacobianMatrix_mulVec {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (jacobianMatrix f x *ᵥ v.ofLp) = fderiv ℝ f x v := by
  change Matrix.toEuclideanLin (jacobianMatrix f x) v = (fderiv ℝ f x).toLinearMap v
  rw [jacobianMatrix_def, Matrix.toEuclideanLin.apply_symm_apply]

/-- Identification of `jacobianMatrix f x` with `J` given `HasFDerivAt f` matching `J`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f L x) (hL : L.toLinearMap = Matrix.toEuclideanLin J) :
    jacobianMatrix f x = J := by
  rw [jacobianMatrix_def, hf.fderiv, hL, Matrix.toEuclideanLin.symm_apply_apply]

/-- Convex-hull membership characterization for `jacobianMatrix f x`. -/
theorem mem_convexHull_jacobianMatrix_iff {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} :
    jacobianMatrix f x ∈ convexHull ℝ (Set.range A_) ↔
      ∃ J ∈ convexHull ℝ (Set.range A_), ∀ v, fderiv ℝ f x v = WithLp.toLp 2 (J *ᵥ v.ofLp) := by
  refine ⟨fun h ↦ ⟨jacobianMatrix f x, h, fun v ↦ (toLp_jacobianMatrix_mulVec f x v).symm⟩, ?_⟩
  rintro ⟨J, hJ, hJv⟩
  have hL : (fderiv ℝ f x).toLinearMap = Matrix.toEuclideanLin J := by
    ext v i; exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) (hJv v)
  rwa [show jacobianMatrix f x = J by
    rw [jacobianMatrix_def, hL, Matrix.toEuclideanLin.symm_apply_apply]]

/-- Variational (differential) polyhedral contraction along `δx'(τ) = fderiv ℝ f (x τ) (δx τ)`.
-/
theorem polyGauge_variational_le_exp_mul_of_hasDerivAt {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_)) {t : ℝ} (ht : 0 ≤ t)
    {x δx : ℝ → EuclideanSpace ℝ (Fin n)}
    (hδ : ∀ τ ∈ Set.Icc 0 t, HasDerivAt δx (fderiv ℝ f (x τ) (δx τ)) τ)
    (hv_cont : ContinuousOn (fun τ ↦ fderiv ℝ f (x τ) (δx τ)) (Set.Icc 0 t)) :
    polyGauge V (δx t) ≤ Real.exp (-η * t) * polyGauge V (δx 0) :=
  polyGauge_le_exp_mul_of_ldi_hasDerivAt hV hM ht
    (fun τ hτ ↦ by simpa only [toLp_jacobianMatrix_mulVec] using hδ τ hτ)
    (by simpa only [toLp_jacobianMatrix_mulVec] using hv_cont) (fun τ _ ↦ hJ (x τ))

/-- Variational polyhedral contraction when `Continuous (fderiv ℝ f)` and `ContinuousOn x`. -/
theorem polyGauge_variational_le_exp_mul_of_continuous_fderiv {n m N : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous (fderiv ℝ f))
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_)) {t : ℝ} (ht : 0 ≤ t)
    {x δx : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Set.Icc 0 t))
    (hδ : ∀ τ ∈ Set.Icc 0 t, HasDerivAt δx (fderiv ℝ f (x τ) (δx τ)) τ) :
    polyGauge V (δx t) ≤ Real.exp (-η * t) * polyGauge V (δx 0) := by
  have hδ_cont : ContinuousOn δx (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hδ)
  exact polyGauge_variational_le_exp_mul_of_hasDerivAt hV hM hJ ht hδ
    ((hf_cont.comp_continuousOn hx_cont).clm_apply hδ_cont)

/-- Asymptotic convergence `δx t → 0` for global variational trajectories when `η > 0`. -/
theorem tendsto_zero_variational_of_convexHull {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_))
    {x δx : ℝ → EuclideanSpace ℝ (Fin n)}
    (hδ : ∀ τ ≥ 0, HasDerivAt δx (fderiv ℝ f (x τ) (δx τ)) τ)
    (hv_cont : ContinuousOn (fun τ ↦ fderiv ℝ f (x τ) (δx τ)) (Set.Ici 0)) :
    Tendsto δx atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  exact tendsto_zero_of_norm_exp_bound hη fun t ht ↦ hK δx η t
    (polyGauge_variational_le_exp_mul_of_hasDerivAt hV hM hJ ht (fun τ hτ ↦ hδ τ hτ.1)
      (hv_cont.mono Set.Icc_subset_Ici_self))

/-- **Mean-value incremental Lyapunov inequality**: `⟪h, f x - f y⟫ ≤ -η * polyGauge V (x - y)`
for all `x, y` and `h ∈ ∂(polyGauge V)(x - y)`. -/
theorem subdifferential_nonlinear_diff_le {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_))
    (x y h : EuclideanSpace ℝ (Fin n))
    (hh : h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (polyGauge V z : EReal)) (x - y)) :
    ⟪h, f x - f y⟫_ℝ ≤ -η * polyGauge V (x - y) := by
  let e : EuclideanSpace ℝ (Fin n) := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y + s • e
  let g : ℝ → ℝ := fun s ↦ ⟪h, f (γ s)⟫_ℝ
  let g' : ℝ → ℝ := fun s ↦ ⟪h, fderiv ℝ f (γ s) e⟫_ℝ
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hγ : HasDerivAt γ e s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const e).const_add y
    exact (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt s
      ((hf (γ s)).hasFDerivAt.comp_hasDerivAt s hγ)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
  have hg10 : g' c = ⟪h, f x - f y⟫_ℝ := by
    have h1 : γ 1 = x := by simp [γ, e]
    have h0 : γ 0 = y := by simp [γ]
    rw [hc, sub_zero, div_one]; simp [g, h1, h0, inner_sub_right]
  rw [← hg10]; dsimp only [g']; rw [← toLp_jacobianMatrix_mulVec]
  exact lyapunov_subdifferential_le_of_mem_convexHull hV hM (hJ (γ c)) e h hh

/-- **Incremental polyhedral exponential contraction for nonlinear systems**: for any two
trajectories `x, y` of `dx/dt = f(x)` on `[0, t]` (`t ≥ 0`),
`polyGauge V (x t - y t) ≤ Real.exp (-η * t) * polyGauge V (x 0 - y 0)`. -/
theorem polyGauge_sub_le_exp_mul_of_nonlinear_hasDerivAt {n m N : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_)) {t : ℝ} (ht : 0 ≤ t)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (f (x τ)) τ)
    (hy : ∀ τ ∈ Set.Icc 0 t, HasDerivAt y (f (y τ)) τ) :
    polyGauge V (x t - y t) ≤ Real.exp (-η * t) * polyGauge V (x 0 - y 0) := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ f (x τ) - f (y τ)
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hx)
  have hy_cont : ContinuousOn y (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hy)
  have hv_cont : ContinuousOn v (Set.Icc 0 t) :=
    (hf.continuous.comp_continuousOn hx_cont).sub (hf.continuous.comp_continuousOn hy_cont)
  obtain ⟨M_v, hM_v⟩ := isCompact_Icc.bddAbove_image hv_cont.norm
  have hv_bdd : ∃ M_v : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), ‖v τ‖ ≤ M_v :=
    ⟨M_v, by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hM_v ⟨τ, hτ, rfl⟩⟩
  have he_rep : ∀ s ∈ Set.Icc 0 t, x s - y s = (x 0 - y 0) + ∫ τ in (0 : ℝ)..s, v τ := fun s hs ↦ by
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 t := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ (hx τ (hsub hτ)).sub (hy τ (hsub hτ)))
      ((hv_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    rw [hftc]
    change x s - y s = x 0 - y 0 + (x s - y s - (x 0 - y 0))
    abel
  exact polyGauge_le_exp_mul_of_ac_subdifferential hV ht hv_bdd
    (hv_cont.intervalIntegrable_of_Icc ht) he_rep <| Eventually.of_forall fun τ h hh ↦
      subdifferential_nonlinear_diff_le hV hM hf hJ (x τ) (y τ) h hh

/-- Global Euclidean-norm incremental exponential bound between trajectories of `dx/dt = f(x)`. -/
theorem exists_const_pos_norm_sub_le_exp_mul_of_nonlinear_hasDerivAt {n m N : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_)) :
    ∃ K_norm : ℝ, 0 < K_norm ∧
      ∀ (x y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t, HasDerivAt x (f (x τ)) τ) →
        (∀ τ ∈ Set.Icc 0 t, HasDerivAt y (f (y τ)) τ) →
        ‖x t - y t‖ ≤ K_norm * Real.exp (-η * t) * ‖x 0 - y 0‖ := by
  obtain ⟨K_norm, hK_pos, hK⟩ := exists_const_pos_norm_le_of_polyGauge_decay hV
  exact ⟨K_norm, hK_pos, fun x y t ht hx hy ↦ hK (fun s ↦ x s - y s) η t
    (polyGauge_sub_le_exp_mul_of_nonlinear_hasDerivAt hV hM hf hJ ht hx hy)⟩

/-- Asymptotic convergence `x t - y t → 0` between trajectories of a contracting nonlinear system.
-/
theorem tendsto_sub_zero_of_nonlinear_hasDerivAt {n m N : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A_ : Fin N → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M_ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ k : Fin N, IsContractingMatrix V (A_ k) η (M_ k))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hJ : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range A_))
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0, HasDerivAt x (f (x τ)) τ) (hy : ∀ τ ≥ 0, HasDerivAt y (f (y τ)) τ) :
    Tendsto (fun t ↦ x t - y t) atTop (𝓝 0) := by
  obtain ⟨K_norm, _, hK⟩ := exists_const_pos_norm_sub_le_exp_mul_of_nonlinear_hasDerivAt hV hM hf hJ
  exact tendsto_zero_of_norm_exp_bound hη fun t ht ↦
    hK x y t ht (fun τ hτ ↦ hx τ hτ.1) (fun τ hτ ↦ hy τ hτ.1)

end NonlinearContraction

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma crossPolytope_apply (i : Fin 2) (j : Fin 4) :
    crossPolytopeMatrix i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0  | 1, 3 => -1 := rfl

private lemma not_isGeoContracting_of_col0_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hnn : 0 ≤ A 0 0) : ¬ IsGeoContracting crossPolytopeMatrix A := fun hgeo ↦ by
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  obtain ⟨η, hη, M, hM⟩ := (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mp hgeo
  let x₀ : EuclideanSpace ℝ (Fin 2) := colVec crossPolytopeMatrix 0
  let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hh₀_V : ∀ j : Fin 4, ⟪h₀, colVec crossPolytopeMatrix j⟫_ℝ ≤ 1 := fun j ↦ by
    fin_cases j <;>
      norm_num [h₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
  have hx₀_gauge : polyGauge crossPolytopeMatrix x₀ = 1 := le_antisymm
    (polyGauge_colVec_le_one crossPolytopeMatrix 0) <| by
      have hge := inner_le_polyGauge_of_mem_hPolyhedron hV (x := x₀) hh₀_V
      have hin : ⟪h₀, x₀⟫_ℝ = 1 := by
        norm_num [h₀, x₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
      linarith
  have hh₀_sub : h₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (polyGauge crossPolytopeMatrix z : EReal)) x₀ := by
    rw [subdifferential_polyGauge_eq hV x₀]; refine ⟨?_, hh₀_V⟩
    rw [hx₀_gauge]
    norm_num [h₀, x₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
  have hlyap :=
    (lyapunov_contracting_iff_exists_isContractingMatrix hV A η).mp ⟨M, hM⟩ x₀ h₀ hh₀_sub
  have hAx : ⟪h₀, WithLp.toLp 2 (A *ᵥ x₀.ofLp)⟫_ℝ = A 0 0 := by
    simp [h₀, x₀, crossPolytope_apply, inner_eq_dotProduct, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [hAx, hx₀_gauge] at hlyap; linarith

private noncomputable def matStab : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -3

private noncomputable def certStab : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => 0  | 1, 1 => -3 | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 0  | 2, 2 => -2 | 2, 3 => 1
    | 3, 0 => 0  | 3, 1 => 0  | 3, 2 => 0  | 3, 3 => -3

private lemma isContractingMatrix_matStab :
    IsContractingMatrix crossPolytopeMatrix matStab 2 certStab := by
  rw [isContractingMatrix_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> norm_num [certStab, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matStab, certStab, crossPolytope_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [certStab]

private noncomputable def cornerNegHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => -(1 / 2) | 1, 0 => 0 | 1, 1 => -3

private noncomputable def cornerPosHalf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -2 | 0, 1 => 1 / 2 | 1, 0 => 0 | 1, 1 => -3

private noncomputable def certNegHalf : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 | 0, 1 => 1 / 4 | 0, 2 => 0  | 0, 3 => 3 / 4
    | 1, 0 => 0  | 1, 1 => -3    | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 3 / 4 | 2, 2 => -2 | 2, 3 => 1 / 4
    | 3, 0 => 0  | 3, 1 => 0     | 3, 2 => 0  | 3, 3 => -3

private noncomputable def certPosHalf : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -2 | 0, 1 => 3 / 4 | 0, 2 => 0  | 0, 3 => 1 / 4
    | 1, 0 => 0  | 1, 1 => -3    | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 1 / 4 | 2, 2 => -2 | 2, 3 => 3 / 4
    | 3, 0 => 0  | 3, 1 => 0     | 3, 2 => 0  | 3, 3 => -3

private lemma isContractingMatrix_cornerNegHalf :
    IsContractingMatrix crossPolytopeMatrix cornerNegHalf 2 certNegHalf := by
  rw [isContractingMatrix_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> norm_num [certNegHalf, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [cornerNegHalf, certNegHalf, crossPolytope_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [certNegHalf]

private lemma isContractingMatrix_cornerPosHalf :
    IsContractingMatrix crossPolytopeMatrix cornerPosHalf 2 certPosHalf := by
  rw [isContractingMatrix_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases j <;> norm_num [certPosHalf, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [cornerPosHalf, certPosHalf, crossPolytope_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [certPosHalf]

/-- **Output-feedback stabilization witness (`Fin 2`)**: unstable open-loop `A = [[1, 1], [0, -3]]`
is stabilized at rate `η = 2` via `B = [[1], [0]]`, `C = [[1, 0]]`, `K = [[-3]]`. -/
theorem exists_fin_two_outputFeedback_stabilization_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (M : Matrix (Fin 4) (Fin 4) ℝ),
      ¬ IsGeoContracting crossPolytopeMatrix A ∧
      IsFeedbackContractingMatrix crossPolytopeMatrix A B C 2 K M ∧
      IsGeoContracting crossPolytopeMatrix (closedLoopMatrix A B K C) ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t,
          HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp + B *ᵥ (K *ᵥ (C *ᵥ (x τ).ofLp)))) τ) →
        polyGauge crossPolytopeMatrix (x t) ≤
          Real.exp (-2 * t) * polyGauge crossPolytopeMatrix (x 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -3
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 0
  let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -3
  have hcl : closedLoopMatrix A B K C = matStab := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [closedLoopMatrix_def, A, B, C, K, matStab, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : IsFeedbackContractingMatrix crossPolytopeMatrix A B C 2 K certStab := by
    rw [isFeedbackContractingMatrix_iff, hcl]; exact isContractingMatrix_matStab
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  exact ⟨A, B, C, K, certStab, not_isGeoContracting_of_col0_nonneg (by norm_num [A]), hM,
    (isGeoContracting_closedLoopMatrix_iff hV A B K C).mpr ⟨2, by norm_num, certStab, hM⟩,
    fun x t ht hx ↦ polyGauge_le_exp_mul_of_isFeedbackContractingMatrix hV hM ht hx⟩

/-- **2-corner polytopic LDI switching witness (`Fin 2`)**: exhibits corners `A₀, A₁` certified at
rate `η = 2`, a discontinuous switching signal `A_t` jumping at `τ = 1`, and a nontrivial AC
trajectory decaying at rate `exp (-2 * t)`. -/
theorem exists_fin_two_polytopic_ldi_switching_witness :
    ∃ (corners : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (M_ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
      (A_t : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x v : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, IsContractingMatrix crossPolytopeMatrix (corners k) 2 (M_ k)) ∧
      (∀ τ, A_t τ ∈ convexHull ℝ (Set.range corners)) ∧ (A_t 0 ≠ A_t 2) ∧ (x 0 ≠ 0) ∧
      (∀ t ≥ 0, IntervalIntegrable v volume 0 t ∧
        (∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ) ∧
        (∀ᵐ τ ∂(volume.restrict (Set.Icc 0 t)), v τ = WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)) ∧
        polyGauge crossPolytopeMatrix (x t) ≤
          Real.exp (-2 * t) * polyGauge crossPolytopeMatrix (x 0)) := by
  let corners : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![cornerNegHalf, cornerPosHalf]
  let M_ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := ![certNegHalf, certPosHalf]
  let A_t : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ if τ < 1 then cornerNegHalf else cornerPosHalf
  let b₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ Real.exp (-2 * τ) • b₀
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ WithLp.toLp 2 (A_t τ *ᵥ (x τ).ofLp)
  have hv_eq : ∀ τ : ℝ, v τ = (-2 * Real.exp (-2 * τ)) • b₀ := fun τ ↦ by
    apply WithLp.ofLp_injective; ext i; by_cases hτ : τ < 1
    · fin_cases i <;>
        simp [v, x, b₀, A_t, cornerNegHalf, hτ, Matrix.mulVec, dotProduct]
    · fin_cases i <;>
        simp [v, x, b₀, A_t, cornerPosHalf, hτ, Matrix.mulVec, dotProduct]
  have hd : ∀ τ : ℝ, HasDerivAt x (v τ) τ := fun τ ↦ by
    rw [hv_eq]
    have hs : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-2 : ℝ)).exp
    exact hs.smul_const b₀
  have hv_cont : Continuous v := by
    rw [show v = fun τ ↦ (-2 * Real.exp (-2 * τ)) • b₀ from funext hv_eq]; fun_prop
  have hM_corners : ∀ k, IsContractingMatrix crossPolytopeMatrix (corners k) 2 (M_ k) := fun k ↦ by
    fin_cases k
    · exact isContractingMatrix_cornerNegHalf
    · exact isContractingMatrix_cornerPosHalf
  have hAt_hull : ∀ τ, A_t τ ∈ convexHull ℝ (Set.range corners) := fun τ ↦ by
    dsimp only [A_t]; split_ifs
    · exact subset_convexHull ℝ (Set.range corners) ⟨0, rfl⟩
    · exact subset_convexHull ℝ (Set.range corners) ⟨1, rfl⟩
  have hdiff : A_t 0 ≠ A_t 2 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [A_t, cornerNegHalf, cornerPosHalf] at h01
  have hx0 : x 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [x, b₀] at h0
  refine ⟨corners, M_, A_t, x, v, hM_corners, hAt_hull, hdiff, hx0, fun t ht ↦ ?_⟩
  have hrep : ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ τ in (0 : ℝ)..s, v τ := fun s _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hd τ) (hv_cont.intervalIntegrable 0 s)
    rw [hftc, add_sub_cancel]
  exact ⟨hv_cont.intervalIntegrable 0 t, hrep, Eventually.of_forall fun _ ↦ rfl,
    polyGauge_le_exp_mul_of_ldi_ac hasZeroMemInterior_crossPolytopeMatrix hM_corners ht
      (hv_cont.intervalIntegrable 0 t) hrep (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall hAt_hull)⟩

/-- **Nonlinear differential contraction witness (`Fin 2`)**: exhibits a non-affine `Differentiable`
vector field `f` whose Jacobian everywhere lies in `convexHull ℝ (Set.range ![A₀, A₁])`, proving
incremental exponential contraction for any two solutions `x, y`. -/
theorem exists_fin_two_nonlinear_contraction_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (corners : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (M_ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ),
      Differentiable ℝ f ∧ f 0 = 0 ∧
      (∀ k, IsContractingMatrix crossPolytopeMatrix (corners k) 2 (M_ k)) ∧
      (∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range corners)) ∧
      (∃ z₁ z₂, jacobianMatrix f z₁ ≠ jacobianMatrix f z₂) ∧
      (∀ (x y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t, HasDerivAt x (f (x τ)) τ) →
        (∀ τ ∈ Set.Icc 0 t, HasDerivAt y (f (y τ)) τ) →
        polyGauge crossPolytopeMatrix (x t - y t) ≤
          Real.exp (-2 * t) * polyGauge crossPolytopeMatrix (x 0 - y 0)) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    WithLp.toLp 2 fun i ↦ match i with | 0 => -2 * z 0 + (1 / 2) * Real.sin (z 1) | 1 => -3 * z 1
  let corners : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![cornerNegHalf, cornerPosHalf]
  let M_ : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := ![certNegHalf, certPosHalf]
  let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -2 | 0, 1 => (1 / 2) * Real.cos (z 1) | 1, 0 => 0 | 1, 1 => -3
  have hf_fderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((Matrix.toEuclideanLin (J z)).toContinuousLinearMap) z := fun z ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1
    have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -2 * w 0) ((-2 : ℝ) • p0) z := by
      simpa [p0] using (p0.hasFDerivAt (x := z)).const_mul (-2 : ℝ)
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * Real.sin (w 1))
        (((1 / 2) * Real.cos (z 1)) • p1) z := by
      simpa [p1, smul_smul] using ((Real.hasDerivAt_sin (z 1)).comp_hasFDerivAt z
        (p1.hasFDerivAt (x := z))).const_mul (1 / 2 : ℝ)
    have h0 := hp0.add hp1
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -3 * w 1) ((-3 : ℝ) • p1) z := by
      simpa [p1] using (p1.hasFDerivAt (x := z)).const_mul (-3 : ℝ)
    have hpi : HasFDerivAt (fun w (i : Fin 2) ↦ match i with
          | 0 => -2 * w 0 + (1 / 2) * Real.sin (w 1) | 1 => -3 * w 1)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => (-2 : ℝ) • p0 + ((1 / 2) * Real.cos (z 1)) • p1 | 1 => (-3 : ℝ) • p1) z :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z
      hpi).congr_fderiv ?_
    ext w i; fin_cases i <;>
      simp [p0, p1, J, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_fderiv z).differentiableAt
  have hf0 : f 0 = 0 := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [f]
  have hM_corners : ∀ k, IsContractingMatrix crossPolytopeMatrix (corners k) 2 (M_ k) := fun k ↦ by
    fin_cases k
    · exact isContractingMatrix_cornerNegHalf
    · exact isContractingMatrix_cornerPosHalf
  have hJ_hull : ∀ z, jacobianMatrix f z ∈ convexHull ℝ (Set.range corners) := fun z ↦ by
    rw [jacobianMatrix_eq_of_hasFDerivAt (hf_fderiv z) rfl, mem_convexHull_range_iff_exists_weights]
    let p₀ : ℝ := (1 - Real.cos (z 1)) / 2
    let p₁ : ℝ := (1 + Real.cos (z 1)) / 2
    refine ⟨![p₀, p₁], fun k ↦ ?_, ?_, ?_⟩
    · fin_cases k <;> simp [p₀, p₁] <;>
        linarith [Real.cos_le_one (z 1), Real.neg_one_le_cos (z 1)]
    · simp [Fin.sum_univ_two, p₀, p₁]; ring
    · ext i j; rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        simp [J, corners, cornerNegHalf, cornerPosHalf, p₀, p₁] <;> ring
  have hnonlin : ∃ z₁ z₂, jacobianMatrix f z₁ ≠ jacobianMatrix f z₂ := by
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ Real.pi)
    refine ⟨0, z₂, fun heq ↦ ?_⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1)
      ((jacobianMatrix_eq_of_hasFDerivAt (hf_fderiv 0) rfl).symm.trans
        (heq.trans (jacobianMatrix_eq_of_hasFDerivAt (hf_fderiv z₂) rfl)))
    simp [J, z₂, Real.cos_zero, Real.cos_pi] at h01; norm_num at h01
  exact ⟨f, corners, M_, hf_diff, hf0, hM_corners, hJ_hull, hnonlin, fun x y t ht hx hy ↦
    polyGauge_sub_le_exp_mul_of_nonlinear_hasDerivAt hasZeroMemInterior_crossPolytopeMatrix
      hM_corners hf_diff hJ_hull ht hx hy⟩

/-- **Sharpness witness 1 (outside `convexHull`)**: `A₀` and `A₁` both contract at rate `2` on
`crossPolytopeMatrix`, yet the affine combination `(-3) • A₀ + 4 • A₁` (`-3 + 4 = 1`) fails
geometric contraction. -/
theorem exists_fin_two_outside_convexHull_not_contracting_witness :
    ∃ (A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ) (M₀ M₁ : Matrix (Fin 4) (Fin 4) ℝ),
      IsContractingMatrix crossPolytopeMatrix A₀ 2 M₀ ∧
      IsContractingMatrix crossPolytopeMatrix A₁ 2 M₁ ∧
      ¬ IsGeoContracting crossPolytopeMatrix ((-3 : ℝ) • A₀ + (4 : ℝ) • A₁) := by
  refine ⟨cornerNegHalf, cornerPosHalf, certNegHalf, certPosHalf,
    isContractingMatrix_cornerNegHalf, isContractingMatrix_cornerPosHalf, ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • cornerNegHalf + (4 : ℝ) • cornerPosHalf
  change ¬ IsGeoContracting crossPolytopeMatrix B
  intro hgeo
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  obtain ⟨η, _, M, hM⟩ := (isGeoContracting_iff_exists_pos_isContractingMatrix hV B).mp hgeo
  let x₁ : EuclideanSpace ℝ (Fin 2) := colVec crossPolytopeMatrix 1
  let h₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hh₁_V : ∀ j : Fin 4, ⟪h₁, colVec crossPolytopeMatrix j⟫_ℝ ≤ 1 := fun j ↦ by
    fin_cases j <;>
      norm_num [h₁, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
  have hx₁_gauge : polyGauge crossPolytopeMatrix x₁ = 1 := le_antisymm
    (polyGauge_colVec_le_one crossPolytopeMatrix 1) <| by
      have hge := inner_le_polyGauge_of_mem_hPolyhedron hV (x := x₁) hh₁_V
      have hin : ⟪h₁, x₁⟫_ℝ = 1 := by
        norm_num [h₁, x₁, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
      linarith
  have hh₁_sub : h₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (polyGauge crossPolytopeMatrix z : EReal)) x₁ := by
    rw [subdifferential_polyGauge_eq hV x₁]; refine ⟨?_, hh₁_V⟩
    rw [hx₁_gauge]
    norm_num [h₁, x₁, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
  have hlyap :=
    (lyapunov_contracting_iff_exists_isContractingMatrix hV B η).mp ⟨M, hM⟩ x₁ h₁ hh₁_sub
  have hBx : ⟪h₁, WithLp.toLp 2 (B *ᵥ x₁.ofLp)⟫_ℝ = 1 / 2 := by
    norm_num [h₁, x₁, B, cornerNegHalf, cornerPosHalf, crossPolytope_apply, inner_eq_dotProduct,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hBx, hx₁_gauge] at hlyap; linarith

/-- **Sharpness witness 2 (non-contracting corner)**: when `A₀` contracts at rate `2` but `A₁`
fails contraction, the midpoint `(1/2) • A₀ + (1/2) • A₁` can fail `IsGeoContracting`. -/
theorem exists_fin_two_noncontracting_corner_midpoint_witness :
    ∃ (A₀ A₁ : Matrix (Fin 2) (Fin 2) ℝ) (M₀ : Matrix (Fin 4) (Fin 4) ℝ),
      IsContractingMatrix crossPolytopeMatrix A₀ 2 M₀ ∧
      ¬ IsGeoContracting crossPolytopeMatrix A₁ ∧
      ¬ IsGeoContracting crossPolytopeMatrix ((1 / 2 : ℝ) • A₀ + (1 / 2 : ℝ) • A₁) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -3
  exact ⟨matStab, A₁, certStab, isContractingMatrix_matStab,
    not_isGeoContracting_of_col0_nonneg (by norm_num [A₁]),
    not_isGeoContracting_of_col0_nonneg (by norm_num [matStab, A₁])⟩

end Witnesses

end Papers.arxiv_2103_03613

end
