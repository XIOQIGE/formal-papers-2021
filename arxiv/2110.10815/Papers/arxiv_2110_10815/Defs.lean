module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Feedback Alignment on Deep Linear Networks

This module defines the shared mathematical carriers, population covariance and loss functionals,
single-sample Feedback Alignment (FA) updates, rectangular diagonal matrix constructors, and
continuous and discrete scalar FA dynamical systems from `arXiv:2110.10815v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2110_10815.SamplePair`: input-output pair carrier
  `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin o)`.
- `Papers.arxiv_2110_10815.sigmaXX`, `Papers.arxiv_2110_10815.sigmaXY`: population moment
  matrices `Σ_xx = E[x xᵀ]` and `Σ_xy = E[y xᵀ]`.
- `Papers.arxiv_2110_10815.twoLayerPredict`, `Papers.arxiv_2110_10815.mseLossTwoLayer`,
  `Papers.arxiv_2110_10815.faSampleDrift₁`, `Papers.arxiv_2110_10815.faSampleDrift₂`:
  2-layer linear network prediction, population MSE loss, and single-sample FA updates.
- `Papers.arxiv_2110_10815.prefixMatrix`, `Papers.arxiv_2110_10815.suffixMatrix`,
  `Papers.arxiv_2110_10815.netMatrix`, `Papers.arxiv_2110_10815.multiLayerPredict`,
  `Papers.arxiv_2110_10815.mseLossMulti`, `Papers.arxiv_2110_10815.faSampleDriftMulti`:
  `L`-layer linear network product matrices, population MSE loss, and single-sample FA updates.
- `Papers.arxiv_2110_10815.rectDiag`, `Papers.arxiv_2110_10815.hasMatrixDerivWithinAt`:
  rectangular diagonal matrices and entrywise matrix trajectory derivatives.
- `Papers.arxiv_2110_10815.isScalarFASol`, `Papers.arxiv_2110_10815.faIntegrationConst`,
  `Papers.arxiv_2110_10815.faDiscriminant`, `Papers.arxiv_2110_10815.faLayerConst`,
  `Papers.arxiv_2110_10815.isMultiLayerFASol`, `Papers.arxiv_2110_10815.layerInitCoeff`,
  `Papers.arxiv_2110_10815.layerProdConst`, `Papers.arxiv_2110_10815.eulerFASeq`,
  `Papers.arxiv_2110_10815.midpointFASeqTwo`, `Papers.arxiv_2110_10815.midpointFASeqMulti`:
  continuous and discrete scalar FA systems analyzed across Sections 2–5.

## Source correspondence

- `intro.tex` (`arXiv:2110.10815v1`, ``,
  ``): `faSampleDrift₁`, `faSampleDrift₂`, `faSampleDriftMulti`.
- `scalar.tex` (`arXiv:2110.10815v1`, ``,
  ``): `sigmaXX`, `sigmaXY`, `twoLayerPredict`, `mseLossTwoLayer`, `isScalarFASol`,
  `faIntegrationConst`, `faDiscriminant`.
- `highdim.tex` (`arXiv:2110.10815v1`, ``,
  ``): `prefixMatrix`, `suffixMatrix`, `netMatrix`, `isMultiLayerFASol`,
  `layerInitCoeff`, `layerProdConst`.
- `discrete.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``, ``, ``): `eulerFASeq`,
  `midpointFASeqTwo`, `midpointFASeqMulti`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_10815

open MeasureTheory Matrix Set
open scoped BigOperators

/-! ### 1. Population Moments and Linear Network Models -/

/-- Input-output pair space `ℝ^d × ℝ^o` equipped with the Euclidean `L²` norm on both factors. -/
abbrev SamplePair (d o : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin o)

/-- Input second-moment matrix `Σ_xx = E[x xᵀ] ∈ ℝ^{d × d}` of a distribution `μ` on
`ℝ^d × ℝ^o`. -/
noncomputable def sigmaXX {d o : ℕ} (μ : Measure (SamplePair d o)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ p, p.1 i * p.1 j ∂μ

lemma sigmaXX_def {d o : ℕ} (μ : Measure (SamplePair d o)) :
    sigmaXX μ = Matrix.of fun i j ↦ ∫ p, p.1 i * p.1 j ∂μ := rfl

@[simp]
lemma sigmaXX_apply {d o : ℕ} (μ : Measure (SamplePair d o)) (i j : Fin d) :
    sigmaXX μ i j = ∫ p, p.1 i * p.1 j ∂μ := rfl

/-- Cross-covariance matrix `Σ_xy = E[y xᵀ] ∈ ℝ^{o × d}` of a distribution `μ` on
`ℝ^d × ℝ^o`. -/
noncomputable def sigmaXY {d o : ℕ} (μ : Measure (SamplePair d o)) :
    Matrix (Fin o) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ p, p.2 i * p.1 j ∂μ

lemma sigmaXY_def {d o : ℕ} (μ : Measure (SamplePair d o)) :
    sigmaXY μ = Matrix.of fun i j ↦ ∫ p, p.2 i * p.1 j ∂μ := rfl

@[simp]
lemma sigmaXY_apply {d o : ℕ} (μ : Measure (SamplePair d o)) (i : Fin o) (j : Fin d) :
    sigmaXY μ i j = ∫ p, p.2 i * p.1 j ∂μ := rfl

/-- Predicted output `ŷ = W₂ W₁ x ∈ ℝ^o` of a 2-layer linear network. -/
def twoLayerPredict {d h o : ℕ} (W₁ : Matrix (Fin h) (Fin d) ℝ)
    (W₂ : Matrix (Fin o) (Fin h) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin o) :=
  WithLp.toLp 2 ((W₂ * W₁).mulVec x.ofLp)

lemma twoLayerPredict_def {d h o : ℕ} (W₁ : Matrix (Fin h) (Fin d) ℝ)
    (W₂ : Matrix (Fin o) (Fin h) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerPredict W₁ W₂ x = WithLp.toLp 2 ((W₂ * W₁).mulVec x.ofLp) := rfl

@[simp]
lemma twoLayerPredict_apply {d h o : ℕ} (W₁ : Matrix (Fin h) (Fin d) ℝ)
    (W₂ : Matrix (Fin o) (Fin h) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin o) :
    twoLayerPredict W₁ W₂ x i = ((W₂ * W₁).mulVec x.ofLp) i := rfl

/-- Population mean-squared-error loss `ℒ(W₁, W₂) = (1/2) E[‖y - W₂ W₁ x‖₂²]` for a 2-layer
linear network. -/
noncomputable def mseLossTwoLayer {d h o : ℕ} (μ : Measure (SamplePair d o))
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, ‖p.2 - twoLayerPredict W₁ W₂ p.1‖ ^ 2 ∂μ

lemma mseLossTwoLayer_def {d h o : ℕ} (μ : Measure (SamplePair d o))
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ) :
    mseLossTwoLayer μ W₁ W₂ =
      (1 / 2 : ℝ) * ∫ p, ‖p.2 - twoLayerPredict W₁ W₂ p.1‖ ^ 2 ∂μ := rfl

/-- Single-sample Feedback Alignment drift `- (M (ŷ - y)) xᵀ` for the first-layer weight matrix
`W₁` (unit step size), where `ŷ = W₂ W₁ x` and `M ∈ ℝ^{h × o}` is the fixed FA matrix. -/
def faSampleDrift₁ {d h o : ℕ} (M : Matrix (Fin h) (Fin o) ℝ)
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ)
    (p : SamplePair d o) : Matrix (Fin h) (Fin d) ℝ :=
  -(M * Matrix.vecMulVec (twoLayerPredict W₁ W₂ p.1 - p.2).ofLp p.1.ofLp)

lemma faSampleDrift₁_def {d h o : ℕ} (M : Matrix (Fin h) (Fin o) ℝ)
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ)
    (p : SamplePair d o) :
    faSampleDrift₁ M W₁ W₂ p =
      -(M * Matrix.vecMulVec (twoLayerPredict W₁ W₂ p.1 - p.2).ofLp p.1.ofLp) := rfl

/-- Single-sample Feedback Alignment drift `- (ŷ - y) (W₁ x)ᵀ` for the second-layer weight matrix
`W₂` (unit step size). -/
def faSampleDrift₂ {d h o : ℕ} (W₁ : Matrix (Fin h) (Fin d) ℝ)
    (W₂ : Matrix (Fin o) (Fin h) ℝ) (p : SamplePair d o) : Matrix (Fin o) (Fin h) ℝ :=
  -Matrix.vecMulVec (twoLayerPredict W₁ W₂ p.1 - p.2).ofLp (W₁.mulVec p.1.ofLp)

lemma faSampleDrift₂_def {d h o : ℕ} (W₁ : Matrix (Fin h) (Fin d) ℝ)
    (W₂ : Matrix (Fin o) (Fin h) ℝ) (p : SamplePair d o) :
    faSampleDrift₂ W₁ W₂ p =
      -Matrix.vecMulVec (twoLayerPredict W₁ W₂ p.1 - p.2).ofLp (W₁.mulVec p.1.ofLp) := rfl

/-- Prefix matrix product `W_{[1:k]} = W_k ⋯ W_1 ∈ ℝ^{h_k × h_0}` for `0 ≤ k ≤ L` (with
`W_{[1:0]} = I`). -/
def prefixMatrix {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    (k : ℕ) → k ≤ L → Matrix (Fin (dims k)) (Fin (dims 0)) ℝ
  | 0, _ => 1
  | k + 1, hk => W ⟨k, Nat.lt_of_succ_le hk⟩ * prefixMatrix W k (Nat.le_of_succ_le hk)

@[simp]
lemma prefixMatrix_zero {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) (h0 : 0 ≤ L) :
    prefixMatrix W 0 h0 = 1 := rfl

@[simp]
lemma prefixMatrix_succ {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ L) :
    prefixMatrix W (k + 1) hk =
      W ⟨k, Nat.lt_of_succ_le hk⟩ * prefixMatrix W k (Nat.le_of_succ_le hk) := rfl

/-- Suffix matrix product `W_{[k+1:L]} = W_L ⋯ W_{k+1} ∈ ℝ^{h_L × h_k}` for `0 ≤ k ≤ L` (with
`W_{[L+1:L]} = I`). -/
def suffixMatrix {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ L) : Matrix (Fin (dims L)) (Fin (dims k)) ℝ :=
  if hlt : k < L then
    suffixMatrix W (k + 1) hlt * W ⟨k, hlt⟩
  else
    have heq : k = L := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    heq ▸ 1
termination_by L - k

/-- End-to-end linear network matrix `W_{[1:L]} = W_L ⋯ W_1 ∈ ℝ^{h_L × h_0}`. -/
def netMatrix {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    Matrix (Fin (dims L)) (Fin (dims 0)) ℝ :=
  prefixMatrix W L le_rfl

lemma netMatrix_def {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    netMatrix W = prefixMatrix W L le_rfl := rfl

/-- Predicted output `ŷ = W_{[1:L]} x ∈ ℝ^{h_L}` of an `L`-layer linear network. -/
def multiLayerPredict {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) : EuclideanSpace ℝ (Fin (dims L)) :=
  WithLp.toLp 2 ((netMatrix W).mulVec x.ofLp)

@[simp]
lemma multiLayerPredict_apply {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (i : Fin (dims L)) :
    multiLayerPredict W x i = ((netMatrix W).mulVec x.ofLp) i := rfl

/-- Population MSE loss `ℒ(W) = (1/2) E[‖y - W_{[1:L]} x‖₂²]` of an `L`-layer linear network. -/
noncomputable def mseLossMulti {L : ℕ} {dims : ℕ → ℕ}
    (μ : Measure (SamplePair (dims 0) (dims L)))
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, ‖p.2 - multiLayerPredict W p.1‖ ^ 2 ∂μ

lemma mseLossMulti_def {L : ℕ} {dims : ℕ → ℕ}
    (μ : Measure (SamplePair (dims 0) (dims L)))
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    mseLossMulti μ W = (1 / 2 : ℝ) * ∫ p, ‖p.2 - multiLayerPredict W p.1‖ ^ 2 ∂μ := rfl

/-- Single-sample Feedback Alignment drift `- (M_ℓ (ŷ - y)) (W_{[1:ℓ-1]} x)ᵀ` for layer `ℓ` of an
`L`-layer linear network. -/
def faSampleDriftMulti {L : ℕ} {dims : ℕ → ℕ}
    (M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (ℓ : Fin L) (p : SamplePair (dims 0) (dims L)) :
    Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
  -(M ℓ * Matrix.vecMulVec (multiLayerPredict W p.1 - p.2).ofLp
      ((prefixMatrix W ℓ.val ℓ.isLt.le).mulVec p.1.ofLp))

lemma faSampleDriftMulti_def {L : ℕ} {dims : ℕ → ℕ}
    (M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (ℓ : Fin L) (p : SamplePair (dims 0) (dims L)) :
    faSampleDriftMulti M W ℓ p =
      -(M ℓ * Matrix.vecMulVec (multiLayerPredict W p.1 - p.2).ofLp
        ((prefixMatrix W ℓ.val ℓ.isLt.le).mulVec p.1.ofLp)) := rfl

/-! ### 2. Rectangular Diagonal Matrices and Entrywise Trajectory Derivatives -/

/-- Rectangular diagonal matrix `rectDiag m n θ ∈ ℝ^{m × n}` with `(i, j)`-entry `θ i` when
`i = j` and `0` otherwise. -/
def rectDiag (m n : ℕ) (θ : ℕ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then θ i else 0

lemma rectDiag_def (m n : ℕ) (θ : ℕ → ℝ) :
    rectDiag m n θ =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then θ i else 0 := rfl

@[simp]
lemma rectDiag_apply (m n : ℕ) (θ : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n θ i j = if (i : ℕ) = (j : ℕ) then θ i else 0 := rfl

/-- Entrywise derivative of a matrix-valued curve `W : ℝ → Matrix (Fin m) (Fin n) ℝ` within a set
`s ⊆ ℝ` at time `t`. -/
def hasMatrixDerivWithinAt {m n : ℕ} (W : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W' : Matrix (Fin m) (Fin n) ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), HasDerivWithinAt (fun τ ↦ W τ i j) (W' i j) s t

lemma hasMatrixDerivWithinAt_def {m n : ℕ} (W : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (W' : Matrix (Fin m) (Fin n) ℝ) (s : Set ℝ) (t : ℝ) :
    hasMatrixDerivWithinAt W W' s t ↔
      ∀ (i : Fin m) (j : Fin n), HasDerivWithinAt (fun τ ↦ W τ i j) (W' i j) s t := Iff.rfl

/-! ### 3. Continuous Scalar Feedback Alignment Systems -/

/-- Solution predicate for the 2-layer scalar Feedback Alignment ODE system on `[0, ∞)`:
`θ₁'(t) = d (λ - θ₂(t) θ₁(t))` and `θ₂'(t) = (λ - θ₂(t) θ₁(t)) θ₁(t)`. -/
def isScalarFASol (d lam : ℝ) (θ₁ θ₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt θ₁ (d * (lam - θ₂ t * θ₁ t)) (Ici 0) t ∧
      HasDerivWithinAt θ₂ ((lam - θ₂ t * θ₁ t) * θ₁ t) (Ici 0) t

lemma isScalarFASol_def (d lam : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    isScalarFASol d lam θ₁ θ₂ ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt θ₁ (d * (lam - θ₂ t * θ₁ t)) (Ici 0) t ∧
          HasDerivWithinAt θ₂ ((lam - θ₂ t * θ₁ t) * θ₁ t) (Ici 0) t := Iff.rfl

/-- Integration constant `K = θ₂(0) - θ₁(0)² / (2 d)` for the 2-layer scalar FA ODE. -/
noncomputable def faIntegrationConst (d θ₁₀ θ₂₀ : ℝ) : ℝ :=
  θ₂₀ - θ₁₀ ^ 2 / (2 * d)

lemma faIntegrationConst_def (d θ₁₀ θ₂₀ : ℝ) :
    faIntegrationConst d θ₁₀ θ₂₀ = θ₂₀ - θ₁₀ ^ 2 / (2 * d) := rfl

@[simp]
lemma faIntegrationConst_zero_scheme {d : ℝ} (θ₀ : ℝ) :
    faIntegrationConst d θ₀ (θ₀ ^ 2 / (2 * d)) = 0 := by
  simp [faIntegrationConst]

/-- Cubic discriminant `Δ = -4 d² (8 d K³ + 27 λ²)` governing the number of real equilibria of the
2-layer scalar FA ODE. -/
def faDiscriminant (d K lam : ℝ) : ℝ :=
  -4 * d ^ 2 * (8 * d * K ^ 3 + 27 * lam ^ 2)

lemma faDiscriminant_def (d K lam : ℝ) :
    faDiscriminant d K lam = -4 * d ^ 2 * (8 * d * K ^ 3 + 27 * lam ^ 2) := rfl

/-- Extended layer FA constant `d_ℓ` for `ℓ ∈ {0, ..., L - 1}` (0-indexed), equal to `d ⟨ℓ, h⟩`
for hidden layers `ℓ < L - 1` and `1` at the output layer `ℓ = L - 1`. -/
def faLayerConst {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) : ℝ :=
  if h : ℓ.val < L - 1 then d ⟨ℓ.val, h⟩ else 1

lemma faLayerConst_def {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) :
    faLayerConst d ℓ = if h : ℓ.val < L - 1 then d ⟨ℓ.val, h⟩ else 1 := rfl

@[simp]
lemma faLayerConst_of_lt {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) (h : ℓ.val < L - 1) :
    faLayerConst d ℓ = d ⟨ℓ.val, h⟩ :=
  dite_eq_left h

@[simp]
lemma faLayerConst_last {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) (h : ¬ℓ.val < L - 1) :
    faLayerConst d ℓ = 1 :=
  dite_eq_right h

/-- Solution predicate for the `L`-layer scalar Feedback Alignment ODE system on `[0, ∞)`:
`θ_ℓ'(t) = d_ℓ (λ - ∏_{j < L} θ_j(t)) (∏_{j < ℓ} θ_j(t))` with `d_L = 1`. -/
def isMultiLayerFASol {L : ℕ} (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (θ : Fin L → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
    HasDerivWithinAt (θ ℓ)
      (faLayerConst d ℓ * (lam - ∏ j : Fin L, θ j t) *
        ∏ j ∈ Finset.univ.filter (· < ℓ), θ j t)
      (Ici 0) t

lemma isMultiLayerFASol_def {L : ℕ} (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (θ : Fin L → ℝ → ℝ) :
    isMultiLayerFASol d lam θ ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
        HasDerivWithinAt (θ ℓ)
          (faLayerConst d ℓ * (lam - ∏ j : Fin L, θ j t) *
            ∏ j ∈ Finset.univ.filter (· < ℓ), θ j t)
          (Ici 0) t := Iff.rfl

/-- Auxiliary sequence `c_k` (`0 ≤ k < L`) recursively defining the deterministic power-law
initialization constants for `L`-layer continuous and midpoint-discrete FA:
`c_0 = 1` and `c_{k+1} = (d_{k+1} / (2^{k+1} d_1)) * ∏_{j ≤ k} c_j`. -/
noncomputable def layerInitCoeffAux {L : ℕ} (d : Fin (L - 1) → ℝ) :
    (k : ℕ) → k < L → ℝ
  | 0, _ => 1
  | k + 1, hk =>
      (faLayerConst d ⟨k + 1, hk⟩ / ((2 : ℝ) ^ (k + 1) * faLayerConst d ⟨0, by omega⟩)) *
        ∏ j : Fin (k + 1), layerInitCoeffAux d j.val (Nat.lt_of_lt_of_le j.isLt (by omega))

/-- Layerwise power-law coefficient `κ_ℓ` (`ℓ : Fin L`) satisfying `θ_ℓ = κ_ℓ θ_1^{2^ℓ}` along
both zero-integration-constant `L`-layer continuous FA trajectories and zero-initialized `L`-layer
midpoint FA iterates. -/
noncomputable def layerInitCoeff {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) : ℝ :=
  layerInitCoeffAux d ℓ.val ℓ.isLt

lemma layerInitCoeff_def {L : ℕ} (d : Fin (L - 1) → ℝ) (ℓ : Fin L) :
    layerInitCoeff d ℓ = layerInitCoeffAux d ℓ.val ℓ.isLt := rfl

@[simp]
lemma layerInitCoeff_zero {L : ℕ} (d : Fin (L - 1) → ℝ) (hL : 0 < L) :
    layerInitCoeff d ⟨0, hL⟩ = 1 := by
  simp [layerInitCoeff, layerInitCoeffAux]

lemma layerInitCoeff_succ {L : ℕ} (d : Fin (L - 1) → ℝ) (k : ℕ) (hk : k + 1 < L) :
    layerInitCoeff d ⟨k + 1, hk⟩ =
      (faLayerConst d ⟨k + 1, hk⟩ / ((2 : ℝ) ^ (k + 1) * faLayerConst d ⟨0, by omega⟩)) *
        ∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)), layerInitCoeff d j := by
  rw [layerInitCoeff_def, layerInitCoeffAux]
  refine congrArg
    ((faLayerConst d ⟨k + 1, hk⟩ / ((2 : ℝ) ^ (k + 1) * faLayerConst d ⟨0, by omega⟩)) * ·) ?_
  symm
  refine Finset.prod_bij (fun (j : Fin L) (hj : j ∈ Finset.univ.filter (· < ⟨k + 1, hk⟩)) ↦
    (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro b _
    exact ⟨⟨b.val, Nat.lt_trans b.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  · intro _ _
    rfl

/-- Effective product coefficient `𝔎 = ∏_{ℓ < L} κ_ℓ` in the reduced `L`-layer equation
`θ₁' = d₁ (λ - 𝔎 θ₁^{2^L - 1})`. -/
noncomputable def layerProdConst {L : ℕ} (d : Fin (L - 1) → ℝ) : ℝ :=
  ∏ ℓ : Fin L, layerInitCoeff d ℓ

lemma layerProdConst_def {L : ℕ} (d : Fin (L - 1) → ℝ) :
    layerProdConst d = ∏ ℓ : Fin L, layerInitCoeff d ℓ := rfl

/-! ### 4. Discrete Scalar Feedback Alignment Recurrences -/

/-- Standard forward Euler 2-layer scalar FA recurrence:
`x_{t+1} = x_t + η d (λ - y_t x_t)`, `y_{t+1} = y_t + η (λ - y_t x_t) x_t`. -/
def eulerFASeq (η d lam x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | t + 1 =>
      let p := eulerFASeq η d lam x₀ y₀ t
      (p.1 + η * d * (lam - p.2 * p.1), p.2 + η * (lam - p.2 * p.1) * p.1)

@[simp]
lemma eulerFASeq_zero (η d lam x₀ y₀ : ℝ) :
    eulerFASeq η d lam x₀ y₀ 0 = (x₀, y₀) := rfl

@[simp]
lemma eulerFASeq_succ (η d lam x₀ y₀ : ℝ) (t : ℕ) :
    eulerFASeq η d lam x₀ y₀ (t + 1) =
      let p := eulerFASeq η d lam x₀ y₀ t
      (p.1 + η * d * (lam - p.2 * p.1), p.2 + η * (lam - p.2 * p.1) * p.1) := rfl

/-- Modified ("midpoint") 2-layer scalar FA recurrence:
`x_{t+1} = x_t + η d (λ - y_t x_t)`,
`y_{t+1} = y_t + η (λ - y_t x_t) ((x_{t+1} + x_t) / 2)`. -/
noncomputable def midpointFASeqTwo (η d lam x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | t + 1 =>
      let p := midpointFASeqTwo η d lam x₀ y₀ t
      let xNext := p.1 + η * d * (lam - p.2 * p.1)
      (xNext, p.2 + η * (lam - p.2 * p.1) * ((xNext + p.1) / 2))

@[simp]
lemma midpointFASeqTwo_zero (η d lam x₀ y₀ : ℝ) :
    midpointFASeqTwo η d lam x₀ y₀ 0 = (x₀, y₀) := rfl

@[simp]
lemma midpointFASeqTwo_succ (η d lam x₀ y₀ : ℝ) (t : ℕ) :
    midpointFASeqTwo η d lam x₀ y₀ (t + 1) =
      let p := midpointFASeqTwo η d lam x₀ y₀ t
      let xNext := p.1 + η * d * (lam - p.2 * p.1)
      (xNext, p.2 + η * (lam - p.2 * p.1) * ((xNext + p.1) / 2)) := rfl

/-- Single-step update of the `L`-layer midpoint FA recurrence, computed recursively from layer `0`
upward so `θ_j^{(t + 1/2)} = (θ_j^{(t+1)} + θ_j^{(t)}) / 2` uses newly updated lower layers
`j < ℓ`. -/
noncomputable def midpointFAStepAux {L : ℕ} (η : ℝ) (d : Fin (L - 1) → ℝ) (err : ℝ)
    (θ : Fin L → ℝ) : (k : ℕ) → k < L → ℝ
  | 0, hk => θ ⟨0, hk⟩ + η * faLayerConst d ⟨0, hk⟩ * err
  | k + 1, hk =>
      θ ⟨k + 1, hk⟩ +
        η * faLayerConst d ⟨k + 1, hk⟩ *
          (∏ j : Fin (k + 1),
            (midpointFAStepAux η d err θ j.val (Nat.lt_of_lt_of_le j.isLt (by omega)) +
              θ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩) / 2) * err

/-- `L`-layer midpoint FA sequence:
`θ_ℓ^{(t+1)} = θ_ℓ^{(t)} + η d_ℓ (∏_{j < ℓ} (θ_j^{(t+1)} + θ_j^{(t)}) / 2) (λ - ∏_j θ_j^{(t)})`
with `d_L = 1`. -/
noncomputable def midpointFASeqMulti {L : ℕ} (η : ℝ) (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (θ₀ : Fin L → ℝ) : ℕ → Fin L → ℝ
  | 0 => θ₀
  | t + 1 =>
      let θ := midpointFASeqMulti η d lam θ₀ t
      let err := lam - ∏ j : Fin L, θ j
      fun ℓ ↦ midpointFAStepAux η d err θ ℓ.val ℓ.isLt

@[simp]
lemma midpointFASeqMulti_zero {L : ℕ} (η : ℝ) (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (θ₀ : Fin L → ℝ) :
    midpointFASeqMulti η d lam θ₀ 0 = θ₀ := rfl

/-- Explicit layerwise recurrence equation satisfied by `midpointFASeqMulti`. -/
lemma midpointFASeqMulti_succ_apply {L : ℕ} (η : ℝ) (d : Fin (L - 1) → ℝ) (lam : ℝ)
    (θ₀ : Fin L → ℝ) (t : ℕ) (ℓ : Fin L) :
    midpointFASeqMulti η d lam θ₀ (t + 1) ℓ =
      midpointFASeqMulti η d lam θ₀ t ℓ +
        η * faLayerConst d ℓ *
          (∏ j ∈ Finset.univ.filter (· < ℓ),
            (midpointFASeqMulti η d lam θ₀ (t + 1) j +
              midpointFASeqMulti η d lam θ₀ t j) / 2) *
          (lam - ∏ j : Fin L, midpointFASeqMulti η d lam θ₀ t j) := by
  let θ := midpointFASeqMulti η d lam θ₀ t
  let err := lam - ∏ j : Fin L, θ j
  rcases ℓ with ⟨k, hk⟩
  cases k with
  | zero =>
      have hemp : Finset.univ.filter (· < (⟨0, hk⟩ : Fin L)) = ∅ := by
        ext x
        simp [Fin.lt_def]
      simp [midpointFASeqMulti, midpointFAStepAux, hemp]
  | succ k =>
      simp only [midpointFASeqMulti, midpointFAStepAux]
      have hprod :
          (∏ j : Fin (k + 1),
            (midpointFAStepAux η d err θ j.val (Nat.lt_of_lt_of_le j.isLt (by omega)) +
              θ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩) / 2) =
          ∏ j ∈ Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin L)),
            (midpointFAStepAux η d err θ j.val j.isLt + θ j) / 2 := by
        symm
        refine Finset.prod_bij
          (fun (j : Fin L) (hj : j ∈ Finset.univ.filter (· < ⟨k + 1, hk⟩)) ↦
            (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (k + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
          (fun b _ ↦ ⟨⟨b.val, Nat.lt_trans b.isLt hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      dsimp only [θ, err] at hprod ⊢
      rw [hprod]

end Papers.arxiv_2110_10815

