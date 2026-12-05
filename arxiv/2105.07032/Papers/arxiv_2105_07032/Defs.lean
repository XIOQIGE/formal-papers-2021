module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Variable Reduction
   For Quadratic Unconstrained Binary Optimization", arXiv:2105.07032,
   https://arxiv.org/abs/2105.07032. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Nat.Log

/-!
# Definitions for QUBO Slack-Variable Reduction (`arXiv:2105.07032v1`)

Core definitions for Verma and Lewis, *Variable Reduction For Quadratic Unconstrained Binary
Optimization* (`arXiv:2105.07032v1`, `ReducedSlacksv8.tex`), built directly on canonical carriers
`UnitCommitment.IsBinaryVec`, `Optimization.Qubo.quboObj`, `Optimization.Qubo.IsQUBOMinSol`,
`Optimization.Qubo.binaryAncillaVal`, and `Optimization.mixedIntQuadOptSet`.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

section PointwiseDefs

variable {n : Type*}

/-- Real cast of an integer weight vector `a : n → ℤ`. -/
@[expose] def realCoeffs (a : n → ℤ) : n → ℝ := fun i ↦ (a i : ℝ)

lemma realCoeffs_def (a : n → ℤ) : realCoeffs a = fun i ↦ (a i : ℝ) := rfl

@[simp, grind =]
lemma realCoeffs_apply (a : n → ℤ) (i : n) : realCoeffs a i = (a i : ℝ) := rfl

end PointwiseDefs

section LinearFormsAndFeasibility

variable {m n : Type*} [Fintype n]

/-- Real-valued linear form `aᵀ x` on `x : n → ℝ`. -/
@[expose] def intLinForm (a : n → ℤ) (x : n → ℝ) : ℝ := realCoeffs a ⬝ᵥ x

lemma intLinForm_def (a : n → ℤ) (x : n → ℝ) : intLinForm a x = realCoeffs a ⬝ᵥ x := rfl

@[simp, grind =]
lemma intLinForm_apply (a : n → ℤ) (x : n → ℝ) :
    intLinForm a x = ∑ i : n, (a i : ℝ) * x i := rfl

/-- Exact integer linear form `aᵀ x` evaluated on binary vectors `x : n → ℝ`. -/
noncomputable def linFormInt (a : n → ℤ) (x : n → ℝ) : ℤ :=
  ∑ i : n, a i * if x i = 1 then 1 else 0

lemma linFormInt_def (a : n → ℤ) (x : n → ℝ) :
    linFormInt a x = ∑ i : n, a i * if x i = 1 then 1 else 0 := by
  unfold linFormInt; rfl

@[simp, grind =]
lemma linFormInt_apply (a : n → ℤ) (x : n → ℝ) :
    linFormInt a x = ∑ i : n, a i * if x i = 1 then 1 else 0 := by
  unfold linFormInt; rfl

/-- Matrix-vector product `(A x)_i` for `A : Matrix m n ℤ` and `x : n → ℝ`. -/
@[expose] def multiIntLinForm (A : Matrix m n ℤ) (x : n → ℝ) : m → ℝ :=
  (A.map Int.cast) *ᵥ x

lemma multiIntLinForm_def (A : Matrix m n ℤ) (x : n → ℝ) :
    multiIntLinForm A x = (A.map Int.cast) *ᵥ x := rfl

@[simp, grind =]
lemma multiIntLinForm_apply (A : Matrix m n ℤ) (x : n → ℝ) (i : m) :
    multiIntLinForm A x i = intLinForm (A i) x := by
  simp [multiIntLinForm, intLinForm, Matrix.mulVec, dotProduct]

/-- Base feasible set `{x ∈ {0,1}^n | aᵀ x ≤ b}` (`ReducedSlacksv8.tex`, Eq. `\ref{base}`). -/
@[expose] def baseFeasibleSet (a : n → ℤ) (b : ℤ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x ≤ (b : ℝ)}

lemma baseFeasibleSet_def (a : n → ℤ) (b : ℤ) :
    baseFeasibleSet a b = {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x ≤ (b : ℝ)} := rfl

@[simp, grind =]
lemma mem_baseFeasibleSet_iff {a : n → ℤ} {b : ℤ} {x : n → ℝ} :
    x ∈ baseFeasibleSet a b ↔ UnitCommitment.IsBinaryVec x ∧ intLinForm a x ≤ (b : ℝ) := Iff.rfl

/-- Scaled feasible set `{x ∈ {0,1}^n | aᵀ x / ρ ≤ b / ρ}` (`ReducedSlacksv8.tex`,
Eq. `\ref{transform}`). -/
@[expose] def transformedFeasibleSet (a : n → ℤ) (b : ℤ) (ρ : ℕ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x / (ρ : ℝ) ≤ (b : ℝ) / (ρ : ℝ)}

lemma transformedFeasibleSet_def (a : n → ℤ) (b : ℤ) (ρ : ℕ) :
    transformedFeasibleSet a b ρ =
      {x | UnitCommitment.IsBinaryVec x ∧ intLinForm a x / (ρ : ℝ) ≤ (b : ℝ) / (ρ : ℝ)} := rfl

@[simp, grind =]
lemma mem_transformedFeasibleSet_iff {a : n → ℤ} {b : ℤ} {ρ : ℕ} {x : n → ℝ} :
    x ∈ transformedFeasibleSet a b ρ ↔
      UnitCommitment.IsBinaryVec x ∧ intLinForm a x / (ρ : ℝ) ≤ (b : ℝ) / (ρ : ℝ) := Iff.rfl

/-- Multi-constraint base feasible set `{x ∈ {0,1}^n | ∀ i, (A x)_i ≤ b_i}`
(`ReducedSlacksv8.tex`, line 142). -/
@[expose] def multiBaseFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i ≤ (b i : ℝ)}

lemma multiBaseFeasibleSet_def (A : Matrix m n ℤ) (b : m → ℤ) :
    multiBaseFeasibleSet A b =
      {x | UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i ≤ (b i : ℝ)} := rfl

@[simp, grind =]
lemma mem_multiBaseFeasibleSet_iff {A : Matrix m n ℤ} {b : m → ℤ} {x : n → ℝ} :
    x ∈ multiBaseFeasibleSet A b ↔
      UnitCommitment.IsBinaryVec x ∧ ∀ i : m, multiIntLinForm A x i ≤ (b i : ℝ) := Iff.rfl

/-- Multi-constraint scaled feasible set `{x ∈ {0,1}^n | ∀ i, (A x)_i / ρ ≤ b_i / ρ}`
(`ReducedSlacksv8.tex`, line 142). -/
@[expose] def multiTransformedFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ) (ρ : ℕ) : Set (n → ℝ) :=
  {x | UnitCommitment.IsBinaryVec x ∧
    ∀ i : m, multiIntLinForm A x i / (ρ : ℝ) ≤ (b i : ℝ) / (ρ : ℝ)}

lemma multiTransformedFeasibleSet_def (A : Matrix m n ℤ) (b : m → ℤ) (ρ : ℕ) :
    multiTransformedFeasibleSet A b ρ =
      {x | UnitCommitment.IsBinaryVec x ∧
        ∀ i : m, multiIntLinForm A x i / (ρ : ℝ) ≤ (b i : ℝ) / (ρ : ℝ)} := rfl

@[simp, grind =]
lemma mem_multiTransformedFeasibleSet_iff {A : Matrix m n ℤ} {b : m → ℤ} {ρ : ℕ} {x : n → ℝ} :
    x ∈ multiTransformedFeasibleSet A b ρ ↔
      UnitCommitment.IsBinaryVec x ∧
        ∀ i : m, multiIntLinForm A x i / (ρ : ℝ) ≤ (b i : ℝ) / (ρ : ℝ) := Iff.rfl

/-- Constrained QUBO optimality: `xStar ∈ S` minimizes `Optimization.Qubo.quboObj Q 0 0` over
`S`. -/
@[expose] def IsConstrainedOptimal (Q : Matrix n n ℝ) (S : Set (n → ℝ)) (xStar : n → ℝ) : Prop :=
  xStar ∈ S ∧ IsMinOn (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) S xStar

lemma isConstrainedOptimal_def (Q : Matrix n n ℝ) (S : Set (n → ℝ)) (xStar : n → ℝ) :
    IsConstrainedOptimal Q S xStar =
      (xStar ∈ S ∧ IsMinOn (fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) S xStar) := rfl

@[simp, grind =]
lemma isConstrainedOptimal_iff {Q : Matrix n n ℝ} {S : Set (n → ℝ)} {xStar : n → ℝ} :
    IsConstrainedOptimal Q S xStar ↔
      xStar ∈ S ∧ ∀ x ∈ S, Optimization.Qubo.quboObj Q 0 0 xStar ≤
        Optimization.Qubo.quboObj Q 0 0 x :=
  Iff.rfl

/-- Objective spread `max_{x ∈ {0,1}^n} xᵀ Q x - min_{x ∈ {0,1}^n} xᵀ Q x`. -/
noncomputable def quboSpread (Q : Matrix n n ℝ) : ℝ :=
  sSup ((fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) '' {x | UnitCommitment.IsBinaryVec x}) -
    sInf ((fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) '' {x | UnitCommitment.IsBinaryVec x})

lemma quboSpread_def (Q : Matrix n n ℝ) :
    quboSpread Q =
      sSup ((fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) '' {x | UnitCommitment.IsBinaryVec x}) -
        sInf ((fun x ↦ Optimization.Qubo.quboObj Q 0 0 x) '' {x | UnitCommitment.IsBinaryVec x})
          := by
  unfold quboSpread; rfl

end LinearFormsAndFeasibility

section SlackAndPenaltyDefs

variable {n : Type*} [Fintype n]

/-- Minimum binary slack variable count `⌈log₂(b + 1)⌉` covering `[0, b]`. -/
@[expose] def minSlackVars (b : ℕ) : ℕ := Nat.clog 2 (b + 1)

lemma minSlackVars_def (b : ℕ) : minSlackVars b = Nat.clog 2 (b + 1) := rfl

@[simp, grind =]
lemma minSlackVars_zero : minSlackVars 0 = 0 := by simp [minSlackVars]

/-- Constant offset `(2 ^ minSlackVars b - 1) - b` padding `[0, b]` to `[0, 2^m - 1]`. -/
@[expose] def slackPadding (b : ℕ) : ℕ := (2 ^ minSlackVars b - 1) - b

lemma slackPadding_def (b : ℕ) : slackPadding b = (2 ^ minSlackVars b - 1) - b := rfl

/-- Adjusted penalty coefficient `M' = ρ^2 M` (`ReducedSlacksv8.tex`, line 179). -/
@[expose] def transformedPenaltyWeight (ρ : ℕ) (M : ℝ) : ℝ := (ρ : ℝ) ^ 2 * M

lemma transformedPenaltyWeight_def (ρ : ℕ) (M : ℝ) :
    transformedPenaltyWeight ρ M = (ρ : ℝ) ^ 2 * M := rfl

@[simp, grind =]
lemma transformedPenaltyWeight_apply (ρ : ℕ) (M : ℝ) :
    transformedPenaltyWeight ρ M = (ρ : ℝ) ^ 2 * M := rfl

/-- Padded penalized QUBO objective `xᵀ Q x + M (aᵀ x + slackPadding b - D s)^2`. -/
@[expose] def paddedPenalizedQubo (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (M : ℝ)
    (x : n → ℝ) (s : Fin (minSlackVars b) → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x +
    M * (intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2

lemma paddedPenalizedQubo_def (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (M : ℝ)
    (x : n → ℝ) (s : Fin (minSlackVars b) → ℝ) :
    paddedPenalizedQubo Q a b M x s =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 :=
  rfl

@[simp, grind =]
lemma paddedPenalizedQubo_apply (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (M : ℝ)
    (x : n → ℝ) (s : Fin (minSlackVars b) → ℝ) :
    paddedPenalizedQubo Q a b M x s =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (intLinForm a x + (slackPadding b : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 :=
  rfl

/-- Padded penalized scaled QUBO objective
`xᵀ Q x + M' (aᵀ x / ρ + slackPadding (b / ρ) - D' s')^2`. -/
noncomputable def paddedPenalizedTransformedQubo (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (ρ : ℕ)
    (M : ℝ) (x : n → ℝ) (s' : Fin (minSlackVars (b / ρ)) → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x +
    transformedPenaltyWeight ρ M *
      (intLinForm a x / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
        Optimization.Qubo.binaryAncillaVal s') ^ 2

lemma paddedPenalizedTransformedQubo_def (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (ρ : ℕ)
    (M : ℝ) (x : n → ℝ) (s' : Fin (minSlackVars (b / ρ)) → ℝ) :
    paddedPenalizedTransformedQubo Q a b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        transformedPenaltyWeight ρ M *
          (intLinForm a x / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  unfold paddedPenalizedTransformedQubo; rfl

@[simp, grind =]
lemma paddedPenalizedTransformedQubo_apply (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (ρ : ℕ)
    (M : ℝ) (x : n → ℝ) (s' : Fin (minSlackVars (b / ρ)) → ℝ) :
    paddedPenalizedTransformedQubo Q a b ρ M x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        transformedPenaltyWeight ρ M *
          (intLinForm a x / (ρ : ℝ) + (slackPadding (b / ρ) : ℝ) -
            Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  unfold paddedPenalizedTransformedQubo; rfl

/-- Unpadded penalized scaled QUBO objective `xᵀ Q x + M' (aᵀ x / ρ - D' s')^2`
(`ReducedSlacksv8.tex`, line 179). -/
noncomputable def penalizedTransformedQubo (Q : Matrix n n ℝ) (a : n → ℤ) (ρ : ℕ) (M' : ℝ)
    (m' : ℕ) (x : n → ℝ) (s' : Fin m' → ℝ) : ℝ :=
  Optimization.Qubo.quboObj Q 0 0 x +
    M' * (intLinForm a x / (ρ : ℝ) - Optimization.Qubo.binaryAncillaVal s') ^ 2

lemma penalizedTransformedQubo_def (Q : Matrix n n ℝ) (a : n → ℤ) (ρ : ℕ) (M' : ℝ)
    (m' : ℕ) (x : n → ℝ) (s' : Fin m' → ℝ) :
    penalizedTransformedQubo Q a ρ M' m' x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        M' * (intLinForm a x / (ρ : ℝ) - Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  unfold penalizedTransformedQubo; rfl

@[simp, grind =]
lemma penalizedTransformedQubo_apply (Q : Matrix n n ℝ) (a : n → ℤ) (ρ : ℕ) (M' : ℝ)
    (m' : ℕ) (x : n → ℝ) (s' : Fin m' → ℝ) :
    penalizedTransformedQubo Q a ρ M' m' x s' =
      Optimization.Qubo.quboObj Q 0 0 x +
        M' * (intLinForm a x / (ρ : ℝ) - Optimization.Qubo.binaryAncillaVal s') ^ 2 := by
  unfold penalizedTransformedQubo; rfl

end SlackAndPenaltyDefs

end Papers.arxiv_2105_07032
