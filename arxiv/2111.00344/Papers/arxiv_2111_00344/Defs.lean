module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.Optimization.FirstOrder.BoundedRegularity
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Shared Definitions for P-SIRT, Block SFP, P-BIM, and Noise-Error Analysis

Core definitions for `arXiv:2111.00344` ("Convergence and Semi-convergence of a Class of
Constrained Block Iterative Methods", Mahdi Mirzapour, Andrzej Cegielski, Tommy Elfving):

- Cutters, linearly regular operators and families, and almost cyclic control (Section 2).
- Landweber and relaxed block split-feasibility operators, plus preconditioned simultaneous
  Landweber operators (Section 2).
- Projected SIRT (`P-SIRT`, Algorithm 1) and Projected Block Iterative Method (`P-BIM`,
  Algorithm 2) with weighted least-squares objectives (Section 1).
- Regularized noisy/noise-free P-BIM iterates, noise-error constants, Elfving polynomial
  `g_{k-1}` and its unique root `ζ_k`, and the `Ψ₁`, `Ψ₂`, `Ψ₃`, and `Γ` relaxation rules
  (Sections 3–4).

## Source correspondence

- `Final-black.tex:229-264`: `weightedLeastSquaresObj`, `constrainedLSOptSet`, `psirtOp`, `psirtSeq`
- `Final-black.tex:371-438`: `cyclicControl`, `pbimStep`, `pbimSeq`
- `Final-black.tex:576-595`: `IsCutter`, `IsLinearlyRegularOp`, `IsLinearlyRegularFamily`
- `Final-black.tex:691-730`: `landweberOp`, `blockSFPOp`, `blockSFPSeq`, `IsAlmostCyclicControl`,
  `IsAlmostCyclicControlLiteral`
- `Final-black.tex:843-875`: `linLandweberOp`, `precondLandweberOp`
- `Final-black.tex:920-990`: `regGradStep`, `thetaParam`, `pbimRegStep`, `pbimRegSeq`,
  `deltaHat`, `gammaMax`, `etaMin`, `etaMax`, `sigmaMin`, `sigmaMax`,
  `uHatMax`, `errMatrixQ`, `psiFn`
- `Final-black.tex:1170-1402`: `elfvingPoly`, `elfvingZeta`, `psi1Rule`, `psi2Rule`, `psi3Rule`,
  `gammaB`, `gammaZ`, `gammaRule`, `psi1Upper`, `psi2Upper`, `psi3Upper`, `gammaUpper`,
  `betaWeighted`

## Source discrepancies

- `IsAlmostCyclicControl` uses the repaired condition `= I` at `Final-black.tex:728`, while
  `IsAlmostCyclicControlLiteral` records the literal `\subseteq I` statement for the counterexample.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2111_00344

/-! ### Cutters, Regularity, and Control Sequences (Section 2) -/

section Cutters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `T : H → H` is a *cutter* if it has at least one fixed point and
`⟪x - T x, z - T x⟫_ℝ ≤ 0` for every `x : H` and every `z ∈ Function.fixedPoints T`. -/
def IsCutter (T : H → H) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T = ((Function.fixedPoints T).Nonempty ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0) := by
  rfl

/-- Characterization of `IsCutter`. -/
@[simp, grind =]
theorem isCutter_iff {T : H → H} :
    IsCutter T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x : H, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0 := by
  rw [isCutter_def]

end Cutters

section Regularity

variable {H : Type*} [NormedAddCommGroup H]

/-- An operator `T : H → H` is *linearly regular* with constant `δ > 0` if `T` has a fixed
point and `Metric.infDist x (Function.fixedPoints T) ≤ δ * ‖T x - x‖` for all `x : H`. -/
def IsLinearlyRegularOp (δ : ℝ) (T : H → H) : Prop :=
  0 < δ ∧ (Function.fixedPoints T).Nonempty ∧
    ∀ x : H, Metric.infDist x (Function.fixedPoints T) ≤ δ * ‖T x - x‖

/-- Definitional unfolding of `IsLinearlyRegularOp`. -/
theorem isLinearlyRegularOp_def (δ : ℝ) (T : H → H) :
    IsLinearlyRegularOp δ T =
      (0 < δ ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : H, Metric.infDist x (Function.fixedPoints T) ≤ δ * ‖T x - x‖) := by
  rfl

/-- Characterization of `IsLinearlyRegularOp`. -/
@[grind =]
theorem isLinearlyRegularOp_iff {δ : ℝ} {T : H → H} :
    IsLinearlyRegularOp δ T ↔
      0 < δ ∧ (Function.fixedPoints T).Nonempty ∧
        ∀ x : H, Metric.infDist x (Function.fixedPoints T) ≤ δ * ‖T x - x‖ := by
  rw [isLinearlyRegularOp_def]

/-- A finite nonempty family of sets `F : ι → Set H` is *linearly regular* with constant `δ > 0`
if `⋂ j, F j` is nonempty and `Metric.infDist x (⋂ j, F j) ≤ δ * sup_{i} Metric.infDist x (F i)`
for all `x : H`. -/
def IsLinearlyRegularFamily {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) (F : ι → Set H) : Prop :=
  0 < δ ∧ (⋂ j : ι, F j).Nonempty ∧ ∀ x : H,
    Metric.infDist x (⋂ j : ι, F j) ≤
      δ * Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ Metric.infDist x (F i))

/-- Definitional unfolding of `IsLinearlyRegularFamily`. -/
theorem isLinearlyRegularFamily_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (δ : ℝ) (F : ι → Set H) :
    IsLinearlyRegularFamily δ F = (0 < δ ∧ (⋂ j : ι, F j).Nonempty ∧ ∀ x : H,
      Metric.infDist x (⋂ j : ι, F j) ≤
        δ * Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ Metric.infDist x (F i))) := by
  rfl

/-- Characterization of `IsLinearlyRegularFamily`. -/
@[grind =]
theorem isLinearlyRegularFamily_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {δ : ℝ} {F : ι → Set H} :
    IsLinearlyRegularFamily δ F ↔ 0 < δ ∧ (⋂ j : ι, F j).Nonempty ∧ ∀ x : H,
      Metric.infDist x (⋂ j : ι, F j) ≤
        δ * Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ Metric.infDist x (F i)) := by
  rw [isLinearlyRegularFamily_def]

end Regularity

section ControlDefs

/-- Cyclic control on `Fin p`: `[k] = k mod p` (`[NeZero p]`). -/
def cyclicControl (p : ℕ) [NeZero p] (k : ℕ) : Fin p :=
  ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩

/-- Definitional unfolding of `cyclicControl`. -/
theorem cyclicControl_def (p : ℕ) [NeZero p] (k : ℕ) :
    cyclicControl p k = ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩ := by
  rfl

/-- Coordinate value of `cyclicControl p k`. -/
@[simp, grind =]
theorem cyclicControl_val (p : ℕ) [NeZero p] (k : ℕ) :
    (cyclicControl p k : ℕ) = k % p := by
  rfl

/-- Repaired *almost cyclic control* (`Final-black.tex:728`): `p ≤ s` and every block index
`i : Fin p` appears at least once in `{idx (k + 1), ..., idx (k + s)}` for every `k : ℕ`. -/
def IsAlmostCyclicControl {p : ℕ} (idx : ℕ → Fin p) (s : ℕ) : Prop :=
  p ≤ s ∧ ∀ k : ℕ, ∀ i : Fin p, ∃ j ∈ Finset.Icc (k + 1) (k + s), idx j = i

/-- Definitional unfolding of `IsAlmostCyclicControl`. -/
theorem isAlmostCyclicControl_def {p : ℕ} (idx : ℕ → Fin p) (s : ℕ) :
    IsAlmostCyclicControl idx s =
      (p ≤ s ∧ ∀ k : ℕ, ∀ i : Fin p, ∃ j ∈ Finset.Icc (k + 1) (k + s), idx j = i) := by
  rfl

/-- Characterization of `IsAlmostCyclicControl`. -/
@[simp, grind =]
theorem isAlmostCyclicControl_iff {p : ℕ} {idx : ℕ → Fin p} {s : ℕ} :
    IsAlmostCyclicControl idx s ↔
      p ≤ s ∧ ∀ k : ℕ, ∀ i : Fin p, ∃ j ∈ Finset.Icc (k + 1) (k + s), idx j = i := by
  rw [isAlmostCyclicControl_def]

/-- Literal control definition from `Final-black.tex:728` using `\subseteq I` instead of `= I`
(used only to establish the literal-control counterexample). -/
def IsAlmostCyclicControlLiteral {p : ℕ} (idx : ℕ → Fin p) (s : ℕ) : Prop :=
  p ≤ s ∧ ∀ k : ℕ, (Finset.Icc (k + 1) (k + s)).image idx ⊆ Finset.univ

/-- Definitional unfolding of `IsAlmostCyclicControlLiteral`. -/
theorem isAlmostCyclicControlLiteral_def {p : ℕ} (idx : ℕ → Fin p) (s : ℕ) :
    IsAlmostCyclicControlLiteral idx s =
      (p ≤ s ∧ ∀ k : ℕ, (Finset.Icc (k + 1) (k + s)).image idx ⊆ Finset.univ) := by
  rfl

/-- Equivalence showing `IsAlmostCyclicControlLiteral` reduces to `p ≤ s`. -/
@[simp, grind =]
theorem isAlmostCyclicControlLiteral_iff {p : ℕ} {idx : ℕ → Fin p} {s : ℕ} :
    IsAlmostCyclicControlLiteral idx s ↔ p ≤ s := by
  simp [isAlmostCyclicControlLiteral_def]

end ControlDefs

/-! ### Landweber and Block SFP Operators (Section 2) -/

section LandweberOp

variable {H H₀ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- Landweber operator `L{S}(x) = x + ‖A‖⁻² A^*(S(Ax) - Ax)` associated to `S : H₀ → H₀` and a
bounded linear operator `A : H →L[ℝ] H₀`. -/
noncomputable def landweberOp (S : H₀ → H₀) (A : H →L[ℝ] H₀) (x : H) : H :=
  x + (‖A‖ ^ 2)⁻¹ • A.adjoint (S (A x) - A x)

/-- Definitional unfolding of `landweberOp`. -/
theorem landweberOp_def (S : H₀ → H₀) (A : H →L[ℝ] H₀) :
    landweberOp S A = fun x ↦ x + (‖A‖ ^ 2)⁻¹ • A.adjoint (S (A x) - A x) := by
  rfl

/-- Pointwise evaluation formula for `landweberOp`. -/
@[simp, grind =]
theorem landweberOp_apply (S : H₀ → H₀) (A : H →L[ℝ] H₀) (x : H) :
    landweberOp S A x = x + (‖A‖ ^ 2)⁻¹ • A.adjoint (S (A x) - A x) := by
  rfl

end LandweberOp

section LinAndPrecondLandweber

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Linear Landweber operator `T_{A,b}(x) = x + ‖A‖⁻² A^*(b - Ax)` for a linear system
`A x = b`. -/
noncomputable def linLandweberOp (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) : H₁ :=
  x + (‖A‖ ^ 2)⁻¹ • A.adjoint (b - A x)

/-- Definitional unfolding of `linLandweberOp`. -/
theorem linLandweberOp_def (A : H₁ →L[ℝ] H₂) (b : H₂) :
    linLandweberOp A b = fun x ↦ x + (‖A‖ ^ 2)⁻¹ • A.adjoint (b - A x) := by
  rfl

/-- Pointwise evaluation formula for `linLandweberOp`. -/
@[simp, grind =]
theorem linLandweberOp_apply (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    linLandweberOp A b x = x + (‖A‖ ^ 2)⁻¹ • A.adjoint (b - A x) := by
  rfl

/-- `linLandweberOp A b` equals `landweberOp (fun _ ↦ b) A`. -/
theorem linLandweberOp_eq_landweberOp (A : H₁ →L[ℝ] H₂) (b : H₂) :
    linLandweberOp A b = landweberOp (fun _ ↦ b) A := by
  rfl

/-- Preconditioned Landweber operator `T_{M^{1/2} A N^{1/2}, M^{1/2} b}` (`\hat T` at
`Final-black.tex:864`). -/
noncomputable def precondLandweberOp (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁)
    (A : H₁ →L[ℝ] H₂) (b : H₂) : H₁ → H₁ :=
  linLandweberOp ((CFC.sqrt M).comp (A.comp (CFC.sqrt N))) (CFC.sqrt M b)

/-- Definitional unfolding of `precondLandweberOp`. -/
theorem precondLandweberOp_def (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁)
    (A : H₁ →L[ℝ] H₂) (b : H₂) :
    precondLandweberOp M N A b =
      linLandweberOp ((CFC.sqrt M).comp (A.comp (CFC.sqrt N))) (CFC.sqrt M b) := by
  rfl

/-- Evaluation formula for `precondLandweberOp`. -/
@[simp, grind =]
theorem precondLandweberOp_apply (M : H₂ →L[ℝ] H₂) (N : H₁ →L[ℝ] H₁)
    (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    precondLandweberOp M N A b x =
      linLandweberOp ((CFC.sqrt M).comp (A.comp (CFC.sqrt N))) (CFC.sqrt M b) x := by
  rfl

end LinAndPrecondLandweber

section BlockSFP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single block-SFP operator `V_i^{λ,μ} = U_{i,μ} ∘ T_{i,λ}` (`Final-black.tex:709`). -/
noncomputable def blockSFPOp {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (lam mu : ℝ) (i : ι) (x : H) : H :=
  krasnoselskiiAvg mu (U i) (krasnoselskiiAvg lam (landweberOp (S i) (A i)) x)

/-- Definitional unfolding of `blockSFPOp`. -/
theorem blockSFPOp_def {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (lam mu : ℝ) (i : ι) :
    blockSFPOp S U A lam mu i =
      krasnoselskiiAvg mu (U i) ∘ krasnoselskiiAvg lam (landweberOp (S i) (A i)) := by
  rfl

/-- Pointwise evaluation formula for `blockSFPOp`. -/
@[simp, grind =]
theorem blockSFPOp_apply {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (lam mu : ℝ) (i : ι) (x : H) :
    blockSFPOp S U A lam mu i x =
      krasnoselskiiAvg mu (U i) (krasnoselskiiAvg lam (landweberOp (S i) (A i)) x) := by
  rfl

/-- Sequence generated by the block-SFP algorithm (`Final-black.tex:715,721`). -/
noncomputable def blockSFPSeq {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (idx : ℕ → ι) (lam mu : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => blockSFPOp S U A (lam k) (mu k) (idx k) (blockSFPSeq S U A idx lam mu x₀ k)

/-- Initial iterate of `blockSFPSeq`. -/
@[simp, grind =]
theorem blockSFPSeq_zero {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (idx : ℕ → ι) (lam mu : ℕ → ℝ) (x₀ : H) :
    blockSFPSeq S U A idx lam mu x₀ 0 = x₀ := by
  rfl

/-- Recurrence step of `blockSFPSeq`. -/
@[simp, grind =]
theorem blockSFPSeq_succ {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (S : ∀ i, H₀ i → H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (idx : ℕ → ι) (lam mu : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    blockSFPSeq S U A idx lam mu x₀ (k + 1) =
      blockSFPOp S U A (lam k) (mu k) (idx k) (blockSFPSeq S U A idx lam mu x₀ k) := by
  rfl

end BlockSFP

/-! ### P-SIRT and P-BIM Matrix Formulations (Section 1) -/

section PSIRTAndPBIM

/-- `M`-weighted squared least-squares residual `‖b - A x‖_M^2 = ‖M^{1/2}(b - A x)‖_2^2`. -/
noncomputable def weightedLeastSquaresObj {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(CFC.sqrt M).toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2

/-- Definitional unfolding of `weightedLeastSquaresObj`. -/
theorem weightedLeastSquaresObj_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLeastSquaresObj M A b x =
      ‖(CFC.sqrt M).toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 := by
  rfl

/-- Constrained `M`-weighted least-squares optimal set `arg min_{x ∈ C} ‖b - A x‖_M^2`. -/
def constrainedLSOptSet {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | ∀ y ∈ C, weightedLeastSquaresObj M A b x ≤ weightedLeastSquaresObj M A b y}

/-- Definitional unfolding of `constrainedLSOptSet`. -/
theorem constrainedLSOptSet_def {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    constrainedLSOptSet C M A b =
      {x ∈ C | ∀ y ∈ C, weightedLeastSquaresObj M A b x ≤ weightedLeastSquaresObj M A b y} := by
  rfl

/-- Membership characterization for `constrainedLSOptSet`. -/
@[simp, grind =]
theorem mem_constrainedLSOptSet_iff {m n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {M : Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constrainedLSOptSet C M A b ↔
      x ∈ C ∧ ∀ y ∈ C, weightedLeastSquaresObj M A b x ≤ weightedLeastSquaresObj M A b y := by
  rw [constrainedLSOptSet_def]
  rfl

/-- Single-step P-SIRT / P-BIM block operator
`P_C(x + (λ / ‖M^{1/2} A‖^2) (M^{1/2} A)ᵀ (M^{1/2} b - M^{1/2} A x))`. -/
noncomputable def psirtOp {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let aHat : Matrix (Fin m) (Fin n) ℝ := CFC.sqrt M * A
  let bHat : EuclideanSpace ℝ (Fin m) := (CFC.sqrt M).toEuclideanLin b
  Metric.nearestPointProj C
    (x + (lam / Matrix.spectralNorm aHat ^ 2) •
      aHatᵀ.toEuclideanLin (bHat - aHat.toEuclideanLin x))

/-- Definitional unfolding of `psirtOp`. -/
theorem psirtOp_def {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    psirtOp C M A b lam = fun x ↦
      Metric.nearestPointProj C
        (x + (lam / Matrix.spectralNorm (CFC.sqrt M * A) ^ 2) •
          (CFC.sqrt M * A)ᵀ.toEuclideanLin
            ((CFC.sqrt M).toEuclideanLin b - (CFC.sqrt M * A).toEuclideanLin x)) := by
  rfl

/-- Pointwise evaluation formula for `psirtOp`. -/
@[simp, grind =]
theorem psirtOp_apply {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    psirtOp C M A b lam x =
      Metric.nearestPointProj C
        (x + (lam / Matrix.spectralNorm (CFC.sqrt M * A) ^ 2) •
          (CFC.sqrt M * A)ᵀ.toEuclideanLin
            ((CFC.sqrt M).toEuclideanLin b - (CFC.sqrt M * A).toEuclideanLin x)) := by
  rfl

/-- P-SIRT sequence generated by Algorithm 1 (`Final-black.tex:246`). -/
noncomputable def psirtSeq {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => psirtOp C M A b (lam k) (psirtSeq C M A b lam x₀ k)

/-- Initial iterate of `psirtSeq`. -/
@[simp, grind =]
theorem psirtSeq_zero {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    psirtSeq C M A b lam x₀ 0 = x₀ := by
  rfl

/-- Recurrence step of `psirtSeq`. -/
@[simp, grind =]
theorem psirtSeq_succ {m n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    psirtSeq C M A b lam x₀ (k + 1) =
      psirtOp C M A b (lam k) (psirtSeq C M A b lam x₀ k) := by
  rfl

/-- Single P-BIM step at iteration `k` using cyclic control (`Final-black.tex:399`). -/
noncomputable def pbimStep {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  psirtOp (C (cyclicControl p k)) (M (cyclicControl p k)) (A (cyclicControl p k))
    (b (cyclicControl p k)) (lam k) x

/-- Definitional unfolding of `pbimStep`. -/
theorem pbimStep_def {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (k : ℕ) :
    pbimStep C M A b lam k =
      psirtOp (C (cyclicControl p k)) (M (cyclicControl p k)) (A (cyclicControl p k))
        (b (cyclicControl p k)) (lam k) := by
  rfl

/-- Pointwise evaluation formula for `pbimStep`. -/
@[simp, grind =]
theorem pbimStep_apply {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    pbimStep C M A b lam k x =
      psirtOp (C (cyclicControl p k)) (M (cyclicControl p k)) (A (cyclicControl p k))
        (b (cyclicControl p k)) (lam k) x := by
  rfl

/-- Sequence generated by Algorithm 2 (`P-BIM`, `Final-black.tex:391-403`). -/
noncomputable def pbimSeq {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pbimStep C M A b lam k (pbimSeq C M A b lam x₀ k)

/-- Initial iterate of `pbimSeq`. -/
@[simp, grind =]
theorem pbimSeq_zero {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pbimSeq C M A b lam x₀ 0 = x₀ := by
  rfl

/-- Recurrence step of `pbimSeq`. -/
@[simp, grind =]
theorem pbimSeq_succ {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (lam : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pbimSeq C M A b lam x₀ (k + 1) =
      pbimStep C M A b lam k (pbimSeq C M A b lam x₀ k) := by
  rfl

end PSIRTAndPBIM

/-! ### Regularized P-BIM, Noise-Error Quantities, and Relaxation Rules (Sections 3–4) -/

section NoiseErrorDefs

/-- Regularized block gradient direction `u(x, b_t) = A_tᵀ M_t (b_t - A_t x) - α x`
(`Final-black.tex:922`). -/
noncomputable def regGradStep {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x)) - α • x

/-- Definitional unfolding of `regGradStep`. -/
theorem regGradStep_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    regGradStep M A α = fun x b ↦
      Aᵀ.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x)) - α • x := by
  rfl

/-- Pointwise evaluation formula for `regGradStep`. -/
@[simp, grind =]
theorem regGradStep_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    regGradStep M A α x b =
      Aᵀ.toEuclideanLin (M.toEuclideanLin (b - A.toEuclideanLin x)) - α • x := by
  rfl

/-- Scaled relaxation parameter `θ = λ / (‖M^{1/2} A‖^2 + α)` (`Final-black.tex:928`). -/
noncomputable def thetaParam {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (α lam : ℝ) : ℝ :=
  lam / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + α)

/-- Definitional unfolding of `thetaParam`. -/
theorem thetaParam_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α lam : ℝ) :
    thetaParam M A α lam = lam / (Matrix.spectralNorm (CFC.sqrt M * A) ^ 2 + α) := by
  rfl

/-- Single regularized P-BIM step `P_{C_{idx k}}(x + θ_k u^{idx k}(x, b_{idx k}))`
(`Final-black.tex:938,944`). -/
noncomputable def pbimRegStep {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Metric.nearestPointProj (C (idx k))
    (x + θ k • regGradStep (M (idx k)) (A (idx k)) α x (b (idx k)))

/-- Definitional unfolding of `pbimRegStep`. -/
theorem pbimRegStep_def {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    pbimRegStep C M A b idx α θ k = fun x ↦
      Metric.nearestPointProj (C (idx k))
        (x + θ k • regGradStep (M (idx k)) (A (idx k)) α x (b (idx k))) := by
  rfl

/-- Pointwise evaluation formula for `pbimRegStep`. -/
@[simp, grind =]
theorem pbimRegStep_apply {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pbimRegStep C M A b idx α θ k x =
      Metric.nearestPointProj (C (idx k))
        (x + θ k • regGradStep (M (idx k)) (A (idx k)) α x (b (idx k))) := by
  rfl

/-- Sequence generated by regularized P-BIM (`Final-black.tex:938,944`). -/
noncomputable def pbimRegSeq {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pbimRegStep C M A b idx α θ k (pbimRegSeq C M A b idx α θ x₀ k)

/-- Initial iterate of `pbimRegSeq`. -/
@[simp, grind =]
theorem pbimRegSeq_zero {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    pbimRegSeq C M A b idx α θ x₀ 0 = x₀ := by
  rfl

/-- Recurrence step of `pbimRegSeq`. -/
@[simp, grind =]
theorem pbimRegSeq_succ {p n : ℕ} {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (θ : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pbimRegSeq C M A b idx α θ x₀ (k + 1) =
      pbimRegStep C M A b idx α θ k (pbimRegSeq C M A b idx α θ x₀ k) := by
  rfl

/-- Error-propagation matrix `Q = (1 - θ α) Id - θ Aᵀ M A` as a continuous linear map on
`EuclideanSpace ℝ (Fin n)` (`Final-black.tex:1034`). -/
noncomputable def errMatrixQ {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (α θ : ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 - θ * α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    θ • (Aᵀ * M * A).toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `errMatrixQ`. -/
theorem errMatrixQ_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α θ : ℝ) :
    errMatrixQ M A α θ =
      (1 - θ * α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        θ • (Aᵀ * M * A).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation formula for `errMatrixQ`. -/
@[simp, grind =]
theorem errMatrixQ_apply {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (α θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    errMatrixQ M A α θ x =
      (1 - θ * α) • x - θ • (Aᵀ * M * A).toEuclideanLin x := by
  rfl

/-- Smallest positive singular value `σ̲ = min_{1 ≤ t ≤ p} σ_min^+(M_t^{1/2} A_t)`
(`Final-black.tex:965`). -/
noncomputable def sigmaMin {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun t : Fin p ↦ Matrix.minPosSingularValue (CFC.sqrt (M t) * A t)

/-- Definitional unfolding of `sigmaMin`. -/
theorem sigmaMin_def {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) :
    sigmaMin M A = Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin p ↦ Matrix.minPosSingularValue (CFC.sqrt (M t) * A t)) := by
  rfl

/-- Largest spectral norm `σ̄ = max_{1 ≤ t ≤ p} ‖M_t^{1/2} A_t‖` (`Final-black.tex:966`). -/
noncomputable def sigmaMax {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun t : Fin p ↦ Matrix.spectralNorm (CFC.sqrt (M t) * A t)

/-- Definitional unfolding of `sigmaMax`. -/
theorem sigmaMax_def {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) :
    sigmaMax M A = Finset.univ.sup' Finset.univ_nonempty
      (fun t : Fin p ↦ Matrix.spectralNorm (CFC.sqrt (M t) * A t)) := by
  rfl

/-- Perturbation bound `δ̂ = max_{1 ≤ t ≤ p} ‖A_tᵀ M_t δb^t‖` (`Final-black.tex:952`). -/
noncomputable def deltaHat {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun t : Fin p ↦ ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖

/-- Definitional unfolding of `deltaHat`. -/
theorem deltaHat_def {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) :
    deltaHat M A deltaB = Finset.univ.sup' Finset.univ_nonempty
      (fun t : Fin p ↦ ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖) := by
  rfl

/-- Weighted block vector norm `β_v = max_{1 ≤ t ≤ p} ‖M_t^{1/2} v^t‖`
(`Final-black.tex:1295-1298`). -/
noncomputable def betaWeighted {p : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (v : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun t : Fin p ↦ ‖(CFC.sqrt (M t)).toEuclideanLin (v t)‖

/-- Definitional unfolding of `betaWeighted`. -/
theorem betaWeighted_def {p : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (v : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) :
    betaWeighted M v = Finset.univ.sup' Finset.univ_nonempty
      (fun t : Fin p ↦ ‖(CFC.sqrt (M t)).toEuclideanLin (v t)‖) := by
  rfl

/-- `γ_k = max_{0 ≤ j ≤ k} |θ̄_j - θ_j|` (`Final-black.tex:955`). -/
def gammaMax (θBar θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ |θBar j - θ j|

/-- Definitional unfolding of `gammaMax`. -/
theorem gammaMax_def (θBar θ : ℕ → ℝ) (k : ℕ) :
    gammaMax θBar θ k =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun j ↦ |θBar j - θ j| := by
  rfl

/-- `η̲_k = min_{0 ≤ j ≤ k} θ_j` (`Final-black.tex:956`). -/
def etaMin (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one θ

/-- Definitional unfolding of `etaMin`. -/
theorem etaMin_def (θ : ℕ → ℝ) (k : ℕ) :
    etaMin θ k = (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one θ := by
  rfl

/-- `η̄_k = max_{0 ≤ j ≤ k} θ_j` (`Final-black.tex:957`). -/
def etaMax (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one θ

/-- Definitional unfolding of `etaMax`. -/
theorem etaMax_def (θ : ℕ → ℝ) (k : ℕ) :
    etaMax θ k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one θ := by
  rfl

/-- `û_k = max_{0 ≤ s ≤ k} ‖u^s(x̄^s, b̄^{idx s})‖` (`Final-black.tex:970`). -/
noncomputable def uHatMax {p n : ℕ} {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (bBar : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ)
    (xBar : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
    fun s ↦ ‖regGradStep (M (idx s)) (A (idx s)) α (xBar s) (bBar (idx s))‖

/-- Definitional unfolding of `uHatMax`. -/
theorem uHatMax_def {p n : ℕ} {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (bBar : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ)
    (xBar : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    uHatMax M A bBar idx α xBar k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
      (fun s ↦ ‖regGradStep (M (idx s)) (A (idx s)) α (xBar s) (bBar (idx s))‖) := by
  rfl

/-- Noise-error function `Ψ^k(x, y) = (1 - (1 - y x^2)^k) / x` (`Final-black.tex:988`). -/
noncomputable def psiFn (k : ℕ) (x y : ℝ) : ℝ :=
  (1 - (1 - y * x ^ 2) ^ k) / x

/-- Definitional unfolding of `psiFn`. -/
theorem psiFn_def (k : ℕ) (x y : ℝ) :
    psiFn k x y = (1 - (1 - y * x ^ 2) ^ k) / x := by
  rfl

/-- Elfving polynomial `g_{k-1}(y) = (2 k - 1) y^{k-1} - ∑_{j=0}^{k-2} y^j`
(`Final-black.tex:1171`). -/
def elfvingPoly (k : ℕ) (y : ℝ) : ℝ :=
  (2 * (k : ℝ) - 1) * y ^ (k - 1) - ∑ j ∈ Finset.range (k - 1), y ^ j

/-- Definitional unfolding of `elfvingPoly`. -/
theorem elfvingPoly_def (k : ℕ) (y : ℝ) :
    elfvingPoly k y = (2 * (k : ℝ) - 1) * y ^ (k - 1) - ∑ j ∈ Finset.range (k - 1), y ^ j := by
  rfl

/-- Canonical root `ζ_k ∈ (0, 1)` of `elfvingPoly k` for `k ≥ 2`, returning `0` if none exists
(`Final-black.tex:1173`). -/
noncomputable def elfvingZeta (k : ℕ) : ℝ :=
  Classical.epsilon fun y : ℝ ↦ y ∈ Set.Ioo (0 : ℝ) 1 ∧ elfvingPoly k y = 0

/-- Definitional unfolding of `elfvingZeta`. -/
theorem elfvingZeta_def (k : ℕ) :
    elfvingZeta k =
      Classical.epsilon (fun y : ℝ ↦ y ∈ Set.Ioo (0 : ℝ) 1 ∧ elfvingPoly k y = 0) := by
  rfl

/-- `Ψ₁`-rule relaxation parameters (`Final-black.tex:1238-1241`). -/
noncomputable def psi1Rule (sbar : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2
  else 2 * sbar⁻¹ ^ 2 * (1 - elfvingZeta k)

/-- Definitional unfolding of `psi1Rule`. -/
theorem psi1Rule_def (sbar : ℝ) (k : ℕ) :
    psi1Rule sbar k =
      if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2 else 2 * sbar⁻¹ ^ 2 * (1 - elfvingZeta k) := by
  rfl

/-- `Ψ₂`-rule relaxation parameters (`Final-black.tex:1244-1248`). -/
noncomputable def psi2Rule (sbar : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2
  else 2 * sbar⁻¹ ^ 2 * ((1 - elfvingZeta k) / (1 - elfvingZeta k ^ k) ^ 2)

/-- Definitional unfolding of `psi2Rule`. -/
theorem psi2Rule_def (sbar : ℝ) (k : ℕ) :
    psi2Rule sbar k =
      if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2
      else 2 * sbar⁻¹ ^ 2 * ((1 - elfvingZeta k) / (1 - elfvingZeta k ^ k) ^ 2) := by
  rfl

/-- `Ψ₃`-rule relaxation parameters (`Final-black.tex:1252-1256`). -/
noncomputable def psi3Rule (sbar r : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2
  else 2 * sbar⁻¹ ^ 2 * ((1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k) ^ (1 - r))

/-- Definitional unfolding of `psi3Rule`. -/
theorem psi3Rule_def (sbar r : ℝ) (k : ℕ) :
    psi3Rule sbar r k =
      if k ≤ 1 then Real.sqrt 2 * sbar⁻¹ ^ 2
      else 2 * sbar⁻¹ ^ 2 * ((1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k) ^ (1 - r)) := by
  rfl

/-- Quantity `ℬ = 2 √2 β_b (β_b + β_{δb})` appearing in the `Γ`-rule (`Final-black.tex:1370`). -/
noncomputable def gammaB (betaB betaDeltaB : ℝ) : ℝ :=
  2 * Real.sqrt 2 * betaB * (betaB + betaDeltaB)

/-- Definitional unfolding of `gammaB`. -/
theorem gammaB_def (betaB betaDeltaB : ℝ) :
    gammaB betaB betaDeltaB = 2 * Real.sqrt 2 * betaB * (betaB + betaDeltaB) := by
  rfl

/-- Quantity `𝒵_{k,r} = (1 - ζ_k)^{(1-r)/2} / √(1 - ζ_k^k)` appearing in the `Γ`-rule
(`Final-black.tex:1371-1372`). -/
noncomputable def gammaZ (r : ℝ) (k : ℕ) : ℝ :=
  (1 - elfvingZeta k) ^ ((1 - r) / 2) / Real.sqrt (1 - elfvingZeta k ^ k)

/-- Definitional unfolding of `gammaZ`. -/
theorem gammaZ_def (r : ℝ) (k : ℕ) :
    gammaZ r k = (1 - elfvingZeta k) ^ ((1 - r) / 2) / Real.sqrt (1 - elfvingZeta k ^ k) := by
  rfl

/-- `Γ`-rule relaxation parameters (`Final-black.tex:1376-1380`). -/
noncomputable def gammaRule (sbar betaB betaDeltaB r : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then Real.sqrt 2 / sbar ^ 2
  else
    let bVal := gammaB betaB betaDeltaB
    let zVal := gammaZ r k
    (bVal + zVal ^ 2 * betaDeltaB ^ 2 -
        zVal * betaDeltaB * Real.sqrt (zVal ^ 2 * betaDeltaB ^ 2 + 2 * bVal)) /
      (2 * sbar ^ 2 * betaB ^ 2)

/-- Definitional unfolding of `gammaRule`. -/
theorem gammaRule_def (sbar betaB betaDeltaB r : ℝ) (k : ℕ) :
    gammaRule sbar betaB betaDeltaB r k =
      if k ≤ 1 then Real.sqrt 2 / sbar ^ 2
      else
        (gammaB betaB betaDeltaB + gammaZ r k ^ 2 * betaDeltaB ^ 2 -
            gammaZ r k * betaDeltaB *
              Real.sqrt (gammaZ r k ^ 2 * betaDeltaB ^ 2 + 2 * gammaB betaB betaDeltaB)) /
          (2 * sbar ^ 2 * betaB ^ 2) := by
  rfl

/-- Analytic noise-error upper bound expression for the `Ψ₁`-rule (`Final-black.tex:1286-1287`). -/
noncomputable def psi1Upper (betaDeltaB smin : ℝ) (k : ℕ) : ℝ :=
  (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) / (1 - elfvingZeta k)

/-- Definitional unfolding of `psi1Upper`. -/
theorem psi1Upper_def (betaDeltaB smin : ℝ) (k : ℕ) :
    psi1Upper betaDeltaB smin k =
      (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) / (1 - elfvingZeta k) := by
  rfl

/-- Analytic noise-error upper bound expression for the `Ψ₂`-rule (`Final-black.tex:1288`). -/
noncomputable def psi2Upper (betaDeltaB smin : ℝ) (k : ℕ) : ℝ :=
  (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k)

/-- Definitional unfolding of `psi2Upper`. -/
theorem psi2Upper_def (betaDeltaB smin : ℝ) (k : ℕ) :
    psi2Upper betaDeltaB smin k =
      (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k) := by
  rfl

/-- Analytic noise-error upper bound expression for the `Ψ₃`-rule (`Final-black.tex:1289`). -/
noncomputable def psi3Upper (betaDeltaB smin r : ℝ) (k : ℕ) : ℝ :=
  (betaDeltaB / smin) * (1 - elfvingZeta k) ^ (-r / 2)

/-- Definitional unfolding of `psi3Upper`. -/
theorem psi3Upper_def (betaDeltaB smin r : ℝ) (k : ℕ) :
    psi3Upper betaDeltaB smin r k =
      (betaDeltaB / smin) * (1 - elfvingZeta k) ^ (-r / 2) := by
  rfl

/-- Analytic noise-error upper bound expression for the `Γ`-rule (`Final-black.tex:1398-1401`). -/
noncomputable def gammaUpper (betaDeltaB smin r : ℝ) (k : ℕ) : ℝ :=
  (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) *
    (1 - elfvingZeta k) ^ (-r / 2)

/-- Definitional unfolding of `gammaUpper`. -/
theorem gammaUpper_def (betaDeltaB smin r : ℝ) (k : ℕ) :
    gammaUpper betaDeltaB smin r k =
      (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) *
        (1 - elfvingZeta k) ^ (-r / 2) := by
  rfl

end NoiseErrorDefs

end Papers.arxiv_2111_00344
