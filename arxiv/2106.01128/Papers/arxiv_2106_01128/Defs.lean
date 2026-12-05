module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Data.Matrix.Scaling.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for Linear-Time Gromov-Wasserstein Distances

This module formalizes the core mathematical objects of Meyer Scetbon, Gabriel Peyré, and
Marco Cuturi, *"Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs"*
(`arXiv:2106.01128`), reusing `Matrix.HasMarginals` from `TauCeti`, `Matrix.hadamard` and
`Matrix.Norms.L2Operator` from `Mathlib`, and `bregmanDiv` / `IsOMDStep` from `CslibFrontier`.

## Main definitions

* `Simplex`, `PosSimplex`, `Couplings`: discrete probability simplices and transport couplings
  `Π_{a,b}` (Section 2, eq. `eq-GW`).
* `gwEnergy`, `gwDiscrepancy`, `matrixEntropy`, `gwEntropic`: the quadratic Gromov-Wasserstein
  energy `𝒬_{A,B}(P)`, discrepancy `GW`, and entropic GW problem `GW_ε` (Section 2).
* `LowRankFactorization`: exact low-rank cost factorization `A = A₁ A₂ᵀ` (Section 3,
  Assumption `assump-low-rank`).
* `LowRankFactor`: the Euclidean space of low-rank coupling triples `(Q, R, g)` equipped with the
  Frobenius/`ℓ₂` product inner product and canonical isometric equivalence `toEuclidean`.
* `feasibleC1`, `feasibleC2`, `feasibleC`, `feasibleC1Alpha`, `feasibleCAlpha`,
  `feasibleCAlphaPos`, `lowRankCouplings`: the feasible polytopes `𝒞(a,b,r)` and `𝒞(a,b,r,α)` and
  low-rank coupling set `Π_{a,b}(r)` (Section 4).
* `gwLowRank`, `gwLowRankAlpha`, `lotAlpha`, `gwLowRankEnt`: low-rank GW, low-rank OT, and doubly
  regularized GW objectives (Section 4, Proposition `prop:init`, Appendix B).
* `negEntropy`, `jointEntropy`, `gradNegEntropy`, `klDiv`: negative/positive joint entropy and
  generalized KL divergence defined via `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`.
* `gwObjF`, `gwFullObj`, `gradGwObjF`, `mdKernel`, `mdCriterion`, `projGrad`: GW mirror-descent
  objectives, explicit gradient, kernel triple `(K⁽¹⁾, K⁽²⁾, K⁽³⁾)`, stationarity criterion `Δ`,
  and generalized projected gradient `P_𝒞` (Section 4, Appendices A–B).
* `IsRelativelySmooth`, `spectralNorm`, `frobNorm`, `lAlpha`, `lEpsAlpha`: relative smoothness
  (Appendix A.2, Definition 1) and smoothness constants `L_α`, `L_{ε,α}`.
-/

public section

open scoped Matrix RealInnerProductSpace
open Cslib.MachineLearning.OnlineLearning.OCO

namespace Papers.arxiv_2106_01128

universe u

section SimplexAndCouplings

/-- The probability simplex `Δ_n` of nonnegative vectors summing to `1` (Section 2). -/
def Simplex (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}

/-- The interior `Δ_n^*` of the probability simplex (strictly positive entries summing to `1`,
Section 4). -/
def PosSimplex (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {a | (∀ i, 0 < a i) ∧ ∑ i, a i = 1}

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The transport polytope `Π_{a,b}` of nonnegative couplings with marginals `a` and `b`
(Section 2, eq. `eq-GW`), defined directly via `Matrix.HasMarginals`. -/
def Couplings (a : n → ℝ) (b : m → ℝ) : Set (Matrix n m ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b}

theorem mem_simplex_iff {a : n → ℝ} :
    a ∈ Simplex n ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 := by
  rfl

theorem mem_posSimplex_iff {a : n → ℝ} :
    a ∈ PosSimplex n ↔ (∀ i, 0 < a i) ∧ ∑ i, a i = 1 := by
  rfl

theorem posSimplex_subset_simplex : PosSimplex n ⊆ Simplex n :=
  fun _ h ↦ ⟨fun i ↦ (h.1 i).le, h.2⟩

theorem mem_couplings_iff {a : n → ℝ} {b : m → ℝ} {P : Matrix n m ℝ} :
    P ∈ Couplings a b ↔ (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b := by
  rfl

theorem couplings_eq_setOf (a : n → ℝ) (b : m → ℝ) :
    Couplings a b = {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b} := by
  rfl

/-- The quadratic Gromov-Wasserstein distortion energy `𝒬_{A,B}(P)` (Section 2, eq. `eq-obj-GW`). -/
def gwEnergy (A : Matrix n n ℝ) (B : Matrix m m ℝ) (P : Matrix n m ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j'

theorem gwEnergy_eq_sum (A : Matrix n n ℝ) (B : Matrix m m ℝ) (P : Matrix n m ℝ) :
    gwEnergy A B P = ∑ i, ∑ j, ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j' := by
  rfl

/-- The Gromov-Wasserstein discrepancy `GW((a, A), (b, B))` (Section 2, eq. `eq-GW`). -/
noncomputable def gwDiscrepancy (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) : ℝ :=
  sInf (gwEnergy A B '' Couplings a b)

theorem gwDiscrepancy_eq_sInf (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ) (B : Matrix m m ℝ) :
    gwDiscrepancy a A b B = sInf (gwEnergy A B '' Couplings a b) := by
  rfl

/-- Matrix entropy `H(P) = -∑_{i,j} P_{i,j} (log P_{i,j} - 1)` (Section 2, eq. `eq-GW-ent`). -/
noncomputable def matrixEntropy (P : Matrix n m ℝ) : ℝ :=
  - ∑ i, ∑ j, P i j * (Real.log (P i j) - 1)

theorem matrixEntropy_eq_neg_sum (P : Matrix n m ℝ) :
    matrixEntropy P = - ∑ i, ∑ j, P i j * (Real.log (P i j) - 1) := by
  rfl

/-- The entropic Gromov-Wasserstein discrepancy `GW_ε((a, A), (b, B))` (Section 2,
eq. `eq-GW-ent`). -/
noncomputable def gwEntropic (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun P ↦ gwEnergy A B P - ε * matrixEntropy P) '' Couplings a b)

theorem gwEntropic_eq_sInf (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (ε : ℝ) :
    gwEntropic a A b B ε =
      sInf ((fun P ↦ gwEnergy A B P - ε * matrixEntropy P) '' Couplings a b) := by
  rfl

/-- Initialization feature vector `x̃ = A^{⊙2} a` (Section 4, Proposition `prop:init`). -/
def initCostVector (A : Matrix n n ℝ) (a : n → ℝ) : n → ℝ :=
  (A ⊙ A) *ᵥ a

theorem initCostVector_eq (A : Matrix n n ℝ) (a : n → ℝ) :
    initCostVector A a = (A ⊙ A) *ᵥ a := by
  rfl

theorem initCostVector_apply (A : Matrix n n ℝ) (a : n → ℝ) (i : n) :
    initCostVector A a i = ∑ i', A i i' ^ 2 * a i' := by
  simp only [initCostVector, Matrix.mulVec, dotProduct, Matrix.hadamard_apply, sq]

/-- Initialization 1D squared-Euclidean cost matrix `C̃_{i,j} = (√x̃_i - √ỹ_j)²`
(Section 4, Proposition `prop:init`). -/
noncomputable def initCostMatrix (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) : Matrix n m ℝ :=
  Matrix.of fun i j ↦
    (Real.sqrt (initCostVector A a i) - Real.sqrt (initCostVector B b j)) ^ 2

@[simp]
theorem initCostMatrix_apply (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) (i : n) (j : m) :
    initCostMatrix A B a b i j =
      (Real.sqrt (initCostVector A a i) - Real.sqrt (initCostVector B b j)) ^ 2 := by
  rfl

/-- Frobenius inner product of two real matrices `⟨X, Y⟩ = ∑_{i,j} X_{i,j} Y_{i,j}`. -/
def matInner (X Y : Matrix n m ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

theorem matInner_eq_sum (X Y : Matrix n m ℝ) :
    matInner X Y = ∑ i, ∑ j, X i j * Y i j := by
  rfl

theorem matInner_comm (X Y : Matrix n m ℝ) : matInner X Y = matInner Y X := by
  simp only [matInner, mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- Spectral (`ℓ₂` operator) norm `‖A‖₂` of a real matrix, via `Matrix.Norms.L2Operator`. -/
noncomputable def spectralNorm [DecidableEq m] (A : Matrix n m ℝ) : ℝ :=
  ‖A‖

open scoped Matrix.Norms.L2Operator in
theorem spectralNorm_eq [DecidableEq m] (A : Matrix n m ℝ) : spectralNorm A = ‖A‖ := by
  rfl

open scoped Matrix.Norms.L2Operator in
theorem spectralNorm_nonneg [DecidableEq m] (A : Matrix n m ℝ) : 0 ≤ spectralNorm A :=
  norm_nonneg A

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{i,j}²)` of a real matrix. -/
noncomputable def frobNorm (A : Matrix n m ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

theorem frobNorm_eq_sqrt (A : Matrix n m ℝ) :
    frobNorm A = Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rfl

theorem frobNorm_nonneg (A : Matrix n m ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem frobNorm_sq_eq (A : Matrix n m ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Smoothness constant `L_α = 27 ‖A‖₂ ‖B‖₂ / α⁴` (Section 4, Proposition `prop:cvg-MD-Dykstra`). -/
noncomputable def lAlpha [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (α : ℝ) : ℝ :=
  27 * (spectralNorm A * spectralNorm B / α ^ 4)

theorem lAlpha_eq [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (α : ℝ) :
    lAlpha A B α = 27 * (spectralNorm A * spectralNorm B / α ^ 4) := by
  rfl

/-- Smoothness constant `L_{ε,α} = 27 (‖A‖₂ ‖B‖₂ / α⁴ + ε)` (Appendices A.2 and B,
Proposition `prop:cvg-MD-Dykstra-ent`). -/
noncomputable def lEpsAlpha [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε α : ℝ) : ℝ :=
  27 * (spectralNorm A * spectralNorm B / α ^ 4 + ε)

theorem lEpsAlpha_eq [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε α : ℝ) :
    lEpsAlpha A B ε α = 27 * (spectralNorm A * spectralNorm B / α ^ 4 + ε) := by
  rfl

@[simp]
theorem lEpsAlpha_zero [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (α : ℝ) :
    lEpsAlpha A B 0 α = lAlpha A B α := by
  simp [lEpsAlpha, lAlpha]

end SimplexAndCouplings

section LowRankCost

variable {n d : Type*} [Fintype d]

/-- Low-rank factorization `A = A₁ A₂ᵀ` of a square cost matrix (Section 3, Assumption
`assump-low-rank`). -/
def LowRankFactorization (A : Matrix n n ℝ) (A₁ A₂ : Matrix n d ℝ) : Prop :=
  A = A₁ * A₂ᵀ

theorem lowRankFactorization_iff {A : Matrix n n ℝ} {A₁ A₂ : Matrix n d ℝ} :
    LowRankFactorization A A₁ A₂ ↔ A = A₁ * A₂ᵀ := by
  rfl

end LowRankCost

/-! ### Low-rank factor space `(Q, R, g)` -/

/-- A low-rank coupling factor triple `(Q, R, g) ∈ ℝ^{n×r} × ℝ^{m×r} × ℝ^r` (Section 4). -/
@[ext]
structure LowRankFactor (n m r : Type u) where
  /-- Left low-rank coupling factor `Q ∈ ℝ^{n×r}`. -/
  Q : Matrix n r ℝ
  /-- Right low-rank coupling factor `R ∈ ℝ^{m×r}`. -/
  R : Matrix m r ℝ
  /-- Common marginal vector `g ∈ ℝ^r`. -/
  g : r → ℝ

namespace LowRankFactor

section Algebra

variable {n m r : Type u}

instance : Zero (LowRankFactor n m r) := ⟨⟨0, 0, 0⟩⟩
instance : Add (LowRankFactor n m r) :=
  ⟨fun x y ↦ ⟨x.Q + y.Q, x.R + y.R, x.g + y.g⟩⟩
instance : Neg (LowRankFactor n m r) := ⟨fun x ↦ ⟨-x.Q, -x.R, -x.g⟩⟩
instance : Sub (LowRankFactor n m r) :=
  ⟨fun x y ↦ ⟨x.Q - y.Q, x.R - y.R, x.g - y.g⟩⟩
instance : SMul ℝ (LowRankFactor n m r) :=
  ⟨fun c x ↦ ⟨c • x.Q, c • x.R, c • x.g⟩⟩

instance : Inhabited (LowRankFactor n m r) := ⟨0⟩

@[simp] theorem zero_Q : (0 : LowRankFactor n m r).Q = 0 := rfl
@[simp] theorem zero_R : (0 : LowRankFactor n m r).R = 0 := rfl
@[simp] theorem zero_g : (0 : LowRankFactor n m r).g = 0 := rfl

@[simp] theorem add_Q (x y : LowRankFactor n m r) : (x + y).Q = x.Q + y.Q := rfl
@[simp] theorem add_R (x y : LowRankFactor n m r) : (x + y).R = x.R + y.R := rfl
@[simp] theorem add_g (x y : LowRankFactor n m r) : (x + y).g = x.g + y.g := rfl

@[simp] theorem neg_Q (x : LowRankFactor n m r) : (-x).Q = -x.Q := rfl
@[simp] theorem neg_R (x : LowRankFactor n m r) : (-x).R = -x.R := rfl
@[simp] theorem neg_g (x : LowRankFactor n m r) : (-x).g = -x.g := rfl

@[simp] theorem sub_Q (x y : LowRankFactor n m r) : (x - y).Q = x.Q - y.Q := rfl
@[simp] theorem sub_R (x y : LowRankFactor n m r) : (x - y).R = x.R - y.R := rfl
@[simp] theorem sub_g (x y : LowRankFactor n m r) : (x - y).g = x.g - y.g := rfl

@[simp] theorem smul_Q (c : ℝ) (x : LowRankFactor n m r) : (c • x).Q = c • x.Q := rfl
@[simp] theorem smul_R (c : ℝ) (x : LowRankFactor n m r) : (c • x).R = c • x.R := rfl
@[simp] theorem smul_g (c : ℝ) (x : LowRankFactor n m r) : (c • x).g = c • x.g := rfl

instance : AddCommGroup (LowRankFactor n m r) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ (LowRankFactor n m r) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

end Algebra

section Coupling

variable {n m r : Type u} [Fintype r] [DecidableEq r]

/-- The low-rank coupling `P = Q diag(1/g) Rᵀ` associated with `(Q, R, g)` (Section 4). -/
noncomputable def coupling (x : LowRankFactor n m r) : Matrix n m ℝ :=
  x.Q * Matrix.diagonal (fun k ↦ (x.g k)⁻¹) * x.Rᵀ

theorem coupling_apply (x : LowRankFactor n m r) (i : n) (j : m) :
    x.coupling i j = ∑ k, x.Q i k * (x.g k)⁻¹ * x.R j k := by
  rw [coupling, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem coupling_eq_mul (x : LowRankFactor n m r) :
    x.coupling = x.Q * Matrix.diagonal (fun k ↦ (x.g k)⁻¹) * x.Rᵀ := by
  rfl

end Coupling

section InnerProduct

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- The Euclidean inner product core on `LowRankFactor n m r`. -/
@[expose, instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (LowRankFactor n m r) where
  inner x y :=
    (∑ i, ∑ k, x.Q i k * y.Q i k) + (∑ j, ∑ k, x.R j k * y.R j k) + (∑ k, x.g k * y.g k)
  conj_inner_symm x y := by
    simp [mul_comm]
  re_inner_nonneg x := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  definite x hx := by
    have hQ : 0 ≤ ∑ i, ∑ k, x.Q i k * x.Q i k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hR : 0 ≤ ∑ j, ∑ k, x.R j k * x.R j k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hg : 0 ≤ ∑ k, x.g k * x.g k :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hQ0 : ∑ i, ∑ k, x.Q i k * x.Q i k = 0 := by linarith
    have hR0 : ∑ j, ∑ k, x.R j k * x.R j k = 0 := by linarith
    have hg0 : ∑ k, x.g k * x.g k = 0 := by linarith
    ext i k
    · have hi : ∑ k', x.Q i k' * x.Q i k' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hQ0 i (Finset.mem_univ i)
      have hik : x.Q i k * x.Q i k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hi k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hik
    · have hj : ∑ k', x.R i k' * x.R i k' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hR0 i (Finset.mem_univ i)
      have hjk : x.R i k * x.R i k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hj k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hjk
    · have hk : x.g i * x.g i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hg0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hk
  add_left x y z := by
    simp only [add_Q, add_R, add_g, Matrix.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  smul_left x y c := by
    simp only [smul_Q, smul_R, smul_g, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum, RCLike.conj_to_real]
    ring

/-- The Euclidean `ℓ₂`/Frobenius normed group structure on `LowRankFactor n m r`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LowRankFactor n m r) :=
  (innerCore (n := n) (m := m) (r := r)).toNormedAddCommGroup

/-- The Euclidean `ℓ₂`/Frobenius inner product space structure on `LowRankFactor n m r`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (LowRankFactor n m r) :=
  InnerProductSpace.ofCore (innerCore (n := n) (m := m) (r := r)).toCore

theorem inner_eq (x y : LowRankFactor n m r) :
    ⟪x, y⟫ =
      (∑ i, ∑ k, x.Q i k * y.Q i k) + (∑ j, ∑ k, x.R j k * y.R j k) + (∑ k, x.g k * y.g k) :=
  rfl

theorem norm_sq_eq (x : LowRankFactor n m r) :
    ‖x‖ ^ 2 =
      (∑ i, ∑ k, x.Q i k ^ 2) + (∑ j, ∑ k, x.R j k ^ 2) + (∑ k, x.g k ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp only [sq]

theorem norm_sq_eq_frob (x : LowRankFactor n m r) :
    ‖x‖ ^ 2 = frobNorm x.Q ^ 2 + frobNorm x.R ^ 2 + ∑ k, x.g k ^ 2 := by
  rw [norm_sq_eq, frobNorm_sq_eq, frobNorm_sq_eq]

/-- Canonical linear isometry equivalence identifying `LowRankFactor n m r` with
`EuclideanSpace ℝ ((n × r) ⊕ (m × r) ⊕ r)`. -/
noncomputable def toEuclidean :
    LowRankFactor n m r ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((n × r) ⊕ (m × r) ⊕ r) where
  toFun x := (EuclideanSpace.equiv ((n × r) ⊕ (m × r) ⊕ r) ℝ).symm fun idx ↦ match idx with
    | Sum.inl (i, k) => x.Q i k
    | Sum.inr (Sum.inl (j, k)) => x.R j k
    | Sum.inr (Sum.inr k) => x.g k
  invFun v :=
    { Q := Matrix.of fun i k ↦ v.ofLp (Sum.inl (i, k))
      R := Matrix.of fun j k ↦ v.ofLp (Sum.inr (Sum.inl (j, k)))
      g := fun k ↦ v.ofLp (Sum.inr (Sum.inr k)) }
  left_inv x := by
    ext i k <;> rfl
  right_inv v := by
    ext idx
    rcases idx with ⟨i, k⟩ | (⟨j, k⟩ | k) <;> rfl
  map_add' x y := by
    ext idx
    rcases idx with ⟨i, k⟩ | (⟨j, k⟩ | k) <;> rfl
  map_smul' c x := by
    ext idx
    rcases idx with ⟨i, k⟩ | (⟨j, k⟩ | k) <;> rfl
  norm_map' x := by
    set v : EuclideanSpace ℝ ((n × r) ⊕ (m × r) ⊕ r) :=
      (EuclideanSpace.equiv ((n × r) ⊕ (m × r) ⊕ r) ℝ).symm fun idx ↦ match idx with
        | Sum.inl (i, k) => x.Q i k
        | Sum.inr (Sum.inl (j, k)) => x.R j k
        | Sum.inr (Sum.inr k) => x.g k
    have hsq : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, norm_sq_eq]
      simp only [v, Fintype.sum_sum_type, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
      change (∑ i, ∑ k, x.Q i k ^ 2) + ((∑ j, ∑ k, x.R j k ^ 2) + (∑ k, x.g k ^ 2)) = _
      ring
    change ‖v‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg v]

omit [Fintype n] [Fintype m] [Fintype r] in
instance instFiniteDimensional [Finite n] [Finite m] [Finite r] :
    FiniteDimensional ℝ (LowRankFactor n m r) := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite r
  exact Module.Finite.equiv (toEuclidean (n := n) (m := m) (r := r)).toLinearEquiv.symm

noncomputable instance instCompleteSpace : CompleteSpace (LowRankFactor n m r) :=
  FiniteDimensional.completeSpace ℝ (LowRankFactor n m r)

noncomputable instance instProperSpace : ProperSpace (LowRankFactor n m r) :=
  FiniteDimensional.proper ℝ (LowRankFactor n m r)

/-- Continuous linear functional projecting `ξ ↦ ξ.Q i k`. -/
noncomputable def coordQ (i : n) (k : r) : StrongDual ℝ (LowRankFactor n m r) :=
  (EuclideanSpace.proj (Sum.inl (i, k))).comp toEuclidean.toContinuousLinearMap

/-- Continuous linear functional projecting `ξ ↦ ξ.R j k`. -/
noncomputable def coordR (j : m) (k : r) : StrongDual ℝ (LowRankFactor n m r) :=
  (EuclideanSpace.proj (Sum.inr (Sum.inl (j, k)))).comp toEuclidean.toContinuousLinearMap

/-- Continuous linear functional projecting `ξ ↦ ξ.g k`. -/
noncomputable def coordG (k : r) : StrongDual ℝ (LowRankFactor n m r) :=
  (EuclideanSpace.proj (Sum.inr (Sum.inr k))).comp toEuclidean.toContinuousLinearMap

@[simp]
theorem coordQ_apply (i : n) (k : r) (x : LowRankFactor n m r) : coordQ i k x = x.Q i k := by
  rfl

@[simp]
theorem coordR_apply (j : m) (k : r) (x : LowRankFactor n m r) : coordR j k x = x.R j k := by
  rfl

@[simp]
theorem coordG_apply (k : r) (x : LowRankFactor n m r) : coordG (n := n) (m := m) k x = x.g k := by
  rfl

@[fun_prop]
theorem continuous_Q_apply (i : n) (k : r) :
    Continuous (fun x : LowRankFactor n m r ↦ x.Q i k) :=
  (coordQ i k).continuous

@[fun_prop]
theorem continuous_R_apply (j : m) (k : r) :
    Continuous (fun x : LowRankFactor n m r ↦ x.R j k) :=
  (coordR j k).continuous

@[fun_prop]
theorem continuous_g_apply (k : r) :
    Continuous (fun x : LowRankFactor n m r ↦ x.g k) :=
  (coordG (n := n) (m := m) k).continuous

/-- The `ℓ₁` norm `‖ξ‖₁ = ‖Q‖₁ + ‖R‖₁ + ‖g‖₁` on `LowRankFactor n m r`. -/
def l1Norm (x : LowRankFactor n m r) : ℝ :=
  (∑ i, ∑ k, |x.Q i k|) + (∑ j, ∑ k, |x.R j k|) + (∑ k, |x.g k|)

theorem l1Norm_eq (x : LowRankFactor n m r) :
    x.l1Norm = (∑ i, ∑ k, |x.Q i k|) + (∑ j, ∑ k, |x.R j k|) + (∑ k, |x.g k|) := by
  rfl

theorem l1Norm_nonneg (x : LowRankFactor n m r) : 0 ≤ x.l1Norm := by
  unfold l1Norm
  positivity

end InnerProduct

end LowRankFactor

section LowRankGW

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- The constraint set `𝒞₁(a, b, r)` of nonnegative `(Q, R, g)` with `g > 0`, `Q 1_r = a`,
and `R 1_r = b` (Section 4). -/
def feasibleC1 (a : n → ℝ) (b : m → ℝ) : Set (LowRankFactor n m r) :=
  {ξ | (∀ i k, 0 ≤ ξ.Q i k) ∧ (∀ j k, 0 ≤ ξ.R j k) ∧ (∀ k, 0 < ξ.g k) ∧
    (∀ i, ∑ k, ξ.Q i k = a i) ∧ (∀ j, ∑ k, ξ.R j k = b j)}

/-- The constraint set `𝒞₂(r)` of nonnegative `(Q, R, g)` with common column sums
`Qᵀ 1_n = Rᵀ 1_m = g` (Section 4). -/
def feasibleC2 : Set (LowRankFactor n m r) :=
  {ξ | (∀ i k, 0 ≤ ξ.Q i k) ∧ (∀ j k, 0 ≤ ξ.R j k) ∧ (∀ k, 0 ≤ ξ.g k) ∧
    (∀ k, ∑ i, ξ.Q i k = ξ.g k) ∧ (∀ k, ∑ j, ξ.R j k = ξ.g k)}

/-- The feasible set `𝒞(a, b, r) = 𝒞₁(a, b, r) ∩ 𝒞₂(r)` (Section 4). -/
def feasibleC (a : n → ℝ) (b : m → ℝ) : Set (LowRankFactor n m r) :=
  feasibleC1 a b ∩ feasibleC2

/-- The lower-bounded constraint set `𝒞₁(a, b, r, α) = 𝒞₁(a, b, r) ∩ {g ≥ α}` (Section 4). -/
def feasibleC1Alpha (a : n → ℝ) (b : m → ℝ) (α : ℝ) : Set (LowRankFactor n m r) :=
  feasibleC1 a b ∩ {ξ | ∀ k, α ≤ ξ.g k}

/-- The truncated feasible set `𝒞(a, b, r, α) = 𝒞₁(a, b, r, α) ∩ 𝒞₂(r)` (Section 4). -/
def feasibleCAlpha (a : n → ℝ) (b : m → ℝ) (α : ℝ) : Set (LowRankFactor n m r) :=
  feasibleC1Alpha a b α ∩ feasibleC2

/-- The strictly positive interior `𝒞₊(a, b, r, α) = {ξ ∈ 𝒞(a, b, r, α) | Q > 0, R > 0}`
required for mirror descent iterates (Section 4, Appendix B). -/
def feasibleCAlphaPos (a : n → ℝ) (b : m → ℝ) (α : ℝ) : Set (LowRankFactor n m r) :=
  {ξ ∈ feasibleCAlpha a b α | (∀ i k, 0 < ξ.Q i k) ∧ (∀ j k, 0 < ξ.R j k)}

theorem mem_feasibleC_iff {a : n → ℝ} {b : m → ℝ} {ξ : LowRankFactor n m r} :
    ξ ∈ feasibleC a b ↔
      (∀ i k, 0 ≤ ξ.Q i k) ∧ (∀ j k, 0 ≤ ξ.R j k) ∧ (∀ k, 0 < ξ.g k) ∧
      (∀ i, ∑ k, ξ.Q i k = a i) ∧ (∀ j, ∑ k, ξ.R j k = b j) ∧
      (∀ k, ∑ i, ξ.Q i k = ξ.g k) ∧ (∀ k, ∑ j, ξ.R j k = ξ.g k) := by
  constructor
  · rintro ⟨⟨hQ, hR, hg, hQr, hRr⟩, ⟨_, _, _, hQc, hRc⟩⟩
    exact ⟨hQ, hR, hg, hQr, hRr, hQc, hRc⟩
  · rintro ⟨hQ, hR, hg, hQr, hRr, hQc, hRc⟩
    exact ⟨⟨hQ, hR, hg, hQr, hRr⟩, ⟨hQ, hR, fun k ↦ (hg k).le, hQc, hRc⟩⟩

theorem mem_feasibleCAlpha_iff {a : n → ℝ} {b : m → ℝ} {α : ℝ} {ξ : LowRankFactor n m r} :
    ξ ∈ feasibleCAlpha a b α ↔ ξ ∈ feasibleC a b ∧ ∀ k, α ≤ ξ.g k := by
  constructor
  · rintro ⟨⟨h1, hα⟩, h2⟩
    exact ⟨⟨h1, h2⟩, hα⟩
  · rintro ⟨⟨h1, h2⟩, hα⟩
    exact ⟨⟨h1, hα⟩, h2⟩

theorem mem_feasibleCAlphaPos_iff {a : n → ℝ} {b : m → ℝ} {α : ℝ} {ξ : LowRankFactor n m r} :
    ξ ∈ feasibleCAlphaPos a b α ↔
      ξ ∈ feasibleCAlpha a b α ∧ (∀ i k, 0 < ξ.Q i k) ∧ (∀ j k, 0 < ξ.R j k) := by
  rfl

theorem feasibleCAlpha_subset_feasibleC (a : n → ℝ) (b : m → ℝ) (α : ℝ) :
    feasibleCAlpha (r := r) a b α ⊆ feasibleC a b :=
  fun _ h ↦ ⟨h.1.1, h.2⟩

theorem feasibleCAlphaPos_subset_feasibleCAlpha (a : n → ℝ) (b : m → ℝ) (α : ℝ) :
    feasibleCAlphaPos (r := r) a b α ⊆ feasibleCAlpha a b α :=
  fun _ h ↦ h.1

end LowRankGW

section LowRankGWExplicitRank

variable {n m : Type u} [Fintype n] [Fintype m]

/-- The set `Π_{a,b}(r)` of couplings with nonnegative rank at most `r` (Section 4). -/
def lowRankCouplings (a : n → ℝ) (b : m → ℝ) (r : Type u)
    [Fintype r] [DecidableEq r] : Set (Matrix n m ℝ) :=
  {P | ∃ ξ ∈ feasibleC (r := r) a b, P = ξ.coupling}

theorem mem_lowRankCouplings_iff {r : Type u} [Fintype r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {P : Matrix n m ℝ} :
    P ∈ lowRankCouplings a b r ↔ ∃ ξ ∈ feasibleC (r := r) a b, P = ξ.coupling := by
  rfl

/-- The low-rank Gromov-Wasserstein problem `GW-LR⁽ʳ⁾((a, A), (b, B))` (Section 4,
eq. `eq-GW-LR-reformulated`). -/
noncomputable def gwLowRank (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (r : Type u) [Fintype r] [DecidableEq r] : ℝ :=
  sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) '' feasibleC a b)

theorem gwLowRank_eq_sInf {r : Type u} [Fintype r] [DecidableEq r]
    (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ) (B : Matrix m m ℝ) :
    gwLowRank a A b B r =
      sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) '' feasibleC a b) := by
  rfl

/-- The truncated low-rank GW problem `GW-LR⁽ʳ⁾_α((a, A), (b, B))` (Section 4). -/
noncomputable def gwLowRankAlpha (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (r : Type u) [Fintype r] [DecidableEq r] (α : ℝ) : ℝ :=
  sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) '' feasibleCAlpha a b α)

theorem gwLowRankAlpha_eq_sInf {r : Type u} [Fintype r] [DecidableEq r]
    (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ) (B : Matrix m m ℝ) (α : ℝ) :
    gwLowRankAlpha a A b B r α =
      sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) ''
        feasibleCAlpha a b α) := by
  rfl

/-- The low-rank optimal transport problem `LOT⁽ʳ⁾_α(C, a, b)` (Section 4,
Proposition `prop:init`). -/
noncomputable def lotAlpha (C : Matrix n m ℝ) (a : n → ℝ) (b : m → ℝ)
    (r : Type u) [Fintype r] [DecidableEq r] (α : ℝ) : ℝ :=
  sInf ((fun ξ : LowRankFactor n m r ↦ matInner C ξ.coupling) '' feasibleCAlpha a b α)

theorem lotAlpha_eq_sInf {r : Type u} [Fintype r] [DecidableEq r]
    (C : Matrix n m ℝ) (a : n → ℝ) (b : m → ℝ) (α : ℝ) :
    lotAlpha C a b r α =
      sInf ((fun ξ : LowRankFactor n m r ↦ matInner C ξ.coupling) ''
        feasibleCAlpha a b α) := by
  rfl

end LowRankGWExplicitRank

section LowRankGWEntropy

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Negative joint entropy `H_neg(Q, R, g) = ∑ Q(log Q - 1) + ∑ R(log R - 1) + ∑ g(log g - 1)`
used as the Bregman mirror map in Appendix A.2 (`H` in L1026). -/
noncomputable def negEntropy (ξ : LowRankFactor n m r) : ℝ :=
  (∑ i, ∑ k, ξ.Q i k * (Real.log (ξ.Q i k) - 1)) +
    (∑ j, ∑ k, ξ.R j k * (Real.log (ξ.R j k) - 1)) +
    (∑ k, ξ.g k * (Real.log (ξ.g k) - 1))

theorem negEntropy_eq_sum (ξ : LowRankFactor n m r) :
    negEntropy ξ =
      (∑ i, ∑ k, ξ.Q i k * (Real.log (ξ.Q i k) - 1)) +
        (∑ j, ∑ k, ξ.R j k * (Real.log (ξ.R j k) - 1)) +
        (∑ k, ξ.g k * (Real.log (ξ.g k) - 1)) := by
  rfl

/-- Positive joint entropy `H(Q, R, g) = -H_neg(Q, R, g)` (Appendix B, eq. `eq-GW-LR-ent`). -/
noncomputable def jointEntropy (ξ : LowRankFactor n m r) : ℝ :=
  -negEntropy ξ

theorem jointEntropy_eq_neg (ξ : LowRankFactor n m r) :
    jointEntropy ξ = -negEntropy ξ := by
  rfl

omit [Fintype n] [Fintype m] [Fintype r] in
/-- Explicit gradient `∇ H_neg(Q, R, g) = (log Q, log R, log g)` of the negative joint entropy. -/
noncomputable def gradNegEntropy (ξ : LowRankFactor n m r) : LowRankFactor n m r where
  Q := ξ.Q.map Real.log
  R := ξ.R.map Real.log
  g := fun k ↦ Real.log (ξ.g k)

omit [Fintype n] [Fintype m] [Fintype r] in
@[simp]
theorem gradNegEntropy_Q (ξ : LowRankFactor n m r) (i : n) (k : r) :
    (gradNegEntropy ξ).Q i k = Real.log (ξ.Q i k) := by
  rfl

omit [Fintype n] [Fintype m] [Fintype r] in
@[simp]
theorem gradNegEntropy_R (ξ : LowRankFactor n m r) (j : m) (k : r) :
    (gradNegEntropy ξ).R j k = Real.log (ξ.R j k) := by
  rfl

omit [Fintype n] [Fintype m] [Fintype r] in
@[simp]
theorem gradNegEntropy_g (ξ : LowRankFactor n m r) (k : r) :
    (gradNegEntropy ξ).g k = Real.log (ξ.g k) := by
  rfl

/-- Generalized KL divergence `KL(ξ, ζ) = D_{H_neg}(ξ, ζ)` on `LowRankFactor n m r`, defined via
`Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`. -/
noncomputable def klDiv (ξ ζ : LowRankFactor n m r) : ℝ :=
  bregmanDiv negEntropy gradNegEntropy ξ ζ

theorem klDiv_eq_bregmanDiv (ξ ζ : LowRankFactor n m r) :
    klDiv ξ ζ = bregmanDiv negEntropy gradNegEntropy ξ ζ := by
  rfl

end LowRankGWEntropy

section LowRankGWEntExplicitRank

variable {n m : Type u} [Fintype n] [Fintype m]

/-- The doubly regularized low-rank GW problem `GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))` (Appendix B,
eq. `eq-GW-LR-ent`). -/
noncomputable def gwLowRankEnt (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (r : Type u) [Fintype r] [DecidableEq r] (ε α : ℝ) : ℝ :=
  sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling - ε * jointEntropy ξ) ''
    feasibleCAlpha a b α)

theorem gwLowRankEnt_eq_sInf {r : Type u} [Fintype r] [DecidableEq r]
    (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ) (B : Matrix m m ℝ) (ε α : ℝ) :
    gwLowRankEnt a A b B r ε α =
      sInf ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling - ε * jointEntropy ξ) ''
        feasibleCAlpha a b α) := by
  rfl

/-- The doubly regularized low-rank OT problem (Appendix A.1, proof of Proposition `prop:init`). -/
noncomputable def lotEntropicAlpha (C : Matrix n m ℝ) (a : n → ℝ) (b : m → ℝ)
    (r : Type u) [Fintype r] [DecidableEq r] (ε α : ℝ) : ℝ :=
  sInf ((fun ξ : LowRankFactor n m r ↦ matInner C ξ.coupling - ε * jointEntropy ξ) ''
    feasibleCAlpha a b α)

theorem lotEntropicAlpha_eq_sInf {r : Type u} [Fintype r] [DecidableEq r]
    (C : Matrix n m ℝ) (a : n → ℝ) (b : m → ℝ) (ε α : ℝ) :
    lotEntropicAlpha C a b r ε α =
      sInf ((fun ξ : LowRankFactor n m r ↦ matInner C ξ.coupling - ε * jointEntropy ξ) ''
        feasibleCAlpha a b α) := by
  rfl

end LowRankGWEntExplicitRank

section LowRankGWGrad

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- The non-constant part of the doubly regularized low-rank GW objective,
`F_ε(Q, R, g) = -2 ⟨A P B, P⟩ + ε H_neg(Q, R, g)` (Appendix A.2, L1028). -/
noncomputable def gwObjF [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) : ℝ :=
  -2 * matInner (A * ξ.coupling * B) ξ.coupling + ε * negEntropy ξ

theorem gwObjF_eq [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) :
    gwObjF A B ε ξ = -2 * matInner (A * ξ.coupling * B) ξ.coupling + ε * negEntropy ξ := by
  rfl

/-- The full doubly regularized low-rank GW objective `𝒬_{A,B}(P) - ε H(Q, R, g) = 𝒬_{A,B}(P) +
ε H_neg(Q, R, g)` (Section 4 and Appendix B). -/
noncomputable def gwFullObj [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) : ℝ :=
  gwEnergy A B ξ.coupling + ε * negEntropy ξ

theorem gwFullObj_eq [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) :
    gwFullObj A B ε ξ = gwEnergy A B ξ.coupling + ε * negEntropy ξ := by
  rfl

theorem gwFullObj_eq_sub_jointEntropy [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε : ℝ) (ξ : LowRankFactor n m r) :
    gwFullObj A B ε ξ = gwEnergy A B ξ.coupling - ε * jointEntropy ξ := by
  simp only [gwFullObj, jointEntropy, mul_neg, sub_neg_eq_add]

@[simp]
theorem gwFullObj_zero [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ξ : LowRankFactor n m r) :
    gwFullObj A B 0 ξ = gwEnergy A B ξ.coupling := by
  simp [gwFullObj]

@[simp]
theorem gwLowRankEnt_zero [DecidableEq r] (a : n → ℝ) (A : Matrix n n ℝ) (b : m → ℝ)
    (B : Matrix m m ℝ) (α : ℝ) :
    gwLowRankEnt a A b B r 0 α = gwLowRankAlpha a A b B r α := by
  simp [gwLowRankEnt, gwLowRankAlpha]

/-- The exact Euclidean gradient `∇ F_ε(Q, R, g)` for symmetric `A, B` (Appendix A.2, L1045–1047
with the corrected `+4` sign on `∇_g F_ε`, matching the MD kernels in Section 4 and Appendix B). -/
noncomputable def gradGwObjF [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) : LowRankFactor n m r where
  Q := (-4 : ℝ) • (A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) +
    ε • ξ.Q.map Real.log
  R := (-4 : ℝ) • (B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) +
    ε • ξ.R.map Real.log
  g := fun k ↦ 4 * (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k / (ξ.g k) ^ 2 +
    ε * Real.log (ξ.g k)

@[simp]
theorem gradGwObjF_Q [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) :
    (gradGwObjF A B ε ξ).Q =
      (-4 : ℝ) • (A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) +
        ε • ξ.Q.map Real.log := by
  rfl

@[simp]
theorem gradGwObjF_R [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) :
    (gradGwObjF A B ε ξ).R =
      (-4 : ℝ) • (B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) +
        ε • ξ.R.map Real.log := by
  rfl

@[simp]
theorem gradGwObjF_g [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ)
    (ξ : LowRankFactor n m r) (k : r) :
    (gradGwObjF A B ε ξ).g k =
      4 * (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k / (ξ.g k) ^ 2 + ε * Real.log (ξ.g k) := by
  rfl

theorem gradGwObjF_eq_add_smul_gradNegEntropy [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) (ξ : LowRankFactor n m r) :
    gradGwObjF A B ε ξ = gradGwObjF A B 0 ξ + ε • gradNegEntropy ξ := by
  ext i k
  · simp [gradGwObjF_Q, gradNegEntropy_Q]
  · simp [gradGwObjF_R, gradNegEntropy_R]
  · simp [gradGwObjF_g, gradNegEntropy_g]

/-- The mirror-descent kernel triple `K_k = (K_k⁽¹⁾, K_k⁽²⁾, K_k⁽³⁾)` for step size `γ` and
entropic weight `ε` (Section 4, eq. `eq-barycenter-GW-inner`, and Appendix B,
eq. `eq-barycenter-GW-inner-ent`). -/
noncomputable def mdKernel [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) : LowRankFactor n m r where
  Q := Matrix.of fun i k ↦
    Real.exp (4 * γ * (A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)) i k -
      (γ * ε - 1) * Real.log (ξ.Q i k))
  R := Matrix.of fun j k ↦
    Real.exp (4 * γ * (B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)) j k -
      (γ * ε - 1) * Real.log (ξ.R j k))
  g := fun k ↦
    Real.exp (-4 * γ * (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k / (ξ.g k) ^ 2 -
      (γ * ε - 1) * Real.log (ξ.g k))

@[simp]
theorem mdKernel_Q [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) (i : n) (k : r) :
    (mdKernel A B ε γ ξ).Q i k =
      Real.exp (4 * γ * (A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)) i k -
        (γ * ε - 1) * Real.log (ξ.Q i k)) := by
  rfl

@[simp]
theorem mdKernel_R [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) (j : m) (k : r) :
    (mdKernel A B ε γ ξ).R j k =
      Real.exp (4 * γ * (B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)) j k -
        (γ * ε - 1) * Real.log (ξ.R j k)) := by
  rfl

@[simp]
theorem mdKernel_g [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) (k : r) :
    (mdKernel A B ε γ ξ).g k =
      Real.exp (-4 * γ * (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k / (ξ.g k) ^ 2 -
        (γ * ε - 1) * Real.log (ξ.g k)) := by
  rfl

end LowRankGWGrad

section MirrorDescentDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f` is `L`-smooth relatively to `H` on `𝒳` (Appendix A.2, Definition 1), expressed using
`Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`. -/
def IsRelativelySmooth (X : Set E) (H : E → ℝ) (gradH : E → E)
    (f : E → ℝ) (gradf : E → E) (L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradf x, y - x⟫ + L * bregmanDiv H gradH y x

theorem isRelativelySmooth_iff {X : Set E} {H : E → ℝ} {gradH : E → E}
    {f : E → ℝ} {gradf : E → E} {L : ℝ} :
    IsRelativelySmooth X H gradH f gradf L ↔
      ∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradf x, y - x⟫ + L * bregmanDiv H gradH y x := by
  rfl

/-- Symmetrized Bregman stationarity criterion `Δ_k = γ⁻² (D_H(x, x') + D_H(x', x))`
(Section 4, Appendix A.2 Proposition `prop-MD-general`, Appendix B). -/
noncomputable def mdCriterion (H : E → ℝ) (gradH : E → E) (γ : ℝ) (x x' : E) : ℝ :=
  γ⁻¹ ^ 2 * (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x)

theorem mdCriterion_eq (H : E → ℝ) (gradH : E → E) (γ : ℝ) (x x' : E) :
    mdCriterion H gradH γ x x' =
      γ⁻¹ ^ 2 * (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x) := by
  rfl

/-- Generalized projected gradient `P_𝒳(x, γ) = γ⁻¹ (x - x')` (Section 4). -/
noncomputable def projGrad (γ : ℝ) (x x' : E) : E :=
  γ⁻¹ • (x - x')

theorem projGrad_eq (γ : ℝ) (x x' : E) : projGrad γ x x' = γ⁻¹ • (x - x') := by
  rfl

end MirrorDescentDefs

end Papers.arxiv_2106_01128

end
