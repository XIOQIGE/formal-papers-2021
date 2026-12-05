module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2103_12259.NonlocalKinematics
public import Papers.arxiv_2103_12259.StabilizationParameters

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Meshfree Scheme, Newmark Time Integration, and Coupled Newton Solver

Formalizes under standard Lean axioms Sections 3.1–3.2 (spatial discretization, stabilization,
global discrete conservation, assembly, Newmark time integration, Jury unconditional stability, and
coupled Newton block solver) of Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal
poromechanics model for dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

## Main declarations

- **Section 3.1**: `discreteShapeTensor`, `discreteShapeTensor_posDef_cubicGrid`,
  `discreteNonlocalDefGrad_affine`, `discreteNonuniformDef_annihilation`,
  `discreteNonlocalPressGrad_affine`, `discreteNonuniformPot_annihilation`,
  `discreteCheckerboard_zeroEnergyMode_fin_three`, `discreteForceUnstab`, `discreteForceStab`,
  `discreteVolRate_linear_eq_trace`, `discreteFlowUnstab`, `discreteFlowStab`, global conservation
  laws, `assembleVector`, `assembleMatrix`, `discreteMomentumResidual`, `discreteMassResidual`.
- **Section 3.2**: `newmarkAccel`, `newmarkVel`, `newmarkDispl`, `newmarkPress`,
  `newmarkPressAmp_unconditionallyStable_iff`, `newmark_unconditionallyStable_iff`,
  `newmarkParams_benchmark_stable`, `coupledBlockMatrix`, `newtonIncrement`, `newtonStep`.

## Source correspondence

- Section 3.1 (`\label{space_momentum_balance}`–`\label{space_mass_balance}`, lines 377–408):
  spatial discretization, stabilization, conservation, and assembly.
- Section 3.2 (`\label{residual_momentum}`–`\label{tangent-matrix}`, lines 410–485): coupled
  residuals, Newmark time integration, Jury stability, and block Newton solver.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open scoped Matrix RealInnerProductSpace

/-! ### Section 3.1: Meshfree Spatial Discretization & Shape Tensor -/

/-- Discrete reference bond vector $\boldsymbol{\xi}_{(ij)} = \boldsymbol{x}_j - \boldsymbol{x}_i$.
-/
def discreteBond {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    EuclideanSpace ℝ (Fin d) := x j - x i

/-- Unfolding identity for `discreteBond`. -/
theorem discreteBond_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    discreteBond x i j = x j - x i := rfl

/-- Zero self-bond at a material point. -/
@[simp, grind =] theorem discreteBond_self {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : discreteBond x i i = 0 := sub_self (x i)

/-- Antisymmetry $\boldsymbol{\xi}_{(ji)} = -\boldsymbol{\xi}_{(ij)}$ of `discreteBond`. -/
theorem discreteBond_swap {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    discreteBond x j i = -discreteBond x i j := (neg_sub (x j) (x i)).symm

/-- Discrete deformed bond vector $\underline{\boldsymbol{Y}}_{(ij)} = (\boldsymbol{x}_j +
\boldsymbol{u}_j) - (\boldsymbol{x}_i + \boldsymbol{u}_i)$. -/
def discreteDefState {ι : Type*} {d : ℕ} (x u : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    EuclideanSpace ℝ (Fin d) := (x j + u j) - (x i + u i)

/-- Unfolding identity for `discreteDefState`. -/
theorem discreteDefState_def {ι : Type*} {d : ℕ} (x u : ι → EuclideanSpace ℝ (Fin d))
    (i j : ι) : discreteDefState x u i j = (x j + u j) - (x i + u i) := rfl

/-- Decomposition $\underline{\boldsymbol{Y}}_{(ij)} = \boldsymbol{\xi}_{(ij)} +
(\boldsymbol{u}_j - \boldsymbol{u}_i)$. -/
theorem discreteDefState_eq_bond_add {ι : Type*} {d : ℕ} (x u : ι → EuclideanSpace ℝ (Fin d))
    (i j : ι) : discreteDefState x u i j = discreteBond x i j + (u j - u i) := by
  simp only [discreteDefState, discreteBond]; abel

/-- Zero self-deformation state. -/
@[simp, grind =] theorem discreteDefState_self {ι : Type*} {d : ℕ}
    (x u : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : discreteDefState x u i i = 0 := sub_self _

/-- Antisymmetry $\underline{\boldsymbol{Y}}_{(ji)} = -\underline{\boldsymbol{Y}}_{(ij)}$. -/
theorem discreteDefState_swap {ι : Type*} {d : ℕ} (x u : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    discreteDefState x u j i = -discreteDefState x u i j := (neg_sub _ _).symm

/-- Zero displacement leaves `discreteDefState` equal to `discreteBond`. -/
@[simp, grind =] theorem discreteDefState_zero {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    discreteDefState x (fun _ ↦ 0) i j = discreteBond x i j := by
  simp [discreteDefState, discreteBond]

/-- Discrete fluid potential scalar state $\underline{\Phi}_{(ij)} = p_j - p_i$. -/
def discretePotState {ι : Type*} (p : ι → ℝ) (i j : ι) : ℝ := p j - p i

/-- Unfolding identity for `discretePotState`. -/
theorem discretePotState_def {ι : Type*} (p : ι → ℝ) (i j : ι) :
    discretePotState p i j = p j - p i := rfl

/-- Zero self-potential state. -/
@[simp, grind =]
theorem discretePotState_self {ι : Type*} (p : ι → ℝ) (i : ι) :
    discretePotState p i i = 0 := sub_self _

/-- Antisymmetry $\underline{\Phi}_{(ji)} = -\underline{\Phi}_{(ij)}$. -/
theorem discretePotState_swap {ι : Type*} (p : ι → ℝ) (i j : ι) :
    discretePotState p j i = -discretePotState p i j := (neg_sub (p j) (p i)).symm

/-- Constant pressure gives zero `discretePotState`. -/
@[simp]
theorem discretePotState_const {ι : Type*} (c : ℝ) (i j : ι) :
    discretePotState (fun _ : ι ↦ c) i j = 0 := sub_self c

/-- Discrete scalar horizon influence moment $\omega_{0,i} = \sum_{j \in \mathcal{H}_i}
\omega_{ij} V_j$. -/
def discreteInfluenceMoment {ι : Type*} (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) : ℝ := ∑ j ∈ H i, ω i j * V j

/-- Unfolding identity for `discreteInfluenceMoment`. -/
theorem discreteInfluenceMoment_def {ι : Type*} (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) : discreteInfluenceMoment H V ω i = ∑ j ∈ H i, ω i j * V j := rfl

/-- Strict positivity of `discreteInfluenceMoment` for a nonempty horizon with positive weighted
cell volumes. -/
theorem discreteInfluenceMoment_pos {ι : Type*} {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ}
    {i : ι} (hH : (H i).Nonempty) (hpos : ∀ j ∈ H i, 0 < ω i j * V j) :
    0 < discreteInfluenceMoment H V ω i := Finset.sum_pos hpos hH

/-- Discrete second-order shape tensor $\boldsymbol{K}_{(i)} = \sum_{j \in \mathcal{H}_i}
\omega_{ij} V_j \, \boldsymbol{\xi}_{(ij)} \otimes \boldsymbol{\xi}_{(ij)}$. -/
def discreteShapeTensor {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (discreteBond x i j) (discreteBond x i j)

/-- Unfolding identity for `discreteShapeTensor`. -/
theorem discreteShapeTensor_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    discreteShapeTensor x H V ω i =
      ∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (discreteBond x i j) (discreteBond x i j) := rfl

/-- Symmetry $\boldsymbol{K}_{(i)}^{\mathsf{T}} = \boldsymbol{K}_{(i)}$ of
`discreteShapeTensor`. -/
theorem discreteShapeTensor_isSymm {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    (discreteShapeTensor x H V ω i).IsSymm := by
  ext a b; rw [Matrix.transpose_apply, discreteShapeTensor_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of the inverse discrete shape tensor $\boldsymbol{K}_{(i)}^{-1}$. -/
theorem discreteShapeTensor_inv_isSymm {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    (discreteShapeTensor x H V ω i)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (discreteShapeTensor_isSymm x H V ω i).eq]

/-- Quadratic form identity $\boldsymbol{v}^{\mathsf{T}} \boldsymbol{K}_{(i)} \boldsymbol{v} =
\sum_{j \in \mathcal{H}_i} \omega_{ij} V_j (\boldsymbol{\xi}_{(ij)} \cdot \boldsymbol{v})^2$.
-/
theorem discreteShapeTensor_quadraticForm {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) (v : Fin d → ℝ) :
    dotProduct v ((discreteShapeTensor x H V ω i).mulVec v) =
      ∑ j ∈ H i, (ω i j * V j) * (dotProduct (discreteBond x i j).ofLp v) ^ 2 := by
  rw [discreteShapeTensor_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  have h1 : (∑ a : Fin d, ∑ b : Fin d, ∑ j ∈ H i,
      v a * (ω i j * V j * ((discreteBond x i j).ofLp a * (discreteBond x i j).ofLp b) * v b)) =
      ∑ a : Fin d, ∑ j ∈ H i, ∑ b : Fin d, v a * (ω i j * V j *
        ((discreteBond x i j).ofLp a * (discreteBond x i j).ofLp b) * v b) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  simp_rw [mul_assoc] at h1 ⊢; rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (∑ a : Fin d, (discreteBond x i j).ofLp a * v a) ^ 2 = ∑ a : Fin d, ∑ b : Fin d,
      (discreteBond x i j).ofLp a * v a * ((discreteBond x i j).ofLp b * v b) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum ..
  rw [hsq, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Positive semidefiniteness of `discreteShapeTensor` for nonnegative weighted cell volumes. -/
theorem discreteShapeTensor_posSemidef {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι)
    (hωV : ∀ j ∈ H i, 0 ≤ ω i j * V j) : (discreteShapeTensor x H V ω i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (discreteShapeTensor_isSymm x H V ω i)) fun v ↦ ?_
  rw [star_trivial, discreteShapeTensor_quadraticForm]
  exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hωV j hj) (sq_nonneg _)

/-! #### 3D Uniform Cubic Grid (6-Neighbor Star & 2-Hop Interior) -/

/-- Node coordinates on a $5 \times 5 \times 5$ uniform cubic grid in $\mathbb{R}^3$ with spacing
$\Delta x$. -/
def discreteCubicGridPos (Δx : ℝ) (p : Fin 3 → Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ ((p k : ℕ) : ℝ) * Δx

/-- Coordinate lookup for `discreteCubicGridPos`. -/
@[simp] theorem discreteCubicGridPos_apply (Δx : ℝ) (p : Fin 3 → Fin 5) (k : Fin 3) :
    discreteCubicGridPos Δx p k = ((p k : ℕ) : ℝ) * Δx := rfl

/-- Nearest-neighbor 6-point horizon on the cubic lattice `Fin 3 → Fin 5` (Manhattan distance $1$).
-/
def discreteCubicGridHorizon (p : Fin 3 → Fin 5) : Finset (Fin 3 → Fin 5) :=
  Finset.univ.filter fun q ↦ ∑ k : Fin 3, Int.natAbs ((q k : ℤ) - (p k : ℤ)) = 1

/-- Membership characterization for `discreteCubicGridHorizon`. -/
@[simp] theorem discreteCubicGridHorizon_mem_iff (p q : Fin 3 → Fin 5) :
    q ∈ discreteCubicGridHorizon p ↔ ∑ k : Fin 3, Int.natAbs ((q k : ℤ) - (p k : ℤ)) = 1 := by
  simp [discreteCubicGridHorizon]

/-- Symmetry of `discreteCubicGridHorizon`. -/
theorem discreteCubicGridHorizon_symm (p q : Fin 3 → Fin 5) :
    q ∈ discreteCubicGridHorizon p ↔ p ∈ discreteCubicGridHorizon q := by
  simp only [discreteCubicGridHorizon_mem_iff]
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [← Int.neg_sub, Int.natAbs_neg]]

/-- Irreflexivity of `discreteCubicGridHorizon`. -/
theorem discreteCubicGridHorizon_self_not_mem (p : Fin 3 → Fin 5) :
    p ∉ discreteCubicGridHorizon p := by simp [discreteCubicGridHorizon_mem_iff]

private lemma discreteCubicGridHorizon_parity {p q : Fin 3 → Fin 5}
    (hq : q ∈ discreteCubicGridHorizon p) :
    ((q 0 : ℕ) + (q 1 : ℕ) + (q 2 : ℕ)) % 2 ≠ ((p 0 : ℕ) + (p 1 : ℕ) + (p 2 : ℕ)) % 2 := by
  simp only [discreteCubicGridHorizon_mem_iff, Fin.sum_univ_three] at hq; omega

/-- Forward neighbor $p + e_k$ on `Fin 3 → Fin 5` (valid whenever $(p_k : \mathbb{N}) < 4$). -/
def discreteCubicStepPlus (p : Fin 3 → Fin 5) (k : Fin 3) : Fin 3 → Fin 5 :=
  fun j ↦ if j = k then ⟨((p k : ℕ) + 1) % 5, Nat.mod_lt _ (by omega)⟩ else p j

/-- Backward neighbor $p - e_k$ on `Fin 3 → Fin 5` (valid whenever $1 \le (p_k : \mathbb{N})$). -/
def discreteCubicStepMinus (p : Fin 3 → Fin 5) (k : Fin 3) : Fin 3 → Fin 5 :=
  fun j ↦ if j = k then ⟨((p k : ℕ) + 4) % 5, Nat.mod_lt _ (by omega)⟩ else p j

theorem discreteCubicStepPlus_apply (p : Fin 3 → Fin 5) (k j : Fin 3) :
    discreteCubicStepPlus p k j =
      if j = k then ⟨((p k : ℕ) + 1) % 5, Nat.mod_lt _ (by omega)⟩ else p j := rfl

theorem discreteCubicStepMinus_apply (p : Fin 3 → Fin 5) (k j : Fin 3) :
    discreteCubicStepMinus p k j =
      if j = k then ⟨((p k : ℕ) + 4) % 5, Nat.mod_lt _ (by omega)⟩ else p j := rfl

private lemma cubicStepMinus_eq {p q : Fin 3 → Fin 5} {k : Fin 3} (hk : 1 ≤ (p k : ℕ))
    (hm : (q k : ℕ) + 1 = (p k : ℕ)) (hoth : ∀ j : Fin 3, j ≠ k → q j = p j) :
    q = discreteCubicStepMinus p k := by
  ext j; by_cases hjk : j = k <;> [subst hjk; simp [discreteCubicStepMinus, hjk, hoth j hjk]]
  simp only [discreteCubicStepMinus, ite_true]; omega

private lemma cubicStepPlus_eq {p q : Fin 3 → Fin 5} {k : Fin 3} (hk : (p k : ℕ) ≤ 3)
    (hpv : (q k : ℕ) = (p k : ℕ) + 1) (hoth : ∀ j : Fin 3, j ≠ k → q j = p j) :
    q = discreteCubicStepPlus p k := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp only [discreteCubicStepPlus, ite_true]; omega
  · simp [discreteCubicStepPlus, hjk, hoth j hjk]

private lemma discreteCubicGridHorizon_eq_image {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) :
    discreteCubicGridHorizon p = (Finset.univ : Finset (Fin 3 × Bool)).image
      (fun s ↦ if s.2 then discreteCubicStepPlus p s.1 else discreteCubicStepMinus p s.1) := by
  ext q
  simp only [discreteCubicGridHorizon, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Prod.exists, Bool.exists_bool, Fin.sum_univ_three]
  constructor
  · intro hsum
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have ha : (q 0 : ℕ) = (p 0 : ℕ) ↔ q 0 = p 0 := Fin.ext_iff.symm
    have hb : (q 1 : ℕ) = (p 1 : ℕ) ↔ q 1 = p 1 := Fin.ext_iff.symm
    have hc : (q 2 : ℕ) = (p 2 : ℕ) ↔ q 2 = p 2 := Fin.ext_iff.symm
    have hd : (Int.natAbs ((q 0 : ℤ) - (p 0 : ℤ)) = 1 ∧ q 1 = p 1 ∧ q 2 = p 2) ∨
        (q 0 = p 0 ∧ Int.natAbs ((q 1 : ℤ) - (p 1 : ℤ)) = 1 ∧ q 2 = p 2) ∨
        (q 0 = p 0 ∧ q 1 = p 1 ∧ Int.natAbs ((q 2 : ℤ) - (p 2 : ℤ)) = 1) := by omega
    rcases hd with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩
    · refine ⟨0, ?_⟩; rcases (by omega : (q 0 : ℕ) + 1 = (p 0 : ℕ) ∨
        (q 0 : ℕ) = (p 0 : ℕ) + 1) with hm | hpv
      · left; simpa using (cubicStepMinus_eq h0.1 hm fun j hj ↦ by fin_cases j <;> simp_all).symm
      · right; simpa using (cubicStepPlus_eq h0.2 hpv fun j hj ↦ by fin_cases j <;> simp_all).symm
    · refine ⟨1, ?_⟩; rcases (by omega : (q 1 : ℕ) + 1 = (p 1 : ℕ) ∨
        (q 1 : ℕ) = (p 1 : ℕ) + 1) with hm | hpv
      · left; simpa using (cubicStepMinus_eq h1.1 hm fun j hj ↦ by fin_cases j <;> simp_all).symm
      · right; simpa using (cubicStepPlus_eq h1.2 hpv fun j hj ↦ by fin_cases j <;> simp_all).symm
    · refine ⟨2, ?_⟩; rcases (by omega : (q 2 : ℕ) + 1 = (p 2 : ℕ) ∨
        (q 2 : ℕ) = (p 2 : ℕ) + 1) with hm | hpv
      · left; simpa using (cubicStepMinus_eq h2.1 hm fun j hj ↦ by fin_cases j <;> simp_all).symm
      · right; simpa using (cubicStepPlus_eq h2.2 hpv fun j hj ↦ by fin_cases j <;> simp_all).symm
  · rintro ⟨k, hk | hk⟩ <;> subst hk <;> fin_cases k <;>
      simp [discreteCubicStepMinus, discreteCubicStepPlus] <;> have := hp 0 <;> have := hp 1 <;>
      have := hp 2 <;> omega

/-- Star summation formula on an interior node of the 3D cubic lattice. -/
theorem discreteCubicGrid_sum_star {M : Type*} [AddCommMonoid M] {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) (f : (Fin 3 → Fin 5) → M) :
    ∑ q ∈ discreteCubicGridHorizon p, f q =
      ∑ k : Fin 3, (f (discreteCubicStepPlus p k) + f (discreteCubicStepMinus p k)) := by
  let g : Fin 3 × Bool → Fin 3 → Fin 5 := fun s ↦
    if s.2 then discreteCubicStepPlus p s.1 else discreteCubicStepMinus p s.1
  have hinj : ∀ s₁ ∈ (Finset.univ : Finset (Fin 3 × Bool)),
      ∀ s₂ ∈ (Finset.univ : Finset (Fin 3 × Bool)), g s₁ = g s₂ → s₁ = s₂ := by
    rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ h
    have h1 := hp k₁; have h2 := hp k₂
    have hk : ∀ j : Fin 3, (g (k₁, b₁) j : ℕ) = (g (k₂, b₂) j : ℕ) := fun j ↦ by rw [h]
    rcases eq_or_ne k₁ k₂ with rfl | hne
    · have h0 := hk k₁
      cases b₁ <;> cases b₂ <;> simp [g, discreteCubicStepPlus, discreteCubicStepMinus] at h0 ⊢ <;>
        omega
    · have h0 := hk k₁
      cases b₁ <;> cases b₂ <;>
        simp [g, discreteCubicStepPlus, discreteCubicStepMinus, hne] at h0 <;> omega
  rw [discreteCubicGridHorizon_eq_image hp, Finset.sum_image hinj, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [g, add_comm]

/-- Bond vector to forward neighbor $p + e_k$ on an interior cubic-lattice node. -/
theorem discreteBond_cubicStepPlus {Δx : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) (k : Fin 3) :
    discreteBond (discreteCubicGridPos Δx) p (discreteCubicStepPlus p k) =
      EuclideanSpace.single k Δx := by
  have hk := hp k; ext j; rcases eq_or_ne j k with rfl | hne
  · simp only [discreteBond, PiLp.sub_apply, discreteCubicGridPos, discreteCubicStepPlus,
      ite_true, PiLp.single_eq_same]
    have hmod : ((p j : ℕ) + 1) % 5 = (p j : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod, Nat.cast_add, Nat.cast_one]; ring
  · simp [discreteBond, discreteCubicGridPos, discreteCubicStepPlus, hne, PiLp.single_eq_of_ne]

/-- Bond vector to backward neighbor $p - e_k$ on an interior cubic-lattice node. -/
theorem discreteBond_cubicStepMinus {Δx : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) (k : Fin 3) :
    discreteBond (discreteCubicGridPos Δx) p (discreteCubicStepMinus p k) =
      -EuclideanSpace.single k Δx := by
  have hk := hp k; ext j; rcases eq_or_ne j k with rfl | hne
  · simp only [discreteBond, PiLp.sub_apply, discreteCubicGridPos, discreteCubicStepMinus,
      ite_true, PiLp.neg_apply, PiLp.single_eq_same]
    have hmod : ((p j : ℕ) + 4) % 5 = (p j : ℕ) - 1 := by omega
    rw [hmod, Nat.cast_sub hk.1, Nat.cast_one]; ring
  · simp [discreteBond, discreteCubicGridPos, discreteCubicStepMinus, hne, PiLp.single_eq_of_ne]

/-- Explicit scalar moment $\omega_{0,p} = 6 \omega_c V_0$ on an interior 6-neighbor star of the 3D
cubic lattice. -/
theorem discreteInfluenceMoment_cubicGrid {V₀ ωc : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) :
    discreteInfluenceMoment discreteCubicGridHorizon (fun _ ↦ V₀) (fun _ _ ↦ ωc) p =
      6 * ωc * V₀ := by
  rw [discreteInfluenceMoment_def, discreteCubicGrid_sum_star hp]
  simp only [Fin.sum_univ_three]; ring

/-- Explicit diagonal shape tensor $\boldsymbol{K}_{(p)} = (2 \omega_c V_0 \Delta x^2)
\boldsymbol{1}$ on an interior 6-neighbor star of the 3D cubic lattice. -/
theorem discreteShapeTensor_cubicGrid {Δx V₀ ωc : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3) :
    discreteShapeTensor (discreteCubicGridPos Δx) discreteCubicGridHorizon
        (fun _ ↦ V₀) (fun _ _ ↦ ωc) p =
      (2 * ωc * V₀ * Δx ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [discreteShapeTensor_def, discreteCubicGrid_sum_star hp]; ext a b
  simp only [discreteBond_cubicStepPlus hp, discreteBond_cubicStepMinus hp,
    Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, WithLp.ofLp_neg, PiLp.ofLp_single, Pi.single_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Positive definiteness of `discreteShapeTensor` on an interior 6-neighbor cubic star for
$\omega_c > 0$, $V_0 > 0$, and $\Delta x \ne 0$. -/
theorem discreteShapeTensor_posDef_cubicGrid {Δx V₀ ωc : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3)
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc) :
    (discreteShapeTensor (discreteCubicGridPos Δx) discreteCubicGridHorizon
      (fun _ ↦ V₀) (fun _ _ ↦ ωc) p).PosDef := by
  rw [discreteShapeTensor_cubicGrid hp]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _)) fun v hv ↦ ?_
  have hv2 : 0 < dotProduct v v := by
    rw [dotProduct]; refine Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k)) ?_
    by_contra h0; push Not at h0; apply hv; ext k
    exact mul_self_eq_zero.mp (le_antisymm (h0 k (Finset.mem_univ k)) (mul_self_nonneg (v k)))
  have hscale : 0 < 2 * ωc * V₀ * Δx ^ 2 := by positivity
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hscale hv2

/-- Invertibility (`IsUnit det`) of `discreteShapeTensor` on an interior 6-neighbor cubic star for
$\omega_c > 0$, $V_0 > 0$, and $\Delta x \ne 0$. -/
theorem discreteShapeTensor_isUnit_det_cubicGrid {Δx V₀ ωc : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3)
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc) :
    IsUnit (discreteShapeTensor (discreteCubicGridPos Δx) discreteCubicGridHorizon
      (fun _ ↦ V₀) (fun _ _ ↦ ωc) p).det :=
  isUnit_iff_ne_zero.mpr (discreteShapeTensor_posDef_cubicGrid hp hΔx hV₀ hωc).det_pos.ne'

/-- Explicit inverse shape tensor $\boldsymbol{K}_{(p)}^{-1} = \frac{1}{2 \omega_c V_0 \Delta x^2}
\boldsymbol{1}$ on an interior 6-neighbor cubic star. -/
theorem discreteShapeTensor_inv_cubicGrid {Δx V₀ ωc : ℝ} {p : Fin 3 → Fin 5}
    (hp : ∀ k : Fin 3, 1 ≤ (p k : ℕ) ∧ (p k : ℕ) ≤ 3)
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc) :
    (discreteShapeTensor (discreteCubicGridPos Δx) discreteCubicGridHorizon
        (fun _ ↦ V₀) (fun _ _ ↦ ωc) p)⁻¹ =
      (1 / (2 * ωc * V₀ * Δx ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hs : (2 * ωc * V₀ * Δx ^ 2) ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [discreteShapeTensor_cubicGrid hp, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_one_div_cancel hs, one_smul]

/-! #### Discrete Nonlocal Gradients, Nonuniform States & Checkerboard Zero-Energy Modes -/

/-- Discrete nonlocal deformation gradient $\widetilde{\boldsymbol{F}}_{(i)} = \left(\sum_{j \in
\mathcal{H}_i} \omega_{ij} V_j \, \underline{\boldsymbol{Y}}_{(ij)} \otimes
\boldsymbol{\xi}_{(ij)}\right) \boldsymbol{K}_{(i)}^{-1}$. -/
def discreteNonlocalDefGrad {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (discreteDefState x u i j) (discreteBond x i j)) *
    (discreteShapeTensor x H V ω i)⁻¹

/-- Unfolding identity for `discreteNonlocalDefGrad`. -/
theorem discreteNonlocalDefGrad_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) :
    discreteNonlocalDefGrad x H V ω u i =
      (∑ j ∈ H i, (ω i j * V j) •
        Matrix.vecMulVec (discreteDefState x u i j) (discreteBond x i j)) *
        (discreteShapeTensor x H V ω i)⁻¹ := rfl

/-- Zero displacement gives $\widetilde{\boldsymbol{F}}_{(i)} = \boldsymbol{1}$ whenever
$\boldsymbol{K}_{(i)}$ is invertible. -/
theorem discreteNonlocalDefGrad_zero {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det) :
    discreteNonlocalDefGrad x H V ω (fun _ ↦ 0) i = 1 := by
  rw [discreteNonlocalDefGrad_def]; simp only [discreteDefState_zero]
  exact Matrix.mul_nonsing_inv _ hK

/-- Exactness of `discreteNonlocalDefGrad` on affine nodal displacements $\boldsymbol{u}_j =
\boldsymbol{u}_0 + (\boldsymbol{F}_0 - \boldsymbol{1}) \boldsymbol{x}_j$ when
$\boldsymbol{K}_{(i)}$ is invertible: $\widetilde{\boldsymbol{F}}_{(i)} = \boldsymbol{F}_0$. -/
theorem discreteNonlocalDefGrad_affine {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det)
    (u₀ : EuclideanSpace ℝ (Fin d)) (F₀ : Matrix (Fin d) (Fin d) ℝ) :
    discreteNonlocalDefGrad x H V ω
        (fun j ↦ u₀ + WithLp.toLp 2 ((F₀ - 1).mulVec (x j).ofLp)) i = F₀ := by
  have hY : ∀ j : ι, discreteDefState x
      (fun k ↦ u₀ + WithLp.toLp 2 ((F₀ - 1).mulVec (x k).ofLp)) i j =
      WithLp.toLp 2 (F₀.mulVec (discreteBond x i j).ofLp) := fun j ↦ by
    ext a
    simp only [discreteDefState, discreteBond, PiLp.sub_apply, PiLp.add_apply,
      WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; ring
  rw [discreteNonlocalDefGrad_def]
  have hsum : (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (discreteDefState x
      (fun k ↦ u₀ + WithLp.toLp 2 ((F₀ - 1).mulVec (x k).ofLp)) i j) (discreteBond x i j)) =
      F₀ * discreteShapeTensor x H V ω i := by
    rw [discreteShapeTensor_def, Matrix.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hY j, Matrix.mul_smul]; congr 1; ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hsum, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]

/-- Discrete nonuniform solid deformation state $\underline{\boldsymbol{\mathcal{R}}}^s_{(ij)}
= \underline{\boldsymbol{Y}}_{(ij)} - \widetilde{\boldsymbol{F}}_{(i)} \boldsymbol{\xi}_{(ij)}$.
-/
def discreteNonuniformDef {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d))
    (i j : ι) : EuclideanSpace ℝ (Fin d) :=
  discreteDefState x u i j -
    WithLp.toLp 2 ((discreteNonlocalDefGrad x H V ω u i).mulVec (discreteBond x i j).ofLp)

/-- Unfolding identity for `discreteNonuniformDef`. -/
theorem discreteNonuniformDef_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (u : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    discreteNonuniformDef x H V ω u i j = discreteDefState x u i j -
      WithLp.toLp 2 ((discreteNonlocalDefGrad x H V ω u i).mulVec (discreteBond x i j).ofLp) := rfl

/-- Affine nodal displacements have zero `discreteNonuniformDef` when $\boldsymbol{K}_{(i)}$ is
invertible. -/
theorem discreteNonuniformDef_affine {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det)
    (u₀ : EuclideanSpace ℝ (Fin d)) (F₀ : Matrix (Fin d) (Fin d) ℝ) (j : ι) :
    discreteNonuniformDef x H V ω
        (fun k ↦ u₀ + WithLp.toLp 2 ((F₀ - 1).mulVec (x k).ofLp)) i j = 0 := by
  rw [discreteNonuniformDef_def, discreteNonlocalDefGrad_affine hK]; ext a
  simp only [discreteDefState, discreteBond, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sub,
    Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, PiLp.zero_apply]; ring

/-- Discrete solid zero-energy mode annihilation: the first moment of
`discreteNonuniformDef` multiplied by $\boldsymbol{K}_{(i)}^{-1}$ vanishes identically. -/
theorem discreteNonuniformDef_annihilation {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det) (u : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ H i, (ω i j * V j) •
        Matrix.vecMulVec (discreteNonuniformDef x H V ω u i j) (discreteBond x i j)) *
      (discreteShapeTensor x H V ω i)⁻¹ = 0 := by
  let F := discreteNonlocalDefGrad x H V ω u i
  have hsum : (∑ j ∈ H i, (ω i j * V j) •
      Matrix.vecMulVec (discreteNonuniformDef x H V ω u i j) (discreteBond x i j)) =
      (∑ j ∈ H i, (ω i j * V j) •
        Matrix.vecMulVec (discreteDefState x u i j) (discreteBond x i j)) -
        F * discreteShapeTensor x H V ω i := by
    rw [discreteShapeTensor_def, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← smul_sub]; congr 1; ext a b
    simp only [discreteNonuniformDef_def, PiLp.sub_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, sub_mul]
    congr 1; dsimp only [F]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hsum, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
  exact sub_self _

/-- Discrete nonlocal fluid pressure gradient $\widetilde{\boldsymbol{\nabla}\Phi}_{(i)} =
\boldsymbol{K}_{(i)}^{-1} \sum_{j \in \mathcal{H}_i} \omega_{ij} \underline{\Phi}_{(ij)} V_j \,
\boldsymbol{\xi}_{(ij)}$. -/
def discreteNonlocalPressGrad {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((discreteShapeTensor x H V ω i)⁻¹.mulVec
    (∑ j ∈ H i, (ω i j * discretePotState p i j * V j) • discreteBond x i j).ofLp)

/-- Unfolding identity for `discreteNonlocalPressGrad`. -/
theorem discreteNonlocalPressGrad_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    discreteNonlocalPressGrad x H V ω p i = WithLp.toLp 2 ((discreteShapeTensor x H V ω i)⁻¹.mulVec
      (∑ j ∈ H i, (ω i j * discretePotState p i j * V j) • discreteBond x i j).ofLp) := rfl

/-- Constant pressure gives zero `discreteNonlocalPressGrad`. -/
@[simp] theorem discreteNonlocalPressGrad_const {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (c : ℝ) (i : ι) : discreteNonlocalPressGrad x H V ω (fun _ ↦ c) i = 0 := by
  simp [discreteNonlocalPressGrad]

/-- Exactness of `discreteNonlocalPressGrad` on affine nodal pressure fields $p_j = p_0 +
\langle \boldsymbol{g}_0, \boldsymbol{x}_j \rangle$ when $\boldsymbol{K}_{(i)}$ is invertible. -/
theorem discreteNonlocalPressGrad_affine {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det)
    (p₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalPressGrad x H V ω (fun j ↦ p₀ + inner ℝ g₀ (x j)) i = g₀ := by
  have hsum : (∑ j ∈ H i, (ω i j * discretePotState (fun k ↦ p₀ + inner ℝ g₀ (x k)) i j * V j) •
      discreteBond x i j).ofLp = (discreteShapeTensor x H V ω i).mulVec g₀.ofLp := by
    ext a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, discreteShapeTensor_def, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : discretePotState (fun k ↦ p₀ + inner ℝ g₀ (x k)) i j =
        inner ℝ g₀ (discreteBond x i j) := by
      rw [discretePotState_def, discreteBond_def, inner_sub_right]; ring
    rw [hp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [discreteNonlocalPressGrad_def, hsum, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]

/-- Discrete nonuniform fluid potential scalar state $\underline{\mathcal{R}}^w_{(ij)} =
\underline{\Phi}_{(ij)} - \langle \widetilde{\boldsymbol{\nabla}\Phi}_{(i)},
\boldsymbol{\xi}_{(ij)} \rangle$. -/
def discreteNonuniformPot {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) : ℝ :=
  discretePotState p i j - inner ℝ (discreteNonlocalPressGrad x H V ω p i) (discreteBond x i j)

/-- Unfolding identity for `discreteNonuniformPot`. -/
theorem discreteNonuniformPot_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (p : ι → ℝ) (i j : ι) :
    discreteNonuniformPot x H V ω p i j = discretePotState p i j -
      inner ℝ (discreteNonlocalPressGrad x H V ω p i) (discreteBond x i j) := rfl

/-- Constant pressure gives zero `discreteNonuniformPot`. -/
@[simp] theorem discreteNonuniformPot_const {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (c : ℝ) (i j : ι) :
    discreteNonuniformPot x H V ω (fun _ ↦ c) i j = 0 := by simp [discreteNonuniformPot]

/-- Affine pressure fields have zero `discreteNonuniformPot` when $\boldsymbol{K}_{(i)}$ is
invertible. -/
theorem discreteNonuniformPot_affine {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det) (p₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin d))
    (j : ι) : discreteNonuniformPot x H V ω (fun k ↦ p₀ + inner ℝ g₀ (x k)) i j = 0 := by
  rw [discreteNonuniformPot_def, discreteNonlocalPressGrad_affine hK, discretePotState_def,
    discreteBond_def, inner_sub_right]; ring

/-- Discrete fluid zero-energy mode annihilation: the moment of `discreteNonuniformPot` multiplied
by $\boldsymbol{K}_{(i)}^{-1}$ vanishes identically. -/
theorem discreteNonuniformPot_annihilation {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det) (p : ι → ℝ) :
    WithLp.toLp 2 ((discreteShapeTensor x H V ω i)⁻¹.mulVec
      (∑ j ∈ H i, (ω i j * discreteNonuniformPot x H V ω p i j * V j) •
        discreteBond x i j).ofLp) = 0 := by
  let g := discreteNonlocalPressGrad x H V ω p i
  have hsum : (∑ j ∈ H i, (ω i j * discreteNonuniformPot x H V ω p i j * V j) •
      discreteBond x i j).ofLp =
      (∑ j ∈ H i, (ω i j * discretePotState p i j * V j) • discreteBond x i j).ofLp -
        (discreteShapeTensor x H V ω i).mulVec g.ofLp := by
    ext a
    simp only [discreteNonuniformPot_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.mulVec, dotProduct, discreteShapeTensor_def,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    simp_rw [mul_sub, sub_mul]; rw [Finset.sum_sub_distrib, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]
  ext a; change (discreteNonlocalPressGrad x H V ω p i) a - g a = 0; exact sub_self _

/-- Concrete 3D uniform cubic-lattice checkerboard zero-energy mode theorem: on an interior node
$c = (2, 2, 2)$ of `Fin 3 → Fin 5`, an alternating checkerboard pressure field gives
$\widetilde{\boldsymbol{\nabla}\Phi}_{(c)} = \boldsymbol{0}$ while
$\underline{\mathcal{R}}^w_{(cj)} = -2 \ne 0$ on every neighbor bond, and an alternating
displacement field gives $\widetilde{\boldsymbol{F}}_{(c)} = \boldsymbol{1}$ (matching zero
displacement) while $\underline{\boldsymbol{\mathcal{R}}}^s_{(cj)} \ne \boldsymbol{0}$. -/
theorem discreteCheckerboard_zeroEnergyMode_fin_three {Δx V₀ ωc : ℝ}
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    let x := discreteCubicGridPos Δx
    let H := discreteCubicGridHorizon
    let V : (Fin 3 → Fin 5) → ℝ := fun _ ↦ V₀
    let ω : (Fin 3 → Fin 5) → (Fin 3 → Fin 5) → ℝ := fun _ _ ↦ ωc
    let c : Fin 3 → Fin 5 := fun _ ↦ 2
    let p_chk : (Fin 3 → Fin 5) → ℝ :=
      fun q ↦ (-1 : ℝ) ^ ((q 0 : ℕ) + (q 1 : ℕ) + (q 2 : ℕ))
    let u_chk : (Fin 3 → Fin 5) → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ ((-1 : ℝ) ^ ((q 0 : ℕ) + (q 1 : ℕ) + (q 2 : ℕ))) • w
    discreteNonlocalPressGrad x H V ω p_chk c = 0 ∧
      (∀ j ∈ H c, discreteNonuniformPot x H V ω p_chk c j = -2) ∧
      discreteNonlocalDefGrad x H V ω u_chk c = 1 ∧
      (∀ j ∈ H c, discreteNonuniformDef x H V ω u_chk c j = (-2 : ℝ) • w ∧
        discreteNonuniformDef x H V ω u_chk c j ≠ 0) := by
  intro x H V ω c p_chk u_chk
  have hc : ∀ k : Fin 3, 1 ≤ (c k : ℕ) ∧ (c k : ℕ) ≤ 3 := fun _ ↦ by
    change 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3; omega
  have hK : IsUnit (discreteShapeTensor x H V ω c).det :=
    discreteShapeTensor_isUnit_det_cubicGrid hc hΔx hV₀ hωc
  have hpc : p_chk c = 1 := by simp [p_chk, c]; norm_num
  have hpj : ∀ j ∈ H c, p_chk j = -1 := fun j hj ↦ by
    have hpar := discreteCubicGridHorizon_parity hj
    have hc_par : ((c 0 : ℕ) + (c 1 : ℕ) + (c 2 : ℕ)) % 2 = 0 := by simp [c]
    rw [hc_par] at hpar
    have hpow : (j 0 : ℕ) + (j 1 : ℕ) + (j 2 : ℕ) =
        2 * (((j 0 : ℕ) + (j 1 : ℕ) + (j 2 : ℕ)) / 2) + 1 := by omega
    dsimp only [p_chk]; rw [hpow, pow_add, pow_mul]; norm_num
  have hpot : ∀ j ∈ H c, discretePotState p_chk c j = -2 := fun j hj ↦ by
    rw [discretePotState_def, hpj j hj, hpc]; ring
  have hbond_sum : ∑ j ∈ H c, discreteBond x c j = 0 := by
    dsimp only [x, H]; rw [discreteCubicGrid_sum_star hc]
    simp only [discreteBond_cubicStepPlus hc, discreteBond_cubicStepMinus hc, add_neg_cancel,
      Finset.sum_const_zero]
  have hgrad : discreteNonlocalPressGrad x H V ω p_chk c = 0 := by
    rw [discreteNonlocalPressGrad_def]
    have hsum : (∑ j ∈ H c, (ω c j * discretePotState p_chk c j * V j) • discreteBond x c j) =
        0 := by
      have hcongr : (∑ j ∈ H c, (ω c j * discretePotState p_chk c j * V j) •
          discreteBond x c j) = ∑ j ∈ H c, (ωc * (-2) * V₀) • discreteBond x c j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hpot j hj]
      rw [hcongr, ← Finset.smul_sum, hbond_sum, smul_zero]
    rw [hsum, WithLp.ofLp_zero, Matrix.mulVec_zero]; rfl
  have hdu : ∀ j ∈ H c, u_chk j - u_chk c = (-2 : ℝ) • w := fun j hj ↦ by
    dsimp only [u_chk]
    have h1 : (-1 : ℝ) ^ ((j 0 : ℕ) + (j 1 : ℕ) + (j 2 : ℕ)) = p_chk j := rfl
    have h2 : (-1 : ℝ) ^ ((c 0 : ℕ) + (c 1 : ℕ) + (c 2 : ℕ)) = p_chk c := rfl
    rw [h1, h2, hpj j hj, hpc, ← sub_smul]; norm_num
  have hF : discreteNonlocalDefGrad x H V ω u_chk c = 1 := by
    rw [discreteNonlocalDefGrad_def]
    have hsum : (∑ j ∈ H c, (ω c j * V j) •
        Matrix.vecMulVec (discreteDefState x u_chk c j) (discreteBond x c j)) =
        discreteShapeTensor x H V ω c := by
      rw [discreteShapeTensor_def, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hsub : (∑ j ∈ H c, ((ω c j * V j) •
          Matrix.vecMulVec (discreteDefState x u_chk c j) (discreteBond x c j) -
          (ω c j * V j) • Matrix.vecMulVec (discreteBond x c j) (discreteBond x c j))) =
          ∑ j ∈ H c, (ωc * V₀) • Matrix.vecMulVec ((-2 : ℝ) • w) (discreteBond x c j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← smul_sub]; congr 1; ext a b
        simp only [discreteDefState_eq_bond_add, hdu j hj, Matrix.sub_apply, Matrix.vecMulVec_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsub]; ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        PiLp.smul_apply, Matrix.zero_apply]
      have hfactor : (∑ j ∈ H c, ωc * V₀ * (-2 * w a * discreteBond x c j b)) =
          (ωc * V₀ * (-2 * w a)) * ∑ j ∈ H c, discreteBond x c j b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hb0 : (∑ j ∈ H c, discreteBond x c j b) = 0 := by
        simpa [Finset.sum_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v b) hbond_sum
      rw [hfactor, hb0, mul_zero]
    rw [hsum, Matrix.mul_nonsing_inv _ hK]
  refine ⟨hgrad, fun j hj ↦ ?_, hF, fun j hj ↦ ?_⟩
  · rw [discreteNonuniformPot_def, hpot j hj, hgrad, inner_zero_left, sub_zero]
  · have hR : discreteNonuniformDef x H V ω u_chk c j = (-2 : ℝ) • w := by
      rw [discreteNonuniformDef_def, hF, discreteDefState_eq_bond_add, hdu j hj]; ext a
      simp only [Matrix.one_mulVec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact ⟨hR, by rw [hR]; exact smul_ne_zero (by norm_num) hw⟩

/-! #### Discrete Balance Operators, Global Conservation & Assembly -/

/-- Pairwise unstabilized correspondence total force vector state $\underline{\boldsymbol{T}}_{(ij)}
= \omega_{ij} J_i (\overline{\boldsymbol{\sigma}}_{(i)} - p_i \boldsymbol{1})
\widetilde{\boldsymbol{F}}_{(i)}^{-\mathsf{T}} \boldsymbol{K}_{(i)}^{-1} \boldsymbol{\xi}_{(ij)}$.
-/
def discreteTotalForceBond {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (p : ι → ℝ) (i j : ι) :
    EuclideanSpace ℝ (Fin d) :=
  ω i j • WithLp.toLp 2
    (((Ftilde i).det • (totalCauchyStress (σBar i) (p i) * (Ftilde i)⁻¹ᵀ *
      (discreteShapeTensor x H V ω i)⁻¹)).mulVec (discreteBond x i j).ofLp)

/-- Unfolding identity for `discreteTotalForceBond`. -/
theorem discreteTotalForceBond_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (p : ι → ℝ) (i j : ι) :
    discreteTotalForceBond x H V ω σBar Ftilde p i j =
      ω i j • WithLp.toLp 2
        (((Ftilde i).det • (totalCauchyStress (σBar i) (p i) * (Ftilde i)⁻¹ᵀ *
          (discreteShapeTensor x H V ω i)⁻¹)).mulVec (discreteBond x i j).ofLp) := rfl

/-- Discrete unstabilized internal force density $\vec{\mathcal{T}}_i = \sum_{j \in \mathcal{H}_i}
(\underline{\boldsymbol{T}}_{(ij)} - \underline{\boldsymbol{T}}_{(ji)}) V_j$. -/
def discreteForceUnstab {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (p : ι → ℝ) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ H i, V j • (discreteTotalForceBond x H V ω σBar Ftilde p i j -
    discreteTotalForceBond x H V ω σBar Ftilde p j i)

/-- Unfolding identity for `discreteForceUnstab`. -/
theorem discreteForceUnstab_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (p : ι → ℝ) (i : ι) :
    discreteForceUnstab x H V ω σBar Ftilde p i =
      ∑ j ∈ H i, V j • (discreteTotalForceBond x H V ω σBar Ftilde p i j -
        discreteTotalForceBond x H V ω σBar Ftilde p j i) := rfl

/-- Discrete stabilized force density $\vec{\mathcal{T}}^s_i = \sum_{j \in \mathcal{H}_i}
\frac{G C}{\omega_0} \left(\omega_{ij} \underline{\boldsymbol{\mathcal{R}}}^s_{(ij)} -
\omega_{ji} \underline{\boldsymbol{\mathcal{R}}}^s_{(ji)}\right) V_j$. -/
def discreteForceStab {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ H i, ((G * C / ω₀) * V j) •
    (ω i j • discreteNonuniformDef x H V ω u i j -
      ω j i • discreteNonuniformDef x H V ω u j i)

/-- Unfolding identity for `discreteForceStab`. -/
theorem discreteForceStab_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    discreteForceStab x H V ω G C ω₀ u i =
      ∑ j ∈ H i, ((G * C / ω₀) * V j) •
        (ω i j • discreteNonuniformDef x H V ω u i j -
          ω j i • discreteNonuniformDef x H V ω u j i) := rfl

/-- Unit-weight reduction of `discreteForceStab` matching the $\omega$-omitted discrete formula
when $\omega_{ij} = \omega_{ji} = 1$ on $\mathcal{H}_i$. -/
theorem discreteForceStab_eq_of_unit_weight {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hω : ∀ j ∈ H i, ω i j = 1 ∧ ω j i = 1) :
    discreteForceStab x H V ω G C ω₀ u i =
      ∑ j ∈ H i, ((G * C / ω₀) * V j) •
        (discreteNonuniformDef x H V ω u i j - discreteNonuniformDef x H V ω u j i) := by
  rw [discreteForceStab_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(hω j hj).1, (hω j hj).2, one_smul, one_smul]

/-- Discrete solid volumetric strain rate $\dot{\mathcal{V}}_i = \sum_{j \in \mathcal{H}_i}
\omega_{ij} (\dot{\boldsymbol{u}}_j - \dot{\boldsymbol{u}}_i) \cdot
(\boldsymbol{K}_{(i)}^{-1} \boldsymbol{\xi}_{(ij)}) V_j$. -/
def discreteVolRate {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (udot : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  ∑ j ∈ H i, ω i j *
    dotProduct (udot j - udot i).ofLp
      ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp) * V j

/-- Unfolding identity for `discreteVolRate`. -/
theorem discreteVolRate_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (udot : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    discreteVolRate x H V ω udot i =
      ∑ j ∈ H i, ω i j *
        dotProduct (udot j - udot i).ofLp
          ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp) * V j := rfl

/-- Exactness of `discreteVolRate` on affine velocity fields $\dot{\boldsymbol{u}}_j =
\boldsymbol{v}_0 + \boldsymbol{L} \boldsymbol{x}_j$ when $\boldsymbol{K}_{(i)}$ is invertible:
$\dot{\mathcal{V}}_i = \mathrm{tr}(\boldsymbol{L})$. -/
theorem discreteVolRate_linear_eq_trace {ι : Type*} {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {H : ι → Finset ι} {V : ι → ℝ} {ω : ι → ι → ℝ} {i : ι}
    (hK : IsUnit (discreteShapeTensor x H V ω i).det)
    (v₀ : EuclideanSpace ℝ (Fin d)) (L : Matrix (Fin d) (Fin d) ℝ) :
    discreteVolRate x H V ω (fun j ↦ v₀ + WithLp.toLp 2 (L.mulVec (x j).ofLp)) i =
      L.trace := by
  let Kinv := (discreteShapeTensor x H V ω i)⁻¹
  have hdu : ∀ j : ι, (v₀ + WithLp.toLp 2 (L.mulVec (x j).ofLp)) -
      (v₀ + WithLp.toLp 2 (L.mulVec (x i).ofLp)) =
      WithLp.toLp 2 (L.mulVec (discreteBond x i j).ofLp) := fun j ↦ by
    ext a
    simp only [discreteBond, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sub, Matrix.mulVec_sub,
      Pi.sub_apply]; ring
  rw [discreteVolRate_def]
  have hsum :
      (∑ j ∈ H i, ω i j * dotProduct (WithLp.toLp 2 (L.mulVec (discreteBond x i j).ofLp)).ofLp
        (Kinv.mulVec (discreteBond x i j).ofLp) * V j) =
      ∑ a : Fin d, ∑ b : Fin d, L a b * (discreteShapeTensor x H V ω i * Kinv) b a := by
    simp only [dotProduct, Matrix.mulVec]
    calc
      ∑ j ∈ H i, (ω i j * ∑ a : Fin d, ((∑ b : Fin d, L a b * (discreteBond x i j).ofLp b) *
          ∑ c : Fin d, Kinv a c * (discreteBond x i j).ofLp c)) * V j
        = ∑ a : Fin d, ∑ j ∈ H i, ω i j * ((∑ b : Fin d, L a b * (discreteBond x i j).ofLp b) *
            ∑ c : Fin d, Kinv a c * (discreteBond x i j).ofLp c) * V j := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ j ∈ H i, ∑ c : Fin d,
            L a b * Kinv c a * (ω i j * V j *
              ((discreteBond x i j).ofLp b * (discreteBond x i j).ofLp c)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; calc
            ∑ j ∈ H i, ω i j * ((∑ b : Fin d, L a b * (discreteBond x i j).ofLp b) *
                ∑ c : Fin d, Kinv a c * (discreteBond x i j).ofLp c) * V j
              = ∑ j ∈ H i, ∑ b : Fin d, ω i j * ((L a b * (discreteBond x i j).ofLp b) *
                  ∑ c : Fin d, Kinv a c * (discreteBond x i j).ofLp c) * V j :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            _ = ∑ b : Fin d, ∑ j ∈ H i, ∑ c : Fin d, L a b * Kinv c a * (ω i j * V j *
                  ((discreteBond x i j).ofLp b * (discreteBond x i j).ofLp c)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hsym : Kinv a c = Kinv c a :=
                  congrFun (congrFun (discreteShapeTensor_inv_isSymm x H V ω i).eq c) a
                rw [hsym]; ring
      _ = ∑ a : Fin d, ∑ b : Fin d, L a b * (discreteShapeTensor x H V ω i * Kinv) b a := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Matrix.mul_apply, discreteShapeTensor_def, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrew : (∑ j ∈ H i, ω i j * dotProduct ((v₀ + WithLp.toLp 2 (L.mulVec (x j).ofLp)) -
      (v₀ + WithLp.toLp 2 (L.mulVec (x i).ofLp))).ofLp
      (Kinv.mulVec (discreteBond x i j).ofLp) * V j) =
      ∑ j ∈ H i, ω i j * dotProduct (WithLp.toLp 2 (L.mulVec (discreteBond x i j).ofLp)).ofLp
        (Kinv.mulVec (discreteBond x i j).ofLp) * V j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hdu j]
  rw [hrew, hsum, Matrix.mul_nonsing_inv _ hK]
  simp [Matrix.one_apply, Matrix.trace, Matrix.diag_apply]

/-- Discrete nonlocal Darcy flux $\boldsymbol{q}_{w,i} = -k_w
\widetilde{\boldsymbol{\nabla}\Phi}_{(i)}$. -/
def discreteDarcyFlux {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (kw : ℝ) (p : ι → ℝ) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  -kw • discreteNonlocalPressGrad x H V ω p i

/-- Unfolding identity for `discreteDarcyFlux`. -/
theorem discreteDarcyFlux_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (kw : ℝ) (p : ι → ℝ) (i : ι) :
    discreteDarcyFlux x H V ω kw p i = -kw • discreteNonlocalPressGrad x H V ω p i := rfl

/-- Discrete unstabilized fluid flow density $\mathcal{Q}_i = \sum_{j \in \mathcal{H}_i}
\left[\omega_{ij} (\boldsymbol{q}_{w,i} - k_w \ddot{\boldsymbol{u}}_i) \cdot
(\boldsymbol{K}_{(i)}^{-1} \boldsymbol{\xi}_{(ij)}) - \omega_{ji} (\boldsymbol{q}_{w,j} -
k_w \ddot{\boldsymbol{u}}_j) \cdot (\boldsymbol{K}_{(j)}^{-1} \boldsymbol{\xi}_{(ji)})\right]
V_j$. -/
def discreteFlowUnstab {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (kw : ℝ)
    (uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ H i,
    (ω i j * dotProduct (discreteDarcyFlux x H V ω kw p i - kw • uddot i).ofLp
        ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp) -
      ω j i * dotProduct (discreteDarcyFlux x H V ω kw p j - kw • uddot j).ofLp
        ((discreteShapeTensor x H V ω j)⁻¹.mulVec (discreteBond x j i).ofLp)) * V j

/-- Unfolding identity for `discreteFlowUnstab`. -/
theorem discreteFlowUnstab_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (kw : ℝ)
    (uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) :
    discreteFlowUnstab x H V ω kw uddot p i =
      ∑ j ∈ H i,
        (ω i j * dotProduct (discreteDarcyFlux x H V ω kw p i - kw • uddot i).ofLp
            ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp) -
          ω j i * dotProduct (discreteDarcyFlux x H V ω kw p j - kw • uddot j).ofLp
            ((discreteShapeTensor x H V ω j)⁻¹.mulVec (discreteBond x j i).ofLp)) * V j := rfl

/-- Discrete stabilized fluid flow density $\mathcal{Q}^s_i = \sum_{j \in \mathcal{H}_i}
\frac{G K_p}{\omega_0} \left(\omega_{ij} \underline{\mathcal{R}}^w_{(ij)} -
\omega_{ji} \underline{\mathcal{R}}^w_{(ji)}\right) V_j$. -/
def discreteFlowStab {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ : ℝ)
    (p : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ H i, ((G * Kp / ω₀) * V j) *
    (ω i j * discreteNonuniformPot x H V ω p i j -
      ω j i * discreteNonuniformPot x H V ω p j i)

/-- Unfolding identity for `discreteFlowStab`. -/
theorem discreteFlowStab_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ : ℝ)
    (p : ι → ℝ) (i : ι) :
    discreteFlowStab x H V ω G Kp ω₀ p i =
      ∑ j ∈ H i, ((G * Kp / ω₀) * V j) *
        (ω i j * discreteNonuniformPot x H V ω p i j -
          ω j i * discreteNonuniformPot x H V ω p j i) := rfl

/-- Unit-weight reduction of `discreteFlowStab` matching the $\omega$-omitted discrete formula
when $\omega_{ij} = \omega_{ji} = 1$ on $\mathcal{H}_i$. -/
theorem discreteFlowStab_eq_of_unit_weight {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ : ℝ)
    (p : ι → ℝ) {i : ι} (hω : ∀ j ∈ H i, ω i j = 1 ∧ ω j i = 1) :
    discreteFlowStab x H V ω G Kp ω₀ p i =
      ∑ j ∈ H i, ((G * Kp / ω₀) * V j) *
        (discreteNonuniformPot x H V ω p i j - discreteNonuniformPot x H V ω p j i) := by
  rw [discreteFlowStab_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(hω j hj).1, (hω j hj).2, one_mul, one_mul]

private lemma discretePairwiseSum_antisymm_eq_zero {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℝ M] (H : ι → Finset ι)
    (hH : ∀ i j : ι, j ∈ H i ↔ i ∈ H j) (V : ι → ℝ) (f : ι → ι → M) :
    (∑ i : ι, V i • ∑ j ∈ H i, V j • (f i j - f j i)) = 0 := by
  classical
  have hs : ∀ i : ι, Finset.univ.filter (fun j ↦ j ∈ H i) = H i := fun i ↦ by ext j; simp
  have hexpand : ∀ i : ι, V i • ∑ j ∈ H i, V j • (f i j - f j i) =
      ∑ j : ι, if j ∈ H i then (V i * V j) • f i j - (V i * V j) • f j i else 0 := fun i ↦ by
    rw [Finset.smul_sum, ← Finset.sum_filter (p := fun j ↦ j ∈ H i), hs i]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_sub]
  simp_rw [hexpand, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, hs]
  have hswap : (∑ i : ι, ∑ j ∈ H i, (V i * V j) • f j i) =
      ∑ i : ι, ∑ j ∈ H i, (V i * V j) • f i j := calc
    ∑ i : ι, ∑ j ∈ H i, (V i * V j) • f j i
        = ∑ i : ι, ∑ j : ι, if j ∈ H i then (V i * V j) • f j i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; simp
    _ = ∑ j : ι, ∑ i : ι, if i ∈ H j then (V j * V i) • f j i else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [hH i j, mul_comm]
    _ = ∑ j : ι, ∑ i ∈ H j, (V j * V i) • f j i :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]; simp
  rw [hswap, sub_self]

/-- Global discrete momentum conservation for `discreteForceUnstab` under symmetric horizon
neighborhoods $j \in \mathcal{H}_i \iff i \in \mathcal{H}_j$. -/
theorem discreteForceUnstab_global_conservation {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι)
    (hH : ∀ i j : ι, j ∈ H i ↔ i ∈ H j) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (p : ι → ℝ) :
    (∑ i : ι, V i • discreteForceUnstab x H V ω σBar Ftilde p i) = 0 := by
  simp_rw [discreteForceUnstab_def]
  exact discretePairwiseSum_antisymm_eq_zero H hH V (discreteTotalForceBond x H V ω σBar Ftilde p)

/-- Global discrete momentum conservation for `discreteForceStab` under symmetric horizon
neighborhoods $j \in \mathcal{H}_i \iff i \in \mathcal{H}_j$. -/
theorem discreteForceStab_global_conservation {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι)
    (hH : ∀ i j : ι, j ∈ H i ↔ i ∈ H j) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i : ι, V i • discreteForceStab x H V ω G C ω₀ u i) = 0 := by
  have hrewrite : ∀ i : ι, V i • discreteForceStab x H V ω G C ω₀ u i = (G * C / ω₀) •
      (V i • ∑ j ∈ H i, V j • (ω i j • discreteNonuniformDef x H V ω u i j -
        ω j i • discreteNonuniformDef x H V ω u j i)) := fun i ↦ by
    rw [discreteForceStab_def, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  simp_rw [hrewrite, ← Finset.smul_sum]
  rw [discretePairwiseSum_antisymm_eq_zero H hH V
    (fun i j ↦ ω i j • discreteNonuniformDef x H V ω u i j), smul_zero]

/-- Global discrete fluid mass conservation for `discreteFlowUnstab` under symmetric horizon
neighborhoods $j \in \mathcal{H}_i \iff i \in \mathcal{H}_j$. -/
theorem discreteFlowUnstab_global_conservation {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι)
    (hH : ∀ i j : ι, j ∈ H i ↔ i ∈ H j) (V : ι → ℝ) (ω : ι → ι → ℝ) (kw : ℝ)
    (uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) :
    (∑ i : ι, V i * discreteFlowUnstab x H V ω kw uddot p i) = 0 := by
  let f : ι → ι → ℝ := fun i j ↦
    ω i j * dotProduct (discreteDarcyFlux x H V ω kw p i - kw • uddot i).ofLp
      ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp)
  have hrewrite : ∀ i : ι, V i * discreteFlowUnstab x H V ω kw uddot p i =
      V i • ∑ j ∈ H i, V j • (f i j - f j i) := fun i ↦ by
    simp only [discreteFlowUnstab_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
  simp_rw [hrewrite]; exact discretePairwiseSum_antisymm_eq_zero H hH V f

/-- Global discrete fluid mass conservation for `discreteFlowStab` under symmetric horizon
neighborhoods $j \in \mathcal{H}_i \iff i \in \mathcal{H}_j$. -/
theorem discreteFlowStab_global_conservation {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι)
    (hH : ∀ i j : ι, j ∈ H i ↔ i ∈ H j) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ : ℝ)
    (p : ι → ℝ) : (∑ i : ι, V i * discreteFlowStab x H V ω G Kp ω₀ p i) = 0 := by
  let f : ι → ι → ℝ := fun i j ↦ ω i j * discreteNonuniformPot x H V ω p i j
  have hrewrite : ∀ i : ι, V i * discreteFlowStab x H V ω G Kp ω₀ p i =
      (G * Kp / ω₀) * (V i • ∑ j ∈ H i, V j • (f i j - f j i)) := fun i ↦ by
    simp only [discreteFlowStab_def, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
  simp_rw [hrewrite, ← Finset.mul_sum]
  rw [discretePairwiseSum_antisymm_eq_zero H hH V f, mul_zero]

/-! #### Meshfree Assembly Operator and Coupled Residuals -/

/-- Linear scatter-add vector assembly operator $\mathscr{A}_{i=1}^{\mathscr{N}}$. -/
def assembleVector {ι W : Type*} [Fintype ι] [AddCommMonoid W] (loc : ι → ι → W) : ι → W :=
  fun k ↦ ∑ i : ι, loc i k

/-- Unfolding identity for `assembleVector`. -/
theorem assembleVector_def {ι W : Type*} [Fintype ι] [AddCommMonoid W] (loc : ι → ι → W) (k : ι) :
    assembleVector loc k = ∑ i : ι, loc i k := rfl

/-- Single-node scatter vector supported at node `i`. -/
def assembleNodalScatter {ι W : Type*} [DecidableEq ι] [Zero W] (i : ι) (v : W) : ι → W :=
  Pi.single i v

/-- Unfolding identity for `assembleNodalScatter`. -/
@[simp]
theorem assembleVector_nodalScatter {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid W]
    (v : ι → W) : assembleVector (fun i ↦ assembleNodalScatter i (v i)) = v := by
  ext k; simp [assembleVector, assembleNodalScatter]

/-- Additivity of `assembleVector`. -/
theorem assembleVector_add {ι W : Type*} [Fintype ι] [AddCommMonoid W]
    (loc₁ loc₂ : ι → ι → W) :
    assembleVector (fun i ↦ loc₁ i + loc₂ i) = assembleVector loc₁ + assembleVector loc₂ := by
  ext k; simp [assembleVector, Finset.sum_add_distrib]

/-- Scalar homogeneity of `assembleVector`. -/
theorem assembleVector_smul {ι W : Type*} [Fintype ι] [AddCommMonoid W] [Module ℝ W]
    (c : ℝ) (loc : ι → ι → W) : assembleVector (fun i ↦ c • loc i) = c • assembleVector loc := by
  ext k; simp [assembleVector, Finset.smul_sum]

/-- Linear scatter-add matrix assembly operator $\mathscr{A}_{i=1}^{\mathscr{P}}$. -/
def assembleMatrix {ι α β : Type*} [Fintype ι] (loc : ι → Matrix α β ℝ) : Matrix α β ℝ :=
  ∑ i : ι, loc i

/-- Unfolding identity for `assembleMatrix`. -/
theorem assembleMatrix_def {ι α β : Type*} [Fintype ι] (loc : ι → Matrix α β ℝ) :
    assembleMatrix loc = ∑ i : ι, loc i := rfl

/-- Additivity of `assembleMatrix`. -/
theorem assembleMatrix_add {ι α β : Type*} [Fintype ι] (loc₁ loc₂ : ι → Matrix α β ℝ) :
    assembleMatrix (fun i ↦ loc₁ i + loc₂ i) = assembleMatrix loc₁ + assembleMatrix loc₂ :=
  Finset.sum_add_distrib

/-- Scalar homogeneity of `assembleMatrix`. -/
theorem assembleMatrix_smul {ι α β : Type*} [Fintype ι] (c : ℝ) (loc : ι → Matrix α β ℝ) :
    assembleMatrix (fun i ↦ c • loc i) = c • assembleMatrix loc := Finset.smul_sum.symm

/-- Matrix-vector linearity of `assembleMatrix`. -/
theorem assembleMatrix_mulVec {ι α β : Type*} [Fintype ι] [Fintype β]
    (loc : ι → Matrix α β ℝ) (v : β → ℝ) :
    (assembleMatrix loc).mulVec v = ∑ i : ι, (loc i).mulVec v := by
  ext a
  simp only [assembleMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
    Finset.sum_apply]
  exact Finset.sum_comm

/-- Global discrete momentum residual vector $\vec{\boldsymbol{r}}^u_{n+1} =
\mathscr{A}_{i=1}^{\mathscr{N}} \left(\rho_i \ddot{\boldsymbol{u}}_i -
\vec{\mathcal{T}}_i - \vec{\mathcal{T}}^s_i - \rho_i \boldsymbol{g}\right) V_i$. -/
def discreteMomentumResidual {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G C ω₀ : ℝ) (ρ : ι → ℝ) (g : EuclideanSpace ℝ (Fin d))
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ)
    (u uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) :
    ι → EuclideanSpace ℝ (Fin d) :=
    assembleVector fun i ↦ assembleNodalScatter i
      (V i • (ρ i • uddot i - discreteForceUnstab x H V ω σBar Ftilde p i -
        discreteForceStab x H V ω G C ω₀ u i - ρ i • g))

/-- Entrywise unfolding identity for `discreteMomentumResidual`. -/
@[simp, grind =]
theorem discreteMomentumResidual_apply {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G C ω₀ : ℝ) (ρ : ι → ℝ) (g : EuclideanSpace ℝ (Fin d))
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ)
    (u uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) :
    discreteMomentumResidual x H V ω G C ω₀ ρ g σBar Ftilde u uddot p i =
      V i • (ρ i • uddot i - discreteForceUnstab x H V ω σBar Ftilde p i -
        discreteForceStab x H V ω G C ω₀ u i - ρ i • g) := by simp [discreteMomentumResidual]

/-- Global discrete fluid mass residual vector $\vec{r}^p_{n+1} =
\mathscr{A}_{i=1}^{\mathscr{N}} \left(\dot{\mathcal{V}}_i + \mathcal{Q}_i +
\mathcal{Q}^s_i\right) V_i$. -/
def discreteMassResidual {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ kw : ℝ) (udot uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) : ι → ℝ :=
  assembleVector fun i ↦ assembleNodalScatter i (V i * (discreteVolRate x H V ω udot i +
    discreteFlowUnstab x H V ω kw uddot p i + discreteFlowStab x H V ω G Kp ω₀ p i))

/-- Entrywise unfolding identity for `discreteMassResidual`. -/
@[simp, grind =]
theorem discreteMassResidual_apply {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ kw : ℝ) (udot uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) :
    discreteMassResidual x H V ω G Kp ω₀ kw udot uddot p i =
      V i * (discreteVolRate x H V ω udot i +
        discreteFlowUnstab x H V ω kw uddot p i + discreteFlowStab x H V ω G Kp ω₀ p i) := by
  simp [discreteMassResidual]

/-! ### Section 3.2: Newmark Time Integration, Stability & Coupled Newton Solver -/

/-- Newmark acceleration update $\ddot{\boldsymbol{u}}_{n+1} = \ddot{\boldsymbol{u}}_n +
\Delta\ddot{\boldsymbol{u}}$. -/
def newmarkAccel {E : Type*} [Add E] (uddot_n Δuddot : E) : E := uddot_n + Δuddot

/-- Unfolding identity for `newmarkAccel`. -/
theorem newmarkAccel_def {E : Type*} [Add E] (uddot_n Δuddot : E) :
    newmarkAccel uddot_n Δuddot = uddot_n + Δuddot := rfl

/-- Fréchet derivative of `newmarkAccel` with respect to $\Delta\ddot{\boldsymbol{u}}$. -/
theorem newmarkAccel_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (uddot_n Δuddot : E) : HasFDerivAt (newmarkAccel uddot_n) (.id ℝ E) Δuddot :=
  (hasFDerivAt_id Δuddot).const_add uddot_n

/-- Newmark velocity update $\dot{\boldsymbol{u}}_{n+1} = \dot{\boldsymbol{u}}_n + \Delta t
\ddot{\boldsymbol{u}}_n + \beta_2 \Delta t \Delta\ddot{\boldsymbol{u}}$. -/
def newmarkVel {E : Type*} [Add E] [SMul ℝ E] (Δt β₂ : ℝ) (udot_n uddot_n Δuddot : E) : E :=
  udot_n + Δt • uddot_n + (β₂ * Δt) • Δuddot

/-- Unfolding identity for `newmarkVel`. -/
theorem newmarkVel_def {E : Type*} [Add E] [SMul ℝ E] (Δt β₂ : ℝ) (udot_n uddot_n Δuddot : E) :
    newmarkVel Δt β₂ udot_n uddot_n Δuddot = udot_n + Δt • uddot_n + (β₂ * Δt) • Δuddot := rfl

/-- Fréchet derivative of `newmarkVel` with respect to $\Delta\ddot{\boldsymbol{u}}$. -/
theorem newmarkVel_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt β₂ : ℝ) (udot_n uddot_n Δuddot : E) :
    HasFDerivAt (newmarkVel Δt β₂ udot_n uddot_n) ((β₂ * Δt) • .id ℝ E) Δuddot :=
  ((hasFDerivAt_id Δuddot).const_smul (β₂ * Δt)).const_add _

/-- Newmark displacement update $\boldsymbol{u}_{n+1} = \boldsymbol{u}_n + \Delta t
\dot{\boldsymbol{u}}_n + \frac{\Delta t^2}{2}\ddot{\boldsymbol{u}}_n +
\beta_1 \frac{\Delta t^2}{2} \Delta\ddot{\boldsymbol{u}}$. -/
def newmarkDispl {E : Type*} [Add E] [SMul ℝ E] (Δt β₁ : ℝ) (u_n udot_n uddot_n Δuddot : E) : E :=
  u_n + Δt • udot_n + (Δt ^ 2 / 2) • uddot_n + (β₁ * (Δt ^ 2 / 2)) • Δuddot

/-- Unfolding identity for `newmarkDispl`. -/
theorem newmarkDispl_def {E : Type*} [Add E] [SMul ℝ E] (Δt β₁ : ℝ)
    (u_n udot_n uddot_n Δuddot : E) : newmarkDispl Δt β₁ u_n udot_n uddot_n Δuddot =
      u_n + Δt • udot_n + (Δt ^ 2 / 2) • uddot_n + (β₁ * (Δt ^ 2 / 2)) • Δuddot := rfl

/-- Fréchet derivative of `newmarkDispl` with respect to $\Delta\ddot{\boldsymbol{u}}$. -/
theorem newmarkDispl_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δt β₁ : ℝ) (u_n udot_n uddot_n Δuddot : E) :
    HasFDerivAt (newmarkDispl Δt β₁ u_n udot_n uddot_n)
      ((β₁ * (Δt ^ 2 / 2)) • .id ℝ E) Δuddot :=
  ((hasFDerivAt_id Δuddot).const_smul (β₁ * (Δt ^ 2 / 2))).const_add _

/-- Generalized trapezoidal pore-pressure update $p_{n+1} = p_n + \Delta t \dot{p}_n +
\beta_3 \Delta t \Delta\dot{p}$. -/
def newmarkPress {F : Type*} [Add F] [SMul ℝ F] (Δt β₃ : ℝ) (p_n pdot_n Δpdot : F) : F :=
  p_n + Δt • pdot_n + (β₃ * Δt) • Δpdot

/-- Unfolding identity for `newmarkPress`. -/
theorem newmarkPress_def {F : Type*} [Add F] [SMul ℝ F] (Δt β₃ : ℝ) (p_n pdot_n Δpdot : F) :
    newmarkPress Δt β₃ p_n pdot_n Δpdot = p_n + Δt • pdot_n + (β₃ * Δt) • Δpdot := rfl

/-- Fréchet derivative of `newmarkPress` with respect to $\Delta\dot{p}$. -/
theorem newmarkPress_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Δt β₃ : ℝ) (p_n pdot_n Δpdot : F) :
    HasFDerivAt (newmarkPress Δt β₃ p_n pdot_n) ((β₃ * Δt) • .id ℝ F) Δpdot :=
  ((hasFDerivAt_id Δpdot).const_smul (β₃ * Δt)).const_add _

/-- First-order generalized trapezoidal amplification factor $A(\beta_3, z) =
\frac{1 - (1 - \beta_3) z}{1 + \beta_3 z}$ for $\dot{p} = -\mu p$ with $z = \mu\Delta t$. -/
def newmarkPressAmp (β₃ z : ℝ) : ℝ := (1 - (1 - β₃) * z) / (1 + β₃ * z)

/-- Exact scalar step $p_{n+1} = A(\beta_3, \mu\Delta t)\, p_n$ on $\dot{p} = -\mu p$. -/
theorem newmarkPress_model_step {Δt β₃ μ p_n p_np1 : ℝ}
    (hp : p_np1 = newmarkPress Δt β₃ p_n (-μ * p_n) (-μ * p_np1 - (-μ * p_n)))
    (hden : 1 + β₃ * (μ * Δt) ≠ 0) : p_np1 = newmarkPressAmp β₃ (μ * Δt) * p_n := by
  have hlin : (1 + β₃ * (μ * Δt)) * p_np1 = (1 - (1 - β₃) * (μ * Δt)) * p_n := by
    simp only [newmarkPress, smul_eq_mul] at hp; linarith
  rw [newmarkPressAmp, div_mul_eq_mul_div, eq_div_iff hden, mul_comm p_np1, hlin]

/-- Unconditional stability characterization of the first-order pressure integrator:
$|A(\beta_3, z)| \le 1$ for all $z > 0$ if and only if $\beta_3 \ge \frac{1}{2}$. -/
theorem newmarkPressAmp_unconditionallyStable_iff {β₃ : ℝ} :
    (∀ z : ℝ, 0 < z → |newmarkPressAmp β₃ z| ≤ 1) ↔ 1 / 2 ≤ β₃ := by
  constructor
  · intro h; by_contra! hlt; by_cases hneg : β₃ < 0
    · have hz : 0 < -2 / β₃ := div_pos_of_neg_of_neg (by norm_num) hneg
      have hle := (abs_le.mp (h (-2 / β₃) hz)).2
      have hden : 1 + β₃ * (-2 / β₃) = -1 := by field_simp [hneg.ne]; ring
      have hnum : 1 - (1 - β₃) * (-2 / β₃) = -1 + 2 / β₃ := by field_simp [hneg.ne]; ring
      have hdiv : 2 / β₃ < 0 := div_neg_of_pos_of_neg two_pos hneg
      rw [newmarkPressAmp, hnum, hden, div_neg, div_one] at hle; linarith
    · have h0 : 0 ≤ β₃ := not_lt.mp hneg; have h12 : 0 < 1 - 2 * β₃ := by linarith
      have hz : 0 < 3 / (1 - 2 * β₃) := by positivity
      have hge := (abs_le.mp (h (3 / (1 - 2 * β₃)) hz)).1
      have hden : 0 < 1 + β₃ * (3 / (1 - 2 * β₃)) := by positivity
      have hm := (le_div_iff₀ hden).mp hge
      have hid : (1 - 2 * β₃) * (3 / (1 - 2 * β₃)) = 3 := by field_simp
      linarith
  · intro hβ z hz; have hden : 0 < 1 + β₃ * z := by nlinarith
    rw [newmarkPressAmp, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> nlinarith

/-- Second-order Newmark amplification matrix $\boldsymbol{A}(\beta_1, \beta_2, \Omega)$ for the
modal oscillator $\ddot{u} + \omega_0^2 u = 0$ ($\Omega = \omega_0 \Delta t$) in state
$[u_n,\, \Delta t \dot{u}_n]^{\mathsf{T}}$. -/
def newmarkAmplificationMatrix (β₁ β₂ Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let denom := 1 + (β₁ / 2) * Ω ^ 2
  !![(1 - (1 / 2 - β₁ / 2) * Ω ^ 2) / denom, 1 / denom;
    -(Ω ^ 2 * (1 + (β₁ - β₂) / 2 * Ω ^ 2)) / denom, (1 + (β₁ / 2 - β₂) * Ω ^ 2) / denom]

/-- Exact single-step state transition $[u_{n+1},\, \Delta t \dot{u}_{n+1}]^{\mathsf{T}} =
\boldsymbol{A}(\beta_1, \beta_2, \omega_0\Delta t)\,[u_n,\, \Delta t \dot{u}_n]^{\mathsf{T}}$
on $\ddot{u} + \omega_0^2 u = 0$. -/
theorem newmarkAmplificationMatrix_mulVec {Δt β₁ β₂ ω₀ u_n udot_n u_np1 udot_np1 : ℝ}
    (hu : u_np1 = newmarkDispl Δt β₁ u_n udot_n (-ω₀ ^ 2 * u_n)
      (-ω₀ ^ 2 * u_np1 - (-ω₀ ^ 2 * u_n)))
    (hv : udot_np1 = newmarkVel Δt β₂ udot_n (-ω₀ ^ 2 * u_n)
      (-ω₀ ^ 2 * u_np1 - (-ω₀ ^ 2 * u_n)))
    (hden : 1 + (β₁ / 2) * (ω₀ * Δt) ^ 2 ≠ 0) :
    ![u_np1, Δt * udot_np1] =
      (newmarkAmplificationMatrix β₁ β₂ (ω₀ * Δt)).mulVec ![u_n, Δt * udot_n] := by
  simp only [newmarkDispl, newmarkVel, smul_eq_mul] at hu hv
  have hu_eq : u_np1 = ((1 - (1 / 2 - β₁ / 2) * (ω₀ * Δt) ^ 2) * u_n + Δt * udot_n) /
      (1 + (β₁ / 2) * (ω₀ * Δt) ^ 2) := (eq_div_iff hden).mpr (by linarith)
  ext i; fin_cases i
  · simp [newmarkAmplificationMatrix, Matrix.mulVec, dotProduct, hu_eq]; field_simp
  · have hv_eq : Δt * udot_np1 = Δt * udot_n - (1 - β₂) * (ω₀ * Δt) ^ 2 * u_n -
        β₂ * (ω₀ * Δt) ^ 2 * u_np1 := by rw [hv]; ring
    have h2 : 2 + Δt ^ 2 * ω₀ ^ 2 * β₁ ≠ 0 := fun heq ↦ hden (by linarith)
    simp [newmarkAmplificationMatrix, Matrix.mulVec, dotProduct, hv_eq, hu_eq]; field_simp; ring

/-- Trace formula for `newmarkAmplificationMatrix`. -/
theorem newmarkAmplificationMatrix_trace {β₁ β₂ Ω : ℝ} :
    (newmarkAmplificationMatrix β₁ β₂ Ω).trace =
      (2 + (β₁ - β₂ - 1 / 2) * Ω ^ 2) / (1 + (β₁ / 2) * Ω ^ 2) := by
  simp only [newmarkAmplificationMatrix, Matrix.trace_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← add_div]; ring_nf

/-- Determinant formula for `newmarkAmplificationMatrix`. -/
theorem newmarkAmplificationMatrix_det {β₁ β₂ Ω : ℝ} (hden : 1 + (β₁ / 2) * Ω ^ 2 ≠ 0) :
    (newmarkAmplificationMatrix β₁ β₂ Ω).det =
      (1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2) / (1 + (β₁ / 2) * Ω ^ 2) := by
  have h2 : 2 + β₁ * Ω ^ 2 ≠ 0 := fun heq ↦ hden (by linarith)
  simp only [newmarkAmplificationMatrix, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp; ring

/-- Cleared-denominator characteristic polynomial $P(z) = (1 + \frac{\beta_1}{2}\Omega^2) z^2 +
(-2 + (\frac{1}{2} - \beta_1 + \beta_2)\Omega^2) z + (1 + (\frac{\beta_1}{2} - \beta_2 +
\frac{1}{2})\Omega^2)$ of the Newmark modal amplification matrix. -/
def newmarkCharPoly (β₁ β₂ Ω : ℝ) (z : ℂ) : ℂ :=
  ((1 + (β₁ / 2) * Ω ^ 2 : ℝ) : ℂ) * z ^ 2 +
    ((-2 + (1 / 2 - β₁ + β₂) * Ω ^ 2 : ℝ) : ℂ) * z +
    ((1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2 : ℝ) : ℂ)

/-- Equivalence of `newmarkCharPoly` and `(1 + β₁ Ω² / 2) det(z I - A)`. -/
theorem newmarkCharPoly_eq_det {β₁ β₂ Ω : ℝ} (hden : 1 + (β₁ / 2) * Ω ^ 2 ≠ 0) (z : ℂ) :
    newmarkCharPoly β₁ β₂ Ω z = ((1 + (β₁ / 2) * Ω ^ 2 : ℝ) : ℂ) *
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (newmarkAmplificationMatrix β₁ β₂ Ω).map (algebraMap ℝ ℂ)).det := by
  have h2C : (2 + (β₁ : ℂ) * (Ω : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (fun heq ↦ hden (by linarith) : 2 + β₁ * Ω ^ 2 ≠ 0)
  have hdenC : ((1 + (β₁ / 2) * Ω ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  simp only [newmarkCharPoly, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, newmarkAmplificationMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num; field_simp; ring

private lemma newmarkCharPoly_ofReal (β₁ β₂ Ω r : ℝ) :
    newmarkCharPoly β₁ β₂ Ω (r : ℂ) = (((1 + (β₁ / 2) * Ω ^ 2) * r ^ 2 +
      (-2 + (1 / 2 - β₁ + β₂) * Ω ^ 2) * r + (1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2) : ℝ) : ℂ) := by
  simp only [newmarkCharPoly]; push_cast; ring

private lemma newmarkCharPoly_re (β₁ β₂ Ω : ℝ) (z : ℂ) :
    (newmarkCharPoly β₁ β₂ Ω z).re = (1 + (β₁ / 2) * Ω ^ 2) * (z.re ^ 2 - z.im ^ 2) +
      (-2 + (1 / 2 - β₁ + β₂) * Ω ^ 2) * z.re + (1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2) := by
  simp only [newmarkCharPoly, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma newmarkCharPoly_im (β₁ β₂ Ω : ℝ) (z : ℂ) :
    (newmarkCharPoly β₁ β₂ Ω z).im =
      (1 + (β₁ / 2) * Ω ^ 2) * (2 * z.re * z.im) + (-2 + (1 / 2 - β₁ + β₂) * Ω ^ 2) * z.im := by
  simp only [newmarkCharPoly, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]; ring

private lemma real_root_abs_gt_one_of_sq_gt {a b c r₀ : ℝ} (hΔ : r₀ ^ 2 < b ^ 2 - 4 * a * c)
    (hge : 0 ≤ b ^ 2 - 4 * a * c) : |r₀| < Real.sqrt (b ^ 2 - 4 * a * c) :=
  (sq_lt_sq₀ (abs_nonneg r₀) (Real.sqrt_nonneg _)).mp (by rw [sq_abs, Real.sq_sqrt hge]; exact hΔ)

private lemma newmark_quad_roots_le_one {a b c : ℝ} (ha : 0 < a) (hca : c ≤ a)
    (h2apb : 0 < 2 * a + b) (h2amb : 0 < 2 * a - b) (hp1 : 0 < a + b + c) (hm1 : 0 < a - b + c)
    (z : ℂ) (hz : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0)
    (hre : a * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0)
    (him : z.im * (2 * a * z.re + b) = 0) : ‖z‖ ≤ 1 := by
  by_cases hΔ : b ^ 2 - 4 * a * c < 0
  · have him_ne : z.im ≠ 0 := fun h0 ↦ by rw [h0] at hre; nlinarith [sq_nonneg (2 * a * z.re + b)]
    have hre_eq : 2 * a * z.re + b = 0 := (mul_eq_zero.mp him).resolve_left him_ne
    have hnsq : a * Complex.normSq z ≤ a := by
      rw [Complex.normSq_apply]; have : a * (z.re * z.re + z.im * z.im) = c := by nlinarith
      linarith
    have hnorm : ‖z‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm]; nlinarith
    nlinarith [norm_nonneg z]
  · let s := Real.sqrt (b ^ 2 - 4 * a * c); have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (not_lt.mp hΔ)
    have hfac : (2 * (a : ℂ) * z + (b : ℂ) - (s : ℂ)) *
        (2 * (a : ℂ) * z + (b : ℂ) + (s : ℂ)) = 0 := by
      have hsqC : (s : ℂ) ^ 2 = (b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ) := by exact_mod_cast hsq
      linear_combination 4 * (a : ℂ) * hz - hsqC
    have hs_le1 : s ≤ 2 * a + b := by nlinarith
    have hs_le2 : s ≤ 2 * a - b := by nlinarith
    have ha2C : (2 * (a : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 2 * a ≠ 0)
    have h2a_pos : 0 < 2 * a := by linarith
    rcases mul_eq_zero.mp hfac with hplus | hminus
    · have hz_eq : z = (((-b + s) / (2 * a) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_ofNat, eq_div_iff ha2C]; linear_combination hplus
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨(le_div_iff₀ h2a_pos).mpr (by linarith), (div_le_iff₀ h2a_pos).mpr (by linarith)⟩
    · have hz_eq : z = (((-b - s) / (2 * a) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_ofNat, eq_div_iff ha2C]; linear_combination hminus
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨(le_div_iff₀ h2a_pos).mpr (by linarith), (div_le_iff₀ h2a_pos).mpr (by linarith)⟩

/-- Jury unconditional stability criterion for the second-order Newmark method: every root $z \in
\mathbb{C}$ of `newmarkCharPoly β₁ β₂ Ω` satisfies $\|z\| \le 1$ for all $\Omega > 0$ if and only
if $\frac{1}{2} \le \beta_2 \le \beta_1$. -/
theorem newmark_unconditionallyStable_iff {β₁ β₂ : ℝ} :
    (∀ Ω : ℝ, 0 < Ω → ∀ z : ℂ, newmarkCharPoly β₁ β₂ Ω z = 0 → ‖z‖ ≤ 1) ↔
      1 / 2 ≤ β₂ ∧ β₂ ≤ β₁ := by
  constructor
  · intro h
    have hβ1_nonneg : 0 ≤ β₁ := by
      by_contra! hlt
      let Ω := Real.sqrt (-4 / β₁)
      have hΩpos : 0 < Ω := Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (by norm_num) hlt)
      have hΩ2 : Ω ^ 2 = -4 / β₁ := Real.sq_sqrt (div_pos_of_neg_of_neg (by norm_num) hlt).le
      let b := -2 + (1 / 2 - β₁ + β₂) * Ω ^ 2; let c := 1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2
      have ha : 1 + (β₁ / 2) * Ω ^ 2 = -1 := by rw [hΩ2]; field_simp [hlt.ne]; ring
      have hb : -2 + (1 / 2 - β₁ + β₂) * Ω ^ 2 = b := rfl
      have hc : 1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2 = c := rfl
      have hsum : (-1 : ℝ) + b + c = Ω ^ 2 := by dsimp only [b, c]; linarith
      have hΔ : (b - 2) ^ 2 < b ^ 2 - 4 * (-1) * c := by linarith [sq_pos_of_pos hΩpos]
      have hge : 0 ≤ b ^ 2 - 4 * (-1) * c := le_trans (sq_nonneg _) hΔ.le
      let s := Real.sqrt (b ^ 2 - 4 * (-1) * c)
      have h2b : 2 - b < s :=
        lt_of_le_of_lt (by linarith [neg_le_abs (b - 2)]) (real_root_abs_gt_one_of_sq_gt hΔ hge)
      let r : ℝ := (b + s) / 2
      have hr1 : 1 < r := by dsimp only [r]; linarith
      have hpoly : newmarkCharPoly β₁ β₂ Ω (r : ℂ) = 0 := by
        rw [newmarkCharPoly_ofReal, ha, hb, hc]
        have hsq : s ^ 2 = b ^ 2 - 4 * (-1) * c := Real.sq_sqrt hge
        exact congrArg Complex.ofReal (by dsimp only [r]; nlinarith)
      have hle := h Ω hΩpos (r : ℂ) hpoly
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith
    have hβ2 : 1 / 2 ≤ β₂ := by
      by_contra! hlt
      let a := 1 + (β₁ / 2) * 1 ^ 2; let b := -2 + (1 / 2 - β₁ + β₂) * 1 ^ 2
      let c := 1 + (β₁ / 2 - β₂ + 1 / 2) * 1 ^ 2
      have ha : 0 < a := by dsimp only [a]; linarith
      have hca : a < c := by dsimp only [a, c]; linarith
      by_cases hΔ : b ^ 2 - 4 * a * c < 0
      · have hnegΔ : 0 < 4 * a * c - b ^ 2 := by linarith
        let x0 := -b / (2 * a); let y0 := Real.sqrt (4 * a * c - b ^ 2) / (2 * a)
        let z : ℂ := ⟨x0, y0⟩
        have hsq : Real.sqrt (4 * a * c - b ^ 2) ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt hnegΔ.le
        have h4 : a * 4 * c - b ^ 2 = 4 * a * c - b ^ 2 := by ring
        have hpoly : newmarkCharPoly β₁ β₂ 1 z = 0 := by
          apply Complex.ext
          · rw [newmarkCharPoly_re, Complex.zero_re]; change a * (x0 ^ 2 - y0 ^ 2) + b * x0 + c = 0
            dsimp only [x0, y0]; field_simp; rw [h4, hsq]; linarith
          · rw [newmarkCharPoly_im, Complex.zero_im]; change a * (2 * x0 * y0) + b * y0 = 0
            dsimp only [x0, y0]; field_simp; ring
        have hnsq : Complex.normSq z ≤ 1 := by
          rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg z) (h 1 one_pos z hpoly)
        have hcalc : Complex.normSq z = c / a := by
          simp only [Complex.normSq_apply, z]; dsimp only [x0, y0]
          field_simp; rw [h4, hsq]; linarith
        rw [hcalc, div_le_one ha] at hnsq; linarith
      · have hge : 0 ≤ b ^ 2 - 4 * a * c := not_lt.mp hΔ
        let s := Real.sqrt (b ^ 2 - 4 * a * c)
        let r₁ := (-b + s) / (2 * a); let r₂ := (-b - s) / (2 * a)
        have hroot : ∀ r : ℝ, a * r ^ 2 + b * r + c = 0 → |r| ≤ 1 := fun r hr ↦ by
          have hp : newmarkCharPoly β₁ β₂ 1 (r : ℂ) = 0 := by
            rw [newmarkCharPoly_ofReal]; exact congrArg Complex.ofReal hr
          simpa [Complex.norm_real] using h 1 one_pos (r : ℂ) hp
        have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hge
        have hr1 : a * r₁ ^ 2 + b * r₁ + c = 0 := by dsimp only [r₁]; field_simp; linarith
        have hr2 : a * r₂ ^ 2 + b * r₂ + c = 0 := by dsimp only [r₂]; field_simp; linarith
        have hprod : r₁ * r₂ = c / a := by dsimp only [r₁, r₂]; field_simp; linarith
        have hle1 : |r₁| * |r₂| ≤ 1 := by
          nlinarith [hroot r₁ hr1, hroot r₂ hr2, abs_nonneg r₁, abs_nonneg r₂]
        rw [← abs_mul, hprod, abs_of_pos (div_pos (lt_trans ha hca) ha), div_le_one ha] at hle1
        linarith
    have hβ12 : β₂ ≤ β₁ := by
      by_contra! hlt
      let Ω := Real.sqrt (3 / (β₂ - β₁))
      have hΩpos : 0 < Ω := Real.sqrt_pos.mpr (div_pos (by norm_num) (sub_pos.mpr hlt))
      have hΩ2 : Ω ^ 2 = 3 / (β₂ - β₁) := Real.sq_sqrt (div_pos (by norm_num) (sub_pos.mpr hlt)).le
      let a := 1 + (β₁ / 2) * Ω ^ 2; let b := -2 + (1 / 2 - β₁ + β₂) * Ω ^ 2
      let c := 1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2
      have ha_eq : 1 + (β₁ / 2) * Ω ^ 2 = a := rfl
      have hb_eq : -2 + (1 / 2 - β₁ + β₂) * Ω ^ 2 = b := rfl
      have hc_eq : 1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2 = c := rfl
      have ha : 0 < a := by dsimp only [a]; nlinarith [sq_nonneg Ω]
      have hneg1 : a - b + c = -2 := by
        have hdiff : (β₁ - β₂) * Ω ^ 2 = -3 := by rw [hΩ2]; field_simp; ring
        dsimp only [a, b, c]; linarith
      have hΔ : (b - 2 * a) ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
      have hge : 0 ≤ b ^ 2 - 4 * a * c := le_trans (sq_nonneg _) hΔ.le
      let s := Real.sqrt (b ^ 2 - 4 * a * c)
      have h2ab : 2 * a - b < s := lt_of_le_of_lt (by linarith [neg_le_abs (b - 2 * a)])
        (real_root_abs_gt_one_of_sq_gt hΔ hge)
      let r : ℝ := (-b - s) / (2 * a)
      have hr : r < -1 := by dsimp only [r]; rw [div_lt_iff₀ (by linarith)]; linarith
      have hpoly : newmarkCharPoly β₁ β₂ Ω (r : ℂ) = 0 := by
        rw [newmarkCharPoly_ofReal, ha_eq, hb_eq, hc_eq]
        have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hge
        have hz0 : a * r ^ 2 + b * r + c = (s ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
          dsimp only [r]; field_simp; ring
        rw [hz0, hsq, sub_self, zero_div, Complex.ofReal_zero]
      have hle := h Ω hΩpos (r : ℂ) hpoly
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hle; linarith
    exact ⟨hβ2, hβ12⟩
  · rintro ⟨hβ2, hβ12⟩ Ω hΩ z hz
    let a := 1 + (β₁ / 2) * Ω ^ 2; let b := -2 + (1 / 2 - β₁ + β₂) * Ω ^ 2
    let c := 1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2
    have hre : a * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0 := by
      have h0 := congrArg Complex.re hz; rw [newmarkCharPoly_re, Complex.zero_re] at h0; exact h0
    have him : z.im * (2 * a * z.re + b) = 0 := by
      have h0 := congrArg Complex.im hz; rw [newmarkCharPoly_im, Complex.zero_im] at h0
      change a * (2 * z.re * z.im) + b * z.im = 0 at h0; linarith
    have hsq := sq_pos_of_pos hΩ
    exact newmark_quad_roots_le_one (a := a) (b := b) (c := c)
      (by dsimp only [a]; nlinarith) (by dsimp only [a, c]; nlinarith)
      (by dsimp only [a, b]; nlinarith) (by dsimp only [a, b]; nlinarith)
      (by dsimp only [a, b, c]; nlinarith) (by dsimp only [a, b, c]; nlinarith) z hz hre him

/-- Double-root discriminant identity for $\beta_1 = \frac{1}{2}(\beta_2 + \frac{1}{2})^2$:
$\Delta(\Omega) = -4\Omega^2$ identically for all $\beta_2, \Omega$. -/
theorem newmark_doubleRoot_highFreq_discriminant {β₁ β₂ Ω : ℝ}
    (hβ : β₁ = (1 / 2) * (β₂ + 1 / 2) ^ 2) :
    (-2 + (1 / 2 - β₁ + β₂) * Ω ^ 2) ^ 2 -
        4 * (1 + (β₁ / 2) * Ω ^ 2) * (1 + (β₁ / 2 - β₂ + 1 / 2) * Ω ^ 2) = -4 * Ω ^ 2 := by
  subst hβ; ring

/-- Benchmark Newmark parameters $(\beta_1, \beta_2, \beta_3) = (0.605, 0.6, 0.6)$ satisfy both
unconditional stability conditions and the double-root spectral-radius relation. -/
theorem newmarkParams_benchmark_stable :
    (1 / 2 ≤ (0.6 : ℝ) ∧ (0.6 : ℝ) ≤ 0.605) ∧ 1 / 2 ≤ (0.6 : ℝ) ∧
      (0.605 : ℝ) = (1 / 2) * ((0.6 : ℝ) + 1 / 2) ^ 2 := by norm_num

/-- Global coupled $2 \times 2$ block tangent matrix
$\begin{bmatrix}\bar{\mathbb{K}}_{uu} & \bar{\mathbb{K}}_{up} \\
\bar{\mathbb{K}}_{pu} & \bar{\mathbb{K}}_{pp}\end{bmatrix}$. -/
def coupledBlockMatrix {α β : Type*} (Kuu : Matrix α α ℝ) (Kup : Matrix α β ℝ)
    (Kpu : Matrix β α ℝ) (Kpp : Matrix β β ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks Kuu Kup Kpu Kpp

/-- Block-matrix action of `coupledBlockMatrix` on a stacked solid-fluid vector. -/
theorem coupledBlockMatrix_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (Kuu : Matrix α α ℝ) (Kup : Matrix α β ℝ) (Kpu : Matrix β α ℝ) (Kpp : Matrix β β ℝ)
    (du : α → ℝ) (dp : β → ℝ) :
    (coupledBlockMatrix Kuu Kup Kpu Kpp).mulVec (Sum.elim du dp) =
      Sum.elim (Kuu.mulVec du + Kup.mulVec dp) (Kpu.mulVec du + Kpp.mulVec dp) := by
  rw [coupledBlockMatrix, Matrix.fromBlocks_mulVec]; rfl

/-- Newton increment $\Delta z = -A^{-1} r$ solving $r + A \Delta z = 0$. -/
def newtonIncrement {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix γ γ ℝ) (r : γ → ℝ) : γ → ℝ := -(A⁻¹.mulVec r)

/-- Single Newton update $z_{\mathrm{next}} = z + \Delta z$. -/
def newtonStep {γ : Type*} [Fintype γ] [DecidableEq γ]
    (z : γ → ℝ) (A : Matrix γ γ ℝ) (r : γ → ℝ) : γ → ℝ := z + newtonIncrement A r

/-- Exact linearized residual cancellation $r + A \, (\mathrm{newtonIncrement}\ A\ r) = 0$ for
invertible $A$. -/
theorem newtonIncrement_add_mulVec {γ : Type*} [Fintype γ] [DecidableEq γ]
    {A : Matrix γ γ ℝ} (hA : IsUnit A.det) (r : γ → ℝ) :
    r + A.mulVec (newtonIncrement A r) = 0 := by
  rw [newtonIncrement, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
    Matrix.one_mulVec, add_neg_cancel]

/-- Exact one-step root recovery of `newtonStep` for an affine residual $r(z) = r_0 + A z$ with
invertible $A$. -/
theorem newtonStep_affine_root {γ : Type*} [Fintype γ] [DecidableEq γ]
    {A : Matrix γ γ ℝ} (hA : IsUnit A.det) (r₀ : γ → ℝ) (r : (γ → ℝ) → (γ → ℝ))
    (haff : ∀ z, r z = r₀ + A.mulVec z) (z : γ → ℝ) : r (newtonStep z A (r z)) = 0 := by
  rw [haff, newtonStep, Matrix.mulVec_add, ← add_assoc, ← haff z,
    newtonIncrement_add_mulVec hA (r z)]

end Papers.arxiv_2103_12259

end
