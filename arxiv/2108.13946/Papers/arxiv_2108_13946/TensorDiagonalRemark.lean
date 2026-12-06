module

/- Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946v2 (https://arxiv.org/abs/2108.13946v2);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
  See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import Papers.arxiv_2108_13946.PredualTraceClass

import PaperLib.Analysis.BanachAlgebra.ArensPermanence

/-!
# Concrete Tensor-Diagonal Instantiation of Remark 3.11(2)

This module instantiates the abstract direct-sum construction `ZeroRightDirectSum`
(`Papers.arxiv_2108_13946.PredualTraceClass`) on the concrete Banach space
$X = \mathcal{H} \otimes^\gamma \mathcal{H}$ (in particular $\ell^2(\mathbb{N}) \otimes^\gamma
\ell^2(\mathbb{N}) \cong S_1(\ell^2)$) from Remark 3.11(2) of Ved Prakash Gupta and Lav Kumar
Singh, *"On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space"*
(`arXiv:2108.13946v2`, Houston J. Mathematics 48 (2) (2022), 337–351):

1. The tensor diagonal $\ell^1(\mathbb{N})$ (`DiscreteConvolution.NatLpOneAlgebra`) embeds
   isometrically into $X = \mathcal{H} \otimes^\gamma \mathcal{H}$ via `tensorDiagonalIncl e`
   and admits the contractive projection `tensorDiagonalProj e`, giving a complemented subspace
   decomposition $X = \ell^1(\mathbb{N}) \oplus Y$ with closed complement
   `Y = TensorDiagonalComplement e = ker (tensorDiagonalProj e)`.
2. Equipping $X$ with the tensor-diagonal convolution product $(a + y) \bullet (b + z) = a \star b$
   (`TensorDiagonalMulAlgebra e`) produces a commutative Banach algebra continuously isomorphic to
   `ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e)`
   (`tensorDiagonalEquiv e`, `tensorDiagonalEquiv_mul`).
3. Because $\ell^1(\mathbb{N})$ is not Arens regular and `Y = TensorDiagonalComplement e` is
   non-reflexive (`tensorDiagonalComplement_not_reflexive`), `TensorDiagonalMulAlgebra e` is
   neither Arens regular nor strongly Arens irregular
   (`not_isArensRegular_and_not_isStronglyArensIrregular_tensorDiagonalMulAlgebra`,
   `not_isArensRegular_and_not_isStronglyArensIrregular_l2TensorDiagonal`).
4. Under `tensorDiagonalMulAlgebraEquivTraceClass e : TensorDiagonalMulAlgebra e ≃ₗᵢ[ℂ]
   TraceClassOp ℂ H H`, this yields a second, commutative Banach algebra structure on the predual
   $S_1(\ell^2)$ of $B(\ell^2)$ that is neither Arens regular nor strongly Arens irregular.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal BanachAlgebra NormedSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate lp

namespace Papers.arxiv_2108_13946

section TensorDiagonalRemark

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Canonical elementary tensor `x ⊗ y` in the completed projective tensor product `H ⊗^γ H`. -/
abbrev pureH (x y : H) : TauCeti.CompletedProjectiveTensor ℂ H H :=
  ((⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℂ H H) : TauCeti.CompletedProjectiveTensor ℂ H H)

omit [CompleteSpace H] in
private lemma norm_pureH (x y : H) : ‖pureH x y‖ = ‖x‖ * ‖y‖ :=
  TauCeti.CompletedProjectiveTensor.norm_coe_tmul x y

omit [CompleteSpace H] in
private lemma memℓp_diagSeq (e : HilbertBasis ℕ ℂ H) (x y : H) :
    Memℓp (fun n : ℕ ↦ e.repr x n * e.repr y n) 1 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  have h := lp.summable_mul (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (e.repr x) (e.repr y)
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_mul] using h

/-- Diagonal sequence `(⟨eₙ, x⟩ ⟨eₙ, y⟩)_{n ∈ ℕ}` as an element of `ℓ¹(ℕ, ℂ)`. -/
def diagLp (e : HilbertBasis ℕ ℂ H) (x y : H) : lp (fun _ : ℕ ↦ ℂ) 1 :=
  ⟨fun n ↦ e.repr x n * e.repr y n, memℓp_diagSeq e x y⟩

omit [CompleteSpace H] in
private lemma diagLp_apply (e : HilbertBasis ℕ ℂ H) (x y : H) (n : ℕ) :
    diagLp e x y n = e.repr x n * e.repr y n := rfl

omit [CompleteSpace H] in
private lemma norm_diagLp_le (e : HilbertBasis ℕ ℂ H) (x y : H) :
    ‖diagLp e x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (e.repr x) (e.repr y)
  have htsum : (∑' n : ℕ, ‖diagLp e x y n‖ ^ (1 : ℝ≥0∞).toReal) ^
      (1 / (1 : ℝ≥0∞).toReal) = ∑' n : ℕ, ‖e.repr x n‖ * ‖e.repr y n‖ := by
    simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, diagLp_apply, norm_mul]
  rw [htsum]
  exact hle.trans_eq (by rw [e.repr.norm_map, e.repr.norm_map])

omit [CompleteSpace H] in
private lemma norm_toConv_diagLp_le (e : HilbertBasis ℕ ℂ H) (x y : H) :
    ‖DiscreteConvolution.NatLpOneAlgebra.toConv (diagLp e x y)‖ ≤ ‖x‖ * ‖y‖ :=
  (DiscreteConvolution.NatLpOneAlgebra.norm_toConv _).trans_le (norm_diagLp_le e x y)

private def diagMap (e : HilbertBasis ℕ ℂ H) (x : H) :
    H →L[ℂ] DiscreteConvolution.NatLpOneAlgebra :=
  LinearMap.mkContinuous
    { toFun y := DiscreteConvolution.NatLpOneAlgebra.toConv (diagLp e x y)
      map_add' y₁ y₂ := by
        ext m
        simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply,
          DiscreteConvolution.NatLpOneAlgebra.toConv_apply, diagLp_apply,
          map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' c y := by
        ext m
        simp only [RingHom.id_apply, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          DiscreteConvolution.NatLpOneAlgebra.toConv_apply, diagLp_apply,
          map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    ‖x‖ (norm_toConv_diagLp_le e x)

omit [CompleteSpace H] in
private lemma diagMap_apply (e : HilbertBasis ℕ ℂ H) (x y : H) :
    diagMap e x y = DiscreteConvolution.NatLpOneAlgebra.toConv (diagLp e x y) := rfl

omit [CompleteSpace H] in
private lemma norm_diagMap_le (e : HilbertBasis ℕ ℂ H) (x : H) :
    ‖diagMap e x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (norm_toConv_diagLp_le e x)

private def diagBilin (e : HilbertBasis ℕ ℂ H) :
    H →L[ℂ] H →L[ℂ] DiscreteConvolution.NatLpOneAlgebra :=
  LinearMap.mkContinuous
    { toFun := diagMap e
      map_add' x₁ x₂ := by
        ext y m
        simp only [add_apply, diagMap_apply,
          DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply,
          DiscreteConvolution.NatLpOneAlgebra.toConv_apply, diagLp_apply,
          map_add, lp.coeFn_add, Pi.add_apply, add_mul]
      map_smul' c x := by
        ext y m
        simp only [RingHom.id_apply, smul_apply, diagMap_apply,
          DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          DiscreteConvolution.NatLpOneAlgebra.toConv_apply, diagLp_apply,
          map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    1 (norm_diagMap_le e)

/-- **Remark 3.11(2)**: The canonical contractive projection
`H ⊗^γ H →L[ℂ] ℓ¹(ℕ)` onto the tensor diagonal, sending `x ⊗ₜ y` to
`(⟨eₙ, x⟩ ⟨eₙ, y⟩)_{n ∈ ℕ}` (represented in `DiscreteConvolution.NatLpOneAlgebra`). -/
def tensorDiagonalProj (e : HilbertBasis ℕ ℂ H) :
    TauCeti.CompletedProjectiveTensor ℂ H H →L[ℂ] DiscreteConvolution.NatLpOneAlgebra :=
  TauCeti.CompletedProjectiveTensor.liftIsometry ℂ H H
    DiscreteConvolution.NatLpOneAlgebra (diagBilin e)

omit [CompleteSpace H] in
theorem norm_tensorDiagonalProj_le (e : HilbertBasis ℕ ℂ H) :
    ‖tensorDiagonalProj e‖ ≤ 1 := by
  rw [tensorDiagonalProj, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one (norm_diagMap_le e)

omit [CompleteSpace H] in
@[grind =]
theorem tensorDiagonalProj_pure (e : HilbertBasis ℕ ℂ H) (x y : H) :
    tensorDiagonalProj e (pureH x y) =
      DiscreteConvolution.NatLpOneAlgebra.toConv (diagLp e x y) := by
  rw [tensorDiagonalProj, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
    TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
  rfl

omit [CompleteSpace H] in
@[simp, grind =]
theorem tensorDiagonalProj_basis (e : HilbertBasis ℕ ℂ H) (i j : ℕ) :
    tensorDiagonalProj e (pureH (e i) (e j)) =
      if i = j then DiscreteConvolution.NatLpOneAlgebra.single i 1 else 0 := by
  rw [tensorDiagonalProj_pure]
  ext m
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective m
  have hrep : ∀ a b : ℕ, e.repr (e a) b = if a = b then 1 else 0 := fun a b ↦ by
    have h := congrArg (fun v : ℓ²(ℕ, ℂ) ↦ v b) (e.repr_self a)
    simpa [lp.single_apply, Pi.single_apply, eq_comm] using h
  rw [DiscreteConvolution.NatLpOneAlgebra.toConv_apply, toAdd_ofAdd, diagLp_apply, hrep, hrep]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  · simp only [hij, ↓reduceIte, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_zero_apply]
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

omit [CompleteSpace H] in
private lemma summable_tensorDiagonalIncl (e : HilbertBasis ℕ ℂ H)
    (a : DiscreteConvolution.NatLpOneAlgebra) :
    Summable fun n : ℕ ↦ a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n) := by
  refine Summable.of_norm ?_
  have hnorm : (fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)‖) =
      fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖ := funext fun n ↦ by
    rw [norm_smul, norm_pureH, e.orthonormal.1 n, mul_one, mul_one]
  rw [hnorm]
  exact (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv a).comp_injective
    Multiplicative.ofAdd.injective

private def tensorDiagonalInclFun (e : HilbertBasis ℕ ℂ H) :
    DiscreteConvolution.NatLpOneAlgebra →ₗ[ℂ] TauCeti.CompletedProjectiveTensor ℂ H H where
  toFun a := ∑' n : ℕ, a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)
  map_add' a b := by
    have hsum : (fun n : ℕ ↦ (a + b).ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)) =
        fun n ↦ a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n) +
          b.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n) :=
      funext fun n ↦ by
        rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_add_apply, add_smul]
    rw [hsum]
    exact (summable_tensorDiagonalIncl e a).tsum_add (summable_tensorDiagonalIncl e b)
  map_smul' c a := by
    have hsum : (fun n : ℕ ↦ (c • a).ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)) =
        fun n ↦ c • (a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)) :=
      funext fun n ↦ by
        simp only [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply, mul_smul]
    rw [hsum, RingHom.id_apply]
    exact (summable_tensorDiagonalIncl e a).tsum_const_smul c

omit [CompleteSpace H] in
private lemma norm_tensorDiagonalInclFun_le (e : HilbertBasis ℕ ℂ H)
    (a : DiscreteConvolution.NatLpOneAlgebra) :
    ‖tensorDiagonalInclFun e a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]
  have hnorm_sum : Summable fun n : ℕ ↦
      ‖a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)‖ := by
    have h : (fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)‖) =
        fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖ := funext fun n ↦ by
      rw [norm_smul, norm_pureH, e.orthonormal.1 n, mul_one, mul_one]
    rw [h]
    exact (DiscreteConvolution.MonoidLpOneAlgebra.summable_norm_ofConv a).comp_injective
      Multiplicative.ofAdd.injective
  calc
    ‖∑' n : ℕ, a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)‖
        ≤ ∑' n : ℕ, ‖a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ, ‖a.ofConv (Multiplicative.ofAdd n)‖ := by
          refine tsum_congr fun n ↦ ?_
          rw [norm_smul, norm_pureH, e.orthonormal.1 n, mul_one, mul_one]
    _ = ‖a‖ := by
          let σ : ℕ ≃ Multiplicative ℕ :=
            ⟨Multiplicative.ofAdd, Multiplicative.toAdd, toAdd_ofAdd, ofAdd_toAdd⟩
          exact (σ.tsum_eq fun m ↦ ‖a.ofConv m‖).trans
            (DiscreteConvolution.MonoidLpOneAlgebra.tsum_norm_ofConv a)

/-- **Remark 3.11(2)**: The canonical isometric embedding
`ℓ¹(ℕ) →L[ℂ] H ⊗^γ H` of the tensor diagonal, sending `(aₙ)` to `∑' n, aₙ (eₙ ⊗ eₙ)`. -/
def tensorDiagonalIncl (e : HilbertBasis ℕ ℂ H) :
    DiscreteConvolution.NatLpOneAlgebra →L[ℂ] TauCeti.CompletedProjectiveTensor ℂ H H :=
  LinearMap.mkContinuous (tensorDiagonalInclFun e) 1 (norm_tensorDiagonalInclFun_le e)

omit [CompleteSpace H] in
theorem norm_tensorDiagonalIncl_le (e : HilbertBasis ℕ ℂ H) :
    ‖tensorDiagonalIncl e‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (norm_tensorDiagonalInclFun_le e)

omit [CompleteSpace H] in
@[simp, grind =]
theorem tensorDiagonalProj_incl (e : HilbertBasis ℕ ℂ H)
    (a : DiscreteConvolution.NatLpOneAlgebra) :
    tensorDiagonalProj e (tensorDiagonalIncl e a) = a := by
  have hbase : HasSum (fun n : ℕ ↦ a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n))
      (tensorDiagonalIncl e a) :=
    (summable_tensorDiagonalIncl e a).hasSum
  have hmap : HasSum (fun n : ℕ ↦ tensorDiagonalProj e
      (a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n)))
      (tensorDiagonalProj e (tensorDiagonalIncl e a)) :=
    hbase.map (tensorDiagonalProj e).toLinearMap.toAddMonoidHom
      (tensorDiagonalProj e).continuous
  have hterm : (fun n : ℕ ↦ tensorDiagonalProj e
      (a.ofConv (Multiplicative.ofAdd n) • pureH (e n) (e n))) =
      fun n : ℕ ↦ DiscreteConvolution.NatLpOneAlgebra.single n
        (a.ofConv (Multiplicative.ofAdd n)) := funext fun n ↦ by
    rw [map_smul, tensorDiagonalProj_basis]
    simp only [↓reduceIte, ← DiscreteConvolution.NatLpOneAlgebra.single_smul, mul_one]
  rw [hterm] at hmap
  exact hmap.unique (DiscreteConvolution.NatLpOneAlgebra.hasSum_single a)

omit [CompleteSpace H] in
theorem norm_tensorDiagonalIncl (e : HilbertBasis ℕ ℂ H)
    (a : DiscreteConvolution.NatLpOneAlgebra) :
    ‖tensorDiagonalIncl e a‖ = ‖a‖ := by
  refine le_antisymm ((norm_tensorDiagonalInclFun_le e a).trans_eq (one_mul _)) ?_
  calc
    ‖a‖ = ‖tensorDiagonalProj e (tensorDiagonalIncl e a)‖ := by rw [tensorDiagonalProj_incl]
    _ ≤ ‖tensorDiagonalProj e‖ * ‖tensorDiagonalIncl e a‖ :=
          (tensorDiagonalProj e).le_opNorm _
    _ ≤ 1 * ‖tensorDiagonalIncl e a‖ := by gcongr; exact norm_tensorDiagonalProj_le e
    _ = ‖tensorDiagonalIncl e a‖ := one_mul _

/-- The complementary closed subspace `Y = ker (tensorDiagonalProj e)` in `H ⊗^γ H`. -/
abbrev TensorDiagonalComplement (e : HilbertBasis ℕ ℂ H) :
    Submodule ℂ (TauCeti.CompletedProjectiveTensor ℂ H H) :=
  (tensorDiagonalProj e).ker

omit [CompleteSpace H] in
lemma isClosed_tensorDiagonalComplement (e : HilbertBasis ℕ ℂ H) :
    IsClosed (TensorDiagonalComplement e : Set (TauCeti.CompletedProjectiveTensor ℂ H H)) :=
  (tensorDiagonalProj e).isClosed_ker

instance instCompleteSpaceTensorDiagonalComplement (e : HilbertBasis ℕ ℂ H) :
    CompleteSpace (TensorDiagonalComplement e) :=
  (isClosed_tensorDiagonalComplement e).completeSpace_coe

end TensorDiagonalRemark

section TensorDiagonalMulDef

/-- Wrapper equipping `H ⊗^γ H` with the tensor-diagonal convolution product
`(a + y) • (b + z) = a ★ b` from Remark 3.11(2) of `arXiv:2108.13946v2`. -/
@[ext]
structure TensorDiagonalMulAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (_e : HilbertBasis ℕ ℂ H) where
  /-- The underlying completed projective tensor in `H ⊗^γ H`. -/
  toTensor : TauCeti.CompletedProjectiveTensor ℂ H H

end TensorDiagonalMulDef

section TensorDiagonalRemark

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

namespace TensorDiagonalMulAlgebra

section VectorSpace

variable {e : HilbertBasis ℕ ℂ H}

theorem toTensor_injective :
    Function.Injective
      (toTensor : TensorDiagonalMulAlgebra e → TauCeti.CompletedProjectiveTensor ℂ H H) :=
  fun _ _ ↦ TensorDiagonalMulAlgebra.ext

instance : Zero (TensorDiagonalMulAlgebra e) := ⟨⟨0⟩⟩
instance : Add (TensorDiagonalMulAlgebra e) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩
instance : Neg (TensorDiagonalMulAlgebra e) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩
instance : Sub (TensorDiagonalMulAlgebra e) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩
instance {R : Type*} [SMul R (TauCeti.CompletedProjectiveTensor ℂ H H)] :
    SMul R (TensorDiagonalMulAlgebra e) :=
  ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

@[simp, grind =] theorem toTensor_zero : (0 : TensorDiagonalMulAlgebra e).toTensor = 0 := rfl
@[simp, grind =] theorem toTensor_add (x y : TensorDiagonalMulAlgebra e) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl
@[simp, grind =] theorem toTensor_neg (x : TensorDiagonalMulAlgebra e) :
    (-x).toTensor = -x.toTensor := rfl
@[simp, grind =] theorem toTensor_sub (x y : TensorDiagonalMulAlgebra e) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl
@[simp, grind =] theorem toTensor_smul
    {R : Type*} [SMul R (TauCeti.CompletedProjectiveTensor ℂ H H)]
    (c : R) (x : TensorDiagonalMulAlgebra e) :
    (c • x).toTensor = c • x.toTensor := rfl

instance : AddCommGroup (TensorDiagonalMulAlgebra e) :=
  toTensor_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (TensorDiagonalMulAlgebra e) :=
  toTensor_injective.module ℂ
    { toFun := toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- The projective tensor norm on `TensorDiagonalMulAlgebra e`. -/
@[expose] def addGroupNorm : AddGroupNorm (TensorDiagonalMulAlgebra e) where
  toFun x := ‖x.toTensor‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.toTensor y.toTensor
  neg' x := norm_neg x.toTensor
  eq_zero_of_map_eq_zero' x hx := TensorDiagonalMulAlgebra.ext <| norm_eq_zero.mp hx

instance : NormedAddCommGroup (TensorDiagonalMulAlgebra e) :=
  addGroupNorm.toNormedAddCommGroup

@[simp, grind =] theorem norm_eq (x : TensorDiagonalMulAlgebra e) : ‖x‖ = ‖x.toTensor‖ := rfl

instance : NormedSpace ℂ (TensorDiagonalMulAlgebra e) where
  norm_smul_le c x := by rw [norm_eq, norm_eq, toTensor_smul]; exact norm_smul_le c _

/-- Linear isometric equivalence between `TensorDiagonalMulAlgebra e` and
`TauCeti.CompletedProjectiveTensor ℂ H H`. -/
@[expose] def toTensorEquiv :
    TensorDiagonalMulAlgebra e ≃ₗᵢ[ℂ] TauCeti.CompletedProjectiveTensor ℂ H H where
  toFun := toTensor; invFun := mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl; norm_map' _ := rfl

instance : CompleteSpace (TensorDiagonalMulAlgebra e) :=
  (completeSpace_congr (e := toTensorEquiv.toEquiv)
    toTensorEquiv.isometry.isUniformEmbedding).mpr inferInstance

end VectorSpace

section Algebra

variable {e : HilbertBasis ℕ ℂ H}

/-- Multiplication `(a + y) • (b + z) = a ★ b` on `TensorDiagonalMulAlgebra e`. -/
instance : Mul (TensorDiagonalMulAlgebra e) where
  mul x y := ⟨tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor *
    tensorDiagonalProj e y.toTensor)⟩

theorem mul_def (x y : TensorDiagonalMulAlgebra e) :
    x * y = ⟨tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor *
      tensorDiagonalProj e y.toTensor)⟩ := rfl

@[simp, grind =] theorem toTensor_mul (x y : TensorDiagonalMulAlgebra e) :
    (x * y).toTensor = tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor *
      tensorDiagonalProj e y.toTensor) := rfl

instance : NonUnitalCommRing (TensorDiagonalMulAlgebra e) where
  mul_assoc x y z := TensorDiagonalMulAlgebra.ext <| by
    simp only [toTensor_mul, tensorDiagonalProj_incl, mul_assoc]
  mul_comm x y := TensorDiagonalMulAlgebra.ext <| by
    simp only [toTensor_mul, mul_comm]
  left_distrib x y z := TensorDiagonalMulAlgebra.ext <| by
    simp only [toTensor_mul, toTensor_add, map_add, mul_add]
  right_distrib x y z := TensorDiagonalMulAlgebra.ext <| by
    simp only [toTensor_mul, toTensor_add, map_add, add_mul]
  zero_mul x := TensorDiagonalMulAlgebra.ext <| by simp [toTensor_mul]
  mul_zero x := TensorDiagonalMulAlgebra.ext <| by simp [toTensor_mul]

instance : IsScalarTower ℂ (TensorDiagonalMulAlgebra e) (TensorDiagonalMulAlgebra e) where
  smul_assoc c x y := TensorDiagonalMulAlgebra.ext <| by
    simp only [smul_eq_mul, toTensor_mul, toTensor_smul, map_smul, smul_mul_assoc]

instance : SMulCommClass ℂ (TensorDiagonalMulAlgebra e) (TensorDiagonalMulAlgebra e) where
  smul_comm c x y := TensorDiagonalMulAlgebra.ext <| by
    simp only [smul_eq_mul, toTensor_mul, toTensor_smul, map_smul, mul_smul_comm]

instance : NonUnitalNormedCommRing (TensorDiagonalMulAlgebra e) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le x y := by
    rw [norm_eq, toTensor_mul, norm_tensorDiagonalIncl]
    calc
      ‖tensorDiagonalProj e x.toTensor * tensorDiagonalProj e y.toTensor‖
          ≤ ‖tensorDiagonalProj e x.toTensor‖ * ‖tensorDiagonalProj e y.toTensor‖ :=
            norm_mul_le _ _
      _ ≤ (‖tensorDiagonalProj e‖ * ‖x.toTensor‖) *
            (‖tensorDiagonalProj e‖ * ‖y.toTensor‖) := by
          gcongr <;> exact (tensorDiagonalProj e).le_opNorm _
      _ ≤ (1 * ‖x.toTensor‖) * (1 * ‖y.toTensor‖) := by
          gcongr <;> exact norm_tensorDiagonalProj_le e
      _ = ‖x‖ * ‖y‖ := by simp [norm_eq]

end Algebra

end TensorDiagonalMulAlgebra

/-- **Remark 3.11(2)**: Explicit topological Banach algebra isomorphism
`X = H ⊗^γ H ≃L[ℂ] ℓ¹(ℕ) ⊕₁ Y`, where `Y = TensorDiagonalComplement e` is the closed
complement of the tensor diagonal and multiplication is `(a, y) • (b, z) = (a ★ b, 0)`. -/
def tensorDiagonalEquiv (e : HilbertBasis ℕ ℂ H) :
    TensorDiagonalMulAlgebra e ≃L[ℂ]
      ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e) :=
  let fwdFun : TensorDiagonalMulAlgebra e →ₗ[ℂ]
      ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e) :=
    { toFun x := ZeroRightDirectSum.mkPair (tensorDiagonalProj e x.toTensor)
        ⟨x.toTensor - tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor), by
          change tensorDiagonalProj e _ = 0
          rw [map_sub, tensorDiagonalProj_incl, sub_self]⟩
      map_add' x y := ZeroRightDirectSum.ext_pair (by simp) (Subtype.ext <| by simp; abel)
      map_smul' c x := ZeroRightDirectSum.ext_pair (by simp) (Subtype.ext <| by simp; module) }
  let fwd : TensorDiagonalMulAlgebra e →L[ℂ]
      ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e) :=
    LinearMap.mkContinuous fwdFun 3 fun x ↦ by
      rw [ZeroRightDirectSum.norm_eq]
      have hp : ‖tensorDiagonalProj e x.toTensor‖ ≤ ‖x‖ := by
        calc
          ‖tensorDiagonalProj e x.toTensor‖ ≤ ‖tensorDiagonalProj e‖ * ‖x.toTensor‖ :=
            (tensorDiagonalProj e).le_opNorm _
          _ ≤ 1 * ‖x‖ := by
            gcongr
            · exact norm_tensorDiagonalProj_le e
            · exact le_rfl
          _ = ‖x‖ := one_mul _
      have hi : ‖tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)‖ ≤ ‖x‖ := by
        rw [norm_tensorDiagonalIncl]
        exact hp
      have hy : ‖x.toTensor - tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)‖ ≤
          2 * ‖x‖ := by
        calc
          ‖x.toTensor - tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)‖
              ≤ ‖x.toTensor‖ + ‖tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)‖ :=
                norm_sub_le _ _
          _ ≤ ‖x‖ + ‖x‖ := by gcongr; exact le_rfl
          _ = 2 * ‖x‖ := by ring
      change ‖tensorDiagonalProj e x.toTensor‖ +
          ‖x.toTensor - tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)‖ ≤ 3 * ‖x‖
      linarith
  let invFun :
      ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e) →ₗ[ℂ]
        TensorDiagonalMulAlgebra e :=
    { toFun p := ⟨tensorDiagonalIncl e p.fst + p.snd.1⟩
      map_add' p q := TensorDiagonalMulAlgebra.ext <| by simp [add_add_add_comm]
      map_smul' c p := TensorDiagonalMulAlgebra.ext <| by simp [smul_add] }
  let inv :
      ZeroRightDirectSum DiscreteConvolution.NatLpOneAlgebra (TensorDiagonalComplement e) →L[ℂ]
        TensorDiagonalMulAlgebra e :=
    LinearMap.mkContinuous invFun 1 fun p ↦ by
      rw [one_mul, ZeroRightDirectSum.norm_eq]
      change ‖tensorDiagonalIncl e p.fst + p.snd.1‖ ≤ ‖p.fst‖ + ‖p.snd.1‖
      calc
        ‖tensorDiagonalIncl e p.fst + p.snd.1‖
            ≤ ‖tensorDiagonalIncl e p.fst‖ + ‖p.snd.1‖ := norm_add_le _ _
        _ = ‖p.fst‖ + ‖p.snd.1‖ := by rw [norm_tensorDiagonalIncl]
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun x ↦ TensorDiagonalMulAlgebra.ext <| by
      change tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor) +
        (x.toTensor - tensorDiagonalIncl e (tensorDiagonalProj e x.toTensor)) = x.toTensor
      abel)
    (fun p ↦ ZeroRightDirectSum.ext_pair
      (by
        change tensorDiagonalProj e (tensorDiagonalIncl e p.fst + p.snd.1) = p.fst
        have hp : tensorDiagonalProj e p.snd.1 = 0 := p.snd.2
        rw [map_add, tensorDiagonalProj_incl, hp, add_zero])
      (Subtype.ext <| by
        have hp : tensorDiagonalProj e p.snd.1 = 0 := p.snd.2
        change (tensorDiagonalIncl e p.fst + p.snd.1) -
          tensorDiagonalIncl e (tensorDiagonalProj e (tensorDiagonalIncl e p.fst + p.snd.1)) =
          p.snd.1
        rw [map_add, tensorDiagonalProj_incl, hp, add_zero]
        abel))

theorem tensorDiagonalEquiv_mul (e : HilbertBasis ℕ ℂ H)
    (x y : TensorDiagonalMulAlgebra e) :
    tensorDiagonalEquiv e (x * y) = tensorDiagonalEquiv e x * tensorDiagonalEquiv e y := by
  refine ZeroRightDirectSum.ext_pair ?_ (Subtype.ext ?_)
  · change tensorDiagonalProj e (x * y).toTensor =
      tensorDiagonalProj e x.toTensor * tensorDiagonalProj e y.toTensor
    rw [TensorDiagonalMulAlgebra.toTensor_mul, tensorDiagonalProj_incl]
  · change (x * y).toTensor - tensorDiagonalIncl e (tensorDiagonalProj e (x * y).toTensor) = 0
    rw [TensorDiagonalMulAlgebra.toTensor_mul, tensorDiagonalProj_incl, sub_self]

private def shiftRightL2 (e : HilbertBasis ℕ ℂ H) (y : H) : ℓ²(ℕ, ℂ) :=
  ⟨fun n ↦ e.repr y (n + 1), by
    change Memℓp (fun n ↦ e.repr y (n + 1)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact ((lp.memℓp (e.repr y)).summable (by norm_num)).comp_injective Nat.succ_injective⟩

omit [CompleteSpace H] in
private lemma norm_shiftRightL2_le (e : HilbertBasis ℕ ℂ H) (y : H) :
    ‖shiftRightL2 e y‖ ≤ ‖y‖ := by
  rw [← e.repr.norm_map y, lp.norm_eq_tsum_rpow (by norm_num),
    lp.norm_eq_tsum_rpow (by norm_num)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  have hsum_y : Summable fun n : ℕ ↦ ‖e.repr y n‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp (e.repr y)).summable (by norm_num)
  calc
    ∑' n : ℕ, ‖shiftRightL2 e y n‖ ^ (2 : ℝ≥0∞).toReal
        = ∑' n : ℕ, ‖e.repr y (n + 1)‖ ^ (2 : ℝ≥0∞).toReal := rfl
    _ ≤ ∑' n : ℕ, ‖e.repr y n‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [← Summable.sum_add_tsum_nat_add 1 hsum_y]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)

omit [CompleteSpace H] in
private lemma summable_shiftRightProd (e : HilbertBasis ℕ ℂ H) (x y : H) :
    Summable fun n : ℕ ↦ e.repr x n * e.repr y (n + 1) := by
  have h := lp.summable_mul (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (e.repr x) (shiftRightL2 e y)
  have h' : Summable fun n : ℕ ↦ ‖e.repr x n * e.repr y (n + 1)‖ :=
    h.congr fun n ↦ by rw [norm_mul]; rfl
  exact h'.of_norm

omit [CompleteSpace H] in
private lemma norm_tsum_shiftRightProd_le (e : HilbertBasis ℕ ℂ H) (x y : H) :
    ‖∑' n : ℕ, e.repr x n * e.repr y (n + 1)‖ ≤ ‖x‖ * ‖y‖ := by
  have hsum : Summable fun n : ℕ ↦ ‖e.repr x n * shiftRightL2 e y n‖ := by
    have h := lp.summable_mul (p := 2) (q := 2)
      (by norm_num [Real.holderConjugate_iff]) (e.repr x) (shiftRightL2 e y)
    simpa only [norm_mul] using h
  have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (e.repr x) (shiftRightL2 e y)
  calc
    ‖∑' n : ℕ, e.repr x n * e.repr y (n + 1)‖
        ≤ ∑' n : ℕ, ‖e.repr x n * shiftRightL2 e y n‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' n : ℕ, ‖e.repr x n‖ * ‖shiftRightL2 e y n‖ := by simp_rw [norm_mul]
    _ ≤ ‖e.repr x‖ * ‖shiftRightL2 e y‖ := hle
    _ ≤ ‖x‖ * ‖y‖ := by
          rw [e.repr.norm_map]
          gcongr
          exact norm_shiftRightL2_le e y

private def offDiagShiftMap (e : HilbertBasis ℕ ℂ H) (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun y := ∑' n : ℕ, e.repr x n * e.repr y (n + 1)
      map_add' y₁ y₂ := by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_shiftRightProd e x y₁).tsum_add (summable_shiftRightProd e x y₂)
      map_smul' c y := by
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun n : ℕ ↦ e.repr x n * (c * e.repr y (n + 1))) =
            fun n : ℕ ↦ c * (e.repr x n * e.repr y (n + 1)) := funext fun n ↦ by ring
        rw [hmul, tsum_mul_left] }
    ‖x‖ (norm_tsum_shiftRightProd_le e x)

omit [CompleteSpace H] in
private lemma offDiagShiftMap_apply (e : HilbertBasis ℕ ℂ H) (x y : H) :
    offDiagShiftMap e x y = ∑' n : ℕ, e.repr x n * e.repr y (n + 1) := rfl

omit [CompleteSpace H] in
private lemma norm_offDiagShiftMap_le (e : HilbertBasis ℕ ℂ H) (x : H) :
    ‖offDiagShiftMap e x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (norm_tsum_shiftRightProd_le e x)

private def offDiagShiftFunctional (e : HilbertBasis ℕ ℂ H) :
    StrongDual ℂ (TauCeti.CompletedProjectiveTensor ℂ H H) :=
  TauCeti.CompletedProjectiveTensor.dualEquiv ℂ H H <|
    LinearMap.mkContinuous
      { toFun := offDiagShiftMap e
        map_add' x₁ x₂ := by
          ext y
          simp only [add_apply, offDiagShiftMap_apply,
            map_add, lp.coeFn_add, Pi.add_apply, add_mul]
          exact (summable_shiftRightProd e x₁ y).tsum_add (summable_shiftRightProd e x₂ y)
        map_smul' c x := by
          ext y
          simp only [RingHom.id_apply, smul_apply, offDiagShiftMap_apply,
            map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left] }
      1 (norm_offDiagShiftMap_le e)

omit [CompleteSpace H] in
private lemma offDiagShiftFunctional_pure_basis (e : HilbertBasis ℕ ℂ H) (m : ℕ) :
    offDiagShiftFunctional e (pureH (e m) (e (m + 1))) = 1 := by
  simp only [offDiagShiftFunctional, TauCeti.CompletedProjectiveTensor.dualEquiv_apply_coe_tmul,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, offDiagShiftMap_apply]
  have hrep : ∀ a b : ℕ, e.repr (e a) b = if a = b then 1 else 0 := fun a b ↦ by
    have h := congrArg (fun v : ℓ²(ℕ, ℂ) ↦ v b) (e.repr_self a)
    simpa [lp.single_apply, Pi.single_apply, eq_comm] using h
  simp_rw [hrep]
  rw [tsum_eq_single m]
  · simp
  · intro n hn; simp [hn.symm]

omit [CompleteSpace H] in
private lemma norm_coord_mul_le (e : HilbertBasis ℕ ℂ H) (k l : ℕ) (x y : H) :
    ‖e.repr x k * e.repr y l‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : ‖e.repr x k‖ ≤ ‖x‖ :=
    (lp.norm_apply_le_norm (by norm_num) (e.repr x) k).trans_eq (e.repr.norm_map x)
  have hy : ‖e.repr y l‖ ≤ ‖y‖ :=
    (lp.norm_apply_le_norm (by norm_num) (e.repr y) l).trans_eq (e.repr.norm_map y)
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)

private def coordMap (e : HilbertBasis ℕ ℂ H) (k l : ℕ) (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun y := e.repr x k * e.repr y l
      map_add' y₁ y₂ := by simp [mul_add]
      map_smul' c y := by
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    ‖x‖ (norm_coord_mul_le e k l x)

omit [CompleteSpace H] in
private lemma coordMap_apply (e : HilbertBasis ℕ ℂ H) (k l : ℕ) (x y : H) :
    coordMap e k l x y = e.repr x k * e.repr y l := rfl

omit [CompleteSpace H] in
private lemma norm_coordMap_le (e : HilbertBasis ℕ ℂ H) (k l : ℕ) (x : H) :
    ‖coordMap e k l x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) (norm_coord_mul_le e k l x)

private def coordFunctional (e : HilbertBasis ℕ ℂ H) (k l : ℕ) :
    StrongDual ℂ (TauCeti.CompletedProjectiveTensor ℂ H H) :=
  TauCeti.CompletedProjectiveTensor.dualEquiv ℂ H H <|
    LinearMap.mkContinuous
      { toFun := coordMap e k l
        map_add' x₁ x₂ := by ext y; simp [coordMap_apply, add_mul]
        map_smul' c x := by
          ext y
          simp only [RingHom.id_apply, smul_apply, coordMap_apply,
            map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          ring }
      1 (norm_coordMap_le e k l)

omit [CompleteSpace H] in
private lemma coordFunctional_pure (e : HilbertBasis ℕ ℂ H) (k l : ℕ) (x y : H) :
    coordFunctional e k l (pureH x y) = e.repr x k * e.repr y l := by
  simp [coordFunctional, coordMap_apply]

private lemma coordFunctional_eq_conj_theta (e : HilbertBasis ℕ ℂ H)
    (u : TauCeti.CompletedProjectiveTensor ℂ H H) (k l : ℕ) :
    coordFunctional e k l u =
      starRingEnd ℂ
        (((OperatorIdeal.projectiveTensorConjEquivTraceClassDual ℂ H H u).toContinuousLinearMap
          (e k)).toStrongDual (e l)) := by
  let θ := OperatorIdeal.projectiveTensorConjEquivTraceClassDual ℂ H H
  obtain ⟨x, y, hu, -, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hL : HasSum (fun r ↦ coordFunctional e k l (pureH (x r) (y r)))
      (coordFunctional e k l u) :=
    hu.map (coordFunctional e k l).toLinearMap.toAddMonoidHom (coordFunctional e k l).continuous
  let g : TauCeti.CompletedProjectiveTensor ℂ H H →+ ℂ :=
    { toFun v := ((θ v).toContinuousLinearMap (e k)).toStrongDual (e l)
      map_zero' := by simp
      map_add' v₁ v₂ := by simp }
  have hcont_g : Continuous g := by
    have h1 : Continuous (fun v : TauCeti.CompletedProjectiveTensor ℂ H H ↦ θ v) := θ.continuous
    have h2 : Continuous (fun T : TraceClassOp ℂ H (ContinuousLinearMap.HilbertDual ℂ H) ↦
        T.toContinuousLinearMap) := by
      have hL' := (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H
          (ContinuousLinearMap.HilbertDual ℂ H))).continuous
      exact hL'.congr fun T ↦ TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply T
    have h3 : Continuous (fun T : H →L[ℂ] ContinuousLinearMap.HilbertDual ℂ H ↦ T (e k)) :=
      (ContinuousLinearMap.apply ℂ _ (e k)).continuous
    have h4 : Continuous (fun f : ContinuousLinearMap.HilbertDual ℂ H ↦ f.toStrongDual (e l)) :=
      ((ContinuousLinearMap.apply ℂ ℂ (e l)).continuous.comp
        ContinuousLinearMap.HilbertDual.toStrongDualEquiv.continuous).congr fun _ ↦ by simp
    exact h4.comp (h3.comp (h2.comp h1))
  have hR : HasSum (fun r ↦ starRingEnd ℂ
      (((θ (pureH (x r) (y r))).toContinuousLinearMap (e k)).toStrongDual (e l)))
      (starRingEnd ℂ (((θ u).toContinuousLinearMap (e k)).toStrongDual (e l))) :=
    (hu.map g hcont_g).map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
  have hterm : ∀ r, coordFunctional e k l (pureH (x r) (y r)) =
      starRingEnd ℂ
        (((θ (pureH (x r) (y r))).toContinuousLinearMap (e k)).toStrongDual (e l)) := fun r ↦ by
    rw [coordFunctional_pure,
      show (((θ (pureH (x r) (y r))).toContinuousLinearMap (e k)).toStrongDual (e l)) =
        ⟪x r, e k⟫_ℂ * ⟪y r, e l⟫_ℂ from
        OperatorIdeal.projectiveTensorConjEquivTraceClassDual_coe_tmul_apply _ _ _ _,
      map_mul, inner_conj_symm, inner_conj_symm, e.repr_apply_apply, e.repr_apply_apply]
  simp_rw [hterm] at hL
  exact hL.unique hR

private lemma eq_zero_of_forall_coordFunctional_eq_zero (e : HilbertBasis ℕ ℂ H)
    {u : TauCeti.CompletedProjectiveTensor ℂ H H}
    (hu : ∀ k l : ℕ, coordFunctional e k l u = 0) :
    u = 0 := by
  let θ := OperatorIdeal.projectiveTensorConjEquivTraceClassDual ℂ H H
  apply θ.injective
  rw [map_zero]
  apply TauCeti.OperatorGauge.Carrier.ext
  refine ContinuousLinearMap.ext fun z ↦ ?_
  apply ContinuousLinearMap.HilbertDual.ext
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hbasis : ∀ k l : ℕ,
      ((θ u).toContinuousLinearMap (e k)).toStrongDual (e l) = 0 := fun k l ↦ by
    have hk := hu k l
    rw [coordFunctional_eq_conj_theta] at hk
    exact star_eq_zero.mp hk
  have hzw : ∀ k : ℕ, ((θ u).toContinuousLinearMap (e k)).toStrongDual w = 0 := fun k ↦ by
    let φ : H →L[ℂ] ℂ := ((θ u).toContinuousLinearMap (e k)).toStrongDual
    have hsum := (e.hasSum_repr w).map φ.toLinearMap.toAddMonoidHom φ.continuous
    have hzero : HasSum (fun l ↦ φ (e.repr w l • e l)) 0 := by
      have h0 : (fun l ↦ φ (e.repr w l • e l)) = fun _ ↦ 0 := funext fun l ↦ by
        rw [map_smul, show φ (e l) = 0 from hbasis k l, smul_zero]
      rw [h0]
      exact hasSum_zero
    exact hsum.unique hzero
  have hfull : HasSum (fun k ↦ ((θ u).toContinuousLinearMap (e.repr z k • e k)).toStrongDual w)
      (((θ u).toContinuousLinearMap z).toStrongDual w) := by
    let eD : ContinuousLinearMap.HilbertDual ℂ H ≃ₗᵢ[ℂ] StrongDual ℂ H :=
      ContinuousLinearMap.HilbertDual.toStrongDualEquiv
    let L : H →L[ℂ] ℂ :=
      ((ContinuousLinearMap.apply ℂ ℂ w).comp
        (eD.toContinuousLinearEquiv :
          ContinuousLinearMap.HilbertDual ℂ H →L[ℂ] StrongDual ℂ H)).comp
        (θ u).toContinuousLinearMap
    have h := (e.hasSum_repr z).map L.toLinearMap.toAddMonoidHom L.continuous
    have hL : ∀ x, L x = ((θ u).toContinuousLinearMap x).toStrongDual w := fun x ↦ by
      simp [L, eD]
    simpa [Function.comp_def, hL] using h
  have hzero : HasSum (fun k ↦ ((θ u).toContinuousLinearMap (e.repr z k • e k)).toStrongDual w)
      0 := by
    have h0 : (fun k ↦ ((θ u).toContinuousLinearMap (e.repr z k • e k)).toStrongDual w) =
        fun _ ↦ 0 := funext fun k ↦ by
      rw [map_smul, ContinuousLinearMap.HilbertDual.toStrongDual_smul, smul_apply, hzw k,
        smul_zero]
    rw [h0]
    exact hasSum_zero
  exact hfull.unique hzero

/-- **Remark 3.11(2)**: The closed complement `Y = TensorDiagonalComplement e` in
`H ⊗^γ H` is non-reflexive (witnessed by a weak*-limit of off-diagonal tensors `eₙ ⊗ eₙ₊₁`). -/
theorem tensorDiagonalComplement_not_reflexive (e : HilbertBasis ℕ ℂ H) :
    ∃ Ψ : StrongDual ℂ (StrongDual ℂ (TensorDiagonalComplement e)),
      Ψ ∉ (inclusionInDoubleDual ℂ (TensorDiagonalComplement e)).range := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU_top : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let w : ℕ → TensorDiagonalComplement e := fun n ↦
    ⟨pureH (e n) (e (n + 1)), by
      change tensorDiagonalProj e (pureH (e n) (e (n + 1))) = 0
      rw [tensorDiagonalProj_basis]
      simp⟩
  have hw_norm : ∀ n, ‖inclusionInDoubleDual ℂ (TensorDiagonalComplement e) (w n)‖ ≤ 1 :=
    fun n ↦ by
      calc
        ‖inclusionInDoubleDual ℂ (TensorDiagonalComplement e) (w n)‖
            ≤ ‖inclusionInDoubleDual ℂ (TensorDiagonalComplement e)‖ * ‖w n‖ :=
              (inclusionInDoubleDual ℂ (TensorDiagonalComplement e)).le_opNorm (w n)
        _ ≤ 1 * 1 := by
              gcongr
              · exact inclusionInDoubleDual_norm_le ℂ (TensorDiagonalComplement e)
              · change ‖pureH (e n) (e (n + 1))‖ ≤ 1
                rw [norm_pureH, e.orthonormal.1 n, e.orthonormal.1 (n + 1), mul_one]
        _ = 1 := one_mul 1
  obtain ⟨Ψ, ⟨_, hΨt⟩, _⟩ := exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ inclusionInDoubleDual ℂ (TensorDiagonalComplement e) (w n)) 1 hw_norm
  refine ⟨Ψ, ?_⟩
  rintro ⟨y, hy⟩
  have hΨ_eval : ∀ f : StrongDual ℂ (TensorDiagonalComplement e),
      Tendsto (fun n ↦ f (w n)) U (𝓝 (Ψ f)) := fun f ↦ by
    have hev := ((WeakDual.eval_continuous f).tendsto (StrongDual.toWeakDual Ψ)).comp hΨt
    simpa [Function.comp_def, dual_def] using hev
  have hy_zero : y = 0 := Subtype.ext <| eq_zero_of_forall_coordFunctional_eq_zero e fun k l ↦ by
    let fk : StrongDual ℂ (TensorDiagonalComplement e) :=
      (coordFunctional e k l).comp (TensorDiagonalComplement e).subtypeL
    have hlim := hΨ_eval fk
    have hco : ∀ᶠ n in U, fk (w n) = 0 := by
      refine hU_top (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
      change coordFunctional e k l (pureH (e n) (e (n + 1))) = 0
      rw [coordFunctional_pure]
      have hrep : e.repr (e n) k = 0 := by
        have h := congrArg (fun v : ℓ²(ℕ, ℂ) ↦ v k) (e.repr_self n)
        have hkn : k ≠ n := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn)
        simpa [lp.single_apply, Pi.single_apply, hkn] using h
      rw [hrep, zero_mul]
    have h0 : Tendsto (fun n ↦ fk (w n)) U (𝓝 0) :=
      tendsto_const_nhds.congr' (hco.mono fun _ h ↦ h.symm)
    have hΨ0 : Ψ fk = 0 := tendsto_nhds_unique hlim h0
    rw [← hy] at hΨ0
    simpa [fk, dual_def] using hΨ0
  have hΨ_zero : Ψ = 0 := by rw [← hy, hy_zero, map_zero]
  let η : StrongDual ℂ (TensorDiagonalComplement e) :=
    (offDiagShiftFunctional e).comp (TensorDiagonalComplement e).subtypeL
  have hη_lim := hΨ_eval η
  have hconst : (fun n ↦ η (w n)) = fun _ ↦ (1 : ℂ) := funext fun n ↦
    offDiagShiftFunctional_pure_basis e n
  rw [hconst, hΨ_zero, zero_apply] at hη_lim
  exact zero_ne_one (tendsto_nhds_unique hη_lim tendsto_const_nhds)

/-- **Remark 3.11(2), part 1**: The commutative Banach algebra
`TensorDiagonalMulAlgebra e` on `H ⊗^γ H` is **not** Arens regular. -/
theorem not_isArensRegular_tensorDiagonalMulAlgebra (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (TensorDiagonalMulAlgebra e) := by
  rw [isArensRegular_iff_of_equiv (tensorDiagonalEquiv e) (tensorDiagonalEquiv_mul e)]
  exact ZeroRightDirectSum.not_isArensRegular_of_not_isArensRegular_left
    (DiscreteConvolution.MonoidLpOneAlgebra.not_isArensRegular_multiplicative_nat ℂ)

/-- **Remark 3.11(2), part 2**: The commutative Banach algebra
`TensorDiagonalMulAlgebra e` on `H ⊗^γ H` is **not** strongly Arens irregular. -/
theorem not_isStronglyArensIrregular_tensorDiagonalMulAlgebra (e : HilbertBasis ℕ ℂ H) :
    ¬ IsStronglyArensIrregular ℂ (TensorDiagonalMulAlgebra e) := by
  rw [isStronglyArensIrregular_iff_of_equiv (tensorDiagonalEquiv e) (tensorDiagonalEquiv_mul e)]
  exact ZeroRightDirectSum.not_isStronglyArensIrregular_of_not_reflexive_right
    (tensorDiagonalComplement_not_reflexive e)

/-- **Remark 3.11(2) (Concrete Headline Result)**: With the tensor-diagonal convolution product
`(a + y) • (b + z) = a ★ b`, `X = H ⊗^γ H = ℓ¹(ℕ) ⊕ Y` is a commutative Banach algebra that is
neither Arens regular nor strongly Arens irregular. -/
theorem not_isArensRegular_and_not_isStronglyArensIrregular_tensorDiagonalMulAlgebra
    (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (TensorDiagonalMulAlgebra e) ∧
      ¬ IsStronglyArensIrregular ℂ (TensorDiagonalMulAlgebra e) :=
  ⟨not_isArensRegular_tensorDiagonalMulAlgebra e,
    not_isStronglyArensIrregular_tensorDiagonalMulAlgebra e⟩

/-- **Remark 3.11(2) on `ℓ²(ℕ) ⊗^γ ℓ²(ℕ)`**: Specialization to the concrete Hilbert space
`H = ℓ²(ℕ, ℂ)` with its standard orthonormal basis. -/
theorem not_isArensRegular_and_not_isStronglyArensIrregular_l2TensorDiagonal :
    let e : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
    ¬ IsArensRegular ℂ (TensorDiagonalMulAlgebra e) ∧
      ¬ IsStronglyArensIrregular ℂ (TensorDiagonalMulAlgebra e) :=
  not_isArensRegular_and_not_isStronglyArensIrregular_tensorDiagonalMulAlgebra default

private def entrywiseDualEquiv (e : HilbertBasis ℕ ℂ H) : H ≃ₗᵢ[ℂ] StrongDual ℂ H :=
  let conjH : H ≃ₗᵢ⋆[ℂ] H :=
    { toFun x := e.repr.symm (star (e.repr x))
      invFun x := e.repr.symm (star (e.repr x))
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      left_inv _ := by simp
      right_inv _ := by simp
      norm_map' _ := by simp }
  conjH.trans (InnerProductSpace.toDual ℂ H)

/-- Canonical $\mathbb{C}$-linear isometric equivalence between `TensorDiagonalMulAlgebra e`
(i.e. $H \otimes^\gamma H$) and the trace-class predual `TraceClassOp ℂ H H` of $B(H)$,
matching the remark that $S_1(\ell^2) \cong \ell^2 \otimes^\gamma \ell^2$ carries this second
Banach algebra structure. -/
def tensorDiagonalMulAlgebraEquivTraceClass (e : HilbertBasis ℕ ℂ H) :
    TensorDiagonalMulAlgebra e ≃ₗᵢ[ℂ] TraceClassOp ℂ H H :=
  (TensorDiagonalMulAlgebra.toTensorEquiv.trans
    (TauCeti.CompletedProjectiveTensor.mapIsometryEquiv
      (entrywiseDualEquiv e) (LinearIsometryEquiv.refl ℂ H))).trans
    (OperatorIdeal.projectiveTensorDualEquivTraceClass ℂ H H)

end TensorDiagonalRemark

end Papers.arxiv_2108_13946
