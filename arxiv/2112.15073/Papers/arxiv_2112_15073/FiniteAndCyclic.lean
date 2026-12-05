module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.GeneralProperties
public import Papers.arxiv_2112_15073.CompactAndMultiplication
public import Papers.arxiv_2112_15073.QuantumEntropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Finite-Dimensional Spaces, Subspace Dimension, Cyclic Actions, and Finite Quantum Entropy

This module formalizes Sections 3.3 and 3.4 of Dmitry Treschev's paper on the `μ`-norm, together
with the positive finite-dimensional quantum entropy identities from Section 1:

* The uniform probability measure `uniformCountMeasure J` on `Fin J`, the normalized orthonormal
  basis `basisVec J` of `L²(Fin J, uniformCountMeasure J)`, and the operator matrix
  `opMatrix J W`.
* **Lemma (`lem:finite`)**: for any operator `W` on `L²(Fin J, uniformCountMeasure J)`,
  `‖W‖_μ² = J⁻¹ ∑ j k, |W_{kj}|²`, and `‖W U‖_μ = ‖W‖_μ` for every unitary `U`.
* **Lemma (`lem:subspace`)**: `dim_μ(H) = 0` for finite-dimensional `H` when `μ` is atomless,
  `dim_μ(range π_X) = μ(X)`, and `dim_μ(H) = dim(H) / J` on the uniform `J`-point space.
* **Lemma (`lem:cyclic`)**: for an almost-free `ZMod q`-action by measure-preserving
  automorphisms, the Koopman eigenspaces `eigenspace μ F hF n` are pairwise orthogonal, sum to
  `L²(X, μ)` via the spectral projectors `π_{H_n}`, and satisfy `dim_μ(H_n) = q⁻¹`.
* **Finite-dimensional quantum entropy (`\label{h(finite)}`)**: exact evaluation of
  `quantumPartitionEntropyStep` and `quantumPartitionEntropy` on `atomicPartition J` for any
  unitary `U`, and vanishing of `quantumEntropy` for permutation unitaries `U_σ`.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 3.3 (`subsec:finite`), `lem:finite` (`\label{finest+}`, `\label{finest++}`).
* Section 3.4, `lem:subspace` and `lem:cyclic` (`\label{pi_Hn}`).
* Section 1 (`sec:intro`), positive atomic-partition and permutation cases of `\label{h(finite)}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set ContinuousLinearMap Filter
open scoped ENNReal ComplexInnerProductSpace Matrix Topology

section UniformFiniteSpace

/-- Uniform probability measure on `Fin J` assigning mass `J⁻¹` to each point. -/
def uniformCountMeasure (J : ℕ) : Measure (Fin J) :=
  ((J : ℝ≥0∞)⁻¹) • Measure.count

theorem uniformCountMeasure_def (J : ℕ) :
    uniformCountMeasure J = ((J : ℝ≥0∞)⁻¹) • Measure.count := by
  rw [uniformCountMeasure]

@[simp]
theorem uniformCountMeasure_apply (J : ℕ) (s : Set (Fin J)) :
    uniformCountMeasure J s = (J : ℝ≥0∞)⁻¹ * s.encard := by
  rw [uniformCountMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply MeasurableSet.of_discrete]

theorem uniformCountMeasure_singleton (J : ℕ) (j : Fin J) :
    uniformCountMeasure J {j} = (J : ℝ≥0∞)⁻¹ := by
  simp

@[simp]
theorem uniformCountMeasure_real_singleton (J : ℕ) (j : Fin J) :
    (uniformCountMeasure J).real {j} = (J : ℝ)⁻¹ := by
  rw [measureReal_def, uniformCountMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem uniformCountMeasure_real_apply (J : ℕ) (s : Set (Fin J)) :
    (uniformCountMeasure J).real s = (J : ℝ)⁻¹ * (s.ncard : ℝ) := by
  rw [measureReal_def, uniformCountMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← (Set.toFinite s).cast_ncard_eq]
  congr 1

instance instIsProbabilityMeasureUniformCountMeasure (J : ℕ) [NeZero J] :
    IsProbabilityMeasure (uniformCountMeasure J) where
  measure_univ := by
    have hJ0 : (J : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
    have hJtop : (J : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top J
    rw [uniformCountMeasure_apply]
    simp [ENNReal.inv_mul_cancel hJ0 hJtop]

/-- Almost-everywhere equality under `uniformCountMeasure J` is pointwise equality on `Fin J`. -/
theorem ae_eq_uniformCountMeasure_iff {α : Type*} (J : ℕ) {f g : Fin J → α} :
    f =ᵐ[uniformCountMeasure J] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ Filter.EventuallyEq.rfl⟩
  by_contra hne
  have hzero : uniformCountMeasure J {x | f x ≠ g x} = 0 := MeasureTheory.ae_iff.1 h
  have hpos : 0 < uniformCountMeasure J {j} := by
    rw [uniformCountMeasure_singleton]
    exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top J)
  have hle : uniformCountMeasure J {j} ≤ uniformCountMeasure J {x | f x ≠ g x} :=
    measure_mono (Set.singleton_subset_iff.2 hne)
  rw [hzero] at hle
  exact hpos.not_ge hle

/-- Normalized basis vector `e_j = √J · 1_{j}` in `L²(Fin J, uniformCountMeasure J)`. -/
def basisVec (J : ℕ) [NeZero J] (j : Fin J) : Lp ℂ 2 (uniformCountMeasure J) :=
  indicatorConstLp 2 (measurableSet_singleton j) (measure_ne_top _ _)
    (Real.sqrt (J : ℝ) : ℂ)

theorem basisVec_def (J : ℕ) [NeZero J] (j : Fin J) :
    basisVec J j =
      indicatorConstLp 2 (measurableSet_singleton j) (measure_ne_top _ _)
        (Real.sqrt (J : ℝ) : ℂ) := by
  rw [basisVec]

theorem basisVec_apply (J : ℕ) [NeZero J] (j k : Fin J) :
    basisVec J j k = if k = j then (Real.sqrt (J : ℝ) : ℂ) else 0 := by
  have h : (⇑(basisVec J j) : Fin J → ℂ) =
      ({j} : Set (Fin J)).indicator (fun _ ↦ (Real.sqrt (J : ℝ) : ℂ)) := by
    rw [← ae_eq_uniformCountMeasure_iff J, basisVec_def]
    exact indicatorConstLp_coeFn
  have hk := congrFun h k
  simpa [Set.indicator_apply, Set.mem_singleton_iff] using hk

@[simp]
theorem norm_basisVec_eq_one (J : ℕ) [NeZero J] (j : Fin J) : ‖basisVec J j‖ = 1 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  rw [basisVec_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
    uniformCountMeasure_real_singleton, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hJ)]

theorem inner_basisVec_basisVec (J : ℕ) [NeZero J] (j k : Fin J) :
    ⟪basisVec J j, basisVec J k⟫ = if j = k then (1 : ℂ) else 0 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  rw [basisVec_def, basisVec_def, L2.inner_indicatorConstLp_indicatorConstLp
    (measurableSet_singleton j) (measurableSet_singleton k)]
  by_cases hjk : j = k
  · subst hjk
    have hsq : (Real.sqrt (J : ℝ) : ℂ) * (Real.sqrt (J : ℝ) : ℂ) = (J : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hJ.le, Complex.ofReal_natCast]
    rw [Set.inter_self, uniformCountMeasure_real_singleton,
      ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), inner_self_eq_norm_sq_to_K, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), sq]
    change (J : ℝ)⁻¹ • ((Real.sqrt (J : ℝ) : ℂ) * (Real.sqrt (J : ℝ) : ℂ)) = 1
    rw [hsq, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne J))]
  · have hinter : ({j} : Set (Fin J)) ∩ {k} = ∅ := Set.singleton_inter_eq_empty.2 hjk
    simp [hjk, hinter]

theorem orthonormal_basisVec (J : ℕ) [NeZero J] : Orthonormal ℂ (basisVec J) :=
  orthonormal_iff_ite.2 (inner_basisVec_basisVec J)

theorem inner_basisVec_apply (J : ℕ) [NeZero J] (j : Fin J)
    (f : Lp ℂ 2 (uniformCountMeasure J)) :
    ⟪basisVec J j, f⟫ = (Real.sqrt (J : ℝ) : ℂ)⁻¹ * f j := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  rw [basisVec_def, L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ f
    (measurableSet_singleton j)]
  rw [integral_singleton, uniformCountMeasure_real_singleton, RCLike.inner_apply,
    Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_inv]
  have hsne : (Real.sqrt (J : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hJ)
  have hsq : (Real.sqrt (J : ℝ) : ℂ) * (Real.sqrt (J : ℝ) : ℂ) = ((J : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hJ.le]
  rw [← hsq, mul_inv, mul_assoc, mul_left_comm (Real.sqrt (J : ℝ) : ℂ)⁻¹ (f j),
    inv_mul_cancel₀ hsne, mul_one]

theorem basisVec_sum_repr (J : ℕ) [NeZero J] (f : Lp ℂ 2 (uniformCountMeasure J)) :
    ∑ j : Fin J, ⟪basisVec J j, f⟫ • basisVec J j = f := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  have hsne : (Real.sqrt (J : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hJ)
  apply Lp.ext
  rw [ae_eq_uniformCountMeasure_iff]
  ext k
  have hsum : ∀ (S : Finset (Fin J)),
      (⇑(∑ j ∈ S, ⟪basisVec J j, f⟫ • basisVec J j) : Fin J → ℂ) =
        fun x ↦ ∑ j ∈ S, ⟪basisVec J j, f⟫ * basisVec J j x := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, ← ae_eq_uniformCountMeasure_iff J]
      filter_upwards [Lp.coeFn_zero ℂ 2 (uniformCountMeasure J)] with x hx
      rw [hx]
      simp
    | @insert a S has ih =>
      rw [Finset.sum_insert has, ← ae_eq_uniformCountMeasure_iff J]
      filter_upwards [Lp.coeFn_add (⟪basisVec J a, f⟫ • basisVec J a)
        (∑ j ∈ S, ⟪basisVec J j, f⟫ • basisVec J j),
        Lp.coeFn_smul ⟪basisVec J a, f⟫ (basisVec J a)] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, congrFun ih x,
        Finset.sum_insert has]
  rw [congrFun (hsum Finset.univ) k]
  have hterm : ∀ j : Fin J,
      ⟪basisVec J j, f⟫ * basisVec J j k = if j = k then f k else 0 := by
    intro j
    rw [inner_basisVec_apply, basisVec_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), mul_right_comm, inv_mul_cancel₀ hsne, one_mul]
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
  simp

/-- The orthonormal basis `(basisVec J)` of `L²(Fin J, uniformCountMeasure J)`. -/
def basisVecOrthonormalBasis (J : ℕ) [NeZero J] :
    OrthonormalBasis (Fin J) ℂ (Lp ℂ 2 (uniformCountMeasure J)) :=
  OrthonormalBasis.mk (orthonormal_basisVec J) fun f _ ↦ by
    rw [← basisVec_sum_repr J f]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp]
theorem basisVecOrthonormalBasis_apply (J : ℕ) [NeZero J] (j : Fin J) :
    basisVecOrthonormalBasis J j = basisVec J j := by
  rw [basisVecOrthonormalBasis, OrthonormalBasis.coe_mk]

instance instFiniteDimensionalLpUniformCountMeasure (J : ℕ) [NeZero J] :
    FiniteDimensional ℂ (Lp ℂ 2 (uniformCountMeasure J)) :=
  (basisVecOrthonormalBasis J).repr.toLinearEquiv.symm.finiteDimensional

@[simp]
theorem finrank_lp_uniformCountMeasure (J : ℕ) [NeZero J] :
    Module.finrank ℂ (Lp ℂ 2 (uniformCountMeasure J)) = J := by
  rw [(basisVecOrthonormalBasis J).repr.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Matrix representation `W_{kj} = ⟪e_k, W e_j⟫` of an operator `W` on
`L²(Fin J, uniformCountMeasure J)` in the normalized basis `basisVec J`. -/
def opMatrix (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun k j ↦ ⟪basisVec J k, W (basisVec J j)⟫

theorem opMatrix_def (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    opMatrix J W = Matrix.of fun k j ↦ ⟪basisVec J k, W (basisVec J j)⟫ := by
  rw [opMatrix]

@[simp]
theorem opMatrix_apply (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) (k j : Fin J) :
    opMatrix J W k j = ⟪basisVec J k, W (basisVec J j)⟫ := by
  rw [opMatrix_def, Matrix.of_apply]

@[simp]
theorem opMatrix_one (J : ℕ) [NeZero J] :
    opMatrix J (1 : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) = 1 := by
  ext k j
  simp [inner_basisVec_basisVec, Matrix.one_apply]

theorem opMatrix_comp (J : ℕ) [NeZero J]
    (W₁ W₂ : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    opMatrix J (W₁ ∘L W₂) = opMatrix J W₁ * opMatrix J W₂ := by
  ext k j
  simp only [opMatrix_apply, comp_apply, Matrix.mul_apply]
  have hrepr : W₂ (basisVec J j) =
      ∑ l : Fin J, ⟪basisVec J l, W₂ (basisVec J j)⟫ • basisVec J l :=
    (basisVec_sum_repr J _).symm
  conv_lhs => rw [hrepr]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem opMatrix_adjoint (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    opMatrix J (ContinuousLinearMap.adjoint W) = (opMatrix J W)ᴴ := by
  ext k j
  simp only [opMatrix_apply, Matrix.conjTranspose_apply, Complex.star_def]
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (basisVec J j) (W (basisVec J k)), starRingEnd_self_apply]

theorem opMatrix_unitary_mem_unitaryGroup (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    opMatrix J U.toLinearIsometry.toContinuousLinearMap ∈ Matrix.unitaryGroup (Fin J) ℂ := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hadj : ContinuousLinearMap.adjoint Uop =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
    change ⟪U.symm x, y⟫ = ⟪x, U y⟫
    conv_lhs => rw [← U.symm.apply_symm_apply y, U.symm.inner_map_map]
    simp
  have hcomp : Uop ∘L ContinuousLinearMap.adjoint Uop = 1 := by
    rw [hadj]
    ext x
    simp [Uop]
  rw [Matrix.mem_unitaryGroup_iff]
  change opMatrix J Uop * star (opMatrix J Uop) = 1
  rw [Matrix.star_eq_conjTranspose, ← opMatrix_adjoint, ← opMatrix_comp, hcomp, opMatrix_one]

theorem sum_norm_sq_opMatrix_col (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) (j : Fin J) :
    ∑ k : Fin J, ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap k j‖ ^ 2 = 1 := by
  have hU := opMatrix_unitary_mem_unitaryGroup J U
  have hmul : star (opMatrix J U.toLinearIsometry.toContinuousLinearMap) *
      opMatrix J U.toLinearIsometry.toContinuousLinearMap = 1 :=
    (Matrix.mem_unitaryGroup_iff'.1 hU)
  have hjj := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hsum : (∑ k : Fin J, star (opMatrix J U.toLinearIsometry.toContinuousLinearMap k j) *
      opMatrix J U.toLinearIsometry.toContinuousLinearMap k j) =
      ((∑ k : Fin J, ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap k j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at hjj
  rw [hsum] at hjj
  exact Complex.ofReal_inj.1 hjj

theorem sum_norm_sq_opMatrix_row (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) (k : Fin J) :
    ∑ j : Fin J, ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap k j‖ ^ 2 = 1 := by
  have hU := opMatrix_unitary_mem_unitaryGroup J U
  have hmul : opMatrix J U.toLinearIsometry.toContinuousLinearMap *
      star (opMatrix J U.toLinearIsometry.toContinuousLinearMap) = 1 :=
    (Matrix.mem_unitaryGroup_iff.1 hU)
  have hkk := congrFun (congrFun hmul k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hkk
  have hsum : (∑ j : Fin J, opMatrix J U.toLinearIsometry.toContinuousLinearMap k j *
      star (opMatrix J U.toLinearIsometry.toContinuousLinearMap k j)) =
      ((∑ j : Fin J, ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap k j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at hkk
  rw [hsum] at hkk
  exact Complex.ofReal_inj.1 hkk

/-- Finest (point-singleton) partition of `Fin J` under `uniformCountMeasure J`. -/
@[expose] def atomicPartition (J : ℕ) :
    AEPartition (uniformCountMeasure J) Set.univ where
  size := J
  part j := {j}
  measurableSet_part j := measurableSet_singleton j
  ae_subset _ := by simp
  ae_cover := by
    have hcov : (Set.univ : Set (Fin J)) \ ⋃ j : Fin J, {j} = ∅ := by
      ext x
      simp
    simp [hcov]
  ae_pairwiseDisjoint i j hij := by
    have hinter : ({i} : Set (Fin J)) ∩ {j} = ∅ := Set.singleton_inter_eq_empty.2 hij
    simp [hinter]

@[simp]
theorem atomicPartition_size (J : ℕ) : (atomicPartition J).size = J :=
  rfl

@[simp]
theorem atomicPartition_part (J : ℕ) (j : Fin J) :
    (atomicPartition J).part j = {j} :=
  rfl

theorem atomicPartition_isSubpartition (J : ℕ)
    (χ : AEPartition (uniformCountMeasure J) Set.univ) :
    (atomicPartition J).IsSubpartition χ := by
  rw [AEPartition.isSubpartition_iff]
  intro j
  let j' : Fin J := j
  have hnot : j' ∉ (Set.univ : Set (Fin J)) \ ⋃ i, χ.part i := by
    intro hmem
    have hpos : 0 < uniformCountMeasure J {j'} := by
      rw [uniformCountMeasure_singleton]
      exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top J)
    have hle : uniformCountMeasure J {j'} ≤
        uniformCountMeasure J (Set.univ \ ⋃ i, χ.part i) :=
      measure_mono (Set.singleton_subset_iff.2 hmem)
    rw [χ.ae_cover] at hle
    exact hpos.not_ge hle
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, true_and, not_not] at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  have hemp : ({j'} : Set (Fin J)) \ χ.part i = ∅ := by
    rw [Set.sdiff_eq_empty]
    exact Set.singleton_subset_iff.2 hi
  have hpartj : (atomicPartition J).part j = {j'} := rfl
  rw [hpartj, hemp, measure_empty]

theorem projSet_singleton_uniform (J : ℕ) [NeZero J] (j : Fin J)
    (f : Lp ℂ 2 (uniformCountMeasure J)) :
    projSet (uniformCountMeasure J) (measurableSet_singleton j) f =
      ⟪basisVec J j, f⟫ • basisVec J j := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 (NeZero.pos J)
  have hsne : (Real.sqrt (J : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hJ)
  apply Lp.ext
  filter_upwards [projSet_apply_ae (uniformCountMeasure J) (measurableSet_singleton j) f,
    Lp.coeFn_smul ⟪basisVec J j, f⟫ (basisVec J j)] with x hproj hsmul
  rw [hproj, hsmul, Pi.smul_apply, smul_eq_mul, inner_basisVec_apply, basisVec_apply]
  by_cases hxj : x = j
  · subst hxj
    rw [Set.indicator_of_mem (Set.mem_singleton x), ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
      mul_right_comm, inv_mul_cancel₀ hsne, one_mul]
  · simp [hxj]

theorem norm_comp_projSet_singleton_uniform (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) (j : Fin J) :
    ‖W ∘L projSet (uniformCountMeasure J) (measurableSet_singleton j)‖ = ‖W (basisVec J j)‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [comp_apply, projSet_singleton_uniform, map_smul, norm_smul, mul_comm ‖_‖ ‖W _‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ‖⟪basisVec J j, f⟫‖ ≤ ‖basisVec J j‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = ‖f‖ := by rw [norm_basisVec_eq_one, one_mul]
  · have hle := (W ∘L projSet (uniformCountMeasure J) (measurableSet_singleton j)).le_opNorm
      (basisVec J j)
    rw [comp_apply, projSet_singleton_uniform, inner_self_eq_norm_sq_to_K, norm_basisVec_eq_one]
      at hle
    simpa using hle

/-- **Lemma (`lem:finite`, `\label{finest+}`)**: on `L²(Fin J, uniformCountMeasure J)`, the
squared `μ`-norm of `W` equals `J⁻¹ ∑ j k, ‖W_{kj}‖²`. -/
theorem muNormSq_finite_uniform (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    muNormSq (uniformCountMeasure J) W =
      (J : ℝ)⁻¹ * ∑ j : Fin J, ∑ k : Fin J, ‖opMatrix J W k j‖ ^ 2 := by
  have hpart : partitionMeanSq (uniformCountMeasure J) (atomicPartition J) W =
      (J : ℝ)⁻¹ * ∑ j : Fin J, ∑ k : Fin J, ‖opMatrix J W k j‖ ^ 2 := by
    rw [partitionMeanSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let j' : Fin J := j
    have hpt : (atomicPartition J).part j = {j'} := rfl
    rw [hpt, uniformCountMeasure_real_singleton, norm_comp_projSet_singleton_uniform]
    congr 1
    have hparseval := (basisVecOrthonormalBasis J).sum_sq_norm_inner_right (W (basisVec J j'))
    rw [← hparseval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [basisVecOrthonormalBasis_apply]
    change ‖⟪basisVec J k, W (basisVec J j')⟫‖ ^ 2 = ‖opMatrix J W k j'‖ ^ 2
    rw [opMatrix_apply]
  rw [← hpart]
  refine le_antisymm (muNormSq_le_partitionMeanSq _ _ _) ((le_muNormSq_iff _).2 fun χ ↦ ?_)
  exact partitionMeanSq_le_of_isSubpartition _ (atomicPartition_isSubpartition J χ) W

/-- **Lemma (`lem:finite`, `\label{finest++}`)**: on `L²(Fin J, uniformCountMeasure J)`, right
composition with a unitary preserves the `μ`-norm: `‖W U‖_μ = ‖W‖_μ`. -/
theorem muNorm_comp_unitary_finite_uniform (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J))
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    muNorm (uniformCountMeasure J) (W ∘L U.toLinearIsometry.toContinuousLinearMap) =
      muNorm (uniformCountMeasure J) W := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hsq :
      muNormSq (uniformCountMeasure J) (W ∘L Uop) = muNormSq (uniformCountMeasure J) W := by
    rw [muNormSq_finite_uniform, muNormSq_finite_uniform]
    congr 1
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j k ↦ ‖opMatrix J W k j‖ ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hU := opMatrix_unitary_mem_unitaryGroup J U
    have hUU : opMatrix J Uop * (opMatrix J Uop)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff.1 hU)
    have hdiag : ∀ A : Matrix (Fin J) (Fin J) ℂ,
        (A * Aᴴ) k k = ((∑ j : Fin J, ‖A k j‖ ^ 2 : ℝ) : ℂ) := by
      intro A
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hmat : opMatrix J (W ∘L Uop) * (opMatrix J (W ∘L Uop))ᴴ =
        opMatrix J W * (opMatrix J W)ᴴ := by
      calc
        opMatrix J (W ∘L Uop) * (opMatrix J (W ∘L Uop))ᴴ
            = (opMatrix J W * opMatrix J Uop) * (opMatrix J W * opMatrix J Uop)ᴴ := by
              rw [opMatrix_comp]
        _ = (opMatrix J W * opMatrix J Uop) * ((opMatrix J Uop)ᴴ * (opMatrix J W)ᴴ) := by
              rw [Matrix.conjTranspose_mul]
        _ = opMatrix J W * (opMatrix J Uop * (opMatrix J Uop)ᴴ) * (opMatrix J W)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = opMatrix J W * (opMatrix J W)ᴴ := by
              rw [hUU, Matrix.mul_one]
    have h1 : ((∑ j : Fin J, ‖opMatrix J (W ∘L Uop) k j‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j : Fin J, ‖opMatrix J W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hdiag, ← hdiag, hmat]
    exact Complex.ofReal_inj.1 h1
  rw [muNorm_def, muNorm_def, hsq]

end UniformFiniteSpace

section SubspaceDimension

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- **Lemma (`lem:subspace`, part 1)**: if `μ` is atomless and `H ⊆ L²(X, μ)` is
finite-dimensional, then `dim_μ(H) = 0`. -/
theorem muDim_eq_zero_of_finiteDimensional [IsFiniteMeasure μ] [IsAtomless μ]
    (H : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ H] :
    muDim μ H = 0 := by
  have hfin : FiniteDimensional ℂ
      (LinearMap.range (H.starProjection : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) := by
    have hr : LinearMap.range (H.starProjection : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) = H :=
      H.range_starProjection
    rw [hr]
    infer_instance
  have hzero : muNorm μ H.starProjection = 0 :=
    muNorm_eq_zero_of_finiteDimensional_range μ hfin
  rw [muDim_def, ← muNorm_sq, hzero, zero_pow two_ne_zero]

/-- **Lemma (`lem:subspace`, part 2)**: if `H = range(π_s)` for a measurable set `s`, then
`dim_μ(H) = μ.real s`. -/
theorem muDim_range_projSet [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s)
    [(LinearMap.range (projSet μ hs : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)).HasOrthogonalProjection] :
    muDim μ (LinearMap.range (projSet μ hs : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)) = μ.real s := by
  obtain ⟨_, hproj⟩ := projSet_eq_starProjection μ hs
  rw [muDim_def, ← hproj, muNormSq_projSet]

/-- **Lemma (`lem:subspace`, part 3)**: on `L²(Fin J, uniformCountMeasure J)`, the `μ`-dimension
of any subspace `H` equals its relative dimension `finrank ℂ H / J`. -/
theorem muDim_finite_uniform (J : ℕ) [NeZero J]
    (H : Submodule ℂ (Lp ℂ 2 (uniformCountMeasure J))) :
    muDim (uniformCountMeasure J) H = (Module.finrank ℂ H : ℝ) / (J : ℝ) := by
  rw [muDim_def, muNormSq_finite_uniform, div_eq_inv_mul]
  congr 1
  let d := Module.finrank ℂ H
  let v : OrthonormalBasis (Fin d) ℂ H := stdOrthonormalBasis ℂ H
  have hcol : ∀ j : Fin J,
      ∑ k : Fin J, ‖opMatrix J H.starProjection k j‖ ^ 2 =
        ∑ l : Fin d, ‖⟪(v l : Lp ℂ 2 (uniformCountMeasure J)), basisVec J j⟫‖ ^ 2 := by
    intro j
    have hp1 : ∑ k : Fin J, ‖opMatrix J H.starProjection k j‖ ^ 2 =
        ‖H.starProjection (basisVec J j)‖ ^ 2 := by
      simpa [opMatrix_apply] using
        (basisVecOrthonormalBasis J).sum_sq_norm_inner_right (H.starProjection (basisVec J j))
    have hp2 : ‖H.starProjection (basisVec J j)‖ ^ 2 =
        ∑ l : Fin d, ‖⟪(v l : Lp ℂ 2 (uniformCountMeasure J)), basisVec J j⟫‖ ^ 2 := by
      have hnorm : ‖H.starProjection (basisVec J j)‖ =
          ‖H.orthogonalProjectionOnto (basisVec J j)‖ := rfl
      rw [hnorm, ← v.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [hp1, hp2]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  have hrow : ∀ l : Fin d,
      ∑ j : Fin J, ‖⟪(v l : Lp ℂ 2 (uniformCountMeasure J)), basisVec J j⟫‖ ^ 2 = 1 := by
    intro l
    have hp := (basisVecOrthonormalBasis J).sum_sq_norm_inner_left
      (v l : Lp ℂ 2 (uniformCountMeasure J))
    simp only [basisVecOrthonormalBasis_apply] at hp
    have hv : ‖(v l : Lp ℂ 2 (uniformCountMeasure J))‖ = 1 := v.norm_eq_one l
    rw [hp, hv, one_pow]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

end SubspaceDimension

section CyclicAction

/-- Primitive `q`-th root of unity `exp (2πi / q)`. -/
def cyclicRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)

theorem cyclicRoot_def (q : ℕ) :
    cyclicRoot q = Complex.exp (2 * Real.pi * Complex.I / q) := by
  rw [cyclicRoot]

theorem norm_cyclicRoot (q : ℕ) : ‖cyclicRoot q‖ = 1 := by
  rw [cyclicRoot_def]
  have heq : (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
      (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

theorem cyclicRoot_ne_zero (q : ℕ) : cyclicRoot q ≠ 0 := by
  rw [cyclicRoot_def]
  exact Complex.exp_ne_zero _

theorem cyclicRoot_zpow_mul (q : ℕ) (a : ℤ) :
    cyclicRoot q ^ a = Complex.exp (a * (2 * Real.pi * Complex.I / q)) := by
  rw [cyclicRoot_def, ← Complex.exp_int_mul]

theorem cyclicRoot_pow_nat (q : ℕ) [NeZero q] : cyclicRoot q ^ q = 1 := by
  rw [cyclicRoot_def, ← Complex.exp_nat_mul]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have heq : (q : ℂ) * (2 * Real.pi * Complex.I / q) = 2 * Real.pi * Complex.I := by
    field_simp [hq]
  rw [heq, Complex.exp_two_pi_mul_I]

theorem cyclicRoot_zpow_eq_one_iff (q : ℕ) [NeZero q] (a : ℤ) :
    cyclicRoot q ^ a = 1 ↔ (q : ℤ) ∣ a := by
  rw [cyclicRoot_zpow_mul, Complex.exp_eq_one_iff]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have hm' : ((a : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using hm
    have hdiv : (a : ℂ) / (q : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi hm'
    have hmul : (a : ℂ) = (m : ℂ) * (q : ℂ) := (div_eq_iff hq).1 hdiv
    have hcast : ((a : ℤ) : ℂ) = (((q : ℤ) * m : ℤ) : ℂ) := by
      push_cast
      exact hmul.trans (mul_comm _ _)
    exact ⟨m, Int.cast_injective hcast⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hq]

theorem star_cyclicRoot_zpow (q : ℕ) (a : ℤ) :
    star (cyclicRoot q ^ a) = cyclicRoot q ^ (-a) := by
  have hstar : star (cyclicRoot q) = (cyclicRoot q)⁻¹ := by
    have hmul : cyclicRoot q * star (cyclicRoot q) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cyclicRoot]
      norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  rw [star_zpow₀, hstar, inv_zpow, zpow_neg]

theorem cyclicRoot_zpow_eq_of_modeq (q : ℕ) [NeZero q] {a b : ℤ}
    (h : (a : ZMod q) = (b : ZMod q)) :
    cyclicRoot q ^ a = cyclicRoot q ^ b := by
  have hdvd : (q : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  have h1 : cyclicRoot q ^ (a - b) = 1 := (cyclicRoot_zpow_eq_one_iff q (a - b)).2 hdvd
  rw [zpow_sub₀ (cyclicRoot_ne_zero q)] at h1
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (cyclicRoot_ne_zero q))).1 h1

theorem sum_cyclicRoot_zpow_zmod (q : ℕ) [NeZero q] (a : ℤ) :
    ∑ k : ZMod q, cyclicRoot q ^ (a * (k.val : ℤ)) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hbij : ∑ k : ZMod q, cyclicRoot q ^ (a * (k.val : ℤ)) =
      ∑ m ∈ Finset.range q, (cyclicRoot q ^ a) ^ m := by
    refine Finset.sum_bij (fun k _ ↦ k.val)
      (fun k _ ↦ Finset.mem_range.2 (ZMod.val_lt k))
      (fun k₁ _ k₂ _ h ↦ ZMod.val_injective q h)
      (fun m hm ↦ ⟨(m : ZMod q), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.1 hm)⟩)
      (fun k _ ↦ by rw [← zpow_natCast, ← zpow_mul])
  rw [hbij]
  by_cases hdvd : (q : ℤ) ∣ a
  · have h1 : cyclicRoot q ^ a = 1 := (cyclicRoot_zpow_eq_one_iff q a).2 hdvd
    simp [hdvd, h1]
  · have hne : cyclicRoot q ^ a ≠ 1 := fun h ↦ hdvd ((cyclicRoot_zpow_eq_one_iff q a).1 h)
    rw [ite_eq_right_iff.2 (fun h ↦ (hdvd h).elim), geom_sum_eq hne q]
    have hq : (cyclicRoot q ^ a) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, cyclicRoot_pow_nat,
        one_zpow]
    simp [hq]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Spectral eigenspace `H_n = {f ∈ L²(X, μ) | ∀ s, U_s f = r^{ns} f}` for a measure-preserving
`ZMod q`-action. -/
def eigenspace {q : ℕ} (F : ZMod q → (X ≃ᵐ X)) (hF : ∀ s, MeasurePreserving (F s) μ μ)
    (n : ZMod q) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | ∀ s : ZMod q, koopmanEquiv μ (F s) (hF s) f =
    cyclicRoot q ^ (n.val * s.val) • f}
  zero_mem' s := by simp
  add_mem' hf hg s := by simp [map_add, hf s, hg s, smul_add]
  smul_mem' c f hf s := by rw [map_smul, hf s, smul_comm]

theorem mem_eigenspace_iff {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (n : ZMod q) (f : Lp ℂ 2 μ) :
    f ∈ eigenspace μ F hF n ↔
      ∀ s : ZMod q, koopmanEquiv μ (F s) (hF s) f = cyclicRoot q ^ (n.val * s.val) • f :=
  Iff.rfl

theorem isClosed_eigenspace {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (n : ZMod q) :
    IsClosed (eigenspace μ F hF n : Set (Lp ℂ 2 μ)) := by
  have heq : (eigenspace μ F hF n : Set (Lp ℂ 2 μ)) =
      ⋂ s : ZMod q,
        ((koopmanEquiv μ (F s) (hF s)).toLinearIsometry.toContinuousLinearMap -
          cyclicRoot q ^ (n.val * s.val) • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)).ker := by
    ext f
    simp only [SetLike.mem_coe, mem_eigenspace_iff, Set.mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    rfl
  rw [heq]
  exact isClosed_iInter fun s ↦ ContinuousLinearMap.isClosed_ker _

instance instHasOrthogonalProjectionEigenspace {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (n : ZMod q) :
    (eigenspace μ F hF n).HasOrthogonalProjection :=
  have : CompleteSpace (eigenspace μ F hF n) :=
    (isClosed_eigenspace μ F hF n).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- **Lemma (`lem:cyclic`, part 1)**: the eigenspaces `H_n` are pairwise orthogonal. -/
theorem eigenspace_orthogonal {q : ℕ} [NeZero q] (F : ZMod q → (X ≃ᵐ X))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) {j k : ZMod q} (hjk : j ≠ k)
    {f g : Lp ℂ 2 μ} (hf : f ∈ eigenspace μ F hF j) (hg : g ∈ eigenspace μ F hF k) :
    ⟪f, g⟫ = 0 := by
  have hq1 : 1 < q := by
    by_contra hle
    have hqeq : q = 1 := by
      have hp := NeZero.pos q
      omega
    subst hqeq
    exact hjk (Subsingleton.elim j k)
  have h1val : (1 : ZMod q).val = 1 := ZMod.val_one_eq_one_mod q ▸ Nat.mod_eq_of_lt hq1
  have hisom : ⟪f, g⟫ = ⟪koopmanEquiv μ (F 1) (hF 1) f, koopmanEquiv μ (F 1) (hF 1) g⟫ :=
    ((koopmanEquiv μ (F 1) (hF 1)).inner_map_map f g).symm
  rw [hf 1, hg 1, h1val, mul_one, mul_one, inner_smul_left, inner_smul_right,
    ← zpow_natCast, ← zpow_natCast, ← Complex.star_def, star_cyclicRoot_zpow, ← mul_assoc,
    ← zpow_add₀ (cyclicRoot_ne_zero q)] at hisom
  have hdvd : ¬ ((q : ℤ) ∣ -(j.val : ℤ) + (k.val : ℤ)) := by
    intro hd
    have hmod : ((-(j.val : ℤ) + (k.val : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val,
      add_eq_zero_iff_neg_eq, neg_neg] at hmod
    exact hjk hmod
  have hrne : cyclicRoot q ^ (-(j.val : ℤ) + (k.val : ℤ)) ≠ 1 := fun h ↦
    hdvd ((cyclicRoot_zpow_eq_one_iff q _).1 h)
  have hzero : (cyclicRoot q ^ (-(j.val : ℤ) + (k.val : ℤ)) - 1) * ⟪f, g⟫ = 0 := by
    linear_combination -hisom
  exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hrne)

private lemma koopmanEquiv_coeFn_ae {F : X ≃ᵐ X} (hF : MeasurePreserving F μ μ) (f : Lp ℂ 2 μ) :
    koopmanEquiv μ F hF f =ᵐ[μ] f ∘ F := by
  filter_upwards [koopman_coeFn_ae μ hF f] with x hx
  rw [koopmanEquiv_apply, hx]

private lemma koopmanEquiv_comp_cyclic {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (s k : ZMod q) (f : Lp ℂ 2 μ) :
    koopmanEquiv μ (F s) (hF s) (koopmanEquiv μ (F k) (hF k) f) =
      koopmanEquiv μ (F (s + k)) (hF (s + k)) f := by
  apply Lp.ext
  filter_upwards [koopmanEquiv_coeFn_ae μ (hF s) (koopmanEquiv μ (F k) (hF k) f),
    (hF s).quasiMeasurePreserving.ae_eq_comp (koopmanEquiv_coeFn_ae μ (hF k) f),
    koopmanEquiv_coeFn_ae μ (hF (s + k)) f] with x h1 h2 h3
  have h2' : (koopmanEquiv μ (F k) (hF k) f) (F s x) = f (F k (F s x)) := h2
  rw [h1, Function.comp_apply, h2', h3, Function.comp_apply]
  have htrans : F k (F s x) = F (s + k) x := by
    rw [← hFadd s k]
    rfl
  rw [htrans]

private lemma koopmanEquiv_zero_cyclic {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (f : Lp ℂ 2 μ) :
    koopmanEquiv μ (F 0) (hF 0) f = f := by
  apply Lp.ext
  filter_upwards [koopmanEquiv_coeFn_ae μ (hF 0) f] with x hx
  rw [hx, Function.comp_apply, hF0]
  rfl

private lemma koopmanEquiv_neg_symm_cyclic {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (k : ZMod q) :
    (koopmanEquiv μ (F k) (hF k)).symm = koopmanEquiv μ (F (-k)) (hF (-k)) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  apply (koopmanEquiv μ (F k) (hF k)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, koopmanEquiv_comp_cyclic μ F hFadd hF k (-k) f,
    add_neg_cancel, koopmanEquiv_zero_cyclic μ F hF0 hF f]

/-- **Lemma (`lem:cyclic`, `\label{pi_Hn}`)**: explicit formula for the orthogonal projector
`π_{H_n}` onto the `n`-th Koopman eigenspace. -/
theorem starProjection_eigenspace_apply {q : ℕ} [NeZero q] (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (n : ZMod q) (f : Lp ℂ 2 μ) :
    (eigenspace μ F hF n).starProjection f =
      (q : ℂ)⁻¹ • ∑ k : ZMod q,
        cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f := by
  let Pn : Lp ℂ 2 μ :=
    (q : ℂ)⁻¹ • ∑ k : ZMod q,
      cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f
  have hmem : Pn ∈ eigenspace μ F hF n := by
    intro s
    dsimp only [Pn]
    rw [map_smul, map_sum, smul_comm]
    congr 1
    have hterm_s : ∀ k : ZMod q,
        koopmanEquiv μ (F s) (hF s)
            (cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f) =
          cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) •
            koopmanEquiv μ (F (s + k)) (hF (s + k)) f := fun k ↦ by
      rw [map_smul, koopmanEquiv_comp_cyclic μ F hFadd hF s k f]
    have hsum_lhs :
        ∑ k : ZMod q,
          koopmanEquiv μ (F s) (hF s)
            (cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f) =
        ∑ k : ZMod q,
          cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) •
            koopmanEquiv μ (F (s + k)) (hF (s + k)) f :=
      Finset.sum_congr rfl fun k _ ↦ hterm_s k
    rw [hsum_lhs, Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft s)
      (fun k : ZMod q ↦ cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) •
        koopmanEquiv μ (F (s + k)) (hF (s + k)) f)
      (fun m : ZMod q ↦ cyclicRoot q ^ (n.val * s.val) •
        (cyclicRoot q ^ (-(n.val : ℤ) * (m.val : ℤ)) •
          koopmanEquiv μ (F m) (hF m) f)) fun k ↦ ?_)
    have hadd : Equiv.addLeft s k = s + k := rfl
    rw [hadd]
    simp only [smul_smul, ← zpow_natCast]
    congr 1
    rw [← zpow_add₀ (cyclicRoot_ne_zero q)]
    refine cyclicRoot_zpow_eq_of_modeq q ?_
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun g hg ↦ ?_
  rw [inner_sub_left, sub_eq_zero]
  symm
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hstar_q : star ((q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
  have hinner_k : ∀ k : ZMod q,
      ⟪koopmanEquiv μ (F k) (hF k) f, g⟫ =
        cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) * ⟪f, g⟫ := by
    intro k
    have hsymm : ⟪koopmanEquiv μ (F k) (hF k) f, g⟫ =
        ⟪f, (koopmanEquiv μ (F k) (hF k)).symm g⟫ := by
      conv_lhs => rw [← (koopmanEquiv μ (F k) (hF k)).apply_symm_apply g]
      exact (koopmanEquiv μ (F k) (hF k)).inner_map_map _ _
    rw [hsymm, koopmanEquiv_neg_symm_cyclic μ F hF0 hFadd hF k, hg (-k), inner_smul_right,
      ← zpow_natCast]
    congr 1
    refine cyclicRoot_zpow_eq_of_modeq q ?_
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    ring
  rw [inner_smul_left, ← Complex.star_def, hstar_q, sum_inner]
  have hterm : ∀ k : ZMod q,
      ⟪cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f, g⟫ =
        ⟪f, g⟫ := by
    intro k
    rw [inner_smul_left, ← Complex.star_def, star_cyclicRoot_zpow, hinner_k k, ← mul_assoc,
      ← zpow_add₀ (cyclicRoot_ne_zero q)]
    have hexp : -(-(n.val : ℤ) * (k.val : ℤ)) + -(n.val : ℤ) * (k.val : ℤ) = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hq, one_mul]

/-- **Lemma (`lem:cyclic`, part 2)**: every `f ∈ L²(X, μ)` decomposes as `∑ n, π_{H_n} f`. -/
theorem sum_starProjection_eigenspace {q : ℕ} [NeZero q] (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (f : Lp ℂ 2 μ) :
    ∑ n : ZMod q, (eigenspace μ F hF n).starProjection f = f := by
  simp_rw [starProjection_eigenspace_apply μ F hF0 hFadd hF, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ k : ZMod q, ∑ n : ZMod q,
        cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) f) =
      ∑ k : ZMod q,
        (∑ n : ZMod q, cyclicRoot q ^ (-(k.val : ℤ) * (n.val : ℤ))) •
          koopmanEquiv μ (F k) (hF k) f := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    ring
  rw [hswap]
  have hterm : ∀ k : ZMod q,
      (∑ n : ZMod q, cyclicRoot q ^ (-(k.val : ℤ) * (n.val : ℤ))) •
          koopmanEquiv μ (F k) (hF k) f =
        if k = 0 then (q : ℂ) • f else 0 := by
    intro k
    rw [sum_cyclicRoot_zpow_zmod]
    have hdvd : (q : ℤ) ∣ -(k.val : ℤ) ↔ k = 0 := by
      rw [dvd_neg, Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    by_cases hk : k = 0
    · subst hk
      have h0 : (q : ℤ) ∣ -(0 : ZMod q).val := hdvd.2 rfl
      rw [ite_eq_left_iff.2 (fun h ↦ (h h0).elim),
        ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), koopmanEquiv_zero_cyclic μ F hF0 hF]
    · have h0 : ¬ ((q : ℤ) ∣ -(k.val : ℤ)) := fun h ↦ hk (hdvd.1 h)
      rw [ite_eq_right_iff.2 (fun h ↦ (h0 h).elim),
        ite_eq_right_iff.2 (fun h ↦ (hk h).elim), zero_smul]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, smul_smul]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  rw [inv_mul_cancel₀ hq, one_smul]

/-- **Lemma (`lem:cyclic`, part 2')**: the eigenspaces span `L²(X, μ)`, i.e., `⨆ n, H_n = ⊤`. -/
theorem iSup_eigenspace_eq_top {q : ℕ} [NeZero q] (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) :
    ⨆ n : ZMod q, eigenspace μ F hF n = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← sum_starProjection_eigenspace μ F hF0 hFadd hF f]
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.mem_iSup_of_mem n (Submodule.starProjection_apply_mem _ f)

private lemma preimage_image_cyclic {q : ℕ} (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (k s : ZMod q) (D : Set X) :
    F k ⁻¹' (F s '' D) = F (s - k) '' D := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨d, hd, hdk⟩
    refine ⟨d, hd, ?_⟩
    have h1 : F (-k) (F s d) = F (-k) (F k x) := congrArg (F (-k)) hdk
    have hl : F (-k) (F s d) = F (s - k) d := by
      have ht : F (-k) (F s d) = ((F s).trans (F (-k))) d := rfl
      rw [ht, hFadd s (-k), ← sub_eq_add_neg]
    have hr : F (-k) (F k x) = x := by
      have ht : F (-k) (F k x) = ((F k).trans (F (-k))) x := rfl
      rw [ht, hFadd k (-k), add_neg_cancel, hF0]
      rfl
    rw [← hl, h1, hr]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    have ht : F k (F (s - k) d) = ((F (s - k)).trans (F k)) d := rfl
    rw [ht, hFadd (s - k) k, sub_add_cancel]

private lemma norm_starProjection_eigenspace_comp_projSet_sq [IsFiniteMeasure μ]
    {q : ℕ} [NeZero q] (F : ZMod q → (X ≃ᵐ X))
    (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (n : ZMod q)
    {D : Set X} (hD : MeasurableSet D)
    (hDisj : ∀ s t : ZMod q, s ≠ t → μ (F s '' D ∩ F t '' D) = 0)
    {Y : Set X} (hY : MeasurableSet Y) {s : ZMod q} (hYs : μ (Y \ (F s '' D)) = 0) :
    ‖(eigenspace μ F hF n).starProjection ∘L projSet μ hY‖ ^ 2 =
      if 0 < μ Y then (q : ℝ)⁻¹ else 0 := by
  have hDs : ∀ a : ZMod q, MeasurableSet (F a '' D) := fun a ↦ by
    rw [(F a).image_eq_preimage_symm]
    exact (F a).symm.measurable hD
  have hnorm_apply : ∀ f : Lp ℂ 2 μ,
      ‖((eigenspace μ F hF n).starProjection ∘L projSet μ hY) f‖ ^ 2 =
        (q : ℝ)⁻¹ * ‖projSet μ hY f‖ ^ 2 := by
    intro f
    let g := projSet μ hY f
    have hg_eq : g = projSet μ (hDs s) g := by
      apply Lp.ext
      filter_upwards [projSet_apply_ae μ (hDs s) g, projSet_apply_ae μ hY f,
        measure_eq_zero_iff_ae_notMem.1 hYs] with x h1 h2 hnot
      rw [h1]
      by_cases hxD : x ∈ F s '' D
      · simp [hxD]
      · simp only [Set.indicator_of_notMem hxD]
        change g x = 0
        rw [h2]
        by_cases hxY : x ∈ Y
        · exact False.elim (hnot ⟨hxY, hxD⟩)
        · simp [hxY]
    let u : ZMod q → Lp ℂ 2 μ := fun k ↦
      cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) • koopmanEquiv μ (F k) (hF k) g
    have hu_proj : ∀ k : ZMod q,
        u k = cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ)) •
          projSet μ (hDs (s - k)) (koopmanEquiv μ (F k) (hF k) g) := by
      intro k
      dsimp only [u]
      congr 1
      calc
        koopmanEquiv μ (F k) (hF k) g
            = koopmanEquiv μ (F k) (hF k) (projSet μ (hDs s) g) := by
          conv_lhs => rw [hg_eq]
        _ = (projSet μ ((F k).measurable (hDs s)) ∘L
              (koopmanEquiv μ (F k) (hF k)).toLinearIsometry.toContinuousLinearMap) g := by
          rw [← koopmanEquiv_comp_projSet μ (F k) (hF k) (hDs s)]
          rfl
        _ = projSet μ (hDs (s - k)) (koopmanEquiv μ (F k) (hF k) g) := by
          rw [comp_apply]
          have hae : (F k ⁻¹' (F s '' D)) =ᵐ[μ] (F (s - k) '' D) := by
            rw [preimage_image_cyclic F hF0 hFadd k s D]
          exact congrFun (congrArg DFunLike.coe
            (projSet_congr_ae μ ((F k).measurable (hDs s)) (hDs (s - k)) hae)) _
    have hu_ortho : ∀ k₁ k₂ : ZMod q, k₁ ≠ k₂ → ⟪u k₁, u k₂⟫ = 0 := by
      intro k₁ k₂ hne
      rw [hu_proj k₁, hu_proj k₂, inner_smul_left, inner_smul_right]
      have hadj : ⟪projSet μ (hDs (s - k₁)) (koopmanEquiv μ (F k₁) (hF k₁) g),
          projSet μ (hDs (s - k₂)) (koopmanEquiv μ (F k₂) (hF k₂) g)⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right (projSet μ (hDs (s - k₁))),
          adjoint_projSet]
        have hsub_ne : s - k₁ ≠ s - k₂ := fun h ↦ hne (sub_right_inj.1 h)
        have hcomp : projSet μ (hDs (s - k₁)) (projSet μ (hDs (s - k₂))
            (koopmanEquiv μ (F k₂) (hF k₂) g)) = 0 := by
          rw [← comp_apply, projSet_comp_projSet,
            projSet_eq_zero_of_measure_zero μ _ (hDisj (s - k₁) (s - k₂) hsub_ne), zero_apply]
        rw [hcomp, inner_zero_right]
      rw [hadj, mul_zero, mul_zero]
    have hnorm_sum : ‖∑ k : ZMod q, u k‖ ^ 2 = ∑ k : ZMod q, ‖u k‖ ^ 2 := by
      have hind : ∀ (S : Finset (ZMod q)),
          ‖∑ k ∈ S, u k‖ ^ 2 = ∑ k ∈ S, ‖u k‖ ^ 2 := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          have horth : ⟪u a, ∑ k ∈ S, u k⟫ = 0 := by
            rw [inner_sum]
            exact Finset.sum_eq_zero fun k hk ↦ hu_ortho a k (fun h ↦ has (h ▸ hk))
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u a) (∑ k ∈ S, u k)
            (by rw [horth])
          simp only [← sq] at hpyth
          rw [hpyth, ih]
      exact hind Finset.univ
    have hu_norm : ∀ k : ZMod q, ‖u k‖ ^ 2 = ‖g‖ ^ 2 := by
      intro k
      dsimp only [u]
      rw [norm_smul, (koopmanEquiv μ (F k) (hF k)).norm_map,
        show ‖cyclicRoot q ^ (-(n.val : ℤ) * (k.val : ℤ))‖ = 1 by
          rw [norm_zpow, norm_cyclicRoot, one_zpow], one_mul]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
    rw [comp_apply, starProjection_eigenspace_apply μ F hF0 hFadd hF]
    change ‖(q : ℂ)⁻¹ • ∑ k : ZMod q, u k‖ ^ 2 = (q : ℝ)⁻¹ * ‖g‖ ^ 2
    rw [norm_smul, mul_pow, hnorm_sum]
    simp_rw [hu_norm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      norm_inv, Complex.norm_natCast]
    field_simp [hq_pos.ne']
  by_cases hpos : 0 < μ Y
  · refine (ite_eq_left_iff.2 (fun h ↦ (h hpos).elim)).symm ▸ ?_
    refine le_antisymm ?_ ?_
    · have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
      have hop : ‖(eigenspace μ F hF n).starProjection ∘L projSet μ hY‖ ≤
          Real.sqrt ((q : ℝ)⁻¹) := by
        refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_apply f,
          Real.sqrt_mul hq0, Real.sqrt_sq (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_projSet_apply_le μ hY f) (Real.sqrt_nonneg _)
      calc
        ‖(eigenspace μ F hF n).starProjection ∘L projSet μ hY‖ ^ 2
            ≤ (Real.sqrt (q : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
        _ = (q : ℝ)⁻¹ := Real.sq_sqrt hq0
    · let f0 : Lp ℂ 2 μ := indicatorConstLp 2 hY (measure_ne_top μ Y) (1 : ℂ)
      have hf0_pos : 0 < ‖f0‖ ^ 2 := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        have hm : 0 < μ.real Y := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ Y)
        have h1 : ‖(1 : ℂ)‖ * μ.real Y ^ (1 / (2 : ℝ≥0∞).toReal) = Real.sqrt (μ.real Y) := by
          simp [Real.sqrt_eq_rpow]
        rw [h1, Real.sq_sqrt hm.le]
        exact hm
      have hfix : projSet μ hY f0 = f0 := projSet_apply_indicatorConstLp μ hY hY Subset.rfl 1
      have hle := ((eigenspace μ F hF n).starProjection ∘L projSet μ hY).le_opNorm f0
      have hsq : ‖((eigenspace μ F hF n).starProjection ∘L projSet μ hY) f0‖ ^ 2 ≤
          ‖(eigenspace μ F hF n).starProjection ∘L projSet μ hY‖ ^ 2 * ‖f0‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hnorm_apply f0, hfix] at hsq
      exact (mul_le_mul_iff_left₀ hf0_pos).1 (by simpa [mul_comm] using hsq)
  · have h0 : μ Y = 0 := le_antisymm (not_lt.1 hpos) zero_le
    rw [ite_eq_right_iff.2 (fun h ↦ (hpos h).elim), projSet_eq_zero_of_measure_zero μ hY h0,
      ContinuousLinearMap.comp_zero, norm_zero, zero_pow two_ne_zero]

/-- **Lemma (`lem:cyclic`, part 3)**: for an almost-free `ZMod q`-action preserving a probability
measure `μ`, every Koopman eigenspace `H_n` has `μ`-dimension `1 / q`. -/
theorem muDim_eigenspace [IsProbabilityMeasure μ] {q : ℕ} [NeZero q]
    (F : ZMod q → (X ≃ᵐ X)) (hF0 : F 0 = MeasurableEquiv.refl X)
    (hFadd : ∀ s₁ s₂ : ZMod q, (F s₁).trans (F s₂) = F (s₁ + s₂))
    (hF : ∀ s, MeasurePreserving (F s) μ μ) (D : Set X) (hD : MeasurableSet D)
    (hDisj : ∀ s t : ZMod q, s ≠ t → μ (F s '' D ∩ F t '' D) = 0)
    (hCover : μ (Set.univ \ ⋃ s : ZMod q, F s '' D) = 0) (n : ZMod q) :
    muDim μ (eigenspace μ F hF n) = (q : ℝ)⁻¹ := by
  have hDs : ∀ a : ZMod q, MeasurableSet (F a '' D) := fun a ↦ by
    rw [(F a).image_eq_preimage_symm]
    exact (F a).symm.measurable hD
  let e : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
  let κ : AEPartition μ Set.univ :=
    { size := q
      part := fun i ↦ F (e i) '' D
      measurableSet_part := fun i ↦ hDs (e i)
      ae_subset := fun _ ↦ by simp
      ae_cover := by
        have hun : (⋃ i : Fin q, F (e i) '' D) = ⋃ s : ZMod q, F s '' D :=
          e.surjective.iUnion_comp (fun s ↦ F s '' D)
        rw [hun]
        exact hCover
      ae_pairwiseDisjoint := fun i j hij ↦
        hDisj (e i) (e j) (fun h ↦ hij (e.injective h)) }
  have hM_eq : ∀ (ψ : AEPartition μ Set.univ),
      (∀ p : Fin ψ.size, ∃ s : ZMod q, μ (ψ.part p \ (F s '' D)) = 0) →
      partitionMeanSq μ ψ (eigenspace μ F hF n).starProjection = (q : ℝ)⁻¹ := by
    intro ψ hψ
    rw [partitionMeanSq_def]
    have hterm : ∀ p : Fin ψ.size,
        μ.real (ψ.part p) *
            ‖(eigenspace μ F hF n).starProjection ∘L projSet μ (ψ.measurableSet_part p)‖ ^ 2 =
          μ.real (ψ.part p) * (q : ℝ)⁻¹ := by
      intro p
      obtain ⟨s, hs⟩ := hψ p
      rw [norm_starProjection_eigenspace_comp_projSet_sq μ F hF0 hFadd hF n hD hDisj
        (ψ.measurableSet_part p) hs]
      split_ifs with hpos
      · rfl
      · have h0 : μ (ψ.part p) = 0 := le_antisymm (not_lt.1 hpos) zero_le
        simp [measureReal_def, h0]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.sum_mul,
      AEPartition.sum_measureReal_eq ψ, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
  rw [muDim_def]
  refine le_antisymm ?_ ((le_muNormSq_iff μ).2 fun χ ↦ ?_)
  · refine (muNormSq_le_partitionMeanSq μ κ _).trans_eq (hM_eq κ fun i ↦ ⟨e i, by simp [κ]⟩)
  · have href : ∀ p : Fin (χ.refine κ).size,
        ∃ s : ZMod q, μ ((χ.refine κ).part p \ (F s '' D)) = 0 := by
      intro p
      refine ⟨e (finProdFinEquiv.symm (p.cast (AEPartition.refine_size χ κ))).2, ?_⟩
      have hpart : (χ.refine κ).part p ⊆
          F (e (finProdFinEquiv.symm (p.cast (AEPartition.refine_size χ κ))).2) '' D := by
        rw [AEPartition.refine_part]
        exact Set.inter_subset_right
      rw [Set.sdiff_eq_empty.2 hpart, measure_empty]
    exact (hM_eq (χ.refine κ) href).symm.trans_le (partitionMeanSq_refine_le_left μ χ κ _)

end CyclicAction

section QuantumEntropyFinite

private lemma projWord_atomic_uniform (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    ∀ (N : ℕ) (j : Fin (N + 1) → Fin J)
      (hj : ∀ r, MeasurableSet ((atomicPartition J).part (j r)))
      (f : Lp ℂ 2 (uniformCountMeasure J)),
      projWord (uniformCountMeasure J) W N (fun r ↦ (atomicPartition J).part (j r)) hj f =
        ((∏ r : Fin N, opMatrix J W (j r.succ) (j r.castSucc)) *
          ⟪basisVec J (j 0), f⟫) • basisVec J (j (Fin.last N))
  | 0, j, hj, f => by
    rw [projWord_zero]
    have h0 : (∏ r : Fin 0, opMatrix J W (j r.succ) (j r.castSucc)) = 1 := by simp
    rw [h0, one_mul]
    exact projSet_singleton_uniform J (j 0) f
  | N + 1, j, hj, f => by
    rw [projWord_succ]
    let j' : Fin (N + 1) → Fin J := fun k ↦ j k.castSucc
    have hj' : ∀ k, MeasurableSet ((atomicPartition J).part (j' k)) := fun k ↦ hj k.castSucc
    have hih := projWord_atomic_uniform J W N j' hj' f
    rw [comp_apply, comp_apply, hih, map_smul]
    have hlast : (atomicPartition J).part (j (Fin.last (N + 1))) =
        {(j (Fin.last (N + 1)) : Fin J)} := rfl
    simp_rw [hlast]
    rw [projSet_singleton_uniform]
    have hprod :
        ∏ r : Fin (N + 1), opMatrix J W (j r.succ) (j r.castSucc) =
          (∏ r : Fin N, opMatrix J W (j' r.succ) (j' r.castSucc)) *
            opMatrix J W (j (Fin.last (N + 1))) (j' (Fin.last N)) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    have hj0 : j' 0 = j 0 := rfl
    rw [inner_smul_right, hprod, hj0]
    congr 1
    simp only [opMatrix_apply]
    ring

theorem muNormSq_projWord_atomic_uniform (J : ℕ) [NeZero J]
    (W : Lp ℂ 2 (uniformCountMeasure J) →L[ℂ] Lp ℂ 2 (uniformCountMeasure J))
    (N : ℕ) (j : Fin (N + 1) → Fin J)
    (hj : ∀ r, MeasurableSet ((atomicPartition J).part (j r))) :
    muNormSq (uniformCountMeasure J)
      (projWord (uniformCountMeasure J) W N (fun r ↦ (atomicPartition J).part (j r)) hj) =
      (J : ℝ)⁻¹ * ∏ r : Fin N, ‖opMatrix J W (j r.succ) (j r.castSucc)‖ ^ 2 := by
  let T := projWord (uniformCountMeasure J) W N (fun r ↦ (atomicPartition J).part (j r)) hj
  let c : ℂ := ∏ r : Fin N, opMatrix J W (j r.succ) (j r.castSucc)
  have hmat : ∀ k l : Fin J,
      opMatrix J T k l =
        if k = j (Fin.last N) ∧ l = j 0 then c else 0 := by
    intro k l
    rw [opMatrix_apply]
    rw [projWord_atomic_uniform J W N j hj (basisVec J l), inner_smul_right,
      inner_basisVec_basisVec, inner_basisVec_basisVec]
    by_cases hk : k = j (Fin.last N) <;> by_cases hl : l = j 0 <;> simp [hk, hl, eq_comm, c]
  rw [muNormSq_finite_uniform]
  congr 1
  have hsum : ∑ l : Fin J, ∑ k : Fin J, ‖opMatrix J T k l‖ ^ 2 = ‖c‖ ^ 2 := by
    have hinner : ∀ l : Fin J,
        ∑ k : Fin J, ‖opMatrix J T k l‖ ^ 2 = if l = j 0 then ‖c‖ ^ 2 else 0 := by
      intro l
      by_cases hl : l = j 0
      · subst hl
        have hterm : ∀ k : Fin J,
            ‖opMatrix J T k (j 0)‖ ^ 2 = if k = j (Fin.last N) then ‖c‖ ^ 2 else 0 := by
          intro k
          rw [hmat k (j 0)]
          by_cases hk : k = j (Fin.last N) <;> simp [hk]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
        simp
      · rw [ite_eq_right_iff.2 (fun h ↦ (hl h).elim)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hmat k l, ite_eq_right_iff.2 (fun h ↦ (hl h.2).elim)]
        simp
    rw [Finset.sum_congr rfl fun l _ ↦ hinner l, Finset.sum_ite_eq']
    simp
  rw [hsum]
  dsimp only [c]
  rw [norm_prod, Finset.prod_pow]

private lemma sum_atomic_weight_eq (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    ∀ (N : ℕ) (b : Fin J),
      ∑ j : Fin N → Fin J,
        (J : ℝ)⁻¹ * ∏ r : Fin N,
          ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap
            ((Fin.snoc (α := fun _ ↦ Fin J) j b) r.succ)
            ((Fin.snoc (α := fun _ ↦ Fin J) j b) r.castSucc)‖ ^ 2 = (J : ℝ)⁻¹
  | 0, b => by
    simp
  | N + 1, b => by
    let P : Fin J → Fin J → ℝ := fun x y ↦
      ‖opMatrix J U.toLinearIsometry.toContinuousLinearMap x y‖ ^ 2
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 1) ↦ Fin J))
      (fun p : Fin J × (Fin N → Fin J) ↦
        (J : ℝ)⁻¹ * ∏ r : Fin (N + 1),
          P (Fin.snoc (α := fun _ ↦ Fin J) (Fin.snoc (α := fun _ ↦ Fin J) p.2 p.1) b r.succ)
            (Fin.snoc (α := fun _ ↦ Fin J) (Fin.snoc (α := fun _ ↦ Fin J) p.2 p.1) b r.castSucc))
      (fun j : Fin (N + 1) → Fin J ↦
        (J : ℝ)⁻¹ * ∏ r : Fin (N + 1),
          P (Fin.snoc (α := fun _ ↦ Fin J) j b r.succ)
            (Fin.snoc (α := fun _ ↦ Fin J) j b r.castSucc))
      (fun p ↦ by simp [Fin.snocEquiv_apply])]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (c : Fin J) (j' : Fin N → Fin J),
        (J : ℝ)⁻¹ * ∏ r : Fin (N + 1),
          P (Fin.snoc (α := fun _ ↦ Fin J) (Fin.snoc (α := fun _ ↦ Fin J) j' c) b r.succ)
            (Fin.snoc (α := fun _ ↦ Fin J) (Fin.snoc (α := fun _ ↦ Fin J) j' c) b r.castSucc) =
        ((J : ℝ)⁻¹ * ∏ r : Fin N,
          P (Fin.snoc (α := fun _ ↦ Fin J) j' c r.succ)
            (Fin.snoc (α := fun _ ↦ Fin J) j' c r.castSucc)) * P b c := by
      intro c j'
      rw [Fin.prod_univ_castSucc, mul_assoc]
      congr 1
      have hhead : ∏ r : Fin N,
            P (Fin.snoc (α := fun _ ↦ Fin J)
                (Fin.snoc (α := fun _ ↦ Fin J) j' c) b r.castSucc.succ)
              (Fin.snoc (α := fun _ ↦ Fin J)
                (Fin.snoc (α := fun _ ↦ Fin J) j' c) b r.castSucc.castSucc) =
          ∏ r : Fin N,
            P (Fin.snoc (α := fun _ ↦ Fin J) j' c r.succ)
              (Fin.snoc (α := fun _ ↦ Fin J) j' c r.castSucc) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h1 : r.castSucc.succ = r.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hlast : Fin.snoc (α := fun _ ↦ Fin J)
          (Fin.snoc (α := fun _ ↦ Fin J) j' c) b (Fin.last N).succ = b :=
        Fin.snoc_last _ _
      have hprev : Fin.snoc (α := fun _ ↦ Fin J)
          (Fin.snoc (α := fun _ ↦ Fin J) j' c) b (Fin.last N).castSucc = c := by
        rw [Fin.snoc_castSucc]
        exact Fin.snoc_last _ _
      rw [hhead, hlast, hprev]
    simp_rw [hsplit, ← Finset.sum_mul]
    have hsum_c : ∀ c : Fin J,
        ∑ j' : Fin N → Fin J, (J : ℝ)⁻¹ * ∏ r : Fin N,
          P (Fin.snoc (α := fun _ ↦ Fin J) j' c r.succ)
            (Fin.snoc (α := fun _ ↦ Fin J) j' c r.castSucc) = (J : ℝ)⁻¹ :=
      fun c ↦ sum_atomic_weight_eq J U N c
    simp_rw [hsum_c]
    rw [← Finset.mul_sum, sum_norm_sq_opMatrix_row J U b, mul_one]

/-- Exact finite-dimensional formula (`\label{h(finite)}`) for the `(N + 1)`-step quantum
partition entropy of any unitary `U` on `L²(Fin J, uniformCountMeasure J)` with respect to the
atomic partition `atomicPartition J`:
`h_U(atomicPartition J, N + 1) = log J + N * (J⁻¹ * ∑ a b, negMulLog ‖U_{ab}‖²)`. -/
theorem quantumPartitionEntropyStep_atomic_uniform (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) (N : ℕ) :
    quantumPartitionEntropyStep (uniformCountMeasure J)
        U.toLinearIsometry.toContinuousLinearMap (atomicPartition J) (N + 1) =
      Real.log J +
        (N : ℝ) * ((J : ℝ)⁻¹ * ∑ a : Fin J, ∑ b : Fin J,
          Real.negMulLog (‖opMatrix J U.toLinearIsometry.toContinuousLinearMap a b‖ ^ 2)) := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  let P : Fin J → Fin J → ℝ := fun a b ↦ ‖opMatrix J Uop a b‖ ^ 2
  let w : ∀ n : ℕ, (Fin (n + 1) → Fin J) → ℝ := fun n j ↦
    (J : ℝ)⁻¹ * ∏ r : Fin n, P (j r.succ) (j r.castSucc)
  have hstep : ∀ n : ℕ,
      quantumPartitionEntropyStep (uniformCountMeasure J) Uop (atomicPartition J) (n + 1) =
        ∑ j : Fin (n + 1) → Fin J, Real.negMulLog (w n j) := by
    intro n
    rw [quantumPartitionEntropyStep_succ]
    refine Finset.sum_congr rfl fun (j : Fin (n + 1) → Fin J) _ ↦ ?_
    rw [muNormSq_projWord_atomic_uniform]
  induction N with
  | zero =>
    rw [hstep 0, Nat.cast_zero, zero_mul, add_zero]
    have hw0 : ∀ j : Fin 1 → Fin J, Real.negMulLog (w 0 j) = Real.negMulLog (J : ℝ)⁻¹ :=
      fun j ↦ by simp [w]
    simp_rw [hw0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Real.negMulLog_def]
    dsimp only
    rw [Real.log_inv]
    have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne J)
    simp only [Nat.zero_add, Fintype.card_fin, pow_one]
    field_simp [hJ]
  | succ N ih =>
    rw [hstep (N + 1)]
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 2) ↦ Fin J))
      (fun p : Fin J × (Fin (N + 1) → Fin J) ↦
        Real.negMulLog (w (N + 1) (Fin.snoc (α := fun _ ↦ Fin J) p.2 p.1)))
      (fun j : Fin (N + 2) → Fin J ↦ Real.negMulLog (w (N + 1) j))
      (fun p ↦ by simp [Fin.snocEquiv_apply])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hw_split : ∀ (j' : Fin (N + 1) → Fin J) (a : Fin J),
        w (N + 1) (Fin.snoc (α := fun _ ↦ Fin J) j' a) = w N j' * P a (j' (Fin.last N)) := by
      intro j' a
      dsimp only [w]
      rw [Fin.prod_univ_castSucc, mul_assoc]
      congr 1
      have hhead : ∏ r : Fin N,
            P (Fin.snoc (α := fun _ ↦ Fin J) j' a r.castSucc.succ)
              (Fin.snoc (α := fun _ ↦ Fin J) j' a r.castSucc.castSucc) =
          ∏ r : Fin N, P (j' r.succ) (j' r.castSucc) := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h1 : r.castSucc.succ = r.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hlast : Fin.snoc (α := fun _ ↦ Fin J) j' a (Fin.last N).succ = a :=
        Fin.snoc_last _ _
      have hprev : Fin.snoc (α := fun _ ↦ Fin J) j' a (Fin.last N).castSucc = j' (Fin.last N) :=
        Fin.snoc_castSucc _ _ _
      rw [hhead, hlast, hprev]
    have hdecomp : ∀ (j' : Fin (N + 1) → Fin J) (a : Fin J),
        Real.negMulLog (w (N + 1) (Fin.snoc (α := fun _ ↦ Fin J) j' a)) =
          P a (j' (Fin.last N)) * Real.negMulLog (w N j') +
            w N j' * Real.negMulLog (P a (j' (Fin.last N))) := by
      intro j' a
      rw [hw_split, Real.negMulLog_mul]
    simp_rw [hdecomp, Finset.sum_add_distrib]
    have hfirst :
        ∑ j' : Fin (N + 1) → Fin J,
            ∑ a : Fin J, P a (j' (Fin.last N)) * Real.negMulLog (w N j') =
          quantumPartitionEntropyStep (uniformCountMeasure J) Uop (atomicPartition J)
            (N + 1) := by
      rw [hstep N]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [← Finset.sum_mul, sum_norm_sq_opMatrix_col J U (j' (Fin.last N)), one_mul]
    have hsecond :
        ∑ j' : Fin (N + 1) → Fin J,
            ∑ a : Fin J, w N j' * Real.negMulLog (P a (j' (Fin.last N))) =
          (J : ℝ)⁻¹ * ∑ a : Fin J, ∑ b : Fin J, Real.negMulLog (P a b) := by
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 1) ↦ Fin J))
        (fun p : Fin J × (Fin N → Fin J) ↦
          ∑ a : Fin J, w N (Fin.snoc (α := fun _ ↦ Fin J) p.2 p.1) *
            Real.negMulLog (P a ((Fin.snoc (α := fun _ ↦ Fin J) p.2 p.1) (Fin.last N))))
        (fun j' : Fin (N + 1) → Fin J ↦
          ∑ a : Fin J, w N j' * Real.negMulLog (P a (j' (Fin.last N))))
        (fun p ↦ by simp [Fin.snocEquiv_apply])]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ (b : Fin J),
          ∑ j'' : Fin N → Fin J, ∑ a : Fin J,
              w N (Fin.snoc (α := fun _ ↦ Fin J) j'' b) *
                Real.negMulLog (P a (Fin.snoc (α := fun _ ↦ Fin J) j'' b (Fin.last N))) =
            ∑ a : Fin J, (J : ℝ)⁻¹ * Real.negMulLog (P a b) := by
        intro b
        have hlast : ∀ (j'' : Fin N → Fin J),
            Fin.snoc (α := fun _ ↦ Fin J) j'' b (Fin.last N) = b :=
          fun j'' ↦ Fin.snoc_last _ _
        simp_rw [hlast]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_mul, sum_atomic_weight_eq J U N b]
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfirst, hsecond, ih]
    push_cast
    ring

/-- Convergence of the normalized atomic-partition quantum entropy rate for any unitary `U` on
`L²(Fin J, uniformCountMeasure J)`. -/
theorem tendsto_quantumPartitionEntropyStep_div_atomic_uniform (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    Tendsto
      (fun n : ℕ ↦
        quantumPartitionEntropyStep (uniformCountMeasure J)
            U.toLinearIsometry.toContinuousLinearMap (atomicPartition J) n / (n : ℝ))
      atTop
      (𝓝 ((J : ℝ)⁻¹ * ∑ a : Fin J, ∑ b : Fin J,
        Real.negMulLog (‖opMatrix J U.toLinearIsometry.toContinuousLinearMap a b‖ ^ 2))) := by
  let C : ℝ := (J : ℝ)⁻¹ * ∑ a : Fin J, ∑ b : Fin J,
    Real.negMulLog (‖opMatrix J U.toLinearIsometry.toContinuousLinearMap a b‖ ^ 2)
  have hlin : Tendsto (fun n : ℕ ↦ C + (Real.log J - C) / (n : ℝ)) atTop (𝓝 C) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (Real.log J - C) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hdiv
  refine hlin.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ N =>
    have hn0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    dsimp only
    rw [quantumPartitionEntropyStep_atomic_uniform]
    change C + (Real.log J - C) / ((N + 1 : ℕ) : ℝ) =
      (Real.log J + (N : ℝ) * C) / ((N + 1 : ℕ) : ℝ)
    push_cast
    field_simp [hn0]
    ring

/-- **Formula (`\label{h(finite)}`) on the atomic partition**: for any unitary `U` on
`L²(Fin J, uniformCountMeasure J)`,
`h_U(atomicPartition J) = J⁻¹ * ∑ a b, negMulLog ‖U_{ab}‖²`. -/
theorem quantumPartitionEntropy_atomic_uniform (J : ℕ) [NeZero J]
    (U : Lp ℂ 2 (uniformCountMeasure J) ≃ₗᵢ[ℂ] Lp ℂ 2 (uniformCountMeasure J)) :
    quantumPartitionEntropy (uniformCountMeasure J)
        U.toLinearIsometry.toContinuousLinearMap (atomicPartition J) =
      (J : ℝ)⁻¹ * ∑ a : Fin J, ∑ b : Fin J,
        Real.negMulLog (‖opMatrix J U.toLinearIsometry.toContinuousLinearMap a b‖ ^ 2) := by
  rw [quantumPartitionEntropy_def]
  exact (tendsto_quantumPartitionEntropyStep_div_atomic_uniform J U).limsup_eq

/-- Measurable equivalence on `Fin J` associated to a permutation `σ : Equiv.Perm (Fin J)`. -/
def permMeasurableEquiv (J : ℕ) (σ : Equiv.Perm (Fin J)) : Fin J ≃ᵐ Fin J where
  toEquiv := σ
  measurable_toFun := measurable_of_finite σ
  measurable_invFun := measurable_of_finite σ.symm

theorem permMeasurableEquiv_def (J : ℕ) (σ : Equiv.Perm (Fin J)) :
    permMeasurableEquiv J σ =
      { toEquiv := σ
        measurable_toFun := measurable_of_finite σ
        measurable_invFun := measurable_of_finite σ.symm } := by
  rw [permMeasurableEquiv]

@[simp]
theorem coe_permMeasurableEquiv (J : ℕ) (σ : Equiv.Perm (Fin J)) :
    (permMeasurableEquiv J σ : Fin J → Fin J) = σ := by
  rw [permMeasurableEquiv_def]
  rfl

theorem measurePreserving_permMeasurableEquiv (J : ℕ) (σ : Equiv.Perm (Fin J)) :
    MeasurePreserving (permMeasurableEquiv J σ) (uniformCountMeasure J)
      (uniformCountMeasure J) := by
  have hcount : MeasurePreserving (permMeasurableEquiv J σ) Measure.count Measure.count := by
    refine ⟨(permMeasurableEquiv J σ).measurable, ?_⟩
    ext s _
    rw [Measure.map_apply (permMeasurableEquiv J σ).measurable MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete]
    have hpre : (⇑(permMeasurableEquiv J σ) : Fin J → Fin J) ⁻¹' s =
        (⇑σ : Fin J → Fin J) ⁻¹' s := rfl
    rw [hpre, Set.encard_preimage_of_bijective σ.bijective s]
  exact hcount.smul_measure (J : ℝ≥0∞)⁻¹

/-- **Vanishing of `h(U_σ)` (`\label{UF=F}` and finite case)**: the quantum entropy of any
permutation unitary `U_σ` on `L²(Fin J, uniformCountMeasure J)` is `0`. -/
theorem quantumEntropy_perm_uniform (J : ℕ) [NeZero J] (σ : Equiv.Perm (Fin J)) :
    quantumEntropy (uniformCountMeasure J)
        (koopmanEquiv (uniformCountMeasure J) (permMeasurableEquiv J σ)
          (measurePreserving_permMeasurableEquiv J σ)).toLinearIsometry.toContinuousLinearMap =
      0 := by
  rw [quantumEntropy_koopmanEquiv_eq_kolmogorovSinaiEntropy]
  have hp : 1 ≤ orderOf σ := orderOf_pos σ
  have hid : (permMeasurableEquiv J σ : Fin J → Fin J)^[orderOf σ] = id := by
    rw [coe_permMeasurableEquiv, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one σ]
    rfl
  have hmp := measurePreserving_permMeasurableEquiv J σ
  exact hmp.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id hp hid

end QuantumEntropyFinite

end Papers.arxiv_2112_15073
