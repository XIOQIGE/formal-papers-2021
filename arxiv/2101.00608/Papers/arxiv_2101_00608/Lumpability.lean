module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
public import PaperLib.Probability.MarkovChain.TimeReversal
public import PaperLib.Probability.MarkovProcess.Lumpability
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Basic

import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary SFT Markov Measures, Backward $g$-Functions, and Kemeny–Snell Lumpability

Stationary finite-state Markov chains on one-sided subshifts of finite type, Perron–Frobenius
uniqueness and Cesàro ergodic convergence for irreducible row-stochastic matrices, the backward
Markov transition ratio and $g$-function, and Kemeny–Snell strong versus weak lumpability.

## Main declarations
- Irreducible stochastic matrices & Cesàro convergence: `Matrix.rowStochastic.IsIrreducible`,
  `Matrix.rowStochastic.isIrreducible_iff_transitionMatrix_supportRel`,
  `Matrix.rowStochastic.IsIrreducible.existsUnique_stationaryPMF`,
  `Matrix.rowStochastic.stationaryPMF`, `Matrix.rowStochastic.invariant_stationaryPMF`,
  `Matrix.rowStochastic.stationaryPMF_unique`, `Matrix.rowStochastic.stationaryPMF_pos`,
  `Matrix.rowStochastic.stationaryPMF_toReal_pos`,
  `Matrix.rowStochastic.vecMul_stationaryPMF_toNNReal`,
  `Matrix.rowStochastic.vecMul_stationaryPMF_toReal`,
  `Matrix.rowStochastic.IsIrreducible.tendsto_cesaro_pow_stationaryPMF`.
- SFT Markov measures & backward Markov $g$-function:
  `Dynamics.markovChainLaw_compl_oneSidedMarkovSet_eq_zero`, `Dynamics.sftMarkovMeasure`,
  `Dynamics.map_subtype_val_sftMarkovMeasure`, `Dynamics.sftMarkovMeasure_oneSidedCylinder_cons`,
  `Dynamics.sftMarkovMeasure_real_oneSidedCylinder_cons`,
  `Dynamics.measurePreserving_oneSidedMarkovShift_sftMarkovMeasure`,
  `Dynamics.sftMarkovMeasure_real_oneSidedCylinder_pos`,
  `Dynamics.support_sftMarkovMeasure_stationaryPMF`, `Dynamics.markovBackwardRatio`,
  `Dynamics.markovBackwardRatio_eq_timeReversed_toReal`, `Dynamics.markovGFunction`,
  `Dynamics.branchWeight_markovGFunction`, `Dynamics.continuous_markovGFunction`,
  `Dynamics.oneSidedVar_markovGFunction_eq_zero`, `Dynamics.isOneSidedHolder_markovGFunction`,
  `Dynamics.markovGFunction_mem_Ioc`, `Dynamics.sftBranchTransferOp_markovGFunction_one`,
  `Dynamics.integral_sftMarkovMeasure_eq_sftBranchTransferOp`.
- Strong vs. weak lumpability & Kemeny–Snell theorem: `Matrix.rowStochastic.IsStronglyLumpable`,
  `rowStochastic.lumpedMatrix`, `rowStochastic.lumpedMatrix_val_apply`,
  `Matrix.rowStochastic.markovChainLaw_map_lumpedMatrix`,
  `Matrix.rowStochastic.IsIrreducible.lumpedMatrix`,
  `Matrix.rowStochastic.stationaryPMF_lumpedMatrix`, `Matrix.rowStochastic.IsWeaklyLumpableAt`,
  `Matrix.rowStochastic.tfae_isStronglyLumpable`,
  `Matrix.rowStochastic.exists_nontrivial_isStronglyLumpable`,
  `Matrix.rowStochastic.exists_isIrreducible_not_isStronglyLumpable`,
  `Matrix.rowStochastic.isWeaklyLumpableAt_and_not_isStronglyLumpable_absorbingFour`.

## Source correspondence
Corresponds to `main.tex`:
- Section `\label{sec:notation}` & Section `\label{sec:gmeasures}` (`(\ref{defspec})`):
  irreducible stochastic matrices, stationary vector $p$, SFT Markov measure $\mu_P$, and
  backward Markov $g$-function $g(x) = p_{x_0} P_{x_0, x_1} / p_{x_1}$ with dual transfer-operator
  invariance $\mathcal{L}_g^* \mu_P = \mu_P$ (`Dynamics.sftMarkovMeasure`,
  `Dynamics.markovGFunction`, `Dynamics.integral_sftMarkovMeasure_eq_sftBranchTransferOp`).
- Section `\label{sec:markovtomarkov}`, Theorem `\label{thm:lumpable}` (`\label{eqt:lumpable}`):
  strong vs. weak lumpability and Kemeny–Snell equivalence
  (`Matrix.rowStochastic.IsStronglyLumpable`, `rowStochastic.lumpedMatrix`,
  `Matrix.rowStochastic.IsWeaklyLumpableAt`, `Matrix.rowStochastic.tfae_isStronglyLumpable`).
- Section `\label{thm:decomp}` (`\label{tildeg}`): backward Markov ratio foundation for relative
  $g$-functions (`Dynamics.markovBackwardRatio`, `Dynamics.branchWeight_markovGFunction`).

## Formalization notes
None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Matrix _root_.Matrix.rowStochastic

namespace Matrix.rowStochastic

private lemma pmf_sum_toReal {A : Type*} [Fintype A] (p : PMF A) :
    ∑ a : A, (p a).toReal = 1 := by
  have hsum : ∑ a : A, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hsum, ENNReal.toReal_one]

section IrreducibleAndStationary
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A row-stochastic matrix `P` is irreducible if its real-valued cast matrix is irreducible. -/
def IsIrreducible (P : Matrix.rowStochastic ℝ≥0 A) : Prop :=
  (P.val.map (↑· : ℝ≥0 → ℝ)).IsIrreducible
theorem isIrreducible_def (P : Matrix.rowStochastic ℝ≥0 A) :
    IsIrreducible P = (P.val.map (↑· : ℝ≥0 → ℝ)).IsIrreducible := rfl
@[simp, grind =] theorem isIrreducible_iff {P : Matrix.rowStochastic ℝ≥0 A} :
    IsIrreducible P ↔ (P.val.map (↑· : ℝ≥0 → ℝ)).IsIrreducible := Iff.rfl

private lemma pow_pos_iff_of_pos_iff {M₁ M₂ : Matrix A A ℝ}
    (h₁ : ∀ i j, 0 ≤ M₁ i j) (h₂ : ∀ i j, 0 ≤ M₂ i j)
    (hpos : ∀ i j, 0 < M₁ i j ↔ 0 < M₂ i j) :
    ∀ (k : ℕ) (i j : A), 0 < (M₁ ^ k) i j ↔ 0 < (M₂ ^ k) i j
  | 0, _, _ => by simp
  | k + 1, i, j => by
    have hk₁ := fun a b ↦ Matrix.pow_apply_nonneg h₁ k a b
    have hk₂ := fun a b ↦ Matrix.pow_apply_nonneg h₂ k a b
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg (fun l _ ↦ mul_nonneg (hk₁ i l) (h₁ l j)),
      Finset.sum_pos_iff_of_nonneg (fun l _ ↦ mul_nonneg (hk₂ i l) (h₂ l j))]
    refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
    have ih := pow_pos_iff_of_pos_iff h₁ h₂ hpos k i l
    exact ⟨fun h ↦ mul_pos (ih.mp (pos_of_mul_pos_left h (h₁ l j)))
        ((hpos l j).mp (pos_of_mul_pos_right h (hk₁ i l))),
      fun h ↦ mul_pos (ih.mpr (pos_of_mul_pos_left h (h₂ l j)))
        ((hpos l j).mpr (pos_of_mul_pos_right h (hk₂ i l)))⟩

/-- Irreducibility of a row-stochastic matrix `P` is equivalent to irreducibility of the
`{0, 1}`-transition matrix of its support relation `P.val.supportRel`. -/
theorem isIrreducible_iff_transitionMatrix_supportRel {P : Matrix.rowStochastic ℝ≥0 A} :
    IsIrreducible P ↔ (Matrix.transitionMatrix ℝ P.val.supportRel).IsIrreducible := by
  have h₁ : ∀ i j : A, 0 ≤ (P.val.map (↑· : ℝ≥0 → ℝ)) i j := fun _ _ ↦ NNReal.coe_nonneg _
  have h₂ : ∀ i j : A, 0 ≤ Matrix.transitionMatrix ℝ P.val.supportRel i j :=
    Matrix.transitionMatrix_nonneg ℝ P.val.supportRel
  have hpos : ∀ i j : A,
      0 < (P.val.map (↑· : ℝ≥0 → ℝ)) i j ↔ 0 < Matrix.transitionMatrix ℝ P.val.supportRel i j :=
    fun i j ↦ by rw [Matrix.map_apply, NNReal.coe_pos, pos_iff_ne_zero, ← Matrix.supportRel_iff,
      Matrix.transitionMatrix_pos_iff]
  rw [isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos h₁,
    Matrix.isIrreducible_iff_exists_pow_pos h₂]
  exact forall₂_congr fun i j ↦ exists_congr fun k ↦
    and_congr_right fun _ ↦ pow_pos_iff_of_pos_iff h₁ h₂ hpos k i j

private lemma sum_vecMul_real (P : Matrix.rowStochastic ℝ≥0 A) (u : A → ℝ) :
    ∑ b : A, (u ᵥ* P.val.map (↑· : ℝ≥0 → ℝ)) b = ∑ a : A, u a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrow : ∑ b : A, (P.val a b : ℝ) = 1 :=
    mod_cast Matrix.sum_row_of_mem_rowStochastic P.property a
  rw [← Finset.mul_sum, hrow, mul_one]

private lemma map_coe_pow_apply (M : Matrix A A ℝ≥0) :
    ∀ (n : ℕ) (i j : A), ((M ^ n) i j : ℝ) = ((M.map (↑· : ℝ≥0 → ℝ)) ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [NNReal.coe_mul, map_coe_pow_apply M n i k, Matrix.map_apply]

private lemma exists_unique_probVec_vecMul [Nonempty A] {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) :
    ∃ u : A → ℝ, ((∀ a, 0 < u a) ∧ (∑ a, u a = 1) ∧ u ᵥ* P.val.map (↑· : ℝ≥0 → ℝ) = u) ∧
      ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
        w ᵥ* P.val.map (↑· : ℝ≥0 → ℝ) = w → w = u := by
  set M := P.val.map (↑· : ℝ≥0 → ℝ)
  obtain ⟨r, -, v, hv, hMv⟩ := hP.transpose.exists_mulVec_eq_smul
  have hvM : v ᵥ* M = r • v := by rwa [Matrix.mulVec_transpose] at hMv
  have hsum_v : 0 < ∑ a : A, v a := Finset.sum_pos (fun a _ ↦ hv a) Finset.univ_nonempty
  have hr : r = 1 := by
    have h := sum_vecMul_real P v; rw [hvM] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact mul_right_cancel₀ hsum_v.ne' (h.trans (one_mul _).symm)
  subst hr
  let u : A → ℝ := (∑ a : A, v a)⁻¹ • v
  have hu_pos : ∀ a, 0 < u a := fun a ↦ mul_pos (inv_pos.mpr hsum_v) (hv a)
  have hu_sum : ∑ a, u a = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_v.ne']
  have hu_inv : u ᵥ* M = u := by simp only [u, Matrix.smul_vecMul, hvM, one_smul]
  refine ⟨u, ⟨hu_pos, hu_sum, hu_inv⟩, fun w hw_nn hw_sum hw_inv ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_sum
  have hMu : Mᵀ *ᵥ u = (1 : ℝ) • u := by rw [Matrix.mulVec_transpose, hu_inv, one_smul]
  have hMw : Mᵀ *ᵥ w = (1 : ℝ) • w := by rw [Matrix.mulVec_transpose, hw_inv, one_smul]
  obtain ⟨c, -, rfl⟩ :=
    hP.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hu_pos hMu hw_nn hw0 hMw
  have hc : c = 1 := by simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum] using hw_sum
  rw [hc, one_smul]

section InvariantVecMul
variable [MeasurableSpace A] [MeasurableSingletonClass A]
private lemma invariant_iff_toReal_vecMul (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) :
    (toKernel P).Invariant p.toMeasure ↔
      (fun a ↦ (p a).toReal) ᵥ* P.val.map (↑· : ℝ≥0 → ℝ) = fun a ↦ (p a).toReal := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]
  refine ⟨fun h ↦ funext fun b ↦ ?_, fun h ↦ funext fun b ↦ NNReal.coe_injective ?_⟩
  · have hb := congrArg (fun f : A → ℝ≥0 ↦ (f b : ℝ)) h
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, NNReal.coe_sum, NNReal.coe_mul] at hb ⊢
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using hb
  · have hb := congrFun h b
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, NNReal.coe_sum, NNReal.coe_mul] at hb ⊢
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using hb
end InvariantVecMul

section StationaryPMF
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Every irreducible row-stochastic matrix on a nonempty finite state space admits a unique
stationary probability mass function. -/
theorem IsIrreducible.existsUnique_stationaryPMF {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) : ∃! p : PMF A, (toKernel P).Invariant p.toMeasure := by
  obtain ⟨u, ⟨hu_pos, hu_sum, hu_inv⟩, hu_uniq⟩ := exists_unique_probVec_vecMul hP
  have hsum_enn : ∑ a : A, ENNReal.ofReal (u a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (hu_pos a).le), hu_sum, ENNReal.ofReal_one]
  let p₀ : PMF A := PMF.ofFintype (fun a ↦ ENNReal.ofReal (u a)) hsum_enn
  have hp₀_toReal : (fun a ↦ (p₀ a).toReal) = u := funext fun a ↦ by
    simp [p₀, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hu_pos a).le]
  refine ⟨p₀, (invariant_iff_toReal_vecMul P p₀).mpr (by rwa [hp₀_toReal]), fun p hp ↦ ?_⟩
  have hpu := hu_uniq _ (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal p)
    ((invariant_iff_toReal_vecMul P p).mp hp)
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (p₀.apply_ne_top a)).mp
    ((congrFun hpu a).trans (congrFun hp₀_toReal a).symm)

/-- The unique stationary probability mass function of an irreducible row-stochastic matrix `P`. -/
noncomputable def stationaryPMF (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) : PMF A :=
  hP.existsUnique_stationaryPMF.choose
theorem stationaryPMF_def (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) :
    stationaryPMF P hP = hP.existsUnique_stationaryPMF.choose := rfl

/-- The measure associated with `stationaryPMF P hP` is invariant for `toKernel P`. -/
theorem invariant_stationaryPMF (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) :
    (toKernel P).Invariant (stationaryPMF P hP).toMeasure :=
  hP.existsUnique_stationaryPMF.choose_spec.1

/-- Uniqueness of `stationaryPMF P hP` among stationary probability mass functions for `P`. -/
theorem stationaryPMF_unique {P : Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P)
    {p : PMF A} (hp : (toKernel P).Invariant p.toMeasure) : p = stationaryPMF P hP :=
  hP.existsUnique_stationaryPMF.choose_spec.2 p hp

/-- Row-vector left invariance of `(stationaryPMF P hP ·).toNNReal` under `P.val`. -/
theorem vecMul_stationaryPMF_toNNReal (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) :
    (fun a ↦ (stationaryPMF P hP a).toNNReal) ᵥ* P.val =
      fun a ↦ (stationaryPMF P hP a).toNNReal :=
  (invariant_toKernel_toMeasure_iff_vecMul P (stationaryPMF P hP)).mp (invariant_stationaryPMF P hP)

/-- Real row-vector left invariance of `(stationaryPMF P hP ·).toReal` under `P`. -/
theorem vecMul_stationaryPMF_toReal (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) :
    (fun a ↦ (stationaryPMF P hP a).toReal) ᵥ* P.val.map (↑· : ℝ≥0 → ℝ) =
      fun a ↦ (stationaryPMF P hP a).toReal :=
  (invariant_iff_toReal_vecMul P (stationaryPMF P hP)).mp (invariant_stationaryPMF P hP)

/-- Every state has strictly positive real mass under `stationaryPMF P hP`. -/
theorem stationaryPMF_toReal_pos (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) (a : A) :
    0 < (stationaryPMF P hP a).toReal := by
  obtain ⟨u, ⟨hu_pos, -, -⟩, hu_uniq⟩ := exists_unique_probVec_vecMul hP
  exact congrFun (hu_uniq _ (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal _)
    (vecMul_stationaryPMF_toReal P hP)) a ▸ hu_pos a

/-- Every state has strictly positive `ℝ≥0∞` mass under `stationaryPMF P hP`. -/
theorem stationaryPMF_pos (P : Matrix.rowStochastic ℝ≥0 A) (hP : IsIrreducible P) (a : A) :
    0 < stationaryPMF P hP a := by
  by_contra! hle; have hpos := stationaryPMF_toReal_pos P hP a
  simp [nonpos_iff_eq_zero.mp hle] at hpos

/-- **Cesàro ergodic convergence for irreducible stochastic matrices**: for every `x, a : A`,
the Cesàro averages of `(P ^ n) x a` converge to `(stationaryPMF P hP a).toReal`. -/
theorem IsIrreducible.tendsto_cesaro_pow_stationaryPMF {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) (x a : A) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x a : ℝ))
      atTop (𝓝 (stationaryPMF P hP a).toReal) := by
  obtain ⟨u₀, ⟨-, -, -⟩, hu₀_uniq⟩ := exists_unique_probVec_vecMul hP
  have hu₀_eq : (fun b ↦ (stationaryPMF P hP b).toReal) = u₀ :=
    hu₀_uniq _ (fun _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal _) (vecMul_stationaryPMF_toReal P hP)
  let M : Matrix A A ℝ := P.val.map (↑· : ℝ≥0 → ℝ)
  have hpow_cast : ∀ (n : ℕ) (i j : A), ((P.val ^ n) i j : ℝ) = (M ^ n) i j :=
    map_coe_pow_apply P.val
  let S : ℕ → A → ℝ := fun N b ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (M ^ n) x b
  let S' : ℕ → A → ℝ := fun N ↦ if N = 0 then u₀ else S N
  let K : Set (A → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpow_nn : ∀ n b, 0 ≤ (M ^ n) x b := fun n b ↦ hpow_cast n x b ▸ NNReal.coe_nonneg _
  have hpow_sum : ∀ n, ∑ b : A, (M ^ n) x b = 1 := fun n ↦ by
    simp_rw [← hpow_cast n x]; exact_mod_cast sum_row_of_mem_rowStochastic (P ^ n).property x
  have hpow_le : ∀ n b, (M ^ n) x b ≤ 1 := fun n b ↦
    hpow_sum n ▸ Finset.single_le_sum (fun c _ ↦ hpow_nn n c) (Finset.mem_univ b)
  have hS'_sum : ∀ N, ∑ b : A, S' N b = 1 := fun N ↦ by
    by_cases hN : N = 0
    · simp [S', hN, ← hu₀_eq, pmf_sum_toReal]
    · simp only [S', ite_eq_right hN, S, ← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun n _ ↦ hpow_sum n, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)]
  have hS'_mem : ∀ N, S' N ∈ K := fun N b _ ↦ by
    have hnn : ∀ c, 0 ≤ S' N c := fun c ↦ by
      by_cases hN : N = 0
      · simp [S', hN, ← hu₀_eq, ENNReal.toReal_nonneg]
      · simp only [S', ite_eq_right hN, S]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonneg fun n _ ↦ hpow_nn n c)
    exact ⟨hnn b, hS'_sum N ▸ Finset.single_le_sum (fun c _ ↦ hnn c) (Finset.mem_univ b)⟩
  have hS_eq : S' =ᶠ[atTop] S := by
    filter_upwards [Filter.eventually_ne_atTop 0] with N hN; simp [S', hN]
  have hdiff_tendsto : ∀ b : A, Tendsto (fun N : ℕ ↦ (S N ᵥ* M) b - S N b) atTop (𝓝 0) := fun b ↦ by
    have hstep : ∀ N : ℕ, (S N ᵥ* M) b - S N b = (N : ℝ)⁻¹ * ((M ^ N) x b - (M ^ 0) x b) :=
      fun N ↦ by
        have hvm : (S N ᵥ* M) b = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (M ^ (n + 1)) x b := by
          simp only [S, Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]
          congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ, Matrix.mul_apply]
        rw [hvm, show S N b = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (M ^ n) x b from rfl,
          ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun n ↦ (M ^ n) x b) N]
    simp_rw [hstep]
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hinv.mul_const (2 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    linarith [abs_sub ((M ^ N) x b) ((M ^ 0) x b),
      abs_of_nonneg (hpow_nn N b), hpow_le N b, abs_of_nonneg (hpow_nn 0 b), hpow_le 0 b]
  suffices hvec : Tendsto S atTop (𝓝 u₀) by
    have ha := tendsto_pi_nhds.mp hvec a
    rw [← congrFun hu₀_eq a] at ha; simpa only [S, hpow_cast] using ha
  refine (tendsto_of_subseq_tendsto fun ns hns ↦ ?_).congr' hS_eq
  obtain ⟨u, huK, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq fun k ↦ hS'_mem (ns k)
  refine ⟨φ, ?_⟩
  have hm_top : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ_mono.tendsto_atTop
  have hS_lim : Tendsto (S ∘ (ns ∘ φ)) atTop (𝓝 u) := hφ_lim.congr' (hS_eq.comp_tendsto hm_top)
  have hu_nn : ∀ b, 0 ≤ u b := fun b ↦ (huK b (Set.mem_univ b)).1
  have hu_sum : ∑ b : A, u b = 1 := by
    have hc : Continuous fun v : A → ℝ ↦ ∑ b : A, v b := by fun_prop
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hφ_lim)
      (by simp [Function.comp_def, hS'_sum])
  have hu_inv : u ᵥ* M = u := by
    ext b
    have hc : Continuous fun v : A → ℝ ↦ (v ᵥ* M) b - v b := by
      simp only [Matrix.vecMul, dotProduct]; fun_prop
    exact sub_eq_zero.mp (tendsto_nhds_unique (hc.continuousAt.tendsto.comp hS_lim)
      ((hdiff_tendsto b).comp hm_top))
  rwa [hu₀_uniq u hu_nn hu_sum hu_inv] at hφ_lim

end StationaryPMF
end IrreducibleAndStationary
end Matrix.rowStochastic

/-! ### SFT Markov Measures and the Backward Markov $g$-Function -/

open _root_.Dynamics
namespace Dynamics

private lemma measurableSet_oneSidedMarkovSet {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (T : A → A → Prop) :
    MeasurableSet (oneSidedMarkovSet T) := by
  rw [show oneSidedMarkovSet T =
      ⋂ n : ℕ, (fun x : ℕ → A ↦ (x n, x (n + 1))) ⁻¹' {p : A × A | T p.1 p.2} by
    ext x; simp [mem_oneSidedMarkovSet_iff, isOneSidedMarkovAdmissible_iff]]
  exact MeasurableSet.iInter fun n ↦ (Set.toFinite {p : A × A | T p.1 p.2}).measurableSet.preimage
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))

section SFTMarkovMeasure
variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma markovChainLaw_dirac_compl_oneSidedMarkovSet_eq_zero
    (P : Matrix.rowStochastic ℝ≥0 A) (x₀ : A) :
    markovChainLaw (Measure.dirac x₀) (Matrix.rowStochastic.toKernel P)
      (oneSidedMarkovSet P.val.supportRel)ᶜ = 0 := by
  have hcompl : (oneSidedMarkovSet P.val.supportRel)ᶜ =
      ⋃ n : ℕ, {x : ℕ → A | P.val (x n) (x (n + 1)) = 0} := by
    ext x; simp [mem_oneSidedMarkovSet_iff, isOneSidedMarkovAdmissible_iff, Matrix.supportRel_iff]
  rw [hcompl, measure_iUnion_null_iff]; intro n
  let Z : Set (A × A) := {p : A × A | P.val p.1 p.2 = 0}
  have hset : {x : ℕ → A | P.val (x n) (x (n + 1)) = 0} =
      ⋃ p ∈ Z, (fun x : ℕ → A ↦ (x n, x (n + 1))) ⁻¹' {p} := by ext x; simp [Z]
  rw [hset, measure_biUnion_null_iff Z.to_countable]; rintro ⟨a, b⟩ hP0
  have hpair : Measurable fun x : ℕ → A ↦ (x n, x (n + 1)) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [← Measure.map_apply hpair (measurableSet_singleton (a, b)),
    markovChainLaw_map_pair_succ (Measure.dirac x₀) (Matrix.rowStochastic.toKernel P) n,
    ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
    setLIntegral_congr_fun (measurableSet_singleton a) fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz, Matrix.rowStochastic.toKernel_apply_singleton,
        show P.val a b = 0 from hP0, ENNReal.coe_zero]]
  simp

/-- The path law `markovChainLaw ν (toKernel P)` assigns measure zero to the complement of
`oneSidedMarkovSet P.val.supportRel`. -/
theorem markovChainLaw_compl_oneSidedMarkovSet_eq_zero
    (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A) :
    markovChainLaw ν (Matrix.rowStochastic.toKernel P)
      (oneSidedMarkovSet P.val.supportRel)ᶜ = 0 := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_oneSidedMarkovSet P.val.supportRel).compl
      (Kernel.aemeasurable _)]
  simp [markovChainLaw_dirac_compl_oneSidedMarkovSet_eq_zero P]

/-- The **SFT Markov measure** on `OneSidedMarkovSpace P.val.supportRel` pulled back from
`markovChainLaw ν (Matrix.rowStochastic.toKernel P)` along `Subtype.val`. -/
noncomputable def sftMarkovMeasure (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A) :
    Measure (OneSidedMarkovSpace P.val.supportRel) :=
  Measure.comap Subtype.val (markovChainLaw ν (Matrix.rowStochastic.toKernel P))
theorem sftMarkovMeasure_def (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A) :
    sftMarkovMeasure P ν =
      Measure.comap Subtype.val (markovChainLaw ν (Matrix.rowStochastic.toKernel P)) := rfl

/-- Pushing `sftMarkovMeasure P ν` forward along `Subtype.val` recovers `markovChainLaw`. -/
theorem map_subtype_val_sftMarkovMeasure (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A) :
    (sftMarkovMeasure P ν).map Subtype.val =
      markovChainLaw ν (Matrix.rowStochastic.toKernel P) := by
  rw [sftMarkovMeasure_def, map_comap_subtype_coe (measurableSet_oneSidedMarkovSet _)]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (markovChainLaw_compl_oneSidedMarkovSet_eq_zero P ν))

/-- `sftMarkovMeasure P ν` is a finite measure whenever `ν` is a finite measure. -/
instance instIsFiniteMeasureSftMarkovMeasure (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A)
    [IsFiniteMeasure ν] : IsFiniteMeasure (sftMarkovMeasure P ν) := by
  refine ⟨?_⟩
  rw [sftMarkovMeasure_def, comap_subtype_coe_apply (measurableSet_oneSidedMarkovSet _)]
  exact measure_lt_top _ _

/-- `sftMarkovMeasure P ν` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureSftMarkovMeasure (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sftMarkovMeasure P ν) := by
  refine ⟨?_⟩
  have hmap :=
    congrArg (fun μ : Measure (ℕ → A) ↦ μ Set.univ) (map_subtype_val_sftMarkovMeasure P ν)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at hmap
  exact hmap.trans measure_univ

/-- Cylinder measure formula for `sftMarkovMeasure P ν` in `ℝ≥0∞`. -/
theorem sftMarkovMeasure_oneSidedCylinder_cons (P : Matrix.rowStochastic ℝ≥0 A) (ν : Measure A)
    (a₀ : A) {n : ℕ} (w : Fin n → A) :
    sftMarkovMeasure P ν (oneSidedCylinder P.val.supportRel (Fin.cons a₀ w : Fin (n + 1) → A)) =
      ν {a₀} * ∏ j : Fin n,
        (P.val ((Fin.cons a₀ w : Fin (n + 1) → A) j.castSucc)
          ((Fin.cons a₀ w : Fin (n + 1) → A) j.succ) : ℝ≥0∞) := by
  let u : Fin (n + 1) → A := Fin.cons a₀ w
  let πn : (ℕ → A) → (Fin (n + 1) → A) := fun x i ↦ x i.1
  have hπn : Measurable πn := by fun_prop
  have hpre : Subtype.val ⁻¹' (πn ⁻¹' ({u} : Set (Fin (n + 1) → A))) =
      oneSidedCylinder P.val.supportRel u := by
    ext x; simp [πn, mem_oneSidedCylinder_iff, funext_iff]
  rw [← hpre, ← Measure.map_apply measurable_subtype_coe (hπn (measurableSet_singleton u)),
    map_subtype_val_sftMarkovMeasure, ← Measure.map_apply hπn (measurableSet_singleton u),
    markovChainLaw_map_prefix_apply_singleton]
  simp [u]

/-- Real cylinder measure formula for `sftMarkovMeasure P ν`. -/
theorem sftMarkovMeasure_real_oneSidedCylinder_cons (P : Matrix.rowStochastic ℝ≥0 A)
    (ν : Measure A) (a₀ : A) {n : ℕ} (w : Fin n → A) :
    (sftMarkovMeasure P ν).real
        (oneSidedCylinder P.val.supportRel (Fin.cons a₀ w : Fin (n + 1) → A)) =
      ν.real {a₀} * ∏ j : Fin n,
        (P.val ((Fin.cons a₀ w : Fin (n + 1) → A) j.castSucc)
          ((Fin.cons a₀ w : Fin (n + 1) → A) j.succ) : ℝ) := by
  rw [Measure.real, Measure.real, sftMarkovMeasure_oneSidedCylinder_cons, ENNReal.toReal_mul,
    ENNReal.toReal_prod]; rfl

/-- If a finite initial measure `ν` is invariant under `toKernel P`, then `sftMarkovMeasure P ν`
is shift-invariant under `oneSidedMarkovShift P.val.supportRel`. -/
theorem measurePreserving_oneSidedMarkovShift_sftMarkovMeasure
    {P : Matrix.rowStochastic ℝ≥0 A} {ν : Measure A} [IsFiniteMeasure ν]
    (hν : (Matrix.rowStochastic.toKernel P).Invariant ν) :
    MeasurePreserving (oneSidedMarkovShift P.val.supportRel)
      (sftMarkovMeasure P ν) (sftMarkovMeasure P ν) := by
  refine ⟨measurable_oneSidedMarkovShift P.val.supportRel, ?_⟩
  apply (MeasurableEmbedding.subtype_coe (measurableSet_oneSidedMarkovSet _)).map_injective
  have hcomp : Subtype.val ∘ oneSidedMarkovShift P.val.supportRel =
      shift A ∘ (Subtype.val : OneSidedMarkovSpace P.val.supportRel → (ℕ → A)) := by ext x n; rfl
  rw [Measure.map_map measurable_subtype_coe (measurable_oneSidedMarkovShift _), hcomp,
    ← Measure.map_map measurable_shift measurable_subtype_coe, map_subtype_val_sftMarkovMeasure,
    hν.measurePreserving_shift_markovChainLaw.map_eq]

/-- Every nonempty cylinder in `OneSidedMarkovSpace P.val.supportRel` has strictly positive real
measure under the stationary SFT Markov measure of an irreducible stochastic matrix `P`. -/
theorem sftMarkovMeasure_real_oneSidedCylinder_pos [Nonempty A]
    {P : Matrix.rowStochastic ℝ≥0 A} (hP : Matrix.rowStochastic.IsIrreducible P)
    {n : ℕ} (w : Fin n → A) (hw : (oneSidedCylinder P.val.supportRel w).Nonempty) :
    0 < (sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure).real
      (oneSidedCylinder P.val.supportRel w) := by
  obtain ⟨x, hx⟩ := hw
  cases n with
  | zero =>
    have huniv : oneSidedCylinder P.val.supportRel w = Set.univ := by
      ext y; simp [mem_oneSidedCylinder_iff]
    rw [huniv, probReal_univ]; exact zero_lt_one
  | succ m =>
    rw [← Fin.cons_self_tail w, sftMarkovMeasure_real_oneSidedCylinder_cons, Fin.cons_self_tail]
    have hp0 : 0 < (Matrix.rowStochastic.stationaryPMF P hP).toMeasure.real {w 0} := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact Matrix.rowStochastic.stationaryPMF_toReal_pos P hP (w 0)
    refine mul_pos hp0 (Finset.prod_pos fun j _ ↦ ?_)
    have hj0 : x.1 j.1 = w j.castSucc := mem_oneSidedCylinder_iff.mp hx j.castSucc
    have hj1 : x.1 (j.1 + 1) = w j.succ := mem_oneSidedCylinder_iff.mp hx j.succ
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Matrix.supportRel_iff.mp (hj0 ▸ hj1 ▸ x.2 j.1)))

/-- Over any finite topological alphabet, the stationary SFT Markov measure of an irreducible
stochastic matrix has full topological support `Set.univ`. -/
theorem support_sftMarkovMeasure_stationaryPMF [Nonempty A] [TopologicalSpace A]
    {P : Matrix.rowStochastic ℝ≥0 A} (hP : Matrix.rowStochastic.IsIrreducible P) :
    Measure.support (sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure) =
      Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, Measure.mem_support_iff_forall]; intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU; obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV; obtain ⟨F, t, ht, hFV⟩ := hV
  let w : Fin (F.sup id + 1) → A := fun j ↦ x.1 j.1
  have hsub : oneSidedCylinder P.val.supportRel w ⊆ U := fun y hy ↦
    hVU (hFV fun k hk ↦ (mem_oneSidedCylinder_iff.mp hy
      ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩) ▸ mem_of_mem_nhds (ht k))
  have hpos_real := sftMarkovMeasure_real_oneSidedCylinder_pos hP w
    ⟨x, mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl⟩
  have hpos : 0 < sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure
      (oneSidedCylinder P.val.supportRel w) := by
    by_contra! hle; simp [Measure.real, nonpos_iff_eq_zero.mp hle] at hpos_real
  exact hpos.trans_le (measure_mono hsub)

end SFTMarkovMeasure

section BackwardMarkovGFunction
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The **backward Markov transition ratio** `p_a P_{a, a'} / p_{a'}` associated with `P` and
`p : PMF A` (returning `0` via real division by `0` if `(p a').toReal = 0`). -/
noncomputable def markovBackwardRatio (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (a a' : A) : ℝ := (p a).toReal * (P.val a a' : ℝ) / (p a').toReal
theorem markovBackwardRatio_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (a a' : A) :
    markovBackwardRatio P p a a' = (p a).toReal * (P.val a a' : ℝ) / (p a').toReal := rfl
@[simp, grind =] theorem markovBackwardRatio_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (a a' : A) : markovBackwardRatio P p a a' =
      (p a).toReal * (P.val a a' : ℝ) / (p a').toReal := rfl

/-- When `0 < p a'`, `markovBackwardRatio P p a a'` equals the real singleton transition weight
`(((toKernel P).timeReversed p.toMeasure) a' {a}).toReal` of the countable time-reversed kernel. -/
theorem markovBackwardRatio_eq_timeReversed_toReal [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) {a a' : A} (hpa' : 0 < p a') :
    markovBackwardRatio P p a a' =
      (((Matrix.rowStochastic.toKernel P).timeReversed p.toMeasure) a' {a}).toReal := by
  have hpos : 0 < p.toMeasure {a'} := by
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [Kernel.timeReversed_apply_singleton_of_pos_of_lt_top _ _ hpos (measure_lt_top _ _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.coe_toReal, markovBackwardRatio_def, div_eq_inv_mul]

/-- The **Markov $g$-function** `g(x) = p_{x_0} P_{x_0, x_1} / p_{x_1}` on
`OneSidedMarkovSpace P.val.supportRel`. -/
noncomputable def markovGFunction (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (x : OneSidedMarkovSpace P.val.supportRel) : ℝ := markovBackwardRatio P p (x.1 0) (x.1 1)
theorem markovGFunction_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    markovGFunction P p x = markovBackwardRatio P p (x.1 0) (x.1 1) := rfl
@[simp, grind =] theorem markovGFunction_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    markovGFunction P p x = markovBackwardRatio P p (x.1 0) (x.1 1) := rfl

/-- Evaluating `branchWeight` for `markovGFunction P p` at `a` and `x` yields
`markovBackwardRatio P p a (x.1 0)` identically on all of `OneSidedMarkovSpace P.val.supportRel`. -/
theorem branchWeight_markovGFunction (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (a : A) (x : OneSidedMarkovSpace P.val.supportRel) :
    branchWeight P.val.supportRel (markovGFunction P p) a x =
      markovBackwardRatio P p a (x.1 0) := by
  by_cases hx : x ∈ oneSidedBranchDomain P.val.supportRel a
  · rw [branchWeight_of_mem hx, markovGFunction_apply, oneSidedInverseBranch_of_mem hx,
      oneSidedMarkovCons_val_zero, oneSidedMarkovCons_val_succ]
  · rw [branchWeight_of_notMem hx]
    have h0 : P.val a (x.1 0) = 0 := by
      simpa [mem_oneSidedBranchDomain_iff, Matrix.supportRel_iff] using hx
    simp [markovBackwardRatio_apply, h0]

/-- Over a discrete alphabet, `markovGFunction P p` is locally constant and hence continuous. -/
theorem continuous_markovGFunction [TopologicalSpace A] [DiscreteTopology A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) : Continuous (markovGFunction P p) := by
  change Continuous ((fun q : A × A ↦ markovBackwardRatio P p q.1 q.2) ∘
    fun x : OneSidedMarkovSpace P.val.supportRel ↦ (x.1 0, x.1 1))
  exact continuous_of_discreteTopology.comp
    (((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_apply 1).comp continuous_subtype_val))

/-- `oneSidedVar n (markovGFunction P p)` vanishes for all `2 ≤ n`. -/
theorem oneSidedVar_markovGFunction_eq_zero (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (hn : 2 ≤ n) : oneSidedVar n (markovGFunction P p) = 0 := by
  refine le_antisymm ?_ (oneSidedVar_nonneg n _)
  rw [oneSidedVar_def]; refine Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ ?_) le_rfl
  simp [hr, markovGFunction_apply, oneSidedAgreesUpTo_iff.mp hxy 0 (by omega),
    oneSidedAgreesUpTo_iff.mp hxy 1 (by omega)]

/-- For every `0 < ρ`, `markovGFunction P p` is symbolically `ρ`-Hölder on
`OneSidedMarkovSpace P.val.supportRel`. -/
theorem isOneSidedHolder_markovGFunction (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {ρ : ℝ} (hρ : 0 < ρ) : IsOneSidedHolder ρ (markovGFunction P p) := by
  let S : ℝ := ∑ q : A × A, |markovBackwardRatio P p q.1 q.2|
  let H : ℝ := max (2 * S) (2 * S / ρ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hH0 : 0 ≤ H := le_trans (by positivity) (le_max_left _ _)
  have hS : ∀ x : OneSidedMarkovSpace P.val.supportRel, |markovGFunction P p x| ≤ S := fun x ↦
    Finset.single_le_sum (f := fun q : A × A ↦ |markovBackwardRatio P p q.1 q.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x.1 0, x.1 1))
  refine (isOneSidedHolder_of_bounds hρ hS0 hH0 hS fun n x y hxy ↦ ?_).1
  have h2S : |markovGFunction P p x - markovGFunction P p y| ≤ 2 * S := by
    linarith [abs_sub (markovGFunction P p x) (markovGFunction P p y), hS x, hS y]
  rcases n with _ | _ | m
  · rw [pow_zero, mul_one]; exact h2S.trans (le_max_left _ _)
  · rw [pow_one]; exact h2S.trans ((div_le_iff₀ hρ).mp (le_max_right _ _))
  · rw [markovGFunction_apply, markovGFunction_apply, oneSidedAgreesUpTo_iff.mp hxy 0 (by omega),
      oneSidedAgreesUpTo_iff.mp hxy 1 (by omega), sub_self, abs_zero]
    exact mul_nonneg hH0 (pow_nonneg hρ.le _)

section MeasurableBackward
variable [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma sum_markovBackwardRatio_eq_one {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (a' : A) : ∑ a : A, markovBackwardRatio P p a a' = 1 := by
  have h0 := congrArg (fun f : A → ℝ≥0 ↦ (f a' : ℝ))
    ((Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul P p).mp hp_inv)
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at h0
  have ha' : ∑ a : A, (p a).toReal * (P.val a a' : ℝ) = (p a').toReal := by
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using h0
  simp only [markovBackwardRatio_apply]
  rw [← Finset.sum_div, ha', div_self (ENNReal.toReal_pos (hp_pos a').ne' (p.apply_ne_top a')).ne']

/-- When `p` is `P`-stationary and strictly positive, `markovGFunction P p` takes values strictly
in `(0, 1]` on `OneSidedMarkovSpace P.val.supportRel`. -/
theorem markovGFunction_mem_Ioc {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (x : OneSidedMarkovSpace P.val.supportRel) :
    markovGFunction P p x ∈ Set.Ioc 0 1 := by
  have hp0 : 0 < (p (x.1 0)).toReal := ENNReal.toReal_pos (hp_pos _).ne' (p.apply_ne_top _)
  have hp1 : 0 < (p (x.1 1)).toReal := ENNReal.toReal_pos (hp_pos _).ne' (p.apply_ne_top _)
  have hP01 : 0 < (P.val (x.1 0) (x.1 1) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Matrix.supportRel_iff.mp (x.2 0)))
  refine ⟨?_, ?_⟩
  · rw [markovGFunction_apply, markovBackwardRatio_apply]; exact div_pos (mul_pos hp0 hP01) hp1
  · rw [markovGFunction_apply, ← sum_markovBackwardRatio_eq_one hp_inv hp_pos (x.1 1)]
    exact Finset.single_le_sum (f := fun a ↦ markovBackwardRatio P p a (x.1 1))
      (fun a _ ↦ by rw [markovBackwardRatio_apply]; positivity) (Finset.mem_univ (x.1 0))

/-- Normalization identity `L_g 1 = 1` for the branch transfer operator associated with
`markovGFunction P p` when `p` is `P`-stationary and strictly positive. -/
theorem sftBranchTransferOp_markovGFunction_one {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (x : OneSidedMarkovSpace P.val.supportRel) :
    sftBranchTransferOp P.val.supportRel (markovGFunction P p) (fun _ ↦ 1) x = 1 := by
  simp_rw [sftBranchTransferOp_def, mul_one, branchWeight_markovGFunction]
  exact sum_markovBackwardRatio_eq_one hp_inv hp_pos (x.1 0)

private lemma map_restrict_atom_eq_withDensity {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (a : A) :
    (((sftMarkovMeasure P p.toMeasure).restrict (oneSidedAtomSet P.val.supportRel a)).map
        (oneSidedMarkovShift P.val.supportRel)) =
      (sftMarkovMeasure P p.toMeasure).withDensity
        (fun z ↦ ENNReal.ofReal (branchWeight P.val.supportRel (markovGFunction P p) a z)) := by
  let T := P.val.supportRel
  let μ := sftMarkovMeasure P p.toMeasure
  let μL := (μ.restrict (oneSidedAtomSet T a)).map (oneSidedMarkovShift T)
  let μR := μ.withDensity (fun z ↦ ENNReal.ofReal (branchWeight T (markovGFunction P p) a z))
  have hcons_eq : ∀ {m : ℕ} (b : A) (u : Fin m → A),
      μL (oneSidedCylinder T (Fin.cons b u : Fin (m + 1) → A)) =
        μR (oneSidedCylinder T (Fin.cons b u : Fin (m + 1) → A)) := fun {m} b u ↦ by
    let bu : Fin (m + 1) → A := Fin.cons b u
    have hcyl_m := measurableSet_oneSidedCylinder T bu
    have hpre_eq : oneSidedMarkovShift T ⁻¹' oneSidedCylinder T bu ∩ oneSidedAtomSet T a =
        oneSidedCylinder T (Fin.cons a bu : Fin (m + 2) → A) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, mem_oneSidedCylinder_iff,
        oneSidedMarkovShift_val_apply, mem_oneSidedAtomSet_iff]
      exact ⟨fun ⟨h1, h0⟩ ↦ Fin.cases h0 (fun j ↦ h1 j), fun h ↦ ⟨fun j ↦ h j.succ, h 0⟩⟩
    have hL : μL (oneSidedCylinder T bu) = p a * ((P.val a b : ℝ≥0∞) *
        ∏ j : Fin m, (P.val (bu j.castSucc) (bu j.succ) : ℝ≥0∞)) := by
      rw [Measure.map_apply (measurable_oneSidedMarkovShift T) hcyl_m,
        Measure.restrict_apply ((measurable_oneSidedMarkovShift T) hcyl_m), hpre_eq,
        sftMarkovMeasure_oneSidedCylinder_cons P p.toMeasure a bu,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Fin.prod_univ_succ]
      simp [bu]
    have hconst : ∀ z ∈ oneSidedCylinder T bu,
        ENNReal.ofReal (branchWeight T (markovGFunction P p) a z) =
          ENNReal.ofReal (markovBackwardRatio P p a b) := fun z hz ↦ by
      have hz0 : z.1 0 = b := mem_oneSidedCylinder_iff.mp hz 0
      rw [branchWeight_markovGFunction, hz0]
    have hpb_pos : 0 < (p b).toReal := ENNReal.toReal_pos (hp_pos b).ne' (p.apply_ne_top b)
    have hofReal_mul : ENNReal.ofReal (markovBackwardRatio P p a b) * p b =
        p a * (P.val a b : ℝ≥0∞) := by
      have hreal : markovBackwardRatio P p a b * (p b).toReal = (p a).toReal * (P.val a b : ℝ) := by
        rw [markovBackwardRatio_apply, div_mul_cancel₀ _ hpb_pos.ne']
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top b), ← ENNReal.ofReal_mul' hpb_pos.le, hreal,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top a),
        ENNReal.ofReal_coe_nnreal]
    have hR : μR (oneSidedCylinder T bu) = p a * ((P.val a b : ℝ≥0∞) *
        ∏ j : Fin m, (P.val (bu j.castSucc) (bu j.succ) : ℝ≥0∞)) := by
      rw [withDensity_apply _ hcyl_m, setLIntegral_congr_fun hcyl_m hconst, setLIntegral_const,
        sftMarkovMeasure_oneSidedCylinder_cons P p.toMeasure b u,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ← mul_assoc, hofReal_mul,
        mul_assoc]
    exact hL.trans hR.symm
  have huniv_eq : μL Set.univ = μR Set.univ := by
    let c1 : A → Set (OneSidedMarkovSpace T) :=
      fun b ↦ oneSidedCylinder T (Fin.cons b Fin.elim0 : Fin 1 → A)
    have huniv : (Set.univ : Set (OneSidedMarkovSpace T)) =
        ⋃ b ∈ (Finset.univ : Finset A), c1 b := by
      ext z; simp [c1, mem_oneSidedCylinder_iff, Fin.forall_fin_one]
    have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint c1 :=
      fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne ((mem_oneSidedCylinder_iff.mp hz₁ 0).symm.trans (mem_oneSidedCylinder_iff.mp hz₂ 0))
    have hm : ∀ b ∈ (Finset.univ : Finset A), MeasurableSet (c1 b) :=
      fun b _ ↦ measurableSet_oneSidedCylinder T _
    rw [huniv, measure_biUnion_finset hdisj hm, measure_biUnion_finset hdisj hm]
    exact Finset.sum_congr rfl fun b _ ↦ hcons_eq b Fin.elim0
  have : IsFiniteMeasure μL := inferInstance
  refine ext_of_generate_finite (oneSidedCylinders T) generateFrom_oneSidedCylinders
    (isPiSystem_oneSidedCylinders T) (fun s hs ↦ ?_) huniv_eq
  obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
  cases n with
  | zero =>
    have hw : oneSidedCylinder T w = Set.univ := by ext z; simp [mem_oneSidedCylinder_iff]
    rw [hw, huniv_eq]
  | succ m => rw [← Fin.cons_self_tail w]; exact hcons_eq (w 0) (Fin.tail w)

/-- **Dual $g$-measure fixed-point identity for SFT Markov measures**: for any strictly positive
`p : PMF A` and any bounded measurable observable `h : OneSidedMarkovSpace P.val.supportRel → ℝ`,
integrating `h` against `sftMarkovMeasure P p.toMeasure` coincides with integrating
`sftBranchTransferOp P.val.supportRel (markovGFunction P p) h`. -/
theorem integral_sftMarkovMeasure_eq_sftBranchTransferOp {P : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    {h : OneSidedMarkovSpace P.val.supportRel → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∃ B : ℝ, ∀ x, |h x| ≤ B) :
    ∫ x, h x ∂(sftMarkovMeasure P p.toMeasure) =
      ∫ z, sftBranchTransferOp P.val.supportRel (markovGFunction P p) h z
        ∂(sftMarkovMeasure P p.toMeasure) := by
  let T := P.val.supportRel
  let μ := sftMarkovMeasure P p.toMeasure
  obtain ⟨B, hB⟩ := hh_bdd
  have hh_int : Integrable h μ := Integrable.of_bound hh_meas.aestronglyMeasurable (max B 0) <|
    Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left B 0)
  have hg_meas : Measurable (markovGFunction P p) := by
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    exact (continuous_markovGFunction P p).measurable
  let M : ℝ := ∑ q : A × A, |markovBackwardRatio P p q.1 q.2|
  have hbw_nn : ∀ (a : A) (z : OneSidedMarkovSpace T),
      0 ≤ branchWeight T (markovGFunction P p) a z := fun a z ↦ by
    rw [branchWeight_markovGFunction, markovBackwardRatio_apply]; positivity
  have hbw_bdd : ∀ (a : A) (z : OneSidedMarkovSpace T),
      |branchWeight T (markovGFunction P p) a z| ≤ M := fun a z ↦ by
    rw [branchWeight_markovGFunction]
    exact Finset.single_le_sum (f := fun q : A × A ↦ |markovBackwardRatio P p q.1 q.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (a, z.1 0))
  have hterm_int : ∀ a : A, Integrable
      (fun z ↦ branchWeight T (markovGFunction P p) a z * h (oneSidedInverseBranch T a z)) μ :=
    fun a ↦ Integrable.of_bound
      ((measurable_branchWeight hg_meas a).mul
        (hh_meas.comp (measurable_oneSidedInverseBranch T a))).aestronglyMeasurable
      (M * max B 0) <| Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbw_bdd a z) ((hB _).trans (le_max_left B 0))
          (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have huniv : (Set.univ : Set (OneSidedMarkovSpace T)) =
      ⋃ a ∈ (Finset.univ : Finset A), oneSidedAtomSet T a := by ext x; simp [oneSidedAtomSet_def]
  have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (oneSidedAtomSet T) :=
    fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((mem_oneSidedAtomSet_iff.mp hx₁).symm.trans (mem_oneSidedAtomSet_iff.mp hx₂))
  rw [← setIntegral_univ, huniv,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun a _ ↦ measurableSet_oneSidedAtomSet T a) hdisj (fun _ _ ↦ hh_int.integrableOn),
    show (fun z ↦ sftBranchTransferOp T (markovGFunction P p) h z) =
      fun z ↦ ∑ a : A, branchWeight T (markovGFunction P p) a z *
        h (oneSidedInverseBranch T a z) from funext fun z ↦ sftBranchTransferOp_def T _ h z,
    integral_finsetSum Finset.univ fun a _ ↦ hterm_int a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcongr : ∫ x in oneSidedAtomSet T a, h x ∂μ =
      ∫ x in oneSidedAtomSet T a, (h ∘ oneSidedInverseBranch T a) (oneSidedMarkovShift T x) ∂μ :=
    setIntegral_congr_fun (measurableSet_oneSidedAtomSet T a) fun x hx ↦
      congrArg h (oneSidedInverseBranch_oneSidedMarkovShift_of_mem hx).symm
  rw [hcongr, ← integral_map (measurable_oneSidedMarkovShift T).aemeasurable
      (hh_meas.comp (measurable_oneSidedInverseBranch T a)).aestronglyMeasurable,
    map_restrict_atom_eq_withDensity hp_pos a,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_branchWeight hg_meas a).ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]; rw [smul_eq_mul, ENNReal.toReal_ofReal (hbw_nn a z)]

end MeasurableBackward
end BackwardMarkovGFunction
end Dynamics

/-! ### Kemeny–Snell Strong vs. Weak Lumpability -/

open _root_.Matrix _root_.Matrix.rowStochastic
namespace Matrix.rowStochastic

section LumpabilityDefs
variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Kemeny–Snell **strong lumpability** of `P : Matrix.rowStochastic ℝ≥0 A` with respect to a
factor map `π : A → B`: fiber transition sums into every `y₂ : B` depend on `x₁` only via `π x₁`. -/
def IsStronglyLumpable (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B) : Prop :=
  ∀ (x₁ x₁' : A) (y₂ : B), π x₁ = π x₁' →
    (∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁ x₂) =
      ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁' x₂
theorem isStronglyLumpable_def (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B) :
    IsStronglyLumpable P π = ∀ (x₁ x₁' : A) (y₂ : B), π x₁ = π x₁' →
      (∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁ x₂) =
        ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁' x₂ := rfl
@[simp, grind =] theorem isStronglyLumpable_iff {P : Matrix.rowStochastic ℝ≥0 A} {π : A → B} :
    IsStronglyLumpable P π ↔ ∀ (x₁ x₁' : A) (y₂ : B), π x₁ = π x₁' →
      (∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁ x₂) =
        ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁' x₂ := Iff.rfl

/-- The quotient row-stochastic transition matrix on `B` induced by choosing a preimage of each
`y₁ : B` along a surjective map `π : A → B` (canonical and independent of section under
`IsStronglyLumpable P π`, see `rowStochastic.lumpedMatrix_val_apply`). -/
noncomputable def lumpedMatrix [Fintype B] (P : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hπ : Function.Surjective π) : Matrix.rowStochastic ℝ≥0 B :=
  ⟨Matrix.of fun y₁ y₂ ↦
    ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val (hπ y₁).choose x₂,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun y₁ ↦ by
      simp only [Matrix.of_apply]
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact sum_row_of_mem_rowStochastic P.property (hπ y₁).choose⟩⟩
theorem lumpedMatrix_def [Fintype B] (P : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hπ : Function.Surjective π) :
    (lumpedMatrix P hπ).val = Matrix.of fun y₁ y₂ ↦
      ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val (hπ y₁).choose x₂ := rfl
theorem lumpedMatrix_val_apply [Fintype B] (P : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hπ : Function.Surjective π) (hL : IsStronglyLumpable P π) (x₁ : A) (y₂ : B) :
    (lumpedMatrix P hπ).val (π x₁) y₂ =
      ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), P.val x₁ x₂ :=
  hL (hπ (π x₁)).choose x₁ y₂ (hπ (π x₁)).choose_spec

/-- Bridge identifying `IsStronglyLumpable P π` with `ProbabilityTheory.IsStronglyLumpable` on the
real-valued matrix `P.val.map (↑· : ℝ≥0 → ℝ)`. -/
theorem isStronglyLumpable_iff_probabilityTheory (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B) :
    IsStronglyLumpable P π ↔
      ProbabilityTheory.IsStronglyLumpable (P.val.map (↑· : ℝ≥0 → ℝ)) π := by
  simp only [isStronglyLumpable_iff, ProbabilityTheory.isStronglyLumpable_iff, Matrix.map_apply]
  constructor
  · intro h s₁ s₂ hs y
    have hs' := congrArg (↑· : ℝ≥0 → ℝ) (h s₁ s₂ y hs)
    simpa only [NNReal.coe_sum] using hs'
  · intro h s₁ s₂ y hs
    apply NNReal.coe_injective
    simpa only [NNReal.coe_sum] using h s₁ s₂ hs y

/-- Under `IsStronglyLumpable P π`, the real cast of `lumpedMatrix P hπ` agrees with the canonical
upstream quotient matrix `ProbabilityTheory.lumpedMatrix (P.val.map (↑· : ℝ≥0 → ℝ)) π hπ`. -/
theorem coe_lumpedMatrix_eq_probabilityTheory [Fintype B] (P : Matrix.rowStochastic ℝ≥0 A)
    {π : A → B} (hπ : Function.Surjective π) (hL : IsStronglyLumpable P π) :
    (lumpedMatrix P hπ).val.map (↑· : ℝ≥0 → ℝ) =
      ProbabilityTheory.lumpedMatrix (P.val.map (↑· : ℝ≥0 → ℝ)) π hπ := by
  ext y₁ y₂
  obtain ⟨x₁, rfl⟩ := hπ y₁
  rw [Matrix.map_apply, lumpedMatrix_val_apply P hπ hL x₁ y₂,
    ProbabilityTheory.lumpedMatrix_apply_map
      ((isStronglyLumpable_iff_probabilityTheory P π).mp hL) hπ x₁ y₂]
  simp only [Matrix.map_apply, NNReal.coe_sum]

end LumpabilityDefs

private lemma toKernel_apply_preimage_singleton {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq B]
    (M : Matrix.rowStochastic ℝ≥0 A) (π : A → B) (x₁ : A) (y₂ : B) :
    toKernel M x₁ (π ⁻¹' {y₂}) =
      ∑ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), (M.val x₁ x₂ : ℝ≥0∞) := by
  have hpre : π ⁻¹' ({y₂} : Set B) =
      ⋃ x₂ ∈ Finset.univ.filter (fun x₂ ↦ π x₂ = y₂), ({x₂} : Set A) := by ext z; simp
  have hdisj : ((Finset.univ.filter (fun x₂ ↦ π x₂ = y₂) : Finset A) : Set A).PairwiseDisjoint
      (fun x₂ ↦ ({x₂} : Set A)) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hpre, measure_biUnion_finset hdisj (fun x₂ _ ↦ measurableSet_singleton x₂)]
  exact Finset.sum_congr rfl fun x₂ _ ↦ toKernel_apply_singleton M x₁ x₂

private lemma markovChainLaw_dirac_map_pi_eval {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B)
    (x₁ : A) (n : ℕ) (y : B) :
    (((markovChainLaw (Measure.dirac x₁) (toKernel P)).map (fun x k ↦ π (x k))).map
      (fun u ↦ u n)) {y} =
      ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y), ((P.val ^ n) x₁ z : ℝ≥0∞) := by
  have hπ_meas : Measurable π := measurable_of_countable π
  have hπ_seq : Measurable fun x : ℕ → A ↦ fun k ↦ π (x k) :=
    measurable_pi_iff.mpr fun k ↦ hπ_meas.comp (measurable_pi_apply k)
  rw [Measure.map_map (measurable_pi_apply n) hπ_seq,
    show (fun u : ℕ → B ↦ u n) ∘ (fun x k ↦ π (x k)) = π ∘ (fun x : ℕ → A ↦ x n) from rfl,
    ← Measure.map_map hπ_meas (measurable_pi_apply n), Measure.markovChainLaw_map_eval,
    ← toKernel_pow, Measure.dirac_bind (Kernel.measurable _),
    Measure.map_apply hπ_meas (measurableSet_singleton y), toKernel_apply_preimage_singleton]
  rfl

section KemenySnellTheorem
variable {A B : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- **Weak lumpability** of `P` with respect to `π : A → B` at initial distribution `ν : PMF A`:
there exists `Q : Matrix.rowStochastic ℝ≥0 B` such that `(π (x n))_{n ≥ 0}` has path law
`markovChainLaw (ν.map π).toMeasure (toKernel Q)`. -/
def IsWeaklyLumpableAt (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B) (ν : PMF A) : Prop :=
  ∃ Q : Matrix.rowStochastic ℝ≥0 B,
    (markovChainLaw ν.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
      markovChainLaw (ν.map π).toMeasure (toKernel Q)
theorem isWeaklyLumpableAt_def (P : Matrix.rowStochastic ℝ≥0 A) (π : A → B) (ν : PMF A) :
    IsWeaklyLumpableAt P π ν = ∃ Q : Matrix.rowStochastic ℝ≥0 B,
      (markovChainLaw ν.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
        markovChainLaw (ν.map π).toMeasure (toKernel Q) := rfl
@[simp, grind =] theorem isWeaklyLumpableAt_iff
    {P : Matrix.rowStochastic ℝ≥0 A} {π : A → B} {ν : PMF A} :
    IsWeaklyLumpableAt P π ν ↔ ∃ Q : Matrix.rowStochastic ℝ≥0 B,
      (markovChainLaw ν.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
        markovChainLaw (ν.map π).toMeasure (toKernel Q) := Iff.rfl

/-- Kernel intertwining `(toKernel P x₁).map π = toKernel (lumpedMatrix P hπ) (π x₁)`. -/
theorem toKernel_map_eq_lumpedMatrix (P : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hπ : Function.Surjective π) (hL : IsStronglyLumpable P π) (x₁ : A) :
    (toKernel P x₁).map π = toKernel (lumpedMatrix P hπ) (π x₁) := by
  refine Measure.ext_of_singleton fun y₂ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable π) (measurableSet_singleton y₂),
    toKernel_apply_preimage_singleton, toKernel_apply_singleton, lumpedMatrix_val_apply P hπ hL]
  push_cast; rfl

/-- Under strong lumpability, pushing `markovChainLaw ν.toMeasure (toKernel P)` forward
coordinatewise by `π` yields the `rowStochastic.lumpedMatrix` Markov chain law. -/
theorem markovChainLaw_map_lumpedMatrix (P : Matrix.rowStochastic ℝ≥0 A) {π : A → B}
    (hπ : Function.Surjective π) (hL : IsStronglyLumpable P π) (ν : PMF A) :
    (markovChainLaw ν.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
      markovChainLaw (ν.map π).toMeasure (toKernel (lumpedMatrix P hπ)) := by
  rw [← PMF.toMeasure_map π ν (measurable_of_countable π)]
  exact Measure.markovChainLaw_map_comp ν.toMeasure (toKernel P)
    (toKernel (lumpedMatrix P hπ)) (measurable_of_countable π)
    (toKernel_map_eq_lumpedMatrix P hπ hL)

/-- Strong lumpability preserves irreducibility onto `lumpedMatrix P hπ`. -/
theorem IsIrreducible.lumpedMatrix {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {π : A → B} (hπ : Function.Surjective π)
    (hL : IsStronglyLumpable P π) :
    IsIrreducible (rowStochastic.lumpedMatrix P hπ) := by
  let Q := rowStochastic.lumpedMatrix P hπ
  have hP_nn : ∀ i j : A, 0 ≤ (P.val.map (↑· : ℝ≥0 → ℝ)) i j := fun _ _ ↦ NNReal.coe_nonneg _
  have hQ_nn : ∀ i j : B, 0 ≤ (Q.val.map (↑· : ℝ≥0 → ℝ)) i j := fun _ _ ↦ NNReal.coe_nonneg _
  rw [isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos hQ_nn]
  intro y₁ y₂; obtain ⟨x₁, rfl⟩ := hπ y₁; obtain ⟨x₂, rfl⟩ := hπ y₂
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP_nn).mp hP x₁ x₂
  refine ⟨k, hk_pos, ?_⟩
  have hlaw := markovChainLaw_map_lumpedMatrix P hπ hL (PMF.pure x₁)
  rw [PMF.toMeasure_pure, PMF.pure_map, PMF.toMeasure_pure] at hlaw
  have hev := congrArg (fun μ : Measure (ℕ → B) ↦ (μ.map (fun y ↦ y k) {π x₂}).toReal) hlaw
  have hR_ev : ((markovChainLaw (Measure.dirac (π x₁)) (toKernel Q)).map (fun y ↦ y k)) {π x₂} =
      ((Q.val ^ k) (π x₁) (π x₂) : ℝ≥0∞) := by
    rw [Measure.markovChainLaw_map_eval, ← toKernel_pow,
      Measure.dirac_bind (Kernel.measurable _), toKernel_apply_singleton]; rfl
  rw [markovChainLaw_dirac_map_pi_eval, hR_ev,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top), ENNReal.coe_toReal] at hev
  simp only [ENNReal.coe_toReal] at hev
  rw [← map_coe_pow_apply Q.val k, ← hev]; rw [← map_coe_pow_apply P.val k] at hk
  exact hk.trans_le (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, rfl⟩))

/-- Under strong lumpability, `stationaryPMF` of `lumpedMatrix P hπ` equals
`(stationaryPMF P hP).map π`. -/
theorem stationaryPMF_lumpedMatrix [Nonempty A] {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {π : A → B} (hπ : Function.Surjective π)
    (hL : IsStronglyLumpable P π) :
    have : Nonempty B := Nonempty.map π ‹Nonempty A›
    stationaryPMF (lumpedMatrix P hπ) (hP.lumpedMatrix hπ hL) =
      (stationaryPMF P hP).map π := by
  have : Nonempty B := Nonempty.map π ‹Nonempty A›
  refine (stationaryPMF_unique (hP.lumpedMatrix hπ hL) ?_).symm
  have hmeas : Measurable π := measurable_of_countable π
  rw [Kernel.Invariant, ← PMF.toMeasure_map π _ hmeas,
    Measure.bind_map hmeas.aemeasurable (Kernel.aemeasurable _)]
  conv_rhs => rw [← invariant_stationaryPMF P hP]
  rw [Measure.map_comp _ _ hmeas]; congr 1; ext1 x₁; rw [Kernel.map_apply _ hmeas]
  exact (toKernel_map_eq_lumpedMatrix P hπ hL x₁).symm

/-- **Kemeny–Snell lumpability equivalence**: for an irreducible row-stochastic matrix `P` on a
nonempty finite state space `A` and a surjective factor map `π : A → B`, uniform factor
Markovianity, weak lumpability at all initial distributions, weak lumpability at all point masses
`PMF.pure x₁`, and strong lumpability are all equivalent. -/
theorem tfae_isStronglyLumpable [Nonempty A] {P : Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {π : A → B} (hπ : Function.Surjective π) :
    List.TFAE
      [∃ Q : Matrix.rowStochastic ℝ≥0 B, ∀ ν : PMF A,
         (markovChainLaw ν.toMeasure (toKernel P)).map (fun x n ↦ π (x n)) =
           markovChainLaw (ν.map π).toMeasure (toKernel Q),
       ∀ ν : PMF A, IsWeaklyLumpableAt P π ν,
       ∀ x₁ : A, IsWeaklyLumpableAt P π (PMF.pure x₁),
       IsStronglyLumpable P π] := by
  tfae_have 1 → 2 := fun ⟨Q, hQ⟩ ν ↦ ⟨Q, hQ ν⟩
  tfae_have 2 → 3 := fun h x₁ ↦ h (PMF.pure x₁)
  tfae_have 3 → 4 := by
    intro h3
    let r : A → B → ℝ := fun z y₂ ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = y₂), (P.val z w : ℝ)
    let p := stationaryPMF P hP
    have hπ_meas : Measurable π := measurable_of_countable π
    have hπ_seq : Measurable fun x : ℕ → A ↦ fun n ↦ π (x n) :=
      measurable_pi_iff.mpr fun n ↦ hπ_meas.comp (measurable_pi_apply n)
    have hr_formula : ∀ (x₁ : A) (y₂ : B),
        r x₁ y₂ = (∑ z ∈ Finset.univ.filter (fun z ↦ π z = π x₁), (p z).toReal * r z y₂) /
          (∑ z ∈ Finset.univ.filter (fun z ↦ π z = π x₁), (p z).toReal) := fun x₁ y₂ ↦ by
      obtain ⟨Q, hQ⟩ := h3 x₁
      rw [PMF.toMeasure_pure, PMF.pure_map, PMF.toMeasure_pure] at hQ
      set y₁ := π x₁
      set μP := markovChainLaw (Measure.dirac x₁) (toKernel P)
      set μQ := markovChainLaw (Measure.dirac y₁) (toKernel Q)
      have hrQ : r x₁ y₂ = (Q.val y₁ y₂ : ℝ) := by
        have h1 := congrArg (fun μ : Measure (ℕ → B) ↦ (μ.map (fun y ↦ y 1) {y₂}).toReal) hQ
        have h1Q : (μQ.map (fun y ↦ y 1)) {y₂} = (Q.val y₁ y₂ : ℝ≥0∞) := by
          rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _),
            toKernel_apply_singleton]
        rw [markovChainLaw_dirac_map_pi_eval, pow_one, h1Q,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)] at h1
        simpa only [ENNReal.coe_toReal] using h1
      have hstep_n : ∀ n : ℕ,
          ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ) * r z y₂ =
            (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ)) *
              (Q.val y₁ y₂ : ℝ) := fun n ↦ by
        have hpairB : Measurable fun y : ℕ → B ↦ (y n, y (n + 1)) :=
          (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
        have hpairA : Measurable fun x : ℕ → A ↦ (x n, x (n + 1)) :=
          (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
        have heval_P : μP.map (fun x ↦ x n) = toKernel (P ^ n) x₁ := by
          rw [Measure.markovChainLaw_map_eval, ← toKernel_pow,
            Measure.dirac_bind (Kernel.measurable _)]
        have hn := congrArg (fun μ : Measure (ℕ → B) ↦ (μ.map (fun y ↦ (y n, y (n + 1)))
          {(y₁, y₂)}).toReal) hQ
        have hRHS : (μQ.map (fun y ↦ (y n, y (n + 1)))) {(y₁, y₂)} =
            (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ≥0∞)) *
              (Q.val y₁ y₂ : ℝ≥0∞) := by
          have hm1 : μQ.map (fun y ↦ y n) {y₁} =
              ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ≥0∞) := by
            rw [← hQ, markovChainLaw_dirac_map_pi_eval]
          have hker_eq : ∀ y ∈ ({y₁} : Set B), toKernel Q y {y₂} = (Q.val y₁ y₂ : ℝ≥0∞) :=
            fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, toKernel_apply_singleton]
          rw [markovChainLaw_map_pair_succ, ← Set.singleton_prod_singleton,
            Measure.compProd_apply_prod (measurableSet_singleton y₁) (measurableSet_singleton y₂),
            setLIntegral_congr_fun (measurableSet_singleton y₁) hker_eq,
            setLIntegral_const, hm1, mul_comm]
        have hLHS : ((μP.map (fun x k ↦ π (x k))).map (fun y ↦ (y n, y (n + 1)))) {(y₁, y₂)} =
            ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ≥0∞) *
              ∑ w ∈ Finset.univ.filter (fun w ↦ π w = y₂), (P.val z w : ℝ≥0∞) := by
          have hpre_prod : Prod.map π π ⁻¹' ({(y₁, y₂)} : Set (B × B)) =
              (π ⁻¹' {y₁}) ×ˢ (π ⁻¹' {y₂}) := by ext ⟨a, b⟩; simp
          have hpre1 : π ⁻¹' ({y₁} : Set B) =
              ⋃ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ({z} : Set A) := by ext z; simp
          have hdisj1 : ((Finset.univ.filter (fun z ↦ π z = y₁) : Finset A) :
              Set A).PairwiseDisjoint (fun z ↦ ({z} : Set A)) :=
            fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
          rw [Measure.map_map hpairB hπ_seq,
            show (fun y : ℕ → B ↦ (y n, y (n + 1))) ∘ (fun x k ↦ π (x k)) =
              Prod.map π π ∘ (fun x : ℕ → A ↦ (x n, x (n + 1))) from rfl,
            ← Measure.map_map (hπ_meas.prodMap hπ_meas) hpairA,
            Measure.map_apply (hπ_meas.prodMap hπ_meas) (measurableSet_singleton _), hpre_prod,
            markovChainLaw_map_pair_succ, heval_P,
            Measure.compProd_apply_prod (hπ_meas (measurableSet_singleton y₁))
              (hπ_meas (measurableSet_singleton y₂)),
            hpre1, lintegral_biUnion_finset hdisj1 (fun z _ ↦ measurableSet_singleton z)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hker_z : ∀ u ∈ ({z} : Set A), toKernel P u (π ⁻¹' {y₂}) =
              toKernel P z (π ⁻¹' {y₂}) := fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu]
          rw [setLIntegral_congr_fun (measurableSet_singleton z) hker_z,
            setLIntegral_const, toKernel_apply_singleton, toKernel_apply_preimage_singleton,
            mul_comm]; rfl
        rw [hLHS, hRHS] at hn
        have hsum_ne : ∀ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
            ((P.val ^ n) x₁ z : ℝ≥0∞) *
              ∑ w ∈ Finset.univ.filter (fun w ↦ π w = y₂), (P.val z w : ℝ≥0∞) ≠ ⊤ :=
          fun _ _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top)
        have h1_ne : ∀ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
            ((P.val ^ n) x₁ z : ℝ≥0∞) ≠ ⊤ := fun _ _ ↦ ENNReal.coe_ne_top
        have h2_ne : ∀ (z : A), ∀ w ∈ Finset.univ.filter (fun w ↦ π w = y₂),
            (P.val z w : ℝ≥0∞) ≠ ⊤ := fun _ _ _ ↦ ENNReal.coe_ne_top
        simp only [ENNReal.toReal_sum hsum_ne, ENNReal.toReal_mul, ENNReal.toReal_sum h1_ne,
          ENNReal.toReal_sum (h2_ne _), ENNReal.coe_toReal] at hn
        exact hn
      have hces : ∀ N : ℕ,
          ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x₁ z : ℝ)) * r z y₂ =
            (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x₁ z : ℝ))) *
              (Q.val y₁ y₂ : ℝ) := fun N ↦ by
        have hL_sum : ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x₁ z : ℝ)) * r z y₂ =
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
              ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ) * r z y₂ := by
          simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; rw [Finset.sum_comm]
        have hR_sum : (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁),
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x₁ z : ℝ))) * (Q.val y₁ y₂ : ℝ) =
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
              (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), ((P.val ^ n) x₁ z : ℝ)) *
                (Q.val y₁ y₂ : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, ← Finset.sum_mul]
        rw [hL_sum, hR_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ hstep_n n
      have hvec_lim : Tendsto
          (fun N : ℕ ↦ fun z : A ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ((P.val ^ n) x₁ z : ℝ))
          atTop (𝓝 fun z : A ↦ (p z).toReal) :=
        tendsto_pi_nhds.mpr fun z ↦ hP.tendsto_cesaro_pow_stationaryPMF x₁ z
      have hcontL : Continuous fun v : A → ℝ ↦
          ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), v z * r z y₂ := by fun_prop
      have hcontR : Continuous fun v : A → ℝ ↦
          (∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), v z) * (Q.val y₁ y₂ : ℝ) := by fun_prop
      have hlim_eq := tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp hvec_lim)
        ((hcontR.continuousAt.tendsto.comp hvec_lim).congr fun N ↦ (hces N).symm)
      have hden_pos : 0 < ∑ z ∈ Finset.univ.filter (fun z ↦ π z = y₁), (p z).toReal :=
        lt_of_lt_of_le (stationaryPMF_toReal_pos P hP x₁)
          (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, rfl⟩))
      rw [hrQ, hlim_eq, mul_div_cancel_left₀ _ hden_pos.ne']
    intro x₁ x₁' y₂ hπx
    apply NNReal.coe_injective
    simpa only [NNReal.coe_sum, r] using
      (hr_formula x₁ y₂).trans (by rw [hπx]; exact (hr_formula x₁' y₂).symm)
  tfae_have 4 → 1 := fun hL ↦
    ⟨lumpedMatrix P hπ, fun ν ↦ markovChainLaw_map_lumpedMatrix P hπ hL ν⟩
  tfae_finish

end KemenySnellTheorem

section LumpabilityWitnessesAndSharpness

/-- Surjective non-injective factor map `![0, 0, 1] : Fin 3 → Fin 2`. -/
def lumpMapFinThree : Fin 3 → Fin 2 := ![0, 0, 1]
theorem lumpMapFinThree_def : lumpMapFinThree = ![0, 0, 1] := rfl

/-- `lumpMapFinThree` is surjective onto `Fin 2`. -/
theorem surjective_lumpMapFinThree : Function.Surjective lumpMapFinThree
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨2, rfl⟩

/-- `lumpMapFinThree` merges states `0` and `1` and hence is not injective. -/
theorem not_injective_lumpMapFinThree : ¬ Function.Injective lumpMapFinThree := fun h ↦
  absurd (h rfl : (0 : Fin 3) = 1) (by decide)

/-- Uniform `1/3` irreducible row-stochastic matrix on `Fin 3`. -/
noncomputable def uniformFinThreeMatrix : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨Matrix.of fun _ _ ↦ (1 / 3 : ℝ≥0), mem_rowStochastic_iff_sum.mpr
    ⟨fun _ _ ↦ zero_le, fun _ ↦ by rw [Fin.sum_univ_three]; simp only [Matrix.of_apply]; norm_num⟩⟩
theorem uniformFinThreeMatrix_def :
    uniformFinThreeMatrix.val = Matrix.of fun _ _ : Fin 3 ↦ (1 / 3 : ℝ≥0) := rfl

/-- Cyclic shift permutation `i ↦ i + 1` row-stochastic matrix on `Fin 3`. -/
def cycleFinThreeMatrix : Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨(Equiv.addRight (1 : Fin 3)).permMatrix ℝ≥0, permMatrix_mem_rowStochastic⟩
theorem cycleFinThreeMatrix_def :
    cycleFinThreeMatrix.val = (Equiv.addRight (1 : Fin 3)).permMatrix ℝ≥0 := rfl

/-- **Positive lumpability witness**: there exist an irreducible `P : rowStochastic ℝ≥0 (Fin 3)`
and a surjective non-injective `π : Fin 3 → Fin 2` such that `IsStronglyLumpable P π`. -/
theorem exists_nontrivial_isStronglyLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ ¬ Function.Injective π ∧
        IsIrreducible P ∧ IsStronglyLumpable P π := by
  refine ⟨uniformFinThreeMatrix, lumpMapFinThree, surjective_lumpMapFinThree,
    not_injective_lumpMapFinThree, ?_, fun _ _ _ _ ↦ rfl⟩
  have hnn : ∀ a b : Fin 3, 0 ≤ (uniformFinThreeMatrix.val.map (↑· : ℝ≥0 → ℝ)) a b :=
    fun _ _ ↦ NNReal.coe_nonneg _
  rw [isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j; refine ⟨1, zero_lt_one, ?_⟩
  rw [pow_one, uniformFinThreeMatrix_def, Matrix.map_apply, Matrix.of_apply]; norm_num

/-- **Negative lumpability witness**: there exist an irreducible `P : rowStochastic ℝ≥0 (Fin 3)`
and a surjective `π : Fin 3 → Fin 2` failing `IsStronglyLumpable P π`. -/
theorem exists_isIrreducible_not_isStronglyLumpable :
    ∃ (P : Matrix.rowStochastic ℝ≥0 (Fin 3)) (π : Fin 3 → Fin 2),
      Function.Surjective π ∧ IsIrreducible P ∧ ¬ IsStronglyLumpable P π := by
  refine ⟨cycleFinThreeMatrix, lumpMapFinThree, surjective_lumpMapFinThree, ?_, ?_⟩
  · let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ if b = a + 1 then 1 else 0
    have hC_eq : cycleFinThreeMatrix.val.map (↑· : ℝ≥0 → ℝ) = C := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [C, cycleFinThreeMatrix_def, Equiv.toPEquiv_apply]
    have hnn : ∀ a b : Fin 3, 0 ≤ C a b := fun a b ↦ by simp [C]; split_ifs <;> norm_num
    rw [isIrreducible_iff, hC_eq, Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j; fin_cases i <;> fin_cases j <;>
      first
      | (refine ⟨1, by omega, ?_⟩; simp [pow_one, C]; done)
      | (refine ⟨2, by omega, ?_⟩; simp [sq, Matrix.mul_apply, Fin.sum_univ_three, C]; done)
      | (refine ⟨3, by omega, ?_⟩; simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, C])
  · intro hL
    have h01 := hL 0 1 1 rfl
    have hfilt : Finset.univ.filter (fun x₂ : Fin 3 ↦ lumpMapFinThree x₂ = 1) = {2} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h01
    simp [cycleFinThreeMatrix_def, Equiv.toPEquiv_apply] at h01

/-- Absorbing map `![2, 3, 2, 3] : Fin 4 → Fin 4` (`0 → 2`, `1 → 3`, `2 → 2`, `3 → 3`). -/
def absorbingFourStep : Fin 4 → Fin 4 := ![2, 3, 2, 3]
theorem absorbingFourStep_def : absorbingFourStep = ![2, 3, 2, 3] := rfl

/-- Surjective factor map `![0, 0, 1, 2] : Fin 4 → Fin 3` for irreducibility sharpness. -/
def absorbingFourProj : Fin 4 → Fin 3 := ![0, 0, 1, 2]
theorem absorbingFourProj_def : absorbingFourProj = ![0, 0, 1, 2] := rfl

/-- `absorbingFourProj` is surjective onto `Fin 3`. -/
theorem surjective_absorbingFourProj : Function.Surjective absorbingFourProj
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨2, rfl⟩
  | 2 => ⟨3, rfl⟩

/-- Reducible absorbing deterministic row-stochastic matrix on `Fin 4`. -/
def absorbingFourMatrix : Matrix.rowStochastic ℝ≥0 (Fin 4) :=
  ⟨Matrix.of fun i j ↦ if j = absorbingFourStep i then 1 else 0,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun _ ↦ by simp [Matrix.of_apply]⟩⟩
theorem absorbingFourMatrix_def :
    absorbingFourMatrix.val =
      Matrix.of fun i j : Fin 4 ↦ if j = absorbingFourStep i then 1 else 0 := rfl

private lemma deterministic_eq_markovChainLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (f : S → S) (ν : PMF S)
    (M : Matrix.rowStochastic ℝ≥0 S) (hM : ∀ i j, M.val i j = if j = f i then 1 else 0) :
    ν.toMeasure.map (fun a k ↦ f^[k] a) = markovChainLaw ν.toMeasure (toKernel M) := by
  have hf_meas : ∀ k : ℕ, Measurable fun a : S ↦ f^[k] a := fun _ ↦ measurable_of_countable _
  refine (HasLaw.map_eq ?_)
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun k a ↦ f^[k] a) ν.toMeasure
    (toKernel M) (fun k ↦ (hf_meas k).aemeasurable)]
  intro n u; rw [prefixLaw_singleton_eq_measure (fun k ↦ (hf_meas k).aemeasurable)]
  have hiff : ∀ a : S, (∀ i : Fin (n + 1), f^[i.1] a = u i) ↔
      a = u 0 ∧ ∀ j : Fin n, u j.succ = f (u j.castSucc) := fun a ↦ by
    refine ⟨fun h ↦ ⟨h 0, fun j ↦ ?_⟩, fun ⟨h0, hstep⟩ ⟨k, hk⟩ ↦ ?_⟩
    · have hs := h j.succ
      rw [Fin.val_succ, Function.iterate_succ_apply', ← Fin.val_castSucc j, h j.castSucc] at hs
      exact hs.symm
    · induction k with
      | zero => exact h0
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]; exact (hstep ⟨m, by omega⟩).symm
  simp_rw [hiff]
  by_cases hstep : ∀ j : Fin n, u j.succ = f (u j.castSucc)
  · rw [Finset.prod_eq_one fun j _ ↦ by simp [toKernel_apply_singleton, hM, hstep j], mul_one]
    simp [hstep]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hstep
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [toKernel_apply_singleton, hM, hj₀]),
      mul_zero]; simp [hstep]

private noncomputable def absorbingFourLumpedWitness (ν : PMF (Fin 4)) :
    Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨Matrix.of fun i j ↦ match i with
      | 0 => if (ν 0).toNNReal + (ν 1).toNNReal = 0 then (if j = 1 then 1 else 0)
             else match j with
               | 0 => 0
               | 1 => (ν 0).toNNReal / ((ν 0).toNNReal + (ν 1).toNNReal)
               | 2 => (ν 1).toNNReal / ((ν 0).toNNReal + (ν 1).toNNReal)
      | 1 => if j = 1 then 1 else 0
      | 2 => if j = 2 then 1 else 0,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      fin_cases i
      · rw [Fin.sum_univ_three]; simp only [Matrix.of_apply]
        by_cases hs : (ν 0).toNNReal + (ν 1).toNNReal = 0
        · simp [hs]
        · simp only [ite_eq_right hs, zero_add, ← add_div]; exact div_self hs
      · simp [Matrix.of_apply]
      · simp [Matrix.of_apply]⟩⟩

/-- **Irreducibility sharpness in Kemeny–Snell lumpability**: for the reducible absorbing matrix
`absorbingFourMatrix` on `Fin 4` and surjective `absorbingFourProj : Fin 4 → Fin 3`, the chain is
weakly lumpable at **every** initial distribution `ν : PMF (Fin 4)` yet fails strong lumpability. -/
theorem isWeaklyLumpableAt_and_not_isStronglyLumpable_absorbingFour :
    (∀ ν : PMF (Fin 4), IsWeaklyLumpableAt absorbingFourMatrix absorbingFourProj ν) ∧
      ¬ IsStronglyLumpable absorbingFourMatrix absorbingFourProj := by
  refine ⟨fun ν ↦ ⟨absorbingFourLumpedWitness ν, ?_⟩, ?_⟩
  · let f := absorbingFourStep; let π := absorbingFourProj; let Q := absorbingFourLumpedWitness ν
    have horb : Measurable fun a : Fin 4 ↦ fun k ↦ f^[k] a :=
      measurable_pi_iff.mpr fun _ ↦ measurable_of_countable _
    have hπ_seq : Measurable fun x : ℕ → Fin 4 ↦ fun k ↦ π (x k) :=
      measurable_pi_iff.mpr fun n ↦ (measurable_of_countable π).comp (measurable_pi_apply n)
    rw [← deterministic_eq_markovChainLaw f ν absorbingFourMatrix (fun _ _ ↦ rfl),
      Measure.map_map hπ_seq horb]
    have hlaw : HasLaw (fun a k ↦ π (f^[k] a))
        (markovChainLaw (ν.map π).toMeasure (toKernel Q)) ν.toMeasure := by
      rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun k a ↦ π (f^[k] a)) _ _
        (fun _ ↦ (measurable_of_countable _).aemeasurable)]
      intro n w
      rw [prefixLaw_singleton_eq_measure (fun _ ↦ (measurable_of_countable _).aemeasurable)]
      have hf_idem : ∀ (k : ℕ) (a : Fin 4), f^[k + 1] a = f a := fun k a ↦ by
        induction k with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih]; fin_cases a <;> rfl
      cases n with
      | zero =>
        rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
          ← PMF.toMeasure_map π ν (measurable_of_countable π),
          Measure.map_apply (measurable_of_countable π) (measurableSet_singleton _)]
        congr 1; ext a; simp [Fin.forall_fin_one]
      | succ m =>
        have hlhs_eq : {a : Fin 4 | ∀ i : Fin (m + 2), π (f^[i.1] a) = w i} =
            if ∀ k : Fin m, w k.succ.succ = w 1 then {a : Fin 4 | π a = w 0 ∧ π (f a) = w 1}
            else ∅ := by
          split_ifs with htail
          · ext a; simp only [Set.mem_ofPred_eq]
            refine ⟨fun h ↦ ⟨h 0, by simpa [hf_idem 0 a] using h 1⟩,
              fun ⟨h0, h1⟩ i ↦ Fin.cases h0 (fun j ↦ ?_) i⟩
            rw [Fin.val_succ, hf_idem j.1 a, h1]; exact Fin.cases rfl (fun k ↦ (htail k).symm) j
          · ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
            exact htail fun k ↦ by
              have hk := h k.succ.succ; rw [Fin.val_succ, hf_idem _ a] at hk
              simpa [hf_idem 0 a] using hk.symm.trans (h 1)
        have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
        have htail_shift : ∀ {r : ℕ} (u : Fin (r + 2) → Fin 3),
            (∏ k : Fin r, (Q.val (u k.succ.castSucc) (u k.succ.succ) : ℝ≥0∞)) =
              ∏ k : Fin r, (Q.val (Fin.tail u k.castSucc) (Fin.tail u k.succ) : ℝ≥0∞) :=
          fun u ↦ Finset.prod_congr rfl fun k _ ↦ by rw [Fin.tail, Fin.tail, Fin.castSucc_succ]
        have htail_abs : ∀ y : Fin 3, (y = 1 ∨ y = 2) →
            ∀ (r : ℕ) (u : Fin (r + 1) → Fin 3), u 0 = y →
              ∏ k : Fin r, (Q.val (u k.castSucc) (u k.succ) : ℝ≥0∞) =
                if ∀ k : Fin r, u k.succ = y then 1 else 0 := by
          intro y hy r; induction r with
          | zero => intro _ _; simp
          | succ r ih =>
            intro u hu0
            rw [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, hu0, htail_shift u]
            have hQy : ∀ z : Fin 3, (Q.val y z : ℝ≥0∞) = if z = y then 1 else 0 := fun z ↦ by
              rcases hy with rfl | rfl <;> rcases hfin3 z with rfl | rfl | rfl <;>
                simp [Q, absorbingFourLumpedWitness]
            rw [hQy (u 1)]
            by_cases h1 : u 1 = y
            · rw [ite_eq_left h1, one_mul, ih (Fin.tail u) h1]
              congr 1; exact propext ⟨fun h k ↦ Fin.cases h1 (fun j ↦ h j) k, fun h j ↦ h j.succ⟩
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h ↦ h1 (h 0))]
        rw [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, toKernel_apply_singleton]
        simp_rw [toKernel_apply_singleton]; rw [htail_shift w]
        rcases hfin3 (w 1) with hw10 | hw1 | hw1
        · have hQ0 : (Q.val (w 0) 0 : ℝ≥0∞) = 0 := by
            rcases hfin3 (w 0) with hw0 | hw0 | hw0 <;> simp [hw0, Q, absorbingFourLumpedWitness]
          have hno0 : ∀ a : Fin 4, π (f a) ≠ 0 := by decide
          rw [hw10, hQ0, zero_mul, mul_zero, hlhs_eq]; split_ifs <;> simp [hw10, hno0]
        all_goals
          have hw1_12 : w 1 = 1 ∨ w 1 = 2 := by simp [hw1]
          rw [htail_abs (w 1) hw1_12 m (Fin.tail w) rfl, hlhs_eq]; simp only [Fin.tail]
          by_cases htail : ∀ k : Fin m, w k.succ.succ = w 1
          · simp only [htail, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              PMF.map_apply, PMF.toMeasure_apply _ (Set.toFinite _).measurableSet, tsum_fintype]
            let s : ℝ≥0 := (ν 0).toNNReal + (ν 1).toNNReal
            have hs_coe : (s : ℝ≥0∞) = ν 0 + ν 1 := by
              simp [s, ENNReal.coe_add, ENNReal.coe_toNNReal (ν.apply_ne_top _)]
            have hdiv : ∀ (a : Fin 4) (j : Fin 3),
                (a = 0 ∧ j = 1 ∨ a = 1 ∧ j = 2) → (ν 0 + ν 1) * (Q.val 0 j : ℝ≥0∞) = ν a := by
              rintro a j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> by_cases hs0 : s = 0
              · obtain ⟨hv0, hv1⟩ := add_eq_zero.mp (hs_coe.symm.trans (by simp [hs0]))
                simp [hv0, hv1]
              · have hQ : Q.val 0 1 = (ν 0).toNNReal / s := by
                  simp [Q, absorbingFourLumpedWitness, s, hs0]
                rw [← hs_coe, hQ, ← ENNReal.coe_mul, mul_div_cancel₀ _ hs0,
                  ENNReal.coe_toNNReal (ν.apply_ne_top 0)]
              · obtain ⟨hv0, hv1⟩ := add_eq_zero.mp (hs_coe.symm.trans (by simp [hs0]))
                simp [hv0, hv1]
              · have hQ : Q.val 0 2 = (ν 1).toNNReal / s := by
                  simp [Q, absorbingFourLumpedWitness, s, hs0]
                rw [← hs_coe, hQ, ← ENNReal.coe_mul, mul_div_cancel₀ _ hs0,
                  ENNReal.coe_toNNReal (ν.apply_ne_top 1)]
            rw [hw1]
            rcases hfin3 (w 0) with hw0 | hw0 | hw0 <;> rw [hw0]
            · first
              | simpa [htail, Fin.sum_univ_four, π, f, absorbingFourProj, absorbingFourStep] using
                  (hdiv 0 1 (Or.inl ⟨rfl, rfl⟩)).symm
              | simpa [htail, Fin.sum_univ_four, π, f, absorbingFourProj, absorbingFourStep] using
                  (hdiv 1 2 (Or.inr ⟨rfl, rfl⟩)).symm
            · simp [Fin.sum_univ_four, π, f, absorbingFourProj, absorbingFourStep, Q,
                absorbingFourLumpedWitness]
            · simp [Fin.sum_univ_four, π, f, absorbingFourProj, absorbingFourStep, Q,
                absorbingFourLumpedWitness]
          · simp [htail]
    exact hlaw.map_eq
  · intro hL
    have h01 := hL 0 1 1 rfl
    have hfilt : Finset.univ.filter (fun x₂ : Fin 4 ↦ absorbingFourProj x₂ = 1) = {2} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h01
    simp [absorbingFourMatrix_def, absorbingFourStep] at h01

end LumpabilityWitnessesAndSharpness
end Matrix.rowStochastic

end Papers.arxiv_2101_00608
