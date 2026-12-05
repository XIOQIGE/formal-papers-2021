/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.SteadyState

/-!
# Thermal Gibbs Equilibrium, Time-Domain NESS Heat Flux, Conservation, and Magnetic Continuity

This module formalizes the time-domain nonequilibrium steady-state (NESS) thermodynamic observables,
spatial heat-current conservation, Gibbs equilibrium covariance, and magnetic-field continuity for
the charged harmonic chain under standard Lean axioms:

1. **Gibbs equilibrium covariance**:
   `MagneticChain.steadyCovariance_eq_gibbs` (`Σ(T, T) = T • P⁻¹`) and its velocity-block identity
   `MagneticChain.steadyCovariance_gibbs_toBlocks₂₂`.
2. **Time-domain NESS observables**:
   `MagneticChain.siteMeanSqVel`, `MagneticChain.leftBathPower`,
   `MagneticChain.steadyHeatCurrent`, `MagneticChain.steadyRightHeatFlux`, and
   `MagneticChain.bondHeatCurrent`, together with nonnegativity and zero equilibrium current.
3. **Exact spatial heat-current conservation**:
   `MagneticChain.steadyHeatCurrent_eq_steadyRightHeatFlux` (including `N = 1`) and
   `MagneticChain.bondHeatCurrent_eq_steadyHeatCurrent` for every bond and both boundary conditions.
4. **Continuity in the magnetic field**:
   `continuous_steadyCovariance_uniform` and `continuous_steadyHeatCurrent_uniform`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:model}` (Section 2.2): time-domain steady-state heat current from the left reservoir,
  spatial invariance across the chain, vanishing current at `T_L = T_R`, and continuity in `B`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology Papers.arxiv_2106_12069

namespace Papers.arxiv_2106_12069

/-! ### 1. Thermal Equilibrium Gibbs Covariance (`T_L = T_R = T`) -/

private lemma energyMatrix_mul_inv (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k) :
    C.energyMatrix * C.energyMatrix⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (C.posDef_energyMatrix hm hk).det_pos.ne'.isUnit

private lemma energyMatrix_inv_mul (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k) :
    C.energyMatrix⁻¹ * C.energyMatrix = 1 :=
  Matrix.nonsing_inv_mul _ (C.posDef_energyMatrix hm hk).det_pos.ne'.isUnit

private lemma isSymm_energyMatrix_inv (C : MagneticChain) :
    C.energyMatrix⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, C.isSymm_energyMatrix]

private lemma energyMatrix_inv_toBlocks (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k) :
    (C.energyMatrix⁻¹).toBlocks₂₁ = 0 ∧
      (C.energyMatrix⁻¹).toBlocks₁₂ = 0 ∧
      (C.energyMatrix⁻¹).toBlocks₂₂ = C.m⁻¹ • 1 := by
  have hmul : C.energyMatrix * C.energyMatrix⁻¹ = 1 := energyMatrix_mul_inv C hm hk
  have hP : C.energyMatrix = Matrix.fromBlocks C.energyMatrix.toBlocks₁₁ 0 0 (C.m • 1) := by
    rw [← C.energyMatrix_toBlocks₁₂, ← C.energyMatrix_toBlocks₂₁, ← C.energyMatrix_toBlocks₂₂,
      Matrix.fromBlocks_toBlocks]
  have hPi : C.energyMatrix⁻¹ = Matrix.fromBlocks (C.energyMatrix⁻¹).toBlocks₁₁
      (C.energyMatrix⁻¹).toBlocks₁₂ (C.energyMatrix⁻¹).toBlocks₂₁
      (C.energyMatrix⁻¹).toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks _).symm
  nth_rw 1 [hP] at hmul
  rw [hPi, Matrix.fromBlocks_multiply] at hmul
  have h1_21 : (1 : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ).toBlocks₂₁ = 0 := by
    ext i j
    change (1 : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ) (.inr i) (.inl j) = 0
    simp
  have h1_22 : (1 : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ).toBlocks₂₂ = 1 := by
    ext i j
    change (1 : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℝ) (.inr i) (.inr j) =
      (1 : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℝ) i j
    simp [Matrix.one_apply]
  have h21 : C.m • (C.energyMatrix⁻¹).toBlocks₂₁ = 0 := by
    simpa [Matrix.zero_mul, Matrix.smul_mul, Matrix.one_mul, zero_add, h1_21] using
      congrArg Matrix.toBlocks₂₁ hmul
  have h21' : (C.energyMatrix⁻¹).toBlocks₂₁ = 0 :=
    (smul_eq_zero.mp h21).resolve_left hm.ne'
  have h22 : C.m • (C.energyMatrix⁻¹).toBlocks₂₂ = 1 := by
    simpa [Matrix.zero_mul, Matrix.smul_mul, Matrix.one_mul, zero_add, h1_22] using
      congrArg Matrix.toBlocks₂₂ hmul
  have h22' : (C.energyMatrix⁻¹).toBlocks₂₂ = C.m⁻¹ • 1 := by
    have := congrArg (C.m⁻¹ • ·) h22
    simpa [smul_smul, inv_mul_cancel₀ hm.ne', one_smul] using this
  have h12' : (C.energyMatrix⁻¹).toBlocks₁₂ = 0 := by
    have hsym : (C.energyMatrix⁻¹)ᵀ = C.energyMatrix⁻¹ := isSymm_energyMatrix_inv C
    have hblk := congrArg Matrix.toBlocks₁₂ hsym
    have htr : ((C.energyMatrix⁻¹)ᵀ).toBlocks₁₂ = ((C.energyMatrix⁻¹).toBlocks₂₁)ᵀ := rfl
    rw [htr, h21', Matrix.transpose_zero] at hblk
    exact hblk.symm
  exact ⟨h21', h12', h22'⟩

private lemma energyMatrix_mul_bathGainMatrix (C : MagneticChain) (hm : C.m ≠ 0) :
    C.energyMatrix * C.bathGainMatrix = C.γ • C.bathObsMatrixᵀ := by
  ext r c; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases r with r | r
  · have h1 : (∑ i : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.energyMatrix (.inl r) (.inl i) * C.bathGainMatrix (.inl i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases c with c | c <;> fin_cases c <;> simp [MagneticChain.bathGainMatrix_apply]
    have h2 : (∑ i : Fin C.N ⊕ Fin C.N,
        C.energyMatrix (.inl r) (.inr i) * C.bathGainMatrix (.inr i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h12 : C.energyMatrix (.inl r) (.inr i) = C.energyMatrix.toBlocks₁₂ r i := rfl
        rw [h12, C.energyMatrix_toBlocks₁₂]; simp
    rw [h1, h2, zero_add]; rcases c with c | c <;> fin_cases c <;> simp
  · have h1 : (∑ i : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.energyMatrix (.inr r) (.inl i) * C.bathGainMatrix (.inl i) c) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h21 : C.energyMatrix (.inr r) (.inl i) = C.energyMatrix.toBlocks₂₁ r i := rfl
        rw [h21, C.energyMatrix_toBlocks₂₁]; simp
    have h2 : (∑ i : Fin C.N ⊕ Fin C.N,
        C.energyMatrix (.inr r) (.inr i) * C.bathGainMatrix (.inr i) c) =
        C.m * C.bathGainMatrix (.inr r) c := by
      refine (Finset.sum_eq_single r (fun i _ hi ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have h22 : C.energyMatrix (.inr r) (.inr i) = C.energyMatrix.toBlocks₂₂ r i := rfl
        rw [h22, C.energyMatrix_toBlocks₂₂]; simp [hi.symm]
      · have h22 : C.energyMatrix (.inr r) (.inr r) = C.energyMatrix.toBlocks₂₂ r r := rfl
        rw [h22, C.energyMatrix_toBlocks₂₂]; simp
    rw [h1, zero_add, h2, MagneticChain.bathGainMatrix_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]; field_simp

private lemma bathObsMatrix_mul_energyMatrix_inv (C : MagneticChain) (hm : 0 < C.m)
    (hk : 0 < C.k) :
    C.bathObsMatrix * C.energyMatrix⁻¹ = C.m⁻¹ • C.bathObsMatrix := by
  obtain ⟨h21, _, h22⟩ := energyMatrix_inv_toBlocks C hm hk
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, smul_eq_mul]
  have h1 : (∑ i : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
      C.bathObsMatrix r (.inl i) * C.energyMatrix⁻¹ (.inl i) c) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rcases r with r | r <;> fin_cases r <;> simp
  rw [h1, zero_add]
  rcases c with j | j
  · have h2 : (∑ i : Fin C.N ⊕ Fin C.N,
        C.bathObsMatrix r (.inr i) * C.energyMatrix⁻¹ (.inr i) (.inl j)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hij : C.energyMatrix⁻¹ (.inr i) (.inl j) =
            (C.energyMatrix⁻¹).toBlocks₂₁ i j := rfl
        rw [hij, h21]; simp
    rw [h2]
    rcases r with r | r <;> fin_cases r <;> simp
  · refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
    · have hij' : C.energyMatrix⁻¹ (.inr i) (.inr j) =
          (C.energyMatrix⁻¹).toBlocks₂₂ i j := rfl
      rw [hij', h22]; simp [hij]
    · have hjj : C.energyMatrix⁻¹ (.inr j) (.inr j) =
          (C.energyMatrix⁻¹).toBlocks₂₂ j j := rfl
      rw [hjj, h22]; simp [mul_comm]

private lemma energyMatrix_inv_mul_bathObsMatrix_transpose (C : MagneticChain) (hm : 0 < C.m)
    (hk : 0 < C.k) :
    C.energyMatrix⁻¹ * C.bathObsMatrixᵀ = C.m⁻¹ • C.bathObsMatrixᵀ := by
  have ht := congrArg Matrix.transpose (bathObsMatrix_mul_energyMatrix_inv C hm hk)
  rwa [Matrix.transpose_mul, Matrix.transpose_smul, isSymm_energyMatrix_inv C] at ht

private lemma mul_indicator_pair_eq {ι : Type*} [DecidableEq ι] (a b i j : ι) (c : ℝ) :
    c * ((if i = a then (1 : ℝ) else 0) * (if j = a then 1 else 0) +
      (if i = b then 1 else 0) * (if j = b then 1 else 0)) =
    (if i = a ∧ j = a then c else 0) + (if i = b ∧ j = b then c else 0) := by
  have hA : (if i = a then (1 : ℝ) else 0) * (if j = a then 1 else 0) =
      if i = a ∧ j = a then 1 else 0 := by
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
  have hB : (if i = b then (1 : ℝ) else 0) * (if j = b then 1 else 0) =
      if i = b ∧ j = b then 1 else 0 := by
    by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj]
  rw [hA, hB, mul_add]
  by_cases ha : i = a ∧ j = a <;> by_cases hb : i = b ∧ j = b <;> simp [ha, hb]

private lemma bathObsMatrix_transpose_mul_eq_noise (C : MagneticChain) (hγ : 0 < C.γ)
    {T : ℝ} (hT : 0 ≤ T) :
    (2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix) =
      C.noiseMatrix T T * (C.noiseMatrix T T)ᵀ := by
  obtain ⟨h11, h12, h21, h22⟩ := C.noiseMatrix_mul_transpose_toBlocks hγ.le hT hT
  have hlhs11 : ((2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix)).toBlocks₁₁ =
      0 := by
    ext r c; simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    simp
  have hlhs12 : ((2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix)).toBlocks₁₂ =
      0 := by
    ext r c; simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    simp
  have hlhs21 : ((2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix)).toBlocks₂₁ =
      0 := by
    ext r c; simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    simp
  have hlhs22 : ((2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix)).toBlocks₂₂ =
      (C.noiseMatrix T T * (C.noiseMatrix T T)ᵀ).toBlocks₂₂ := by
    rw [h22]; ext i j
    by_cases hN : 0 < C.N
    · rcases i with i | i <;> rcases j with j | j <;>
        simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          MagneticChain.bathObsMatrix_apply, hN, dite_true, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add] <;>
        exact mul_indicator_pair_eq _ _ i j _
    · rcases i with i | i <;> exact absurd i.pos hN
  rw [← Matrix.fromBlocks_toBlocks
      ((2 * C.γ * T / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix)),
    ← Matrix.fromBlocks_toBlocks (C.noiseMatrix T T * (C.noiseMatrix T T)ᵀ),
    hlhs11, hlhs12, hlhs21, hlhs22, h11, h12, h21]

/-- **Thermal equilibrium Gibbs covariance**: at equal reservoir temperatures `T_L = T_R = T ≥ 0`,
the unique NESS covariance matrix equals `T • C.energyMatrix⁻¹`. -/
theorem MagneticChain.steadyCovariance_eq_gibbs (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T : ℝ} (hT : 0 ≤ T) :
    C.steadyCovariance T T = T • C.energyMatrix⁻¹ := by
  have hP := C.isSymm_energyMatrix
  have hPi := isSymm_energyMatrix_inv C
  have hskew : C.energyMatrix * C.conservativeDrift + C.conservativeDriftᵀ * C.energyMatrix =
      0 := by
    have hs := C.energyMatrix_mul_conservativeDrift_skew hm.ne'
    have h1 : C.conservativeDriftᵀ * C.energyMatrix = -(C.energyMatrix * C.conservativeDrift) := by
      calc C.conservativeDriftᵀ * C.energyMatrix
          = C.conservativeDriftᵀ * C.energyMatrixᵀ := by rw [hP]
        _ = (C.energyMatrix * C.conservativeDrift)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = -(C.energyMatrix * C.conservativeDrift) := hs
    rw [h1, add_neg_cancel]
  have hBG := energyMatrix_mul_bathGainMatrix C hm.ne'
  have hBGt : C.bathGainMatrixᵀ * C.energyMatrix = C.γ • C.bathObsMatrix := by
    have ht := congrArg Matrix.transpose hBG
    rwa [Matrix.transpose_mul, hP, Matrix.transpose_smul, Matrix.transpose_transpose] at ht
  have hconj : C.energyMatrix * C.driftMatrix + C.driftMatrixᵀ * C.energyMatrix =
      -(2 * C.γ) • (C.bathObsMatrixᵀ * C.bathObsMatrix) := by
    rw [C.driftMatrix_eq_conservativeDrift_sub, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.sub_mul, Matrix.transpose_mul, ← Matrix.mul_assoc, hBG, Matrix.mul_assoc, hBGt]
    calc (C.energyMatrix * C.conservativeDrift - C.γ • C.bathObsMatrixᵀ * C.bathObsMatrix) +
          (C.conservativeDriftᵀ * C.energyMatrix - C.bathObsMatrixᵀ * (C.γ • C.bathObsMatrix))
        = (C.energyMatrix * C.conservativeDrift + C.conservativeDriftᵀ * C.energyMatrix) -
            ((C.γ • (C.bathObsMatrixᵀ * C.bathObsMatrix)) +
              (C.γ • (C.bathObsMatrixᵀ * C.bathObsMatrix))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]; abel
      _ = -(2 * C.γ) • (C.bathObsMatrixᵀ * C.bathObsMatrix) := by
          rw [hskew, zero_sub, ← add_smul, ← two_mul, ← neg_smul]
  have hlyap1 : C.driftMatrix * C.energyMatrix⁻¹ + C.energyMatrix⁻¹ * C.driftMatrixᵀ =
      -(2 * C.γ / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix) := by
    have hmul := congrArg (fun X ↦ C.energyMatrix⁻¹ * X * C.energyMatrix⁻¹) hconj
    have hlhs : C.energyMatrix⁻¹ *
        (C.energyMatrix * C.driftMatrix + C.driftMatrixᵀ * C.energyMatrix) * C.energyMatrix⁻¹ =
        C.driftMatrix * C.energyMatrix⁻¹ + C.energyMatrix⁻¹ * C.driftMatrixᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc C.energyMatrix⁻¹ C.energyMatrix,
        energyMatrix_inv_mul C hm hk, Matrix.one_mul,
        Matrix.mul_assoc C.energyMatrix⁻¹ (C.driftMatrixᵀ * C.energyMatrix),
        Matrix.mul_assoc C.driftMatrixᵀ C.energyMatrix C.energyMatrix⁻¹,
        energyMatrix_mul_inv C hm hk, Matrix.mul_one]
    have hrhs : C.energyMatrix⁻¹ * (-(2 * C.γ) • (C.bathObsMatrixᵀ * C.bathObsMatrix)) *
        C.energyMatrix⁻¹ = -(2 * C.γ / C.m ^ 2) • (C.bathObsMatrixᵀ * C.bathObsMatrix) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        energyMatrix_inv_mul_bathObsMatrix_transpose C hm hk, Matrix.mul_assoc,
        bathObsMatrix_mul_energyMatrix_inv C hm hk, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul]
      congr 1; ring
    rw [hlhs, hrhs] at hmul; exact hmul
  have hlyap : C.driftMatrix * (T • C.energyMatrix⁻¹) +
      (T • C.energyMatrix⁻¹) * C.driftMatrixᵀ =
      -(C.noiseMatrix T T * (C.noiseMatrix T T)ᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hlyap1, smul_smul]
    rw [show T * -(2 * C.γ / C.m ^ 2) = -(2 * C.γ * T / C.m ^ 2) by ring, neg_smul,
      bathObsMatrix_transpose_mul_eq_noise C hγ hT]
  exact (C.steadyCovariance_eq_of_lyapunov hN hm hk hγ hlyap).symm

/-- At thermal equilibrium `T_L = T_R = T ≥ 0`, the velocity covariance block satisfies
equipartition `(C.steadyCovariance T T).toBlocks₂₂ = (T / C.m) • 1`. -/
theorem MagneticChain.steadyCovariance_gibbs_toBlocks₂₂ (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T : ℝ} (hT : 0 ≤ T) :
    (C.steadyCovariance T T).toBlocks₂₂ = (T / C.m) • 1 := by
  have hsmul : (T • C.energyMatrix⁻¹).toBlocks₂₂ = T • (C.energyMatrix⁻¹).toBlocks₂₂ := rfl
  rw [C.steadyCovariance_eq_gibbs hN hm hk hγ hT, hsmul,
    (energyMatrix_inv_toBlocks C hm hk).2.2, smul_smul, div_eq_mul_inv]

/-! ### 2. Time-Domain NESS Observables -/

/-- Steady-state mean-square velocity `⟨v_{x,l}^2 + v_{y,l}^2⟩_ss` at site `l : Fin C.N`. -/
noncomputable def MagneticChain.siteMeanSqVel (C : MagneticChain) (T_L T_R : ℝ)
    (l : Fin C.N) : ℝ :=
  C.steadyCovariance T_L T_R (.inr (.inl l)) (.inr (.inl l)) +
    C.steadyCovariance T_L T_R (.inr (.inr l)) (.inr (.inr l))

/-- Definitional expansion of `MagneticChain.siteMeanSqVel`. -/
theorem MagneticChain.siteMeanSqVel_def (C : MagneticChain) (T_L T_R : ℝ) (l : Fin C.N) :
    C.siteMeanSqVel T_L T_R l =
      C.steadyCovariance T_L T_R (.inr (.inl l)) (.inr (.inl l)) +
        C.steadyCovariance T_L T_R (.inr (.inr l)) (.inr (.inr l)) := by rfl

/-- Nonnegativity of `MagneticChain.siteMeanSqVel`. -/
theorem MagneticChain.siteMeanSqVel_nonneg (C : MagneticChain) (T_L T_R : ℝ) (l : Fin C.N) :
    0 ≤ C.siteMeanSqVel T_L T_R l :=
  add_nonneg (C.posSemidef_steadyCovariance T_L T_R).diag_nonneg
    (C.posSemidef_steadyCovariance T_L T_R).diag_nonneg

/-- Equipartition of site kinetic energy at thermal equilibrium `T_L = T_R = T ≥ 0`:
`C.siteMeanSqVel T T l = 2 * T / C.m`. -/
theorem MagneticChain.siteMeanSqVel_eq_gibbs (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T : ℝ} (hT : 0 ≤ T) (l : Fin C.N) :
    C.siteMeanSqVel T T l = 2 * T / C.m := by
  have h22 := C.steadyCovariance_gibbs_toBlocks₂₂ hN hm hk hγ hT
  have hx : C.steadyCovariance T T (.inr (.inl l)) (.inr (.inl l)) =
      (C.steadyCovariance T T).toBlocks₂₂ (.inl l) (.inl l) := rfl
  have hy : C.steadyCovariance T T (.inr (.inr l)) (.inr (.inr l)) =
      (C.steadyCovariance T T).toBlocks₂₂ (.inr l) (.inr l) := rfl
  rw [MagneticChain.siteMeanSqVel_def, hx, hy, h22]
  simp; ring

/-- Power `2 γ T_L / m` injected by the left thermal reservoir white noise (guarded at `C.N = 0`).
-/
noncomputable def MagneticChain.leftBathPower (C : MagneticChain) (T_L : ℝ) : ℝ :=
  if 0 < C.N then 2 * C.γ * T_L / C.m else 0

/-- Definitional expansion of `MagneticChain.leftBathPower`. -/
theorem MagneticChain.leftBathPower_def (C : MagneticChain) (T_L : ℝ) :
    C.leftBathPower T_L = if 0 < C.N then 2 * C.γ * T_L / C.m else 0 := by rfl

/-- Evaluation of `MagneticChain.leftBathPower` when `0 < C.N`. -/
@[simp, grind =]
theorem MagneticChain.leftBathPower_of_pos (C : MagneticChain) (hN : 0 < C.N) (T_L : ℝ) :
    C.leftBathPower T_L = 2 * C.γ * T_L / C.m := by
  simp [MagneticChain.leftBathPower_def, hN]

/-- Steady-state heat current from the left reservoir into the chain,
`J_L = 2 γ T_L / m - γ ⟨v_{x,0}^2 + v_{y,0}^2⟩_ss` (guarded at `C.N = 0`). -/
noncomputable def MagneticChain.steadyHeatCurrent (C : MagneticChain) (T_L T_R : ℝ) : ℝ :=
  if hN : 0 < C.N then 2 * C.γ * T_L / C.m - C.γ * C.siteMeanSqVel T_L T_R ⟨0, hN⟩ else 0

/-- Definitional expansion of `MagneticChain.steadyHeatCurrent`. -/
theorem MagneticChain.steadyHeatCurrent_def (C : MagneticChain) (T_L T_R : ℝ) :
    C.steadyHeatCurrent T_L T_R =
      if hN : 0 < C.N then 2 * C.γ * T_L / C.m - C.γ * C.siteMeanSqVel T_L T_R ⟨0, hN⟩
      else 0 := by rfl

/-- Evaluation of `MagneticChain.steadyHeatCurrent` when `0 < C.N`. -/
@[simp, grind =]
theorem MagneticChain.steadyHeatCurrent_of_pos (C : MagneticChain) (hN : 0 < C.N)
    (T_L T_R : ℝ) :
    C.steadyHeatCurrent T_L T_R = 2 * C.γ * T_L / C.m - C.γ * C.siteMeanSqVel T_L T_R ⟨0, hN⟩ := by
  simp [MagneticChain.steadyHeatCurrent_def, hN]

/-- Vanishing of the NESS heat current at thermal equilibrium `T_L = T_R = T ≥ 0`. -/
theorem MagneticChain.steadyHeatCurrent_self_eq_zero (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T : ℝ} (hT : 0 ≤ T) :
    C.steadyHeatCurrent T T = 0 := by
  rw [C.steadyHeatCurrent_of_pos hN, C.siteMeanSqVel_eq_gibbs hN hm hk hγ hT]; ring

/-- Steady-state heat flux from the chain into the right reservoir,
`J_R = γ ⟨v_{x,N-1}^2 + v_{y,N-1}^2⟩_ss - 2 γ T_R / m` (guarded at `C.N = 0`). -/
noncomputable def MagneticChain.steadyRightHeatFlux (C : MagneticChain) (T_L T_R : ℝ) : ℝ :=
  if hN : 0 < C.N then
    C.γ * C.siteMeanSqVel T_L T_R ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ - 2 * C.γ * T_R / C.m
  else 0

/-- Definitional expansion of `MagneticChain.steadyRightHeatFlux`. -/
theorem MagneticChain.steadyRightHeatFlux_def (C : MagneticChain) (T_L T_R : ℝ) :
    C.steadyRightHeatFlux T_L T_R = if hN : 0 < C.N then
        C.γ * C.siteMeanSqVel T_L T_R ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ - 2 * C.γ * T_R / C.m
      else 0 := by rfl

/-- Evaluation of `MagneticChain.steadyRightHeatFlux` when `0 < C.N`. -/
@[simp, grind =]
theorem MagneticChain.steadyRightHeatFlux_of_pos (C : MagneticChain) (hN : 0 < C.N)
    (T_L T_R : ℝ) :
    C.steadyRightHeatFlux T_L T_R =
      C.γ * C.siteMeanSqVel T_L T_R ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ - 2 * C.γ * T_R / C.m := by
  simp [MagneticChain.steadyRightHeatFlux_def, hN]

/-- Harmonic spring heat current `⟨k (x_p - x_{p+1}) v_{x,p+1} + k (y_p - y_{p+1}) v_{y,p+1}⟩_ss`
flowing across bond `p : Fin (C.N - 1)` from site `p` to site `p + 1` in NESS. -/
noncomputable def MagneticChain.bondHeatCurrent (C : MagneticChain) (T_L T_R : ℝ)
    (p : Fin (C.N - 1)) : ℝ :=
  let p1 : Fin C.N := ⟨p.1 + 1, by omega⟩
  match (motive := (bc : ChainBoundary) →
      Matrix (ChainStateIdx bc C.N) (ChainStateIdx bc C.N) ℝ → ℝ) C.bc,
      C.steadyCovariance T_L T_R with
  | .fixed, cov =>
    let p0 : Fin C.N := ⟨p.1, by omega⟩
    C.k * ((cov (.inl (.inl p0)) (.inr (.inl p1)) - cov (.inl (.inl p1)) (.inr (.inl p1))) +
      (cov (.inl (.inr p0)) (.inr (.inr p1)) - cov (.inl (.inr p1)) (.inr (.inr p1))))
  | .free, cov =>
    -C.k * (cov (.inl (.inl p)) (.inr (.inl p1)) + cov (.inl (.inr p)) (.inr (.inr p1)))

/-- Definitional expansion of `MagneticChain.bondHeatCurrent`. -/
theorem MagneticChain.bondHeatCurrent_def (C : MagneticChain) (T_L T_R : ℝ)
    (p : Fin (C.N - 1)) :
    C.bondHeatCurrent T_L T_R p =
      let p1 : Fin C.N := ⟨p.1 + 1, by omega⟩
      match (motive := (bc : ChainBoundary) →
          Matrix (ChainStateIdx bc C.N) (ChainStateIdx bc C.N) ℝ → ℝ) C.bc,
          C.steadyCovariance T_L T_R with
      | .fixed, cov =>
        let p0 : Fin C.N := ⟨p.1, by omega⟩
        C.k * ((cov (.inl (.inl p0)) (.inr (.inl p1)) - cov (.inl (.inl p1)) (.inr (.inl p1))) +
          (cov (.inl (.inr p0)) (.inr (.inr p1)) - cov (.inl (.inr p1)) (.inr (.inr p1))))
      | .free, cov =>
        -C.k * (cov (.inl (.inl p)) (.inr (.inl p1)) + cov (.inl (.inr p)) (.inr (.inr p1))) := by
  rfl

/-- Evaluation of `MagneticChain.bondHeatCurrent` for fixed boundaries. -/
@[simp, grind =]
theorem MagneticChain.bondHeatCurrent_fixed (C : MagneticChain) (T_L T_R : ℝ)
    (p : Fin (C.N - 1)) :
    ({ C with bc := .fixed } : MagneticChain).bondHeatCurrent T_L T_R p =
      C.k *
        ((({ C with bc := .fixed } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inl ⟨p.1, by dsimp; omega⟩))
            (.inr (.inl ⟨p.1 + 1, by dsimp; omega⟩)) -
          ({ C with bc := .fixed } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inl ⟨p.1 + 1, by dsimp; omega⟩))
            (.inr (.inl ⟨p.1 + 1, by dsimp; omega⟩))) +
        (({ C with bc := .fixed } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inr ⟨p.1, by dsimp; omega⟩))
            (.inr (.inr ⟨p.1 + 1, by dsimp; omega⟩)) -
          ({ C with bc := .fixed } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inr ⟨p.1 + 1, by dsimp; omega⟩))
            (.inr (.inr ⟨p.1 + 1, by dsimp; omega⟩)))) := by
  rfl

/-- Evaluation of `MagneticChain.bondHeatCurrent` for free boundaries. -/
@[simp, grind =]
theorem MagneticChain.bondHeatCurrent_free (C : MagneticChain) (T_L T_R : ℝ)
    (p : Fin (C.N - 1)) :
    ({ C with bc := .free } : MagneticChain).bondHeatCurrent T_L T_R p =
      -C.k *
        (({ C with bc := .free } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inl p)) (.inr (.inl ⟨p.1 + 1, by dsimp; omega⟩)) +
          ({ C with bc := .free } : MagneticChain).steadyCovariance T_L T_R
            (.inl (.inr p)) (.inr (.inr ⟨p.1 + 1, by dsimp; omega⟩))) := by
  rfl

/-- Vanishing of every bond heat current at thermal equilibrium `T_L = T_R = T ≥ 0`. -/
theorem MagneticChain.bondHeatCurrent_self_eq_zero (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T : ℝ} (hT : 0 ≤ T) (p : Fin (C.N - 1)) :
    C.bondHeatCurrent T T p = 0 := by
  have hgibbs := C.steadyCovariance_eq_gibbs hN hm hk hγ hT
  have h12 := (energyMatrix_inv_toBlocks C hm hk).2.1
  have hzero (a : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N) (b : Fin C.N ⊕ Fin C.N) :
      C.steadyCovariance T T (.inl a) (.inr b) = 0 := by
    rw [hgibbs]
    have hblk : C.energyMatrix⁻¹ (.inl a) (.inr b) = (C.energyMatrix⁻¹).toBlocks₁₂ a b := rfl
    simp [hblk, h12]
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  cases bc
  · simp only [MagneticChain.bondHeatCurrent_def]
    rw [hzero, hzero, hzero, hzero]; ring
  · simp only [MagneticChain.bondHeatCurrent_def]
    rw [hzero, hzero]; ring

/-! ### 3. Exact Spatial Conservation of NESS Heat Current -/

private lemma freeDiffMatrix_mulVec_apply {N : ℕ} (v : Fin N → ℝ) (p : Fin (N - 1)) :
    (freeDiffMatrix N *ᵥ v) p = v ⟨p.1 + 1, by omega⟩ - v ⟨p.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let i0 : Fin N := ⟨p.1, by omega⟩; let i1 : Fin N := ⟨p.1 + 1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero, add_zero]
  · simp only [i0, i1, freeDiffMatrix_apply]; split_ifs <;> first | (exfalso; omega) | ring
  · intro x hx
    have hx0 : x.1 ≠ p.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
    have hx1 : x.1 ≠ p.1 + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    simp [freeDiffMatrix_apply, show p.1 + 1 ≠ x.1 by omega, show p.1 ≠ x.1 by omega]

private lemma freeDiffMatrix_transpose_mulVec_apply {N : ℕ} (q : Fin (N - 1) → ℝ) (n : Fin N) :
    ((freeDiffMatrix N)ᵀ *ᵥ q) n =
      (if h0 : 0 < n.1 then q ⟨n.1 - 1, by omega⟩ else 0) -
        (if h1 : n.1 + 1 < N then q ⟨n.1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : (∑ p : Fin (N - 1), (freeDiffMatrix N)ᵀ n p * q p) =
      (∑ p : Fin (N - 1), if p.1 + 1 = n.1 then q p else 0) -
        (∑ p : Fin (N - 1), if p.1 = n.1 then q p else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply, freeDiffMatrix_apply]; split_ifs <;> ring
  have hs1 : (∑ p : Fin (N - 1), if p.1 + 1 = n.1 then q p else 0) =
      if h0 : 0 < n.1 then q ⟨n.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < n.1
    · simp only [h0, dite_true]
      exact (Finset.sum_eq_single (⟨n.1 - 1, by omega⟩ : Fin (N - 1))
        (fun p _ hp ↦ by
          simp [show p.1 + 1 ≠ n.1 from fun h ↦ hp (Fin.ext (show p.1 = n.1 - 1 by omega))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [Nat.sub_add_cancel h0])
    · simp only [h0, dite_false]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [show p.1 + 1 ≠ n.1 by omega]
  have hs2 : (∑ p : Fin (N - 1), if p.1 = n.1 then q p else 0) =
      if h1 : n.1 + 1 < N then q ⟨n.1, by omega⟩ else 0 := by
    by_cases h1 : n.1 + 1 < N
    · simp only [h1, dite_true]
      exact (Finset.sum_eq_single (⟨n.1, by omega⟩ : Fin (N - 1))
        (fun p _ hp ↦ by simp [show p.1 ≠ n.1 from fun h ↦ hp (Fin.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    · simp only [h1, dite_false]
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [show p.1 ≠ n.1 from fun h ↦ h1 (by have := p.2; omega)]
  rw [hsplit, hs1, hs2]

private lemma mul_transpose_diag_eq {ι : Type*} [Fintype ι] (A S : Matrix ι ι ℝ)
    (hS : S.IsSymm) (i : ι) : (S * Aᵀ) i i = (A * S) i i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsk : S i k = S k i := congrFun (congrFun hS.symm i) k
  rw [hsk, mul_comm]

private lemma fixed_steadyCovariance_pos_vel_skew {N : ℕ} {m k e γ : ℝ} {B : Fin N → ℝ}
    (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) (a b : Fin N ⊕ Fin N) :
    let C : MagneticChain := ⟨N, m, k, e, γ, B, .fixed⟩
    let cov := C.steadyCovariance T_L T_R
    cov (.inl a) (.inr b) = -cov (.inl b) (.inr a) := by
  intro C cov
  have hlyap := congrFun (congrFun (C.steadyCovariance_lyapunov hN hm hk hγ T_L T_R)
    (.inl a)) (.inl b)
  have hnoise : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ) (.inl a) (.inl b) = 0 := by
    have h11 : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₁₁ a b = 0 := by
      rw [(C.noiseMatrix_mul_transpose_toBlocks hγ.le hTL hTR).1]; rfl
    exact h11
  rw [Matrix.neg_apply, hnoise, neg_zero] at hlyap
  have hsym := C.isSymm_steadyCovariance T_L T_R
  have h1 : (C.driftMatrix * cov) (.inl a) (.inl b) = cov (.inl b) (.inr a) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : (∑ x : Fin N ⊕ Fin N, C.driftMatrix (.inl a) (.inl x) * cov (.inl x) (.inl b)) =
        0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hb : C.driftMatrix (.inl a) (.inl x) = C.driftMatrix.toBlocks₁₁ a x := rfl
        rw [hb, C.driftMatrix_toBlocks₁₁]; simp
    have hR : (∑ x : Fin N ⊕ Fin N, C.driftMatrix (.inl a) (.inr x) * cov (.inr x) (.inl b)) =
        cov (.inr a) (.inl b) := by
      refine (Finset.sum_eq_single a (fun x _ hxa ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have hb : C.driftMatrix (.inl a) (.inr x) = C.driftMatrix.toBlocks₁₂ a x := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C, hxa.symm]
      · have hb : C.driftMatrix (.inl a) (.inr a) = C.driftMatrix.toBlocks₁₂ a a := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
    rw [hL, zero_add, hR]
    dsimp only [cov]
    exact congrFun (congrFun hsym (.inl b)) (.inr a)
  have h2 : (cov * C.driftMatrixᵀ) (.inl a) (.inl b) = cov (.inl a) (.inr b) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : (∑ x : Fin N ⊕ Fin N, cov (.inl a) (.inl x) * C.driftMatrixᵀ (.inl x) (.inl b)) =
        0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hb : C.driftMatrixᵀ (.inl x) (.inl b) = C.driftMatrix.toBlocks₁₁ b x := rfl
        rw [hb, C.driftMatrix_toBlocks₁₁]; simp
    have hR : (∑ x : Fin N ⊕ Fin N, cov (.inl a) (.inr x) * C.driftMatrixᵀ (.inr x) (.inl b)) =
        cov (.inl a) (.inr b) := by
      refine (Finset.sum_eq_single b (fun x _ hxb ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have hb : C.driftMatrixᵀ (.inr x) (.inl b) = C.driftMatrix.toBlocks₁₂ b x := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C, hxb.symm]
      · have hb : C.driftMatrixᵀ (.inr b) (.inl b) = C.driftMatrix.toBlocks₁₂ b b := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
    rw [hL, zero_add, hR]
  simp only [Matrix.add_apply] at hlyap
  dsimp only [cov] at h1 h2 ⊢
  rw [h1, h2] at hlyap
  linarith

private lemma free_steadyCovariance_pos_vel_eq {N : ℕ} {m k e γ : ℝ} {B : Fin N → ℝ}
    (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) (p : Fin (N - 1)) :
    let C : MagneticChain := ⟨N, m, k, e, γ, B, .free⟩
    let cov := C.steadyCovariance T_L T_R
    let p0 : Fin N := ⟨p.1, by omega⟩
    let p1 : Fin N := ⟨p.1 + 1, by omega⟩
    cov (.inl (.inl p)) (.inr (.inl p0)) = cov (.inl (.inl p)) (.inr (.inl p1)) ∧
      cov (.inl (.inr p)) (.inr (.inr p0)) = cov (.inl (.inr p)) (.inr (.inr p1)) := by
  intro C cov p0 p1
  have hsym := C.isSymm_steadyCovariance T_L T_R
  have hdiag (q : Fin (N - 1) ⊕ Fin (N - 1)) :
      (C.driftMatrix * cov) (.inl q) (.inl q) = 0 := by
    have hlyap := congrFun (congrFun (C.steadyCovariance_lyapunov hN hm hk hγ T_L T_R)
      (.inl q)) (.inl q)
    have hnoise : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ) (.inl q) (.inl q) = 0 := by
      have h11 : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₁₁ q q = 0 := by
        rw [(C.noiseMatrix_mul_transpose_toBlocks hγ.le hTL hTR).1]; rfl
      exact h11
    rw [Matrix.neg_apply, hnoise, neg_zero] at hlyap
    simp only [Matrix.add_apply] at hlyap
    rw [mul_transpose_diag_eq C.driftMatrix (C.steadyCovariance T_L T_R) hsym] at hlyap
    dsimp only [cov]
    linarith
  have hrow (q : Fin (N - 1) ⊕ Fin (N - 1)) :
      (C.driftMatrix * cov) (.inl q) (.inl q) =
        match q with
        | .inl p' => cov (.inl (.inl p')) (.inr (.inl ⟨p'.1 + 1, by dsimp [C]; omega⟩)) -
            cov (.inl (.inl p')) (.inr (.inl ⟨p'.1, by dsimp [C]; omega⟩))
        | .inr p' => cov (.inl (.inr p')) (.inr (.inr ⟨p'.1 + 1, by dsimp [C]; omega⟩)) -
            cov (.inl (.inr p')) (.inr (.inr ⟨p'.1, by dsimp [C]; omega⟩)) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hL : (∑ x : Fin (N - 1) ⊕ Fin (N - 1),
        C.driftMatrix (.inl q) (.inl x) * cov (.inl x) (.inl q)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hb : C.driftMatrix (.inl q) (.inl x) = C.driftMatrix.toBlocks₁₁ q x := rfl
        rw [hb, C.driftMatrix_toBlocks₁₁]; simp
    rw [hL, zero_add, Fintype.sum_sum_type]
    rcases q with p' | p'
    · have hR0 : (∑ x : Fin N,
          C.driftMatrix (.inl (.inl p')) (.inr (.inr x)) * cov (.inr (.inr x)) (.inl (.inl p'))) =
          0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hb : C.driftMatrix (.inl (.inl p')) (.inr (.inr x)) =
              C.driftMatrix.toBlocks₁₂ (.inl p') (.inr x) := rfl
          rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
      have hR1 : (∑ x : Fin N,
          C.driftMatrix (.inl (.inl p')) (.inr (.inl x)) * cov (.inr (.inl x)) (.inl (.inl p'))) =
          (freeDiffMatrix N *ᵥ fun x ↦ cov (.inr (.inl x)) (.inl (.inl p'))) p' := by
        rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hb : C.driftMatrix (.inl (.inl p')) (.inr (.inl x)) =
            C.driftMatrix.toBlocks₁₂ (.inl p') (.inl x) := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
      rw [hR0, add_zero, hR1, freeDiffMatrix_mulVec_apply]
      let i0 : Fin N := ⟨p'.1, by omega⟩
      let i1 : Fin N := ⟨p'.1 + 1, by omega⟩
      have hs0 := congrFun (congrFun hsym (.inr (.inl i0))) (.inl (.inl p'))
      have hs1 := congrFun (congrFun hsym (.inr (.inl i1))) (.inl (.inl p'))
      simp only [Matrix.transpose_apply] at hs0 hs1
      change cov (.inl (.inl p')) (.inr (.inl i0)) = cov (.inr (.inl i0)) (.inl (.inl p')) at hs0
      change cov (.inl (.inl p')) (.inr (.inl i1)) = cov (.inr (.inl i1)) (.inl (.inl p')) at hs1
      rw [← hs0, ← hs1]
    · have hR0 : (∑ x : Fin N,
          C.driftMatrix (.inl (.inr p')) (.inr (.inl x)) * cov (.inr (.inl x)) (.inl (.inr p'))) =
          0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hb : C.driftMatrix (.inl (.inr p')) (.inr (.inl x)) =
              C.driftMatrix.toBlocks₁₂ (.inr p') (.inl x) := rfl
          rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
      have hR1 : (∑ x : Fin N,
          C.driftMatrix (.inl (.inr p')) (.inr (.inr x)) * cov (.inr (.inr x)) (.inl (.inr p'))) =
          (freeDiffMatrix N *ᵥ fun x ↦ cov (.inr (.inr x)) (.inl (.inr p'))) p' := by
        rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hb : C.driftMatrix (.inl (.inr p')) (.inr (.inr x)) =
            C.driftMatrix.toBlocks₁₂ (.inr p') (.inr x) := rfl
        rw [hb, C.driftMatrix_toBlocks₁₂]; simp [C]
      rw [hR0, zero_add, hR1, freeDiffMatrix_mulVec_apply]
      let i0 : Fin N := ⟨p'.1, by omega⟩
      let i1 : Fin N := ⟨p'.1 + 1, by omega⟩
      have hs0 := congrFun (congrFun hsym (.inr (.inr i0))) (.inl (.inr p'))
      have hs1 := congrFun (congrFun hsym (.inr (.inr i1))) (.inl (.inr p'))
      simp only [Matrix.transpose_apply] at hs0 hs1
      change cov (.inl (.inr p')) (.inr (.inr i0)) = cov (.inr (.inr i0)) (.inl (.inr p')) at hs0
      change cov (.inl (.inr p')) (.inr (.inr i1)) = cov (.inr (.inr i1)) (.inl (.inr p')) at hs1
      rw [← hs0, ← hs1]
  have hx := hdiag (.inl p); rw [hrow (.inl p)] at hx
  have hy := hdiag (.inr p); rw [hrow (.inr p)] at hy
  exact ⟨by linarith, by linarith⟩

private lemma sitewise_spring_balance (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R)
    (n : Fin C.N) :
    (∑ q : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.driftMatrix (.inr (.inl n)) (.inl q) *
          C.steadyCovariance T_L T_R (.inl q) (.inr (.inl n))) +
      (∑ q : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
        C.driftMatrix (.inr (.inr n)) (.inl q) *
          C.steadyCovariance T_L T_R (.inl q) (.inr (.inr n))) =
    C.m⁻¹ * ((if h0 : 0 < n.1 then C.bondHeatCurrent T_L T_R ⟨n.1 - 1, by omega⟩ else 0) -
      (if h1 : n.1 + 1 < C.N then C.bondHeatCurrent T_L T_R ⟨n.1, by omega⟩ else 0)) := by
  rcases C with ⟨N, m, k, e, γ, B, bc⟩
  dsimp only at hN hm hk hγ n ⊢
  cases bc
  · let Cf : MagneticChain := ⟨N, m, k, e, γ, B, .fixed⟩
    have h1 : (∑ q : Fin N ⊕ Fin N,
        Cf.driftMatrix (.inr (.inl n)) (.inl q) *
          Cf.steadyCovariance T_L T_R (.inl q) (.inr (.inl n))) =
        m⁻¹ * (-(stiffnessMatrix .fixed N k *ᵥ
          (fun j ↦ Cf.steadyCovariance T_L T_R (.inl (.inl j)) (.inr (.inl n)))) n) := by
      rw [Fintype.sum_sum_type]
      have hz : (∑ j : Fin N,
          Cf.driftMatrix (.inr (.inl n)) (.inl (.inr j)) *
            Cf.steadyCovariance T_L T_R (.inl (.inr j)) (.inr (.inl n))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hb : Cf.driftMatrix (.inr (.inl n)) (.inl (.inr j)) =
              Cf.driftMatrix.toBlocks₂₁ (.inl n) (.inr j) := rfl
          rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]; simp [Cf]
      rw [hz, add_zero, Matrix.mulVec, dotProduct, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb : Cf.driftMatrix (.inr (.inl n)) (.inl (.inl j)) =
          Cf.driftMatrix.toBlocks₂₁ (.inl n) (.inl j) := rfl
      rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]
      simp only [Cf, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul]
      ring
    have h2 : (∑ q : Fin N ⊕ Fin N,
        Cf.driftMatrix (.inr (.inr n)) (.inl q) *
          Cf.steadyCovariance T_L T_R (.inl q) (.inr (.inr n))) =
        m⁻¹ * (-(stiffnessMatrix .fixed N k *ᵥ
          (fun j ↦ Cf.steadyCovariance T_L T_R (.inl (.inr j)) (.inr (.inr n)))) n) := by
      rw [Fintype.sum_sum_type]
      have hz : (∑ j : Fin N,
          Cf.driftMatrix (.inr (.inr n)) (.inl (.inl j)) *
            Cf.steadyCovariance T_L T_R (.inl (.inl j)) (.inr (.inr n))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hb : Cf.driftMatrix (.inr (.inr n)) (.inl (.inl j)) =
              Cf.driftMatrix.toBlocks₂₁ (.inr n) (.inl j) := rfl
          rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]; simp [Cf]
      rw [hz, zero_add, Matrix.mulVec, dotProduct, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb : Cf.driftMatrix (.inr (.inr n)) (.inl (.inr j)) =
          Cf.driftMatrix.toBlocks₂₁ (.inr n) (.inr j) := rfl
      rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]
      simp only [Cf, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
      ring
    rw [h1, h2, neg_stiffnessMatrix_mulVec_apply, neg_stiffnessMatrix_mulVec_apply]
    have hskew := fixed_steadyCovariance_pos_vel_skew (e := e) (B := B) hN hm hk hγ hTL hTR
    have hx_diag : Cf.steadyCovariance T_L T_R (.inl (.inl n)) (.inr (.inl n)) = 0 := by
      have h := hskew (.inl n) (.inl n); linarith
    have hy_diag : Cf.steadyCovariance T_L T_R (.inl (.inr n)) (.inr (.inr n)) = 0 := by
      have h := hskew (.inr n) (.inr n); linarith
    rw [hx_diag, hy_diag]
    simp only [MagneticChain.bondHeatCurrent_def, mul_zero, sub_zero]
    have hsub1 : ∀ h1 : n.1 + 1 < N,
        Cf.steadyCovariance T_L T_R (.inl (.inl ⟨n.1 + 1, h1⟩)) (.inr (.inl n)) =
        -(Cf.steadyCovariance T_L T_R (.inl (.inl n)) (.inr (.inl ⟨n.1 + 1, h1⟩)) -
          Cf.steadyCovariance T_L T_R (.inl (.inl ⟨n.1 + 1, h1⟩)) (.inr (.inl ⟨n.1 + 1, h1⟩))) :=
      fun h1 ↦ by
        have hd : Cf.steadyCovariance T_L T_R
            (.inl (.inl ⟨n.1 + 1, h1⟩)) (.inr (.inl ⟨n.1 + 1, h1⟩)) = 0 := by
          have h := hskew (.inl ⟨n.1 + 1, h1⟩) (.inl ⟨n.1 + 1, h1⟩); linarith
        rw [hd, sub_zero]; exact hskew (.inl ⟨n.1 + 1, h1⟩) (.inl n)
    have hsub2 : ∀ h1 : n.1 + 1 < N,
        Cf.steadyCovariance T_L T_R (.inl (.inr ⟨n.1 + 1, h1⟩)) (.inr (.inr n)) =
        -(Cf.steadyCovariance T_L T_R (.inl (.inr n)) (.inr (.inr ⟨n.1 + 1, h1⟩)) -
          Cf.steadyCovariance T_L T_R (.inl (.inr ⟨n.1 + 1, h1⟩)) (.inr (.inr ⟨n.1 + 1, h1⟩))) :=
      fun h1 ↦ by
        have hd : Cf.steadyCovariance T_L T_R
            (.inl (.inr ⟨n.1 + 1, h1⟩)) (.inr (.inr ⟨n.1 + 1, h1⟩)) = 0 := by
          have h := hskew (.inr ⟨n.1 + 1, h1⟩) (.inr ⟨n.1 + 1, h1⟩); linarith
        rw [hd, sub_zero]; exact hskew (.inr ⟨n.1 + 1, h1⟩) (.inr n)
    have hsub0x : ∀ h0 : 0 < n.1,
        Cf.steadyCovariance T_L T_R (.inl (.inl (⟨n.1 - 1, by omega⟩ : Fin N))) (.inr (.inl n)) =
        Cf.steadyCovariance T_L T_R
            (.inl (.inl (⟨n.1 - 1, by omega⟩ : Fin N)))
            (.inr (.inl (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) -
          Cf.steadyCovariance T_L T_R
            (.inl (.inl (⟨(n.1 - 1) + 1, by omega⟩ : Fin N)))
            (.inr (.inl (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) :=
      fun h0 ↦ by
        have hn' : (⟨(n.1 - 1) + 1, by omega⟩ : Fin N) = n := Fin.ext (Nat.sub_add_cancel h0)
        rw [hn', hx_diag, sub_zero]
    have hsub0y : ∀ h0 : 0 < n.1,
        Cf.steadyCovariance T_L T_R (.inl (.inr (⟨n.1 - 1, by omega⟩ : Fin N))) (.inr (.inr n)) =
        Cf.steadyCovariance T_L T_R
            (.inl (.inr (⟨n.1 - 1, by omega⟩ : Fin N)))
            (.inr (.inr (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) -
          Cf.steadyCovariance T_L T_R
            (.inl (.inr (⟨(n.1 - 1) + 1, by omega⟩ : Fin N)))
            (.inr (.inr (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) :=
      fun h0 ↦ by
        have hn' : (⟨(n.1 - 1) + 1, by omega⟩ : Fin N) = n := Fin.ext (Nat.sub_add_cancel h0)
        rw [hn', hy_diag, sub_zero]
    change _ = m⁻¹ * ((if h0 : 0 < n.1 then _ else 0) - (if h1 : n.1 + 1 < N then _ else 0))
    by_cases h1' : n.1 + 1 < N <;> by_cases h0' : 0 < n.1
    · simp only [h1', h0', ↓reduceDIte]
      rw [hsub1 h1', hsub2 h1', hsub0x h0', hsub0y h0']; ring
    · simp only [h1', h0', ↓reduceDIte]
      rw [hsub1 h1', hsub2 h1']; ring
    · simp only [h1', h0', ↓reduceDIte]
      rw [hsub0x h0', hsub0y h0']; ring
    · simp only [h1', h0', ↓reduceDIte]; ring
  · let Cfr : MagneticChain := ⟨N, m, k, e, γ, B, .free⟩
    have h1 : (∑ q : Fin (N - 1) ⊕ Fin (N - 1),
        Cfr.driftMatrix (.inr (.inl n)) (.inl q) *
          Cfr.steadyCovariance T_L T_R (.inl q) (.inr (.inl n))) =
        -(m⁻¹ * k) * (((freeDiffMatrix N)ᵀ *ᵥ
          (fun p ↦ Cfr.steadyCovariance T_L T_R (.inl (.inl p)) (.inr (.inl n)))) n) := by
      rw [Fintype.sum_sum_type]
      have hz : (∑ p : Fin (N - 1),
          Cfr.driftMatrix (.inr (.inl n)) (.inl (.inr p)) *
            Cfr.steadyCovariance T_L T_R (.inl (.inr p)) (.inr (.inl n))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have hb : Cfr.driftMatrix (.inr (.inl n)) (.inl (.inr p)) =
              Cfr.driftMatrix.toBlocks₂₁ (.inl n) (.inr p) := rfl
          rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]; simp [Cfr]
      rw [hz, add_zero, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hb : Cfr.driftMatrix (.inr (.inl n)) (.inl (.inl p)) =
          Cfr.driftMatrix.toBlocks₂₁ (.inl n) (.inl p) := rfl
      rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]
      simp only [Cfr, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul]
      ring
    have h2 : (∑ q : Fin (N - 1) ⊕ Fin (N - 1),
        Cfr.driftMatrix (.inr (.inr n)) (.inl q) *
          Cfr.steadyCovariance T_L T_R (.inl q) (.inr (.inr n))) =
        -(m⁻¹ * k) * (((freeDiffMatrix N)ᵀ *ᵥ
          (fun p ↦ Cfr.steadyCovariance T_L T_R (.inl (.inr p)) (.inr (.inr n)))) n) := by
      rw [Fintype.sum_sum_type]
      have hz : (∑ p : Fin (N - 1),
          Cfr.driftMatrix (.inr (.inr n)) (.inl (.inl p)) *
            Cfr.steadyCovariance T_L T_R (.inl (.inl p)) (.inr (.inr n))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have hb : Cfr.driftMatrix (.inr (.inr n)) (.inl (.inl p)) =
              Cfr.driftMatrix.toBlocks₂₁ (.inr n) (.inl p) := rfl
          rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]; simp [Cfr]
      rw [hz, zero_add, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hb : Cfr.driftMatrix (.inr (.inr n)) (.inl (.inr p)) =
          Cfr.driftMatrix.toBlocks₂₁ (.inr n) (.inr p) := rfl
      rw [hb, MagneticChain.driftMatrix_toBlocks₂₁]
      simp only [Cfr, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
      ring
    rw [h1, h2, freeDiffMatrix_transpose_mulVec_apply, freeDiffMatrix_transpose_mulVec_apply]
    have hfree := free_steadyCovariance_pos_vel_eq (m := m) (k := k) (e := e) (γ := γ) (B := B)
      hN hm hk hγ hTL hTR
    have h1_eq : ∀ h1 : n.1 + 1 < N,
        Cfr.steadyCovariance T_L T_R (.inl (.inl (⟨n.1, by omega⟩ : Fin (N - 1)))) (.inr (.inl n)) =
        Cfr.steadyCovariance T_L T_R
          (.inl (.inl (⟨n.1, by omega⟩ : Fin (N - 1)))) (.inr (.inl ⟨n.1 + 1, h1⟩)) ∧
        Cfr.steadyCovariance T_L T_R (.inl (.inr (⟨n.1, by omega⟩ : Fin (N - 1)))) (.inr (.inr n)) =
        Cfr.steadyCovariance T_L T_R
          (.inl (.inr (⟨n.1, by omega⟩ : Fin (N - 1)))) (.inr (.inr ⟨n.1 + 1, h1⟩)) :=
      fun h1 ↦ hfree ⟨n.1, by omega⟩
    have h0_eq : ∀ h0 : 0 < n.1,
        Cfr.steadyCovariance T_L T_R
          (.inl (.inl (⟨n.1 - 1, by omega⟩ : Fin (N - 1)))) (.inr (.inl n)) =
        Cfr.steadyCovariance T_L T_R
          (.inl (.inl (⟨n.1 - 1, by omega⟩ : Fin (N - 1))))
          (.inr (.inl (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) ∧
        Cfr.steadyCovariance T_L T_R
          (.inl (.inr (⟨n.1 - 1, by omega⟩ : Fin (N - 1)))) (.inr (.inr n)) =
        Cfr.steadyCovariance T_L T_R
          (.inl (.inr (⟨n.1 - 1, by omega⟩ : Fin (N - 1))))
          (.inr (.inr (⟨(n.1 - 1) + 1, by omega⟩ : Fin N))) :=
      fun h0 ↦ by
        have hn' : (⟨(n.1 - 1) + 1, by omega⟩ : Fin N) = n := Fin.ext (Nat.sub_add_cancel h0)
        rw [hn']; exact ⟨rfl, rfl⟩
    simp only [MagneticChain.bondHeatCurrent_def]
    change _ = m⁻¹ * ((if h0 : 0 < n.1 then _ else 0) - (if h1 : n.1 + 1 < N then _ else 0))
    by_cases h1' : n.1 + 1 < N <;> by_cases h0' : 0 < n.1
    · simp only [h1', h0', ↓reduceDIte]
      rw [(h1_eq h1').1, (h1_eq h1').2, (h0_eq h0').1, (h0_eq h0').2]; ring
    · simp only [h1', h0', ↓reduceDIte]
      rw [(h1_eq h1').1, (h1_eq h1').2]; ring
    · simp only [h1', h0', ↓reduceDIte]
      rw [(h0_eq h0').1, (h0_eq h0').2]; ring
    · simp only [h1', h0', ↓reduceDIte]; ring

private lemma sitewise_energy_balance (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R)
    (n : Fin C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    (if n = i0 then C.steadyHeatCurrent T_L T_R else 0) +
        (if h0 : 0 < n.1 then C.bondHeatCurrent T_L T_R ⟨n.1 - 1, by omega⟩ else 0) =
      (if h1 : n.1 + 1 < C.N then C.bondHeatCurrent T_L T_R ⟨n.1, by omega⟩ else 0) +
        (if n = iN then C.steadyRightHeatFlux T_L T_R else 0) := by
  intro i0 iN
  set cov := C.steadyCovariance T_L T_R
  have hsym := C.isSymm_steadyCovariance T_L T_R
  have hlyap_x := congrFun (congrFun (C.steadyCovariance_lyapunov hN hm hk hγ T_L T_R)
    (.inr (.inl n))) (.inr (.inl n))
  have hlyap_y := congrFun (congrFun (C.steadyCovariance_lyapunov hN hm hk hγ T_L T_R)
    (.inr (.inr n))) (.inr (.inr n))
  simp only [Matrix.add_apply, Matrix.neg_apply] at hlyap_x hlyap_y
  rw [mul_transpose_diag_eq C.driftMatrix (C.steadyCovariance T_L T_R) hsym] at hlyap_x hlyap_y
  have hnoise_sum :
      (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ) (.inr (.inl n)) (.inr (.inl n)) +
        (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ) (.inr (.inr n)) (.inr (.inr n)) =
      (if n = i0 then 4 * C.γ * T_L / C.m ^ 2 else 0) +
        (if n = iN then 4 * C.γ * T_R / C.m ^ 2 else 0) := by
    have h22 := (C.noiseMatrix_mul_transpose_toBlocks hγ.le hTL hTR).2.2.2
    have hx : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ)
        (.inr (.inl n)) (.inr (.inl n)) =
        (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₂₂ (.inl n) (.inl n) := rfl
    have hy : (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ)
        (.inr (.inr n)) (.inr (.inr n)) =
        (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).toBlocks₂₂ (.inr n) (.inr n) := rfl
    rw [hx, hy, h22]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hN,
      dite_true, i0, iN, and_self]
    split_ifs <;> ring
  have hvel22_x :
      (∑ j : Fin C.N ⊕ Fin C.N, C.driftMatrix (.inr (.inl n)) (.inr j) *
          cov (.inr j) (.inr (.inl n))) =
        -C.m⁻¹ * ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) *
            cov (.inr (.inl n)) (.inr (.inl n)) +
          C.m⁻¹ * C.e * C.B n * cov (.inr (.inr n)) (.inr (.inl n)) := by
    rw [Fintype.sum_sum_type]
    have hs1 : (∑ j : Fin C.N, C.driftMatrix (.inr (.inl n)) (.inr (.inl j)) *
        cov (.inr (.inl j)) (.inr (.inl n))) =
        -C.m⁻¹ * ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) *
          cov (.inr (.inl n)) (.inr (.inl n)) := by
      refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have h0 : ¬(n = i0 ∧ j = i0) := fun ⟨h1, h2⟩ ↦ hjn (h2.trans h1.symm)
        have h1 : ¬(n = iN ∧ j = iN) := fun ⟨h1, h2⟩ ↦ hjn (h2.trans h1.symm)
        have hb : C.driftMatrix (.inr (.inl n)) (.inr (.inl j)) =
            C.driftMatrix.toBlocks₂₂ (.inl n) (.inl j) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [bathDampingMatrix_apply, hN, i0, iN, h0, h1]
      · have hb : C.driftMatrix (.inr (.inl n)) (.inr (.inl n)) =
            C.driftMatrix.toBlocks₂₂ (.inl n) (.inl n) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [bathDampingMatrix_apply, hN, i0, iN]; ring
    have hs2 : (∑ j : Fin C.N, C.driftMatrix (.inr (.inl n)) (.inr (.inr j)) *
        cov (.inr (.inr j)) (.inr (.inl n))) =
        C.m⁻¹ * C.e * C.B n * cov (.inr (.inr n)) (.inr (.inl n)) := by
      refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have hb : C.driftMatrix (.inr (.inl n)) (.inr (.inr j)) =
            C.driftMatrix.toBlocks₂₂ (.inl n) (.inr j) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [magneticCouplingMatrix_apply, hjn.symm]
      · have hb : C.driftMatrix (.inr (.inl n)) (.inr (.inr n)) =
            C.driftMatrix.toBlocks₂₂ (.inl n) (.inr n) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, magneticCouplingMatrix_apply,
          smul_eq_mul, ↓reduceIte]
        ring
    rw [hs1, hs2]
  have hvel22_y :
      (∑ j : Fin C.N ⊕ Fin C.N, C.driftMatrix (.inr (.inr n)) (.inr j) *
          cov (.inr j) (.inr (.inr n))) =
        -C.m⁻¹ * ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) *
            cov (.inr (.inr n)) (.inr (.inr n)) -
          C.m⁻¹ * C.e * C.B n * cov (.inr (.inl n)) (.inr (.inr n)) := by
    rw [Fintype.sum_sum_type]
    have hs1 : (∑ j : Fin C.N, C.driftMatrix (.inr (.inr n)) (.inr (.inl j)) *
        cov (.inr (.inl j)) (.inr (.inr n))) =
        -(C.m⁻¹ * C.e * C.B n * cov (.inr (.inl n)) (.inr (.inr n))) := by
      refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have hb : C.driftMatrix (.inr (.inr n)) (.inr (.inl j)) =
            C.driftMatrix.toBlocks₂₂ (.inr n) (.inl j) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [magneticCouplingMatrix_apply, hjn.symm]
      · have hb : C.driftMatrix (.inr (.inr n)) (.inr (.inl n)) =
            C.driftMatrix.toBlocks₂₂ (.inr n) (.inl n) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
          magneticCouplingMatrix_apply, smul_eq_mul, ↓reduceIte]
        ring
    have hs2 : (∑ j : Fin C.N, C.driftMatrix (.inr (.inr n)) (.inr (.inr j)) *
        cov (.inr (.inr j)) (.inr (.inr n))) =
        -C.m⁻¹ * ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) *
          cov (.inr (.inr n)) (.inr (.inr n)) := by
      refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
        (fun hm' ↦ False.elim (hm' (Finset.mem_univ _)))).trans ?_
      · have h0 : ¬(n = i0 ∧ j = i0) := fun ⟨h1, h2⟩ ↦ hjn (h2.trans h1.symm)
        have h1 : ¬(n = iN ∧ j = iN) := fun ⟨h1, h2⟩ ↦ hjn (h2.trans h1.symm)
        have hb : C.driftMatrix (.inr (.inr n)) (.inr (.inr j)) =
            C.driftMatrix.toBlocks₂₂ (.inr n) (.inr j) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [bathDampingMatrix_apply, hN, i0, iN, h0, h1]
      · have hb : C.driftMatrix (.inr (.inr n)) (.inr (.inr n)) =
            C.driftMatrix.toBlocks₂₂ (.inr n) (.inr n) := rfl
        rw [hb, C.driftMatrix_toBlocks₂₂]
        simp [bathDampingMatrix_apply, hN, i0, iN]; ring
    rw [hs1, hs2]; ring
  have hlorentz : cov (.inr (.inr n)) (.inr (.inl n)) = cov (.inr (.inl n)) (.inr (.inr n)) :=
    congrFun (congrFun hsym (.inr (.inl n))) (.inr (.inr n))
  have hspring := sitewise_spring_balance C hN hm hk hγ hTL hTR n
  have hsum_eq : 2 * ((C.driftMatrix * cov) (.inr (.inl n)) (.inr (.inl n)) +
      (C.driftMatrix * cov) (.inr (.inr n)) (.inr (.inr n))) =
      -((if n = i0 then 4 * C.γ * T_L / C.m ^ 2 else 0) +
        (if n = iN then 4 * C.γ * T_R / C.m ^ 2 else 0)) := by
    dsimp only [cov]
    linear_combination hlyap_x + hlyap_y + (-hnoise_sum)
  have hlhs : (C.driftMatrix * cov) (.inr (.inl n)) (.inr (.inl n)) +
      (C.driftMatrix * cov) (.inr (.inr n)) (.inr (.inr n)) =
      C.m⁻¹ * ((if h0 : 0 < n.1 then C.bondHeatCurrent T_L T_R ⟨n.1 - 1, by omega⟩ else 0) -
          (if h1 : n.1 + 1 < C.N then C.bondHeatCurrent T_L T_R ⟨n.1, by omega⟩ else 0)) -
        C.m⁻¹ * ((if n = i0 then C.γ else 0) + (if n = iN then C.γ else 0)) *
          C.siteMeanSqVel T_L T_R n := by
    have hx_mul : (C.driftMatrix * cov) (.inr (.inl n)) (.inr (.inl n)) =
        (∑ q : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
          C.driftMatrix (.inr (.inl n)) (.inl q) * cov (.inl q) (.inr (.inl n))) +
        (∑ j : Fin C.N ⊕ Fin C.N,
          C.driftMatrix (.inr (.inl n)) (.inr j) * cov (.inr j) (.inr (.inl n))) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hy_mul : (C.driftMatrix * cov) (.inr (.inr n)) (.inr (.inr n)) =
        (∑ q : ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N,
          C.driftMatrix (.inr (.inr n)) (.inl q) * cov (.inl q) (.inr (.inr n))) +
        (∑ j : Fin C.N ⊕ Fin C.N,
          C.driftMatrix (.inr (.inr n)) (.inr j) * cov (.inr j) (.inr (.inr n))) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hx_mul, hy_mul]
    have hx_split := hvel22_x
    have hy_split := hvel22_y
    have hsp := hspring
    have hlor := hlorentz
    dsimp only [cov] at hx_split hy_split hsp hlor ⊢
    rw [MagneticChain.siteMeanSqVel_def]
    linear_combination hsp + hx_split + hy_split + (C.m⁻¹ * C.e * C.B n) * hlor
  rw [hlhs] at hsum_eq
  have hscaled := congrArg (· * (C.m / 2)) hsum_eq
  simp only [MagneticChain.steadyHeatCurrent_of_pos C hN,
    MagneticChain.steadyRightHeatFlux_of_pos C hN]
  have hmne : C.m ≠ 0 := hm.ne'
  by_cases h0 : n = i0 <;> by_cases hN' : n = iN
  · simp only [eq_true h0, eq_true hN', ↓reduceIte] at hscaled ⊢
    change (2 * C.γ * T_L / C.m - C.γ * C.siteMeanSqVel T_L T_R i0) + _ =
      _ + (C.γ * C.siteMeanSqVel T_L T_R iN - 2 * C.γ * T_R / C.m)
    rw [← h0, ← hN']; field_simp at hscaled ⊢; linarith
  · simp only [eq_true h0, eq_false hN', ↓reduceIte] at hscaled ⊢
    change (2 * C.γ * T_L / C.m - C.γ * C.siteMeanSqVel T_L T_R i0) + _ = _
    rw [← h0]; field_simp at hscaled ⊢; linarith
  · simp only [eq_false h0, eq_true hN', ↓reduceIte] at hscaled ⊢
    change _ = _ + (C.γ * C.siteMeanSqVel T_L T_R iN - 2 * C.γ * T_R / C.m)
    rw [← hN']; field_simp at hscaled ⊢; linarith
  · simp only [eq_false h0, eq_false hN', ↓reduceIte] at hscaled ⊢
    field_simp at hscaled; linarith

/-- Exact spatial conservation of NESS bond heat current: for `2 ≤ C.N`, every bond current
`C.bondHeatCurrent T_L T_R p` equals the left-reservoir steady heat current
`C.steadyHeatCurrent T_L T_R`. -/
theorem MagneticChain.bondHeatCurrent_eq_steadyHeatCurrent (C : MagneticChain) (hN : 2 ≤ C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) (p : Fin (C.N - 1)) :
    C.bondHeatCurrent T_L T_R p = C.steadyHeatCurrent T_L T_R := by
  have hNpos : 0 < C.N := by omega
  have hind : ∀ j : ℕ, (hj : j + 1 < C.N) →
      C.bondHeatCurrent T_L T_R ⟨j, by omega⟩ = C.steadyHeatCurrent T_L T_R := by
    intro j; induction j with
    | zero =>
      intro hj
      have hbal := sitewise_energy_balance C hNpos hm hk hγ hTL hTR ⟨0, hNpos⟩
      have hne : (⟨0, hNpos⟩ : Fin C.N) ≠ ⟨C.N - 1, Nat.sub_lt hNpos zero_lt_one⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [eq_false hne, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, hj, add_zero] at hbal
      exact hbal.symm
    | succ j ih =>
      intro hj
      have hbal := sitewise_energy_balance C hNpos hm hk hγ hTL hTR ⟨j + 1, by omega⟩
      have hne0 : (⟨j + 1, by omega⟩ : Fin C.N) ≠ ⟨0, hNpos⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hneN : (⟨j + 1, by omega⟩ : Fin C.N) ≠ ⟨C.N - 1, Nat.sub_lt hNpos zero_lt_one⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne0, hneN, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        hj, zero_add, add_zero] at hbal
      rw [← hbal, ih (by omega)]
  exact hind p.1 (by have := p.2; omega)

/-- Exact global energy conservation in NESS: the steady heat current leaving the left reservoir
equals the steady heat flux entering the right reservoir (for all `0 < C.N`, including `N = 1`).
-/
theorem MagneticChain.steadyHeatCurrent_eq_steadyRightHeatFlux (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) :
    C.steadyHeatCurrent T_L T_R = C.steadyRightHeatFlux T_L T_R := by
  by_cases h1 : C.N = 1
  · have hbal := sitewise_energy_balance C hN hm hk hγ hTL hTR ⟨0, hN⟩
    have hiN : (⟨0, hN⟩ : Fin C.N) = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
      ext; simp [h1]
    have hnot : ¬ (0 + 1 < C.N) := by omega
    simp only [eq_true hiN, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, eq_false hnot, add_zero,
      zero_add] at hbal
    exact hbal
  · have hN2 : 2 ≤ C.N := by omega
    have hbal := sitewise_energy_balance C hN hm hk hγ hTL hTR
      ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hne0 : (⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin C.N) ≠ ⟨0, hN⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpos : 0 < C.N - 1 := by omega
    have hnot : ¬ (C.N - 1 + 1 < C.N) := by omega
    simp only [hne0, ↓reduceIte, hpos, ↓reduceDIte, hnot, zero_add] at hbal
    rw [← hbal]
    have hp := C.bondHeatCurrent_eq_steadyHeatCurrent hN2 hm hk hγ hTL hTR
      ⟨C.N - 1 - 1, by omega⟩
    exact hp.symm

/-! ### 4. Continuity of `steadyCovariance` and `steadyHeatCurrent` in `B` -/

private def matrixEntryEquiv (ι : Type*) : Matrix ι ι ℝ ≃ₗ[ℝ] (ι × ι → ℝ) where
  toFun M p := M p.1 p.2
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_driftMatrix_uniform (N : ℕ) (m k e γ : ℝ) (bc : ChainBoundary) :
    Continuous (X := ℝ) (Y := Matrix (ChainStateIdx bc N) (ChainStateIdx bc N) ℝ)
      (fun B ↦ (MagneticChain.uniform N m k e γ B bc).driftMatrix) := by
  refine continuous_matrix (m := ChainStateIdx bc N) (n := ChainStateIdx bc N) (R := ℝ)
    fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · have h : ∀ B : ℝ, (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inl i) (.inl j) = 0 :=
      fun B ↦ by
        have hB := (MagneticChain.uniform N m k e γ B bc).driftMatrix_toBlocks₁₁
        exact congrFun (congrFun hB i) j
    exact (continuous_congr h).mpr continuous_const
  · have h : ∀ B : ℝ, (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inl i) (.inr j) =
        (MagneticChain.uniform N m k e γ 0 bc).driftMatrix (.inl i) (.inr j) := fun B ↦ by
      have hB := (MagneticChain.uniform N m k e γ B bc).driftMatrix_toBlocks₁₂
      have h0 := (MagneticChain.uniform N m k e γ 0 bc).driftMatrix_toBlocks₁₂
      simp only [MagneticChain.uniform_N, MagneticChain.uniform_bc] at hB h0
      exact congrFun (congrFun (hB.trans h0.symm) i) j
    exact (continuous_congr h).mpr continuous_const
  · have h : ∀ B : ℝ, (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inr i) (.inl j) =
        (MagneticChain.uniform N m k e γ 0 bc).driftMatrix (.inr i) (.inl j) := fun B ↦ by
      have hB := (MagneticChain.uniform N m k e γ B bc).driftMatrix_toBlocks₂₁
      have h0 := (MagneticChain.uniform N m k e γ 0 bc).driftMatrix_toBlocks₂₁
      simp only [MagneticChain.uniform_N, MagneticChain.uniform_m, MagneticChain.uniform_k,
        MagneticChain.uniform_bc] at hB h0
      exact congrFun (congrFun (hB.trans h0.symm) i) j
    exact (continuous_congr h).mpr continuous_const
  · rcases i with r | r <;> rcases j with c | c
    · have h : ∀ B : ℝ,
          (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inr (.inl r)) (.inr (.inl c)) =
          (MagneticChain.uniform N m k e γ 0 bc).driftMatrix (.inr (.inl r)) (.inr (.inl c)) :=
        fun B ↦ by
          have hB := (MagneticChain.uniform N m k e γ B bc).driftMatrix_toBlocks₂₂
          have h0 := (MagneticChain.uniform N m k e γ 0 bc).driftMatrix_toBlocks₂₂
          simp only [MagneticChain.uniform_N, MagneticChain.uniform_m,
            MagneticChain.uniform_γ] at hB h0
          have hBe := congrFun (congrFun hB (.inl r)) (.inl c)
          have h0e := congrFun (congrFun h0 (.inl r)) (.inl c)
          exact hBe.trans h0e.symm
      exact (continuous_congr h).mpr continuous_const
    · have h : ∀ B : ℝ,
          (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inr (.inl r)) (.inr (.inr c)) =
          m⁻¹ * (if r = c then e * B else 0) := fun B ↦ by
        let C := MagneticChain.uniform N m k e γ B bc
        have hB := C.driftMatrix_toBlocks₂₂
        have hM := congrFun (congrFun hB (.inl r)) (.inr c)
        simp only [Matrix.smul_apply, smul_eq_mul, MagneticChain.uniform_m, C] at hM
        have hmc :
            Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
              (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ) (.inl r) (.inr c) =
            if r = c then e * B else 0 := by
          let r' : Fin C.N := ⟨r.1, r.2⟩
          let c' : Fin C.N := ⟨c.1, c.2⟩
          have h1 : Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
              (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ) (.inl r') (.inr c') =
              magneticCouplingMatrix C r' c' := rfl
          have h2 : magneticCouplingMatrix C r' c' = if r = c then e * B else 0 := by
            rw [magneticCouplingMatrix_apply]
            simp [C, r', c', Fin.ext_iff]
          exact h1.trans h2
        exact hM.trans (congrArg (m⁻¹ * ·) hmc)
      refine (continuous_congr h).mpr ?_
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte]; exact continuous_const.mul (continuous_const.mul continuous_id)
      · simp only [hrc, ↓reduceIte, mul_zero]; exact continuous_const
    · have h : ∀ B : ℝ,
          (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inr (.inr r)) (.inr (.inl c)) =
          m⁻¹ * -(if r = c then e * B else 0) := fun B ↦ by
        let C := MagneticChain.uniform N m k e γ B bc
        have hB := C.driftMatrix_toBlocks₂₂
        have hM := congrFun (congrFun hB (.inr r)) (.inl c)
        simp only [Matrix.smul_apply, smul_eq_mul, MagneticChain.uniform_m, C] at hM
        have hmc :
            Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
              (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ) (.inr r) (.inl c) =
            -(if r = c then e * B else 0) := by
          let r' : Fin C.N := ⟨r.1, r.2⟩
          let c' : Fin C.N := ⟨c.1, c.2⟩
          have h1 : Matrix.fromBlocks (-bathDampingMatrix C.N C.γ) (magneticCouplingMatrix C)
              (-magneticCouplingMatrix C) (-bathDampingMatrix C.N C.γ) (.inr r') (.inl c') =
              -magneticCouplingMatrix C r' c' := rfl
          have h2 : -magneticCouplingMatrix C r' c' = -(if r = c then e * B else 0) := by
            rw [magneticCouplingMatrix_apply]
            simp [C, r', c', Fin.ext_iff]
          exact h1.trans h2
        exact hM.trans (congrArg (m⁻¹ * ·) hmc)
      refine (continuous_congr h).mpr ?_
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte]
        exact continuous_const.mul ((continuous_const.mul continuous_id).neg)
      · simp only [hrc, ↓reduceIte, neg_zero, mul_zero]; exact continuous_const
    · have h : ∀ B : ℝ,
          (MagneticChain.uniform N m k e γ B bc).driftMatrix (.inr (.inr r)) (.inr (.inr c)) =
          (MagneticChain.uniform N m k e γ 0 bc).driftMatrix (.inr (.inr r)) (.inr (.inr c)) :=
        fun B ↦ by
          have hB := (MagneticChain.uniform N m k e γ B bc).driftMatrix_toBlocks₂₂
          have h0 := (MagneticChain.uniform N m k e γ 0 bc).driftMatrix_toBlocks₂₂
          simp only [MagneticChain.uniform_N, MagneticChain.uniform_m,
            MagneticChain.uniform_γ] at hB h0
          have hBe := congrFun (congrFun hB (.inr r)) (.inr c)
          have h0e := congrFun (congrFun h0 (.inr r)) (.inr c)
          exact hBe.trans h0e.symm
      exact (continuous_congr h).mpr continuous_const

/-- Continuity of the unique NESS covariance matrix `steadyCovariance` with respect to the
uniform perpendicular magnetic field `B : ℝ`. -/
theorem continuous_steadyCovariance_uniform (N : ℕ) {m k e γ : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Continuous (X := ℝ) (Y := Matrix (ChainStateIdx bc N) (ChainStateIdx bc N) ℝ)
      (fun B ↦ (MagneticChain.uniform N m k e γ B bc).steadyCovariance T_L T_R) := by
  let ι := ChainStateIdx bc N
  let A : ℝ → Matrix ι ι ℝ := fun B ↦ (MagneticChain.uniform N m k e γ B bc).driftMatrix
  let S : ℝ → Matrix ι ι ℝ :=
    fun B ↦ (MagneticChain.uniform N m k e γ B bc).steadyCovariance T_L T_R
  let G : ℝ → Matrix ι ChainBathIdx ℝ :=
    fun B ↦ (MagneticChain.uniform N m k e γ B bc).noiseMatrix T_L T_R
  let β : Module.Basis (ι × ι) ℝ (Matrix ι ι ℝ) := Module.Basis.ofEquivFun (matrixEntryEquiv ι)
  let L : ℝ → (Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) := fun B ↦
    { toFun := fun X ↦ A B * X + X * (A B)ᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  let M : ℝ → Matrix (ι × ι) (ι × ι) ℝ := fun B ↦ LinearMap.toMatrix β β (L B)
  have hDrift : Continuous A := continuous_driftMatrix_uniform N m k e γ bc
  have hM : Continuous M := by
    refine continuous_matrix fun p q ↦ ?_
    have hrepr : ∀ B : ℝ, M B p q = (A B * (β q) + (β q) * (A B)ᵀ) p.1 p.2 := fun B ↦ by
      simp only [M, LinearMap.toMatrix_apply, β, Module.Basis.ofEquivFun_repr_apply,
        matrixEntryEquiv]
      rfl
    simp_rw [hrepr]
    have hL : Continuous fun B : ℝ ↦ A B * (β q) + (β q) * (A B)ᵀ :=
      (hDrift.matrix_mul continuous_const).add
        (continuous_const.matrix_mul hDrift.matrix_transpose)
    exact hL.matrix_elem p.1 p.2
  have hUnit : ∀ B : ℝ, IsUnit (M B) := fun B ↦ by
    have hHur := (MagneticChain.uniform N m k e γ B bc).isHurwitzStable_driftMatrix hN hm hk hγ
    have hker : LinearMap.ker (L B) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro X hX
      exact hHur.eq_zero_of_mul_add_mul_transpose_eq_zero hX
    have hLunit : IsUnit (L B) := (LinearMap.isUnit_iff_ker_eq_bot (L B)).mpr hker
    have hAlg : M B = LinearMap.toMatrixAlgEquiv β (L B) := by
      ext p q; simp [M, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply]
    rw [hAlg]
    exact hLunit.map (LinearMap.toMatrixAlgEquiv β).toMonoidHom
  have hDetUnit : ∀ B : ℝ, IsUnit (M B).det := fun B ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (hUnit B)
  have hDetNe : ∀ B : ℝ, (M B).det ≠ 0 := fun B ↦ (hDetUnit B).ne_zero
  have hMinv : Continuous (fun B : ℝ ↦ (M B)⁻¹) := by
    have heq : (fun B : ℝ ↦ (M B)⁻¹) = fun B : ℝ ↦ ((M B).det)⁻¹ • (M B).adjugate := by
      ext B; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact ((Continuous.matrix_det hM).inv₀ hDetNe).smul (Continuous.matrix_adjugate hM)
  let Q : Matrix ι ι ℝ := -(G 0 * (G 0)ᵀ)
  have hG : ∀ B : ℝ, G B = G 0 := fun B ↦ by
    ext r c
    have hB := (MagneticChain.uniform N m k e γ B bc).noiseMatrix_apply T_L T_R r c
    have h0 := (MagneticChain.uniform N m k e γ 0 bc).noiseMatrix_apply T_L T_R r c
    change G B r c = _ at hB
    change G 0 r c = _ at h0
    erw [hB, h0]
    simp only [MagneticChain.uniform_N, MagneticChain.uniform_γ, MagneticChain.uniform_m, hN]
    cases r with
    | inl q => rcases c with c | c <;> rfl
    | inr v => rcases v with v | v <;> rcases c with c | c <;> fin_cases c <;> dsimp only <;> rfl
  have hsol : ∀ B : ℝ, matrixEntryEquiv ι (S B) = (M B)⁻¹ *ᵥ matrixEntryEquiv ι Q := fun B ↦ by
    have hlyap : A B * S B + S B * (A B)ᵀ = -(G B * (G B)ᵀ) :=
      (MagneticChain.uniform N m k e γ B bc).steadyCovariance_lyapunov hN hm hk hγ T_L T_R
    have hLSB : L B (S B) = Q := by
      change A B * S B + S B * (A B)ᵀ = -(G 0 * (G 0)ᵀ)
      rw [hlyap, hG B]
    have hmul := LinearMap.toMatrix_mulVec_repr β β (L B) (S B)
    rw [hLSB] at hmul
    change M B *ᵥ matrixEntryEquiv ι (S B) = matrixEntryEquiv ι Q at hmul
    have := congrArg ((M B)⁻¹ *ᵥ ·) hmul
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hDetUnit B), Matrix.one_mulVec] using
      this
  change Continuous S
  refine continuous_matrix (m := ι) (n := ι) (R := ℝ) fun i j ↦ ?_
  have hentry : (fun B : ℝ ↦ S B i j) =
      fun B : ℝ ↦ ((M B)⁻¹ *ᵥ matrixEntryEquiv ι Q) (i, j) := by
    ext B; exact congrFun (hsol B) (i, j)
  rw [hentry]
  exact (continuous_apply (i, j)).comp (hMinv.matrix_mulVec continuous_const)

/-- Continuity of the steady-state heat current `steadyHeatCurrent` with respect to the uniform
perpendicular magnetic field `B : ℝ`. -/
theorem continuous_steadyHeatCurrent_uniform (N : ℕ) {m k e γ : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hk : 0 < k) (hγ : 0 < γ) (bc : ChainBoundary) (T_L T_R : ℝ) :
    Continuous
      (fun B : ℝ ↦ (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent T_L T_R) := by
  have hcov : Continuous (X := ℝ) (Y := Matrix (ChainStateIdx bc N) (ChainStateIdx bc N) ℝ)
      (fun B ↦ (MagneticChain.uniform N m k e γ B bc).steadyCovariance T_L T_R) :=
    continuous_steadyCovariance_uniform (e := e) N hN hm hk hγ bc T_L T_R
  have hvel : Continuous (fun B : ℝ ↦
      (MagneticChain.uniform N m k e γ B bc).siteMeanSqVel T_L T_R ⟨0, hN⟩) := by
    simp only [MagneticChain.siteMeanSqVel_def]
    have hx := Continuous.matrix_elem (m := ChainStateIdx bc N) (n := ChainStateIdx bc N) hcov
      (.inr (.inl ⟨0, hN⟩)) (.inr (.inl ⟨0, hN⟩))
    have hy := Continuous.matrix_elem (m := ChainStateIdx bc N) (n := ChainStateIdx bc N) hcov
      (.inr (.inr ⟨0, hN⟩)) (.inr (.inr ⟨0, hN⟩))
    exact hx.add hy
  have hcur : (fun B : ℝ ↦ (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent T_L T_R) =
      fun B : ℝ ↦ 2 * γ * T_L / m -
        γ * (MagneticChain.uniform N m k e γ B bc).siteMeanSqVel T_L T_R ⟨0, hN⟩ := by
    ext B
    exact (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent_of_pos hN T_L T_R
  rw [hcur]
  exact continuous_const.sub (continuous_const.mul hvel)

end Papers.arxiv_2106_12069
