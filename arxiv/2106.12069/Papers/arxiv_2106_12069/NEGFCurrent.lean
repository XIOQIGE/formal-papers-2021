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

public import Papers.arxiv_2106_12069.HeatFlux
public import Papers.arxiv_2106_12069.TransferMatrix
public import PaperLib.Analysis.Matrix.HurwitzResolvent

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Frequency-Domain NEGF Heat Current and Hurwitz Resolvent Bridge

This module establishes the Fourier-space nonequilibrium Green's function (NEGF) derivation of
the Landauer heat current for the charged harmonic chain in a perpendicular magnetic field,
bridging the time-domain Hurwitz Lyapunov covariance to the frequency-domain Green's matrices
under standard Lean axioms:

1. **Fourier-space linear system and Schur complement**:
   `tildeGInv_mulVec_iff`, `tildeG_eq_fromBlocks`, `tildeG_mulVec_eq`, `greenOnePlus_inv_eq`,
   `greenTwoPlus_eq_mul_greenPi_inv`, and zero-field decoupling (`B = 0`).
2. **Symmetries and Keldysh difference identity**:
   complex transpose symmetry `greenOnePlus_transpose` and `greenTwoPlus_transpose`,
   frequency-reversal conjugation `greenOnePlus_neg_eq_greenOneMinus` and
   `greenTwoPlus_neg_eq_greenTwoMinus`, and the Keldysh identity `greenOnePlus_sub_greenOneMinus`
   (together with `greenOnePlus_inv_sub_greenOneMinus_inv`).
3. **Hurwitz resolvent bridge and Plancherel spectral formulas**:
   `hurwitzResolvent_driftMatrix_toBlocks` for both fixed and free boundaries, integrability
   `integrable_green_sq_left` / `integrable_transmissionCoeff_general` for arbitrary chains, and
   `siteMeanSqVel_eq_integral_green`.
4. **Landauer–NEGF heat current**:
   `neg_gamma_siteMeanSqVel_zero_eq`, `leftBathPower_eq_integral_diffG` (including the symmetric
   Cauchy principal-value integral `tendsto_integral_leftBathPower_eq`),
   `steadyHeatCurrent_eq_integral_transmissionCoeff`, `steadyHeatCurrent_eq_integral_charDenom`,
   and zero-field decoupling of the current.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:model}` (Section 2.2, `\eqref{qlex}`–`\eqref{eq:TNfinal}`): Fourier-space linear
  equations, Schur complement, Keldysh difference identity, Landauer transmission current, and
  zero-field decoupling.
- `\label{sec:green_prm}` (`\eqref{eq:exprCurrent}`): characteristic-denominator current integral.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Papers.arxiv_2106_12069

namespace Papers.arxiv_2106_12069

/-! ### 1. Fourier-Space Linear System, Block Structure, and Schur Complement -/

private lemma stiffnessMatrix_map_mulVec_apply (bc : ChainBoundary) (N : ℕ) (k : ℝ)
    (u : Fin N → ℂ) (n : Fin N) :
    ((stiffnessMatrix bc N k).map Complex.ofReal *ᵥ u) n =
      (boundaryCoeff bc N n * k : ℂ) * u n -
        (if h1 : n.1 + 1 < N then (k : ℂ) * u ⟨n.1 + 1, h1⟩ else 0) -
        (if h0 : 0 < n.1 then (k : ℂ) * u ⟨n.1 - 1, by omega⟩ else 0) := by
  have hsum : ((stiffnessMatrix bc N k).map Complex.ofReal *ᵥ u) n =
      (∑ j : Fin N, if j = n then (boundaryCoeff bc N n * k : ℂ) * u n else 0) +
        (∑ j : Fin N, if j.1 = n.1 + 1 then (-k : ℂ) * u j else 0) +
        (∑ j : Fin N, if j.1 + 1 = n.1 then (-k : ℂ) * u j else 0) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, stiffnessMatrix_apply]
    by_cases hnj : n = j
    · subst hnj; simp
    · have hjn : j ≠ n := fun h ↦ hnj h.symm
      by_cases h1 : n.1 + 1 = j.1
      · simp [hnj, hjn, h1, show j.1 + 1 ≠ n.1 by omega]
      · by_cases h2 : j.1 + 1 = n.1
        · simp [hnj, hjn, h1, h2, show j.1 ≠ n.1 + 1 by omega]
        · simp [hnj, hjn, h1, h2, show j.1 ≠ n.1 + 1 from fun h ↦ h1 h.symm]
  have hs0 : (∑ j : Fin N, if j = n then (boundaryCoeff bc N n * k : ℂ) * u n else 0) =
      (boundaryCoeff bc N n * k : ℂ) * u n := by simp
  have hs1 : (∑ j : Fin N, if j.1 = n.1 + 1 then (-k : ℂ) * u j else 0) =
      if h1 : n.1 + 1 < N then (-k : ℂ) * u ⟨n.1 + 1, h1⟩ else 0 := by
    by_cases h1 : n.1 + 1 < N
    · simp only [h1, dite_true]
      exact (Finset.sum_eq_single ⟨n.1 + 1, h1⟩ (fun j _ hj ↦ by
        simp [show j.1 ≠ n.1 + 1 from fun h ↦ hj (Fin.ext h)])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp)
    · simp only [h1, dite_false]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ n.1 + 1 from fun h ↦ h1 (h ▸ j.2)]
  have hs2 : (∑ j : Fin N, if j.1 + 1 = n.1 then (-k : ℂ) * u j else 0) =
      if h0 : 0 < n.1 then (-k : ℂ) * u ⟨n.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < n.1
    · simp only [h0, dite_true]
      exact (Finset.sum_eq_single (⟨n.1 - 1, by omega⟩ : Fin N) (fun j _ hj ↦ by
        simp [show j.1 + 1 ≠ n.1 from fun h ↦ hj (Fin.ext (show j.1 = n.1 - 1 by omega))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [Nat.sub_add_cancel h0])
    · simp only [h0, dite_false]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ n.1 from fun h ↦ h0 (by omega)]
  rw [hsum, hs0, hs1, hs2]; split_ifs <;> ring

private lemma bathDampingMatrix_map_mulVec_apply {N : ℕ} (γ : ℝ) (u : Fin N → ℂ) (n : Fin N) :
    ((bathDampingMatrix N γ).map Complex.ofReal *ᵥ u) n =
      ((if n.1 = 0 then (γ : ℂ) else 0) + (if n.1 + 1 = N then (γ : ℂ) else 0)) * u n := by
  have hN : 0 < N := n.pos
  let i0 : Fin N := ⟨0, hN⟩
  let iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single n (fun j _ hjn ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans ?_
  · have hnj : n ≠ j := hjn.symm
    have h0' : ¬(n = i0 ∧ j = i0) := fun ⟨ha, hb⟩ ↦ hnj (ha.trans hb.symm)
    have h1' : ¬(n = iN ∧ j = iN) := fun ⟨ha, hb⟩ ↦ hnj (ha.trans hb.symm)
    simp [Matrix.map_apply, bathDampingMatrix_apply, hN, i0, iN, h0', h1']
  · simp only [Matrix.map_apply, bathDampingMatrix_apply, hN, dite_true, and_self,
      Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero, Fin.ext_iff]
    simp only [show (n.1 = N - 1) ↔ n.1 + 1 = N by omega]

private lemma greenPi_mulVec_apply (C : MagneticChain) (ω : ℝ) (u : Fin C.N → ℂ) (n : Fin C.N) :
    (C.greenPi ω *ᵥ u) n =
      (-C.m * ω ^ 2 + boundaryCoeff C.bc C.N n * C.k +
          (if n.1 = 0 then Complex.I * C.γ * ω else 0) +
          (if n.1 + 1 = C.N then Complex.I * C.γ * ω else 0)) * u n -
        (if h1 : n.1 + 1 < C.N then (C.k : ℂ) * u ⟨n.1 + 1, h1⟩ else 0) -
        (if h0 : 0 < n.1 then (C.k : ℂ) * u ⟨n.1 - 1, by omega⟩ else 0) := by
  rw [C.greenPi_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stiffnessMatrix_map_mulVec_apply,
    bathDampingMatrix_map_mulVec_apply]
  split_ifs <;> ring

private lemma greenK_mulVec_apply (C : MagneticChain) (ω : ℝ) (u : Fin C.N → ℂ) (n : Fin C.N) :
    (C.greenK ω *ᵥ u) n = -Complex.I * ω * C.e * C.B n * u n := by
  rw [C.greenK_def, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [magneticCouplingMatrix_apply, hj.symm])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  simp only [Matrix.map_apply, magneticCouplingMatrix_apply, ↓reduceIte, Complex.ofReal_mul]
  ring

/-- Equivalence between the block matrix system `\tilde{\mathcal{G}}^{-1}(ω) *ᵥ (tx, ty) = (fx, fy)`
and the site-by-site Fourier-space Langevin equations `\eqref{qlex}`–`\eqref{qley}`. -/
theorem tildeGInv_mulVec_iff (C : MagneticChain) (ω : ℝ) (tx ty fx fy : Fin C.N → ℂ) :
    C.tildeGInv ω *ᵥ Sum.elim tx ty = Sum.elim fx fy ↔
      ∀ n : Fin C.N,
        ((-C.m * ω ^ 2 + boundaryCoeff C.bc C.N n * C.k +
            (if n.1 = 0 then Complex.I * C.γ * ω else 0) +
            (if n.1 + 1 = C.N then Complex.I * C.γ * ω else 0)) * tx n -
          Complex.I * ω * C.e * C.B n * ty n -
          (if h1 : n.1 + 1 < C.N then (C.k : ℂ) * tx ⟨n.1 + 1, h1⟩ else 0) -
          (if h0 : 0 < n.1 then (C.k : ℂ) * tx ⟨n.1 - 1, by omega⟩ else 0) = fx n) ∧
        ((-C.m * ω ^ 2 + boundaryCoeff C.bc C.N n * C.k +
            (if n.1 = 0 then Complex.I * C.γ * ω else 0) +
            (if n.1 + 1 = C.N then Complex.I * C.γ * ω else 0)) * ty n +
          Complex.I * ω * C.e * C.B n * tx n -
          (if h1 : n.1 + 1 < C.N then (C.k : ℂ) * ty ⟨n.1 + 1, h1⟩ else 0) -
          (if h0 : 0 < n.1 then (C.k : ℂ) * ty ⟨n.1 - 1, by omega⟩ else 0) = fy n) := by
  have hmul : C.tildeGInv ω *ᵥ Sum.elim tx ty =
      Sum.elim (C.greenPi ω *ᵥ tx + C.greenK ω *ᵥ ty)
        (-(C.greenK ω *ᵥ tx) + C.greenPi ω *ᵥ ty) := by
    rw [C.tildeGInv_def, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec]
  rw [hmul, funext_iff]
  constructor
  · intro h n
    have hL := h (.inl n)
    have hR := h (.inr n)
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
      greenPi_mulVec_apply, greenK_mulVec_apply] at hL hR
    exact ⟨by linear_combination hL, by linear_combination hR⟩
  · intro h x
    rcases x with n | n
    · simp only [Sum.elim_inl, Pi.add_apply, greenPi_mulVec_apply, greenK_mulVec_apply]
      linear_combination (h n).1
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, greenPi_mulVec_apply,
        greenK_mulVec_apply]
      linear_combination (h n).2

/-- Bottom-left block identity `(C.tildeG ω).toBlocks₂₁ = -C.greenTwoPlus ω`. -/
@[simp, grind =]
theorem MagneticChain.tildeG_toBlocks₂₁ (C : MagneticChain) (ω : ℝ) :
    (C.tildeG ω).toBlocks₂₁ = -C.greenTwoPlus ω := by
  ext n l
  have h := congrFun (congrFun (greenBlock_eq C ω n l) 1) 0
  rw [MagneticChain.greenBlock_apply, MagneticChain.blockGreenMatrix_eq_reindex] at h
  simpa [Matrix.toBlocks₂₁, MagneticChain.greenTwoPlus_apply] using h

/-- Bottom-right block identity `(C.tildeG ω).toBlocks₂₂ = C.greenOnePlus ω`. -/
@[simp, grind =]
theorem MagneticChain.tildeG_toBlocks₂₂ (C : MagneticChain) (ω : ℝ) :
    (C.tildeG ω).toBlocks₂₂ = C.greenOnePlus ω := by
  ext n l
  have h := congrFun (congrFun (greenBlock_eq C ω n l) 1) 1
  rw [MagneticChain.greenBlock_apply, MagneticChain.blockGreenMatrix_eq_reindex] at h
  simpa [Matrix.toBlocks₂₂, MagneticChain.greenOnePlus_apply] using h

/-- Block decomposition `\tilde{\mathcal{G}}(ω) = [[G_1^+, G_2^+], [-G_2^+, G_1^+]]`. -/
theorem MagneticChain.tildeG_eq_fromBlocks (C : MagneticChain) (ω : ℝ) :
    C.tildeG ω =
      Matrix.fromBlocks (C.greenOnePlus ω) (C.greenTwoPlus ω)
        (-C.greenTwoPlus ω) (C.greenOnePlus ω) := by
  rw [← Matrix.fromBlocks_toBlocks (C.tildeG ω), C.tildeG_toBlocks₂₁, C.tildeG_toBlocks₂₂]
  rfl

/-- Block-vector action of `C.tildeG ω` on `Sum.elim fx fy`. -/
theorem tildeG_mulVec_sum_elim (C : MagneticChain) (ω : ℝ) (fx fy : Fin C.N → ℂ) :
    C.tildeG ω *ᵥ Sum.elim fx fy =
      Sum.elim (C.greenOnePlus ω *ᵥ fx + C.greenTwoPlus ω *ᵥ fy)
        (-(C.greenTwoPlus ω *ᵥ fx) + C.greenOnePlus ω *ᵥ fy) := by
  rw [C.tildeG_eq_fromBlocks ω, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec]

/-- Explicit Fourier-space steady-state solution `\eqref{xtildei}`–`\eqref{ytildei}` when
`IsUnit (C.tildeGInv ω)`. -/
theorem tildeG_mulVec_eq (C : MagneticChain) (ω : ℝ) (hInv : IsUnit (C.tildeGInv ω))
    {tx ty fx fy : Fin C.N → ℂ}
    (hEq : C.tildeGInv ω *ᵥ Sum.elim tx ty = Sum.elim fx fy) (n : Fin C.N) :
    tx n = (∑ l : Fin C.N, C.greenOnePlus ω n l * fx l) +
        (∑ l : Fin C.N, C.greenTwoPlus ω n l * fy l) ∧
      ty n = -(∑ l : Fin C.N, C.greenTwoPlus ω n l * fx l) +
        (∑ l : Fin C.N, C.greenOnePlus ω n l * fy l) := by
  have hDet : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hL : C.tildeG ω * C.tildeGInv ω = 1 :=
    C.tildeG_def ω ▸ Matrix.nonsing_inv_mul _ hDet
  have hSol : Sum.elim tx ty = C.tildeG ω *ᵥ Sum.elim fx fy := by
    calc Sum.elim tx ty
        = (1 : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ) *ᵥ Sum.elim tx ty :=
          (Matrix.one_mulVec _).symm
      _ = (C.tildeG ω * C.tildeGInv ω) *ᵥ Sum.elim tx ty := by rw [hL]
      _ = C.tildeG ω *ᵥ (C.tildeGInv ω *ᵥ Sum.elim tx ty) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = C.tildeG ω *ᵥ Sum.elim fx fy := by rw [hEq]
  rw [tildeG_mulVec_sum_elim] at hSol
  have hx := congrFun hSol (.inl n)
  have hy := congrFun hSol (.inr n)
  simpa [Matrix.mulVec, dotProduct] using And.intro hx hy

/-- Schur-complement inversion formula `G_1^+(ω) = [Π(ω) + K(ω) Π(ω)⁻¹ K(ω)]⁻¹` from
`\eqref{Gfeqns}`. -/
theorem greenOnePlus_inv_eq (C : MagneticChain) (ω : ℝ) (hPi : IsUnit (C.greenPi ω))
    (hInv : IsUnit (C.tildeGInv ω)) :
    IsUnit (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω) ∧
      C.greenOnePlus ω = (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω)⁻¹ := by
  have hDetG : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hDetPi : IsUnit (C.greenPi ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hPi
  have hPiL : (C.greenPi ω)⁻¹ * C.greenPi ω = 1 := Matrix.nonsing_inv_mul _ hDetPi
  have hPiR : C.greenPi ω * (C.greenPi ω)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDetPi
  have hGL : C.tildeG ω * C.tildeGInv ω = 1 := C.tildeG_def ω ▸ Matrix.nonsing_inv_mul _ hDetG
  have hGR : C.tildeGInv ω * C.tildeG ω = 1 := C.tildeG_def ω ▸ Matrix.mul_nonsing_inv _ hDetG
  rw [C.tildeG_eq_fromBlocks ω, C.tildeGInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hGL hGR
  have h1 : C.greenOnePlus ω * C.greenPi ω - C.greenTwoPlus ω * C.greenK ω = 1 := by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using hGL.1
  have h2 : C.greenOnePlus ω * C.greenK ω + C.greenTwoPlus ω * C.greenPi ω = 0 := hGL.2.1
  have h3 : C.greenPi ω * C.greenOnePlus ω - C.greenK ω * C.greenTwoPlus ω = 1 := by
    simpa [Matrix.mul_neg, sub_eq_add_neg] using hGR.1
  have h4 : C.greenPi ω * C.greenTwoPlus ω + C.greenK ω * C.greenOnePlus ω = 0 := hGR.2.1
  have hG2R : C.greenTwoPlus ω = -(C.greenOnePlus ω * C.greenK ω * (C.greenPi ω)⁻¹) := by
    have hmul := congrArg (· * (C.greenPi ω)⁻¹) h2
    rw [Matrix.add_mul, Matrix.mul_assoc (C.greenTwoPlus ω), hPiR, Matrix.mul_one,
      Matrix.zero_mul, add_eq_zero_iff_eq_neg'] at hmul
    exact hmul
  have hG2L : C.greenTwoPlus ω = -((C.greenPi ω)⁻¹ * C.greenK ω * C.greenOnePlus ω) := by
    have hmul := congrArg ((C.greenPi ω)⁻¹ * ·) h4
    rw [Matrix.mul_add, ← Matrix.mul_assoc ((C.greenPi ω)⁻¹) (C.greenPi ω), hPiL, Matrix.one_mul,
      Matrix.mul_zero, add_eq_zero_iff_eq_neg] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  have hSchurL : C.greenOnePlus ω * (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω) =
      1 := by
    calc C.greenOnePlus ω * (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω)
        = C.greenOnePlus ω * C.greenPi ω +
            (C.greenOnePlus ω * C.greenK ω * (C.greenPi ω)⁻¹) * C.greenK ω := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = C.greenOnePlus ω * C.greenPi ω - C.greenTwoPlus ω * C.greenK ω := by
          rw [hG2R, neg_mul, sub_neg_eq_add]
      _ = 1 := h1
  have hSchurR : (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω) * C.greenOnePlus ω =
      1 := by
    calc (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω) * C.greenOnePlus ω
        = C.greenPi ω * C.greenOnePlus ω +
            C.greenK ω * ((C.greenPi ω)⁻¹ * C.greenK ω * C.greenOnePlus ω) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = C.greenPi ω * C.greenOnePlus ω - C.greenK ω * C.greenTwoPlus ω := by
          rw [hG2L, Matrix.mul_neg, sub_neg_eq_add]
      _ = 1 := h3
  have hUnit : IsUnit (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω) :=
    ⟨⟨C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω, C.greenOnePlus ω,
      hSchurR, hSchurL⟩, rfl⟩
  refine ⟨hUnit, ?_⟩
  exact (Matrix.inv_eq_left_inv hSchurL).symm

/-- Cross-polarization Schur relation `G_2^+(ω) = -G_1^+(ω) K(ω) Π(ω)⁻¹` from `\eqref{Gfeqns}`. -/
theorem greenTwoPlus_eq_mul_greenPi_inv (C : MagneticChain) (ω : ℝ) (hPi : IsUnit (C.greenPi ω))
    (hInv : IsUnit (C.tildeGInv ω)) :
    C.greenTwoPlus ω = -(C.greenOnePlus ω * C.greenK ω * (C.greenPi ω)⁻¹) := by
  have hDetG : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hDetPi : IsUnit (C.greenPi ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hPi
  have hGL : C.tildeG ω * C.tildeGInv ω = 1 := C.tildeG_def ω ▸ Matrix.nonsing_inv_mul _ hDetG
  rw [C.tildeG_eq_fromBlocks ω, C.tildeGInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hGL
  have h2 : C.greenOnePlus ω * C.greenK ω + C.greenTwoPlus ω * C.greenPi ω = 0 := hGL.2.1
  have hmul := congrArg (· * (C.greenPi ω)⁻¹) h2
  rw [Matrix.add_mul, Matrix.mul_assoc (C.greenTwoPlus ω), Matrix.mul_nonsing_inv _ hDetPi,
    Matrix.mul_one, Matrix.zero_mul, add_eq_zero_iff_eq_neg'] at hmul
  exact hmul

/-- When `C.greenK ω = 0`, the block system decouples and `C.tildeG ω` is block-diagonal. -/
private lemma tildeG_of_greenK_eq_zero (C : MagneticChain) (ω : ℝ) (hK : C.greenK ω = 0) :
    C.tildeG ω = Matrix.fromBlocks (C.greenPi ω)⁻¹ 0 0 (C.greenPi ω)⁻¹ := by
  have hInvEq : C.tildeGInv ω = Matrix.fromBlocks (C.greenPi ω) 0 0 (C.greenPi ω) := by
    rw [C.tildeGInv_def, hK, neg_zero]
  by_cases hPi : IsUnit (C.greenPi ω)
  · have hDetPi : IsUnit (C.greenPi ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hPi
    have hMul : C.tildeGInv ω * Matrix.fromBlocks (C.greenPi ω)⁻¹ 0 0 (C.greenPi ω)⁻¹ = 1 := by
      rw [hInvEq, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ hDetPi, Matrix.fromBlocks_one]
    rw [C.tildeG_def]
    exact Matrix.inv_eq_right_inv hMul
  · have hDetPi : ¬ IsUnit (C.greenPi ω).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
    have hDetG : ¬ IsUnit (C.tildeGInv ω).det := by
      rw [hInvEq, Matrix.det_fromBlocks_zero₁₂]
      intro hMul
      exact hDetPi (isUnit_of_mul_isUnit_left hMul)
    have hPi0 : (C.greenPi ω)⁻¹ = 0 := by
      rw [Matrix.inv_def, Ring.inverse_non_unit _ hDetPi, zero_smul]
    have hG0 : C.tildeG ω = 0 := by
      rw [C.tildeG_def, Matrix.inv_def, Ring.inverse_non_unit _ hDetG, zero_smul]
    rw [hG0, hPi0]; ext (i | i) (j | j) <;> simp

/-- Unconditional vanishing of the cross-polarization Green's function `G_2^+(ω)` whenever
`C.greenK ω = 0`. -/
theorem greenTwoPlus_eq_zero_of_greenK_eq_zero (C : MagneticChain) (ω : ℝ)
    (hK : C.greenK ω = 0) : C.greenTwoPlus ω = 0 := by
  rw [C.greenTwoPlus_def, tildeG_of_greenK_eq_zero C ω hK]; rfl

/-- Unconditional diagonal decoupling `G_1^+(ω) = Π(ω)⁻¹` whenever `C.greenK ω = 0`. -/
theorem greenOnePlus_eq_greenPi_inv_of_greenK_eq_zero (C : MagneticChain) (ω : ℝ)
    (hK : C.greenK ω = 0) : C.greenOnePlus ω = (C.greenPi ω)⁻¹ := by
  rw [C.greenOnePlus_def, tildeG_of_greenK_eq_zero C ω hK]; rfl

/-- Vanishing of `C.greenK ω` in zero magnetic field (`∀ n, C.B n = 0`). -/
theorem greenK_eq_zero_of_B_eq_zero (C : MagneticChain) (ω : ℝ) (hB : ∀ n, C.B n = 0) :
    C.greenK ω = 0 := by
  ext i j; simp [MagneticChain.greenK_apply, magneticCouplingMatrix_apply, hB i]

/-- Zero-field decoupling: `G_2^+(ω) = 0` when `C.B = 0`. -/
theorem greenTwoPlus_eq_zero_of_B_eq_zero (C : MagneticChain) (ω : ℝ) (hB : ∀ n, C.B n = 0) :
    C.greenTwoPlus ω = 0 :=
  greenTwoPlus_eq_zero_of_greenK_eq_zero C ω (greenK_eq_zero_of_B_eq_zero C ω hB)

/-- Zero-field decoupling: `G_1^+(ω) = Π(ω)⁻¹` when `C.B = 0`. -/
theorem greenOnePlus_eq_greenPi_inv_of_B_eq_zero (C : MagneticChain) (ω : ℝ)
    (hB : ∀ n, C.B n = 0) : C.greenOnePlus ω = (C.greenPi ω)⁻¹ :=
  greenOnePlus_eq_greenPi_inv_of_greenK_eq_zero C ω (greenK_eq_zero_of_B_eq_zero C ω hB)

/-! ### 2. Transpose Symmetry, Frequency-Reversal Conjugation, and `\eqref{diffG}` -/

private lemma tildeGInv_conj_sign (C : MagneticChain) (ω : ℝ) :
    let S : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    S * C.tildeGInv ω * S = (C.tildeGInv ω)ᵀ := by
  intro S
  rw [C.tildeGInv_def, Matrix.fromBlocks_transpose, C.greenPi_transpose ω,
    C.greenK_transpose ω, Matrix.transpose_neg, C.greenK_transpose ω]
  simp only [S, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]

private lemma tildeG_conj_sign (C : MagneticChain) (ω : ℝ) :
    let S : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    S * C.tildeG ω * S = (C.tildeG ω)ᵀ := by
  intro S
  have hSS : S * S = 1 := by
    simp [S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  by_cases hInv : IsUnit (C.tildeGInv ω)
  · have hDet : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
    have hL : C.tildeG ω * C.tildeGInv ω = 1 :=
      C.tildeG_def ω ▸ Matrix.nonsing_inv_mul _ hDet
    have hR : C.tildeGInv ω * C.tildeG ω = 1 :=
      C.tildeG_def ω ▸ Matrix.mul_nonsing_inv _ hDet
    have hTrR : (C.tildeG ω)ᵀ * (C.tildeGInv ω)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    calc S * C.tildeG ω * S
        = (S * C.tildeG ω * S) * ((C.tildeGInv ω)ᵀ * (C.tildeG ω)ᵀ) := by
          have hTrL : (C.tildeGInv ω)ᵀ * (C.tildeG ω)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
          rw [hTrL, Matrix.mul_one]
      _ = S * C.tildeG ω * (S * (S * C.tildeGInv ω * S)) * (C.tildeG ω)ᵀ := by
          have hS : S * C.tildeGInv ω * S = (C.tildeGInv ω)ᵀ := tildeGInv_conj_sign C ω
          rw [hS]; simp only [Matrix.mul_assoc]
      _ = S * (C.tildeG ω * C.tildeGInv ω) * (S * (C.tildeG ω)ᵀ) := by
          have hRed : S * (S * C.tildeGInv ω * S) = C.tildeGInv ω * S := by
            simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul]
          rw [hRed]; simp only [Matrix.mul_assoc]
      _ = (C.tildeG ω)ᵀ := by
          rw [hL, Matrix.mul_one, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  · have hDet : ¬ IsUnit (C.tildeGInv ω).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
    have hZ : C.tildeG ω = 0 := by
      rw [C.tildeG_def, Matrix.inv_def, Ring.inverse_non_unit _ hDet, zero_smul]
    simp [hZ]

/-- Complex transpose symmetry `(G_1^+(ω))ᵀ = G_1^+(ω)`. -/
theorem greenOnePlus_transpose (C : MagneticChain) (ω : ℝ) :
    (C.greenOnePlus ω)ᵀ = C.greenOnePlus ω := by
  have h := tildeG_conj_sign C ω
  dsimp only at h
  rw [C.tildeG_eq_fromBlocks ω, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose] at h
  have h11 := congrArg Matrix.toBlocks₁₁ h
  simpa using h11.symm

/-- Complex transpose symmetry `(G_2^+(ω))ᵀ = G_2^+(ω)`. -/
theorem greenTwoPlus_transpose (C : MagneticChain) (ω : ℝ) :
    (C.greenTwoPlus ω)ᵀ = C.greenTwoPlus ω := by
  have h := tildeG_conj_sign C ω
  dsimp only at h
  rw [C.tildeG_eq_fromBlocks ω, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose] at h
  have h12 := congrArg Matrix.toBlocks₁₂ h
  simpa [Matrix.transpose_neg] using h12.symm

/-- Entrywise conjugation of `C.greenPi` under frequency reversal `ω ↦ -ω`. -/
theorem greenPi_neg_freq (C : MagneticChain) (ω : ℝ) :
    C.greenPi (-ω) = (C.greenPi ω).map (starRingEnd ℂ) := by
  ext i j
  simp only [MagneticChain.greenPi_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, map_pow]
  by_cases hij : i = j <;> simp [hij]

/-- Entrywise conjugation of `C.greenK` under frequency reversal `ω ↦ -ω`. -/
theorem greenK_neg_freq (C : MagneticChain) (ω : ℝ) :
    C.greenK (-ω) = (C.greenK ω).map (starRingEnd ℂ) := by
  ext i j
  simp only [MagneticChain.greenK_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma map_conj_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (M.map (starRingEnd ℂ))⁻¹ = (M⁻¹).map (starRingEnd ℂ) := by
  let f : Matrix ι ι ℂ →+* Matrix ι ι ℂ := (starRingEnd ℂ).mapMatrix
  change (f M)⁻¹ = f (M⁻¹)
  by_cases hM : IsUnit M
  · have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
    have hfM : f M * f M⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _ hDet, map_one]
    exact Matrix.inv_eq_right_inv hfM
  · have hDet : ¬ IsUnit M.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
    have hDetF : ¬ IsUnit (f M).det := by
      rw [show (f M).det = starRingEnd ℂ M.det from (RingHom.map_det (starRingEnd ℂ) M).symm]
      intro hU
      exact hDet (isUnit_iff_ne_zero.mpr fun h0 ↦ absurd (by simp [h0]) hU.ne_zero)
    have h0 : M⁻¹ = 0 := by rw [Matrix.inv_def, Ring.inverse_non_unit _ hDet, zero_smul]
    have hf0 : (f M)⁻¹ = 0 := by rw [Matrix.inv_def, Ring.inverse_non_unit _ hDetF, zero_smul]
    rw [hf0, h0, map_zero]

/-- Entrywise conjugation of `C.tildeG` under frequency reversal `ω ↦ -ω`. -/
theorem tildeG_neg_freq (C : MagneticChain) (ω : ℝ) :
    C.tildeG (-ω) = (C.tildeG ω).map (starRingEnd ℂ) := by
  have hInv : C.tildeGInv (-ω) = (C.tildeGInv ω).map (starRingEnd ℂ) := by
    rw [C.tildeGInv_def, C.tildeGInv_def, greenPi_neg_freq, greenK_neg_freq]
    ext (i | i) (j | j) <;> simp
  rw [C.tildeG_def, C.tildeG_def, hInv, map_conj_inv]

/-- Entrywise conjugation of `C.greenOnePlus` under frequency reversal `ω ↦ -ω`. -/
theorem greenOnePlus_neg_freq (C : MagneticChain) (ω : ℝ) :
    C.greenOnePlus (-ω) = (C.greenOnePlus ω).map (starRingEnd ℂ) := by
  ext i j
  have h := congrFun (congrFun (tildeG_neg_freq C ω) (.inl i)) (.inl j)
  simpa [MagneticChain.greenOnePlus_apply] using h

/-- Entrywise conjugation of `C.greenTwoPlus` under frequency reversal `ω ↦ -ω`. -/
theorem greenTwoPlus_neg_freq (C : MagneticChain) (ω : ℝ) :
    C.greenTwoPlus (-ω) = (C.greenTwoPlus ω).map (starRingEnd ℂ) := by
  ext i j
  have h := congrFun (congrFun (tildeG_neg_freq C ω) (.inl i)) (.inr j)
  simpa [MagneticChain.greenTwoPlus_apply] using h

private lemma greenOnePlus_apply_comm (C : MagneticChain) (ω : ℝ) (i j : Fin C.N) :
    C.greenOnePlus ω i j = C.greenOnePlus ω j i :=
  (congrFun (congrFun (greenOnePlus_transpose C ω) j) i : _)

private lemma greenTwoPlus_apply_comm (C : MagneticChain) (ω : ℝ) (i j : Fin C.N) :
    C.greenTwoPlus ω i j = C.greenTwoPlus ω j i :=
  (congrFun (congrFun (greenTwoPlus_transpose C ω) j) i : _)

/-- Symmetry `G_1^+(-ω) = G_1^-(ω)` combining frequency reversal and transpose symmetry. -/
theorem greenOnePlus_neg_eq_greenOneMinus (C : MagneticChain) (ω : ℝ) :
    C.greenOnePlus (-ω) = C.greenOneMinus ω := by
  ext i j
  rw [greenOnePlus_neg_freq, Matrix.map_apply, C.greenOneMinus_apply,
    greenOnePlus_apply_comm C ω j i, Complex.star_def]

/-- Symmetry `G_2^+(-ω) = G_2^-(ω)` combining frequency reversal and transpose symmetry. -/
theorem greenTwoPlus_neg_eq_greenTwoMinus (C : MagneticChain) (ω : ℝ) :
    C.greenTwoPlus (-ω) = C.greenTwoMinus ω := by
  ext i j
  rw [greenTwoPlus_neg_freq, Matrix.map_apply, C.greenTwoMinus_apply,
    greenTwoPlus_apply_comm C ω j i, Complex.star_def]

/-- Intermediate inverse difference formula from line 235 of the source:
`(G_1^-)⁻¹ - (G_1^+)⁻¹ = Πᴴ - Π + K (Πᴴ)⁻¹ K - K Π⁻¹ K`. -/
theorem greenOnePlus_inv_sub_greenOneMinus_inv (C : MagneticChain) (ω : ℝ)
    (hPi : IsUnit (C.greenPi ω)) (hInv : IsUnit (C.tildeGInv ω)) :
    (C.greenOneMinus ω)⁻¹ - (C.greenOnePlus ω)⁻¹ =
      (C.greenPi ω)ᴴ - C.greenPi ω +
        C.greenK ω * ((C.greenPi ω)ᴴ)⁻¹ * C.greenK ω -
        C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω := by
  obtain ⟨hSchur, hG1⟩ := greenOnePlus_inv_eq C ω hPi hInv
  have hDetS : IsUnit (C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSchur
  have hDetPi : IsUnit (C.greenPi ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hPi
  have hG1inv : (C.greenOnePlus ω)⁻¹ = C.greenPi ω + C.greenK ω * (C.greenPi ω)⁻¹ * C.greenK ω := by
    rw [hG1, Matrix.nonsing_inv_nonsing_inv _ hDetS]
  have hG1minv : (C.greenOneMinus ω)⁻¹ = ((C.greenOnePlus ω)⁻¹)ᴴ := by
    rw [C.greenOneMinus_def, Matrix.conjTranspose_nonsing_inv]
  have hPiHinv : ((C.greenPi ω)⁻¹)ᴴ = ((C.greenPi ω)ᴴ)⁻¹ :=
    Matrix.conjTranspose_nonsing_inv (C.greenPi ω)
  rw [hG1minv, hG1inv, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, C.greenK_conjTranspose ω, hPiHinv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  abel

/-- Keldysh / difference identity `\eqref{diffG}` whenever `IsUnit (C.tildeGInv ω)`:
`G_1^+(ω) - G_1^-(ω) = G_1^+(ω) Γ(ω) G_1^-(ω) + G_2^+(ω) Γ(ω) G_2^-(ω)`. -/
theorem greenOnePlus_sub_greenOneMinus_of_isUnit (C : MagneticChain) (ω : ℝ)
    (hInv : IsUnit (C.tildeGInv ω)) :
    C.greenOnePlus ω - C.greenOneMinus ω =
      C.greenOnePlus ω * C.greenGamma ω * C.greenOneMinus ω +
        C.greenTwoPlus ω * C.greenGamma ω * C.greenTwoMinus ω := by
  have hDet : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hGL : C.tildeG ω * C.tildeGInv ω = 1 := C.tildeG_def ω ▸ Matrix.nonsing_inv_mul _ hDet
  have hGH : (C.tildeGInv ω)ᴴ * (C.tildeG ω)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hGL, Matrix.conjTranspose_one]
  have hDiffInv : (C.tildeGInv ω)ᴴ - C.tildeGInv ω =
      Matrix.fromBlocks (C.greenGamma ω) 0 0 (C.greenGamma ω) := by
    rw [C.tildeGInv_def, Matrix.fromBlocks_conjTranspose, C.greenK_conjTranspose ω,
      Matrix.conjTranspose_neg, C.greenK_conjTranspose ω, neg_neg]
    ext (i | i) (j | j) <;> simp [MagneticChain.greenGamma_def]
  have hId : C.tildeG ω - (C.tildeG ω)ᴴ =
      C.tildeG ω * Matrix.fromBlocks (C.greenGamma ω) 0 0 (C.greenGamma ω) * (C.tildeG ω)ᴴ := by
    calc C.tildeG ω - (C.tildeG ω)ᴴ
        = C.tildeG ω * ((C.tildeGInv ω)ᴴ * (C.tildeG ω)ᴴ) -
            (C.tildeG ω * C.tildeGInv ω) * (C.tildeG ω)ᴴ := by
          rw [hGH, hGL, Matrix.mul_one, Matrix.one_mul]
      _ = C.tildeG ω * ((C.tildeGInv ω)ᴴ - C.tildeGInv ω) * (C.tildeG ω)ᴴ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = C.tildeG ω * Matrix.fromBlocks (C.greenGamma ω) 0 0 (C.greenGamma ω) *
            (C.tildeG ω)ᴴ := by
          rw [hDiffInv]
  have hG11 := congrArg Matrix.toBlocks₁₁ hId
  rw [C.tildeG_eq_fromBlocks ω] at hG11
  ext i j
  have hEnt := congrFun (congrFun hG11 i) j
  simpa [Matrix.toBlocks₁₁, Matrix.sub_apply, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    MagneticChain.greenOneMinus_def, MagneticChain.greenTwoMinus_def, Matrix.mul_assoc]
    using hEnt

/-- Unconditional Keldysh identity `\eqref{diffG}` for all nonzero frequencies `ω ≠ 0` when
`0 < C.N`, `C.k ≠ 0`, and `C.γ ≠ 0`. -/
theorem greenOnePlus_sub_greenOneMinus (C : MagneticChain) (hN : 0 < C.N) (hk : C.k ≠ 0)
    (hγ : C.γ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    C.greenOnePlus ω - C.greenOneMinus ω =
      C.greenOnePlus ω * C.greenGamma ω * C.greenOneMinus ω +
        C.greenTwoPlus ω * C.greenGamma ω * C.greenTwoMinus ω :=
  greenOnePlus_sub_greenOneMinus_of_isUnit C ω (C.isUnit_tildeGInv_of_ne_zero hN hk hγ hω)

/-- Unconditional Keldysh identity `\eqref{diffG}` for all `ω : ℝ` under fixed boundaries. -/
theorem greenOnePlus_sub_greenOneMinus_fixed (C : MagneticChain) (hbc : C.bc = .fixed)
    (hN : 0 < C.N) (hk : 0 < C.k) (hγ : C.γ ≠ 0) (ω : ℝ) :
    C.greenOnePlus ω - C.greenOneMinus ω =
      C.greenOnePlus ω * C.greenGamma ω * C.greenOneMinus ω +
        C.greenTwoPlus ω * C.greenGamma ω * C.greenTwoMinus ω :=
  greenOnePlus_sub_greenOneMinus_of_isUnit C ω (C.isUnit_tildeGInv_fixed hbc hN hk hγ ω)

/-! ### 3. Hurwitz Resolvent Bridge and Plancherel Spectral Formulas -/

private lemma driftMatrix_toBlocks₂₁_mul_toBlocks₁₂ (C : MagneticChain) :
    C.driftMatrix.toBlocks₂₁ * C.driftMatrix.toBlocks₁₂ =
      -(C.m⁻¹) • Matrix.fromBlocks (stiffnessMatrix C.bc C.N C.k) 0 0
        (stiffnessMatrix C.bc C.N C.k) := by
  rw [C.driftMatrix_toBlocks₂₁, C.driftMatrix_toBlocks₁₂]
  cases hbc : C.bc
  · simp
  · simp only [Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    rw [show -(C.m⁻¹ * C.k) •
        Matrix.fromBlocks ((freeDiffMatrix C.N)ᵀ * freeDiffMatrix C.N) 0 0
          ((freeDiffMatrix C.N)ᵀ * freeDiffMatrix C.N) =
        -(C.m⁻¹) •
          Matrix.fromBlocks (C.k • ((freeDiffMatrix C.N)ᵀ * freeDiffMatrix C.N)) 0 0
            (C.k • ((freeDiffMatrix C.N)ᵀ * freeDiffMatrix C.N)) by
      ext (i | i) (j | j) <;> simp <;> ring]
    rw [← stiffnessMatrix_free_eq_mul_transpose]

private lemma map_complex_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_complex_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_complex_ofReal_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℝ) :
    (r • M).map Complex.ofReal = (r : ℂ) • M.map Complex.ofReal := by
  ext i j; simp

private lemma map_complex_ofReal_fromBlocks {m n p q : Type*}
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) := by
  ext (i | i) (j | j) <;> rfl

/-- Resolvent bridge between `Matrix.hurwitzResolvent C.driftMatrix ω` and `C.tildeG ω` whenever
`IsUnit (C.tildeGInv ω)` (valid for both `.fixed` and `.free` boundary conditions). -/
theorem hurwitzResolvent_driftMatrix_toBlocks_of_isUnit (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) (ω : ℝ) (hInv : IsUnit (C.tildeGInv ω)) :
    (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₁₂ =
        (C.m : ℂ) • (C.driftMatrix.toBlocks₁₂.map Complex.ofReal * C.tildeG ω) ∧
      (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₂₂ =
        (Complex.I * ω * C.m) • C.tildeG ω := by
  have hHur := C.isHurwitzStable_driftMatrix hN hm hk hγ
  have hDet : IsUnit (C.tildeGInv ω).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hGR : C.tildeGInv ω * C.tildeG ω = 1 := C.tildeG_def ω ▸ Matrix.mul_nonsing_inv _ hDet
  let z : ℂ := Complex.I * ω
  let A₁₂ := C.driftMatrix.toBlocks₁₂.map Complex.ofReal
  let A₂₁ := C.driftMatrix.toBlocks₂₁.map Complex.ofReal
  let A₂₂ := C.driftMatrix.toBlocks₂₂.map Complex.ofReal
  let Mω : Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℂ :=
    z • 1 - C.driftMatrix.map Complex.ofReal
  have hMω_blocks : Mω = Matrix.fromBlocks (z • 1) (-A₁₂) (-A₂₁) (z • 1 - A₂₂) := by
    have hA : C.driftMatrix.map Complex.ofReal = Matrix.fromBlocks 0 A₁₂ A₂₁ A₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks C.driftMatrix, C.driftMatrix_toBlocks₁₁,
        map_complex_ofReal_fromBlocks]
      simp [A₁₂, A₂₁, A₂₂]
    rw [show Mω = z • 1 - C.driftMatrix.map Complex.ofReal from rfl, hA,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    ext (i | i) (j | j) <;> simp
  have hSchur : (-C.m : ℂ) • (A₂₁ * A₁₂) + (z * C.m) • (z • 1 - A₂₂) = C.tildeGInv ω := by
    have h21_12 : (-C.m : ℂ) • (A₂₁ * A₁₂) =
        Matrix.fromBlocks ((stiffnessMatrix C.bc C.N C.k).map Complex.ofReal) 0 0
          ((stiffnessMatrix C.bc C.N C.k).map Complex.ofReal) := by
      rw [← map_complex_ofReal_mul, driftMatrix_toBlocks₂₁_mul_toBlocks₁₂ C,
        map_complex_ofReal_smul, map_complex_ofReal_fromBlocks,
        Matrix.map_zero _ Complex.ofReal_zero, smul_smul]
      rw [show (-C.m : ℂ) * ((-C.m⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp [hm.ne'], one_smul]
    have h22 : (z * C.m) • (z • 1 - A₂₂) =
        (-C.m * ω ^ 2 : ℂ) • 1 +
          Matrix.fromBlocks (z • (bathDampingMatrix C.N C.γ).map Complex.ofReal)
            (C.greenK ω) (-C.greenK ω)
            (z • (bathDampingMatrix C.N C.γ).map Complex.ofReal) := by
      have hA22 : A₂₂ = (C.m⁻¹ : ℂ) • Matrix.fromBlocks
          (-(bathDampingMatrix C.N C.γ).map Complex.ofReal)
          ((magneticCouplingMatrix C).map Complex.ofReal)
          (-(magneticCouplingMatrix C).map Complex.ofReal)
          (-(bathDampingMatrix C.N C.γ).map Complex.ofReal) := by
        rw [show A₂₂ = C.driftMatrix.toBlocks₂₂.map Complex.ofReal from rfl,
          C.driftMatrix_toBlocks₂₂, map_complex_ofReal_smul, map_complex_ofReal_fromBlocks]
        ext (i | i) (j | j) <;> simp
      rw [smul_sub, smul_smul, show z * (C.m : ℂ) * z = -C.m * ω ^ 2 by
        dsimp [z]; linear_combination (C.m : ℂ) * ω ^ 2 * Complex.I_sq]
      rw [hA22, smul_smul, show z * (C.m : ℂ) * (C.m⁻¹ : ℂ) = z by
        field_simp [Complex.ofReal_ne_zero.mpr hm.ne']]
      ext (i | i) (j | j) <;> simp [z, MagneticChain.greenK_def, sub_eq_add_neg, neg_mul]
    rw [h21_12, h22, C.tildeGInv_def, C.greenPi_def, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
    refine ⟨?_, by simp, by simp, ?_⟩ <;> (simp only [z]; abel)
  let S_pos : Matrix (ChainPosIdx C.bc C.N ⊕ ChainPosIdx C.bc C.N) (Fin C.N ⊕ Fin C.N) ℂ :=
    (C.m : ℂ) • (A₁₂ * C.tildeG ω)
  let S_vel : Matrix (Fin C.N ⊕ Fin C.N) (Fin C.N ⊕ Fin C.N) ℂ := (z * C.m) • C.tildeG ω
  have hRight : Mω * (Matrix.fromBlocks 0 S_pos 0 S_vel :
        Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℂ) =
      (Matrix.fromBlocks 0 0 0 1 :
        Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℂ) := by
    rw [hMω_blocks, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero]
    congr 1
    · simp only [S_pos, S_vel, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.neg_mul,
        smul_smul, mul_comm z (C.m : ℂ), smul_neg, add_neg_cancel]
    · calc (-A₂₁) * S_pos + (z • 1 - A₂₂) * S_vel
          = ((-C.m : ℂ) • (A₂₁ * A₁₂) + (z * C.m) • (z • 1 - A₂₂)) * C.tildeG ω := by
            simp only [S_pos, S_vel, Matrix.neg_mul, Matrix.mul_smul, neg_smul, Matrix.smul_mul,
              Matrix.add_mul, Matrix.mul_assoc, smul_neg]
        _ = C.tildeGInv ω * C.tildeG ω := by rw [hSchur]
        _ = 1 := hGR
  have hLeft := congrArg (Matrix.hurwitzResolvent C.driftMatrix ω * ·) hRight
  rw [← Matrix.mul_assoc, hHur.hurwitzResolvent_mul ω, Matrix.one_mul] at hLeft
  have hRHS : Matrix.hurwitzResolvent C.driftMatrix ω *
        (Matrix.fromBlocks 0 0 0 1 :
          Matrix (ChainStateIdx C.bc C.N) (ChainStateIdx C.bc C.N) ℂ) =
      Matrix.fromBlocks 0 (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₁₂ 0
        (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Matrix.hurwitzResolvent C.driftMatrix ω),
      Matrix.fromBlocks_multiply]
    simp
  rw [hRHS] at hLeft
  exact ⟨(congrArg Matrix.toBlocks₁₂ hLeft).symm, (congrArg Matrix.toBlocks₂₂ hLeft).symm⟩

/-- Resolvent bridge at nonzero frequency `ω ≠ 0` for both `.fixed` and `.free` boundary
conditions. -/
theorem hurwitzResolvent_driftMatrix_toBlocks (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {ω : ℝ} (hω : ω ≠ 0) :
    (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₁₂ =
        (C.m : ℂ) • (C.driftMatrix.toBlocks₁₂.map Complex.ofReal * C.tildeG ω) ∧
      (Matrix.hurwitzResolvent C.driftMatrix ω).toBlocks₂₂ =
        (Complex.I * ω * C.m) • C.tildeG ω :=
  hurwitzResolvent_driftMatrix_toBlocks_of_isUnit C hN hm hk hγ ω
    (C.isUnit_tildeGInv_of_ne_zero hN hk.ne' hγ.ne' hω)

private lemma map_ofReal_mul_conjTranspose {m n : Type*} [Fintype n] (B : Matrix m n ℝ) :
    B.map Complex.ofReal * (B.map Complex.ofReal)ᴴ = (B * Bᵀ).map Complex.ofReal := by
  have hconj : (B.map Complex.ofReal)ᴴ = (Bᵀ).map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hconj, ← map_complex_ofReal_mul]

private lemma green_mul_bathDamping_mul_conjTranspose_diag (C : MagneticChain) (hN : 0 < C.N)
    {T_L T_R : ℝ} (A : Matrix (Fin C.N) (Fin C.N) ℂ) (l : Fin C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    let D : Matrix (Fin C.N) (Fin C.N) ℂ := Matrix.of fun i j ↦
      (if i = i0 ∧ j = i0 then (2 * C.γ * T_L / C.m ^ 2 : ℂ) else 0) +
        (if i = iN ∧ j = iN then (2 * C.γ * T_R / C.m ^ 2 : ℂ) else 0)
    (A * D * Aᴴ) l l =
      (2 * C.γ * T_L / C.m ^ 2 : ℂ) * (‖A l i0‖ ^ 2 : ℂ) +
        (2 * C.γ * T_R / C.m ^ 2 : ℂ) * (‖A l iN‖ ^ 2 : ℂ) := by
  intro i0 iN D
  have hterm (a : Fin C.N) (c : ℂ) :
      (∑ i : Fin C.N, (∑ j : Fin C.N, A l j * if j = a ∧ i = a then c else 0) * star (A l i)) =
        c * (‖A l a‖ ^ 2 : ℂ) := by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by
        have h0 : (∑ j : Fin C.N, A l j * if j = a ∧ i = a then c else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        rw [h0, zero_mul])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
      Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
    simp only [and_self, ↓reduceIte, Complex.star_def]
    let z : ℂ := A l a
    change z * c * (starRingEnd ℂ) z = c * (‖z‖ ^ 2 : ℂ)
    rw [mul_right_comm z c _, Complex.mul_conj', ← Complex.ofReal_pow]
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib, add_mul]
  rw [hterm i0 _, hterm iN _]

private lemma resolvent_noise_integrand_eq (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R)
    {ω : ℝ} (hω : ω ≠ 0) (l : Fin C.N) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    let R := Matrix.hurwitzResolvent C.driftMatrix ω
    let B := (C.noiseMatrix T_L T_R).map Complex.ofReal
    let val : ℂ := ((2 * C.γ * ω ^ 2 *
      (T_L * (‖C.greenOnePlus ω i0 l‖ ^ 2 + ‖C.greenTwoPlus ω i0 l‖ ^ 2) +
        T_R * (‖C.greenOnePlus ω iN l‖ ^ 2 + ‖C.greenTwoPlus ω iN l‖ ^ 2)) : ℝ) : ℂ)
    (R * B * Bᴴ * Rᴴ) (.inr (.inl l)) (.inr (.inl l)) = val ∧
      (R * B * Bᴴ * Rᴴ) (.inr (.inr l)) (.inr (.inr l)) = val := by
  intro i0 iN R B val
  obtain ⟨h11, h12, h21, h22⟩ := C.noiseMatrix_mul_transpose_toBlocks hγ.le hTL hTR
  have hBB : B * Bᴴ = (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ).map Complex.ofReal :=
    map_ofReal_mul_conjTranspose _
  let D : Matrix (Fin C.N) (Fin C.N) ℂ := Matrix.of fun i j ↦
    (if i = i0 ∧ j = i0 then (2 * C.γ * T_L / C.m ^ 2 : ℂ) else 0) +
      (if i = iN ∧ j = iN then (2 * C.γ * T_R / C.m ^ 2 : ℂ) else 0)
  have hBB_blocks : B * Bᴴ = Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks D 0 0 D) := by
    rw [hBB]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (C.noiseMatrix T_L T_R * (C.noiseMatrix T_L T_R)ᵀ),
      h11, h12, h21, h22, map_complex_ofReal_fromBlocks, map_complex_ofReal_fromBlocks]
    ext (i | i) (j | j)
    · simp
    · simp
    · simp
    · rcases i with i | i <;> rcases j with j | j <;>
        simp [D, hN, i0, iN, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hR22 := (hurwitzResolvent_driftMatrix_toBlocks C hN hm hk hγ hω).2
  change R.toBlocks₂₂ = (Complex.I * ω * C.m) • C.tildeG ω at hR22
  have h22_block : (R * B * Bᴴ * Rᴴ).toBlocks₂₂ =
      R.toBlocks₂₂ * Matrix.fromBlocks D 0 0 D * (R.toBlocks₂₂)ᴴ := by
    have hmul : R * (B * Bᴴ) * Rᴴ =
        Matrix.fromBlocks (R.toBlocks₁₂ * Matrix.fromBlocks D 0 0 D * (R.toBlocks₁₂)ᴴ)
          (R.toBlocks₁₂ * Matrix.fromBlocks D 0 0 D * (R.toBlocks₂₂)ᴴ)
          (R.toBlocks₂₂ * Matrix.fromBlocks D 0 0 D * (R.toBlocks₁₂)ᴴ)
          (R.toBlocks₂₂ * Matrix.fromBlocks D 0 0 D * (R.toBlocks₂₂)ᴴ) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks R, hBB_blocks,
        ← Matrix.fromBlocks_toBlocks R, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    rw [Matrix.mul_assoc R B Bᴴ, hmul]; rfl
  have hG_block : (R * B * Bᴴ * Rᴴ).toBlocks₂₂ =
      ((ω ^ 2 * C.m ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks
        (C.greenOnePlus ω * D * (C.greenOnePlus ω)ᴴ + C.greenTwoPlus ω * D * (C.greenTwoPlus ω)ᴴ)
        (C.greenTwoPlus ω * D * (C.greenOnePlus ω)ᴴ - C.greenOnePlus ω * D * (C.greenTwoPlus ω)ᴴ)
        (C.greenOnePlus ω * D * (C.greenTwoPlus ω)ᴴ - C.greenTwoPlus ω * D * (C.greenOnePlus ω)ᴴ)
        (C.greenTwoPlus ω * D * (C.greenTwoPlus ω)ᴴ +
          C.greenOnePlus ω * D * (C.greenOnePlus ω)ᴴ) := by
    rw [h22_block, hR22, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, C.tildeG_eq_fromBlocks ω, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hScalar : star (Complex.I * (ω : ℂ) * C.m) * (Complex.I * ω * C.m) =
        ((ω ^ 2 * C.m ^ 2 : ℝ) : ℂ) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast; linear_combination -(ω ^ 2 * C.m ^ 2 : ℂ) * Complex.I_sq
    rw [hScalar]
    simp only [Matrix.mul_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.conjTranspose_neg, neg_neg, sub_eq_add_neg, add_comm]
  have hD1 := green_mul_bathDamping_mul_conjTranspose_diag C hN (T_L := T_L) (T_R := T_R)
    (C.greenOnePlus ω) l
  have hD2 := green_mul_bathDamping_mul_conjTranspose_diag C hN (T_L := T_L) (T_R := T_R)
    (C.greenTwoPlus ω) l
  dsimp only [i0, iN] at hD1 hD2
  have hTr10 : C.greenOnePlus ω l i0 = C.greenOnePlus ω i0 l :=
    greenOnePlus_apply_comm C ω l i0
  have hTr1N : C.greenOnePlus ω l iN = C.greenOnePlus ω iN l :=
    greenOnePlus_apply_comm C ω l iN
  have hTr20 : C.greenTwoPlus ω l i0 = C.greenTwoPlus ω i0 l :=
    greenTwoPlus_apply_comm C ω l i0
  have hTr2N : C.greenTwoPlus ω l iN = C.greenTwoPlus ω iN l :=
    greenTwoPlus_apply_comm C ω l iN
  dsimp only [i0, iN] at hTr10 hTr1N hTr20 hTr2N
  have hCalc : ((ω ^ 2 * C.m ^ 2 : ℝ) : ℂ) *
      ((C.greenOnePlus ω * D * (C.greenOnePlus ω)ᴴ) l l +
        (C.greenTwoPlus ω * D * (C.greenTwoPlus ω)ᴴ) l l) = val := by
    rw [hD1, hD2, hTr10, hTr1N, hTr20, hTr2N]
    dsimp only [val]; push_cast; field_simp [hm.ne']; ring
  have hlhs1 : (R * B * Bᴴ * Rᴴ) (.inr (.inl l)) (.inr (.inl l)) =
      (R * B * Bᴴ * Rᴴ).toBlocks₂₂ (.inl l) (.inl l) := rfl
  have hlhs2 : (R * B * Bᴴ * Rᴴ) (.inr (.inr l)) (.inr (.inr l)) =
      (R * B * Bᴴ * Rᴴ).toBlocks₂₂ (.inr l) (.inr l) := rfl
  rw [hlhs1, hlhs2, hG_block]
  simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
    Matrix.add_apply, smul_eq_mul]
  exact ⟨hCalc, by rw [add_comm]; exact hCalc⟩

private lemma ae_ne_zero : ∀ᵐ ω : ℝ ∂volume, ω ≠ (0 : ℝ) :=
  mem_ae_iff.mpr (by simp)

/-- Unconditional integrability of the left-bath Green's spectral density
`ω ↦ ω ^ 2 * (‖G_1^+(ω)_{0,l}‖^2 + ‖G_2^+(ω)_{0,l}‖^2)` for any (possibly non-uniform) chain. -/
theorem integrable_green_sq_left (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m) (hk : 0 < C.k)
    (hγ : 0 < C.γ) (l : Fin C.N) :
    Integrable fun ω : ℝ ↦ ω ^ 2 *
      (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) := by
  have hHur := C.isHurwitzStable_driftMatrix hN hm hk hγ
  have hIntC := hHur.integrable_hurwitzResolvent_mul_conjTranspose (C.noiseMatrix 1 0)
    (.inr (.inl l)) (.inr (.inl l))
  have hIntR := Complex.reCLM.integrable_comp hIntC
  have hScaled : Integrable fun ω : ℝ ↦ (2 * C.γ) *
      (ω ^ 2 * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2)) := by
    refine hIntR.congr ?_
    filter_upwards [ae_ne_zero] with ω hω
    have hEq := (resolvent_noise_integrand_eq C hN hm hk hγ zero_le_one le_rfl hω l).1
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [hEq, Complex.ofReal_re]
    ring
  refine (hScaled.const_mul (2 * C.γ)⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  field_simp [hγ.ne']

/-- Unconditional integrability of the right-bath Green's spectral density
`ω ↦ ω ^ 2 * (‖G_1^+(ω)_{N-1,l}‖^2 + ‖G_2^+(ω)_{N-1,l}‖^2)` for any chain. -/
theorem integrable_green_sq_right (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) (l : Fin C.N) :
    Integrable fun ω : ℝ ↦ ω ^ 2 *
      (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
        ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2) := by
  have hHur := C.isHurwitzStable_driftMatrix hN hm hk hγ
  have hIntC := hHur.integrable_hurwitzResolvent_mul_conjTranspose (C.noiseMatrix 0 1)
    (.inr (.inl l)) (.inr (.inl l))
  have hIntR := Complex.reCLM.integrable_comp hIntC
  have hScaled : Integrable fun ω : ℝ ↦ (2 * C.γ) *
      (ω ^ 2 * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
        ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
    refine hIntR.congr ?_
    filter_upwards [ae_ne_zero] with ω hω
    have hEq := (resolvent_noise_integrand_eq C hN hm hk hγ le_rfl zero_le_one hω l).1
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [hEq, Complex.ofReal_re]
    ring
  refine (hScaled.const_mul (2 * C.γ)⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  field_simp [hγ.ne']

/-- Unconditional Lebesgue integrability of `C.transmissionCoeff` on `ℝ` for any (possibly
non-uniform) `MagneticChain` with `0 < C.m`, `0 < C.k`, and `0 < C.γ`. -/
theorem integrable_transmissionCoeff_general (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k)
    (hγ : 0 < C.γ) : Integrable C.transmissionCoeff := by
  by_cases hN : 0 < C.N
  · have hEq : C.transmissionCoeff = fun ω : ℝ ↦ (2 * C.γ ^ 2 / Real.pi) *
        (ω ^ 2 * (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
          ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2)) := by
      ext ω; rw [C.transmissionCoeff_of_pos hN ω]; ring
    rw [hEq]
    exact (integrable_green_sq_left C hN hm hk hγ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩).const_mul _
  · have hZ : C.transmissionCoeff = 0 := by ext ω; simp [C.transmissionCoeff_def, hN]
    rw [hZ]; exact integrable_zero ℝ ℝ volume

/-- Spectral Plancherel formula for the steady-state mean-square velocity at any site `l`:
`C.siteMeanSqVel T_L T_R l = ∫ ω, (2 γ ω² / π) * (T_L (|G_1^+_{0,l}|² + |G_2^+_{0,l}|²) +
T_R (|G_1^+_{N-1,l}|² + |G_2^+_{N-1,l}|²))`. -/
theorem siteMeanSqVel_eq_integral_green (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R)
    (l : Fin C.N) :
    C.siteMeanSqVel T_L T_R l =
      ∫ ω : ℝ, (2 * C.γ * ω ^ 2 / Real.pi) *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
  have hHur := C.isHurwitzStable_driftMatrix hN hm hk hγ
  have hIntL := (integrable_green_sq_left C hN hm hk hγ l).const_mul T_L
  have hIntR := (integrable_green_sq_right C hN hm hk hγ l).const_mul T_R
  have hInt : Integrable fun ω : ℝ ↦ 2 * C.γ * ω ^ 2 *
      (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
        T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
          ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
    have heq : (fun ω : ℝ ↦ 2 * C.γ * ω ^ 2 *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2))) =
        fun ω : ℝ ↦ (2 * C.γ) *
          (T_L * (ω ^ 2 * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 +
              ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2)) +
            T_R * (ω ^ 2 * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
              ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2))) := by
      ext ω; ring
    rw [heq]; exact (hIntL.add hIntR).const_mul _
  have hPl_x := hHur.infiniteControllabilityGramian_eq_integral_hurwitzResolvent
    (C.noiseMatrix T_L T_R) (.inr (.inl l)) (.inr (.inl l))
  have hPl_y := hHur.infiniteControllabilityGramian_eq_integral_hurwitzResolvent
    (C.noiseMatrix T_L T_R) (.inr (.inr l)) (.inr (.inr l))
  have hC_x : ∫ ω : ℝ, (Matrix.hurwitzResolvent C.driftMatrix ω *
        (C.noiseMatrix T_L T_R).map Complex.ofReal *
        ((C.noiseMatrix T_L T_R).map Complex.ofReal)ᴴ *
        (Matrix.hurwitzResolvent C.driftMatrix ω)ᴴ) (.inr (.inl l)) (.inr (.inl l)) =
      ((∫ ω : ℝ, 2 * C.γ * ω ^ 2 *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) : ℝ) : ℂ) := by
    have hComm := Complex.ofRealCLM.integral_comp_comm hInt
    simp only [Complex.ofRealCLM_apply] at hComm
    rw [← hComm]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with ω hω
    exact (resolvent_noise_integrand_eq C hN hm hk hγ hTL hTR hω l).1
  have hC_y : ∫ ω : ℝ, (Matrix.hurwitzResolvent C.driftMatrix ω *
        (C.noiseMatrix T_L T_R).map Complex.ofReal *
        ((C.noiseMatrix T_L T_R).map Complex.ofReal)ᴴ *
        (Matrix.hurwitzResolvent C.driftMatrix ω)ᴴ) (.inr (.inr l)) (.inr (.inr l)) =
      ((∫ ω : ℝ, 2 * C.γ * ω ^ 2 *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) : ℝ) : ℂ) := by
    have hComm := Complex.ofRealCLM.integral_comp_comm hInt
    simp only [Complex.ofRealCLM_apply] at hComm
    rw [← hComm]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with ω hω
    exact (resolvent_noise_integrand_eq C hN hm hk hγ hTL hTR hω l).2
  have hCovX : C.steadyCovariance T_L T_R (.inr (.inl l)) (.inr (.inl l)) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, 2 * C.γ * ω ^ 2 *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
    rw [C.steadyCovariance_def]
    rw [hC_x] at hPl_x
    exact Complex.ofReal_inj.mp (by simpa using hPl_x)
  have hCovY : C.steadyCovariance T_L T_R (.inr (.inr l)) (.inr (.inr l)) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, 2 * C.γ * ω ^ 2 *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
    rw [C.steadyCovariance_def]
    rw [hC_y] at hPl_y
    exact Complex.ofReal_inj.mp (by simpa using hPl_y)
  rw [C.siteMeanSqVel_def, hCovX, hCovY, ← two_mul, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  field_simp [Real.pi_ne_zero]

/-! ### 4. Landauer–NEGF Heat Current and Zero-Field Decoupling -/

/-- Spectral formula `\eqref{curr1}` for `-γ ⟨v_{x,0}^2 + v_{y,0}^2⟩_ss`. -/
theorem neg_gamma_siteMeanSqVel_zero_eq (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    -C.γ * C.siteMeanSqVel T_L T_R ⟨0, hN⟩ =
      -∫ ω : ℝ,
        ((2 * C.γ ^ 2 * T_L * ω ^ 2 / Real.pi) *
            (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨0, hN⟩‖ ^ 2 +
              ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨0, hN⟩‖ ^ 2) +
          (2 * C.γ ^ 2 * T_R * ω ^ 2 / Real.pi) *
            (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
              ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2)) := by
  let i0 : Fin C.N := ⟨0, hN⟩
  let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [siteMeanSqVel_eq_integral_green C hN hm hk hγ hTL hTR i0, neg_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have h1 : C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ⟨0, hN⟩ =
      C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
    greenOnePlus_apply_comm C ω _ _
  have h2 : C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ⟨0, hN⟩ =
      C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
    greenTwoPlus_apply_comm C ω _ _
  rw [h1, h2]; ring

/-- Pointwise Keldysh identity `i ω (G_1^+ - G_1^-)_{0,0}` at entry `(0, 0)` for all `ω ≠ 0`
(covering both `2 ≤ C.N` and `C.N = 1`). -/
theorem I_mul_freq_mul_greenOnePlus_sub_greenOneMinus_zero_zero (C : MagneticChain) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    Complex.I * ω * (C.greenOnePlus ω i0 i0 - C.greenOneMinus ω i0 i0) =
      ((2 * C.γ * ω ^ 2 *
        ((‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
          (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2)) : ℝ) : ℂ) := by
  intro i0 iN
  have hDiff := congrFun (congrFun (greenOnePlus_sub_greenOneMinus C hN hk hγ hω) i0) i0
  simp only [Matrix.sub_apply, Matrix.add_apply] at hDiff
  have hTerm (A : Matrix (Fin C.N) (Fin C.N) ℂ) :
      (A * C.greenGamma ω * Aᴴ) i0 i0 =
        (-2 * Complex.I * ω * C.γ) * (‖A i0 i0‖ ^ 2 + ‖A i0 iN‖ ^ 2) := by
    rw [C.greenGamma_eq, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, bathDampingMatrix_apply, hN, dite_true, Complex.ofReal_add,
      apply_ite Complex.ofReal, Complex.ofReal_zero]
    have hsplit (a : Fin C.N) :
        (∑ x : Fin C.N, (∑ x_1 : Fin C.N,
            A i0 x_1 * (if x_1 = a ∧ x = a then (C.γ : ℂ) else 0)) * star (A i0 x)) =
          (C.γ : ℂ) * (‖A i0 a‖ ^ 2 : ℂ) := by
      rw [Finset.sum_eq_single a (fun x _ hx ↦ by
          have h0 : (∑ x_1 : Fin C.N,
              A i0 x_1 * if x_1 = a ∧ x = a then (C.γ : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun x_1 _ ↦ by simp [hx]
          rw [h0, zero_mul])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single a (fun x_1 _ hx1 ↦ by simp [hx1])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      simp only [and_self, ↓reduceIte, Complex.star_def]
      let z : ℂ := A i0 a
      change z * (C.γ : ℂ) * (starRingEnd ℂ) z = (C.γ : ℂ) * (‖z‖ ^ 2 : ℂ)
      rw [mul_right_comm z (C.γ : ℂ) _, Complex.mul_conj', ← Complex.ofReal_pow]; ring
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    rw [hsplit i0, hsplit iN]; ring
  rw [hDiff, C.greenOneMinus_def, C.greenTwoMinus_def, hTerm (C.greenOnePlus ω),
    hTerm (C.greenTwoPlus ω)]
  push_cast
  linear_combination (-(2 * C.γ * ω ^ 2 *
    ((‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
      (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2)) : ℂ)) * Complex.I_sq

/-- Pointwise real-part identity `2 Re(i ω [G_1^+]_{0,0}) = 2 γ ω² (...)` for all `ω ≠ 0`. -/
theorem re_I_mul_freq_mul_greenOnePlus_zero_zero (C : MagneticChain) (hN : 0 < C.N)
    (hk : C.k ≠ 0) (hγ : C.γ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    let i0 : Fin C.N := ⟨0, hN⟩
    let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    2 * (Complex.I * ω * C.greenOnePlus ω i0 i0).re =
      2 * C.γ * ω ^ 2 *
        ((‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
          (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2)) := by
  intro i0 iN
  have hDiff := I_mul_freq_mul_greenOnePlus_sub_greenOneMinus_zero_zero C hN hk hγ hω
  dsimp only at hDiff
  have hRe : 2 * (Complex.I * ω * C.greenOnePlus ω i0 i0).re =
      (Complex.I * ω * (C.greenOnePlus ω i0 i0 - C.greenOneMinus ω i0 i0)).re := by
    rw [C.greenOneMinus_apply, Complex.star_def]
    simp only [Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hRe, hDiff, Complex.ofReal_re]

/-- Spectral Keldysh formula `\eqref{curr2}` for `C.leftBathPower T_L`. -/
theorem leftBathPower_eq_integral_diffG (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L : ℝ) :
    C.leftBathPower T_L =
      2 * T_L * ∫ ω : ℝ, (C.γ ^ 2 * ω ^ 2 / Real.pi) *
        ((‖C.greenOnePlus ω ⟨0, hN⟩ ⟨0, hN⟩‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨0, hN⟩‖ ^ 2) +
          (‖C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2)) := by
  let i0 : Fin C.N := ⟨0, hN⟩
  let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hEq : C.siteMeanSqVel 1 1 i0 = 2 / C.m := by
    simpa using C.siteMeanSqVel_eq_gibbs hN hm hk hγ zero_le_one i0
  have hSpec := siteMeanSqVel_eq_integral_green C hN hm hk hγ zero_le_one zero_le_one i0
  rw [hEq] at hSpec
  have hMul := congrArg (C.γ * T_L * ·) hSpec
  have hLHS : C.γ * T_L * (2 / C.m) = C.leftBathPower T_L := by
    rw [C.leftBathPower_of_pos hN]; ring
  rw [hLHS, ← integral_const_mul] at hMul
  rw [hMul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have h1 : C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ⟨0, hN⟩ =
      C.greenOnePlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
    greenOnePlus_apply_comm C ω _ _
  have h2 : C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ ⟨0, hN⟩ =
      C.greenTwoPlus ω ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
    greenTwoPlus_apply_comm C ω _ _
  rw [h1, h2]; ring

/-- Real-part spectral integral for `C.leftBathPower T_L` via `\eqref{diffG}`. -/
theorem leftBathPower_eq_integral_re_greenOnePlus (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L : ℝ) :
    C.leftBathPower T_L =
      (2 * C.γ * T_L / Real.pi) *
        ∫ ω : ℝ, (Complex.I * ω * C.greenOnePlus ω ⟨0, hN⟩ ⟨0, hN⟩).re := by
  rw [leftBathPower_eq_integral_diffG C hN hm hk hγ T_L, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with ω hω
  have hRe := re_I_mul_freq_mul_greenOnePlus_zero_zero C hN hk.ne' hγ.ne' hω
  dsimp only at hRe
  linear_combination -(C.γ * T_L / Real.pi) * hRe

/-- Symmetric Cauchy principal-value integral `\eqref{curr2}` for `C.leftBathPower T_L` via the
continuous Hurwitz resolvent extension across `ω = 0`. -/
theorem tendsto_integral_leftBathPower_eq (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) (T_L : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * C.γ * T_L / Real.pi : ℂ) *
        ∫ ω in (-R)..R, Complex.I * ω * C.greenOnePlus ω ⟨0, hN⟩ ⟨0, hN⟩)
      atTop (𝓝 (C.leftBathPower T_L : ℂ)) := by
  let i0 : Fin C.N := ⟨0, hN⟩
  let f : ℝ → ℂ := fun ω ↦ Complex.I * ω * C.greenOnePlus ω i0 i0
  let g : ℝ → ℂ := fun ω ↦
    (C.m⁻¹ : ℂ) * Matrix.hurwitzResolvent C.driftMatrix ω (.inr (.inl i0)) (.inr (.inl i0))
  have hHur := C.isHurwitzStable_driftMatrix hN hm hk hγ
  have hg_cont : Continuous g :=
    continuous_const.mul (Continuous.matrix_elem hHur.continuous_hurwitzResolvent
      (.inr (.inl i0)) (.inr (.inl i0)))
  have hfg_ae : ∀ᵐ ω : ℝ ∂volume, f ω = g ω := by
    filter_upwards [ae_ne_zero] with ω hω
    have h22 := (hurwitzResolvent_driftMatrix_toBlocks C hN hm hk hγ hω).2
    have hEntry := congrFun (congrFun h22 (.inl i0)) (.inl i0)
    change Matrix.hurwitzResolvent C.driftMatrix ω (.inr (.inl i0)) (.inr (.inl i0)) =
      (Complex.I * ω * C.m) * C.greenOnePlus ω i0 i0 at hEntry
    dsimp only [f, g]
    rw [hEntry]
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne']
  have hf_int_re : Integrable fun ω : ℝ ↦ (f ω).re := by
    have hL := integrable_green_sq_left C hN hm hk hγ i0
    have hR := integrable_green_sq_left C hN hm hk hγ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
    refine ((hL.add hR).const_mul C.γ).congr ?_
    filter_upwards [ae_ne_zero] with ω hω
    have hRe := re_I_mul_freq_mul_greenOnePlus_zero_zero C hN hk.ne' hγ.ne' hω
    dsimp only [f, i0] at hRe ⊢
    simp only [Pi.add_apply]
    linear_combination -(1 / 2 : ℝ) * hRe
  have hf_im_odd : ∀ ω : ℝ, (f (-ω)).im = -(f ω).im := fun ω ↦ by
    have hNeg : C.greenOnePlus (-ω) i0 i0 = star (C.greenOnePlus ω i0 i0) := by
      rw [greenOnePlus_neg_eq_greenOneMinus, C.greenOneMinus_apply]
    simp only [f, hNeg, Complex.star_def, Complex.ofReal_neg, Complex.neg_im,
      Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hInterval (R : ℝ) :
      ∫ ω in (-R)..R, f ω = ((∫ ω in (-R)..R, (f ω).re : ℝ) : ℂ) := by
    have hfg_uIoc : (fun ω ↦ f ω) =ᵐ[volume.restrict (Set.uIoc (-R) R)] g :=
      ae_restrict_of_ae hfg_ae
    have hRe0 : IntervalIntegrable (fun ω ↦ (f ω).re) volume (-R) R :=
      ((Complex.continuous_re.comp hg_cont).intervalIntegrable (-R) R).congr_ae
        (hfg_uIoc.mono fun _ h ↦ congrArg Complex.re h.symm)
    have hIm0_int : IntervalIntegrable (fun ω ↦ (f ω).im) volume (-R) R :=
      ((Complex.continuous_im.comp hg_cont).intervalIntegrable (-R) R).congr_ae
        (hfg_uIoc.mono fun _ h ↦ congrArg Complex.im h.symm)
    have hRe_int : IntervalIntegrable (fun ω ↦ ((f ω).re : ℂ)) volume (-R) R :=
      ((Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp hg_cont)).intervalIntegrable (-R) R).congr_ae
        (hfg_uIoc.mono fun _ h ↦ congrArg (fun z : ℂ ↦ (z.re : ℂ)) h.symm)
    have hIm_int : IntervalIntegrable (fun ω ↦ ((f ω).im : ℂ) * Complex.I) volume (-R) R :=
      (((Complex.continuous_ofReal.comp
          (Complex.continuous_im.comp hg_cont)).mul continuous_const).intervalIntegrable
        (-R) R).congr_ae
        (hfg_uIoc.mono fun _ h ↦ congrArg (fun z : ℂ ↦ (z.im : ℂ) * Complex.I) h.symm)
    have hSplit : ∀ ω, f ω = ((f ω).re : ℂ) + ((f ω).im : ℂ) * Complex.I :=
      fun ω ↦ (Complex.re_add_im (f ω)).symm
    have hIm0 : ∫ ω in (-R)..R, (f ω).im = 0 := by
      have hNeg := intervalIntegral.integral_comp_neg (a := -R) (b := R) (fun ω ↦ (f ω).im)
      simp only [neg_neg] at hNeg
      have hOdd : (fun ω : ℝ ↦ (f (-ω)).im) = fun ω : ℝ ↦ -(f ω).im := funext hf_im_odd
      rw [hOdd, intervalIntegral.integral_neg] at hNeg
      linarith
    calc ∫ ω in (-R)..R, f ω
        = ∫ ω in (-R)..R, (((f ω).re : ℂ) + ((f ω).im : ℂ) * Complex.I) := by
          simp_rw [← hSplit]
      _ = (∫ ω in (-R)..R, ((f ω).re : ℂ)) + ∫ ω in (-R)..R, ((f ω).im : ℂ) * Complex.I :=
          intervalIntegral.integral_add hRe_int hIm_int
      _ = ((∫ ω in (-R)..R, (f ω).re : ℝ) : ℂ) +
            ((∫ ω in (-R)..R, (f ω).im : ℝ) : ℂ) * Complex.I := by
          rw [intervalIntegral.integral_mul_const]
          have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm hRe0
          have h2 := Complex.ofRealCLM.intervalIntegral_comp_comm hIm0_int
          simp only [Complex.ofRealCLM_apply] at h1 h2
          rw [h1, h2]
      _ = ((∫ ω in (-R)..R, (f ω).re : ℝ) : ℂ) := by rw [hIm0]; simp
  have hTendRe : Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, (f ω).re) atTop
      (𝓝 (∫ ω : ℝ, (f ω).re)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hf_int_re tendsto_neg_atTop_atBot tendsto_id
  have hTendC : Tendsto (fun R : ℝ ↦ (2 * C.γ * T_L / Real.pi : ℂ) *
      ((∫ ω in (-R)..R, (f ω).re : ℝ) : ℂ)) atTop
      (𝓝 ((2 * C.γ * T_L / Real.pi : ℂ) * ((∫ ω : ℝ, (f ω).re : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hTendRe)
  have hLimEq : (2 * C.γ * T_L / Real.pi : ℂ) * ((∫ ω : ℝ, (f ω).re : ℝ) : ℂ) =
      (C.leftBathPower T_L : ℂ) := by
    rw [leftBathPower_eq_integral_re_greenOnePlus C hN hm hk hγ T_L]
    push_cast; rfl
  rw [hLimEq] at hTendC
  refine hTendC.congr fun R ↦ ?_
  rw [hInterval R]

/-- Landauer–NEGF formula `\eqref{eq:current007}` + `\eqref{eq:TNfinal}` for the steady-state
heat current across an arbitrary chain `C` with `0 < C.N, 0 < C.m, 0 < C.k, 0 < C.γ` and
`0 ≤ T_L, 0 ≤ T_R`. -/
theorem steadyHeatCurrent_eq_integral_transmissionCoeff (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) :
    C.steadyHeatCurrent T_L T_R = (T_L - T_R) * ∫ ω : ℝ, C.transmissionCoeff ω := by
  let i0 : Fin C.N := ⟨0, hN⟩
  let iN : Fin C.N := ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hInt0 := (integrable_green_sq_left C hN hm hk hγ i0).const_mul (2 * C.γ ^ 2 * T_L / Real.pi)
  have hIntN1 := (integrable_green_sq_left C hN hm hk hγ iN).const_mul (2 * C.γ ^ 2 * T_L / Real.pi)
  have hIntN2 := (integrable_green_sq_left C hN hm hk hγ iN).const_mul (2 * C.γ ^ 2 * T_R / Real.pi)
  have hEq1 : (fun ω : ℝ ↦ (2 * C.γ ^ 2 * T_L / Real.pi) * (ω ^ 2 *
        (‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2)) +
      (2 * C.γ ^ 2 * T_L / Real.pi) * (ω ^ 2 *
        (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2))) =
      fun ω : ℝ ↦ 2 * T_L * ((C.γ ^ 2 * ω ^ 2 / Real.pi) *
        ((‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
          (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2))) := by
    ext ω; ring
  have hEq2 : (fun ω : ℝ ↦ (2 * C.γ ^ 2 * T_L / Real.pi) * (ω ^ 2 *
        (‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2)) +
      (2 * C.γ ^ 2 * T_R / Real.pi) * (ω ^ 2 *
        (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2))) =
      fun ω : ℝ ↦ (2 * C.γ ^ 2 * T_L * ω ^ 2 / Real.pi) *
          (‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
        (2 * C.γ ^ 2 * T_R * ω ^ 2 / Real.pi) *
          (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2) := by
    ext ω; ring
  have hIntL : Integrable fun ω : ℝ ↦ 2 * T_L * ((C.γ ^ 2 * ω ^ 2 / Real.pi) *
      ((‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
        (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2))) := by
    rw [← hEq1]; exact hInt0.add hIntN1
  have hIntR : Integrable fun ω : ℝ ↦
      (2 * C.γ ^ 2 * T_L * ω ^ 2 / Real.pi) *
          (‖C.greenOnePlus ω i0 i0‖ ^ 2 + ‖C.greenTwoPlus ω i0 i0‖ ^ 2) +
        (2 * C.γ ^ 2 * T_R * ω ^ 2 / Real.pi) *
          (‖C.greenOnePlus ω i0 iN‖ ^ 2 + ‖C.greenTwoPlus ω i0 iN‖ ^ 2) := by
    rw [← hEq2]; exact hInt0.add hIntN2
  rw [C.steadyHeatCurrent_of_pos hN T_L T_R, ← C.leftBathPower_of_pos hN T_L,
    sub_eq_add_neg, show -(C.γ * C.siteMeanSqVel T_L T_R i0) =
      -C.γ * C.siteMeanSqVel T_L T_R i0 by ring,
    leftBathPower_eq_integral_diffG C hN hm hk hγ T_L,
    neg_gamma_siteMeanSqVel_zero_eq C hN hm hk hγ hTL hTR,
    ← integral_const_mul, ← sub_eq_add_neg, ← integral_sub hIntL hIntR, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [i0, iN]
  rw [C.transmissionCoeff_of_pos hN ω]; ring

/-- Band-separated Landauer–NEGF heat current `\eqref{eq:exprCurrent}` in terms of `F_N^±(ω)`. -/
theorem steadyHeatCurrent_eq_integral_charDenom (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) :
    C.steadyHeatCurrent T_L T_R = (T_L - T_R) * (C.γ ^ 2 / Real.pi) *
      ∫ ω : ℝ, ω ^ 2 *
        (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2) := by
  rw [steadyHeatCurrent_eq_integral_transmissionCoeff C hN hm hk hγ hTL hTR, mul_assoc]
  congr 1
  have hEq : ∫ ω : ℝ, C.transmissionCoeff ω =
      ∫ ω : ℝ, (C.γ ^ 2 / Real.pi) *
        (ω ^ 2 * (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with ω hω
    rw [transmissionCoeff_eq_charDenom_of_ne_zero C ω hN hk.ne' hγ.ne' hω]; ring
  rw [hEq, integral_const_mul]

/-- Zero-field decoupling of the transmission coefficient when `B = 0`. -/
theorem transmissionCoeff_of_B_eq_zero (C : MagneticChain) (hN : 0 < C.N)
    (hB : ∀ n, C.B n = 0) (ω : ℝ) :
    C.transmissionCoeff ω = (2 * C.γ ^ 2 / Real.pi) * ω ^ 2 *
      ‖(C.greenPi ω)⁻¹ ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 := by
  rw [C.transmissionCoeff_of_pos hN ω, greenTwoPlus_eq_zero_of_B_eq_zero C ω hB,
    greenOnePlus_eq_greenPi_inv_of_B_eq_zero C ω hB]
  simp

/-- Zero-field decoupling of the steady-state heat current when `B = 0`. -/
theorem steadyHeatCurrent_of_B_eq_zero (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) (hB : ∀ n, C.B n = 0) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) :
    C.steadyHeatCurrent T_L T_R = (T_L - T_R) * (2 * C.γ ^ 2 / Real.pi) *
      ∫ ω : ℝ, ω ^ 2 * ‖(C.greenPi ω)⁻¹ ⟨0, hN⟩ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 := by
  rw [steadyHeatCurrent_eq_integral_transmissionCoeff C hN hm hk hγ hTL hTR, mul_assoc]
  congr 1
  simp_rw [transmissionCoeff_of_B_eq_zero C hN hB, mul_assoc]
  exact integral_const_mul _ _
end Papers.arxiv_2106_12069
