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

public import Papers.arxiv_2106_12069.NEGFCurrent

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Steady-State Site Temperature Profile, Reflection Symmetry, and Factor-of-2 Erratum

This module establishes the nonequilibrium steady-state (NESS) local temperature profile
`Λ_ℓ` along the charged harmonic chain in a perpendicular magnetic field under standard Lean
axioms:

1. **Spectral temperature profile**: `MagneticChain.lambdaProfile` (`Λ_ℓ`), the exact convex
   combination identity `(m / 2) ⟨\dot{x}_ℓ^2 + \dot{y}_ℓ^2⟩_ss = T_L Λ_ℓ + T_R (1 - Λ_ℓ)`
   (`half_m_siteMeanSqVel_eq_lambdaProfile`), and universal bounds `0 ≤ Λ_ℓ ≤ 1`.
2. **Spatial reflection symmetry**: palindromic invariance `green_rev_of_B_symm`, reversal
   relation `Λ_{N-1-ℓ} = 1 - Λ_ℓ` (`lambdaProfile_rev_of_B_symm`, `lambdaProfile_uniform_rev`),
   and exact midpoint value `Λ_ℓ = 1 / 2` for odd-length uniform chains.
3. **Factor-of-2 erratum witness**: `tempProfile_asWritten_counterexample` refuting the literal
   prose factor `m ⟨\dot{x}_ℓ^2 + \dot{y}_ℓ^2⟩` on a positive-parameter chain.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:green_prm}` (Section 3, Subsection "Temperature Profile", lines 451–455, and
  Fig. `\ref{tempfig}`): spectral profile `Λ_ℓ`, convex combination `T_L Λ_ℓ + T_R (1 - Λ_ℓ)`,
  and bulk/midpoint symmetry.

## Formalization Notes

- Temperature profile definition (Section 3, line 452 of `ordered_JStatPV7.tex`): the prose
  writes `T_ℓ = m ⟨\dot{x}_ℓ^2 + \dot{y}_ℓ^2⟩`, missing a factor `1 / 2` from the two transverse
  degrees of freedom; `half_m_siteMeanSqVel_eq_lambdaProfile` establishes the true equipartition
  relation `(m / 2) ⟨\dot{x}_ℓ^2 + \dot{y}_ℓ^2⟩ = T_L Λ_ℓ + T_R (1 - Λ_ℓ)`, and
  `tempProfile_asWritten_counterexample` refutes the literal factor-of-2 expression on a
  positive-parameter chain.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Papers.arxiv_2106_12069

namespace Papers.arxiv_2106_12069

private lemma greenOnePlus_apply_comm' (C : MagneticChain) (ω : ℝ) (i j : Fin C.N) :
    C.greenOnePlus ω i j = C.greenOnePlus ω j i :=
  (congrFun (congrFun (greenOnePlus_transpose C ω) j) i : _)

private lemma greenTwoPlus_apply_comm' (C : MagneticChain) (ω : ℝ) (i j : Fin C.N) :
    C.greenTwoPlus ω i j = C.greenTwoPlus ω j i :=
  (congrFun (congrFun (greenTwoPlus_transpose C ω) j) i : _)

/-- Spectral weight `Λ_ℓ = ∫ (dω / π) m γ ω² (|[G_1^+]_{0,ℓ}|² + |[G_2^+]_{0,ℓ}|²)` for the
steady-state site temperature profile `T_ℓ = T_L Λ_ℓ + T_R (1 - Λ_ℓ)` (guarded at `C.N = 0`). -/
noncomputable def MagneticChain.lambdaProfile (C : MagneticChain) (l : Fin C.N) : ℝ :=
  if hN : 0 < C.N then
    ∫ ω : ℝ, (C.m * C.γ * ω ^ 2 / Real.pi) *
      (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2)
  else 0

/-- Definitional expansion of `MagneticChain.lambdaProfile`. -/
theorem MagneticChain.lambdaProfile_def (C : MagneticChain) (l : Fin C.N) :
    C.lambdaProfile l = if hN : 0 < C.N then
      ∫ ω : ℝ, (C.m * C.γ * ω ^ 2 / Real.pi) *
        (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2)
    else 0 := by rfl

/-- Evaluation of `MagneticChain.lambdaProfile` for any valid site `l : Fin C.N`. -/
@[simp, grind =]
theorem MagneticChain.lambdaProfile_apply (C : MagneticChain) (l : Fin C.N) :
    C.lambdaProfile l =
      ∫ ω : ℝ, (C.m * C.γ * ω ^ 2 / Real.pi) *
        (‖C.greenOnePlus ω ⟨0, l.pos⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, l.pos⟩ l‖ ^ 2) := by
  rw [MagneticChain.lambdaProfile_def]; simp [l.pos]

/-- Evaluation of `MagneticChain.lambdaProfile` using an explicit positivity witness `0 < C.N`. -/
theorem MagneticChain.lambdaProfile_of_pos (C : MagneticChain) (hN : 0 < C.N) (l : Fin C.N) :
    C.lambdaProfile l =
      ∫ ω : ℝ, (C.m * C.γ * ω ^ 2 / Real.pi) *
        (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) := by
  simp

private noncomputable def rightProfileWeight (C : MagneticChain) (hN : 0 < C.N)
    (l : Fin C.N) : ℝ :=
  ∫ ω : ℝ, (C.m * C.γ * ω ^ 2 / Real.pi) *
    (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
      ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)

private lemma half_m_siteMeanSqVel_eq_weights (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) (l : Fin C.N) :
    (C.m / 2) * C.siteMeanSqVel T_L T_R l =
      T_L * C.lambdaProfile l + T_R * rightProfileWeight C hN l := by
  have hIntL := (integrable_green_sq_left C hN hm hk hγ l).const_mul
    (T_L * C.m * C.γ / Real.pi)
  have hIntR := (integrable_green_sq_right C hN hm hk hγ l).const_mul
    (T_R * C.m * C.γ / Real.pi)
  have hEq : (fun ω : ℝ ↦ (C.m / 2) * ((2 * C.γ * ω ^ 2 / Real.pi) *
        (T_L * (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2) +
          T_R * (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)))) =
      fun ω : ℝ ↦ (T_L * C.m * C.γ / Real.pi) * (ω ^ 2 *
          (‖C.greenOnePlus ω ⟨0, hN⟩ l‖ ^ 2 + ‖C.greenTwoPlus ω ⟨0, hN⟩ l‖ ^ 2)) +
        (T_R * C.m * C.γ / Real.pi) * (ω ^ 2 *
          (‖C.greenOnePlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2 +
            ‖C.greenTwoPlus ω ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ l‖ ^ 2)) := by
    ext ω; ring
  rw [siteMeanSqVel_eq_integral_green C hN hm hk hγ hTL hTR l, ← integral_const_mul, hEq,
    integral_add hIntL hIntR, C.lambdaProfile_of_pos hN l, rightProfileWeight,
    ← integral_const_mul, ← integral_const_mul]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_) <;> ring

/-- Corrected convex-combination site temperature profile (Section 3, line 454):
`(C.m / 2) * C.siteMeanSqVel T_L T_R l = T_L * Λ_ℓ + T_R * (1 - Λ_ℓ)`. -/
theorem half_m_siteMeanSqVel_eq_lambdaProfile (C : MagneticChain) (hN : 0 < C.N)
    (hm : 0 < C.m) (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L)
    (hTR : 0 ≤ T_R) (l : Fin C.N) :
    (C.m / 2) * C.siteMeanSqVel T_L T_R l =
      T_L * C.lambdaProfile l + T_R * (1 - C.lambdaProfile l) := by
  have h11 := half_m_siteMeanSqVel_eq_weights C hN hm hk hγ zero_le_one zero_le_one l
  rw [C.siteMeanSqVel_eq_gibbs hN hm hk hγ zero_le_one l,
    show (C.m / 2) * (2 * 1 / C.m) = 1 by field_simp [hm.ne'], one_mul, one_mul] at h11
  have hR : rightProfileWeight C hN l = 1 - C.lambdaProfile l := by linarith
  rw [half_m_siteMeanSqVel_eq_weights C hN hm hk hγ hTL hTR l, hR]

/-- Nonnegativity `0 ≤ C.lambdaProfile l` for `0 < C.m` and `0 < C.γ`. -/
theorem lambdaProfile_nonneg (C : MagneticChain) (hm : 0 < C.m) (hγ : 0 < C.γ)
    (l : Fin C.N) : 0 ≤ C.lambdaProfile l := by
  rw [C.lambdaProfile_of_pos l.pos l]
  exact integral_nonneg fun ω ↦ by positivity

/-- Upper bound `C.lambdaProfile l ≤ 1` for `0 < C.m`, `0 < C.k`, and `0 < C.γ`. -/
theorem lambdaProfile_le_one (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k)
    (hγ : 0 < C.γ) (l : Fin C.N) : C.lambdaProfile l ≤ 1 := by
  have hN := l.pos
  have h11 := half_m_siteMeanSqVel_eq_weights C hN hm hk hγ zero_le_one zero_le_one l
  rw [C.siteMeanSqVel_eq_gibbs hN hm hk hγ zero_le_one l,
    show (C.m / 2) * (2 * 1 / C.m) = 1 by field_simp [hm.ne'], one_mul, one_mul] at h11
  have hRnn : 0 ≤ rightProfileWeight C hN l := integral_nonneg fun ω ↦ by positivity
  linarith

private def revSitePerm (N : ℕ) : Equiv.Perm (Fin N) where
  toFun i := ⟨N - 1 - i.1, by omega⟩
  invFun i := ⟨N - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private lemma revSitePerm_apply (N : ℕ) (i : Fin N) :
    revSitePerm N i = ⟨N - 1 - i.1, by omega⟩ := rfl

private lemma green_reindex_rev (C : MagneticChain) (ω : ℝ)
    (hB : ∀ i : Fin C.N, C.B ⟨C.N - 1 - i.1, by omega⟩ = C.B i) :
    let σ := revSitePerm C.N
    Matrix.reindex (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) (C.tildeG ω) = C.tildeG ω := by
  intro σ
  have hSig : σ.symm = σ := rfl
  have hBoundary : ∀ i : Fin C.N, boundaryCoeff C.bc C.N (σ i) = boundaryCoeff C.bc C.N i := by
    intro i; cases C.bc with
    | fixed => simp
    | free =>
      dsimp only [σ]
      simp only [boundaryCoeff_free, revSitePerm_apply]
      have h0 : (C.N - 1 - i.1 = 0) ↔ i.1 + 1 = C.N := by omega
      have h1 : (C.N - 1 - i.1 + 1 = C.N) ↔ i.1 = 0 := by omega
      simp only [h0, h1]
      ring
  have hStiff : Matrix.reindex σ σ (stiffnessMatrix C.bc C.N C.k) =
      stiffnessMatrix C.bc C.N C.k := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hSig, stiffnessMatrix_apply,
      hBoundary]
    have hEq : (σ i = σ j) ↔ i = j := σ.injective.eq_iff
    have h1 : ((σ i).1 + 1 = (σ j).1) ↔ j.1 + 1 = i.1 := by
      dsimp only [σ]; simp only [revSitePerm_apply]; omega
    have h2 : ((σ j).1 + 1 = (σ i).1) ↔ i.1 + 1 = j.1 := by
      dsimp only [σ]; simp only [revSitePerm_apply]; omega
    simp only [hEq, h1, h2]
    by_cases hij : i = j
    · simp [hij]
    · by_cases ha : i.1 + 1 = j.1 <;> by_cases hb : j.1 + 1 = i.1 <;>
        simp [hij, ha, hb]
  have hDamp : Matrix.reindex σ σ (bathDampingMatrix C.N C.γ) = bathDampingMatrix C.N C.γ := by
    ext i j
    by_cases hN : 0 < C.N
    · have hσ0 : σ ⟨0, hN⟩ = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        ext; dsimp only [σ]; simp [revSitePerm_apply]
      have hσN : σ ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ = ⟨0, hN⟩ := by
        ext; dsimp only [σ]; simp only [revSitePerm_apply]; omega
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hSig, bathDampingMatrix_apply,
        hN, dite_true]
      have hi0 : (σ i = ⟨0, hN⟩) ↔ i = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        rw [← hσN, σ.injective.eq_iff]
      have hj0 : (σ j = ⟨0, hN⟩) ↔ j = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
        rw [← hσN, σ.injective.eq_iff]
      have hiN : (σ i = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩) ↔ i = ⟨0, hN⟩ := by
        rw [← hσ0, σ.injective.eq_iff]
      have hjN : (σ j = ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩) ↔ j = ⟨0, hN⟩ := by
        rw [← hσ0, σ.injective.eq_iff]
      simp only [hi0, hj0, hiN, hjN, add_comm]
    · exact absurd i.pos hN
  have hMag : Matrix.reindex σ σ (magneticCouplingMatrix C) = magneticCouplingMatrix C := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hSig, magneticCouplingMatrix_apply,
      σ.injective.eq_iff]
    by_cases hij : i = j
    · subst hij; simp [σ, revSitePerm_apply, hB i]
    · simp [hij]
  have hPi : Matrix.reindex σ σ (C.greenPi ω) = C.greenPi ω := by
    ext i j
    have hS := congrFun (congrFun hStiff i) j
    have hD := congrFun (congrFun hDamp i) j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hSig] at hS hD ⊢
    simp only [MagneticChain.greenPi_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, smul_eq_mul, σ.injective.eq_iff, hS, hD]
  have hK : Matrix.reindex σ σ (C.greenK ω) = C.greenK ω := by
    ext i j
    have hM := congrFun (congrFun hMag i) j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hSig] at hM ⊢
    simp only [MagneticChain.greenK_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hM]
  have hInv : Matrix.reindex (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) (C.tildeGInv ω) =
      C.tildeGInv ω := by
    ext (i | i) (j | j)
    · simpa [C.tildeGInv_def] using congrFun (congrFun hPi i) j
    · simpa [C.tildeGInv_def] using congrFun (congrFun hK i) j
    · simpa [C.tildeGInv_def] using congrArg Neg.neg (congrFun (congrFun hK i) j)
    · simpa [C.tildeGInv_def] using congrFun (congrFun hPi i) j
  rw [C.tildeG_def, ← Matrix.inv_reindex, hInv]

/-- Spatial reflection invariance of `G_1^+(ω)` and `G_2^+(ω)` under palindromic `B`. -/
theorem green_rev_of_B_symm (C : MagneticChain) (ω : ℝ)
    (hB : ∀ i : Fin C.N, C.B ⟨C.N - 1 - i.1, by omega⟩ = C.B i) (i j : Fin C.N) :
    C.greenOnePlus ω ⟨C.N - 1 - i.1, by omega⟩ ⟨C.N - 1 - j.1, by omega⟩ =
        C.greenOnePlus ω i j ∧
      C.greenTwoPlus ω ⟨C.N - 1 - i.1, by omega⟩ ⟨C.N - 1 - j.1, by omega⟩ =
        C.greenTwoPlus ω i j := by
  have h := green_reindex_rev C ω hB
  have h1 := congrFun (congrFun h (.inl (revSitePerm C.N i))) (.inl (revSitePerm C.N j))
  have h2 := congrFun (congrFun h (.inl (revSitePerm C.N i))) (.inr (revSitePerm C.N j))
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply] at h1 h2
  simp only [revSitePerm_apply, MagneticChain.greenOnePlus_apply,
    MagneticChain.greenTwoPlus_apply] at h1 h2 ⊢
  exact ⟨h1.symm, h2.symm⟩

/-- Spatial reflection symmetry `Λ_{N-1-ℓ} = 1 - Λ_ℓ` for chains with reflection-symmetric
magnetic field `B_{N-1-i} = B_i`. -/
theorem lambdaProfile_rev_of_B_symm (C : MagneticChain) (hm : 0 < C.m) (hk : 0 < C.k)
    (hγ : 0 < C.γ) (hB : ∀ i : Fin C.N, C.B ⟨C.N - 1 - i.1, by omega⟩ = C.B i)
    (l : Fin C.N) :
    C.lambdaProfile ⟨C.N - 1 - l.1, by omega⟩ = 1 - C.lambdaProfile l := by
  have hN := l.pos
  have h11 := half_m_siteMeanSqVel_eq_weights C hN hm hk hγ zero_le_one zero_le_one l
  rw [C.siteMeanSqVel_eq_gibbs hN hm hk hγ zero_le_one l,
    show (C.m / 2) * (2 * 1 / C.m) = 1 by field_simp [hm.ne'], one_mul, one_mul] at h11
  have hR : rightProfileWeight C hN l = C.lambdaProfile ⟨C.N - 1 - l.1, by omega⟩ := by
    rw [rightProfileWeight, C.lambdaProfile_of_pos hN]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0rev : (⟨C.N - 1 - 0, by omega⟩ : Fin C.N) =
        ⟨C.N - 1, Nat.sub_lt hN zero_lt_one⟩ := Fin.ext rfl
    have hSymm := green_rev_of_B_symm C ω hB ⟨0, hN⟩ ⟨C.N - 1 - l.1, by omega⟩
    rw [h0rev, show (⟨C.N - 1 - (⟨C.N - 1 - l.1, by omega⟩ : Fin C.N).1, by omega⟩ : Fin C.N) =
        l from Fin.ext (by dsimp; omega)] at hSymm
    dsimp only
    rw [hSymm.1, hSymm.2]
  linarith

/-- Spatial reflection symmetry `Λ_{N-1-ℓ} = 1 - Λ_ℓ` for uniform chains. -/
theorem lambdaProfile_uniform_rev (N : ℕ) {m k e γ : ℝ} (B : ℝ) (bc : ChainBoundary)
    (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ) (l : Fin N) :
    let C := MagneticChain.uniform N m k e γ B bc
    C.lambdaProfile (⟨N - 1 - l.1, by omega⟩ : Fin N) = 1 - C.lambdaProfile l :=
  lambdaProfile_rev_of_B_symm (MagneticChain.uniform N m k e γ B bc) hm hk hγ (fun _ ↦ rfl) l

/-- Exact midpoint temperature weight `Λ_ℓ = 1 / 2` for an odd-length uniform chain when
`2 * ℓ + 1 = N`. -/
theorem lambdaProfile_uniform_midpoint (N : ℕ) {m k e γ : ℝ} (B : ℝ) (bc : ChainBoundary)
    (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ) (l : Fin N) (hl : 2 * l.1 + 1 = N) :
    (MagneticChain.uniform N m k e γ B bc).lambdaProfile l = 1 / 2 := by
  have hRev := lambdaProfile_uniform_rev N (e := e) B bc hm hk hγ l
  have hMid : (⟨N - 1 - l.1, by omega⟩ : Fin N) = l := Fin.ext (by dsimp; omega)
  dsimp only at hRev
  rw [hMid] at hRev
  linarith

/-- Counterexample refuting the literal factor-of-2 temperature profile definition
`T_ℓ = m ⟨\dot{x}_ℓ^2 + \dot{y}_ℓ^2⟩` (line 452 of `ordered_JStatPV7.tex`) on the
positive-parameter chain `MagneticChain.uniform 2 1 1 1 1 1 .fixed` at `T_L = 1, T_R = 1`
(where `LHS = 2` and `RHS = 1`). -/
theorem tempProfile_asWritten_counterexample :
    let C := MagneticChain.uniform 2 1 1 1 1 1 .fixed
    C.m * C.siteMeanSqVel 1 1 ⟨0, by decide⟩ ≠
      1 * C.lambdaProfile ⟨0, by decide⟩ + 1 * (1 - C.lambdaProfile ⟨0, by decide⟩) := by
  intro C hBad
  have hGibbs : C.siteMeanSqVel 1 1 ⟨0, by decide⟩ = 2 := by
    simpa [C] using C.siteMeanSqVel_eq_gibbs (by decide) zero_lt_one zero_lt_one zero_lt_one
      zero_le_one ⟨0, by decide⟩
  rw [hGibbs, show C.m = 1 from rfl] at hBad
  linarith

end Papers.arxiv_2106_12069
