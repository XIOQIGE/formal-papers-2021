module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07403.FourierCentered

import Mathlib.Algebra.BigOperators.Fin

/-!
# Higher-Order Centered Finite Differences and the θ-Method

This module formalizes Section 4 (`` and Section 4.1 ``)
of Yiannis Hadjimichael, David I. Ketcheson, and Lajos Lóczi, *Positivity preservation of implicit
discretizations of the advection equation* (`arXiv:2105.07403v1`), covering general skew-symmetric
explicit-Euler impossibility, the shared even-grid negativity engine, and general `(2p + 1)`-point
centered finite-difference stencils (with 4th- and 6th-order specializations) coupled with the
`θ`-method in time, under standard Lean axioms.

## Main declarations

- **General skew-symmetric semi-discretizations & `θ = 0`**:
  `not_isMetzler_of_transpose_eq_neg`, `not_isSemiDiscretePosPreserving_of_transpose_eq_neg`,
  `exists_entry_lt_zero_one_add_smul_of_transpose_eq_neg`,
  `not_isEntrywiseNonneg_one_add_smul_of_transpose_eq_neg`,
  `not_isEntrywiseNonneg_thetaStepMatrix_zero_of_transpose_eq_neg`.
- **Shared even-grid negativity engine**:
  `fourierAngle_neg_eq_sub`, `fourierAngle_sub_from_half`, `modePairSummand`,
  `two_mul_half_sum_eq_sum_pairs`, `thetaStepMatrix_firstRow_last_eq_sum_trig`,
  `thetaStepMatrix_last_eq_half_sum_of_even`, `thetaStepMatrix_last_eq_quarter_sum_of_even`,
  `mode_pair_rational_add_eq`, `exists_cfl_thetaStepMatrix_last_lt_zero_of_even`,
  `exists_cfl_exists_thetaStepMatrix_lt_zero_of_even`,
  `thetaStepMatrix_last_lt_zero_of_even_of_disc_lt`,
  `not_isEntrywiseNonneg_thetaStepMatrix_of_even_of_disc_lt`.
- **Higher-order centered finite differences**:
  `centeredDiffFirstRow`, `centeredDiffStencilMatrix`, `centeredDiffStencilThetaMatrix`,
  `centeredDiffSymbol`, `centeredDiffStencilMatrix_two_eq`, `transpose_centeredDiffStencilMatrix`,
  `not_isMetzler_centeredDiffStencilMatrix`, `rowCirculantEigenvalues_centeredDiffFirstRow`,
  `centeredDiffStencilTheta_firstRow_eq_sum_trig`, `centeredDiff4Coeffs`, `centeredDiff4Matrix`,
  `centeredDiff4ThetaMatrix`, `centeredDiff6Coeffs`, `centeredDiff6Matrix`,
  `centeredDiff6ThetaMatrix`, `centeredDiffSymbol_four_eq`, `centeredDiffSymbol_four_pos`,
  `centeredDiffSymbol_six_eq`, `centeredDiffSymbol_six_pos`,
  `exists_cfl_centeredDiff4ThetaMatrix_last_lt_zero_of_even`,
  `exists_cfl_exists_centeredDiff4ThetaMatrix_lt_zero_of_even`,
  `exists_cfl_forall_not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_even`,
  `exists_cfl_exists_centeredDiff6ThetaMatrix_lt_zero_of_even`,
  `exists_cfl_forall_not_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_of_even`,
  `centeredDiff4ThetaMatrix_last_lt_zero_small_even`,
  `not_isEntrywiseNonneg_centeredDiff4ThetaMatrix_small_even`,
  `not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_small_even`,
  `centeredDiff6ThetaMatrix_last_lt_zero_small_even`,
  `not_isEntrywiseNonneg_centeredDiff6ThetaMatrix_small_even`,
  `not_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_small_even`,
  `tendsto_centeredDiffStencilTheta_zero_zero_atTop`,
  `tendsto_centeredDiffStencilTheta_firstRow_atTop`,
  `exists_cfl_forall_isEntrywiseNonneg_centeredDiffStencilTheta_of_odd`,
  `exists_cfl_forall_isEntrywiseNonneg_centeredDiff4ThetaMatrix_of_odd`,
  `exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_odd`,
  `exists_cfl_forall_isEntrywiseNonneg_centeredDiff6ThetaMatrix_of_odd`,
  `exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_of_odd`,
  `exists_centeredDiff4ThetaMatrix_isEntrywiseNonneg_witness`.

## Source correspondence

- Section 4 (``, `positivity.tex`, lines 1349–1367):
  semi-discrete non-positivity and explicit-Euler (`θ = 0`) remark.
- Section 4.1 (``, lines 1371–1566):
  ``, ``, symbolic `m ∈ {6, 8, 10}` and `m ∈ {8, 10}` claims,
  Proposition 1 (``), ``, ``,
  Remark 15 (``), and Case 2 odd-`m` asymptotics.
- Section 4.2 (``) continues in `Papers.arxiv_2105_07403.SpectralCollocation`.

## Formalization Notes

None.
-/

public section

open Filter Fin.NatCast
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2105_07403

/-! ### 1. General skew-symmetric semi-discretizations and explicit-Euler non-positivity -/

private lemma exists_offDiag_lt_zero_of_transpose_eq_neg {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) :
    ∃ i j : Fin m, i ≠ j ∧ L i j < 0 := by
  rcases hoff with ⟨i, j, hij, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hij, hlt⟩
  · refine ⟨j, i, hij.symm, ?_⟩
    have hji : L j i = -L i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew i) j
    linarith

/-- Any skew-symmetric real matrix with at least one nonzero off-diagonal entry fails to be
Metzler. -/
theorem not_isMetzler_of_transpose_eq_neg {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hskew : Lᵀ = -L) (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) : ¬ L.IsMetzler := by
  intro hM; rcases exists_offDiag_lt_zero_of_transpose_eq_neg hskew hoff with ⟨i, j, hij, hlt⟩
  linarith [hM.offDiag hij]

/-- For `a > 0` and `Δx > 0`, any skew-symmetric spatial semi-discretization `L` with a nonzero
off-diagonal entry is not positivity preserving. -/
theorem not_isSemiDiscretePosPreserving_of_transpose_eq_neg {m : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hskew : Lᵀ = -L)
    (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) {a Δx : ℝ} (ha : 0 < a) (hΔx : 0 < Δx) :
    ¬ IsSemiDiscretePosPreserving a Δx L := by
  rw [isSemiDiscretePosPreserving_iff_isMetzler ha hΔx]
  exact not_isMetzler_of_transpose_eq_neg hskew hoff

/-- Explicit forward-Euler step `I + ν L` (`ν > 0`) has a strictly negative off-diagonal entry for
any skew-symmetric `L` with a nonzero off-diagonal entry. -/
theorem exists_entry_lt_zero_one_add_smul_of_transpose_eq_neg {m : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hskew : Lᵀ = -L)
    (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) {ν : ℝ} (hν : 0 < ν) :
    ∃ i j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) + ν • L) i j < 0 := by
  rcases exists_offDiag_lt_zero_of_transpose_eq_neg hskew hoff with ⟨i, j, hij, hlt⟩
  refine ⟨i, j, ?_⟩
  simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hν hlt

/-- Explicit forward-Euler step `I + ν L` (`ν > 0`) is never entrywise non-negative for a
skew-symmetric `L` with a nonzero off-diagonal entry. -/
theorem not_isEntrywiseNonneg_one_add_smul_of_transpose_eq_neg {m : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hskew : Lᵀ = -L)
    (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) {ν : ℝ} (hν : 0 < ν) :
    ¬ ((1 : Matrix (Fin m) (Fin m) ℝ) + ν • L).IsEntrywiseNonneg := by
  intro hM
  rcases exists_entry_lt_zero_one_add_smul_of_transpose_eq_neg hskew hoff hν with ⟨i, j, hlt⟩
  linarith [hM.apply i j]

/-- At `θ = 0` (explicit Euler), `thetaStepMatrix L 0 ν` is never entrywise non-negative for
`ν > 0` when `L` is skew-symmetric with a nonzero off-diagonal entry. -/
theorem not_isEntrywiseNonneg_thetaStepMatrix_zero_of_transpose_eq_neg {m : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} (hskew : Lᵀ = -L)
    (hoff : ∃ i j : Fin m, i ≠ j ∧ L i j ≠ 0) {ν : ℝ} (hν : 0 < ν) :
    ¬ (thetaStepMatrix L 0 ν).IsEntrywiseNonneg := by
  rw [thetaStepMatrix_theta_zero]
  exact not_isEntrywiseNonneg_one_add_smul_of_transpose_eq_neg hskew hoff hν

/-! ### 2. Shared even-grid negativity engine -/

/-- General wrap-around trigonometric formula for the last first-row entry `M_{0, m - 1}` of
`thetaStepMatrix (rowCirculant c) θ ν` (`m ≥ 2`). -/
theorem thetaStepMatrix_firstRow_last_eq_sum_trig {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (θ ν : ℝ) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 ⟨m - 1, by omega⟩ =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (lam ℓ) ^ 2) * Real.cos (fourierAngle m ℓ) -
            ν * lam ℓ * Real.sin (fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (lam ℓ) ^ 2)) := by
  rw [thetaStepMatrix_firstRow_eq_sum_trig hskew heig θ ν ⟨m - 1, by omega⟩]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp; rw [cos_pred_mul_fourierAngle (by omega), sin_pred_mul_fourierAngle (by omega)]; ring

/-- Reflection identity `ξ_{-ℓ} = 2π - ξ_ℓ` for any nonzero discrete Fourier mode `ℓ ≠ 0`. -/
lemma fourierAngle_neg_eq_sub {m : ℕ} [NeZero m] {ℓ : Fin m} (hℓ0 : (ℓ : ℕ) ≠ 0) :
    fourierAngle m (-ℓ) = 2 * Real.pi - fourierAngle m ℓ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hneg_val : ((-ℓ : Fin m) : ℕ) = m - (ℓ : ℕ) := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := ℓ.isLt; omega)]
  rw [fourierAngle_apply, fourierAngle_apply, hneg_val, Nat.cast_sub (by have := ℓ.isLt; omega)]
  field_simp [hm_ne]

private lemma cos_fourierAngle_neg_local {m : ℕ} [NeZero m] (ℓ : Fin m) :
    Real.cos (fourierAngle m (-ℓ)) = Real.cos (fourierAngle m ℓ) := by
  by_cases hℓ0 : (ℓ : ℕ) = 0
  · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero]
  · rw [fourierAngle_neg_eq_sub hℓ0,
      show 2 * Real.pi - fourierAngle m ℓ = (1 : ℕ) * (2 * Real.pi) - fourierAngle m ℓ by simp,
      Real.cos_nat_mul_two_pi_sub]

private lemma sin_fourierAngle_neg_local {m : ℕ} [NeZero m] (ℓ : Fin m) :
    Real.sin (fourierAngle m (-ℓ)) = -Real.sin (fourierAngle m ℓ) := by
  by_cases hℓ0 : (ℓ : ℕ) = 0
  · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero, fourierAngle_zero, Real.sin_zero, neg_zero]
  · rw [fourierAngle_neg_eq_sub hℓ0,
      show 2 * Real.pi - fourierAngle m ℓ = (1 : ℕ) * (2 * Real.pi) - fourierAngle m ℓ by simp,
      Real.sin_nat_mul_two_pi_sub]

private lemma sum_Ico_reflect_sub {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b M : ℕ}
    (hab : a ≤ b) (hbM : b ≤ M) :
    ∑ s ∈ Finset.Ico a b, f s = ∑ r ∈ Finset.Ico (M + 1 - b) (M + 1 - a), f (M - r) :=
  Finset.sum_bij (fun s _ ↦ M - s)
    (fun s hs ↦ by have := Finset.mem_Ico.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
    (fun r hr ↦ ⟨M - r, by
      have := Finset.mem_Ico.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by have := Finset.mem_Ico.mp hr; omega⟩)
    (fun s hs ↦ by have := Finset.mem_Ico.mp hs; congr 1; omega)

private lemma sum_fin_even_eq_two_mul_sum_Ico {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    {f : Fin m → ℝ} (hf0 : f 0 = 0) (hf_half : f (↑(m / 2) : Fin m) = 0)
    (hf_symm : ∀ ℓ : Fin m, f (-ℓ) = f ℓ) :
    (∑ ℓ : Fin m, f ℓ) = 2 * ∑ r ∈ Finset.Ico 1 (m / 2), f (↑r : Fin m) := by
  rcases heven with ⟨q, hq⟩
  set g : ℕ → ℝ := fun r ↦ f (↑r : Fin m)
  have hfin_eq : (∑ ℓ : Fin m, f ℓ) = ∑ r ∈ Finset.Ico 0 m, g r :=
    Finset.sum_bij (fun ℓ _ ↦ (ℓ : ℕ))
      (fun ℓ _ ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, ℓ.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨(↑r : Fin m), Finset.mem_univ _,
        by rw [Fin.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hr).2]⟩)
      (fun ℓ _ ↦ by dsimp [g]; congr 1; ext; simp)
  rw [hfin_eq, ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 1) (by omega : 1 ≤ m),
    ← Finset.sum_Ico_consecutive g (by omega : 1 ≤ m / 2) (by omega : m / 2 ≤ m),
    ← Finset.sum_Ico_consecutive g (by omega : m / 2 ≤ m / 2 + 1) (by omega : m / 2 + 1 ≤ m),
    Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
  have hg2 : ∑ s ∈ Finset.Ico (m / 2 + 1) m, g s = ∑ r ∈ Finset.Ico 1 (m / 2), g r := by
    rw [sum_Ico_reflect_sub g (M := m) (by omega) (by omega),
      show m + 1 - m = 1 by omega, show m + 1 - (m / 2 + 1) = m / 2 by omega]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r < m / 2 := (Finset.mem_Ico.mp hr).2
    have hneg_eq : (-(↑r : Fin m)) = (↑(m - r) : Fin m) := by
      apply Fin.ext
      rw [Fin.val_neg', Fin.val_natCast, Fin.val_natCast,
        Nat.mod_eq_of_lt (show r < m by omega), Nat.mod_eq_of_lt (show m - r < m by omega)]
    change f (↑(m - r) : Fin m) = f (↑r : Fin m)
    rw [← hneg_eq, hf_symm]
  have hg0 : g 0 = 0 := by simpa [g] using hf0
  rw [hg0, show g (m / 2) = 0 from hf_half, hg2]; dsimp [g]; ring

/-- **Half-spectrum identity for `M_{0, m - 1}` (`m ≥ 4` even)**: folds the discrete Fourier sum
onto positive interior modes `1 ≤ r < m / 2` using cosine orthogonality and odd eigenvalue
symmetry. -/
theorem thetaStepMatrix_last_eq_half_sum_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ) (θ ν : ℝ) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 ⟨m - 1, by omega⟩ =
      -(2 * ν / (m : ℝ)) * ∑ r ∈ Finset.Ico 1 (m / 2),
        (lam (↑r : Fin m) *
            (Real.sin (fourierAngle m (↑r : Fin m)) +
              θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
          (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2) := by
  rw [thetaStepMatrix_firstRow_last_eq_sum_trig (by omega) hskew heig θ ν]
  have hcos0 : (∑ ℓ : Fin m, Real.cos (fourierAngle m ℓ)) = 0 := by
    simpa using sum_cos_mul_fourierAngle_eq_zero (m := m) (j := 1) le_rfl (by omega)
  set term : Fin m → ℝ := fun ℓ ↦
    (lam ℓ * (Real.sin (fourierAngle m ℓ) + θ * ν * lam ℓ * Real.cos (fourierAngle m ℓ))) /
      (1 + θ ^ 2 * ν ^ 2 * (lam ℓ) ^ 2)
  have hsub :
      (∑ ℓ : Fin m,
          (((1 - θ * (1 - θ) * ν ^ 2 * (lam ℓ) ^ 2) * Real.cos (fourierAngle m ℓ) -
              ν * lam ℓ * Real.sin (fourierAngle m ℓ)) /
            (1 + θ ^ 2 * ν ^ 2 * (lam ℓ) ^ 2))) = -ν * ∑ ℓ : Fin m, term ℓ := by
    calc
      _ = (∑ ℓ : Fin m,
            (((1 - θ * (1 - θ) * ν ^ 2 * (lam ℓ) ^ 2) * Real.cos (fourierAngle m ℓ) -
                ν * lam ℓ * Real.sin (fourierAngle m ℓ)) /
              (1 + θ ^ 2 * ν ^ 2 * (lam ℓ) ^ 2))) -
            ∑ ℓ : Fin m, Real.cos (fourierAngle m ℓ) := by rw [hcos0, sub_zero]
      _ = ∑ ℓ : Fin m, (-ν * term ℓ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hd : 1 + θ ^ 2 * ν ^ 2 * (lam ℓ) ^ 2 ≠ 0 := by positivity
          dsimp [term]; field_simp [hd]; ring
      _ = -ν * ∑ ℓ : Fin m, term ℓ := by rw [← Finset.mul_sum]
  have hfold := sum_fin_even_eq_two_mul_sum_Ico hm heven
    (f := term) (by simp [term, hlam0]) (by simp [term, hlam_half])
    (fun ℓ ↦ by
      dsimp [term]; rw [hlam_neg, sin_fourierAngle_neg_local, cos_fourierAngle_neg_local]; ring)
  rw [hsub, hfold]; ring

/-- Half-period reflection `ξ_{m / 2 - r} = π - ξ_r` for even grid sizes `m ≥ 4` and
`r ≤ m / 2`. -/
lemma fourierAngle_sub_from_half {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    (r : ℕ) (hr : r ≤ m / 2) :
    fourierAngle m (↑(m / 2 - r) : Fin m) = Real.pi - fourierAngle m (↑r : Fin m) := by
  rcases heven with ⟨q, hq⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierAngle_apply, fourierAngle_apply, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.cast_sub hr,
    show m / 2 = q by omega, show (m : ℝ) = 2 * (q : ℝ) by rw [hq]; push_cast; ring]
  field_simp [hq_ne]

/-- **Quarter-spectrum paired representation (`m % 4 = 0` vs `m % 4 = 2`)** for `M_{0, m - 1}`
when `m ≥ 4` is even. -/
theorem thetaStepMatrix_last_eq_quarter_sum_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ) (θ ν : ℝ) :
    let F : ℕ → ℝ := fun r ↦
      (lam (↑r : Fin m) *
          (Real.sin (fourierAngle m (↑r : Fin m)) +
            θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
        (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2)
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 ⟨m - 1, by omega⟩ =
      if m % 4 = 0 then
        -(2 * ν * lam (↑(m / 4) : Fin m)) /
            ((m : ℝ) * (1 + θ ^ 2 * ν ^ 2 * (lam (↑(m / 4) : Fin m)) ^ 2)) -
          (2 * ν / (m : ℝ)) * ∑ r ∈ Finset.Ico 1 (m / 4), (F r + F (m / 2 - r))
      else
        -(2 * ν / (m : ℝ)) * ∑ r ∈ Finset.Ico 1 ((m + 2) / 4), (F r + F (m / 2 - r)) := by
  intro F
  rw [thetaStepMatrix_last_eq_half_sum_of_even hm heven hskew heig hlam0 hlam_half hlam_neg θ ν]
  change -(2 * ν / (m : ℝ)) * ∑ r ∈ Finset.Ico 1 (m / 2), F r = _
  rcases heven with ⟨q, hq⟩
  by_cases hm4 : m % 4 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm4 h]
    rw [← Finset.sum_Ico_consecutive F (by omega : 1 ≤ m / 4) (by omega : m / 4 ≤ m / 2),
      ← Finset.sum_Ico_consecutive F (by omega : m / 4 ≤ m / 4 + 1)
        (by omega : m / 4 + 1 ≤ m / 2), Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hupper : ∑ s ∈ Finset.Ico (m / 4 + 1) (m / 2), F s =
        ∑ r ∈ Finset.Ico 1 (m / 4), F (m / 2 - r) := by
      rw [sum_Ico_reflect_sub F (M := m / 2) (by omega) (by omega),
        show m / 2 + 1 - m / 2 = 1 by omega, show m / 2 + 1 - (m / 4 + 1) = m / 4 by omega]
    have hmid_angle : fourierAngle m (↑(m / 4) : Fin m) = Real.pi / 2 := by
      have hk_ne : ((m / 4 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_mul : (m : ℝ) = 4 * ((m / 4 : ℕ) : ℝ) := by
        exact_mod_cast (show m = 4 * (m / 4) by omega)
      rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), hm_mul]
      field_simp [hk_ne]; norm_num
    have hmid : F (m / 4) =
        lam (↑(m / 4) : Fin m) / (1 + θ ^ 2 * ν ^ 2 * (lam (↑(m / 4) : Fin m)) ^ 2) := by
      dsimp [F]; rw [hmid_angle, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hupper, hmid, ← add_assoc, add_comm _ (lam (↑(m / 4) : Fin m) / _), add_assoc,
      ← Finset.sum_add_distrib]
    field_simp [hm_ne]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm4]
    rw [← Finset.sum_Ico_consecutive F (by omega : 1 ≤ (m + 2) / 4)
        (by omega : (m + 2) / 4 ≤ m / 2),
      sum_Ico_reflect_sub F (a := (m + 2) / 4) (b := m / 2) (M := m / 2) (by omega) le_rfl,
      show m / 2 + 1 - m / 2 = 1 by omega,
      show m / 2 + 1 - (m + 2) / 4 = (m + 2) / 4 by omega, ← Finset.sum_add_distrib]

/-- Algebraic factorization of a reflected pair `(ξ_r, π - ξ_r)` of mode summands in both the
linear-shift form and the quadratic-in-`t` form. -/
theorem mode_pair_rational_add_eq (a b s c t : ℝ) :
    a * (s + t * a * c) / (1 + t ^ 2 * a ^ 2) + b * (s - t * b * c) / (1 + t ^ 2 * b ^ 2) =
      ((a + b) * (s + t * a * c + t * b * (t * a * s - c))) /
        ((1 + t ^ 2 * a ^ 2) * (1 + t ^ 2 * b ^ 2)) ∧
    ((a + b) * (s + t * a * c + t * b * (t * a * s - c))) /
        ((1 + t ^ 2 * a ^ 2) * (1 + t ^ 2 * b ^ 2)) =
      ((a + b) * ((a * b * s) * t ^ 2 + (a - b) * c * t + s)) /
        ((1 + t ^ 2 * a ^ 2) * (1 + t ^ 2 * b ^ 2)) := by
  have ha : 1 + t ^ 2 * a ^ 2 ≠ 0 := by positivity
  have hb : 1 + t ^ 2 * b ^ 2 ≠ 0 := by positivity
  exact ⟨by rw [div_add_div _ _ ha hb]; congr 1; ring, by congr 2; ring⟩

/-- Combined pair summand for modes `(r, m / 2 - r)`. -/
noncomputable def modePairSummand (m : ℕ) [NeZero m] (lam : Fin m → ℝ) (t : ℝ)
    (r : ℕ) : ℝ :=
  ((lam (↑r : Fin m) + lam (↑(m / 2 - r) : Fin m)) *
      ((lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) *
          Real.sin (fourierAngle m (↑r : Fin m))) * t ^ 2 +
        (lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) *
          Real.cos (fourierAngle m (↑r : Fin m)) * t +
        Real.sin (fourierAngle m (↑r : Fin m)))) /
    ((1 + t ^ 2 * (lam (↑r : Fin m)) ^ 2) * (1 + t ^ 2 * (lam (↑(m / 2 - r) : Fin m)) ^ 2))

/-- Definitional expansion of `modePairSummand`. -/
theorem modePairSummand_def (m : ℕ) [NeZero m] (lam : Fin m → ℝ) (t : ℝ) (r : ℕ) :
    modePairSummand m lam t r =
      ((lam (↑r : Fin m) + lam (↑(m / 2 - r) : Fin m)) *
          ((lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) *
              Real.sin (fourierAngle m (↑r : Fin m))) * t ^ 2 +
            (lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) *
              Real.cos (fourierAngle m (↑r : Fin m)) * t +
            Real.sin (fourierAngle m (↑r : Fin m)))) /
        ((1 + t ^ 2 * (lam (↑r : Fin m)) ^ 2) *
          (1 + t ^ 2 * (lam (↑(m / 2 - r) : Fin m)) ^ 2)) := by rfl

/-- Pointwise evaluation of `modePairSummand`. -/
@[simp, grind =]
theorem modePairSummand_apply (m : ℕ) [NeZero m] (lam : Fin m → ℝ) (t : ℝ) (r : ℕ) :
    modePairSummand m lam t r =
      ((lam (↑r : Fin m) + lam (↑(m / 2 - r) : Fin m)) *
          ((lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) *
              Real.sin (fourierAngle m (↑r : Fin m))) * t ^ 2 +
            (lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) *
              Real.cos (fourierAngle m (↑r : Fin m)) * t +
            Real.sin (fourierAngle m (↑r : Fin m)))) /
        ((1 + t ^ 2 * (lam (↑r : Fin m)) ^ 2) *
          (1 + t ^ 2 * (lam (↑(m / 2 - r) : Fin m)) ^ 2)) := by rfl

/-- Doubling the half-spectrum mode sum on `1 ≤ r < m / 2` pairs each mode `r` with `m / 2 - r`
via `modePairSummand`. -/
lemma two_mul_half_sum_eq_sum_pairs {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    (lam : Fin m → ℝ) (θ ν : ℝ) :
    2 * (∑ r ∈ Finset.Ico 1 (m / 2),
        (lam (↑r : Fin m) *
            (Real.sin (fourierAngle m (↑r : Fin m)) +
              θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
          (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2)) =
      ∑ r ∈ Finset.Ico 1 (m / 2), modePairSummand m lam (θ * ν) r := by
  rcases heven with ⟨q, hq⟩
  set F : ℕ → ℝ := fun r ↦
    (lam (↑r : Fin m) *
        (Real.sin (fourierAngle m (↑r : Fin m)) +
          θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
      (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2)
  have hrefl : ∑ r ∈ Finset.Ico 1 (m / 2), F r = ∑ r ∈ Finset.Ico 1 (m / 2), F (m / 2 - r) := by
    rw [sum_Ico_reflect_sub F (M := m / 2) (by omega) le_rfl,
      show m / 2 + 1 - m / 2 = 1 by omega, show m / 2 + 1 - 1 = m / 2 by omega]
  change 2 * ∑ r ∈ Finset.Ico 1 (m / 2), F r = _
  calc
    2 * ∑ r ∈ Finset.Ico 1 (m / 2), F r =
        ∑ r ∈ Finset.Ico 1 (m / 2), F r + ∑ r ∈ Finset.Ico 1 (m / 2), F (m / 2 - r) := by
      rw [two_mul]; congr 1
    _ = ∑ r ∈ Finset.Ico 1 (m / 2), (F r + F (m / 2 - r)) := (Finset.sum_add_distrib).symm
    _ = _ := Finset.sum_congr rfl fun r hr ↦ by
      have hr_bds := Finset.mem_Ico.mp hr
      dsimp [F, modePairSummand]
      rw [fourierAngle_sub_from_half hm ⟨q, hq⟩ r hr_bds.2.le, Real.sin_pi_sub, Real.cos_pi_sub]
      have hpair := mode_pair_rational_add_eq (lam (↑r : Fin m)) (lam (↑(m / 2 - r) : Fin m))
        (Real.sin (fourierAngle m (↑r : Fin m))) (Real.cos (fourierAngle m (↑r : Fin m))) (θ * ν)
      have hlhs :
          (lam (↑r : Fin m) * (Real.sin (fourierAngle m (↑r : Fin m)) +
            θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
              (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2) +
          (lam (↑(m / 2 - r) : Fin m) * (Real.sin (fourierAngle m (↑r : Fin m)) +
            θ * ν * lam (↑(m / 2 - r) : Fin m) * -Real.cos (fourierAngle m (↑r : Fin m)))) /
              (1 + θ ^ 2 * ν ^ 2 * (lam (↑(m / 2 - r) : Fin m)) ^ 2) =
          lam (↑r : Fin m) * (Real.sin (fourierAngle m (↑r : Fin m)) +
            (θ * ν) * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m))) /
              (1 + (θ * ν) ^ 2 * (lam (↑r : Fin m)) ^ 2) +
          lam (↑(m / 2 - r) : Fin m) * (Real.sin (fourierAngle m (↑r : Fin m)) -
            (θ * ν) * lam (↑(m / 2 - r) : Fin m) * Real.cos (fourierAngle m (↑r : Fin m))) /
              (1 + (θ * ν) ^ 2 * (lam (↑(m / 2 - r) : Fin m)) ^ 2) := by ring
      exact hlhs.trans (hpair.1.trans hpair.2)

private lemma fourierAngle_natCast_mem_Ioo_pi {m : ℕ} [NeZero m] (hm : 4 ≤ m) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < m / 2) :
    fourierAngle m (↑r : Fin m) ∈ Set.Ioo 0 Real.pi := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have h2r_lt : (2 : ℝ) * (r : ℝ) < (m : ℝ) := by exact_mod_cast (show 2 * r < m by omega)
  rw [Set.mem_Ioo, fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by positivity, (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩

/-- **General even-grid large-CFL negativity (`0 < θ`)**: when `m ≥ 4` is even and `lam > 0` on
`1 ≤ r < m / 2`, there exists `ν₀ > 0` such that `M_{0, m - 1} < 0` for all `ν > ν₀`. -/
theorem exists_cfl_thetaStepMatrix_last_lt_zero_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ)
    (hlam_pos : ∀ ℓ : Fin m, 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < m / 2 → 0 < lam ℓ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν →
        thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 ⟨m - 1, by omega⟩ < 0 := by
  set boundTerm : ℕ → ℝ := fun r ↦
    |(lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) * Real.cos (fourierAngle m (↑r : Fin m))| /
      (lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) * Real.sin (fourierAngle m (↑r : Fin m)))
  have hpos_aux : ∀ {r : ℕ}, 1 ≤ r → r < m / 2 →
      0 < lam (↑r : Fin m) ∧ 0 < lam (↑(m / 2 - r) : Fin m) ∧
        0 < Real.sin (fourierAngle m (↑r : Fin m)) := fun {r} hr1 hr2 ↦ by
    have hval1 : ((↑r : Fin m) : ℕ) = r := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hval2 : ((↑(m / 2 - r) : Fin m) : ℕ) = m / 2 - r := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hlam_pos _ (by omega) (by omega), hlam_pos _ (by omega) (by omega),
      Real.sin_pos_of_mem_Ioo (fourierAngle_natCast_mem_Ioo_pi hm hr1 hr2)⟩
  have hbt_nonneg : ∀ r ∈ Finset.Ico 1 (m / 2), 0 ≤ boundTerm r := fun r hr ↦ by
    rcases hpos_aux (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2 with ⟨ha, hb, hs⟩
    dsimp [boundTerm]; positivity
  set T₀ : ℝ := 1 + ∑ r ∈ Finset.Ico 1 (m / 2), boundTerm r
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith [Finset.sum_nonneg hbt_nonneg]
  refine ⟨T₀ / θ, div_pos hT₀_pos hθ, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := lt_trans (div_pos hT₀_pos hθ) hν
  have ht_gt : T₀ < θ * ν := by rwa [div_lt_iff₀ hθ, mul_comm] at hν
  rw [thetaStepMatrix_last_eq_half_sum_of_even hm heven hskew heig hlam0 hlam_half hlam_neg θ ν]
  have hpair_pos : ∀ r ∈ Finset.Ico 1 (m / 2), 0 < modePairSummand m lam (θ * ν) r := by
    intro r hr
    rcases hpos_aux (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2 with ⟨ha, hb, hs⟩
    dsimp [modePairSummand]
    set a := lam (↑r : Fin m); set b := lam (↑(m / 2 - r) : Fin m)
    set s := Real.sin (fourierAngle m (↑r : Fin m))
    set cs := Real.cos (fourierAngle m (↑r : Fin m))
    have habs_pos : 0 < a * b * s := by positivity
    have hbt_le := Finset.single_le_sum hbt_nonneg hr
    have hlin : |(a - b) * cs| < (θ * ν) * (a * b * s) :=
      (div_lt_iff₀ habs_pos).mp (by dsimp [T₀, boundTerm] at *; linarith)
    have hprod : 0 < ((a * b * s) * (θ * ν) + (a - b) * cs) * (θ * ν) :=
      mul_pos (by linarith [neg_abs_le ((a - b) * cs)]) (lt_trans hT₀_pos ht_gt)
    exact div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  have hsum2_pos : 0 < 2 * ∑ r ∈ Finset.Ico 1 (m / 2),
      (lam (↑r : Fin m) *
          (Real.sin (fourierAngle m (↑r : Fin m)) +
            θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
        (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2) := by
    rw [two_mul_half_sum_eq_sum_pairs hm heven lam θ ν]
    exact Finset.sum_pos hpair_pos ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by linarith)

private lemma exists_offDiag_ne_zero_of_eigenvalue_ne_zero {m : ℕ} [NeZero m]
    {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {ℓ : Fin m} (heig_ne : rowCirculantEigenvalues c ℓ ≠ 0) :
    ∃ i j : Fin m, i ≠ j ∧ Matrix.rowCirculant c i j ≠ 0 := by
  by_contra hall; push Not at hall
  have hc0 : c 0 = 0 := by
    have hdiag := congrFun (congrFun hskew 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.rowCirculant_apply,
      sub_self] at hdiag
    linarith
  have hc_all : ∀ r : Fin m, c r = 0 := fun r ↦ by
    by_cases hr0 : r = 0
    · rwa [hr0]
    · have h := hall 0 r (Ne.symm hr0); rwa [Matrix.rowCirculant_apply, sub_zero] at h
  exact heig_ne (by rw [rowCirculantEigenvalues_apply]; simp [hc_all])

/-- **General even-grid large-CFL negativity for `0 ≤ θ`**: combines explicit-Euler (`θ = 0`)
off-diagonal negativity with `exists_cfl_thetaStepMatrix_last_lt_zero_of_even` (`0 < θ`). -/
theorem exists_cfl_exists_thetaStepMatrix_lt_zero_of_even {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ)
    (hlam_pos : ∀ ℓ : Fin m, 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < m / 2 → 0 < lam ℓ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ∃ i j : Fin m, thetaStepMatrix (Matrix.rowCirculant c) θ ν i j < 0 := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · have hlam1 : 0 < lam ⟨1, by omega⟩ := hlam_pos ⟨1, by omega⟩ le_rfl (by dsimp; omega)
    have hoff := exists_offDiag_ne_zero_of_eigenvalue_ne_zero hskew (ℓ := ⟨1, by omega⟩)
      (by rw [heig]; exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam1.ne'))
    refine ⟨1, zero_lt_one, fun ν hν ↦ ?_⟩
    rw [thetaStepMatrix_theta_zero]
    exact exists_entry_lt_zero_one_add_smul_of_transpose_eq_neg hskew hoff (zero_lt_one.trans hν)
  · rcases exists_cfl_thetaStepMatrix_last_lt_zero_of_even hm heven hskew heig hlam0 hlam_half
      hlam_neg hlam_pos hθ_pos with ⟨ν₀, hν₀_pos, hν₀⟩
    exact ⟨ν₀, hν₀_pos, fun ν hν ↦ ⟨0, ⟨m - 1, by omega⟩, hν₀ ν hν⟩⟩

private lemma quad_pos_of_disc_lt (A B C : ℝ) (hA : 0 < A) (hd : B ^ 2 < 4 * A * C) (t : ℝ) :
    0 < A * t ^ 2 + B * t + C := by
  have h4 : 0 < 4 * A * (A * t ^ 2 + B * t + C) := by
    nlinarith [sq_nonneg (2 * A * t + B),
      show 4 * A * (A * t ^ 2 + B * t + C) = (2 * A * t + B) ^ 2 + (4 * A * C - B ^ 2) by ring]
  nlinarith

/-- **Unconditional even-grid negativity of `M_{0, m - 1}` under negative quadratic
discriminant**: if `(a_r - b_r)² cos²(ξ_r) < 4 a_r b_r sin²(ξ_r)` for every off-center pair
`1 ≤ r` with `2 r < m / 2`, then `M_{0, m - 1} < 0` for **all** `θ : ℝ` and **all** `ν > 0`. -/
theorem thetaStepMatrix_last_lt_zero_of_even_of_disc_lt {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ)
    (hlam_pos : ∀ ℓ : Fin m, 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < m / 2 → 0 < lam ℓ)
    (hdisc : ∀ r : ℕ, 1 ≤ r → 2 * r < m / 2 →
      (lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) ^ 2 *
          (Real.cos (fourierAngle m (↑r : Fin m))) ^ 2 <
        4 * lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) *
          (Real.sin (fourierAngle m (↑r : Fin m))) ^ 2)
    (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    thetaStepMatrix (Matrix.rowCirculant c) θ ν 0 ⟨m - 1, by omega⟩ < 0 := by
  rw [thetaStepMatrix_last_eq_half_sum_of_even hm heven hskew heig hlam0 hlam_half hlam_neg θ ν]
  have hpair_pos : ∀ r ∈ Finset.Ico 1 (m / 2), 0 < modePairSummand m lam (θ * ν) r := by
    intro r hr
    have hbds := Finset.mem_Ico.mp hr
    have hval1 : ((↑r : Fin m) : ℕ) = r := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hval2 : ((↑(m / 2 - r) : Fin m) : ℕ) = m / 2 - r := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp [modePairSummand]
    set a := lam (↑r : Fin m); set b := lam (↑(m / 2 - r) : Fin m)
    set s := Real.sin (fourierAngle m (↑r : Fin m))
    set cs := Real.cos (fourierAngle m (↑r : Fin m))
    have ha : 0 < a := hlam_pos _ (by omega) (by omega)
    have hb : 0 < b := hlam_pos _ (by omega) (by omega)
    have hs : 0 < s := Real.sin_pos_of_mem_Ioo (fourierAngle_natCast_mem_Ioo_pi hm hbds.1 hbds.2)
    have hdisc_all : (a - b) ^ 2 * cs ^ 2 < 4 * a * b * s ^ 2 := by
      rcases lt_trichotomy (2 * r) (m / 2) with hlt | heq | hgt
      · exact hdisc r hbds.1 hlt
      · have hab_eq : a = b := by dsimp [a, b]; congr 2; omega
        rw [hab_eq, sub_self, zero_pow two_ne_zero, zero_mul]; positivity
      · have hd' := hdisc (m / 2 - r) (by omega) (by omega)
        have hsub_sub : m / 2 - (m / 2 - r) = r := by omega
        have hang' := fourierAngle_sub_from_half hm heven r hbds.2.le
        rw [hsub_sub, hang', Real.cos_pi_sub, Real.sin_pi_sub] at hd'
        linarith [show (b - a) ^ 2 * (-cs) ^ 2 = (a - b) ^ 2 * cs ^ 2 by ring,
          show 4 * b * a * s ^ 2 = 4 * a * b * s ^ 2 by ring]
    have hquad := quad_pos_of_disc_lt (a * b * s) ((a - b) * cs) s (by positivity)
      (by linarith [show ((a - b) * cs) ^ 2 = (a - b) ^ 2 * cs ^ 2 by ring,
            show 4 * (a * b * s) * s = 4 * a * b * s ^ 2 by ring]) (θ * ν)
    exact div_pos (mul_pos (by linarith) hquad) (by positivity)
  have hsum2_pos : 0 < 2 * ∑ r ∈ Finset.Ico 1 (m / 2),
      (lam (↑r : Fin m) *
          (Real.sin (fourierAngle m (↑r : Fin m)) +
            θ * ν * lam (↑r : Fin m) * Real.cos (fourierAngle m (↑r : Fin m)))) /
        (1 + θ ^ 2 * ν ^ 2 * (lam (↑r : Fin m)) ^ 2) := by
    rw [two_mul_half_sum_eq_sum_pairs hm heven lam θ ν]
    exact Finset.sum_pos hpair_pos ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by linarith)

/-- Entrywise non-negativity impossibility corollary of
`thetaStepMatrix_last_lt_zero_of_even_of_disc_lt` for all `θ : ℝ` and `ν > 0`. -/
theorem not_isEntrywiseNonneg_thetaStepMatrix_of_even_of_disc_lt {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (heven : Even m) {c : Fin m → ℝ} (hskew : (Matrix.rowCirculant c)ᵀ = -Matrix.rowCirculant c)
    {lam : Fin m → ℝ} (heig : ∀ ℓ : Fin m, rowCirculantEigenvalues c ℓ = Complex.I * (lam ℓ : ℂ))
    (hlam0 : lam 0 = 0) (hlam_half : lam (↑(m / 2) : Fin m) = 0)
    (hlam_neg : ∀ ℓ : Fin m, lam (-ℓ) = -lam ℓ)
    (hlam_pos : ∀ ℓ : Fin m, 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) < m / 2 → 0 < lam ℓ)
    (hdisc : ∀ r : ℕ, 1 ≤ r → 2 * r < m / 2 →
      (lam (↑r : Fin m) - lam (↑(m / 2 - r) : Fin m)) ^ 2 *
          (Real.cos (fourierAngle m (↑r : Fin m))) ^ 2 <
        4 * lam (↑r : Fin m) * lam (↑(m / 2 - r) : Fin m) *
          (Real.sin (fourierAngle m (↑r : Fin m))) ^ 2)
    (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ (thetaStepMatrix (Matrix.rowCirculant c) θ ν).IsEntrywiseNonneg := by
  intro hM
  linarith [thetaStepMatrix_last_lt_zero_of_even_of_disc_lt hm heven hskew heig hlam0 hlam_half
    hlam_neg hlam_pos hdisc θ hν, hM.apply 0 ⟨m - 1, by omega⟩]

/-! ### 3. Higher-order centered finite differences -/

/-- First row of the `(2p + 1)`-point periodic centered finite-difference matrix on `m` grid
points with upper-stencil coefficient vector `C : Fin p → ℝ`. -/
def centeredDiffFirstRow (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (r : Fin m) : ℝ :=
  ∑ k : Fin p,
    ((if (r : ℕ) = (k : ℕ) + 1 then C k else 0) - (if (r : ℕ) + ((k : ℕ) + 1) = m then C k else 0))

/-- Definitional expansion of `centeredDiffFirstRow`. -/
theorem centeredDiffFirstRow_def (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (r : Fin m) :
    centeredDiffFirstRow m C r = ∑ k : Fin p,
      ((if (r : ℕ) = (k : ℕ) + 1 then C k else 0) -
        (if (r : ℕ) + ((k : ℕ) + 1) = m then C k else 0)) := by rfl

/-- Pointwise evaluation of `centeredDiffFirstRow`. -/
@[simp, grind =]
theorem centeredDiffFirstRow_apply (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (r : Fin m) :
    centeredDiffFirstRow m C r = ∑ k : Fin p,
      ((if (r : ℕ) = (k : ℕ) + 1 then C k else 0) -
        (if (r : ℕ) + ((k : ℕ) + 1) = m then C k else 0)) := by rfl

/-- Periodic `(2p + 1)`-point centered finite-difference spatial discretization matrix. -/
def centeredDiffStencilMatrix (m : ℕ) {p : ℕ} (C : Fin p → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.rowCirculant (centeredDiffFirstRow m C)
/-- Definitional expansion of `centeredDiffStencilMatrix`. -/
theorem centeredDiffStencilMatrix_def (m : ℕ) {p : ℕ} (C : Fin p → ℝ) :
    centeredDiffStencilMatrix m C = Matrix.rowCirculant (centeredDiffFirstRow m C) := by rfl
/-- Entrywise evaluation of `centeredDiffStencilMatrix`. -/
@[simp, grind =]
theorem centeredDiffStencilMatrix_apply (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (i j : Fin m) :
    centeredDiffStencilMatrix m C i j = centeredDiffFirstRow m C (j - i) := by rfl

/-- Full `θ`-method discretization matrix for `centeredDiffStencilMatrix m C`. -/
noncomputable def centeredDiffStencilThetaMatrix (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (θ ν : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  thetaStepMatrix (centeredDiffStencilMatrix m C) θ ν
/-- Definitional expansion of `centeredDiffStencilThetaMatrix`. -/
theorem centeredDiffStencilThetaMatrix_def (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (θ ν : ℝ) :
    centeredDiffStencilThetaMatrix m C θ ν =
      thetaStepMatrix (centeredDiffStencilMatrix m C) θ ν := by rfl
/-- Entrywise evaluation of `centeredDiffStencilThetaMatrix`. -/
@[simp, grind =]
theorem centeredDiffStencilThetaMatrix_apply (m : ℕ) {p : ℕ} (C : Fin p → ℝ) (θ ν : ℝ)
    (i j : Fin m) :
    centeredDiffStencilThetaMatrix m C θ ν i j =
      thetaStepMatrix (centeredDiffStencilMatrix m C) θ ν i j := by rfl

/-- Imaginary Fourier symbol `ψ(x) = 2 ∑_{k=0}^{p-1} C_k sin((k + 1) x)` of the `(2p + 1)`-point
centered finite-difference stencil. -/
noncomputable def centeredDiffSymbol {p : ℕ} (C : Fin p → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ k : Fin p, C k * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * x)
/-- Definitional expansion of `centeredDiffSymbol`. -/
theorem centeredDiffSymbol_def {p : ℕ} (C : Fin p → ℝ) (x : ℝ) :
    centeredDiffSymbol C x = 2 * ∑ k : Fin p, C k * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * x) := by rfl
/-- Pointwise evaluation of `centeredDiffSymbol`. -/
@[simp, grind =]
theorem centeredDiffSymbol_apply {p : ℕ} (C : Fin p → ℝ) (x : ℝ) :
    centeredDiffSymbol C x = 2 * ∑ k : Fin p, C k * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * x) := by rfl

private lemma centeredDiffSymbol_zero {p : ℕ} (C : Fin p → ℝ) : centeredDiffSymbol C 0 = 0 := by
  simp [centeredDiffSymbol_apply]

private lemma centeredDiffSymbol_pi {p : ℕ} (C : Fin p → ℝ) :
    centeredDiffSymbol C Real.pi = 0 := by
  rw [centeredDiffSymbol_apply]
  exact mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun k _ ↦ by rw [Real.sin_nat_mul_pi, mul_zero])

/-- Agreement of the general `(2p + 1)`-point centered stencil at `p = 1, C = ![1 / 2]` with
`centeredDiff2Matrix m` (`m ≥ 3`). -/
theorem centeredDiffStencilMatrix_two_eq {m : ℕ} (hm : 3 ≤ m) :
    centeredDiffStencilMatrix m (![1 / 2] : Fin 1 → ℝ) = centeredDiff2Matrix m := by
  ext i j
  rw [centeredDiffStencilMatrix_apply, centeredDiff2Matrix_apply, centeredDiffFirstRow_apply,
    centeredDiff2FirstRow_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, Matrix.cons_val_zero]; congr 1
  by_cases h : ((j - i : Fin m) : ℕ) + 1 = m
  · simp [h, show 0 < ((j - i : Fin m) : ℕ) by omega]
  · simp [h]

/-- Skew-symmetry `Lᵀ = -L` of `centeredDiffStencilMatrix m C` whenever `p < m`. -/
theorem transpose_centeredDiffStencilMatrix {m p : ℕ} (hp : p < m) (C : Fin p → ℝ) :
    (centeredDiffStencilMatrix m C)ᵀ = -centeredDiffStencilMatrix m C := by
  have : NeZero m := ⟨by omega⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, centeredDiffStencilMatrix_apply,
    ← neg_sub j i, centeredDiffFirstRow_apply, ← Finset.sum_neg_distrib]
  set r : Fin m := j - i
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : (k : ℕ) + 1 < m := by have := k.isLt; omega
  by_cases hr0 : (r : ℕ) = 0
  · rw [show r = 0 from Fin.ext hr0, neg_zero, Fin.val_zero]
    split_ifs <;> first | { exfalso; omega } | ring
  · have hneg_val : ((-r : Fin m) : ℕ) = m - (r : ℕ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := r.isLt; omega)]
    rw [hneg_val]; have hr_lt : (r : ℕ) < m := r.isLt
    split_ifs <;> first | { exfalso; omega } | ring

private lemma centeredDiffFirstRow_upper_apply {m p : ℕ} (hm : 2 * p + 1 ≤ m) (C : Fin p → ℝ)
    (k : Fin p) :
    centeredDiffFirstRow m C ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩ = C k := by
  have hk_lt : (k : ℕ) < p := k.isLt
  rw [centeredDiffFirstRow_apply, Finset.sum_eq_single k]
  · dsimp; split_ifs <;> first | { exfalso; omega } | ring
  · intro j _ hjk; dsimp
    have hj_lt : (j : ℕ) < p := j.isLt
    have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
    split_ifs <;> first | { exfalso; omega } | ring
  · exact fun h ↦ absurd (Finset.mem_univ k) h

/-- Whenever `2p + 1 ≤ m` and `C` has a nonzero stencil weight, `centeredDiffStencilMatrix m C`
is not Metzler. -/
theorem not_isMetzler_centeredDiffStencilMatrix {m p : ℕ} (hm : 2 * p + 1 ≤ m) {C : Fin p → ℝ}
    (hC : ∃ k : Fin p, C k ≠ 0) : ¬ (centeredDiffStencilMatrix m C).IsMetzler := by
  rcases hC with ⟨k, hk⟩
  have : NeZero m := ⟨by omega⟩
  refine not_isMetzler_of_transpose_eq_neg
    (transpose_centeredDiffStencilMatrix (by have := k.isLt; omega) C)
    ⟨0, ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩,
      fun heq ↦ by have hv := congrArg Fin.val heq; dsimp at hv; omega,
      by rwa [centeredDiffStencilMatrix_apply, sub_zero, centeredDiffFirstRow_upper_apply hm]⟩

/-- **DFT eigenvalues of `(2p + 1)`-point centered difference matrices** (`2p + 1 ≤ m`):
`λ_ℓ = i ψ(ξ_ℓ)` where `ψ = centeredDiffSymbol C`. -/
theorem rowCirculantEigenvalues_centeredDiffFirstRow {m p : ℕ} (hm : 2 * p + 1 ≤ m)
    (C : Fin p → ℝ) (ℓ : Fin m) :
    rowCirculantEigenvalues (centeredDiffFirstRow m C) ℓ =
      Complex.I * (centeredDiffSymbol C (fourierAngle m ℓ) : ℂ) := by
  have : NeZero m := ⟨by omega⟩
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [rowCirculantEigenvalues_apply, centeredDiffSymbol_apply]
  have hswap :
      (∑ r : Fin m,
          (centeredDiffFirstRow m C r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)) =
        ∑ k : Fin p, ∑ r : Fin m,
          (((if (r : ℕ) = (k : ℕ) + 1 then C k else 0) -
              (if (r : ℕ) + ((k : ℕ) + 1) = m then C k else 0) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ) := by
    simp_rw [centeredDiffFirstRow_apply, Complex.ofReal_sum, Finset.sum_mul]; exact Finset.sum_comm
  rw [hswap, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set d : ℕ := (k : ℕ) + 1
  have hd_lt : 2 * d < m := by have := k.isLt; omega
  set r₁ : Fin m := ⟨d, by omega⟩; set r₂ : Fin m := ⟨m - d, by omega⟩
  have hr_ne : r₁ ≠ r₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [r₁, r₂] at hv; omega
  set term : Fin m → ℂ := fun r ↦
    (((if (r : ℕ) = d then C k else 0) - (if (r : ℕ) + d = m then C k else 0) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (r : ℂ) * fourierAngle m ℓ)
  have hpair : (∑ r : Fin m, term r) = term r₁ + term r₂ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin m)))]
    · exact Finset.sum_pair hr_ne
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have h1 : (r : ℕ) ≠ d := fun h ↦ hr.1 (Fin.ext h)
      have h2 : (r : ℕ) + d ≠ m := fun h ↦ hr.2 (Fin.ext (by dsimp [r₂]; omega))
      dsimp [term]; simp [h1, h2]
  change (∑ r : Fin m, term r) = _
  rw [hpair]; dsimp [term, r₁, r₂]
  simp only [ite_true, show d + d ≠ m by omega, ite_false, sub_zero, show m - d ≠ d by omega,
    zero_sub, show m - d + d = m by omega]
  have hexp1 :
      Complex.exp (Complex.I * (d : ℂ) * fourierAngle m ℓ) =
        Complex.exp ((((d : ℝ) * fourierAngle m ℓ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hexp2 :
      Complex.exp (Complex.I * ((m - d : ℕ) : ℂ) * fourierAngle m ℓ) =
        Complex.exp ((-((d : ℝ) * fourierAngle m ℓ) : ℝ) * Complex.I) := by
    have harg : Complex.I * ((m - d : ℕ) : ℂ) * fourierAngle m ℓ =
        ((-((d : ℝ) * fourierAngle m ℓ) : ℝ) * Complex.I) +
          ((ℓ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_sub (by omega), fourierAngle_apply]; push_cast; field_simp [hm_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp1, hexp2, Complex.exp_mul_I,
    show ((-((d : ℝ) * fourierAngle m ℓ) : ℝ) : ℂ) * Complex.I =
      (((-((d : ℝ) * fourierAngle m ℓ)) : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Real trigonometric formula for the first row of `centeredDiffStencilThetaMatrix`
(`2p + 1 ≤ m`). -/
theorem centeredDiffStencilTheta_firstRow_eq_sum_trig {m p : ℕ} [NeZero m] (hm : 2 * p + 1 ≤ m)
    (C : Fin p → ℝ) (θ ν : ℝ) (j : Fin m) :
    centeredDiffStencilThetaMatrix m C θ ν 0 j =
      (1 / (m : ℝ)) * ∑ ℓ : Fin m,
        (((1 - θ * (1 - θ) * ν ^ 2 * (centeredDiffSymbol C (fourierAngle m ℓ)) ^ 2) *
            Real.cos ((j : ℝ) * fourierAngle m ℓ) +
            ν * centeredDiffSymbol C (fourierAngle m ℓ) * Real.sin ((j : ℝ) * fourierAngle m ℓ)) /
          (1 + θ ^ 2 * ν ^ 2 * (centeredDiffSymbol C (fourierAngle m ℓ)) ^ 2)) := by
  rw [centeredDiffStencilThetaMatrix_apply, centeredDiffStencilMatrix_def]
  exact thetaStepMatrix_firstRow_eq_sum_trig
    (by simpa [centeredDiffStencilMatrix_def] using
      transpose_centeredDiffStencilMatrix (by omega) C)
    (rowCirculantEigenvalues_centeredDiffFirstRow hm C) θ ν j

/-- Upper-stencil coefficients `(2 / 3, -1 / 12)` of the fourth-order centered scheme. -/
noncomputable def centeredDiff4Coeffs : Fin 2 → ℝ := ![2 / 3, -1 / 12]
/-- Definitional expansion of `centeredDiff4Coeffs`. -/
theorem centeredDiff4Coeffs_def : centeredDiff4Coeffs = ![2 / 3, -1 / 12] := by rfl

/-- Periodic fourth-order centered spatial discretization matrix (`5`-point stencil). -/
noncomputable def centeredDiff4Matrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  centeredDiffStencilMatrix m centeredDiff4Coeffs
/-- Definitional expansion of `centeredDiff4Matrix`. -/
theorem centeredDiff4Matrix_def (m : ℕ) :
    centeredDiff4Matrix m = centeredDiffStencilMatrix m centeredDiff4Coeffs := by rfl
/-- Entrywise evaluation of `centeredDiff4Matrix`. -/
@[simp, grind =]
theorem centeredDiff4Matrix_apply (m : ℕ) (i j : Fin m) :
    centeredDiff4Matrix m i j = centeredDiffFirstRow m centeredDiff4Coeffs (j - i) := by rfl

/-- Full `θ`-method discretization matrix for the fourth-order centered spatial scheme. -/
noncomputable def centeredDiff4ThetaMatrix (m : ℕ) (θ ν : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  centeredDiffStencilThetaMatrix m centeredDiff4Coeffs θ ν
/-- Definitional expansion of `centeredDiff4ThetaMatrix`. -/
theorem centeredDiff4ThetaMatrix_def (m : ℕ) (θ ν : ℝ) :
    centeredDiff4ThetaMatrix m θ ν =
      centeredDiffStencilThetaMatrix m centeredDiff4Coeffs θ ν := by rfl
/-- Entrywise evaluation of `centeredDiff4ThetaMatrix`. -/
@[simp, grind =]
theorem centeredDiff4ThetaMatrix_apply (m : ℕ) (θ ν : ℝ) (i j : Fin m) :
    centeredDiff4ThetaMatrix m θ ν i j = thetaStepMatrix (centeredDiff4Matrix m) θ ν i j := by rfl

/-- Upper-stencil coefficients `(3 / 4, -3 / 20, 1 / 60)` of the sixth-order centered scheme. -/
noncomputable def centeredDiff6Coeffs : Fin 3 → ℝ := ![3 / 4, -3 / 20, 1 / 60]
/-- Definitional expansion of `centeredDiff6Coeffs`. -/
theorem centeredDiff6Coeffs_def : centeredDiff6Coeffs = ![3 / 4, -3 / 20, 1 / 60] := by rfl

/-- Periodic sixth-order centered spatial discretization matrix (`7`-point stencil). -/
noncomputable def centeredDiff6Matrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  centeredDiffStencilMatrix m centeredDiff6Coeffs
/-- Definitional expansion of `centeredDiff6Matrix`. -/
theorem centeredDiff6Matrix_def (m : ℕ) :
    centeredDiff6Matrix m = centeredDiffStencilMatrix m centeredDiff6Coeffs := by rfl
/-- Entrywise evaluation of `centeredDiff6Matrix`. -/
@[simp, grind =]
theorem centeredDiff6Matrix_apply (m : ℕ) (i j : Fin m) :
    centeredDiff6Matrix m i j = centeredDiffFirstRow m centeredDiff6Coeffs (j - i) := by rfl

/-- Full `θ`-method discretization matrix for the sixth-order centered spatial scheme. -/
noncomputable def centeredDiff6ThetaMatrix (m : ℕ) (θ ν : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  centeredDiffStencilThetaMatrix m centeredDiff6Coeffs θ ν
/-- Definitional expansion of `centeredDiff6ThetaMatrix`. -/
theorem centeredDiff6ThetaMatrix_def (m : ℕ) (θ ν : ℝ) :
    centeredDiff6ThetaMatrix m θ ν =
      centeredDiffStencilThetaMatrix m centeredDiff6Coeffs θ ν := by rfl
/-- Entrywise evaluation of `centeredDiff6ThetaMatrix`. -/
@[simp, grind =]
theorem centeredDiff6ThetaMatrix_apply (m : ℕ) (θ ν : ℝ) (i j : Fin m) :
    centeredDiff6ThetaMatrix m θ ν i j = thetaStepMatrix (centeredDiff6Matrix m) θ ν i j := by rfl

/-- Factored trigonometric identity `ψ₄(x) = (1 / 3) sin(x) (4 - cos(x))` for the fourth-order
centered difference symbol. -/
theorem centeredDiffSymbol_four_eq (x : ℝ) :
    centeredDiffSymbol centeredDiff4Coeffs x = (1 / 3 : ℝ) * Real.sin x * (4 - Real.cos x) := by
  rw [centeredDiffSymbol_apply, centeredDiff4Coeffs_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (((0 + 1 : ℕ) : ℝ) * x) = x by push_cast; ring,
    show (((1 + 1 : ℕ) : ℝ) * x) = 2 * x by push_cast; ring, Real.sin_two_mul]
  ring

/-- Strict positivity `ψ₄(x) > 0` for all `x ∈ (0, π)`. -/
theorem centeredDiffSymbol_four_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < centeredDiffSymbol centeredDiff4Coeffs x := by
  rw [centeredDiffSymbol_four_eq]
  nlinarith [Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2, Real.cos_le_one x]

/-- Factored trigonometric identity `ψ₆(x) = (1 / 15) sin(x) (23 - 9 cos(x) + cos(2 x))` for the
sixth-order centered difference symbol. -/
theorem centeredDiffSymbol_six_eq (x : ℝ) :
    centeredDiffSymbol centeredDiff6Coeffs x =
      (1 / 15 : ℝ) * Real.sin x * (23 - 9 * Real.cos x + Real.cos (2 * x)) := by
  rw [centeredDiffSymbol_apply, centeredDiff6Coeffs_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [show (((0 + 1 : ℕ) : ℝ) * x) = x by push_cast; ring,
    show (((1 + 1 : ℕ) : ℝ) * x) = 2 * x by push_cast; ring,
    show (((2 + 1 : ℕ) : ℝ) * x) = 2 * x + x by push_cast; ring,
    Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Strict positivity `ψ₆(x) > 0` for all `x ∈ (0, π)`. -/
theorem centeredDiffSymbol_six_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    0 < centeredDiffSymbol centeredDiff6Coeffs x := by
  rw [centeredDiffSymbol_six_eq, Real.cos_two_mul]
  have hquad : 0 < 23 - 9 * Real.cos x + (2 * (Real.cos x) ^ 2 - 1) := by
    nlinarith [sq_nonneg (Real.cos x - 9 / 4)]
  nlinarith [Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2]

private lemma centeredDiffSymbol_mode_symm {m p : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : Even m)
    (C : Fin p → ℝ) :
    centeredDiffSymbol C (fourierAngle m 0) = 0 ∧
      centeredDiffSymbol C (fourierAngle m (↑(m / 2) : Fin m)) = 0 ∧
      ∀ ℓ : Fin m,
        centeredDiffSymbol C (fourierAngle m (-ℓ)) = -centeredDiffSymbol C (fourierAngle m ℓ) := by
  refine ⟨by rw [fourierAngle_zero, centeredDiffSymbol_zero], ?_, fun ℓ ↦ ?_⟩
  · rcases heven with ⟨q, hq⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : fourierAngle m (↑(m / 2) : Fin m) = Real.pi := by
      rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
        show m / 2 = q by omega, show (m : ℝ) = 2 * (q : ℝ) by rw [hq]; push_cast; ring]
      field_simp [hq_ne]
    rw [hpi, centeredDiffSymbol_pi]
  · by_cases hℓ0 : (ℓ : ℕ) = 0
    · rw [show ℓ = 0 from Fin.ext hℓ0, neg_zero, fourierAngle_zero, centeredDiffSymbol_zero,
        neg_zero]
    · rw [fourierAngle_neg_eq_sub hℓ0, centeredDiffSymbol_apply, centeredDiffSymbol_apply,
        ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (((k : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi - fourierAngle m ℓ) =
          ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) - (((k : ℕ) + 1 : ℕ) : ℝ) * fourierAngle m ℓ by ring,
        Real.sin_nat_mul_two_pi_sub, mul_neg]

private lemma fourierAngle_mem_Ioo_pi {m : ℕ} (hm : 4 ≤ m) {ℓ : Fin m}
    (h1 : 1 ≤ (ℓ : ℕ)) (h2 : (ℓ : ℕ) < m / 2) :
    fourierAngle m ℓ ∈ Set.Ioo 0 Real.pi := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hℓ_pos : (0 : ℝ) < ((ℓ : ℕ) : ℝ) := by exact_mod_cast h1
  have h2_lt : (2 : ℝ) * ((ℓ : ℕ) : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 2 * (ℓ : ℕ) < m by omega)
  rw [Set.mem_Ioo, fourierAngle_apply]
  exact ⟨by positivity, (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma exists_cfl_centeredDiffStencil_lt_zero_of_even {m p : ℕ} (hm : 2 * p + 1 ≤ m)
    (hm4 : 4 ≤ m) (heven : Even m) (C : Fin p → ℝ)
    (hpos : ∀ {x : ℝ}, x ∈ Set.Ioo 0 Real.pi → 0 < centeredDiffSymbol C x)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ∃ i j : Fin m, centeredDiffStencilThetaMatrix m C θ ν i j < 0 := by
  have : NeZero m := ⟨by omega⟩
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m C))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m C) := by
    simpa [centeredDiffStencilMatrix_def] using transpose_centeredDiffStencilMatrix (by omega) C
  have hsymm := centeredDiffSymbol_mode_symm hm4 heven C
  rcases exists_cfl_exists_thetaStepMatrix_lt_zero_of_even hm4 heven hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow hm C) hsymm.1 hsymm.2.1 hsymm.2.2
    (fun _ h1 h2 ↦ hpos (fourierAngle_mem_Ioo_pi hm4 h1 h2)) hθ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ by
    rcases hν₀ ν hν with ⟨i, j, hij⟩
    exact ⟨i, j, by rwa [centeredDiffStencilThetaMatrix_apply, centeredDiffStencilMatrix_def]⟩⟩

/-- **Large-CFL negativity of `M_{0, m - 1}` for the fourth-order centered scheme** when `m ≥ 6` is
even and `θ > 0`. -/
theorem exists_cfl_centeredDiff4ThetaMatrix_last_lt_zero_of_even {m : ℕ} [NeZero m] (hm : 6 ≤ m)
    (heven : Even m) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → centeredDiff4ThetaMatrix m θ ν 0 ⟨m - 1, by omega⟩ < 0 := by
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff4Coeffs))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff4Coeffs) := by
    simpa [centeredDiffStencilMatrix_def] using
      transpose_centeredDiffStencilMatrix (by omega) centeredDiff4Coeffs
  have hsymm := centeredDiffSymbol_mode_symm (by omega) heven centeredDiff4Coeffs
  rcases exists_cfl_thetaStepMatrix_last_lt_zero_of_even (by omega) heven hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow (by omega) centeredDiff4Coeffs)
    hsymm.1 hsymm.2.1 hsymm.2.2
    (fun _ h1 h2 ↦ centeredDiffSymbol_four_pos (fourierAngle_mem_Ioo_pi (by omega) h1 h2))
    hθ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ by
    rw [centeredDiff4ThetaMatrix_apply, centeredDiff4Matrix_def, centeredDiffStencilMatrix_def]
    exact hν₀ ν hν⟩

/-- **Even-grid large-CFL negativity for the fourth-order centered `θ`-method** (`m ≥ 6` even,
`θ ∈ [0, 1]`). -/
theorem exists_cfl_exists_centeredDiff4ThetaMatrix_lt_zero_of_even {m : ℕ} (hm : 6 ≤ m)
    (heven : Even m) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ∃ i j : Fin m, centeredDiff4ThetaMatrix m θ ν i j < 0 := by
  simp_rw [centeredDiff4ThetaMatrix_def]
  exact exists_cfl_centeredDiffStencil_lt_zero_of_even (by omega) (by omega) heven
    centeredDiff4Coeffs (fun hx ↦ centeredDiffSymbol_four_pos hx) hθ.1

/-- For even `m ≥ 6` and `θ ∈ [0, 1]`, there exists `ν₀ > 0` such that the fourth-order centered
`θ`-method is not positivity preserving for all `ν > ν₀`. -/
theorem exists_cfl_forall_not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_even
    {m : ℕ} (hm : 6 ≤ m) (heven : Even m) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ¬ IsFullyDiscretePosPreserving (centeredDiff4ThetaMatrix m θ ν) := by
  rcases exists_cfl_exists_centeredDiff4ThetaMatrix_lt_zero_of_even hm heven hθ with
    ⟨ν₀, hν₀_pos, hν₀⟩
  refine ⟨ν₀, hν₀_pos, fun ν hν hP ↦ ?_⟩
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg] at hP
  rcases hν₀ ν hν with ⟨i, j, hij⟩
  linarith [hP.apply i j]

/-- **Even-grid large-CFL negativity for the sixth-order centered `θ`-method** (`m ≥ 8` even,
`θ ∈ [0, 1]`). -/
theorem exists_cfl_exists_centeredDiff6ThetaMatrix_lt_zero_of_even {m : ℕ} (hm : 8 ≤ m)
    (heven : Even m) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ∃ i j : Fin m, centeredDiff6ThetaMatrix m θ ν i j < 0 := by
  simp_rw [centeredDiff6ThetaMatrix_def]
  exact exists_cfl_centeredDiffStencil_lt_zero_of_even (by omega) (by omega) heven
    centeredDiff6Coeffs (fun hx ↦ centeredDiffSymbol_six_pos hx) hθ.1

/-- For even `m ≥ 8` and `θ ∈ [0, 1]`, there exists `ν₀ > 0` such that the sixth-order centered
`θ`-method is not positivity preserving for all `ν > ν₀`. -/
theorem exists_cfl_forall_not_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_of_even
    {m : ℕ} (hm : 8 ≤ m) (heven : Even m) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ < ν → ¬ IsFullyDiscretePosPreserving (centeredDiff6ThetaMatrix m θ ν) := by
  rcases exists_cfl_exists_centeredDiff6ThetaMatrix_lt_zero_of_even hm heven hθ with
    ⟨ν₀, hν₀_pos, hν₀⟩
  refine ⟨ν₀, hν₀_pos, fun ν hν hP ↦ ?_⟩
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg] at hP
  rcases hν₀ ν hν with ⟨i, j, hij⟩
  linarith [hP.apply i j]

private lemma sq_cos_fourierAngle_le_three_fourths {m r : ℕ} [NeZero m] (hm_pos : 4 ≤ m)
    (hm_le : m ≤ 12) (hr1 : 1 ≤ r) (hr4 : 2 * r < m / 2) :
    (Real.cos (fourierAngle m (↑r : Fin m))) ^ 2 ≤ 3 / 4 := by
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_12 : (m : ℝ) ≤ 12 := by exact_mod_cast hm_le
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have h4r_lt : (4 : ℝ) * (r : ℝ) < (m : ℝ) := by exact_mod_cast (show 4 * r < m by omega)
  set x := fourierAngle m (↑r : Fin m)
  have hx_eq : x = 2 * Real.pi * (r : ℝ) / (m : ℝ) := by
    dsimp [x]; rw [fourierAngle_apply, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hx_ge : Real.pi / 6 ≤ x := by
    rw [hx_eq, div_le_div_iff₀ (by norm_num) hm_real]; nlinarith [Real.pi_pos]
  have hx_lt_half : x < Real.pi / 2 := by
    rw [hx_eq, div_lt_div_iff₀ hm_real (by norm_num)]; nlinarith [Real.pi_pos]
  have hcos_nonneg : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx_lt_half.le⟩
  have hcos_le : Real.cos x ≤ Real.cos (Real.pi / 6) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hx_ge
  have hsq : (Real.cos x) ^ 2 ≤ (Real.cos (Real.pi / 6)) ^ 2 :=
    pow_le_pow_left₀ hcos_nonneg hcos_le 2
  rwa [Real.sq_cos_pi_div_six] at hsq

/-- For `m ∈ {6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the last first-row entry of
`centeredDiff4ThetaMatrix m θ ν` is strictly negative. -/
theorem centeredDiff4ThetaMatrix_last_lt_zero_small_even {m : ℕ} [NeZero m]
    (hm : m ∈ ({6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    centeredDiff4ThetaMatrix m θ ν 0 ⟨m - 1, by rcases hm with rfl | rfl | rfl <;> omega⟩ < 0 := by
  have hm6 : 6 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  have hm12 : m ≤ 12 := by rcases hm with rfl | rfl | rfl <;> omega
  have heven : Even m := by rcases hm with rfl | rfl | rfl <;> decide
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff4Coeffs))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff4Coeffs) := by
    simpa [centeredDiffStencilMatrix_def] using
      transpose_centeredDiffStencilMatrix (by omega) centeredDiff4Coeffs
  have hsymm := centeredDiffSymbol_mode_symm (by omega) heven centeredDiff4Coeffs
  rw [centeredDiff4ThetaMatrix_apply, centeredDiff4Matrix_def, centeredDiffStencilMatrix_def]
  refine thetaStepMatrix_last_lt_zero_of_even_of_disc_lt (by omega) heven hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow (by omega) centeredDiff4Coeffs)
    hsymm.1 hsymm.2.1 hsymm.2.2
    (fun _ h1 h2 ↦ centeredDiffSymbol_four_pos (fourierAngle_mem_Ioo_pi (by omega) h1 h2))
    (fun r hr1 hr4 ↦ ?_) θ hν
  set x := fourierAngle m (↑r : Fin m)
  rw [fourierAngle_sub_from_half (by omega) heven r (by omega), centeredDiffSymbol_four_eq,
    centeredDiffSymbol_four_eq, Real.sin_pi_sub, Real.cos_pi_sub]
  have hs_pos : 0 < (Real.sin x) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_mem_Ioo
      (fourierAngle_natCast_mem_Ioo_pi (by omega) hr1 (by omega)))
  have hc_le : (Real.cos x) ^ 2 ≤ 3 / 4 :=
    sq_cos_fourierAngle_le_three_fourths (by omega) hm12 hr1 hr4
  have hid :
      ((1 / 3 : ℝ) * Real.sin x * (4 - Real.cos x) -
          (1 / 3 : ℝ) * Real.sin x * (4 - -Real.cos x)) ^ 2 * (Real.cos x) ^ 2 -
        4 * ((1 / 3 : ℝ) * Real.sin x * (4 - Real.cos x)) *
          ((1 / 3 : ℝ) * Real.sin x * (4 - -Real.cos x)) * (Real.sin x) ^ 2 =
      (4 / 9 : ℝ) * (Real.sin x) ^ 2 * (17 * (Real.cos x) ^ 2 - 16 +
        ((Real.sin x) ^ 2 + (Real.cos x) ^ 2 - 1) * ((Real.cos x) ^ 2 - 16)) := by ring
  rw [Real.sin_sq_add_cos_sq x, sub_self, zero_mul, add_zero] at hid; nlinarith

/-- Unconditional impossibility of entrywise non-negativity for `centeredDiff4ThetaMatrix m θ ν`
when `m ∈ {6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`. -/
theorem not_isEntrywiseNonneg_centeredDiff4ThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ (centeredDiff4ThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have hm6 : 6 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  have : NeZero m := ⟨by omega⟩
  exact fun hM ↦ by
    linarith [centeredDiff4ThetaMatrix_last_lt_zero_small_even hm θ hν,
      hM.apply 0 ⟨m - 1, by omega⟩]

/-- For `m ∈ {6, 8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the fourth-order centered `θ`-method is
never positivity preserving. -/
theorem not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({6, 8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ IsFullyDiscretePosPreserving (centeredDiff4ThetaMatrix m θ ν) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact not_isEntrywiseNonneg_centeredDiff4ThetaMatrix_small_even hm θ hν

/-- For `m ∈ {8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the last first-row entry of
`centeredDiff6ThetaMatrix m θ ν` is strictly negative. -/
theorem centeredDiff6ThetaMatrix_last_lt_zero_small_even {m : ℕ} [NeZero m]
    (hm : m ∈ ({8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    centeredDiff6ThetaMatrix m θ ν 0 ⟨m - 1, by rcases hm with rfl | rfl <;> omega⟩ < 0 := by
  have hm8 : 8 ≤ m := by rcases hm with rfl | rfl <;> omega
  have hm12 : m ≤ 12 := by rcases hm with rfl | rfl <;> omega
  have heven : Even m := by rcases hm with rfl | rfl <;> decide
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff6Coeffs))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m centeredDiff6Coeffs) := by
    simpa [centeredDiffStencilMatrix_def] using
      transpose_centeredDiffStencilMatrix (by omega) centeredDiff6Coeffs
  have hsymm := centeredDiffSymbol_mode_symm (by omega) heven centeredDiff6Coeffs
  rw [centeredDiff6ThetaMatrix_apply, centeredDiff6Matrix_def, centeredDiffStencilMatrix_def]
  refine thetaStepMatrix_last_lt_zero_of_even_of_disc_lt (by omega) heven hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow (by omega) centeredDiff6Coeffs)
    hsymm.1 hsymm.2.1 hsymm.2.2
    (fun _ h1 h2 ↦ centeredDiffSymbol_six_pos (fourierAngle_mem_Ioo_pi (by omega) h1 h2))
    (fun r hr1 hr4 ↦ ?_) θ hν
  set x := fourierAngle m (↑r : Fin m)
  rw [fourierAngle_sub_from_half (by omega) heven r (by omega), centeredDiffSymbol_six_eq,
    centeredDiffSymbol_six_eq, Real.cos_two_mul, Real.cos_two_mul, Real.sin_pi_sub, Real.cos_pi_sub]
  set u := (Real.cos x) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu_le : u ≤ 3 / 4 := sq_cos_fourierAngle_le_three_fourths (by omega) hm12 hr1 hr4
  have hs_pos : 0 < (Real.sin x) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_mem_Ioo
      (fourierAngle_natCast_mem_Ioo_pi (by omega) hr1 (by omega)))
  have hs_eq : (Real.sin x) ^ 2 = 1 - u := by dsimp [u]; linarith [Real.sin_sq_add_cos_sq x]
  have hlhs_eq :
      ((1 / 15 : ℝ) * Real.sin x * (23 - 9 * Real.cos x + (2 * (Real.cos x) ^ 2 - 1)) -
          (1 / 15 : ℝ) * Real.sin x * (23 - 9 * -Real.cos x + (2 * (-Real.cos x) ^ 2 - 1))) ^ 2 *
        (Real.cos x) ^ 2 = (324 / 225 : ℝ) * (Real.sin x) ^ 2 * u ^ 2 := by dsimp [u]; ring
  have hrhs_eq :
      4 * ((1 / 15 : ℝ) * Real.sin x * (23 - 9 * Real.cos x + (2 * (Real.cos x) ^ 2 - 1))) *
          ((1 / 15 : ℝ) * Real.sin x * (23 - 9 * -Real.cos x + (2 * (-Real.cos x) ^ 2 - 1))) *
        (Real.sin x) ^ 2 =
      (4 / 225 : ℝ) * (Real.sin x) ^ 2 * ((1 - u) * (484 + 7 * u + 4 * u ^ 2)) := by
    calc
      _ = (4 / 225 : ℝ) * (Real.sin x) ^ 2 * ((Real.sin x) ^ 2 * (484 + 7 * u + 4 * u ^ 2)) := by
        dsimp [u]; ring
      _ = _ := by rw [hs_eq]
  rw [hlhs_eq, hrhs_eq]
  have hu2 : u ^ 2 ≤ 9 / 16 := by nlinarith
  have hprod : (1 / 4 : ℝ) * 484 ≤ (1 - u) * (484 + 7 * u + 4 * u ^ 2) := by nlinarith
  nlinarith

/-- Unconditional impossibility of entrywise non-negativity for `centeredDiff6ThetaMatrix m θ ν`
when `m ∈ {8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`. -/
theorem not_isEntrywiseNonneg_centeredDiff6ThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ (centeredDiff6ThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have hm8 : 8 ≤ m := by rcases hm with rfl | rfl <;> omega
  have : NeZero m := ⟨by omega⟩
  exact fun hM ↦ by
    linarith [centeredDiff6ThetaMatrix_last_lt_zero_small_even hm θ hν,
      hM.apply 0 ⟨m - 1, by omega⟩]

/-- For `m ∈ {8, 10}`, arbitrary `θ : ℝ`, and `ν > 0`, the sixth-order centered `θ`-method is
never positivity preserving. -/
theorem not_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_small_even {m : ℕ}
    (hm : m ∈ ({8, 10} : Set ℕ)) (θ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ¬ IsFullyDiscretePosPreserving (centeredDiff6ThetaMatrix m θ ν) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact not_isEntrywiseNonneg_centeredDiff6ThetaMatrix_small_even hm θ hν

/-- Large-CFL limit `lim_{ν → +∞} M_{0, 0} = 1 - (m - 1) / (m θ)` for the `(2p + 1)`-point
centered difference `θ`-method when `1 ≤ p`, `2p + 1 ≤ m`, `ψ(ξ_ℓ) ≠ 0` for all `ℓ ≠ 0`, and
`θ > 0`. -/
theorem tendsto_centeredDiffStencilTheta_zero_zero_atTop {m p : ℕ} [NeZero m]
    (hp : 1 ≤ p) (hm : 2 * p + 1 ≤ m) (C : Fin p → ℝ)
    (hψ_ne : ∀ ℓ : Fin m, (ℓ : ℕ) ≠ 0 → centeredDiffSymbol C (fourierAngle m ℓ) ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun ν : ℝ ↦ centeredDiffStencilThetaMatrix m C θ ν 0 0)
      atTop (𝓝 (1 - ((m : ℝ) - 1) / ((m : ℝ) * θ))) := by
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m C))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m C) := by
    simpa [centeredDiffStencilMatrix_def] using transpose_centeredDiffStencilMatrix (by omega) C
  simp_rw [centeredDiffStencilThetaMatrix_apply, centeredDiffStencilMatrix_def]
  exact tendsto_thetaStepMatrix_zero_zero_atTop (by omega) hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow hm C)
    (by rw [fourierAngle_zero, centeredDiffSymbol_zero])
    (fun ℓ hℓ ↦ hψ_ne ℓ fun h0 ↦ hℓ (Fin.ext h0)) hθ

/-- Large-CFL limit `lim_{ν → +∞} M_{0, j} = 1 / (m θ)` for every off-diagonal first-row entry
`j ≠ 0` of the `(2p + 1)`-point centered difference `θ`-method when `1 ≤ p`, `2p + 1 ≤ m`,
`ψ(ξ_ℓ) ≠ 0` for all `ℓ ≠ 0`, and `θ > 0`. -/
theorem tendsto_centeredDiffStencilTheta_firstRow_atTop {m p : ℕ} [NeZero m]
    (hp : 1 ≤ p) (hm : 2 * p + 1 ≤ m) (C : Fin p → ℝ)
    (hψ_ne : ∀ ℓ : Fin m, (ℓ : ℕ) ≠ 0 → centeredDiffSymbol C (fourierAngle m ℓ) ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) {j : Fin m} (hj : j ≠ 0) :
    Tendsto (fun ν : ℝ ↦ centeredDiffStencilThetaMatrix m C θ ν 0 j)
      atTop (𝓝 (1 / ((m : ℝ) * θ))) := by
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m C))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m C) := by
    simpa [centeredDiffStencilMatrix_def] using transpose_centeredDiffStencilMatrix (by omega) C
  simp_rw [centeredDiffStencilThetaMatrix_apply, centeredDiffStencilMatrix_def]
  exact tendsto_thetaStepMatrix_firstRow_atTop (by omega) hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow hm C)
    (by rw [fourierAngle_zero, centeredDiffSymbol_zero])
    (fun ℓ hℓ ↦ hψ_ne ℓ fun h0 ↦ hℓ (Fin.ext h0)) hθ hj

/-- **General odd-grid large-CFL positivity for `(2p + 1)`-point centered difference schemes**:
when `2p + 1 ≤ m`, `p ≥ 1`, `(m - 1) / m ≤ θ`, and `ψ(ξ_ℓ) ≠ 0` for all `ℓ ≠ 0`, there exists
`ν₀ > 0` such that `centeredDiffStencilThetaMatrix m C θ ν` is entrywise non-negative for all
`ν ≥ ν₀`. -/
theorem exists_cfl_forall_isEntrywiseNonneg_centeredDiffStencilTheta_of_odd {m p : ℕ}
    (hp : 1 ≤ p) (hm : 2 * p + 1 ≤ m) (C : Fin p → ℝ)
    (hψ_ne : ∀ ℓ : Fin m, (ℓ : ℕ) ≠ 0 → centeredDiffSymbol C (fourierAngle m ℓ) ≠ 0)
    {θ : ℝ} (hθ : ((m : ℝ) - 1) / (m : ℝ) ≤ θ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → (centeredDiffStencilThetaMatrix m C θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  have hskew : (Matrix.rowCirculant (centeredDiffFirstRow m C))ᵀ =
      -Matrix.rowCirculant (centeredDiffFirstRow m C) := by
    simpa [centeredDiffStencilMatrix_def] using transpose_centeredDiffStencilMatrix (by omega) C
  rcases exists_cfl_forall_isEntrywiseNonneg_thetaStepMatrix_of_nonzero_modes (by omega) hskew
    (rowCirculantEigenvalues_centeredDiffFirstRow hm C)
    (by rw [fourierAngle_zero, centeredDiffSymbol_zero])
    (fun ℓ hℓ ↦ hψ_ne ℓ fun h0 ↦ hℓ (Fin.ext h0)) hθ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, fun ν hν ↦ by
    rw [centeredDiffStencilThetaMatrix_def, centeredDiffStencilMatrix_def]; exact hν₀ ν hν⟩

/-- **Odd-grid large-CFL positivity for the fourth-order centered `θ`-method** (`m ≥ 5` odd,
`θ ∈ [(m - 1) / m, 1]`). -/
theorem exists_cfl_forall_isEntrywiseNonneg_centeredDiff4ThetaMatrix_of_odd {m : ℕ} (hm : 5 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → (centeredDiff4ThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  simp_rw [centeredDiff4ThetaMatrix_def]
  refine exists_cfl_forall_isEntrywiseNonneg_centeredDiffStencilTheta_of_odd
    (by omega) (by omega) centeredDiff4Coeffs (fun ℓ hℓ ↦ ?_) hθ.1
  rw [centeredDiffSymbol_four_eq]
  have hsin_ne := sin_fourierAngle_ne_zero_of_odd hodd (fun h0 : ℓ = 0 ↦ hℓ (by rw [h0]; rfl))
  have hcos : 0 < 4 - Real.cos (fourierAngle m ℓ) := by
    linarith [Real.cos_le_one (fourierAngle m ℓ)]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hsin_ne) hcos.ne'

/-- For odd `m ≥ 5` and `θ ∈ [(m - 1) / m, 1]`, there exists `ν₀ > 0` such that the fourth-order
centered `θ`-method is positivity preserving for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_odd {m : ℕ}
    (hm : 5 ≤ m) (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → IsFullyDiscretePosPreserving (centeredDiff4ThetaMatrix m θ ν) := by
  simp_rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact exists_cfl_forall_isEntrywiseNonneg_centeredDiff4ThetaMatrix_of_odd hm hodd hθ

/-- **Odd-grid large-CFL positivity for the sixth-order centered `θ`-method** (`m ≥ 7` odd,
`θ ∈ [(m - 1) / m, 1]`). -/
theorem exists_cfl_forall_isEntrywiseNonneg_centeredDiff6ThetaMatrix_of_odd {m : ℕ} (hm : 7 ≤ m)
    (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → (centeredDiff6ThetaMatrix m θ ν).IsEntrywiseNonneg := by
  have : NeZero m := ⟨by omega⟩
  simp_rw [centeredDiff6ThetaMatrix_def]
  refine exists_cfl_forall_isEntrywiseNonneg_centeredDiffStencilTheta_of_odd
    (by omega) (by omega) centeredDiff6Coeffs (fun ℓ hℓ ↦ ?_) hθ.1
  rw [centeredDiffSymbol_six_eq, Real.cos_two_mul]
  have hsin_ne := sin_fourierAngle_ne_zero_of_odd hodd (fun h0 : ℓ = 0 ↦ hℓ (by rw [h0]; rfl))
  have hquad : 0 < 23 - 9 * Real.cos (fourierAngle m ℓ) +
      (2 * (Real.cos (fourierAngle m ℓ)) ^ 2 - 1) := by
    nlinarith [sq_nonneg (Real.cos (fourierAngle m ℓ) - 9 / 4)]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hsin_ne) hquad.ne'

/-- For odd `m ≥ 7` and `θ ∈ [(m - 1) / m, 1]`, there exists `ν₀ > 0` such that the sixth-order
centered `θ`-method is positivity preserving for all `ν ≥ ν₀`. -/
theorem exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_of_odd {m : ℕ}
    (hm : 7 ≤ m) (hodd : Odd m) {θ : ℝ} (hθ : θ ∈ Set.Icc (((m : ℝ) - 1) / (m : ℝ)) 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      ∀ ν : ℝ, ν₀ ≤ ν → IsFullyDiscretePosPreserving (centeredDiff6ThetaMatrix m θ ν) := by
  simp_rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact exists_cfl_forall_isEntrywiseNonneg_centeredDiff6ThetaMatrix_of_odd hm hodd hθ

/-- Concrete non-vacuity witness on `m = 5` and backward Euler `θ = 1`: there exists `ν > 0` for
which `centeredDiff4ThetaMatrix 5 1 ν` is entrywise non-negative. -/
theorem exists_centeredDiff4ThetaMatrix_isEntrywiseNonneg_witness :
    ∃ ν : ℝ, 0 < ν ∧ (centeredDiff4ThetaMatrix 5 1 ν).IsEntrywiseNonneg := by
  rcases exists_cfl_forall_isEntrywiseNonneg_centeredDiff4ThetaMatrix_of_odd (m := 5) (by omega)
    ⟨2, rfl⟩ (θ := 1) ⟨by norm_num, le_rfl⟩ with ⟨ν₀, hν₀_pos, hν₀⟩
  exact ⟨ν₀, hν₀_pos, hν₀ ν₀ le_rfl⟩

end Papers.arxiv_2105_07403
