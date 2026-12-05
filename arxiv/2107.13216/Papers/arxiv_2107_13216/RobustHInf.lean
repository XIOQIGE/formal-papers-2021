module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13216.NominalHInf

import Papers.arxiv_2107_13216.Stabilizability

/-!
# Robust $H_\infty$ Output-Feedback Controller Synthesis Under Parametric Uncertainties

This module formalizes Section V and the Appendix (`\label{delta}`, `\label{conun}`, `Remark 2`,
`Theorem 3` / `\label{lmiun}`, `Remark 3`) of the source paper:

1. **Structured parametric uncertainty and Remark 2 (`IsAdmissibleUncertainty`)**:
   - Norm-bounded uncertainty `ΔA = L * F * R` with `Fᵀ * F ≤ 1` (`(1 - Fᵀ * F).PosSemidef`,
     `IsAdmissibleUncertainty F`).
   - `remark2_scaled_uncertainty_bound` proves that for `L = ϱ • 1`, `R = ρ • 1` with `0 < ρ * ϱ`
     and `ρ * ϱ = (1 / 2) * √(∑ i, ∑ j, (aMax i j - aMin i j)^2)`, any entrywise perturbation
     `|ΔA i j| ≤ (1 / 2) * (aMax i j - aMin i j)` factors as `ΔA = L * F * R` with
     `IsAdmissibleUncertainty F`. `remark2_exists_factorization` covers the degenerate `aMax = aMin`
     (`ρ * ϱ = 0`) boundary case as well.
2. **Repaired Robust $H_\infty$ Synthesis Theorem (`Theorem 3`, `\label{lmiun}`, `Remark 3`)**:
   - `robustLmiGamma11`, `robustLmiGamma12`, `robustLmiGamma22`, and `robustLmiMatrix` formalize
     LMI `(33)` with columns 4 and 5 of `Γ₁₂` aligned with `Υ₃` (`δ = 1`, `IEEE_ITS.tex:1060-1064`),
     placing `X * Rᵀ` in block row 1 / column 4 and `Y * L` in block row 2 / column 5.
   - `robust_hinf_synthesis` proves that strict feasibility of `(33)` yields a single dynamic
     output-feedback controller `K = reconstructedController A_N B C X Y Ahat Bhat Chat`
     (`Remark 3`) that simultaneously stabilizes `A_N + L * F * R` and guarantees
     `RobustControl.hInftyNorm (transferFunction ...) < γ` and time-domain $L^2$ gain `≤ γ ^ 2`
     for every admissible `F` (`(1 - Fᵀ * F).PosSemidef`).
3. **Ring-road infeasibility (`robust_lmi_infeasible_ringRoad`)**:
   - For any ring-road platoon (`n ≥ 2`), taking `F = 0` shows strict LMI `(33)` is infeasible.

## Source correspondence

- `\label{delta}`, `\label{conun}`, `Remark 2` (Section V): `IsAdmissibleUncertainty`,
  `remark2_scaled_uncertainty_bound`, `remark2_exists_factorization`.
- `Theorem 3` (`\label{lmiun}`, `\label{uncertain}`), `Remark 3`, Appendix proof (`\label{si44}`):
  `robustLmiGamma11`, `robustLmiGamma12`, `robustLmiGamma22`, `robustLmiMatrix`,
  `negDef_nomLmiMatrix_of_robustLmiMatrix`, `robust_hinf_synthesis`,
  `robust_lmi_infeasible_ringRoad`.

## Formalization Notes

- In `Remark 2` (`IEEE_ITS.tex:771`), `||F|| = (ρ ϱ)⁻¹ ||ΔA||` requires `ρ ϱ > 0`; when
  `a_{ij,max} = a_{ij,min}` everywhere (`ρ ϱ = 0`), `remark2_exists_factorization` handles the
  zero-uncertainty boundary case via `F = 0`.
- In `Theorem 3` (`\label{lmiun}`, `IEEE_ITS.tex:795`) and the Appendix (`IEEE_ITS.tex:1091`),
  columns 4 and 5 of `Γ₁₂` are printed swapped (`[X Rᵀ, 0, 0, Y L, 0; 0, Rᵀ, Y L, 0, X Rᵀ]`),
  which does not match `Υ₃` (`δ = 1`) in `IEEE_ITS.tex:1060-1064` and is refutable by a concrete
  feasible witness (see `RobustNonvacuity.lean`). Unswapping columns 4 and 5 restores Theorem 3.
- On a ring-road (`n ≥ 2`), strict LMI `(33)` is infeasible (`robust_lmi_infeasible_ringRoad`)
  because the uncontrollable zero mode (`Property 2`) persists at `F = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix
open scoped MatrixOrder

/-! ### 1. Structured Parametric Uncertainty and Remark 2 (`\label{delta}`, `\label{conun}`) -/

section UncertaintyBound

/-- Admissibility condition `Fᵀ * F ≤ 1` (`(1 - Fᵀ * F).PosSemidef`, `\label{conun}`) for a
norm-bounded uncertainty matrix `F`. -/
def IsAdmissibleUncertainty {p q : Type*} [Fintype p] [DecidableEq q]
    (F : Matrix p q ℝ) : Prop :=
  (1 - Fᵀ * F).PosSemidef

@[simp] lemma isAdmissibleUncertainty_iff {p q : Type*} [Fintype p] [DecidableEq q]
    (F : Matrix p q ℝ) :
    IsAdmissibleUncertainty F ↔ (1 - Fᵀ * F).PosSemidef := Iff.rfl

theorem isAdmissibleUncertainty_iff_l2OpNorm_le_one {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (F : Matrix p q ℝ) :
    IsAdmissibleUncertainty F ↔ Matrix.l2OpNorm F ≤ 1 :=
  (l2OpNorm_le_one_iff F).symm

/-- **Remark 2 (`IEEE_ITS.tex:770-772`, scalar uncertainty envelope)**:
If `|ΔA i j| ≤ (1 / 2) * (aMax i j - aMin i j)` for all `i, j`, and `0 < ρ * ϱ` satisfies
`ρ * ϱ = (1 / 2) * √(∑ i, ∑ j, (aMax i j - aMin i j)^2)`, then setting `L = ϱ • 1`, `R = ρ • 1`,
and `F = (ρ * ϱ)⁻¹ • ΔA` gives `ΔA = L * F * R` and `IsAdmissibleUncertainty F`. -/
theorem remark2_scaled_uncertainty_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ΔA aMin aMax : Matrix ι ι ℝ)
    (hEntry : ∀ i j : ι, |ΔA i j| ≤ (1 / 2 : ℝ) * (aMax i j - aMin i j))
    {ρ ϱ : ℝ} (hρϱ_pos : 0 < ρ * ϱ)
    (hρϱ_eq : ρ * ϱ = (1 / 2 : ℝ) * Real.sqrt (∑ i : ι, ∑ j : ι, (aMax i j - aMin i j) ^ 2)) :
    let L : Matrix ι ι ℝ := ϱ • 1
    let R : Matrix ι ι ℝ := ρ • 1
    let F : Matrix ι ι ℝ := (ρ * ϱ)⁻¹ • ΔA
    ΔA = L * F * R ∧ IsAdmissibleUncertainty F := by
  intro L R F
  refine ⟨?_, ?_⟩
  · dsimp only [L, R, F]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
    have hcoeff : ρ * ϱ * (ρ * ϱ)⁻¹ = 1 := mul_inv_cancel₀ hρϱ_pos.ne'
    rw [hcoeff, one_smul]
  · rw [isAdmissibleUncertainty_iff_l2OpNorm_le_one]
    have hfrob_le : frobNorm ΔA ≤ ρ * ϱ := by
      have hsq : frobNorm ΔA ^ 2 ≤
          ((1 / 2 : ℝ) * Real.sqrt (∑ i : ι, ∑ j : ι, (aMax i j - aMin i j) ^ 2)) ^ 2 := by
        rw [frobNorm_sq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have habs := hEntry i j
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * (aMax i j - aMin i j) :=
          le_trans (abs_nonneg _) habs
        have hsq_ij : |ΔA i j| ^ 2 ≤ ((1 / 2 : ℝ) * (aMax i j - aMin i j)) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) hnonneg).mpr habs
        rw [sq_abs] at hsq_ij
        linarith [show ((1 / 2 : ℝ) * (aMax i j - aMin i j)) ^ 2 =
          (1 / 2 : ℝ) ^ 2 * (aMax i j - aMin i j) ^ 2 by ring]
      rw [← hρϱ_eq] at hsq
      exact (sq_le_sq₀ (frobNorm_nonneg ΔA) hρϱ_pos.le).mp hsq
    have hnormF : Matrix.l2OpNorm F = (ρ * ϱ)⁻¹ * Matrix.l2OpNorm ΔA := by
      dsimp only [F]
      rw [Matrix.l2OpNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρϱ_pos)]
    calc
      Matrix.l2OpNorm F = (ρ * ϱ)⁻¹ * Matrix.l2OpNorm ΔA := hnormF
      _ ≤ (ρ * ϱ)⁻¹ * frobNorm ΔA :=
          mul_le_mul_of_nonneg_left (l2OpNorm_le_frobNorm ΔA) (inv_nonneg.mpr hρϱ_pos.le)
      _ ≤ (ρ * ϱ)⁻¹ * (ρ * ϱ) :=
          mul_le_mul_of_nonneg_left hfrob_le (inv_nonneg.mpr hρϱ_pos.le)
      _ = 1 := inv_mul_cancel₀ hρϱ_pos.ne'

/-- **Remark 2 (unconditional factorization)**: Even when `aMax = aMin` everywhere (`ρ * ϱ = 0`),
any matrix `ΔA` satisfying `|ΔA i j| ≤ (1 / 2) * (aMax i j - aMin i j)` admits a factorization
`ΔA = L * F * R` with `IsAdmissibleUncertainty F`. -/
theorem remark2_exists_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ΔA aMin aMax : Matrix ι ι ℝ)
    (hEntry : ∀ i j : ι, |ΔA i j| ≤ (1 / 2 : ℝ) * (aMax i j - aMin i j)) :
    ∃ (L F R : Matrix ι ι ℝ), ΔA = L * F * R ∧ IsAdmissibleUncertainty F := by
  let S : ℝ := ∑ i : ι, ∑ j : ι, (aMax i j - aMin i j) ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · refine ⟨0, 0, 0, ?_, ?_⟩
    · ext i j
      have hsum_i : (∑ j' : ι, (aMax i j' - aMin i j') ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hS0 i (Finset.mem_univ i)
      have hsq_ij : (aMax i j - aMin i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_i j (Finset.mem_univ j)
      have hdiff0 : aMax i j - aMin i j = 0 := sq_eq_zero_iff.mp hsq_ij
      have habs0 := hEntry i j
      rw [hdiff0, mul_zero] at habs0
      have hij0 : ΔA i j = 0 := abs_nonpos_iff.mp habs0
      simp [hij0]
    · simp [IsAdmissibleUncertainty, Matrix.PosSemidef.one]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let ρ : ℝ := (1 / 2 : ℝ) * Real.sqrt S
    have hρ_pos : 0 < ρ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hS_pos)
    have h1 : 0 < ρ * 1 := by simpa using hρ_pos
    have h2 : ρ * 1 = (1 / 2 : ℝ) * Real.sqrt S := by ring
    exact ⟨(1 : ℝ) • 1, (ρ * 1)⁻¹ • ΔA, ρ • 1,
      remark2_scaled_uncertainty_bound ΔA aMin aMax hEntry h1 h2⟩

end UncertaintyBound

/-! ### 2. Repaired Robust $H_\infty$ Synthesis Theorem (`Theorem 3`, `\label{lmiun}`) -/

section RobustLMI

variable {stateIdx measIdx ctrlIdx distIdx perfIdx uncLeftIdx uncRightIdx : Type*}
variable [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx]
variable [Fintype distIdx] [Fintype perfIdx] [Fintype uncLeftIdx] [Fintype uncRightIdx]
variable [DecidableEq stateIdx] [DecidableEq distIdx] [DecidableEq perfIdx]
variable [DecidableEq uncLeftIdx] [DecidableEq uncRightIdx]

/-- Top-left `4 × 4` block `Γ₁₁` of the robust $H_\infty$ LMI `(33)` (`\label{lmiun}`). -/
def robustLmiGamma11
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (ε₁ ε₂ ε₃ η : ℝ) :
    Matrix ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx))
      ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ℝ :=
  let M11 := AN * X + X * ANᵀ + B * Chat + Chatᵀ * Bᵀ + (ε₁ + ε₂) • (L * Lᵀ)
  let M12 := Ahatᵀ + AN
  let M22 := ANᵀ * Y + Y * AN + Bhat * C + Cᵀ * Bhatᵀ + ε₃ • (Rᵀ * R)
  let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
  fromBlocks
    (fromBlocks M11 M12 M12ᵀ M22)
    (fromBlocks Bd M14 (Y * Bd) Czᵀ)
    (fromBlocks Bdᵀ (Bdᵀ * Y) (Cz * X + Dz * Chat) Cz)
    (fromBlocks (-(η • (1 : Matrix distIdx distIdx ℝ))) 0 0 (-(1 : Matrix perfIdx perfIdx ℝ)))

omit [Fintype distIdx] [Fintype perfIdx] [DecidableEq stateIdx]
  [DecidableEq uncLeftIdx] [DecidableEq uncRightIdx] in
lemma robustLmiGamma11_def
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (ε₁ ε₂ ε₃ η : ℝ) :
    robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η =
      let M11 := AN * X + X * ANᵀ + B * Chat + Chatᵀ * Bᵀ + (ε₁ + ε₂) • (L * Lᵀ)
      let M12 := Ahatᵀ + AN
      let M22 := ANᵀ * Y + Y * AN + Bhat * C + Cᵀ * Bhatᵀ + ε₃ • (Rᵀ * R)
      let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
      fromBlocks
        (fromBlocks M11 M12 M12ᵀ M22)
        (fromBlocks Bd M14 (Y * Bd) Czᵀ)
        (fromBlocks Bdᵀ (Bdᵀ * Y) (Cz * X + Dz * Chat) Cz)
        (fromBlocks (-(η • (1 : Matrix distIdx distIdx ℝ))) 0 0
          (-(1 : Matrix perfIdx perfIdx ℝ))) := rfl

/-- Repaired `4 × 5` off-diagonal block `Γ₁₂` of the robust $H_\infty$ LMI `(33)` (`\label{lmiun}`),
matching Appendix `Υ₃` (`δ = 1`, `IEEE_ITS.tex:1060-1064`) with `X * Rᵀ` in column 4 and `Y * L`
in column 5. -/
def robustLmiGamma12
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    (X Y : Matrix stateIdx stateIdx ℝ) :
    Matrix ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx))
      ((uncRightIdx ⊕ uncRightIdx) ⊕ (uncLeftIdx ⊕ (uncRightIdx ⊕ uncLeftIdx))) ℝ :=
  fromRows
    (fromRows
      (fromCols (fromCols (X * Rᵀ) 0) (fromCols 0 (fromCols (X * Rᵀ) 0)))
      (fromCols (fromCols 0 Rᵀ) (fromCols (Y * L) (fromCols 0 (Y * L)))))
    0

/-- Bottom-right `5 × 5` block-diagonal scaling matrix
`Γ₂₂ = -diag(ε₁ I, ε₂ I, ε₃ I, I, I)` of LMI `(33)` (`\label{lmiun}`). -/
def robustLmiGamma22 (ε₁ ε₂ ε₃ : ℝ) :
    Matrix ((uncRightIdx ⊕ uncRightIdx) ⊕ (uncLeftIdx ⊕ (uncRightIdx ⊕ uncLeftIdx)))
      ((uncRightIdx ⊕ uncRightIdx) ⊕ (uncLeftIdx ⊕ (uncRightIdx ⊕ uncLeftIdx))) ℝ :=
  fromBlocks
    (fromBlocks (-(ε₁ • (1 : Matrix uncRightIdx uncRightIdx ℝ))) 0 0
      (-(ε₂ • (1 : Matrix uncRightIdx uncRightIdx ℝ))))
    0
    0
    (fromBlocks (-(ε₃ • (1 : Matrix uncLeftIdx uncLeftIdx ℝ))) 0 0
      (fromBlocks (-(1 : Matrix uncRightIdx uncRightIdx ℝ)) 0 0
        (-(1 : Matrix uncLeftIdx uncLeftIdx ℝ))))

omit [Fintype uncLeftIdx] [Fintype uncRightIdx] in
lemma robustLmiGamma22_def (ε₁ ε₂ ε₃ : ℝ) :
    robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃ =
      fromBlocks
        (fromBlocks (-(ε₁ • (1 : Matrix uncRightIdx uncRightIdx ℝ))) 0 0
          (-(ε₂ • (1 : Matrix uncRightIdx uncRightIdx ℝ))))
        0
        0
        (fromBlocks (-(ε₃ • (1 : Matrix uncLeftIdx uncLeftIdx ℝ))) 0 0
          (fromBlocks (-(1 : Matrix uncRightIdx uncRightIdx ℝ)) 0 0
            (-(1 : Matrix uncLeftIdx uncLeftIdx ℝ)))) :=
  rfl

/-- Full `9 × 9` block matrix `[[Γ₁₁, Γ₁₂], [Γ₁₂ᵀ, Γ₂₂]]` of the repaired robust $H_\infty$
synthesis LMI `(33)` (`\label{lmiun}`). -/
def robustLmiMatrix
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (ε₁ ε₂ ε₃ η : ℝ) :
    Matrix (((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ⊕
        ((uncRightIdx ⊕ uncRightIdx) ⊕ (uncLeftIdx ⊕ (uncRightIdx ⊕ uncLeftIdx))))
      (((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ⊕
        ((uncRightIdx ⊕ uncRightIdx) ⊕ (uncLeftIdx ⊕ (uncRightIdx ⊕ uncLeftIdx)))) ℝ :=
  fromBlocks
    (robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η)
    (robustLmiGamma12 L R X Y)
    (robustLmiGamma12 L R X Y)ᵀ
    (robustLmiGamma22 ε₁ ε₂ ε₃)

omit [Fintype uncLeftIdx] [Fintype uncRightIdx] in
private lemma neg_robustLmiGamma22_posDef [Finite uncLeftIdx] [Finite uncRightIdx]
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
      (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃)).PosDef := by
  have : Fintype uncLeftIdx := Fintype.ofFinite uncLeftIdx
  have : Fintype uncRightIdx := Fintype.ofFinite uncRightIdx
  have hneg : -(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃) =
      fromBlocks
        (fromBlocks (ε₁ • (1 : Matrix uncRightIdx uncRightIdx ℝ)) 0 0
          (ε₂ • (1 : Matrix uncRightIdx uncRightIdx ℝ)))
        0
        0
        (fromBlocks (ε₃ • (1 : Matrix uncLeftIdx uncLeftIdx ℝ)) 0 0
          (fromBlocks (1 : Matrix uncRightIdx uncRightIdx ℝ) 0 0
            (1 : Matrix uncLeftIdx uncLeftIdx ℝ))) := by
    rw [robustLmiGamma22]
    simp only [Matrix.fromBlocks_neg, neg_zero, neg_neg]
  rw [hneg, posDef_fromBlocks_diag, posDef_fromBlocks_diag, posDef_fromBlocks_diag,
    posDef_fromBlocks_diag]
  exact ⟨⟨Matrix.PosDef.one.smul hε₁, Matrix.PosDef.one.smul hε₂⟩,
    ⟨Matrix.PosDef.one.smul hε₃, ⟨Matrix.PosDef.one, Matrix.PosDef.one⟩⟩⟩

private lemma neg_robustLmiGamma22_inv {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ =
      fromBlocks
        (fromBlocks (ε₁⁻¹ • (1 : Matrix uncRightIdx uncRightIdx ℝ)) 0 0
          (ε₂⁻¹ • (1 : Matrix uncRightIdx uncRightIdx ℝ)))
        0
        0
        (fromBlocks (ε₃⁻¹ • (1 : Matrix uncLeftIdx uncLeftIdx ℝ)) 0 0
          (fromBlocks (1 : Matrix uncRightIdx uncRightIdx ℝ) 0 0
            (1 : Matrix uncLeftIdx uncLeftIdx ℝ))) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [robustLmiGamma22]
  simp only [Matrix.fromBlocks_neg, neg_zero, neg_neg, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
    smul_smul, Matrix.mul_one, smul_zero,
    inv_mul_cancel₀ hε₁.ne', inv_mul_cancel₀ hε₂.ne', inv_mul_cancel₀ hε₃.ne',
    one_smul, Matrix.fromBlocks_one]

omit [Fintype distIdx] [Fintype perfIdx] [DecidableEq stateIdx] in
private lemma robust_schur_expand
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (η : ℝ) :
    robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η +
      robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
        (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ =
      nomLmiMatrix AN B C Bd Cz Dz X Y Ahat Bhat Chat η +
        fromBlocks
          (fromBlocks
            ((ε₁ + ε₂) • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X))
            (0 : Matrix stateIdx stateIdx ℝ)
            (0 : Matrix stateIdx stateIdx ℝ)
            (ε₃ • (Rᵀ * R) + ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) +
              (Y * L) * (Y * L)ᵀ))
          (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ) := by
  have hX_symm : ∀ a b, X a b = X b a := fun a b ↦ by
    have h := congrFun (congrFun hX b) a
    simpa [Matrix.transpose_apply] using h
  have hY_symm : ∀ a b, Y a b = Y b a := fun a b ↦ by
    have h := congrFun (congrFun hY b) a
    simpa [Matrix.transpose_apply] using h
  have hYL_T : (Y * L)ᵀ = Lᵀ * Y := by
    rw [Matrix.transpose_mul, hY]
  have hquad : robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
      (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
      (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ =
      fromBlocks
        (fromBlocks
          (ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X))
          (0 : Matrix stateIdx stateIdx ℝ)
          (0 : Matrix stateIdx stateIdx ℝ)
          (ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) + (Y * L) * (Y * L)ᵀ))
        (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ) := by
    have h_inl_inl (i j : stateIdx) :
        (∑ x, (∑ x_1, X i x_1 * R x x_1) * ε₁⁻¹ * ∑ x_1, X j x_1 * R x x_1) +
        (∑ x, (∑ x_1, X i x_1 * R x x_1) * ∑ x_1, X j x_1 * R x x_1) =
        ε₁⁻¹ * (∑ x, (∑ x_1, X i x_1 * R x x_1) * ∑ x_1, R x x_1 * X x_1 j) +
        (∑ x, (∑ x_1, X i x_1 * R x x_1) * ∑ x_1, R x x_1 * X x_1 j) := by
      simp only [Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_)
        (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_)
      · rw [hX_symm j x₁]; ring
      · rw [hX_symm j x₁]; ring
    have h_inl_inr (i j : stateIdx) :
        (∑ x, R x i * ε₂⁻¹ * R x j) +
        ((∑ x, (∑ x_1, Y i x_1 * L x_1 x) * ε₃⁻¹ * ∑ x_1, Y j x_1 * L x_1 x) +
          (∑ x, (∑ x_1, Y i x_1 * L x_1 x) * ∑ x_1, Y j x_1 * L x_1 x)) =
        ε₂⁻¹ * (∑ x, R x i * R x j) +
        ε₃⁻¹ * (∑ x, (∑ x_1, Y i x_1 * L x_1 x) * ∑ x_1, L x_1 x * Y x_1 j) +
        (∑ x, (∑ x_1, Y i x_1 * L x_1 x) * ∑ x_1, L x_1 x * Y x_1 j) := by
      simp only [Finset.mul_sum]
      rw [add_assoc (∑ x, _)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun x _ ↦ by ring)
        (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_)
          (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_))
      · rw [hY_symm j x₁]; ring
      · rw [hY_symm j x₁]; ring
    rw [neg_robustLmiGamma22_inv hε₁ hε₂ hε₃, robustLmiGamma12]
    ext i j
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hYL_T, h_inl_inl, h_inl_inr]
  rw [hquad, robustLmiGamma11, nomLmiMatrix_def]
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp <;> ring

omit [Fintype distIdx] [Fintype perfIdx] [DecidableEq stateIdx] in
private lemma nomLmiMatrix_perturb_le [Finite distIdx] [Finite perfIdx]
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (η : ℝ)
    {F : Matrix uncLeftIdx uncRightIdx ℝ} (hF : IsAdmissibleUncertainty F) :
    nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y (Ahat + Y * (L * F * R) * X) Bhat Chat η ≤
      robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η +
        robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
          (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
          (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ := by
  have : Fintype distIdx := Fintype.ofFinite distIdx
  have : Fintype perfIdx := Fintype.ofFinite perfIdx
  rw [robust_schur_expand AN B C Bd Cz Dz L R hX hY Ahat Bhat Chat hε₁ hε₂ hε₃ η]
  have hy1 : (L * F * R) * X + X * (L * F * R)ᵀ ≤
      ε₁ • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) := by
    have h1 := young_matrix_ineq L F (R * X) hF (inv_pos.mpr hε₁)
    have hleft : L * F * (R * X) + (L * F * (R * X))ᵀ = (L * F * R) * X + X * (L * F * R)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, hX]
    have hright : (ε₁⁻¹)⁻¹ • (L * Lᵀ) + ε₁⁻¹ • ((R * X)ᵀ * (R * X)) =
        ε₁ • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) := by
      rw [inv_inv, Matrix.transpose_mul, hX]
    rwa [hleft, hright] at h1
  have hy2 : fromBlocks (0 : Matrix stateIdx stateIdx ℝ) (L * F * R) (L * F * R)ᵀ
      (0 : Matrix stateIdx stateIdx ℝ) ≤
      fromBlocks (ε₂ • (L * Lᵀ)) 0 0 (ε₂⁻¹ • (Rᵀ * R)) := by
    have h2 := young_matrix_ineq (fromRows L (0 : Matrix stateIdx uncLeftIdx ℝ)) F
      (fromCols (0 : Matrix uncRightIdx stateIdx ℝ) R) hF (inv_pos.mpr hε₂)
    have hleft : fromRows L (0 : Matrix stateIdx uncLeftIdx ℝ) * F *
        fromCols (0 : Matrix uncRightIdx stateIdx ℝ) R +
        (fromRows L (0 : Matrix stateIdx uncLeftIdx ℝ) * F *
          fromCols (0 : Matrix uncRightIdx stateIdx ℝ) R)ᵀ =
        fromBlocks 0 (L * F * R) (L * F * R)ᵀ 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.mul_fromCols, Matrix.mul_zero,
          Matrix.add_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
          Matrix.transpose_apply, add_zero, zero_add, Matrix.transpose_mul,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hright : (ε₂⁻¹)⁻¹ • (fromRows L (0 : Matrix stateIdx uncLeftIdx ℝ) *
        (fromRows L (0 : Matrix stateIdx uncLeftIdx ℝ))ᵀ) +
        ε₂⁻¹ • ((fromCols (0 : Matrix uncRightIdx stateIdx ℝ) R)ᵀ *
          fromCols (0 : Matrix uncRightIdx stateIdx ℝ) R) =
        fromBlocks (ε₂ • (L * Lᵀ)) 0 0 (ε₂⁻¹ • (Rᵀ * R)) := by
      rw [inv_inv]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply]
    rwa [hleft, hright] at h2
  have hy3 : fromBlocks (0 : Matrix stateIdx stateIdx ℝ) (X * (L * F * R)ᵀ * Y)
      (Y * (L * F * R) * X) (0 : Matrix stateIdx stateIdx ℝ) ≤
      fromBlocks ((X * Rᵀ) * (R * X)) 0 0 ((Y * L) * (Y * L)ᵀ) := by
    have h3 := young_matrix_ineq (fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L)) F
      (fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ)) hF zero_lt_one
    have hprod3 : fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) * F *
        fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ) =
        fromBlocks 0 0 (Y * (L * F * R) * X) 0 := by
      have h1 : fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) * F =
          fromRows 0 ((Y * L) * F) := by
        ext i j
        rcases i with i | i <;> simp [Matrix.mul_apply]
      have h2 : fromRows (0 : Matrix stateIdx uncRightIdx ℝ) ((Y * L) * F) *
          fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ) =
          fromBlocks 0 0 (((Y * L) * F) * (R * X)) 0 := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply]
      rw [h1, h2]
      congr 1
      simp only [Matrix.mul_assoc]
    have hleft : fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) * F *
        fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ) +
        (fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) * F *
          fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ))ᵀ =
        fromBlocks 0 (X * (L * F * R)ᵀ * Y) (Y * (L * F * R) * X) 0 := by
      rw [hprod3, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
      congr 1 <;> simp [Matrix.transpose_mul, hX, hY, Matrix.mul_assoc]
    have hright : (1 : ℝ)⁻¹ • (fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) *
        (fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L))ᵀ) +
        (1 : ℝ) • ((fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ))ᵀ *
          fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ)) =
        fromBlocks ((X * Rᵀ) * (R * X)) 0 0 ((Y * L) * (Y * L)ᵀ) := by
      have hDD : fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L) *
          (fromRows (0 : Matrix stateIdx uncLeftIdx ℝ) (Y * L))ᵀ =
          fromBlocks 0 0 0 ((Y * L) * (Y * L)ᵀ) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply]
        · simp only [Matrix.mul_apply, Matrix.fromRows_apply_inr, Matrix.transpose_apply,
            Matrix.fromBlocks_apply₂₂]
      have hSS : (fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ))ᵀ *
          fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ) =
          fromBlocks ((X * Rᵀ) * (R * X)) 0 0 0 := by
        have hSS0 : (fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ))ᵀ *
            fromCols (R * X) (0 : Matrix uncRightIdx stateIdx ℝ) =
            fromBlocks ((R * X)ᵀ * (R * X)) 0 0 0 := by
          ext i j
          rcases i with i | i <;> rcases j with j | j
          · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
              Matrix.fromBlocks_apply₁₁]
          · simp [Matrix.mul_apply]
          · simp [Matrix.mul_apply]
          · simp [Matrix.mul_apply]
        rw [hSS0, Matrix.transpose_mul, hX]
      rw [hDD, hSS, inv_one, one_smul, one_smul, Matrix.fromBlocks_add]
      simp
    rwa [hleft, hright] at h3
  have hy4 : (L * F * R)ᵀ * Y + Y * (L * F * R) ≤
      ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) + ε₃ • (Rᵀ * R) := by
    have h4 := young_matrix_ineq (Y * L) F R hF hε₃
    have hleft : (Y * L) * F * R + ((Y * L) * F * R)ᵀ = (L * F * R)ᵀ * Y + Y * (L * F * R) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, hY]
      abel
    rwa [hleft] at h4
  have hnom_symm : ∀ (A0 Ahat0 : Matrix stateIdx stateIdx ℝ),
      (nomLmiMatrix A0 B C Bd Cz Dz X Y Ahat0 Bhat Chat η)ᵀ =
        nomLmiMatrix A0 B C Bd Cz Dz X Y Ahat0 Bhat Chat η := by
    intro A0 Ahat0
    rw [nomLmiMatrix_def, Matrix.fromBlocks_transpose]
    congr 1
    · rw [Matrix.fromBlocks_transpose]
      congr 1 <;>
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          hX, hY] <;>
        abel
    · rw [Matrix.fromBlocks_transpose]
      congr 1 <;> simp [Matrix.transpose_mul, hX, hY]
    · rw [Matrix.fromBlocks_transpose]
      congr 1 <;> simp [Matrix.transpose_mul, hX, hY]
    · rw [Matrix.fromBlocks_transpose]
      simp
  have hdiff_mat : nomLmiMatrix AN B C Bd Cz Dz X Y Ahat Bhat Chat η +
      fromBlocks (fromBlocks
        ((ε₁ + ε₂) • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X))
        (0 : Matrix stateIdx stateIdx ℝ)
        (0 : Matrix stateIdx stateIdx ℝ)
        (ε₃ • (Rᵀ * R) + ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) +
          (Y * L) * (Y * L)ᵀ))
        (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ) -
      nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
        (Ahat + Y * (L * F * R) * X) Bhat Chat η =
      fromBlocks (fromBlocks
        ((ε₁ + ε₂) • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X) -
          ((L * F * R) * X + X * (L * F * R)ᵀ))
        (-((L * F * R) + X * (L * F * R)ᵀ * Y))
        (-((L * F * R)ᵀ + Y * (L * F * R) * X))
        (ε₃ • (Rᵀ * R) + ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) +
          (Y * L) * (Y * L)ᵀ - ((L * F * R)ᵀ * Y + Y * (L * F * R))))
        (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
        (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ) := by
    rw [nomLmiMatrix_def, nomLmiMatrix_def]
    ext i j
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.mul_assoc, hX, hY] <;> ring
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hy1 hy2 hy3 hy4
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_add, hnom_symm, hnom_symm]
    congr 2
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose]
    congr 1
    congr 1 <;>
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hX, hY]
  · set x₁ : stateIdx → ℝ := fun i ↦ v (Sum.inl (Sum.inl i))
    set x₂ : stateIdx → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
    set x₁₂ : stateIdx ⊕ stateIdx → ℝ := fun i ↦ v (Sum.inl i)
    rw [hdiff_mat]
    have hsplit_quad :
        star v ⬝ᵥ (fromBlocks (fromBlocks
          ((ε₁ + ε₂) • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X) -
            ((L * F * R) * X + X * (L * F * R)ᵀ))
          (-((L * F * R) + X * (L * F * R)ᵀ * Y))
          (-((L * F * R)ᵀ + Y * (L * F * R) * X))
          (ε₃ • (Rᵀ * R) + ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) +
            (Y * L) * (Y * L)ᵀ - ((L * F * R)ᵀ * Y + Y * (L * F * R))))
          (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ)) *ᵥ v =
        star x₁ ⬝ᵥ (ε₁ • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) -
          ((L * F * R) * X + X * (L * F * R)ᵀ)) *ᵥ x₁ +
        star x₂ ⬝ᵥ (ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) + ε₃ • (Rᵀ * R) -
          ((L * F * R)ᵀ * Y + Y * (L * F * R))) *ᵥ x₂ +
        star x₁₂ ⬝ᵥ (fromBlocks (ε₂ • (L * Lᵀ)) 0 0 (ε₂⁻¹ • (Rᵀ * R)) -
          fromBlocks 0 (L * F * R) (L * F * R)ᵀ 0) *ᵥ x₁₂ +
        star x₁₂ ⬝ᵥ (fromBlocks ((X * Rᵀ) * (R * X)) 0 0 ((Y * L) * (Y * L)ᵀ) -
          fromBlocks 0 (X * (L * F * R)ᵀ * Y) (Y * (L * F * R) * X) 0) *ᵥ x₁₂ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, x₁, x₂, x₁₂]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsplit_quad]
    have hq1 := hy1.2 x₁
    have hq4 := hy4.2 x₂
    have hq2 := hy2.2 x₁₂
    have hq3 := hy3.2 x₁₂
    linarith

omit [Fintype distIdx] [Fintype perfIdx] [DecidableEq stateIdx] in
/-- Schur complement equivalence for `robustLmiMatrix`: when `0 < ε₁, ε₂, ε₃` and `Xᵀ = X`,
`Yᵀ = Y`, `(-robustLmiMatrix ...).PosDef` is equivalent to negative definiteness of `nomLmiMatrix`
shifted by the uncertainty quadratic blocks. -/
theorem robustLmiMatrix_schur_iff [Finite distIdx] [Finite perfIdx]
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (η : ℝ) :
    (-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η).PosDef ↔
      (-(nomLmiMatrix AN B C Bd Cz Dz X Y Ahat Bhat Chat η +
        fromBlocks
          (fromBlocks
            ((ε₁ + ε₂) • (L * Lᵀ) + ε₁⁻¹ • ((X * Rᵀ) * (R * X)) + (X * Rᵀ) * (R * X))
            (0 : Matrix stateIdx stateIdx ℝ)
            (0 : Matrix stateIdx stateIdx ℝ)
            (ε₃ • (Rᵀ * R) + ε₂⁻¹ • (Rᵀ * R) + ε₃⁻¹ • ((Y * L) * (Y * L)ᵀ) +
              (Y * L) * (Y * L)ᵀ))
          (0 : Matrix (stateIdx ⊕ stateIdx) (distIdx ⊕ perfIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (stateIdx ⊕ stateIdx) ℝ)
          (0 : Matrix (distIdx ⊕ perfIdx) (distIdx ⊕ perfIdx) ℝ))).PosDef := by
  have : Fintype distIdx := Fintype.ofFinite distIdx
  have : Fintype perfIdx := Fintype.ofFinite perfIdx
  have hG22 : (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
      (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃)).PosDef :=
    neg_robustLmiGamma22_posDef hε₁ hε₂ hε₃
  have hneg : -robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η =
      fromBlocks
        (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η))
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))ᵀ
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃)) := by
    rw [robustLmiMatrix, Matrix.fromBlocks_neg, Matrix.transpose_neg]
  have hsub : -(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η) -
      (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)) *
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))ᵀ =
      -(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η +
        robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
          (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
          (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ) := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  rw [hneg, posDef_fromBlocks₂₂ _ _ hG22, hsub,
    robust_schur_expand AN B C Bd Cz Dz L R hX hY Ahat Bhat Chat hε₁ hε₂ hε₃ η]

omit [Fintype distIdx] [Fintype perfIdx] in
/-- If `0 < ε₁, ε₂, ε₃`, `(nomCouplingMatrix X Y).PosDef`, and
`(-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef`, then for
every admissible uncertainty `F` (`IsAdmissibleUncertainty F`), the perturbed nominal LMI
`(-nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2))`
is positive definite. -/
theorem negDef_nomLmiMatrix_of_robustLmiMatrix [Finite distIdx] [Finite perfIdx]
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (γ : ℝ)
    (hRob : (-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef)
    {F : Matrix uncLeftIdx uncRightIdx ℝ} (hF : IsAdmissibleUncertainty F) :
    (-nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
      (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2)).PosDef := by
  have : Fintype distIdx := Fintype.ofFinite distIdx
  have : Fintype perfIdx := Fintype.ofFinite perfIdx
  obtain ⟨hX, hY, _, _⟩ := isUnit_one_sub_mul_of_coupling hCpl
  have hG22 : (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
      (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃)).PosDef :=
    neg_robustLmiGamma22_posDef hε₁ hε₂ hε₃
  have hneg : -robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) =
      fromBlocks
        (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)))
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))ᵀ
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃)) := by
    rw [robustLmiMatrix, Matrix.fromBlocks_neg, Matrix.transpose_neg]
  have hSchur0 := (posDef_fromBlocks₂₂ _ _ hG22).mp (hneg ▸ hRob)
  have hsub0 : -(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)) -
      (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)) *
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
        (-(robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y))ᵀ =
      -(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
        robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
          (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
          (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ) := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  have hSchur : (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
      robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
        (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
        (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ)).PosDef := by
    rwa [hsub0] at hSchur0
  have hle : nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
        (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2) ≤
      robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
        robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
          (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx) (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
          (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ :=
    nomLmiMatrix_perturb_le AN B C Bd Cz Dz L R hX.isHermitian.eq hY.isHermitian.eq
      Ahat Bhat Chat hε₁ hε₂ hε₃ (γ ^ 2) hF
  have hsub_psd : (-(nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
        (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2)) -
      (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
        robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
          (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
            (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
          (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ))).PosSemidef := by
    have h := Matrix.le_iff.mp hle
    have heq : -(nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
          (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2)) -
        (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
          robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
            (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
              (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
            (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ)) =
        (robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
          robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
            (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
              (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
            (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ) -
        nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
          (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2) := by abel
    rwa [heq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · have hsum_eq : -(nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
          (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2)) =
        (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
          robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
            (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
              (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
            (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ)) +
        (-(nomLmiMatrix (AN + L * F * R) B C Bd Cz Dz X Y
            (Ahat + Y * (L * F * R) * X) Bhat Chat (γ ^ 2)) -
          (-(robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2) +
            robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y *
              (-(robustLmiGamma22 (uncLeftIdx := uncLeftIdx)
                (uncRightIdx := uncRightIdx) ε₁ ε₂ ε₃))⁻¹ *
              (robustLmiGamma12 (distIdx := distIdx) (perfIdx := perfIdx) L R X Y)ᵀ))) := by abel
    rw [hsum_eq]
    exact hSchur.isHermitian.add hsub_psd.isHermitian
  · have hpos1 := hSchur.dotProduct_mulVec_pos hx
    have hnonneg2 := hsub_psd.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hpos1 ⊢
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnonneg2
    linarith

open scoped Matrix.Norms.L2Operator in
/-- **Repaired Theorem 3 (`\label{lmiun}`, `Remark 3`)**:
If `(nomCouplingMatrix X Y).PosDef` and
`(-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef` with
`0 < ε₁, ε₂, ε₃, γ`, then the single reconstructed controller
`K = reconstructedController AN B C X Y Ahat Bhat Chat` (`Remark 3`) satisfies for **every**
admissible uncertainty `F` (`IsAdmissibleUncertainty F`) with `A = AN + L * F * R`:
1. Closed-loop Hurwitz stability `(closedLoopA A B C K).IsHurwitzStable`;
2. Pointwise frequency-domain norm bound `Matrix.l2OpNorm (transferFunction Acl Bcl Ccl ω) < γ`
   and strict continuous $H_\infty$ norm bound
   `RobustControl.hInftyNorm (transferFunction Acl Bcl Ccl) < γ`;
3. Time-domain $L^2$ disturbance attenuation `∫₀ᵀ ‖z(t)‖₂² dt ≤ γ² ∫₀ᵀ ‖d(t)‖₂² dt`. -/
theorem robust_hinf_synthesis
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncLeftIdx ℝ) (R : Matrix uncRightIdx stateIdx ℝ)
    {X Y : Matrix stateIdx stateIdx ℝ} (hCpl : (nomCouplingMatrix X Y).PosDef)
    (Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) {ε₁ ε₂ ε₃ γ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hγ : 0 < γ)
    (hRob : (-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef)
    {F : Matrix uncLeftIdx uncRightIdx ℝ} (hF : IsAdmissibleUncertainty F) :
    let K := reconstructedController AN B C X Y Ahat Bhat Chat
    let Acl := closedLoopA (AN + L * F * R) B C K
    let Bcl := closedLoopB Bd
    let Ccl := closedLoopC Cz Dz K.Ck
    Acl.IsHurwitzStable ∧
      (∀ ω : ℝ, Matrix.l2OpNorm (transferFunction Acl Bcl Ccl ω) < γ) ∧
      RobustControl.hInftyNorm (transferFunction Acl Bcl Ccl) < γ ∧
      (∀ (x : ℝ → stateIdx ⊕ stateIdx → ℝ) (d : ℝ → distIdx → ℝ),
        Continuous x → Continuous d → x 0 = 0 →
        (∀ t : ℝ, HasDerivAt x (Acl *ᵥ x t + Bcl *ᵥ d t) t) →
        ∀ T : ℝ, 0 ≤ T →
          (∫ t in (0 : ℝ)..T, (Ccl *ᵥ x t) ⬝ᵥ (Ccl *ᵥ x t)) ≤
            γ ^ 2 * (∫ t in (0 : ℝ)..T, d t ⬝ᵥ d t)) := by
  have hNom := negDef_nomLmiMatrix_of_robustLmiMatrix AN B C Bd Cz Dz L R hCpl
    Ahat Bhat Chat hε₁ hε₂ hε₃ γ hRob hF
  have hSyn := nominal_hinf_synthesis (AN + L * F * R) B C Bd Cz Dz hCpl
    (Ahat + Y * (L * F * R) * X) Bhat Chat hγ hNom
  have hK : reconstructedController (AN + L * F * R) B C X Y
      (Ahat + Y * (L * F * R) * X) Bhat Chat =
      reconstructedController AN B C X Y Ahat Bhat Chat := by
    simp only [reconstructedController_def, OutputFeedbackController.mk.injEq, and_true]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rwa [hK] at hSyn

end RobustLMI

/-! ### 3. Ring-Road Strict LMI `(33)` Infeasibility -/

section RingRoadInfeasibility

/-- **Ring-road strict LMI `(33)` infeasibility**:
For any ring-road mixed-traffic system (`n ≥ 2`), any observation matrix `C`, any performance
weights `w`, any uncertainty shape matrices `L, R`, and any `ε₁, ε₂, ε₃, γ > 0`, the strict
robust $H_\infty$ LMI `(33)` is infeasible (evaluating at the admissible zero perturbation `F = 0`
reduces to `nominal_lmi_infeasible_ringRoad`). -/
theorem robust_lmi_infeasible_ringRoad {n m : ℕ} (hn : 2 ≤ n)
    (p : MixedTrafficParams n) (C : Matrix (Fin m × Fin 2) (Fin n × Fin 2) ℝ)
    (w : PerfWeights .ringRoad)
    (L R : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (X Y Ahat : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (Bhat : Matrix (Fin n × Fin 2) (Fin m × Fin 2) ℝ)
    (Chat : Matrix (Fin (ctrlInputDim .ringRoad)) (Fin n × Fin 2) ℝ)
    {ε₁ ε₂ ε₃ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hγ : 0 < γ) :
    ¬ ((nomCouplingMatrix X Y).PosDef ∧
        (-robustLmiMatrix (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C (distMatrix n)
          (perfStateMatrix .ringRoad n w) (perfInputMatrix .ringRoad n w) L R
          X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef) := by
  rintro ⟨hCpl, hRob⟩
  have hF0 : IsAdmissibleUncertainty (0 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) := by
    simp [IsAdmissibleUncertainty, Matrix.PosSemidef.one]
  have hNom := negDef_nomLmiMatrix_of_robustLmiMatrix
    (stateMatrix .ringRoad p) (inputMatrix .ringRoad n) C (distMatrix n)
    (perfStateMatrix .ringRoad n w) (perfInputMatrix .ringRoad n w) L R hCpl
    Ahat Bhat Chat hε₁ hε₂ hε₃ γ hRob hF0
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hNom
  exact nominal_lmi_infeasible_ringRoad hn p C w X Y Ahat Bhat Chat hγ ⟨hCpl, hNom⟩

end RingRoadInfeasibility

end Papers.arxiv_2107_13216
