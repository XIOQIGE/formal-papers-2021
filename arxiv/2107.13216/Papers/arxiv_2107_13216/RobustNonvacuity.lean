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

public import Papers.arxiv_2107_13216.RobustHInf

/-!
# Open-Road Non-Vacuity and Written-LMI Counterexample for Section V

This module provides two decisive witnesses for Section V (`Theorem 3`, `\label{lmiun}`):

1. **Open-road non-vacuity of repaired Theorem 3 (`robust_openRoad_nonvacuity`)**:
   - On the `2`-vehicle open-road mixed-traffic system `unitMixedTrafficParams 2` with
     `unitPerfWeights .openRoad`, `cavObsMatrix 2`, `L = (1 / 64) • 1`, `R = (1 / 64) • 1`,
     `ε₁ = ε₂ = ε₃ = 1`, and `γ = 100`, the coupling LMI `(nomCouplingMatrix X Y).PosDef` and
     repaired robust LMI `(-robustLmiMatrix ...).PosDef` are jointly satisfiable.
2. **Counterexample to written Theorem 3 (`written_robust_lmi_counterexample`)**:
   - `writtenRobustLmiGamma12` and `writtenRobustLmiMatrix` formalize LMI `(33)` exactly as
     printed in `IEEE_ITS.tex:795` and `IEEE_ITS.tex:1091`, where columns 4 and 5 of `Γ₁₂` are
     swapped (`[X Rᵀ, 0, 0, Y L, 0; 0, Rᵀ, Y L, 0, X Rᵀ]`).
   - On a concrete `2 × 2` uncertain plant `(A_N, B, C, B_d, C_z, D_z, L, R)` with `γ = 1 / 2`,
     `written_robust_lmi_counterexample` constructs explicit `(X, Y, Â, B̂, Ĉ, ε₁, ε₂, ε₃)`
     satisfying both `(nomCouplingMatrix X Y).PosDef` and `(-writtenRobustLmiMatrix ...).PosDef`,
     while proving that **no** dynamic output-feedback controller `K` stabilizes `A_N + L * F * R`
     with `‖T_zd(i·0)‖₂ < 1 / 2` across all admissible uncertainties `Fᵀ * F ≤ 1`.

## Source correspondence

- `Theorem 3` (`\label{lmiun}`, `\label{uncertain}`, `IEEE_ITS.tex:776-805`) and Appendix
  (`IEEE_ITS.tex:1091`): `robust_openRoad_nonvacuity`, `writtenRobustLmiGamma12`,
  `writtenRobustLmiMatrix`, `written_robust_lmi_counterexample`.

## Formalization Notes

- In `IEEE_ITS.tex:795` and `IEEE_ITS.tex:1091`, `Γ₁₂` has `Y L` in `(1,4)` and `X Rᵀ` in `(2,5)`,
  contradicting `Υ₃` (`δ = 1`, `IEEE_ITS.tex:1060-1064`). `written_robust_lmi_counterexample`
  demonstrates that the printed LMI admits feasible solutions for plants with no robustly
  stabilizing `H_∞` output-feedback controller.
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix
open scoped MatrixOrder

/-! ### 1. Open-Road Non-Vacuity of Repaired Theorem 3 (`robust_openRoad_nonvacuity`) -/

section OpenRoadRobustWitness

private noncomputable def robustOpenRoadSchur :
    Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
  openRoadWitnessSchur -
    fromBlocks
      ((1 / 2048 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        (1 / 2048 : ℝ) • (openRoadWitnessX * openRoadWitnessX))
      0
      0
      ((1 / 2048 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        (1 / 2048 : ℝ) • (openRoadWitnessY * openRoadWitnessY))

private lemma robustOpenRoadSchur_symm : robustOpenRoadSchur.IsSymm := by
  ext i j
  rcases i with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases j with ⟨j, b⟩ | ⟨j, b⟩ <;>
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    · simp [robustOpenRoadSchur, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul, mul_comm,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        openRoadWitnessSchur_apply_inl_inl, openRoadWitnessSchur_apply_inl_inr,
        openRoadWitnessSchur_apply_inr_inl, openRoadWitnessSchur_apply_inr_inr,
        openRoadWitnessX_apply, openRoadWitnessY_apply]

private lemma robustOpenRoadSchur_posDef : robustOpenRoadSchur.PosDef := by
  refine posDef_of_scaled_strictDiagDom robustOpenRoadSchur robustOpenRoadSchur_symm
    (Sum.elim (fun _ ↦ 16) (fun _ ↦ 1)) ?_ ?_
  · intro k; rcases k with k | k <;> norm_num
  · intro k
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    rcases k with ⟨i, a⟩ | ⟨i, a⟩ <;> fin_cases i <;> fin_cases a <;>
      · simp [Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, robustOpenRoadSchur,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.mul_apply, Fintype.sum_prod_type,
          openRoadWitnessSchur_apply_inl_inl, openRoadWitnessSchur_apply_inl_inr,
          openRoadWitnessSchur_apply_inr_inl, openRoadWitnessSchur_apply_inr_inr,
          openRoadWitnessX_apply, openRoadWitnessY_apply]
        norm_num

/-- **Open-road robust LMI `(33)` non-vacuity**: On the `2`-vehicle open-road model
`unitMixedTrafficParams 2` with `unitPerfWeights .openRoad`, CAV-only measurements
`cavObsMatrix 2`, and `L = R = (1 / 64) • 1`, the coupling LMI `(nomCouplingMatrix X Y).PosDef`
and repaired robust $H_\infty$ LMI `(-robustLmiMatrix ...).PosDef` are jointly satisfiable. -/
theorem robust_openRoad_nonvacuity :
    let AN := stateMatrix .openRoad (unitMixedTrafficParams 2)
    let B := inputMatrix .openRoad 2
    let C := cavObsMatrix 2
    let Bd := distMatrix 2
    let Cz := perfStateMatrix .openRoad 2 (unitPerfWeights .openRoad)
    let Dz := perfInputMatrix .openRoad 2 (unitPerfWeights .openRoad)
    let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 64 : ℝ) • 1
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 64 : ℝ) • 1
    ∃ (X Y Ahat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (Bhat : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ)
      (Chat : Matrix (Fin (ctrlInputDim .openRoad)) (Fin 2 × Fin 2) ℝ)
      (ε₁ ε₂ ε₃ γ : ℝ),
      0 < ε₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧ 0 < γ ∧
        (nomCouplingMatrix X Y).PosDef ∧
        (-robustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef := by
  refine ⟨openRoadWitnessX, openRoadWitnessY, openRoadWitnessAhat,
    openRoadWitnessBhat, openRoadWitnessChat, 1, 1, 1, 100,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    openRoadWitness_coupling_posDef, ?_⟩
  let AN := stateMatrix .openRoad (unitMixedTrafficParams 2)
  let B := inputMatrix .openRoad 2
  let C := cavObsMatrix 2
  let Bd := distMatrix 2
  let Cz := perfStateMatrix .openRoad 2 (unitPerfWeights .openRoad)
  let Dz := perfInputMatrix .openRoad 2 (unitPerfWeights .openRoad)
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 64 : ℝ) • 1
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 64 : ℝ) • 1
  let X := openRoadWitnessX
  let Y := openRoadWitnessY
  let Ahat := openRoadWitnessAhat
  let Bhat := openRoadWitnessBhat
  let Chat := openRoadWitnessChat
  have hXsymm : Xᵀ = X := by
    ext ⟨i1, a1⟩ ⟨j1, b1⟩
    fin_cases i1 <;> fin_cases a1 <;> fin_cases j1 <;> fin_cases b1 <;>
      simp [X, openRoadWitnessX_apply]
  have hYsymm : Yᵀ = Y := by
    ext ⟨i1, a1⟩ ⟨j1, b1⟩
    fin_cases i1 <;> fin_cases a1 <;> fin_cases j1 <;> fin_cases b1 <;>
      simp [Y, openRoadWitnessY_apply]
  rw [(robustLmiMatrix_schur_iff AN B C Bd Cz Dz L R hXsymm hYsymm Ahat Bhat Chat
    zero_lt_one zero_lt_one zero_lt_one (100 ^ 2))]
  let E11 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (1 / 2048 : ℝ) • 1 + (1 / 2048 : ℝ) • (X * X)
  let E22 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (1 / 2048 : ℝ) • 1 + (1 / 2048 : ℝ) • (Y * Y)
  have hE11 : ((1 + 1 : ℝ) • (L * Lᵀ) + (1 : ℝ)⁻¹ • ((X * Rᵀ) * (R * X)) +
      (X * Rᵀ) * (R * X)) = E11 := by
    simp only [L, R, E11, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE22 : ((1 : ℝ) • (Rᵀ * R) + (1 : ℝ)⁻¹ • (Rᵀ * R) +
      (1 : ℝ)⁻¹ • ((Y * L) * (Y * L)ᵀ) + (Y * L) * (Y * L)ᵀ) = E22 := by
    simp only [L, R, E22, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, smul_smul, hYsymm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hE11, hE22]
  let M11 := AN * X + X * ANᵀ + B * Chat + Chatᵀ * Bᵀ
  let M12 := Ahatᵀ + AN
  let M22 := ANᵀ * Y + Y * AN + Bhat * C + Cᵀ * Bhatᵀ
  let M14 := X * Czᵀ + Chatᵀ * Dzᵀ
  let At := -(fromBlocks M11 M12 M12ᵀ M22)
  let Bt := -(fromBlocks Bd M14 (Y * Bd) Czᵀ)
  let Dt : Matrix (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad)))
      (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin (ctrlInputDim .openRoad))) ℝ :=
    fromBlocks ((100 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 1
  have hneg : -(nomLmiMatrix AN B C Bd Cz Dz X Y Ahat Bhat Chat (100 ^ 2) +
      fromBlocks (fromBlocks E11 0 0 E22) 0 0 0) =
      fromBlocks (At - fromBlocks E11 0 0 E22) Bt Btᵀ Dt := by
    simp only [At, Bt, Dt, M11, M12, M22, M14, sub_eq_add_neg, neg_add, nomLmiMatrix_def,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_transpose,
      Matrix.transpose_add, Matrix.transpose_transpose, neg_zero, add_zero, neg_neg]
    congr 1
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      hXsymm, hYsymm]
  have hDt : Dt.PosDef := (posDef_fromBlocks_diag _ _).mpr
    ⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one⟩
  have hschur_sub : (At - fromBlocks E11 0 0 E22) - Bt * Dt⁻¹ * Btᵀ = robustOpenRoadSchur := by
    calc
      (At - fromBlocks E11 0 0 E22) - Bt * Dt⁻¹ * Btᵀ
          = (At - Bt * Dt⁻¹ * Btᵀ) - fromBlocks E11 0 0 E22 := by abel
      _ = openRoadWitnessSchur - fromBlocks E11 0 0 E22 := by
          rw [openRoadWitness_schur_eq]
      _ = robustOpenRoadSchur := rfl
  rw [hneg, posDef_fromBlocks₂₂ (At - fromBlocks E11 0 0 E22) Bt hDt, hschur_sub]
  exact robustOpenRoadSchur_posDef

end OpenRoadRobustWitness

/-! ### 2. Counterexample to Written Theorem 3 (`written_robust_lmi_counterexample`) -/

section WrittenTheorem3Counterexample

variable {stateIdx measIdx ctrlIdx distIdx perfIdx uncIdx : Type*}
variable [Fintype stateIdx] [Fintype measIdx] [Fintype ctrlIdx]
variable [Fintype distIdx] [Fintype perfIdx] [Fintype uncIdx]
variable [DecidableEq stateIdx] [DecidableEq distIdx] [DecidableEq perfIdx]
variable [DecidableEq uncIdx]

/-- Off-diagonal block `Γ₁₂` as written in `IEEE_ITS.tex:795` and `IEEE_ITS.tex:1091`, where
columns 4 and 5 are swapped (`Y * L` in block `(1,4)` and `X * Rᵀ` in block `(2,5)`). -/
def writtenRobustLmiGamma12
    (L : Matrix stateIdx uncIdx ℝ) (R : Matrix uncIdx stateIdx ℝ)
    (X Y : Matrix stateIdx stateIdx ℝ) :
    Matrix ((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx))
      ((uncIdx ⊕ uncIdx) ⊕ (uncIdx ⊕ (uncIdx ⊕ uncIdx))) ℝ :=
  fromRows
    (fromRows
      (fromCols (fromCols (X * Rᵀ) 0) (fromCols 0 (fromCols (Y * L) 0)))
      (fromCols (fromCols 0 Rᵀ) (fromCols (Y * L) (fromCols 0 (X * Rᵀ)))))
    0

/-- Full LMI `(33)` as printed in `IEEE_ITS.tex:784-800` with `writtenRobustLmiGamma12`. -/
def writtenRobustLmiMatrix
    (AN : Matrix stateIdx stateIdx ℝ) (B : Matrix stateIdx ctrlIdx ℝ)
    (C : Matrix measIdx stateIdx ℝ) (Bd : Matrix stateIdx distIdx ℝ)
    (Cz : Matrix perfIdx stateIdx ℝ) (Dz : Matrix perfIdx ctrlIdx ℝ)
    (L : Matrix stateIdx uncIdx ℝ) (R : Matrix uncIdx stateIdx ℝ)
    (X Y Ahat : Matrix stateIdx stateIdx ℝ) (Bhat : Matrix stateIdx measIdx ℝ)
    (Chat : Matrix ctrlIdx stateIdx ℝ) (ε₁ ε₂ ε₃ η : ℝ) :
    Matrix (((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ⊕
        ((uncIdx ⊕ uncIdx) ⊕ (uncIdx ⊕ (uncIdx ⊕ uncIdx))))
      (((stateIdx ⊕ stateIdx) ⊕ (distIdx ⊕ perfIdx)) ⊕
        ((uncIdx ⊕ uncIdx) ⊕ (uncIdx ⊕ (uncIdx ⊕ uncIdx)))) ℝ :=
  fromBlocks
    (robustLmiGamma11 AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ η)
    (writtenRobustLmiGamma12 L R X Y)
    (writtenRobustLmiGamma12 L R X Y)ᵀ
    (robustLmiGamma22 ε₁ ε₂ ε₃)

private def cexAN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 1 else -1)

private def cexB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def cexC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

private def cexBd : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private def cexCz : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private def cexDz : Matrix (Fin 1) (Fin 1) ℝ := 0

private def cexL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0

private def cexR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 0

private def cexX : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 4) else 0

private def cexY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0

private def cexAhat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 1 then -3 else 0

private def cexBhat : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then -1 else -100

private def cexChat : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then -100 else -1

private lemma cex_coupling_posDef : (nomCouplingMatrix cexX cexY).PosDef := by
  have hsymm : (nomCouplingMatrix cexX cexY).IsSymm := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [nomCouplingMatrix_def, cexX, cexY]
  refine posDef_of_scaled_strictDiagDom (nomCouplingMatrix cexX cexY) hsymm
    (Sum.elim (fun i ↦ if i = 0 then 3 else 1) (fun i ↦ if i = 0 then 2 else 3)) ?_ ?_
  · intro k; rcases k with i | i <;> fin_cases i <;> norm_num
  · intro k
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    rcases k with i | i <;> fin_cases i <;>
      simp [nomCouplingMatrix_def, cexX, cexY] <;> norm_num

private def cexAt11 : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i : Fin 2 ↦ if i = 0 then (54 : ℝ) else 6

private def cexAt12 : Matrix (Fin 2) (Fin 2) ℝ := -(cexAhatᵀ + cexAN)

private def cexAt22 : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 70

private def cexAt : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks cexAt11 cexAt12 cexAt12ᵀ cexAt22

private def cexBt11 : Matrix (Fin 2) (Fin 1) ℝ := -cexBd

private def cexBt12 : Matrix (Fin 2) (Fin 1) ℝ := -(cexX * cexCzᵀ + cexChatᵀ * cexDzᵀ)

private def cexBt21 : Matrix (Fin 2) (Fin 1) ℝ := -(cexY * cexBd)

private def cexBt22 : Matrix (Fin 2) (Fin 1) ℝ := -cexCzᵀ

private def cexBt : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks cexBt11 cexBt12 cexBt21 cexBt22

private noncomputable def cexDt : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1

private lemma cex_neg_gamma22_eq :
    -(robustLmiGamma22 (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16) =
      fromBlocks
        (fromBlocks ((32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        0
        0
        (fromBlocks ((16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
            (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [robustLmiGamma22_def]
  simp only [Matrix.fromBlocks_neg, neg_zero, neg_neg]

private lemma cexY_mul_cexBd : cexY * cexBd = cexBd := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexY, cexBd, Matrix.mul_apply]

private lemma cexX_mul_cexCz_transpose : cexX * cexCzᵀ = cexCzᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cexX, cexCz, Matrix.mul_apply]

private lemma cex_written_lmi_schur_eq :
    -(robustLmiGamma11 cexAN cexB cexC cexBd cexCz cexDz cexL cexR
        cexX cexY cexAhat cexBhat cexChat 32 1 16 ((1 / 2 : ℝ) ^ 2) +
      writtenRobustLmiGamma12 cexL cexR cexX cexY *
        (-(robustLmiGamma22 (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16))⁻¹ *
        (writtenRobustLmiGamma12 cexL cexR cexX cexY)ᵀ) =
      fromBlocks cexAt cexBt cexBtᵀ cexDt := by
  have hG22_inv : (-(robustLmiGamma22 (uncLeftIdx := Fin 2)
      (uncRightIdx := Fin 2) 32 1 16))⁻¹ =
      fromBlocks
        (fromBlocks ((32 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          ((1 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        0
        0
        (fromBlocks ((16 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
            (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [cex_neg_gamma22_eq]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, smul_zero, one_smul, Matrix.fromBlocks_one]
    norm_num
  rw [hG22_inv, robustLmiGamma11_def]
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    fin_cases i <;> fin_cases j <;>
    · simp only [writtenRobustLmiGamma12, cexAt, cexAt11, cexAt12, cexAt22,
        cexY_mul_cexBd, cexX_mul_cexCz_transpose,
        cexBt, cexBt11, cexBt12, cexBt21, cexBt22, cexDt,
        Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [cexAN, cexB, cexC, cexBd, cexCz, cexDz, cexL, cexR, cexX, cexY,
        cexAhat, cexBhat, cexChat, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_one, Fin.sum_univ_two,
        transpose_add, transpose_transpose, transpose_apply, one_div, inv_pow,
        Fin.zero_eta, Fin.mk_one,
        Fin.isValue, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, inv_one,
        one_smul, fromBlocks_one, one_apply_eq, mul_one, ne_eq, one_ne_zero, zero_ne_one,
        not_false_eq_true, one_apply_ne, mul_zero, zero_mul, add_zero, zero_add,
        Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, neg_add_rev,
        transpose_neg, diagonal_apply_eq, ↓reduceIte];
        norm_num [Function.swap]

private lemma cex_written_lmi_posDef :
    (-writtenRobustLmiMatrix cexAN cexB cexC cexBd cexCz cexDz cexL cexR
      cexX cexY cexAhat cexBhat cexChat 32 1 16 ((1 / 2 : ℝ) ^ 2)).PosDef := by
  have hG22 :
      (-(robustLmiGamma22 (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16)).PosDef := by
    rw [cex_neg_gamma22_eq, posDef_fromBlocks_diag, posDef_fromBlocks_diag, posDef_fromBlocks_diag,
      posDef_fromBlocks_diag]
    exact ⟨⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num)⟩,
      ⟨Matrix.PosDef.one.smul (by norm_num), ⟨Matrix.PosDef.one, Matrix.PosDef.one⟩⟩⟩
  have hschur := (schur_negDef_iff
    (robustLmiGamma11 cexAN cexB cexC cexBd cexCz cexDz cexL cexR
      cexX cexY cexAhat cexBhat cexChat 32 1 16 ((1 / 2 : ℝ) ^ 2))
    (-(robustLmiGamma22 (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16))
    (writtenRobustLmiGamma12 (distIdx := Fin 1) (perfIdx := Fin 1) cexL cexR cexX cexY)ᵀ
    hG22).mpr
  rw [writtenRobustLmiMatrix]
  have hrew :
      (-(fromBlocks
          (robustLmiGamma11 cexAN cexB cexC cexBd cexCz cexDz cexL cexR
            cexX cexY cexAhat cexBhat cexChat 32 1 16 ((1 / 2 : ℝ) ^ 2))
          (writtenRobustLmiGamma12 (distIdx := Fin 1) (perfIdx := Fin 1) cexL cexR cexX cexY)
          (writtenRobustLmiGamma12 (distIdx := Fin 1) (perfIdx := Fin 1) cexL cexR cexX cexY)ᵀ
          (robustLmiGamma22 (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16))).PosDef =
      (-(fromBlocks
          (robustLmiGamma11 cexAN cexB cexC cexBd cexCz cexDz cexL cexR
            cexX cexY cexAhat cexBhat cexChat 32 1 16 ((1 / 2 : ℝ) ^ 2))
          ((writtenRobustLmiGamma12 (distIdx := Fin 1) (perfIdx := Fin 1) cexL cexR cexX cexY)ᵀ)ᵀ
          (writtenRobustLmiGamma12 (distIdx := Fin 1) (perfIdx := Fin 1) cexL cexR cexX cexY)ᵀ
          (-(-(robustLmiGamma22
            (uncLeftIdx := Fin 2) (uncRightIdx := Fin 2) 32 1 16))))).PosDef := by
    simp only [Matrix.transpose_transpose, neg_neg]
  rw [hrew]
  refine hschur ?_
  simp only [Matrix.transpose_transpose]
  have hDt : cexDt.PosDef := (posDef_fromBlocks_diag _ _).mpr
    ⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one⟩
  rw [cex_written_lmi_schur_eq, posDef_fromBlocks₂₂ cexAt cexBt hDt]
  let S11 : Matrix (Fin 2) (Fin 2) ℝ :=
    diagonal fun i : Fin 2 ↦ if i = 0 then (53 : ℝ) else 2
  let S22 : Matrix (Fin 2) (Fin 2) ℝ :=
    diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 66
  have hDt_inv : cexDt⁻¹ = fromBlocks ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [cexDt, Matrix.fromBlocks_multiply]; norm_num
  have hsub : cexAt - cexBt * cexDt⁻¹ * cexBtᵀ = fromBlocks S11 0 0 S22 := by
    rw [hDt_inv]
    simp only [cexAt, cexBt, sub_eq_add_neg, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      · simp only [cexAt11, cexAt12, cexAt22, S11, S22, cexBt11, cexBt12, cexBt21, cexBt22]
        simp only [cexAN, cexBd, cexCz, cexDz, cexX, cexY, cexAhat, cexChat, Matrix.mul_apply,
          Fin.isValue, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_add_rev,
          transpose_add, transpose_mul, transpose_transpose, Fin.zero_eta, Fin.mk_one,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.add_apply, diagonal_apply_eq, one_ne_zero, ↓reduceIte, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul, transpose_apply, Matrix.zero_apply];
          norm_num
  rw [hsub, posDef_fromBlocks_diag]
  refine ⟨Matrix.PosDef.diagonal fun k ↦ ?_, Matrix.PosDef.diagonal fun k ↦ ?_⟩ <;>
    fin_cases k <;> norm_num

private lemma cex_transfer_zero_entry {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A : Matrix idx idx ℝ) (B : Matrix idx (Fin 1) ℝ) (C : Matrix (Fin 1) idx ℝ)
    (hA : A.IsHurwitzStable) (v : idx → ℝ) (hv : (-A) *ᵥ v = B *ᵥ 1) :
    transferFunction A B C 0 0 0 = Complex.ofReal ((C *ᵥ v) 0) := by
  have hUnitC : IsUnit ((Complex.I * (0 : ℝ)) • (1 : Matrix idx idx ℂ) -
      A.map (algebraMap ℝ ℂ)) :=
    isUnit_complex_sub_of_hurwitz hA 0
  have hEqC : (Complex.I * (0 : ℝ)) • (1 : Matrix idx idx ℂ) -
      A.map (algebraMap ℝ ℂ) = (-A).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [Matrix.map_apply]
  rw [hEqC] at hUnitC
  let vC : idx → ℂ := fun i ↦ Complex.ofReal (v i)
  have hmv : ((-A).map (algebraMap ℝ ℂ)) *ᵥ vC = (B.map (algebraMap ℝ ℂ)) *ᵥ 1 := by
    ext i
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.one_apply, mul_one, vC] at hi ⊢
    exact_mod_cast hi
  have hinv_v : (((-A).map (algebraMap ℝ ℂ))⁻¹ *ᵥ ((B.map (algebraMap ℝ ℂ)) *ᵥ 1)) = vC := by
    rw [← hmv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitC), Matrix.one_mulVec]
  calc
    transferFunction A B C 0 0 0 =
        ((C.map (algebraMap ℝ ℂ) * ((-A).map (algebraMap ℝ ℂ))⁻¹ *
          (B.map (algebraMap ℝ ℂ))) *ᵥ 1) 0 := by
      rw [transferFunction_def, hEqC]
      simp [Matrix.mulVec, dotProduct]
    _ = ((C.map (algebraMap ℝ ℂ)) *ᵥ (((-A).map (algebraMap ℝ ℂ))⁻¹ *ᵥ
          ((B.map (algebraMap ℝ ℂ)) *ᵥ 1))) 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = ((C.map (algebraMap ℝ ℂ)) *ᵥ vC) 0 := by rw [hinv_v]
    _ = Complex.ofReal ((C *ᵥ v) 0) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, vC]
      push_cast
      rfl

/-- **Counterexample to written Theorem 3 (`\label{lmiun}`)**:
The LMI `(33)` as printed in `IEEE_ITS.tex:795` and `IEEE_ITS.tex:1091` (with columns 4 and 5 of
`Γ₁₂` swapped) admits an explicit feasible solution with `γ = 1 / 2` on a `2 × 2` uncertain plant
`(cexAN, cexB, cexC, cexBd, cexCz, cexDz, cexL, cexR)`, yet **no** full-order dynamic
output-feedback controller `K` stabilizes `cexAN + cexL * F * cexR` with `‖T_zd(0)‖₂ < 1 / 2`
for all admissible uncertainties `IsAdmissibleUncertainty F`. -/
theorem written_robust_lmi_counterexample :
    ∃ (AN L R : Matrix (Fin 2) (Fin 2) ℝ) (B Bd : Matrix (Fin 2) (Fin 1) ℝ)
      (C Cz : Matrix (Fin 1) (Fin 2) ℝ) (Dz : Matrix (Fin 1) (Fin 1) ℝ)
      (X Y Ahat : Matrix (Fin 2) (Fin 2) ℝ) (Bhat : Matrix (Fin 2) (Fin 1) ℝ)
      (Chat : Matrix (Fin 1) (Fin 2) ℝ) (ε₁ ε₂ ε₃ γ : ℝ),
      0 < ε₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧ 0 < γ ∧
      (nomCouplingMatrix X Y).PosDef ∧
      (-writtenRobustLmiMatrix AN B C Bd Cz Dz L R X Y Ahat Bhat Chat ε₁ ε₂ ε₃ (γ ^ 2)).PosDef ∧
      ∀ K : OutputFeedbackController (Fin 2) (Fin 1) (Fin 1),
        ∃ F : Matrix (Fin 2) (Fin 2) ℝ,
          IsAdmissibleUncertainty F ∧
          ¬ ((closedLoopA (AN + L * F * R) B C K).IsHurwitzStable ∧
            Matrix.l2OpNorm (transferFunction (closedLoopA (AN + L * F * R) B C K)
              (closedLoopB Bd) (closedLoopC Cz Dz K.Ck) 0) < γ) := by
  refine ⟨cexAN, cexL, cexR, cexB, cexBd, cexC, cexCz, cexDz,
    cexX, cexY, cexAhat, cexBhat, cexChat, 32, 1, 16, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    cex_coupling_posDef, cex_written_lmi_posDef, fun K ↦ ?_⟩
  by_contra hall
  push Not at hall
  let Fp : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Fm : Matrix (Fin 2) (Fin 2) ℝ := -1
  let F0 : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hFp_adm : IsAdmissibleUncertainty Fp := by
    rw [isAdmissibleUncertainty_iff]
    simp [Fp, Matrix.PosSemidef.zero]
  have hFm_adm : IsAdmissibleUncertainty Fm := by
    rw [isAdmissibleUncertainty_iff]
    simp [Fm, Matrix.PosSemidef.zero]
  have hF0_adm : IsAdmissibleUncertainty F0 := by
    rw [isAdmissibleUncertainty_iff]
    simp [F0, Matrix.PosSemidef.one]
  by_cases hHp : (closedLoopA (cexAN + cexL * Fp * cexR) cexB cexC K).IsHurwitzStable
  · by_cases hHm : (closedLoopA (cexAN + cexL * Fm * cexR) cexB cexC K).IsHurwitzStable
    · by_cases hH0 : (closedLoopA (cexAN + cexL * F0 * cexR) cexB cexC K).IsHurwitzStable
      · have hNp := (hall Fp hFp_adm).2
        have hNm := (hall Fm hFm_adm).2
        let Aclp := closedLoopA (cexAN + cexL * Fp * cexR) cexB cexC K
        let Aclm := closedLoopA (cexAN + cexL * Fm * cexR) cexB cexC K
        let Acl0 := closedLoopA (cexAN + cexL * F0 * cexR) cexB cexC K
        let Bcl := closedLoopB cexBd
        let Ccl := closedLoopC cexCz cexDz K.Ck
        have hUp_C : IsUnit ((-Aclp).map (algebraMap ℝ ℂ)) := by
          have h := isUnit_complex_sub_of_hurwitz hHp 0
          have heq : (Complex.I * (0 : ℝ)) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) -
              Aclp.map (algebraMap ℝ ℂ) = (-Aclp).map (algebraMap ℝ ℂ) := by
            ext i j; simp [Matrix.map_apply]
          rwa [heq] at h
        have hUm_C : IsUnit ((-Aclm).map (algebraMap ℝ ℂ)) := by
          have h := isUnit_complex_sub_of_hurwitz hHm 0
          have heq : (Complex.I * (0 : ℝ)) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) -
              Aclm.map (algebraMap ℝ ℂ) = (-Aclm).map (algebraMap ℝ ℂ) := by
            ext i j; simp [Matrix.map_apply]
          rwa [heq] at h
        have hUp : IsUnit (-Aclp) := by
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hUp_C ⊢
          intro h0
          apply hUp_C
          rw [← RingHom.mapMatrix_apply, ← (algebraMap ℝ ℂ).map_det (-Aclp), h0, map_zero]
        have hUm : IsUnit (-Aclm) := by
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hUm_C ⊢
          intro h0
          apply hUm_C
          rw [← RingHom.mapMatrix_apply, ← (algebraMap ℝ ℂ).map_det (-Aclm), h0, map_zero]
        let vp : Fin 2 ⊕ Fin 2 → ℝ := (-Aclp)⁻¹ *ᵥ (Bcl *ᵥ 1)
        let vm : Fin 2 ⊕ Fin 2 → ℝ := (-Aclm)⁻¹ *ᵥ (Bcl *ᵥ 1)
        have hvp_eq : (-Aclp) *ᵥ vp = Bcl *ᵥ 1 := by
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUp), Matrix.one_mulVec]
        have hvm_eq : (-Aclm) *ᵥ vm = Bcl *ᵥ 1 := by
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUm), Matrix.one_mulVec]
        have hTp0 : transferFunction Aclp Bcl Ccl 0 0 0 = Complex.ofReal ((Ccl *ᵥ vp) 0) :=
          cex_transfer_zero_entry Aclp Bcl Ccl hHp vp hvp_eq
        have hTm0 : transferFunction Aclm Bcl Ccl 0 0 0 = Complex.ofReal ((Ccl *ᵥ vm) 0) :=
          cex_transfer_zero_entry Aclm Bcl Ccl hHm vm hvm_eq
        have hvp0_abs : |vp (Sum.inl 0)| < 1 / 2 := by
          have h1 := Matrix.norm_entry_le_l2OpNorm (transferFunction Aclp Bcl Ccl 0) 0 0
          rw [hTp0, Complex.norm_real, Real.norm_eq_abs] at h1
          have hCvp : (Ccl *ᵥ vp) 0 = vp (Sum.inl 0) := by
            simp [Ccl, closedLoopC_def, cexCz, cexDz, Matrix.mulVec, dotProduct,
              Fintype.sum_sum_type]
          rw [hCvp] at h1
          linarith
        have hvm0_abs : |vm (Sum.inl 0)| < 1 / 2 := by
          have h1 := Matrix.norm_entry_le_l2OpNorm (transferFunction Aclm Bcl Ccl 0) 0 0
          rw [hTm0, Complex.norm_real, Real.norm_eq_abs] at h1
          have hCvm : (Ccl *ᵥ vm) 0 = vm (Sum.inl 0) := by
            simp [Ccl, closedLoopC_def, cexCz, cexDz, Matrix.mulVec, dotProduct,
              Fintype.sum_sum_type]
          rw [hCvm] at h1
          linarith
        have hvp_row0 := congrFun hvp_eq (Sum.inl 0)
        have hvp_row1 := congrFun hvp_eq (Sum.inl 1)
        have hvm_row0 := congrFun hvm_eq (Sum.inl 0)
        have hvm_row1 := congrFun hvm_eq (Sum.inl 1)
        have hLpR00 : (cexAN + cexL * Fp * cexR) 0 0 = -1 := by
          simp [cexAN, cexL, cexR, Fp, Matrix.mul_apply]
        have hLpR01 : (cexAN + cexL * Fp * cexR) 0 1 = 4 := by
          simp [cexAN, cexL, cexR, Fp, Matrix.mul_apply]; norm_num
        have hLpR10 : (cexAN + cexL * Fp * cexR) 1 0 = 1 := by
          simp [cexAN, cexL, cexR, Fp, Matrix.mul_apply]
        have hLpR11 : (cexAN + cexL * Fp * cexR) 1 1 = -1 := by
          simp [cexAN, cexL, cexR, Fp, Matrix.mul_apply]
        have hLmR00 : (cexAN + cexL * Fm * cexR) 0 0 = -1 := by
          simp [cexAN, cexL, cexR, Fm, Matrix.mul_apply]
        have hLmR01 : (cexAN + cexL * Fm * cexR) 0 1 = -4 := by
          simp [cexAN, cexL, cexR, Fm, Matrix.mul_apply]; norm_num
        have hLmR10 : (cexAN + cexL * Fm * cexR) 1 0 = 1 := by
          simp [cexAN, cexL, cexR, Fm, Matrix.mul_apply]
        have hLmR11 : (cexAN + cexL * Fm * cexR) 1 1 = -1 := by
          simp [cexAN, cexL, cexR, Fm, Matrix.mul_apply]
        have hBC00 : (cexB * K.Ck) 0 0 = K.Ck 0 0 := by simp [cexB, Matrix.mul_apply]
        have hBC01 : (cexB * K.Ck) 0 1 = K.Ck 0 1 := by simp [cexB, Matrix.mul_apply]
        have hBC10 : (cexB * K.Ck) 1 0 = 0 := by simp [cexB, Matrix.mul_apply]
        have hBC11 : (cexB * K.Ck) 1 1 = 0 := by simp [cexB, Matrix.mul_apply]
        simp only [Aclp, Aclm, Bcl, closedLoopA_def, closedLoopB_def,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
          Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromRows_apply_inl, Pi.one_apply, mul_one] at hvp_row0 hvp_row1 hvm_row0 hvm_row1
        simp only [hLpR00, hLpR01, hLpR10, hLpR11, hLmR00, hLmR01, hLmR10, hLmR11,
          hBC00, hBC01, hBC10, hBC11] at hvp_row0 hvp_row1 hvm_row0 hvm_row1
        simp only [cexBd, Matrix.of_apply] at hvp_row0 hvp_row1 hvm_row0 hvm_row1
        norm_num at hvp_row0 hvp_row1 hvm_row0 hvm_row1
        have hvp1_eq : vp (Sum.inl 1) = vp (Sum.inl 0) + 1 := by linarith
        have hvm1_eq : vm (Sum.inl 1) = vm (Sum.inl 0) + 1 := by linarith
        have hvp1_bounds : 1 / 2 < vp (Sum.inl 1) ∧ vp (Sum.inl 1) < 3 / 2 := by
          obtain ⟨hl, hr⟩ := abs_lt.mp hvp0_abs
          constructor <;> linarith
        have hvm1_bounds : 1 / 2 < vm (Sum.inl 1) ∧ vm (Sum.inl 1) < 3 / 2 := by
          obtain ⟨hl, hr⟩ := abs_lt.mp hvm0_abs
          constructor <;> linarith
        let s : ℝ := 4 * vm (Sum.inl 1) - 1
        let r : ℝ := 4 * vp (Sum.inl 1) + 1
        have hs_pos : 0 < s := by dsimp [s]; linarith [hvm1_bounds.1]
        have hr_pos : 0 < r := by dsimp [r]; linarith [hvp1_bounds.1]
        let w : Fin 2 ⊕ Fin 2 → ℝ :=
          Sum.elim
            (fun _ ↦ s * vp (Sum.inl 1) + r * vm (Sum.inl 1))
            (fun c ↦ s * vp (Sum.inr c) + r * vm (Sum.inr c))
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h1 := congrFun hw0 (Sum.inl 1)
          simp only [w, Sum.elim_inl, Pi.zero_apply] at h1
          have hpos : 0 < s * vp (Sum.inl 1) + r * vm (Sum.inl 1) :=
            add_pos (mul_pos hs_pos (by linarith [hvp1_bounds.1]))
              (mul_pos hr_pos (by linarith [hvm1_bounds.1]))
          linarith
        have hAcl0_w : Acl0 *ᵥ w = 0 := by
          ext idx
          rcases idx with i | c
          · fin_cases i
            · simp only [Acl0, closedLoopA_def, w, Matrix.mulVec, dotProduct,
                Fintype.sum_sum_type, Fin.sum_univ_two,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr]
              simp only [cexAN, cexL, cexR, cexB, F0, Matrix.add_apply, Matrix.mul_apply,
                Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one]
              norm_num
              have hprod := mul_eq_zero_of_left (sub_eq_zero.mpr hvp1_eq)
                (vm (Sum.inl 1) - (vm (Sum.inl 0) + 1))
              dsimp only [s, r]
              linear_combination -s * hvp_row0 - r * hvm_row0 +
                (5 - 4 * vm (Sum.inl 1)) * hvp1_eq + (3 - 4 * vp (Sum.inl 0)) * hvm1_eq -
                4 * hprod - 4 * hvp1_eq - 8 * hvm1_eq
            · simp only [Acl0, closedLoopA_def, w, Matrix.mulVec, dotProduct,
                Fintype.sum_sum_type, Fin.sum_univ_two,
                Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr]
              simp only [cexAN, cexL, cexR, cexB, F0, Matrix.add_apply, Matrix.mul_apply,
                Matrix.of_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.sum_univ_one]
              norm_num
          · have hpc := congrFun hvp_eq (Sum.inr c)
            have hmc := congrFun hvm_eq (Sum.inr c)
            have hBkC0 : (K.Bk * cexC) c 0 = 0 := by simp [cexC, Matrix.mul_apply]
            have hBkC1 : (K.Bk * cexC) c 1 = K.Bk c 0 := by simp [cexC, Matrix.mul_apply]
            simp only [Aclp, Aclm, Bcl, closedLoopA_def, closedLoopB_def,
              Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
              Matrix.neg_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.fromRows_apply_inr, Matrix.zero_apply, Pi.one_apply, zero_mul] at hpc hmc
            rw [hBkC0, hBkC1] at hpc hmc
            norm_num at hpc hmc
            simp only [Acl0, closedLoopA_def, w, Matrix.mulVec, dotProduct,
              Fintype.sum_sum_type, Fin.sum_univ_two,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr]
            rw [hBkC0, hBkC1]
            norm_num
            linear_combination -s * hpc - r * hmc
        let wC : Fin 2 ⊕ Fin 2 → ℂ := fun idx ↦ Complex.ofReal (w idx)
        have hwC_ne : wC ≠ 0 := by
          intro h0
          exact hw_ne (funext fun idx ↦ Complex.ofReal_eq_zero.mp (congrFun h0 idx))
        have hwC_eig : (Acl0.map (algebraMap ℝ ℂ)) *ᵥ wC = (0 : ℂ) • wC := by
          ext idx
          have hi := congrFun hAcl0_w idx
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
            Pi.smul_apply, smul_eq_mul, zero_mul, wC] at hi ⊢
          exact_mod_cast hi
        have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector Acl0).mp hH0 0 wC hwC_ne hwC_eig
        simp at hre
      · exact hH0 (hall F0 hF0_adm).1
    · exact hHm (hall Fm hFm_adm).1
  · exact hHp (hall Fp hFp_adm).1

end WrittenTheorem3Counterexample

end Papers.arxiv_2107_13216
