module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.StageStructure

/-!
# Stage-Structured Metapopulation Examples and Larval-Overproduction Separation

This module formalizes Examples 4 and 5 (Eqs. (16)–(17)) and the biological
larval-overproduction separation witness of Section 6 from Peter D. Harrington, Mark A. Lewis, and
P. van den Driessche, *A Framework for Studying Transients in Marine Metapopulations*
(`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Example 4 (Eq. (16))**: two-patch juvenile-adult system with larval dispersal at
   birth, explicit juvenile survival matrix $(-V_{21}) V_{11}^{-1}$, survival probabilities $s_i$,
   and patch-weighted initial growth rates $\tilde{\lambda}_j^p$.
2. **Larval-overproduction separation witness**: coupled Hurwitz-stable two-patch stage-structured
   metapopulation with `0 < stageUnweightedGrowthRate` on every patch yet
   `stagePatchWeightedGrowthRate < 0` on every patch and `gReactivityL1 = 0`.
3. **Example 5 (Eq. (17))**: two-patch juvenile-adult system with juvenile migration
   between patches and explicit survival-weighted initial growth rates.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Matrix NormedSpace Set
open scoped Matrix

/-! ### 4. Examples 4 & 5 and larval-overproduction separation witness -/

section ExamplesAndWitness

private lemma inv_two_by_two_diag {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of ![![a, (0 : ℝ)], ![0, b]])⁻¹ = Matrix.of ![![a⁻¹, (0 : ℝ)], ![0, b⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

private lemma isHurwitzStable_of_isMetzler_of_pos_weightedColSum_neg
    {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.IsMetzler)
    {w : κ → ℝ} (hw : ∀ r, 0 < w r) (hcol : ∀ q, ∑ r : κ, w r * M r q < 0) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  by_contra! hz
  have hrow_nn : ∀ r : κ, 0 ≤ ∑ q : κ, w r * M r q * ‖v q‖ := fun r ↦ by
    have hoff_nn : 0 ≤ ∑ p ∈ Finset.univ.erase r, w p * M p r :=
      Finset.sum_nonneg fun p hp ↦ mul_nonneg (hw p).le (hM.offDiag (Finset.ne_of_mem_erase hp))
    have hsplit : w r * M r r + ∑ p ∈ Finset.univ.erase r, w p * M p r < 0 := by
      simpa [Finset.add_sum_erase Finset.univ (fun p ↦ w p * M p r) (Finset.mem_univ r)] using
        hcol r
    have hre : -M r r ≤ ‖z - (M r r : ℂ)‖ :=
      (show -M r r ≤ (z - (M r r : ℂ)).re by simp; linarith).trans (Complex.re_le_norm _)
    have heq_r : (z - (M r r : ℂ)) * v r = ∑ q ∈ Finset.univ.erase r, (M r q : ℂ) * v q := by
      have hrow : ∑ q : κ, (M r q : ℂ) * v q = z * v r := by
        simpa [Matrix.mulVec, dotProduct, RCLike.algebraMap_eq_ofReal] using congrFun heig r
      rw [← Finset.add_sum_erase Finset.univ (fun q ↦ (M r q : ℂ) * v q) (Finset.mem_univ r)]
        at hrow
      linear_combination hrow.symm
    have hle : w r * (-M r r) * ‖v r‖ ≤ ∑ q ∈ Finset.univ.erase r, w r * M r q * ‖v q‖ := by
      calc w r * (-M r r) * ‖v r‖
        _ ≤ w r * ‖z - (M r r : ℂ)‖ * ‖v r‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre (hw r).le) (norm_nonneg _)
        _ = w r * ‖(z - (M r r : ℂ)) * v r‖ := by rw [mul_assoc, norm_mul]
        _ ≤ w r * ∑ q ∈ Finset.univ.erase r, ‖(M r q : ℂ) * v q‖ := by
            rw [heq_r]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw r).le
        _ = ∑ q ∈ Finset.univ.erase r, w r * M r q * ‖v q‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hrq : r ≠ q := (Finset.ne_of_mem_erase hq).symm
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM.offDiag hrq),
              mul_assoc]
    rw [← Finset.add_sum_erase Finset.univ (fun q ↦ w r * M r q * ‖v q‖) (Finset.mem_univ r)]
    linarith
  have hnonneg : 0 ≤ ∑ q : κ, (∑ r : κ, w r * M r q) * ‖v q‖ := by
    have hcomm : (∑ r : κ, ∑ q : κ, w r * M r q * ‖v q‖) =
        ∑ q : κ, (∑ r : κ, w r * M r q) * ‖v q‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
    rw [← hcomm]
    exact Finset.sum_nonneg fun r _ ↦ hrow_nn r
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hv
  have hneg : ∑ q : κ, (∑ r : κ, w r * M r q) * ‖v q‖ < 0 :=
    Finset.sum_neg' (fun q _ ↦ mul_nonpos_of_nonpos_of_nonneg (hcol q).le (norm_nonneg _))
      ⟨q₀, Finset.mem_univ q₀, mul_neg_of_neg_of_pos (hcol q₀) (norm_pos_iff.mpr hq₀)⟩
  exact hneg.not_ge hnonneg

/-- **Example 4 (Eq. (16))**: larval-dispersal birth block on `Fin 2`. -/
def example4F12 (b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]]

/-- **Example 4 (Eq. (16))**: diagonal juvenile loss block on `Fin 2`. -/
def example4V11 (m₁ m₂ dⱼ₁ dⱼ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![m₁ + dⱼ₁, 0], ![0, m₂ + dⱼ₂]]

/-- **Example 4 (Eq. (16))**: local maturation block on `Fin 2`. -/
def example4V21 (m₁ m₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-m₁, 0], ![0, -m₂]]

/-- **Example 4 (Eq. (16))**: adult mortality block on `Fin 2`. -/
def example4V22 (dₐ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![dₐ, 0], ![0, dₐ]]

/-- Explicit juvenile-to-adult transition matrix $-V_{21} V_{11}^{-1}$ in Example 4. -/
theorem example4_juvenileTransition {m₁ m₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁ + dⱼ₁) (h₂ : 0 < m₂ + dⱼ₂) :
    (-example4V21 m₁ m₂) * (example4V11 m₁ m₂ dⱼ₁ dⱼ₂)⁻¹ =
      Matrix.of ![![m₁ / (m₁ + dⱼ₁), 0], ![0, m₂ / (m₂ + dⱼ₂)]] := by
  rw [example4V11, inv_two_by_two_diag h₁.ne' h₂.ne', example4V21]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- Juvenile survival probability $s_1 = m_1 / (m_1 + d_{j1})$ on patch `0` in Example 4. -/
theorem example4_juvenileSurvivalProb_zero {m₁ m₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁ + dⱼ₁) (h₂ : 0 < m₂ + dⱼ₂) :
    juvenileSurvivalProb (example4V11 m₁ m₂ dⱼ₁ dⱼ₂) (example4V21 m₁ m₂) 0 =
      m₁ / (m₁ + dⱼ₁) := by
  rw [juvenileSurvivalProb_def, example4_juvenileTransition h₁ h₂, Fin.sum_univ_two]; simp

/-- Juvenile survival probability $s_2 = m_2 / (m_2 + d_{j2})$ on patch `1` in Example 4. -/
theorem example4_juvenileSurvivalProb_one {m₁ m₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁ + dⱼ₁) (h₂ : 0 < m₂ + dⱼ₂) :
    juvenileSurvivalProb (example4V11 m₁ m₂ dⱼ₁ dⱼ₂) (example4V21 m₁ m₂) 1 =
      m₂ / (m₂ + dⱼ₂) := by
  rw [juvenileSurvivalProb_def, example4_juvenileTransition h₁ h₂, Fin.sum_univ_two]; simp

/-- Survival-weighted initial growth rate $\tilde{\lambda}_1^p$ on patch `0` in Example 4. -/
theorem example4_stagePatchWeightedGrowthRate_zero (b₁₁ b₁₂ b₂₁ b₂₂ dₐ : ℝ)
    {m₁ m₂ dⱼ₁ dⱼ₂ : ℝ} (h₁ : 0 < m₁ + dⱼ₁) (h₂ : 0 < m₂ + dⱼ₂) :
    stagePatchWeightedGrowthRate (example4F12 b₁₁ b₁₂ b₂₁ b₂₂)
        (example4V11 m₁ m₂ dⱼ₁ dⱼ₂) (example4V21 m₁ m₂) (example4V22 dₐ) 0 =
      (m₁ / (m₁ + dⱼ₁)) * b₁₁ + (m₂ / (m₂ + dⱼ₂)) * b₂₁ - dₐ := by
  rw [stagePatchWeightedGrowthRate_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    example4_juvenileSurvivalProb_zero h₁ h₂, example4_juvenileSurvivalProb_one h₁ h₂]
  simp [example4F12, example4V22]

/-- Survival-weighted initial growth rate $\tilde{\lambda}_2^p$ on patch `1` in Example 4. -/
theorem example4_stagePatchWeightedGrowthRate_one (b₁₁ b₁₂ b₂₁ b₂₂ dₐ : ℝ)
    {m₁ m₂ dⱼ₁ dⱼ₂ : ℝ} (h₁ : 0 < m₁ + dⱼ₁) (h₂ : 0 < m₂ + dⱼ₂) :
    stagePatchWeightedGrowthRate (example4F12 b₁₁ b₁₂ b₂₁ b₂₂)
        (example4V11 m₁ m₂ dⱼ₁ dⱼ₂) (example4V21 m₁ m₂) (example4V22 dₐ) 1 =
      (m₁ / (m₁ + dⱼ₁)) * b₁₂ + (m₂ / (m₂ + dⱼ₂)) * b₂₂ - dₐ := by
  rw [stagePatchWeightedGrowthRate_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    example4_juvenileSurvivalProb_zero h₁ h₂, example4_juvenileSurvivalProb_one h₁ h₂]
  simp [example4F12, example4V22]

/-- **Larval-overproduction separation witness (Section 6, lines 732–739)**: a coupled two-patch
marine metapopulation in Example 4 (`b₁₁ = 100, b₁₂ = 50, b₂₁ = 50, b₂₂ = 100`, `m₁ = m₂ = 1`,
`dⱼ₁ = dⱼ₂ = 999`, `dₐ = 1`) where every patch has `0 < stageUnweightedGrowthRate` yet
`stagePatchWeightedGrowthRate < 0`, `gReactivityL1 = 0`, and `stageMatrix` is Hurwitz-stable. -/
theorem larvalOverproduction_separation_example4 :
    let F₁₂ := example4F12 100 50 50 100
    let V₁₁ := example4V11 1 1 999 999
    let V₂₁ := example4V21 1 1
    let V₂₂ := example4V22 1
    (stageTransferMatrix V₁₁ V₂₁ V₂₂).IsNonsingularMMatrix ∧
      (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsMetzler ∧
      (∀ j : Fin 2, 0 < stageUnweightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j) ∧
      (∀ j : Fin 2, stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j < 0) ∧
      gReactivityL1 (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (stageScalingMatrix V₁₁ V₂₁) = 0 ∧
      (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂).IsHurwitzStable := by
  dsimp only
  have hF : (example4F12 100 50 50 100).IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [example4F12]
  have hV₁₁_diag : example4V11 1 1 999 999 = Matrix.diagonal (fun _ : Fin 2 ↦ (1000 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [example4V11]
  have hV₂₂_diag : example4V22 1 = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [example4V22]
  have hV₂₁ : (-example4V21 1 1).IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [example4V21]
  have hV : (stageTransferMatrix (example4V11 1 1 999 999) (example4V21 1 1)
      (example4V22 1)).IsNonsingularMMatrix := by
    rw [hV₁₁_diag, hV₂₂_diag]
    exact isNonsingularMMatrix_stageTransferMatrix_diagonal
      (fun _ ↦ by norm_num) hV₂₁ (fun _ ↦ by norm_num)
  have hMetz := isMetzler_stageMatrix hF hV
  have hunw : ∀ j : Fin 2, 0 < stageUnweightedGrowthRate (example4F12 100 50 50 100)
      (example4V11 1 1 999 999) (example4V21 1 1) (example4V22 1) j := fun j ↦ by
    rw [stageUnweightedGrowthRate_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases j <;> norm_num [example4F12, example4V22]
  have h1000 : (0 : ℝ) < 1 + 999 := by norm_num
  have hpw : ∀ j : Fin 2, stagePatchWeightedGrowthRate (example4F12 100 50 50 100)
      (example4V11 1 1 999 999) (example4V21 1 1) (example4V22 1) j < 0 := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [example4_stagePatchWeightedGrowthRate_zero 100 50 50 100 1 h1000 h1000]; norm_num
    · rw [example4_stagePatchWeightedGrowthRate_one 100 50 50 100 1 h1000 h1000]; norm_num
  have hs_pos : ∀ i : Fin 2, 0 < juvenileSurvivalProb (example4V11 1 1 999 999)
      (example4V21 1 1) i := fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [example4_juvenileSurvivalProb_zero h1000 h1000]; norm_num
    · rw [example4_juvenileSurvivalProb_one h1000 h1000]; norm_num
  have hg : gReactivityL1 (stageMatrix (example4F12 100 50 50 100) (example4V11 1 1 999 999)
      (example4V21 1 1) (example4V22 1))
      (stageScalingMatrix (example4V11 1 1 999 999) (example4V21 1 1)) = 0 := by
    rw [gReactivityL1_stageMatrix_eq hF hV hs_pos, max_eq_left_iff, Finset.sup'_le_iff]
    exact fun j _ ↦ (hpw j).le
  have hHurwitz : (stageMatrix (example4F12 100 50 50 100) (example4V11 1 1 999 999)
      (example4V21 1 1) (example4V22 1)).IsHurwitzStable := by
    refine isHurwitzStable_of_isMetzler_of_pos_weightedColSum_neg hMetz
      (w := Sum.elim (fun _ : Fin 2 ↦ (1 / 500 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)))
      (fun r ↦ by cases r <;> norm_num) fun q ↦ ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, stageMatrix_eq_fromBlocks]
    rcases q with i | j
    · fin_cases i <;> norm_num [example4F12, example4V11, example4V21, example4V22]
    · fin_cases j <;> norm_num [example4F12, example4V11, example4V21, example4V22]
  exact ⟨hV, hMetz, hunw, hpw, hg, hHurwitz⟩

/-- **Example 5 (Eq. (17))**: local birth block on `Fin 2`. -/
def example5F12 (b₁₁ b₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁₁, 0], ![0, b₂₂]]

/-- **Example 5 (Eq. (17))**: diagonal juvenile loss-and-settlement block on `Fin 2`. -/
def example5V11 (m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![m₁₁ + m₂₁ + dⱼ₁, 0], ![0, m₁₂ + m₂₂ + dⱼ₂]]

/-- **Example 5 (Eq. (17))**: dispersing juvenile settlement block on `Fin 2`. -/
def example5V21 (m₁₁ m₁₂ m₂₁ m₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-m₁₁, -m₁₂], ![-m₂₁, -m₂₂]]

/-- **Example 5 (Eq. (17))**: adult mortality block on `Fin 2`. -/
def example5V22 (dₐ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![dₐ, 0], ![0, dₐ]]

/-- Explicit juvenile-to-adult transition matrix $-V_{21} V_{11}^{-1}$ in Example 5. -/
theorem example5_juvenileTransition (m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ : ℝ)
    (h₁ : 0 < m₁₁ + m₂₁ + dⱼ₁) (h₂ : 0 < m₁₂ + m₂₂ + dⱼ₂) :
    (-example5V21 m₁₁ m₁₂ m₂₁ m₂₂) * (example5V11 m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂)⁻¹ =
      Matrix.of ![![m₁₁ / (m₁₁ + m₂₁ + dⱼ₁), m₁₂ / (m₁₂ + m₂₂ + dⱼ₂)],
        ![m₂₁ / (m₁₁ + m₂₁ + dⱼ₁), m₂₂ / (m₁₂ + m₂₂ + dⱼ₂)]] := by
  rw [example5V11, inv_two_by_two_diag h₁.ne' h₂.ne', example5V21]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- Juvenile survival probability $s_1$ on patch `0` in Example 5. -/
theorem example5_juvenileSurvivalProb_zero {m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁₁ + m₂₁ + dⱼ₁) (h₂ : 0 < m₁₂ + m₂₂ + dⱼ₂) :
    juvenileSurvivalProb (example5V11 m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂)
        (example5V21 m₁₁ m₁₂ m₂₁ m₂₂) 0 =
      (m₁₁ + m₂₁) / (m₁₁ + m₂₁ + dⱼ₁) := by
  rw [juvenileSurvivalProb_def, example5_juvenileTransition m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ h₁ h₂,
    Fin.sum_univ_two]
  simp [add_div]

/-- Juvenile survival probability $s_2$ on patch `1` in Example 5. -/
theorem example5_juvenileSurvivalProb_one {m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁₁ + m₂₁ + dⱼ₁) (h₂ : 0 < m₁₂ + m₂₂ + dⱼ₂) :
    juvenileSurvivalProb (example5V11 m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂)
        (example5V21 m₁₁ m₁₂ m₂₁ m₂₂) 1 =
      (m₁₂ + m₂₂) / (m₁₂ + m₂₂ + dⱼ₂) := by
  rw [juvenileSurvivalProb_def, example5_juvenileTransition m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ h₁ h₂,
    Fin.sum_univ_two]
  simp [add_div]

/-- Survival-weighted initial growth rate $\tilde{\lambda}_1^p$ on patch `0` in Example 5. -/
theorem example5_stagePatchWeightedGrowthRate_zero (b₁₁ b₂₂ dₐ : ℝ)
    {m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁₁ + m₂₁ + dⱼ₁) (h₂ : 0 < m₁₂ + m₂₂ + dⱼ₂) :
    stagePatchWeightedGrowthRate (example5F12 b₁₁ b₂₂)
        (example5V11 m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂) (example5V21 m₁₁ m₁₂ m₂₁ m₂₂)
        (example5V22 dₐ) 0 =
      ((m₁₁ + m₂₁) / (m₁₁ + m₂₁ + dⱼ₁)) * b₁₁ - dₐ := by
  rw [stagePatchWeightedGrowthRate_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    example5_juvenileSurvivalProb_zero h₁ h₂, example5_juvenileSurvivalProb_one h₁ h₂]
  simp [example5F12, example5V22]

/-- Survival-weighted initial growth rate $\tilde{\lambda}_2^p$ on patch `1` in Example 5. -/
theorem example5_stagePatchWeightedGrowthRate_one (b₁₁ b₂₂ dₐ : ℝ)
    {m₁₁ m₁₂ m₂₁ m₂₂ dⱼ₁ dⱼ₂ : ℝ}
    (h₁ : 0 < m₁₁ + m₂₁ + dⱼ₁) (h₂ : 0 < m₁₂ + m₂₂ + dⱼ₂) :
    stagePatchWeightedGrowthRate (example5F12 b₁₁ b₂₂)
        (example5V11 m₁₁ m₂₁ dⱼ₁ m₁₂ m₂₂ dⱼ₂) (example5V21 m₁₁ m₁₂ m₂₁ m₂₂)
        (example5V22 dₐ) 1 =
      ((m₁₂ + m₂₂) / (m₁₂ + m₂₂ + dⱼ₂)) * b₂₂ - dₐ := by
  rw [stagePatchWeightedGrowthRate_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    example5_juvenileSurvivalProb_zero h₁ h₂, example5_juvenileSurvivalProb_one h₁ h₂]
  simp [example5F12, example5V22]

end ExamplesAndWitness

end Papers.arxiv_2103_09747
