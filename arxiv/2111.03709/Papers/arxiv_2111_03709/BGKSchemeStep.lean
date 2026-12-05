module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.BoltzmannBGK
public import Papers.arxiv_2111_03709.LxWDGScheme
public import Papers.arxiv_2111_03709.PositivityLimiters

/-!
# HyQMOM–BGK Predictor–Corrector Steps, Radau Equivalence, and Limiters

Formalizes Sections 7.3–7.5 (`numerics_bgk.tex:125-345`) of Johnson, Rossmanith, and Vaughan
(`arXiv:2111.03709`):
1. BGK prediction step (`(7.14)`–`(7.17)`), Picard fixed-point characterization, and equilibrium
   vanishing of `bgkPostPredSourceCons` (`(7.18)`).
2. BGK correction (`(7.21)`–`(7.26)`), flipped Gauss–Radau quadrature splitting and implicit
   equivalence, collision-invariant conservation, Maxwellian cell-average realizability, and
   compatibility with Limiters I–IV (`bgk_limiters_compatible`).
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped Matrix Topology

namespace Papers.arxiv_2111_03709

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

/-! ### 3. BGK Prediction Step (`numerics_bgk.tex:125–211`) -/

section BGKPredictionStep

/-- Nonlinear BGK source terms in the predicted kurtosis equation `(7.16)` (`numerics_bgk.tex:194`):
`2 p_a^2 / ρ_a + h_a^2 / p_a` evaluated at space-time Gauss–Legendre nodes via `C1mat M_O`. -/
def bgkNonlinearPredSource (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (a : Fin (M_O * M_O)) : ℝ :=
  let ρ := (C1mat M_O *ᵥ fun b ↦ W b 0) a
  let p := (C1mat M_O *ᵥ fun b ↦ W b 2) a
  let h := (C1mat M_O *ᵥ fun b ↦ W b 3) a
  2 * p ^ 2 / ρ + h ^ 2 / p

theorem bgkNonlinearPredSource_def (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (a : Fin (M_O * M_O)) :
    bgkNonlinearPredSource M_O W a =
      2 * ((C1mat M_O *ᵥ fun b ↦ W b 2) a) ^ 2 / ((C1mat M_O *ᵥ fun b ↦ W b 0) a) +
        ((C1mat M_O *ᵥ fun b ↦ W b 3) a) ^ 2 / ((C1mat M_O *ᵥ fun b ↦ W b 2) a) := by rfl

@[simp, grind =] theorem bgkNonlinearPredSource_apply (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (a : Fin (M_O * M_O)) :
    bgkNonlinearPredSource M_O W a =
      2 * ((C1mat M_O *ᵥ fun b ↦ W b 2) a) ^ 2 / ((C1mat M_O *ᵥ fun b ↦ W b 0) a) +
        ((C1mat M_O *ᵥ fun b ↦ W b 3) a) ^ 2 / ((C1mat M_O *ᵥ fun b ↦ W b 2) a) := by rfl

/-- BGK Picard heat-flux column update `(7.14)` (`numerics_bgk.tex:171–177`):
`((Δt/2) I + ε L)⁻¹ *ᵥ (ε • lxwPredRHS_{(:,3)})`. -/
def bgkPicardHeatCol (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) : Fin (M_O * (M_O + 1) / 2) → ℝ :=
  ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
    ε • predStiffnessMat M_O)⁻¹ *ᵥ (ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3)

theorem bgkPicardHeatCol_def (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    bgkPicardHeatCol M_O dt dx ε A W =
      ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O)⁻¹ *ᵥ (ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3) := by rfl

@[simp, grind =] theorem bgkPicardHeatCol_apply (M_O : ℕ) (dt dx ε : ℝ)
    (A : Fin M_O → Fin 5 → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) :
    bgkPicardHeatCol M_O dt dx ε A W b =
      (((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O)⁻¹ *ᵥ (ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3)) b := by rfl

/-- BGK Picard modified-kurtosis column update `(7.17)` (`numerics_bgk.tex:200–209`):
`((Δt/2) I + ε L)⁻¹ *ᵥ (ε • lxwPredRHS_{(:,4)} + (Δt/2) • C2mat *ᵥ Ŝ(WCurr))`. -/
def bgkPicardKurtCol (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (WPrev WCurr : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) : Fin (M_O * (M_O + 1) / 2) → ℝ :=
  ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
    ε • predStiffnessMat M_O)⁻¹ *ᵥ
    (ε • (fun c ↦ lxwPredRHS M_O dt dx A WPrev c 4) +
      (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O WCurr))

theorem bgkPicardKurtCol_def (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (WPrev WCurr : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    bgkPicardKurtCol M_O dt dx ε A WPrev WCurr =
      ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O)⁻¹ *ᵥ
        (ε • (fun c ↦ lxwPredRHS M_O dt dx A WPrev c 4) +
          (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O WCurr)) := by rfl

@[simp, grind =] theorem bgkPicardKurtCol_apply (M_O : ℕ) (dt dx ε : ℝ)
    (A : Fin M_O → Fin 5 → ℝ) (WPrev WCurr : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) :
    bgkPicardKurtCol M_O dt dx ε A WPrev WCurr b =
      (((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O)⁻¹ *ᵥ
        (ε • (fun c ↦ lxwPredRHS M_O dt dx A WPrev c 4) +
          (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O WCurr))) b := by rfl

/-- Single full Picard iteration for the HyQMOM–BGK prediction step (`(7.14)–(7.17)`):
columns `0, 1, 2` use `lxwPicardStep`, column `3` uses `bgkPicardHeatCol`, and column `4` uses
`bgkPicardKurtCol` evaluated at the newly updated columns `0..3`. -/
def bgkPicardStep (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) : ℝ :=
  let hCol := bgkPicardHeatCol M_O dt dx ε A W
  let WPre : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ := fun b' m' ↦
    if m'.val < 3 then lxwPicardStep M_O dt dx A W b' m'
    else if m' = 3 then hCol b'
    else W b' 4
  let kCol := bgkPicardKurtCol M_O dt dx ε A W WPre
  if m.val < 3 then WPre b m else if m = 3 then hCol b else kCol b

theorem bgkPicardStep_def (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPicardStep M_O dt dx ε A W b m =
      let hCol := bgkPicardHeatCol M_O dt dx ε A W
      let WPre : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ := fun b' m' ↦
        if m'.val < 3 then lxwPicardStep M_O dt dx A W b' m'
        else if m' = 3 then hCol b'
        else W b' 4
      let kCol := bgkPicardKurtCol M_O dt dx ε A W WPre
      if m.val < 3 then WPre b m else if m = 3 then hCol b else kCol b := by rfl

@[simp, grind =] theorem bgkPicardStep_apply (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPicardStep M_O dt dx ε A W b m =
      if m.val < 3 then lxwPicardStep M_O dt dx A W b m
      else if m = 3 then bgkPicardHeatCol M_O dt dx ε A W b
      else bgkPicardKurtCol M_O dt dx ε A W
        (fun b' m' ↦ if m'.val < 3 then lxwPicardStep M_O dt dx A W b' m'
          else if m' = 3 then bgkPicardHeatCol M_O dt dx ε A W b' else W b' 4) b := by
  rw [bgkPicardStep_def]; dsimp only
  split_ifs <;> rfl

theorem bgkPicardStep_lt_three (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (b : Fin (M_O * (M_O + 1) / 2))
    {m : Fin 5} (hm : m.val < 3) :
    bgkPicardStep M_O dt dx ε A W b m = lxwPicardStep M_O dt dx A W b m := by
  rw [bgkPicardStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

theorem bgkPicardStep_three (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (b : Fin (M_O * (M_O + 1) / 2)) :
    bgkPicardStep M_O dt dx ε A W b 3 = bgkPicardHeatCol M_O dt dx ε A W b := by
  rw [bgkPicardStep_apply, ite_eq_right (by decide : ¬ (3 : Fin 5).val < 3),
    ite_eq_left (by decide : (3 : Fin 5) = 3)]

theorem bgkPicardStep_four (M_O : ℕ) (dt dx ε : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (b : Fin (M_O * (M_O + 1) / 2)) :
    bgkPicardStep M_O dt dx ε A W b 4 =
      bgkPicardKurtCol M_O dt dx ε A W
        (fun b' m' ↦ if m'.val < 3 then lxwPicardStep M_O dt dx A W b' m'
          else if m' = 3 then bgkPicardHeatCol M_O dt dx ε A W b' else W b' 4) b := by
  rw [bgkPicardStep_apply, ite_eq_right (by decide : ¬ (4 : Fin 5).val < 3),
    ite_eq_right (by decide : (4 : Fin 5) ≠ 3)]

/-- Fixed-point characterization of `bgkPicardStep` for `0 < dt` and `0 ≤ ε`. -/
theorem bgkPicardStep_eq_fixedPoint_iff (M_O : ℕ) {dt ε : ℝ} (hdt : 0 < dt) (hε : 0 ≤ ε)
    (dx : ℝ) (A : Fin M_O → Fin 5 → ℝ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) :
    bgkPicardStep M_O dt dx ε A W = W ↔
      (∀ m : Fin 5, m.val < 3 →
        predStiffnessMat M_O *ᵥ (fun b ↦ W b m) = fun c ↦ lxwPredRHS M_O dt dx A W c m) ∧
      ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O) *ᵥ (fun b ↦ W b 3) =
        (ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3) ∧
      ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
        ε • predStiffnessMat M_O) *ᵥ (fun b ↦ W b 4) =
        ε • (fun c ↦ lxwPredRHS M_O dt dx A W c 4) +
          (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O W) := by
  have hdetL := (predStiffnessMat M_O).isUnit_iff_isUnit_det.mp (isUnit_predStiffnessMat M_O)
  set B := (dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ) +
    ε • predStiffnessMat M_O
  have hdetB := B.isUnit_iff_isUnit_det.mp (isUnit_bgkPredMat M_O hdt hε)
  let WPre : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ := fun b' m' ↦
    if m'.val < 3 then lxwPicardStep M_O dt dx A W b' m'
    else if m' = 3 then bgkPicardHeatCol M_O dt dx ε A W b'
    else W b' 4
  constructor
  · intro h
    have h02 : ∀ m : Fin 5, m.val < 3 →
        predStiffnessMat M_O *ᵥ (fun b ↦ W b m) = fun c ↦ lxwPredRHS M_O dt dx A W c m := by
      intro m hm
      have hcol : (predStiffnessMat M_O)⁻¹ *ᵥ (fun c ↦ lxwPredRHS M_O dt dx A W c m) =
          fun b ↦ W b m := by
        ext b
        have hb := congrFun (congrFun h b) m
        rwa [bgkPicardStep_lt_three _ _ _ _ _ _ _ hm, lxwPicardStep_def] at hb
      rw [← hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec]
    have h3 : B *ᵥ (fun b ↦ W b 3) = ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3 := by
      have hcol : B⁻¹ *ᵥ (ε • fun c ↦ lxwPredRHS M_O dt dx A W c 3) = fun b ↦ W b 3 := by
        ext b
        have hb := congrFun (congrFun h b) 3
        rwa [bgkPicardStep_three, bgkPicardHeatCol_def] at hb
      rw [← hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetB, Matrix.one_mulVec]
    have hWPre : WPre = W := by
      ext b m
      have hb := congrFun (congrFun h b) m
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)] at hb
        simpa only [WPre, ite_eq_left (by decide : (0 : Fin 5).val < 3)] using hb
      · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)] at hb
        simpa only [WPre, ite_eq_left (by decide : (1 : Fin 5).val < 3)] using hb
      · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)] at hb
        simpa only [WPre, ite_eq_left (by decide : (2 : Fin 5).val < 3)] using hb
      · rw [bgkPicardStep_three] at hb
        dsimp only [WPre]
        rwa [ite_eq_right (by decide : ¬ (3 : Fin 5).val < 3),
          ite_eq_left (by decide : (3 : Fin 5) = 3)]
      · rfl
    have h4 : B *ᵥ (fun b ↦ W b 4) = ε • (fun c ↦ lxwPredRHS M_O dt dx A W c 4) +
        (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O W) := by
      have hcol : B⁻¹ *ᵥ (ε • (fun c ↦ lxwPredRHS M_O dt dx A W c 4) +
          (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O W)) = fun b ↦ W b 4 := by
        ext b
        have h4b := congrFun (congrFun h b) 4
        rw [bgkPicardStep_four] at h4b
        change bgkPicardKurtCol M_O dt dx ε A W WPre b = W b 4 at h4b
        rwa [hWPre, bgkPicardKurtCol_def] at h4b
      rw [← hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetB, Matrix.one_mulVec]
    exact ⟨h02, h3, h4⟩
  · rintro ⟨h02, h3, h4⟩
    have hcol02 : ∀ m : Fin 5, m.val < 3 → ∀ b, lxwPicardStep M_O dt dx A W b m = W b m := by
      intro m hm b
      have heq := congrArg (fun v ↦ ((predStiffnessMat M_O)⁻¹ *ᵥ v) b) (h02 m hm).symm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mulVec] at heq
      exact heq
    have hcol3 : ∀ b, bgkPicardHeatCol M_O dt dx ε A W b = W b 3 := fun b ↦ by
      have heq := congrArg (fun v ↦ (B⁻¹ *ᵥ v) b) h3.symm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec] at heq
      exact heq
    have hWPre : WPre = W := by
      ext b m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · dsimp only [WPre]
        rw [ite_eq_left (by decide : (0 : Fin 5).val < 3)]; exact hcol02 0 (by decide) b
      · dsimp only [WPre]
        rw [ite_eq_left (by decide : (1 : Fin 5).val < 3)]; exact hcol02 1 (by decide) b
      · dsimp only [WPre]
        rw [ite_eq_left (by decide : (2 : Fin 5).val < 3)]; exact hcol02 2 (by decide) b
      · dsimp only [WPre]
        rw [ite_eq_right (by decide : ¬ (3 : Fin 5).val < 3),
          ite_eq_left (by decide : (3 : Fin 5) = 3)]
        exact hcol3 b
      · rfl
    ext b m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
    · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)]; exact hcol02 0 (by decide) b
    · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)]; exact hcol02 1 (by decide) b
    · rw [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide)]; exact hcol02 2 (by decide) b
    · rw [bgkPicardStep_three]; exact hcol3 b
    · rw [bgkPicardStep_four]
      change bgkPicardKurtCol M_O dt dx ε A W WPre b = W b 4
      rw [hWPre, bgkPicardKurtCol_def]
      have heq := congrArg (fun v ↦ (B⁻¹ *ᵥ v) b) h4.symm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec] at heq
      exact heq

end BGKPredictionStep

/-! ### 4. Post-Prediction BGK Source Evaluation (`numerics_bgk.tex:213–233`) -/

section BGKPostPrediction

/-- Projected conservative BGK source `ΔM = C2mat *ᵥ S^{cons}(C1mat *ᵥ W)` (`(7.18)`). -/
def bgkPostPredSourceCons (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) : ℝ :=
  (C2mat M_O *ᵥ fun a ↦ bgkConsSourceOfPrim (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a) m) b

theorem bgkPostPredSourceCons_def (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPostPredSourceCons M_O W b m =
      (C2mat M_O *ᵥ fun a ↦
        bgkConsSourceOfPrim (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a) m) b := by rfl

@[simp, grind =] theorem bgkPostPredSourceCons_apply (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPostPredSourceCons M_O W b m =
      (C2mat M_O *ᵥ fun a ↦
        ![0, 0, 0, -((C1mat M_O *ᵥ fun c ↦ W c 3) a),
          -((C1mat M_O *ᵥ fun c ↦ W c 4) a) +
            2 * ((C1mat M_O *ᵥ fun c ↦ W c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ W c 0) a) -
            (4 * ((C1mat M_O *ᵥ fun c ↦ W c 2) a) * ((C1mat M_O *ᵥ fun c ↦ W c 1) a) *
              ((C1mat M_O *ᵥ fun c ↦ W c 3) a) + ((C1mat M_O *ᵥ fun c ↦ W c 3) a) ^ 2) /
              ((C1mat M_O *ᵥ fun c ↦ W c 2) a)] m) b := by
  rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl <;>
    simp [bgkPostPredSourceCons_def, bgkConsSourceOfPrim_apply]

/-- Post-prediction source vanishes on collision-invariant components `m < 3`. -/
theorem bgkPostPredSourceCons_invariant_zero (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (b : Fin (M_O * (M_O + 1) / 2))
    {m : Fin 5} (hm : m.val < 3) :
    bgkPostPredSourceCons M_O W b m = 0 := by
  have h0 : (fun a : Fin (M_O * M_O) ↦
      bgkConsSourceOfPrim (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a) m) = 0 := by
    ext a
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      simp [bgkConsSourceOfPrim_apply]
  rw [bgkPostPredSourceCons_def, h0, Matrix.mulVec_zero, Pi.zero_apply]

/-- When nodal densities and pressures are nonzero, `bgkPostPredSourceCons` equals the `C2mat`
projection of `bgkConsSource (primToCons (C1mat *ᵥ W))`. -/
theorem bgkPostPredSourceCons_eq_bgkConsSource (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (hρ : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun c ↦ W c 0) a ≠ 0)
    (hp : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun c ↦ W c 2) a ≠ 0)
    (b : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    bgkPostPredSourceCons M_O W b m =
      (C2mat M_O *ᵥ fun a ↦
        bgkConsSource (primToCons (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a)) m) b := by
  rw [bgkPostPredSourceCons_def]
  congr 1; ext a
  exact congrFun (bgkConsSource_primToCons (hρ a) (hp a)).symm m

/-- **Equilibrium vanishing of `bgkPostPredSourceCons`** via `C2mat_mul_C1mat`: when `W · 3 = 0`
and `W · 4 = C2mat *ᵥ (2 p_a² / ρ_a)`, `bgkPostPredSourceCons M_O W = 0`. -/
theorem bgkPostPredSourceCons_eq_zero_of_eq (M_O : ℕ)
    (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (h3 : ∀ c, W c 3 = 0)
    (h4 : (fun c ↦ W c 4) = C2mat M_O *ᵥ fun a ↦
      2 * ((C1mat M_O *ᵥ fun c ↦ W c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ W c 0) a)) :
    bgkPostPredSourceCons M_O W = 0 := by
  have hc3 : (fun c ↦ W c 3) = 0 := funext h3
  have hn3 : (C1mat M_O *ᵥ fun c ↦ W c 3) = 0 := by rw [hc3, Matrix.mulVec_zero]
  ext b m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
  · exact bgkPostPredSourceCons_invariant_zero M_O W b (by decide)
  · exact bgkPostPredSourceCons_invariant_zero M_O W b (by decide)
  · exact bgkPostPredSourceCons_invariant_zero M_O W b (by decide)
  · rw [bgkPostPredSourceCons_def, Pi.zero_apply, Pi.zero_apply]
    have hvec :
        (fun a ↦ bgkConsSourceOfPrim (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a) 3) = 0 := by
      ext a; simp [bgkConsSourceOfPrim_apply, congrFun hn3 a]
    rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
  · rw [bgkPostPredSourceCons_def, Pi.zero_apply, Pi.zero_apply]
    let S4 : Fin (M_O * M_O) → ℝ := fun a ↦
      2 * ((C1mat M_O *ᵥ fun c ↦ W c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ W c 0) a)
    have hvec : (fun a ↦ bgkConsSourceOfPrim (fun m' ↦ (C1mat M_O *ᵥ fun c ↦ W c m') a) 4) =
        -(C1mat M_O *ᵥ fun c ↦ W c 4) + S4 := by
      ext a; simp only [bgkConsSourceOfPrim_apply, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, congrFun hn3 a, Pi.zero_apply, mul_zero, sq, add_zero, zero_div,
        sub_zero, Pi.add_apply, Pi.neg_apply, S4]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, C2mat_mul_C1mat,
      Matrix.one_mulVec, h4, Pi.add_apply, Pi.neg_apply, neg_add_cancel]

end BGKPostPrediction

/-! ### 5. BGK Correction, Radau Equivalence, Conservation & Limiters (`numerics_bgk.tex:235–345`)
-/

section BGKCorrection

/-- Maxwell–Boltzmann conservative moments `Ŝ` at the `M_O` spatial Gauss–Legendre nodes
computed from `M̂ = C3mat *ᵥ Q` (`(7.21)` in `numerics_bgk.tex:309–316`). -/
def bgkMaxwellCorrNodes (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (a : Fin M_O) : Fin 5 → ℝ :=
  let ρ := (C3mat M_O *ᵥ fun b ↦ Q b 0) a
  let m1 := (C3mat M_O *ᵥ fun b ↦ Q b 1) a
  let m2 := (C3mat M_O *ᵥ fun b ↦ Q b 2) a
  let u := m1 / ρ
  let p := m2 - m1 ^ 2 / ρ
  ![ρ, ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u, ρ * u ^ 4 + 6 * p * u ^ 2 + 3 * p ^ 2 / ρ]

theorem bgkMaxwellCorrNodes_def (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (a : Fin M_O) :
    bgkMaxwellCorrNodes M_O Q a =
      let ρ := (C3mat M_O *ᵥ fun b ↦ Q b 0) a
      let m1 := (C3mat M_O *ᵥ fun b ↦ Q b 1) a
      let m2 := (C3mat M_O *ᵥ fun b ↦ Q b 2) a
      let u := m1 / ρ
      let p := m2 - m1 ^ 2 / ρ
      ![ρ, ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u,
        ρ * u ^ 4 + 6 * p * u ^ 2 + 3 * p ^ 2 / ρ] := by rfl

@[simp, grind =] theorem bgkMaxwellCorrNodes_apply (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ)
    (a : Fin M_O) (m : Fin 5) :
    bgkMaxwellCorrNodes M_O Q a m =
      let ρ := (C3mat M_O *ᵥ fun b ↦ Q b 0) a
      let m1 := (C3mat M_O *ᵥ fun b ↦ Q b 1) a
      let m2 := (C3mat M_O *ᵥ fun b ↦ Q b 2) a
      ![ρ, ρ * (m1 / ρ), ρ * (m1 / ρ) ^ 2 + (m2 - m1 ^ 2 / ρ),
        ρ * (m1 / ρ) ^ 3 + 3 * (m2 - m1 ^ 2 / ρ) * (m1 / ρ),
        ρ * (m1 / ρ) ^ 4 + 6 * (m2 - m1 ^ 2 / ρ) * (m1 / ρ) ^ 2 +
          3 * (m2 - m1 ^ 2 / ρ) ^ 2 / ρ] m := by rfl

/-- `bgkMaxwellCorrNodes M_O Q a` agrees with `primToCons ![ρ, u, p, 0, 2 p² / ρ]` whenever
the nodal density `ρ` is nonzero. -/
theorem bgkMaxwellCorrNodes_eq_primToCons (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ) (a : Fin M_O)
    (hρ : (C3mat M_O *ᵥ fun b ↦ Q b 0) a ≠ 0) :
    let ρ := (C3mat M_O *ᵥ fun b ↦ Q b 0) a
    let m1 := (C3mat M_O *ᵥ fun b ↦ Q b 1) a
    let m2 := (C3mat M_O *ᵥ fun b ↦ Q b 2) a
    let u := m1 / ρ
    let p := m2 - m1 ^ 2 / ρ
    bgkMaxwellCorrNodes M_O Q a = primToCons ![ρ, u, p, 0, 2 * p ^ 2 / ρ] := by
  ext m; rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
  · simp [bgkMaxwellCorrNodes_apply, primToCons_apply]
  · simp [bgkMaxwellCorrNodes_apply, primToCons_apply]
  · simp [bgkMaxwellCorrNodes_apply, primToCons_apply]
  · simp [bgkMaxwellCorrNodes_apply, primToCons_apply]
  · simp [bgkMaxwellCorrNodes_apply, primToCons_apply]
    field_simp [hρ]; ring

/-- Single-cell HyQMOM–BGK correction update (`(7.24)–(7.26)`, `numerics_bgk.tex:322–339`):
collisionless `lxwCorrUpdate` for `m < 3`, implicit Radau relaxation for `m = 3, 4`. -/
def bgkCorrUpdate (M_O : ℕ) (dt dx ε : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) (m : Fin 5) : ℝ :=
  let QTilde := lxwCorrUpdate M_O dt dx Q W FLeft FRight
  let SHat := bgkMaxwellCorrNodes M_O QTilde
  let r := radauRatio M_O
  if m.val < 3 then QTilde ℓ m
  else (r * ε / (dt / 2 + r * ε)) * QTilde ℓ m +
    ((dt / 2) / (dt / 2 + r * ε)) *
      (r * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ +
        (C4mat M_O *ᵥ fun a ↦ SHat a m) ℓ)

theorem bgkCorrUpdate_def (M_O : ℕ) (dt dx ε : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) (m : Fin 5) :
    bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ℓ m =
      let QTilde := lxwCorrUpdate M_O dt dx Q W FLeft FRight
      let SHat := bgkMaxwellCorrNodes M_O QTilde
      let r := radauRatio M_O
      if m.val < 3 then QTilde ℓ m
      else (r * ε / (dt / 2 + r * ε)) * QTilde ℓ m +
        ((dt / 2) / (dt / 2 + r * ε)) *
          (r * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ +
            (C4mat M_O *ᵥ fun a ↦ SHat a m) ℓ) := by rfl

@[simp, grind =] theorem bgkCorrUpdate_apply (M_O : ℕ) (dt dx ε : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) (m : Fin 5) :
    bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ℓ m =
      let QTilde := lxwCorrUpdate M_O dt dx Q W FLeft FRight
      let r := radauRatio M_O
      if m.val < 3 then
        Q ℓ m + (dt / (2 * dx)) * ∑ a : Fin M_O, ∑ b : Fin M_O,
          glWeight M_O a * glWeight M_O b * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) *
            hyqmomFlux (primToCons fun m' ↦
              ∑ c, W c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) m -
          (dt / dx) * (dgBasisFun ℓ.val 1 * FRight m - dgBasisFun ℓ.val (-1) * FLeft m)
      else (r * ε / (dt / 2 + r * ε)) * (Q ℓ m + (dt / (2 * dx)) * ∑ a : Fin M_O, ∑ b : Fin M_O,
          glWeight M_O a * glWeight M_O b * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) *
            hyqmomFlux (primToCons fun m' ↦
              ∑ c, W c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) m -
          (dt / dx) * (dgBasisFun ℓ.val 1 * FRight m - dgBasisFun ℓ.val (-1) * FLeft m)) +
        ((dt / 2) / (dt / 2 + r * ε)) *
          (r * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ +
            (C4mat M_O *ᵥ fun a ↦ bgkMaxwellCorrNodes M_O QTilde a m) ℓ) := by
  rw [bgkCorrUpdate_def]; dsimp only
  split_ifs with hm <;> simp [lxwCorrUpdate_apply]

theorem bgkCorrUpdate_lt_three (M_O : ℕ) (dt dx ε : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) {m : Fin 5} (hm : m.val < 3) :
    bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ℓ m =
      lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ m := by
  rw [bgkCorrUpdate_def, ite_eq_left hm]

theorem bgkCorrUpdate_ge_three (M_O : ℕ) (dt dx ε : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ) (FLeft FRight : Fin 5 → ℝ)
    (ℓ : Fin M_O) {m : Fin 5} (hm : 3 ≤ m.val) :
    bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ℓ m =
      (radauRatio M_O * ε / (dt / 2 + radauRatio M_O * ε)) *
          lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ m +
        ((dt / 2) / (dt / 2 + radauRatio M_O * ε)) *
          (radauRatio M_O * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ +
            (C4mat M_O *ᵥ fun a ↦
              bgkMaxwellCorrNodes M_O (lxwCorrUpdate M_O dt dx Q W FLeft FRight) a m) ℓ) := by
  rw [bgkCorrUpdate_def, ite_eq_right (not_lt.mpr hm)]

/-- Periodic `M_elem`-cell HyQMOM–BGK correction step with time-averaged interface fluxes. -/
def bgkCorrStep {M_elem : ℕ} [NeZero M_elem] (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx ε : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (i : Fin M_elem) (ℓ : Fin M_O) (m : Fin 5) : ℝ :=
  bgkCorrUpdate M_O dt dx ε (Q i) (W i) (DeltaM i)
    (lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))
    (lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))) ℓ m

theorem bgkCorrStep_def {M_elem : ℕ} [NeZero M_elem] (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx ε : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (i : Fin M_elem) (ℓ : Fin M_O) (m : Fin 5) :
    bgkCorrStep M_O lambdaSpeed dt dx ε Q W DeltaM i ℓ m =
      bgkCorrUpdate M_O dt dx ε (Q i) (W i) (DeltaM i)
        (lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i))
        (lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))) ℓ m := by rfl

@[simp, grind =] theorem bgkCorrStep_apply {M_elem : ℕ} [NeZero M_elem] (M_O : ℕ)
    (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx ε : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (i : Fin M_elem) (ℓ : Fin M_O) (m : Fin 5) :
    bgkCorrStep M_O lambdaSpeed dt dx ε Q W DeltaM i ℓ m =
      let FLeft := lxwTimeAvgFlux M_O lambdaSpeed (W (i - 1)) (W i)
      let FRight := lxwTimeAvgFlux M_O lambdaSpeed (W i) (W (i + 1))
      let QTilde := lxwCorrUpdate M_O dt dx (Q i) (W i) FLeft FRight
      let r := radauRatio M_O
      if m.val < 3 then
        Q i ℓ m + (dt / (2 * dx)) * ∑ a : Fin M_O, ∑ b : Fin M_O,
          glWeight M_O a * glWeight M_O b * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) *
            hyqmomFlux (primToCons fun m' ↦
              ∑ c, W i c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) m -
          (dt / dx) * (dgBasisFun ℓ.val 1 * FRight m - dgBasisFun ℓ.val (-1) * FLeft m)
      else (r * ε / (dt / 2 + r * ε)) * (Q i ℓ m + (dt / (2 * dx)) * ∑ a : Fin M_O, ∑ b : Fin M_O,
          glWeight M_O a * glWeight M_O b * (dgBasisPoly ℓ.val).derivative.eval (glNode M_O a) *
            hyqmomFlux (primToCons fun m' ↦
              ∑ c, W i c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) m -
          (dt / dx) * (dgBasisFun ℓ.val 1 * FRight m - dgBasisFun ℓ.val (-1) * FLeft m)) +
        ((dt / 2) / (dt / 2 + r * ε)) *
          (r * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM i b m) ℓ +
            (C4mat M_O *ᵥ fun a ↦ bgkMaxwellCorrNodes M_O QTilde a m) ℓ) := by
  rw [bgkCorrStep_def, bgkCorrUpdate_apply]

/-- **Radau quadrature splitting of the BGK source integral** (`(7.22)`, `numerics_bgk.tex:279`):
connects `(1 / (2 ε)) ∫∫ Φ_ℓ(ξ) (∑ b, v_b Ψ_b(τ, ξ)) dτ dξ` to `radauExplicitMat` and
`radauRatio` via `radau_quadrature_factorization_of_pos`, and records the `τ = 1` replacement by
`SHat_m - C3mat *ᵥ Q'_m`. -/
theorem bgk_radau_source_quadrature {M_O : ℕ} (hM : 0 < M_O) (ε : ℝ)
    (v : Fin (M_O * (M_O + 1) / 2) → ℝ) (i : Fin M_O) :
    (1 / (2 * ε)) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgBasisFun i.val ξ *
        (∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b τ ξ) =
      (1 / ε) * (radauExplicitMat M_O *ᵥ v) i +
        (1 / (radauRatio M_O * ε)) * (C4mat M_O *ᵥ fun k ↦
          ∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b 1 (glNode M_O k)) i := by
  have hfac := radau_quadrature_factorization_of_pos hM v i
  have hl : (1 / (2 * ε)) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgBasisFun i.val ξ *
      (∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b τ ξ) =
      (1 / ε) * ((1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgBasisFun i.val ξ *
        (∑ b : Fin (M_O * (M_O + 1) / 2), v b * dgSpaceTimeBasisFun M_O b τ ξ)) := by
    rw [div_eq_mul_inv, mul_inv_rev, mul_assoc]; ring
  rw [hl, hfac, mul_add]
  congr 1
  rw [← mul_assoc, one_div_mul_one_div, mul_comm (radauRatio M_O) ε]

/-- **Implicit Radau equivalence** (`(7.22)` ↔ `(7.26)`): for `0 < M_O`, `0 < dt`, `0 < ε`, and
`m ≥ 3`, `bgkCorrUpdate` is equivalent to solving the semi-implicit Gauss–Radau equation with
unknown `τ = 1` nodal state replaced by `C3mat *ᵥ Q'_m`. -/
theorem bgkCorrUpdate_eq_radau_implicit_solve {M_O : ℕ} (hM : 0 < M_O)
    {dt dx ε : ℝ} (hdt : 0 < dt) (hε : 0 < ε)
    (Q : Fin M_O → Fin 5 → ℝ) (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (FLeft FRight : Fin 5 → ℝ) (Q' : Fin M_O → Fin 5 → ℝ) {m : Fin 5} (hm : 3 ≤ m.val) :
    (∀ ℓ : Fin M_O, Q' ℓ m = bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ℓ m) ↔
      (∀ ℓ : Fin M_O, Q' ℓ m =
        lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ m +
          (dt / (2 * ε)) *
            ((radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ +
              (1 / radauRatio M_O) *
                (C4mat M_O *ᵥ fun k ↦
                  bgkMaxwellCorrNodes M_O (lxwCorrUpdate M_O dt dx Q W FLeft FRight) k m -
                    (C3mat M_O *ᵥ fun ℓ' ↦ Q' ℓ' m) k) ℓ)) := by
  have hr : 0 < radauRatio M_O := radauRatio_pos hM
  have hden : dt / 2 + radauRatio M_O * ε ≠ 0 := by positivity
  let SHat := bgkMaxwellCorrNodes M_O (lxwCorrUpdate M_O dt dx Q W FLeft FRight)
  have hC43 : (C4mat M_O *ᵥ fun k ↦ SHat k m - (C3mat M_O *ᵥ fun ℓ' ↦ Q' ℓ' m) k) =
      (C4mat M_O *ᵥ fun k ↦ SHat k m) - (fun ℓ' ↦ Q' ℓ' m) := by
    change C4mat M_O *ᵥ ((fun k ↦ SHat k m) - (C3mat M_O *ᵥ fun ℓ' ↦ Q' ℓ' m)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, C4mat_mul_C3mat, Matrix.one_mulVec]
  refine forall_congr' fun ℓ ↦ ?_
  rw [bgkCorrUpdate_ge_three M_O dt dx ε Q W DeltaM FLeft FRight ℓ hm]
  have hcoord := congrFun hC43 ℓ
  dsimp only [SHat] at hcoord ⊢
  rw [hcoord, Pi.sub_apply]
  set qt := lxwCorrUpdate M_O dt dx Q W FLeft FRight ℓ m
  set r := radauRatio M_O
  set rm := (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM b m) ℓ
  set s4 := (C4mat M_O *ᵥ fun k ↦ SHat k m) ℓ
  constructor <;> intro h
  · rw [h]; field_simp [hdt.ne', hε.ne', hr.ne', hden]; ring
  · have hmul : (dt / 2 + r * ε) * Q' ℓ m =
        (r * ε) * qt + (dt / 2) * (r * rm + s4) := by
      have h' := congrArg ((2 * r * ε) * ·) h
      field_simp [hdt.ne', hε.ne', hr.ne'] at h' ⊢
      linarith
    have hdiv := congrArg (· / (dt / 2 + r * ε)) hmul
    field_simp [hden] at hdiv ⊢
    linarith

/-- Collision-invariant cell-average update (`m < 3`): `bgkCorrUpdate` reduces to the finite-volume
conservative balance `Q 0 m - (dt / dx) * (FRight m - FLeft m)`. -/
theorem bgkCorrUpdate_cellAvg_collisionInvariant {M_O : ℕ} (hM : 0 < M_O) (dt dx ε : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ) (W DeltaM : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (FLeft FRight : Fin 5 → ℝ) {m : Fin 5} (hm : m.val < 3) :
    bgkCorrUpdate M_O dt dx ε Q W DeltaM FLeft FRight ⟨0, hM⟩ m =
      Q ⟨0, hM⟩ m - (dt / dx) * (FRight m - FLeft m) := by
  rw [bgkCorrUpdate_lt_three M_O dt dx ε Q W DeltaM FLeft FRight ⟨0, hM⟩ hm]
  simpa using congrFun (lxwCorrUpdate_cellAvg hM dt dx Q W FLeft FRight) m

/-- **Global conservation of collision invariants** (`m < 3`, mass/momentum/energy) across any
periodic `M_elem`-cell mesh under `bgkCorrStep`. -/
theorem sum_bgkCorrStep_cellAvg_collisionInvariant_eq {M_elem M_O : ℕ} [NeZero M_elem]
    (hM : 0 < M_O) (lambdaSpeed : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (dt dx ε : ℝ)
    (Q : Fin M_elem → Fin M_O → Fin 5 → ℝ)
    (W DeltaM : Fin M_elem → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    {m : Fin 5} (hm : m.val < 3) :
    ∑ i : Fin M_elem, bgkCorrStep M_O lambdaSpeed dt dx ε Q W DeltaM i ⟨0, hM⟩ m =
      ∑ i : Fin M_elem, Q i ⟨0, hM⟩ m := by
  simp_rw [bgkCorrStep_def, bgkCorrUpdate_lt_three M_O dt dx ε _ _ _ _ _ _ hm]
  have hcons := congrFun (sum_lxwCorrUpdate_cellAvg_eq hM lambdaSpeed dt dx Q W) m
  simpa only [Finset.sum_apply] using hcons

/-- Bridge identity between `C1mat` nodal reconstruction and `predEval`. -/
theorem mulVec_C1mat_eq_predEval (M_O : ℕ) (W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ)
    (a : Fin (M_O * M_O)) (m : Fin 5) :
    (C1mat M_O *ᵥ fun b ↦ W b m) a =
      predEval M_O W (tensorGLNode M_O a).1 (tensorGLNode M_O a).2 m := by
  simp only [Matrix.mulVec, dotProduct, C1mat_apply, predEval_apply]

/-- Bridge identity between `C3mat` nodal reconstruction and `corrEval`. -/
theorem mulVec_C3mat_eq_corrEval (M_O : ℕ) (Q : Fin M_O → Fin 5 → ℝ)
    (a : Fin M_O) (m : Fin 5) :
    (C3mat M_O *ᵥ fun b ↦ Q b m) a = corrEval M_O Q (glNode M_O a) m := by
  simp only [Matrix.mulVec, dotProduct, C3mat_apply, corrEval_apply]

/-- **Realizability of the `ε → 0⁺` Maxwellian cell-average limit**: whenever spatial Gauss–Legendre
nodes `glNode M_O a` have `0 < ρ` and `0 < p` under `QTilde`, the limiting cell average
`![QTilde 0 0, QTilde 0 1, QTilde 0 2, (C4mat *ᵥ SHat_3) 0, (C4mat *ᵥ SHat_4) 0]` is
`IsRealizableCons`. -/
theorem isRealizableCons_maxwellCellAvg_limit {M_O : ℕ} (hM : 0 < M_O)
    (QTilde : Fin M_O → Fin 5 → ℝ)
    (hρ : ∀ a : Fin M_O, 0 < densityOfCons (corrEval M_O QTilde (glNode M_O a)))
    (hp : ∀ a : Fin M_O, 0 < pressureOfCons (corrEval M_O QTilde (glNode M_O a))) :
    let SHat := bgkMaxwellCorrNodes M_O QTilde
    IsRealizableCons
      ![QTilde ⟨0, hM⟩ 0, QTilde ⟨0, hM⟩ 1, QTilde ⟨0, hM⟩ 2,
        (C4mat M_O *ᵥ fun a ↦ SHat a 3) ⟨0, hM⟩,
        (C4mat M_O *ᵥ fun a ↦ SHat a 4) ⟨0, hM⟩] := by
  intro SHat
  let i0 : Fin M_O := ⟨0, hM⟩
  have hC4_row0 : ∀ v : Fin M_O → ℝ,
      (C4mat M_O *ᵥ v) i0 = ∑ a : Fin M_O, (glWeight M_O a / 2) * v a := fun v ↦ by
    simp only [Matrix.mulVec, dotProduct, C4mat_apply, i0, dgBasisFun_zero, mul_one]
  have hQ_eq : ∀ m : Fin 5, QTilde i0 m =
      ∑ a : Fin M_O, (glWeight M_O a / 2) * corrEval M_O QTilde (glNode M_O a) m := fun m ↦ by
    have h43 := congrFun
      (show (C4mat M_O *ᵥ (C3mat M_O *ᵥ fun b ↦ QTilde b m)) = fun b ↦ QTilde b m by
        rw [Matrix.mulVec_mulVec, C4mat_mul_C3mat, Matrix.one_mulVec]) i0
    rw [hC4_row0] at h43
    rw [← h43]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mulVec_C3mat_eq_corrEval]
  have hSHat_low : ∀ (a : Fin M_O) (m : Fin 5), m.val < 3 →
      SHat a m = corrEval M_O QTilde (glNode M_O a) m := by
    intro a m hm
    have hρa : corrEval M_O QTilde (glNode M_O a) 0 ≠ 0 := by
      simpa [densityOfCons_apply] using (hρ a).ne'
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · simp only [SHat, bgkMaxwellCorrNodes_apply, Matrix.cons_val_zero, mulVec_C3mat_eq_corrEval]
    · simp only [SHat, bgkMaxwellCorrNodes_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        mulVec_C3mat_eq_corrEval]
      field_simp [hρa]
    · simp only [SHat, bgkMaxwellCorrNodes_apply, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mulVec_C3mat_eq_corrEval]
      field_simp [hρa]; ring
  have hcombo : ![QTilde i0 0, QTilde i0 1, QTilde i0 2,
      (C4mat M_O *ᵥ fun a ↦ SHat a 3) i0, (C4mat M_O *ᵥ fun a ↦ SHat a 4) i0] =
      ∑ a : Fin M_O, (glWeight M_O a / 2) • SHat a := by
    ext m; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
    · simpa [hSHat_low _ 0 (by decide)] using hQ_eq 0
    · simpa [hSHat_low _ 1 (by decide)] using hQ_eq 1
    · simpa [hSHat_low _ 2 (by decide)] using hQ_eq 2
    · simpa using hC4_row0 (fun a ↦ SHat a 3)
    · simpa using hC4_row0 (fun a ↦ SHat a 4)
  rw [hcombo]
  refine convex_isRealizableCons.sum_mem (fun a _ ↦ div_nonneg (glWeight_pos M_O a).le zero_le_two)
    (by rw [← Finset.sum_div, sum_glWeight hM, div_self two_ne_zero]) fun a _ ↦ ?_
  have hρa_pos : 0 < (C3mat M_O *ᵥ fun b ↦ QTilde b 0) a := by
    rw [mulVec_C3mat_eq_corrEval]; exact hρ a
  have hpa_pos : 0 < (C3mat M_O *ᵥ fun b ↦ QTilde b 2) a -
      ((C3mat M_O *ᵥ fun b ↦ QTilde b 1) a) ^ 2 / (C3mat M_O *ᵥ fun b ↦ QTilde b 0) a := by
    simpa [mulVec_C3mat_eq_corrEval, pressureOfCons_apply] using hp a
  change IsRealizableCons (SHat a)
  rw [show SHat a = primToCons ![_, _, _, 0, _] from
    bgkMaxwellCorrNodes_eq_primToCons M_O QTilde a hρa_pos.ne', isRealizableCons_primToCons_iff,
    isRealizablePrim_iff]
  exact ⟨hρa_pos, hpa_pos, div_pos (mul_pos two_pos (sq_pos_of_pos hpa_pos)) hρa_pos⟩

/-- **Limiter compatibility for HyQMOM–BGK** (`Note`, `numerics_bgk.tex:341–344`):
Limiters I, II, III, and IV apply directly to the BGK prediction, cell-average, and correction
states; in particular, Limiter I guarantees positive `C1mat` nodal `ρ, p` in
`bgkNonlinearPredSource` and `bgkPostPredSourceCons`, and Limiter III guarantees positive `C3mat`
nodal `ρ, p` for `isRealizableCons_maxwellCellAvg_limit`. -/
theorem bgk_limiters_compatible {M_O : ℕ} [NeZero M_O] {eps : ℝ} (heps : 0 < eps) :
    let hM : 0 < M_O := NeZero.pos M_O
    (∀ W : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ,
      eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 0 →
      eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 2 →
      eps ≤ W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ 4 →
      let W' := predLimiterApply M_O (predLimiterTheta M_O eps W) W
      (W' ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩ =
          W ⟨0, Nat.div_pos (by nlinarith) (by norm_num)⟩) ∧
        ∀ a : Fin (M_O * M_O),
          0 < (C1mat M_O *ᵥ fun b ↦ W' b 0) a ∧
          0 < (C1mat M_O *ᵥ fun b ↦ W' b 2) a) ∧
    (∀ dt dx : ℝ, 0 < dt → 0 < dx → ∀ qRus ΔF_L ΔF_R : Fin 5 → ℝ,
      eps ≤ densityOfCons qRus → eps ≤ pressureOfCons qRus → eps ≤ kurtosisOfCons qRus →
      ∀ θ_L θ_R : ℝ, 0 ≤ θ_L → θ_L ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).1 →
        0 ≤ θ_R → θ_R ≤ (limiterIICellBounds dt dx eps qRus ΔF_L ΔF_R).2 →
        IsRealizableCons (blendedCellAvgUpdate dt dx qRus ΔF_L ΔF_R θ_L θ_R)) ∧
    (∀ Q : Fin M_O → Fin 5 → ℝ,
      eps ≤ densityOfCons (Q 0) → eps ≤ pressureOfCons (Q 0) → eps ≤ kurtosisOfCons (Q 0) →
      let Q' := corrLimiterApply M_O eps Q
      let SHat := bgkMaxwellCorrNodes M_O Q'
      Q' 0 = Q 0 ∧
        (∀ ξ ∈ spacePosFinset M_O, IsRealizableCons (corrEval M_O Q' ξ)) ∧
        IsRealizableCons
          ![Q' ⟨0, hM⟩ 0, Q' ⟨0, hM⟩ 1, Q' ⟨0, hM⟩ 2,
            (C4mat M_O *ᵥ fun a ↦ SHat a 3) ⟨0, hM⟩,
            (C4mat M_O *ᵥ fun a ↦ SHat a 4) ⟨0, hM⟩]) ∧
    (∀ A0 h : ℝ, 0 ≤ A0 → 0 ≤ h → ∀ Q_L Q_C Q_R : Fin M_O → Fin 5 → ℝ,
      oscLimiterApply M_O A0 h Q_L Q_C Q_R 0 = Q_C 0 ∧
      (∀ ξ ∈ spacePosFinset M_O,
        (oscLimiterBounds A0 h (oscLimiterObservables (Q_C 0))
          (fun ℓ ↦ max (oscCellMax M_O Q_L ℓ)
            (max (oscCellMax M_O Q_C ℓ) (oscCellMax M_O Q_R ℓ)))
          (fun ℓ ↦ min (oscCellMin M_O Q_L ℓ)
            (min (oscCellMin M_O Q_C ℓ) (oscCellMin M_O Q_R ℓ)))).2 0 ≤
          densityOfCons (corrEval M_O (oscLimiterApply M_O A0 h Q_L Q_C Q_R) ξ)) ∧
      ((0 < densityOfCons (Q_C 0) ∧
          ∀ ξ ∈ spacePosFinset M_O, 0 < densityOfCons (corrEval M_O Q_C ξ)) →
        ∀ ξ ∈ spacePosFinset M_O,
          min (pressureOfCons (Q_C 0)) ((spacePosFinset M_O).inf' (spacePosFinset_nonempty M_O)
            fun x ↦ pressureOfCons (corrEval M_O Q_C x)) ≤
            pressureOfCons (corrEval M_O (oscLimiterApply M_O A0 h Q_L Q_C Q_R) ξ))) := by
  intro hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hρ hp hk W'
    refine ⟨predLimiterApply_avg hM _ W, fun a ↦ ?_⟩
    have ha_mem : tensorGLNode M_O a ∈ spaceTimePosFinset M_O := by
      rw [← Finset.mem_coe, coe_spaceTimePosFinset, tensorGLNode_def]
      exact glNode_pair_mem_spaceTimePosPoints M_O _ _
    have hpt := isRealizablePrim_predLimiterApply hM heps hρ hp hk (tensorGLNode M_O a) ha_mem
    rw [mulVec_C1mat_eq_predEval, mulVec_C1mat_eq_predEval]
    exact ⟨heps.trans_le hpt.1, heps.trans_le hpt.2.1⟩
  · intro dt dx hdt hdx qRus ΔF_L ΔF_R hρ hp hk θ_L θ_R hL0 hL1 hR0 hR1
    exact (limiterII_positivity_preserving hdt hdx heps hρ hp hk hL0 hL1 hR0 hR1).2.2.2
  · intro Q hρ hp hk Q' SHat
    have hpts := isRealizableCons_corrLimiterApply heps hρ hp hk
    refine ⟨corrLimiterApply_cellAvg eps Q, fun ξ hξ ↦ (hpts ξ hξ).2.2.2, ?_⟩
    refine isRealizableCons_maxwellCellAvg_limit hM Q' (fun a ↦ ?_) (fun a ↦ ?_)
    · have ha_mem : glNode M_O a ∈ spacePosFinset M_O := by
        rw [← Finset.mem_coe, coe_spacePosFinset]; exact glNode_mem_spacePosPoints M_O a
      exact heps.trans_le (hpts _ ha_mem).1
    · have ha_mem : glNode M_O a ∈ spacePosFinset M_O := by
        rw [← Finset.mem_coe, coe_spacePosFinset]; exact glNode_mem_spacePosPoints M_O a
      exact heps.trans_le (hpts _ ha_mem).2.1
  · intro A0 h hA0 hh Q_L Q_C Q_R
    refine ⟨oscLimiterApply_cellAvg A0 h Q_L Q_C Q_R,
      fun ξ hξ ↦ (oscLimiterApply_density_bounds hA0 hh Q_L Q_C Q_R ξ hξ).1,
      fun ⟨hρ0, hρ_pts⟩ ξ hξ ↦ oscLimiterApply_pressure_lower A0 h Q_L Q_C Q_R hρ0 hρ_pts ξ hξ⟩

end BGKCorrection

end Papers.arxiv_2111_03709
