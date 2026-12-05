module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ErrataHelpers

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Accepted Inaccurate Ratio Step Counterexample for Literal RSDFO (`arXiv:2102.12016`)

Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 3)` for the literal Algorithm 1
(`` lines 349–350) accepted inaccurate step discrepancy in Cartis and Roberts,
*Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
(`dfbgn.tex`): accepting `η₁ ≤ ρ_k < η₂` when `k ∈ Lᶜ` moves
`x_{k+1} ≠ x_k` while setting `CHECK_MODEL = TRUE`, breaking well-alignment invariance
(`k + 1 ∈ A ↔ k ∈ A`) and refuting literal ``
(`exists_literal_accepted_inaccurate_step_breaks_alignment`).

## Main declarations

- `Papers.arxiv_2102_12016.exists_literal_accepted_inaccurate_step_breaks_alignment`

## Source correspondence

- `dfbgn.tex` (`arXiv:2102.12016`):
  - `` (lines 349–350) and `` (lines 603–613):
    `exists_literal_accepted_inaccurate_step_breaks_alignment`.

## Formalization Notes

Witnesses the literal `` accepted inaccurate step discrepancy; see
`Papers/arxiv_2102_12016/RSDFOAlgorithm.lean` for the repaired transition predicate and
`Papers/arxiv_2102_12016/ErratumCriticality.lean` and
`Papers/arxiv_2102_12016/ChernoffErrata.lean` for the remaining errata counterexamples.
-/

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section Erratum2AcceptedInaccurateStep

private noncomputable def errataParams2 : RSDFOParams where
  Δ₀ := 4; Δmax := 10; γdec := 1 / 2; γinc := 64; γincBar := 64; εC := 1; μ := 2; γC := 1 / 2
  βF := 1 / 4; γF := 1 / 2; η₁ := 1 / 8; η₂ := 3 / 4; κef := 1; κeg := 1; κH := 6
  c₁ := 1 / 2; αQ := 1 / 2

private lemma errataParams2_admissible :
    errataParams2.IsAdmissible ∧ errataParams2.βF ≤ c2Const errataParams2 ∧
      (errataParams2.γmin ^ 2)⁻¹ < errataParams2.γinc := by
  have hadm : errataParams2.IsAdmissible := by
    rw [RSDFOParams.isAdmissible_iff]; norm_num [errataParams2]
  have hβ : errataParams2.βF ≤ c2Const errataParams2 := by
    rw [c2Const_eq_sqrt_sub_one hadm.c₁_pos.le]
    have hsq : (5 / 4 : ℝ) ≤ Real.sqrt (1 + 2 * errataParams2.c₁) :=
      Real.le_sqrt_of_sq_le (by norm_num [errataParams2])
    change (1 / 4 : ℝ) ≤ Real.sqrt (1 + 2 * errataParams2.c₁) - 1; linarith
  have hγmin : errataParams2.γmin = 1 / 4 := by rw [RSDFOParams.γmin_def]; norm_num [errataParams2]
  exact ⟨hadm, hβ, by rw [hγmin]; norm_num [errataParams2]⟩

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

private lemma vec3_ofLp (a b c : ℝ) :
    (vec3 a b c).ofLp 0 = a ∧ (vec3 a b c).ofLp 1 = b ∧ (vec3 a b c).ofLp 2 = c := by
  simp [vec3]

private lemma quadObj_vec3 (a b c : ℝ) :
    quadObj 3 (vec3 a b c) = (1 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [quadObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h := vec3_ofLp a b c
  simp only [Real.norm_eq_abs, sq_abs, h.1, h.2.1, h.2.2]

private lemma norm_vec3 (a b c : ℝ) :
    ‖vec3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h := vec3_ofLp a b c
  simp only [Real.norm_eq_abs, sq_abs, h.1, h.2.1, h.2.2]

private noncomputable def inaccTraj : ℕ → RSDFOState 3 1
  | 0 => { x := vec3 1 1 1, Δ := 4, checkModel := false, Q := unitCol 3 0,
           mHat := { constVal := 3 / 2, gradHat := EuclideanSpace.single 0 6,
                     hessHat := (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
           sHat := EuclideanSpace.single 0 (-1) }
  | 1 => { x := vec3 0 1 1, Δ := 2, checkModel := true, Q := unitCol 3 0,
           mHat := { constVal := 1, gradHat := EuclideanSpace.single 0 2,
                     hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
           sHat := EuclideanSpace.single 0 (-2) }
  | 2 => { x := vec3 0 1 1, Δ := 1, checkModel := false, Q := unitCol 3 1,
           mHat := { constVal := 1, gradHat := EuclideanSpace.single 0 (5 / 2),
                     hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
           sHat := EuclideanSpace.single 0 (-1) }
  | k + 3 => { x := vec3 0 0 1, Δ := (1 / 2 : ℝ) ^ k, checkModel := decide (k = 0),
               Q := unitCol 3 1,
               mHat := { constVal := 1 / 2, gradHat := EuclideanSpace.single 0 ((1 / 2 : ℝ) ^ k),
                         hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
               sHat := EuclideanSpace.single 0 (-((1 / 2 : ℝ) ^ k)) }

private lemma inacc_step_accept_inacc (i₀ : Fin 3) {x xNext : EuclideanSpace ℝ (Fin 3)}
    {Δ ΔNext g h s ρ : ℝ} {QNext : Matrix (Fin 3) (Fin 1) ℝ}
    (hΔ : 0 < Δ) (hh : 0 < h) (hH : h ≤ 6) (hg : 1 ≤ g)
    (hcp : EuclideanSpace.single 0 s = Optimization.cauchyPoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (EuclideanSpace.single 0 g) Δ)
    (hs_lb : (1 / 4 : ℝ) * Δ ≤ |s|)
    (hnlin : ¬ IsQFullyLinear (quadObj 3) (unitCol 3 i₀) x Δ 1 1
      { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
        hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) })
    (hρ_eq : rsdfoRatio (quadObj 3) (unitCol 3 i₀) x
      { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
        hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) } (EuclideanSpace.single 0 s) = ρ)
    (hρ_lo : 1 / 8 ≤ ρ) (hρ_hi : ρ < 3 / 4)
    (hx_eq : xNext = x + (unitCol 3 i₀).toEuclideanLin (EuclideanSpace.single 0 s))
    (hΔ_eq : ΔNext = max ((1 / 2 : ℝ) * Δ) |s|)
    (hQ_eq : QNext = unitCol 3 i₀) {mNext : ReducedQuadModel 1} {sNext : EuclideanSpace ℝ (Fin 1)} :
    let st : RSDFOState 3 1 :=
      { x := x, Δ := Δ, checkModel := false, Q := unitCol 3 i₀,
        mHat := { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
                  hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
        sHat := EuclideanSpace.single 0 s }
    let stNext : RSDFOState 3 1 :=
      { x := xNext, Δ := ΔNext, checkModel := true, Q := QNext, mHat := mNext, sHat := sNext }
    IsLiteralRSDFOStep errataParams2 (quadObj 3) st stNext ∧
      ¬ IsCriticalityCondition errataParams2 st.mHat st.Δ
        (IsQFullyLinear (quadObj 3) st.Q st.x st.Δ errataParams2.κef
          errataParams2.κeg st.mHat) := by
  intro st stNext
  have hnc : ¬ IsCriticalityCondition errataParams2 st.mHat st.Δ
      (IsQFullyLinear (quadObj 3) st.Q st.x st.Δ errataParams2.κef
        errataParams2.κeg st.mHat) := by
    rw [not_isCriticalityCondition_iff]; left
    simpa [st, errataParams2, PiLp.norm_single, Real.norm_of_nonneg (by linarith : 0 ≤ g)] using hg
  have hcauchy : IsCauchyStep errataParams2 st.mHat st.Δ st.sHat := by
    change IsCauchyStep errataParams2 st.mHat Δ (EuclideanSpace.single 0 s)
    rw [hcp]
    exact isCauchyStep_cauchyPoint (by norm_num [errataParams2]) (by norm_num [errataParams2]) _
      hΔ.le
  have hnorm_s : ‖st.sHat‖ = |s| := by simp [st, PiLp.norm_single, Real.norm_eq_abs]
  have hH_le : ‖st.mHat.hessHat‖ ≤ errataParams2.κH := by
    change ‖h • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 6
    exact (norm_fin_one_smul_one_le h).trans (by rw [abs_of_pos hh]; exact hH)
  rw [isLiteralRSDFOStep_def]
  refine ⟨⟨by simp [st], fin_one_smul_one_isSymm h, hH_le, hcauchy, ?_, ?_, ?_, ?_, ?_⟩, hnc⟩
  · intro hc; cases hc
  · intro _; exact hQ_eq
  · intro hc; exact absurd hc hnc
  · intro _ hs; rw [hnorm_s] at hs
    exact absurd hs (not_lt.mpr (by simpa [st, errataParams2] using hs_lb))
  · intro _ _
    refine ⟨fun _ ↦ hx_eq, fun hlt ↦ absurd hlt (not_lt.mpr (by
        simpa [st, errataParams2, hρ_eq] using hρ_lo)),
      fun hge ↦ absurd hge (not_le.mpr (by simpa [st, errataParams2, hρ_eq] using hρ_hi)),
      fun _ _ ↦ by rw [hnorm_s]; exact hΔ_eq,
      fun hlt ↦ absurd hlt (not_lt.mpr (by simpa [st, errataParams2, hρ_eq] using hρ_lo)), ?_⟩
    have hnot : ¬ (errataParams2.η₂ ≤ rsdfoRatio (quadObj 3) st.Q st.x st.mHat st.sHat ∨
        IsQFullyLinear (quadObj 3) st.Q st.x st.Δ errataParams2.κef errataParams2.κeg st.mHat) := by
      rintro (h2 | hl)
      · exact (not_le.mpr hρ_hi) (by simpa [st, errataParams2, hρ_eq] using h2)
      · exact hnlin hl
    refine ⟨?_, fun h ↦ absurd h hnot⟩
    intro h; cases h

private lemma inacc_step_reject_lin (i₀ : Fin 3) {x : EuclideanSpace ℝ (Fin 3)}
    {Δ ΔNext g : ℝ} {cm : Bool} {QNext : Matrix (Fin 3) (Fin 1) ℝ}
    (hΔ : 0 < Δ) (hg : 0 < g)
    (hcp : EuclideanSpace.single 0 (-Δ) = Optimization.cauchyPoint
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (EuclideanSpace.single 0 g) Δ)
    (hcrit_ge : (1 / 2 : ℝ) * Δ ≤ g)
    (hlin : IsQFullyLinear (quadObj 3) (unitCol 3 i₀) x Δ 1 1
      { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) })
    (hρ_neg : rsdfoRatio (quadObj 3) (unitCol 3 i₀) x
      { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
      (EuclideanSpace.single 0 (-Δ)) < 0)
    (hΔ_eq : ΔNext = (1 / 2 : ℝ) * Δ)
    {mNext : ReducedQuadModel 1} {sNext : EuclideanSpace ℝ (Fin 1)} :
    let st : RSDFOState 3 1 :=
      { x := x, Δ := Δ, checkModel := cm, Q := unitCol 3 i₀,
        mHat := { constVal := quadObj 3 x, gradHat := EuclideanSpace.single 0 g,
                  hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
        sHat := EuclideanSpace.single 0 (-Δ) }
    let stNext : RSDFOState 3 1 :=
      { x := x, Δ := ΔNext, checkModel := false, Q := QNext, mHat := mNext, sHat := sNext }
    IsLiteralRSDFOStep errataParams2 (quadObj 3) st stNext ∧
      ¬ IsCriticalityCondition errataParams2 st.mHat st.Δ
        (IsQFullyLinear (quadObj 3) st.Q st.x st.Δ errataParams2.κef
          errataParams2.κeg st.mHat) := by
  intro st stNext
  have hnc : ¬ IsCriticalityCondition errataParams2 st.mHat st.Δ
      (IsQFullyLinear (quadObj 3) st.Q st.x st.Δ errataParams2.κef
        errataParams2.κeg st.mHat) := by
    rw [not_isCriticalityCondition_iff]; right
    exact ⟨by simpa [st, errataParams2, PiLp.norm_single, Real.norm_of_nonneg hg.le] using hcrit_ge,
      hlin⟩
  have hcauchy : IsCauchyStep errataParams2 st.mHat st.Δ st.sHat := by
    change IsCauchyStep errataParams2 st.mHat Δ (EuclideanSpace.single 0 (-Δ))
    rw [hcp]
    exact isCauchyStep_cauchyPoint (by norm_num [errataParams2]) (by norm_num [errataParams2]) _
      hΔ.le
  have hnorm_s : ‖st.sHat‖ = Δ := by simp [st, PiLp.norm_single, Real.norm_of_nonneg hΔ.le]
  have hH_le : ‖st.mHat.hessHat‖ ≤ errataParams2.κH := by
    change ‖(1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 6
    exact (norm_fin_one_smul_one_le 1).trans (by norm_num)
  rw [isLiteralRSDFOStep_def]
  refine ⟨⟨by simp [st], fin_one_smul_one_isSymm 1, hH_le, hcauchy, ?_, ?_, ?_, ?_, ?_⟩, hnc⟩
  · intro _; exact hlin
  · intro h; cases h
  · intro hc; exact absurd hc hnc
  · intro _ hs; rw [hnorm_s] at hs
    have hlt : Δ < (1 / 4 : ℝ) * Δ := by simpa [st, errataParams2] using hs
    linarith
  · intro _ _
    refine ⟨fun hge ↦ absurd hρ_neg (not_lt.mpr (by
        have : (1 / 8 : ℝ) ≤ errataParams2.η₁ := by norm_num [errataParams2]
        linarith)),
      fun _ ↦ rfl,
      fun hge ↦ absurd hρ_neg (not_lt.mpr (by
        have : (3 / 4 : ℝ) ≤ errataParams2.η₂ := by norm_num [errataParams2]
        linarith)),
      fun hge _ ↦ absurd hρ_neg (not_lt.mpr (by
        have : (1 / 8 : ℝ) ≤ errataParams2.η₁ := by norm_num [errataParams2]
        linarith)),
      fun _ ↦ by
        rw [hnorm_s]
        change ΔNext = min ((1 / 2 : ℝ) * Δ) Δ
        rw [hΔ_eq, min_eq_left (by linarith)],
      ⟨fun _ ↦ Or.inr hlin, fun _ ↦ rfl⟩⟩

private lemma inaccTraj_steps :
    (IsLiteralRSDFOStep errataParams2 (quadObj 3) (inaccTraj 0) (inaccTraj 1) ∧
      ¬ IsCriticalityCondition errataParams2 (inaccTraj 0).mHat (inaccTraj 0).Δ
        (IsQFullyLinear (quadObj 3) (inaccTraj 0).Q (inaccTraj 0).x (inaccTraj 0).Δ
          errataParams2.κef errataParams2.κeg (inaccTraj 0).mHat) ∧
      ¬ IsQFullyLinear (quadObj 3) (inaccTraj 0).Q (inaccTraj 0).x (inaccTraj 0).Δ
          errataParams2.κef errataParams2.κeg (inaccTraj 0).mHat ∧
      rsdfoRatio (quadObj 3) (inaccTraj 0).Q (inaccTraj 0).x (inaccTraj 0).mHat
        (inaccTraj 0).sHat = 1 / 6) ∧
    (IsLiteralRSDFOStep errataParams2 (quadObj 3) (inaccTraj 1) (inaccTraj 2) ∧
      ¬ IsCriticalityCondition errataParams2 (inaccTraj 1).mHat (inaccTraj 1).Δ
        (IsQFullyLinear (quadObj 3) (inaccTraj 1).Q (inaccTraj 1).x (inaccTraj 1).Δ
          errataParams2.κef errataParams2.κeg (inaccTraj 1).mHat)) ∧
    (IsLiteralRSDFOStep errataParams2 (quadObj 3) (inaccTraj 2) (inaccTraj 3) ∧
      ¬ IsCriticalityCondition errataParams2 (inaccTraj 2).mHat (inaccTraj 2).Δ
        (IsQFullyLinear (quadObj 3) (inaccTraj 2).Q (inaccTraj 2).x (inaccTraj 2).Δ
          errataParams2.κef errataParams2.κeg (inaccTraj 2).mHat) ∧
      ¬ IsQFullyLinear (quadObj 3) (inaccTraj 2).Q (inaccTraj 2).x (inaccTraj 2).Δ
          errataParams2.κef errataParams2.κeg (inaccTraj 2).mHat ∧
      rsdfoRatio (quadObj 3) (inaccTraj 2).Q (inaccTraj 2).x (inaccTraj 2).mHat
        (inaccTraj 2).sHat = 1 / 4) ∧
    (∀ m : ℕ, IsLiteralRSDFOStep errataParams2 (quadObj 3) (inaccTraj (m + 3))
        (inaccTraj (m + 4)) ∧
      ¬ IsCriticalityCondition errataParams2 (inaccTraj (m + 3)).mHat (inaccTraj (m + 3)).Δ
        (IsQFullyLinear (quadObj 3) (inaccTraj (m + 3)).Q (inaccTraj (m + 3)).x
          (inaccTraj (m + 3)).Δ errataParams2.κef errataParams2.κeg
          (inaccTraj (m + 3)).mHat)) := by
  have hx0 : quadObj 3 (vec3 1 1 1) = 3 / 2 := by rw [quadObj_vec3]; norm_num
  have hx1 : quadObj 3 (vec3 0 1 1) = 1 := by rw [quadObj_vec3]; norm_num
  have hx3 : quadObj 3 (vec3 0 0 1) = 1 / 2 := by rw [quadObj_vec3]; norm_num
  have hL0 := vec3_ofLp 1 1 1; have hL1 := vec3_ofLp 0 1 1; have hL3 := vec3_ofLp 0 0 1
  have hnlin0 : ¬ IsQFullyLinear (quadObj 3) (unitCol 3 0) (vec3 1 1 1) 4 1 1
      { constVal := quadObj 3 (vec3 1 1 1), gradHat := EuclideanSpace.single 0 6,
        hessHat := (6 : ℝ) • 1 } :=
    not_isQFullyLinear_quadObj_unitCol_of_gt 3 0 (vec3 1 1 1) (by norm_num)
      (by rw [hL0.1]; norm_num)
  have hx0_add : vec3 1 1 1 + (unitCol 3 0).toEuclideanLin (EuclideanSpace.single 0 (-1)) =
      vec3 0 1 1 := by
    ext i; fin_cases i <;> simp [unitCol_toEuclideanLin, vec3]
  have hρ0 : rsdfoRatio (quadObj 3) (unitCol 3 0) (vec3 1 1 1)
      { constVal := quadObj 3 (vec3 1 1 1), gradHat := EuclideanSpace.single 0 6,
        hessHat := (6 : ℝ) • 1 } (EuclideanSpace.single 0 (-1)) = 1 / 6 := by
    have he1 := single_model_eval (3 / 2) 6 6 (EuclideanSpace.single 0 (-1))
    rw [rsdfoRatio_def, hx0_add, hx0, hx1]; simp only [ReducedQuadModel.eval_zero]; rw [he1]
    simp; norm_num
  have hs0 := inacc_step_accept_inacc 0 (x := vec3 1 1 1) (xNext := vec3 0 1 1)
    (Δ := 4) (ΔNext := 2) (g := 6) (h := 6) (s := -1) (ρ := 1 / 6) (QNext := unitCol 3 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa [show -(6 / 6 : ℝ) = -1 by norm_num] using (cauchyPoint_fin_one_smul_one_le
      (g := 6) (h := 6) (Δ := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm)
    (by norm_num) hnlin0 hρ0 (by norm_num) (by norm_num) hx0_add.symm (by norm_num) rfl
    (mNext := (inaccTraj 1).mHat) (sNext := (inaccTraj 1).sHat)
  have hlin1 : IsQFullyLinear (quadObj 3) (unitCol 3 0) (vec3 0 1 1) 2 1 1
      { constVal := quadObj 3 (vec3 0 1 1), gradHat := EuclideanSpace.single 0 2,
        hessHat := (1 : ℝ) • 1 } :=
    isQFullyLinear_quadObj_unitCol_one_of_le 3 0 (vec3 0 1 1) (by norm_num)
      (by rw [hL1.1]; norm_num) (by rw [hL1.1]; norm_num)
  have hx1_add : vec3 0 1 1 + (unitCol 3 0).toEuclideanLin (EuclideanSpace.single 0 (-2)) =
      vec3 (-2) 1 1 := by
    ext i; fin_cases i <;> simp [unitCol_toEuclideanLin, vec3]
  have hρ1 : rsdfoRatio (quadObj 3) (unitCol 3 0) (vec3 0 1 1)
      { constVal := quadObj 3 (vec3 0 1 1), gradHat := EuclideanSpace.single 0 2,
        hessHat := (1 : ℝ) • 1 } (EuclideanSpace.single 0 (-2)) < 0 := by
    have he1 := single_model_eval 1 2 1 (EuclideanSpace.single 0 (-2))
    rw [rsdfoRatio_def, hx1_add, hx1,
      show quadObj 3 (vec3 (-2) 1 1) = 3 by rw [quadObj_vec3]; norm_num]
    simp only [ReducedQuadModel.eval_zero]; rw [he1]; simp; norm_num
  have hs1 := inacc_step_reject_lin 0 (x := vec3 0 1 1) (Δ := 2) (ΔNext := 1) (g := 2)
    (cm := true) (QNext := unitCol 3 1) (by norm_num) (by norm_num)
    (by simpa using (cauchyPoint_fin_one_smul_one_le (g := 2) (h := 1) (Δ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm)
    (by norm_num) hlin1 hρ1 (by norm_num)
    (mNext := (inaccTraj 2).mHat) (sNext := (inaccTraj 2).sHat)
  have hnlin2 : ¬ IsQFullyLinear (quadObj 3) (unitCol 3 1) (vec3 0 1 1) 1 1 1
      { constVal := quadObj 3 (vec3 0 1 1), gradHat := EuclideanSpace.single 0 (5 / 2),
        hessHat := (1 : ℝ) • 1 } :=
    not_isQFullyLinear_quadObj_unitCol_of_gt 3 1 (vec3 0 1 1) zero_le_one
      (by rw [hL1.2.1]; norm_num)
  have hx2_add : vec3 0 1 1 + (unitCol 3 1).toEuclideanLin (EuclideanSpace.single 0 (-1)) =
      vec3 0 0 1 := by
    ext i; simp [unitCol_toEuclideanLin, vec3]
  have hρ2 : rsdfoRatio (quadObj 3) (unitCol 3 1) (vec3 0 1 1)
      { constVal := quadObj 3 (vec3 0 1 1), gradHat := EuclideanSpace.single 0 (5 / 2),
        hessHat := (1 : ℝ) • 1 } (EuclideanSpace.single 0 (-1)) = 1 / 4 := by
    have he1 := single_model_eval 1 (5 / 2) 1 (EuclideanSpace.single 0 (-1))
    rw [rsdfoRatio_def, hx2_add, hx1, hx3]; simp only [ReducedQuadModel.eval_zero]; rw [he1]
    simp; norm_num
  have hs2 := inacc_step_accept_inacc 1 (x := vec3 0 1 1) (xNext := vec3 0 0 1)
    (Δ := 1) (ΔNext := 1) (g := 5 / 2) (h := 1) (s := -1) (ρ := 1 / 4) (QNext := unitCol 3 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using (cauchyPoint_fin_one_smul_one_lt (g := 5 / 2) (h := 1) (Δ := 1)
      (by norm_num) zero_lt_one (by norm_num)).symm)
    (by norm_num) hnlin2 hρ2 (by norm_num) (by norm_num) hx2_add.symm (by norm_num) rfl
    (mNext := (inaccTraj 3).mHat) (sNext := (inaccTraj 3).sHat)
  refine ⟨⟨by simpa [inaccTraj, hx0] using hs0.1, by simpa [inaccTraj, hx0] using hs0.2,
    by simpa [inaccTraj, hx0, errataParams2] using hnlin0,
    by simpa [inaccTraj, hx0] using hρ0⟩,
    ⟨by simpa [inaccTraj, hx1] using hs1.1, by simpa [inaccTraj, hx1] using hs1.2⟩,
    ⟨by simpa [inaccTraj, hx1] using hs2.1, by simpa [inaccTraj, hx1] using hs2.2,
      by simpa [inaccTraj, hx1, errataParams2] using hnlin2,
      by simpa [inaccTraj, hx1] using hρ2⟩, fun m ↦ ?_⟩
  set d : ℝ := (1 / 2 : ℝ) ^ m
  have hd_pos : 0 < d := by positivity
  let mm : ReducedQuadModel 1 :=
    { constVal := quadObj 3 (vec3 0 0 1), gradHat := EuclideanSpace.single 0 d,
      hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
  have hlinm : IsQFullyLinear (quadObj 3) (unitCol 3 1) (vec3 0 0 1) d 1 1 mm :=
    isQFullyLinear_quadObj_unitCol_one_of_le 3 1 (vec3 0 0 1) hd_pos.le
      (by rw [hL3.2.1]; simp [abs_of_pos hd_pos]) (by rw [hL3.2.1]; simp [abs_of_pos hd_pos])
  have hxm_add : vec3 0 0 1 + (unitCol 3 1).toEuclideanLin (EuclideanSpace.single 0 (-d)) =
      vec3 0 (-d) 1 := by
    ext i; fin_cases i <;> simp [unitCol_toEuclideanLin, vec3]
  have hρm : rsdfoRatio (quadObj 3) (unitCol 3 1) (vec3 0 0 1) mm
      (EuclideanSpace.single 0 (-d)) < 0 := by
    have he1 := single_model_eval (1 / 2) d 1 (EuclideanSpace.single 0 (-d))
    have hact : quadObj 3 (vec3 0 0 1) - quadObj 3 (vec3 0 (-d) 1) = -(1 / 2 : ℝ) * d ^ 2 := by
      rw [quadObj_vec3, quadObj_vec3]; ring
    have hden : mm.eval 0 - mm.eval (EuclideanSpace.single 0 (-d)) = (1 / 2 : ℝ) * d ^ 2 := by
      dsimp [mm]; simp only [ReducedQuadModel.eval_zero, hx3]; rw [he1]; simp; ring
    rw [rsdfoRatio_def, hxm_add, hact, hden]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hsm := inacc_step_reject_lin 1 (x := vec3 0 0 1) (Δ := d) (ΔNext := (1 / 2 : ℝ) ^ (m + 1))
    (g := d) (cm := decide (m = 0)) (QNext := unitCol 3 1) hd_pos hd_pos
    (by simpa using (cauchyPoint_fin_one_smul_one_le (g := d) (h := 1) (Δ := d)
      hd_pos zero_lt_one hd_pos (by linarith)).symm)
    (by linarith) hlinm hρm (by dsimp [d]; rw [pow_succ'])
    (mNext := (inaccTraj (m + 4)).mHat) (sNext := (inaccTraj (m + 4)).sHat)
  have hdec : decide (m + 1 = 0) = false := by simp
  exact ⟨by simpa [inaccTraj, hx3, d, hdec] using hsm.1, by simpa [inaccTraj, hx3, d] using hsm.2⟩

/-- **Accepted inaccurate step counterexample (`` lines 349–350,
``)**: when `η₁ ≤ ρ_k < η₂` and `k ∈ Lᶜ`, literal ``
moves `x_{k+1} = x_k + Q_k sHat_k` while setting `checkModel_{k+1} = true` (`Q_{k+1} = Q_k`),
breaking well-alignment invariance (`k + 1 ∈ A ↔ k ∈ A`) and yielding
`#((A ∩ Dᶜ(Δ) ∩ Lᶜ) \ VS) ≥ 2 > #(A ∩ Dᶜ(Δ) ∩ L) + 1 = 1` even along a trajectory that never enters
criticality (hence obeys the repaired line 339 rule). -/
public theorem exists_literal_accepted_inaccurate_step_breaks_alignment :
    ∃ (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)) (traj : ℕ → RSDFOState 3 1) (Δ : ℝ),
      P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧ 0 < Δ ∧
        (∀ y : EuclideanSpace ℝ (Fin 3), f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
        x₀ = 1 • EuclideanSpace.single 0 1 + 1 • EuclideanSpace.single 1 1 +
          1 • EuclideanSpace.single 2 1 ∧
        IsSmoothObjective f x₀ P.Δmax 0 1 ∧
        IsLiteralRSDFOTrajectory P f x₀ traj ∧
        (∀ k : ℕ, IsCriticalityCondition P (traj k).mHat (traj k).Δ
          (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) →
          ((traj (k + 1)).checkModel = true ↔
            ¬ IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) ∧
        0 ∈ alignedSet P f traj 3 ∧ 0 ∈ nonLinearSet P f traj 3 ∧
        P.η₁ ≤ rsdfoRatio f (traj 0).Q (traj 0).x (traj 0).mHat (traj 0).sHat ∧
        rsdfoRatio f (traj 0).Q (traj 0).x (traj 0).mHat (traj 0).sHat < P.η₂ ∧
        ‖(traj 1).x - (traj 0).x‖ = 1 ∧ (traj 1).checkModel = true ∧
        (traj 1).Q = (traj 0).Q ∧ 1 ∉ alignedSet P f traj 3 ∧
        2 ∈ alignedSet P f traj 3 ∧ 2 ∈ nonLinearSet P f traj 3 ∧
        P.η₁ ≤ rsdfoRatio f (traj 2).Q (traj 2).x (traj 2).mHat (traj 2).sHat ∧
        rsdfoRatio f (traj 2).Q (traj 2).x (traj 2).mHat (traj 2).sHat < P.η₂ ∧
        ‖(traj 3).x - (traj 2).x‖ = 1 ∧ (traj 3).checkModel = true ∧
        (traj 3).Q = (traj 2).Q ∧ 3 ∉ alignedSet P f traj 3 ∧
        (alignedSet P f traj 3 ∩ smallDeltaSet traj Δ 3 ∩ linearSet P f traj 3).card + 1 <
          ((alignedSet P f traj 3 ∩ smallDeltaSet traj Δ 3 ∩ nonLinearSet P f traj 3) \
            verySuccSet P f traj 3).card := by
  refine ⟨errataParams2, quadObj 3, vec3 1 1 1, inaccTraj, 5, errataParams2_admissible.1,
    errataParams2_admissible.2.1, errataParams2_admissible.2.2, by norm_num,
    fun y ↦ quadObj_def 3 y, by simp [vec3],
    quadObj_isSmoothObjective 3 (vec3 1 1 1) errataParams2.Δmax, ?_, ?_, ?_⟩
  · rw [isLiteralRSDFOTrajectory_def]
    refine ⟨rfl, by simp [inaccTraj, errataParams2], rfl, fun k ↦ ?_⟩
    rcases k with _ | _ | _ | m
    · exact inaccTraj_steps.1.1
    · exact inaccTraj_steps.2.1.1
    · exact inaccTraj_steps.2.2.1.1
    · exact (inaccTraj_steps.2.2.2 m).1
  · intro k hk
    rcases k with _ | _ | _ | m
    · exact absurd hk inaccTraj_steps.1.2.1
    · exact absurd hk inaccTraj_steps.2.1.2
    · exact absurd hk inaccTraj_steps.2.2.1.2.1
    · exact absurd hk (inaccTraj_steps.2.2.2 m).2
  · have h0A : 0 ∈ alignedSet errataParams2 (quadObj 3) inaccTraj 3 := by
      rw [mem_alignedSet_iff]; refine ⟨by norm_num, ?_⟩
      rw [show (inaccTraj 0).Q = unitCol 3 0 from rfl, show (inaccTraj 0).x = vec3 1 1 1 from rfl,
        isWellAligned_quadObj_unitCol_iff, norm_vec3, (vec3_ofLp 1 1 1).1]
      have hsq : Real.sqrt (1 ^ 2 + 1 ^ 2 + 1 ^ 2) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      change (1 / 2 : ℝ) * Real.sqrt (1 ^ 2 + 1 ^ 2 + 1 ^ 2) ≤ |1|
      rw [abs_one]; exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (by norm_num)
    have h1A : 1 ∉ alignedSet errataParams2 (quadObj 3) inaccTraj 3 := by
      rw [mem_alignedSet_iff]; rintro ⟨_, h⟩
      rw [show (inaccTraj 1).Q = unitCol 3 0 from rfl, show (inaccTraj 1).x = vec3 0 1 1 from rfl,
        isWellAligned_quadObj_unitCol_iff, norm_vec3, (vec3_ofLp 0 1 1).1] at h
      have hpos : 0 < Real.sqrt (0 ^ 2 + 1 ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
      change (1 / 2 : ℝ) * Real.sqrt (0 ^ 2 + 1 ^ 2 + 1 ^ 2) ≤ |0| at h
      rw [abs_zero] at h
      exact (not_le.mpr (mul_pos (by norm_num) hpos)) h
    have h2A : 2 ∈ alignedSet errataParams2 (quadObj 3) inaccTraj 3 := by
      rw [mem_alignedSet_iff]; refine ⟨by norm_num, ?_⟩
      rw [show (inaccTraj 2).Q = unitCol 3 1 from rfl, show (inaccTraj 2).x = vec3 0 1 1 from rfl,
        isWellAligned_quadObj_unitCol_iff, norm_vec3, (vec3_ofLp 0 1 1).2.1]
      have hsq : Real.sqrt (0 ^ 2 + 1 ^ 2 + 1 ^ 2) ≤ 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      change (1 / 2 : ℝ) * Real.sqrt (0 ^ 2 + 1 ^ 2 + 1 ^ 2) ≤ |1|
      rw [abs_one]; exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (by norm_num)
    have h3A : 3 ∉ alignedSet errataParams2 (quadObj 3) inaccTraj 3 := by
      rw [mem_alignedSet_iff]; rintro ⟨_, h⟩
      rw [show (inaccTraj 3).Q = unitCol 3 1 from rfl, show (inaccTraj 3).x = vec3 0 0 1 from rfl,
        isWellAligned_quadObj_unitCol_iff, norm_vec3, (vec3_ofLp 0 0 1).2.1] at h
      norm_num [errataParams2] at h
    have h0L : 0 ∈ nonLinearSet errataParams2 (quadObj 3) inaccTraj 3 :=
      (mem_nonLinearSet_iff _ _ _ _ _).mpr ⟨by norm_num, inaccTraj_steps.1.2.2.1⟩
    have h2L : 2 ∈ nonLinearSet errataParams2 (quadObj 3) inaccTraj 3 :=
      (mem_nonLinearSet_iff _ _ _ _ _).mpr ⟨by norm_num, inaccTraj_steps.2.2.1.2.2.1⟩
    have hdx0 : ‖(inaccTraj 1).x - (inaccTraj 0).x‖ = 1 := by
      have hsub : (inaccTraj 1).x - (inaccTraj 0).x = -EuclideanSpace.single 0 (1 : ℝ) := by
        ext i; simp [inaccTraj, vec3]
      rw [hsub, norm_neg, PiLp.norm_single, norm_one]
    have hdx2 : ‖(inaccTraj 3).x - (inaccTraj 2).x‖ = 1 := by
      have hsub : (inaccTraj 3).x - (inaccTraj 2).x = -EuclideanSpace.single 1 (1 : ℝ) := by
        ext i; simp [inaccTraj, vec3]
      rw [hsub, norm_neg, PiLp.norm_single, norm_one]
    have hlin_empty :
        alignedSet errataParams2 (quadObj 3) inaccTraj 3 ∩ smallDeltaSet inaccTraj 5 3 ∩
          linearSet errataParams2 (quadObj 3) inaccTraj 3 = ∅ := by
      ext k
      simp only [Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff, mem_linearSet_iff,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨hk, ha⟩, _⟩, ⟨_, hl⟩⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact inaccTraj_steps.1.2.2.1 hl
      · exact h1A ((mem_alignedSet_iff _ _ _ _ _).mpr ⟨by norm_num, ha⟩)
      · exact inaccTraj_steps.2.2.1.2.2.1 hl
      · exact h3A ((mem_alignedSet_iff _ _ _ _ _).mpr ⟨by norm_num, ha⟩)
    have hsub2 : ({0, 2} : Finset ℕ) ⊆
        (alignedSet errataParams2 (quadObj 3) inaccTraj 3 ∩ smallDeltaSet inaccTraj 5 3 ∩
          nonLinearSet errataParams2 (quadObj 3) inaccTraj 3) \
          verySuccSet errataParams2 (quadObj 3) inaccTraj 3 := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter, mem_smallDeltaSet_iff,
        mem_verySuccSet_iff]
      rcases hk with rfl | rfl
      · refine ⟨⟨⟨h0A, by norm_num, by simp [inaccTraj]; norm_num⟩, h0L⟩, fun hvs ↦ ?_⟩
        rw [inaccTraj_steps.1.2.2.2] at hvs; norm_num [errataParams2] at hvs
      · refine ⟨⟨⟨h2A, by norm_num, by simp [inaccTraj]⟩, h2L⟩, fun hvs ↦ ?_⟩
        rw [inaccTraj_steps.2.2.1.2.2.2] at hvs; norm_num [errataParams2] at hvs
    have hcard_ge := Finset.card_le_card hsub2
    have hcard02 : ({0, 2} : Finset ℕ).card = 2 := by norm_num
    refine ⟨h0A, h0L, by rw [inaccTraj_steps.1.2.2.2]; norm_num [errataParams2],
      by rw [inaccTraj_steps.1.2.2.2]; norm_num [errataParams2], hdx0, rfl, rfl, h1A,
      h2A, h2L, by rw [inaccTraj_steps.2.2.1.2.2.2]; norm_num [errataParams2],
      by rw [inaccTraj_steps.2.2.1.2.2.2]; norm_num [errataParams2], hdx2, rfl, rfl, h3A, ?_⟩
    rw [hlin_empty, Finset.card_empty]; omega

end Erratum2AcceptedInaccurateStep

end Papers.arxiv_2102_12016
