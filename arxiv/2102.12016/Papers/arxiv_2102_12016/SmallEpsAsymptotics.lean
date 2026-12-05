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

public import Papers.arxiv_2102_12016.ComplexityConstants

/-!
# Small-`ε` Asymptotics of the RSDFO Complexity Bound `ψ(ε)`

Formalization of the small-`ε` expansion, two-sided `Θ(ε⁻²)` bounds, divergence as `ε → 0⁺`,
and exact formula discrepancy witness supporting `` in Cartis and
Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
(`arXiv:2102.12016`).

## Main declarations

- `epsG_eq_mul_of_le`, `deltaStar_eq_mul_of_le`, `deltaMin_eq_mul_of_le`
- `exists_psiConst_eq_quadratic_add_log`, `psiConst_le_quadratic`,
  `psiConst_le_quadratic_of_lt`, `exists_psiConst_theta`, `tendsto_psiConst_atTop`
- `not_exists_psiConst_eq_quadratic`: exact discrepancy witness showing `ψ(ε)` cannot equal
  `α₁ / ε² + α₂` without the `log(1 / ε)` term on any `(0, ε₀]`.

## Source correspondence

`dfbgn.tex` (``, lines 835–853).

## Formalization Notes

In the proof of `` (`dfbgn.tex` lines 845–849), because
`C₂(γ̄_inc Δ_min(ε))` grows as `Θ(log(ε⁻¹))` when `ε → 0⁺`, the literal equality
`\psi(\epsilon) = \alpha_1 \epsilon^{-2} + \alpha_2` does not hold
(`not_exists_psiConst_eq_quadratic`). Instead, for small `ε > 0`,
`ψ(ε) = α₁ ε⁻² + α_log log(ε⁻¹) + α₂` (`exists_psiConst_eq_quadratic_add_log`), which still
implies the quadratic upper bound (`psiConst_le_quadratic`) and two-sided `Θ(ε⁻²)` growth
(`exists_psiConst_theta`).
-/

open scoped Topology
open Filter

namespace Papers.arxiv_2102_12016

/-! ### Small-`ε` Behavior of `ψ(ε)` -/

section SmallEpsAsymptotics
@[expose] public section

/-- For `ε` small enough, `ε_g(ε) = (α_Q / (κ_eg μ + 1)) ε`. -/
theorem epsG_eq_mul_of_le {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε : ε ≤ P.εC * (P.κeg * P.μ + 1) / P.αQ) :
    epsG P ε = (P.αQ / (P.κeg * P.μ + 1)) * ε := by
  rw [epsG_def]
  have hden : 0 < P.κeg * P.μ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one
  have hle : P.αQ * ε / (P.κeg * P.μ + 1) ≤ P.εC := by
    rw [div_le_iff₀ hden]
    calc P.αQ * ε ≤ P.αQ * (P.εC * (P.κeg * P.μ + 1) / P.αQ) :=
          mul_le_mul_of_nonneg_left hε hP.αQ_pos.le
      _ = P.εC * (P.κeg * P.μ + 1) := by field_simp [hP.αQ_pos.ne']
  rw [min_eq_right hle]; ring

/-- For `0 ≤ ε` small enough, `Δ*(ε) = (c₀ α_Q / (κ_eg μ + 1)) ε`. -/
theorem deltaStar_eq_mul_of_le {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ P.εC * (P.κeg * P.μ + 1) / P.αQ) :
    deltaStar P ε = (c0Const P * P.αQ / (P.κeg * P.μ + 1)) * ε := by
  rw [deltaStar_def, epsG_eq_mul_of_le hP hε]
  have hden1 : 0 < P.κeg * P.μ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one
  have hden2 : 0 < P.κeg + P.μ⁻¹ :=
    add_pos_of_nonneg_of_pos hP.κeg_nonneg (inv_pos.mpr hP.μ_pos)
  have hle : c0Const P * (P.αQ / (P.κeg * P.μ + 1) * ε) ≤ P.αQ * ε / (P.κeg + P.μ⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_right (c0Const_le_μ P)
      (div_nonneg hP.αQ_pos.le hden1.le)
    have heq : P.μ * (P.αQ / (P.κeg * P.μ + 1)) = P.αQ / (P.κeg + P.μ⁻¹) := by
      field_simp [hP.μ_pos.ne', hden1.ne', hden2.ne']
    calc c0Const P * (P.αQ / (P.κeg * P.μ + 1) * ε)
        = (c0Const P * (P.αQ / (P.κeg * P.μ + 1))) * ε := by ring
      _ ≤ (P.αQ / (P.κeg + P.μ⁻¹)) * ε := mul_le_mul_of_nonneg_right (hmul.trans_eq heq) hε0
      _ = P.αQ * ε / (P.κeg + P.μ⁻¹) := by ring
  rw [min_eq_left hle]; ring

/-- For `0 ≤ ε` small enough, `Δ_min(ε)` is a positive constant multiple of `ε`. -/
theorem deltaMin_eq_mul_of_le {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ P.εC * (P.κeg * P.μ + 1) / P.αQ)
    (hε2 : ε ≤ P.γincBar⁻¹ * P.Δ₀ /
      (min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * (c0Const P * P.αQ / (P.κeg * P.μ + 1)))) :
    deltaMin P ε =
      (min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * (c0Const P * P.αQ / (P.κeg * P.μ + 1))) * ε := by
  rw [deltaMin_def, deltaStar_eq_mul_of_le hP hε0 hε1]
  set k := min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * (c0Const P * P.αQ / (P.κeg * P.μ + 1))
  have hden : 0 < P.κeg * P.μ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one
  have hk_pos : 0 < k := mul_pos
    (mul_pos (lt_min hP.γC_pos (lt_min hP.γF_pos hP.γdec_pos)) (inv_pos.mpr hP.γincBar_pos))
    (div_pos (mul_pos (c0Const_pos hP) hP.αQ_pos) hden)
  have hle : k * ε ≤ P.γincBar⁻¹ * P.Δ₀ :=
    (mul_le_mul_of_nonneg_left hε2 hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
  rw [show min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ *
      (c0Const P * P.αQ / (P.κeg * P.μ + 1) * ε) = k * ε by ring, min_eq_right hle]

private lemma min_inv_κH_mul_epsG_eq {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε : 0 ≤ ε) :
    min (epsG P ε / P.κH) (deltaMin P ε) = deltaMin P ε ∧
      min (epsG P ε / P.κH) (P.γinc⁻¹ * P.γmin * deltaMin P ε) =
        P.γinc⁻¹ * P.γmin * deltaMin P ε := by
  have h1 : deltaMin P ε ≤ epsG P ε / P.κH := by
    calc deltaMin P ε ≤ deltaStar P ε := deltaMin_le_deltaStar hP hε
      _ ≤ c0Const P * epsG P ε := deltaStar_le_c0_mul_epsG P ε
      _ ≤ (1 / P.κH) * epsG P ε :=
          mul_le_mul_of_nonneg_right (c0Const_le_inv_κH P) (epsG_nonneg hP hε)
      _ = epsG P ε / P.κH := by ring
  have h2 : P.γinc⁻¹ * P.γmin * deltaMin P ε ≤ deltaMin P ε := by
    have hfac : P.γinc⁻¹ * P.γmin ≤ 1 := by
      calc P.γinc⁻¹ * P.γmin ≤ 1 * 1 :=
          mul_le_mul ((inv_le_one₀ hP.γinc_pos).mpr hP.one_lt_γinc.le) hP.γmin_lt_one.le
            hP.γmin_pos.le zero_le_one
        _ = 1 := one_mul 1
    simpa using mul_le_mul_of_nonneg_right hfac (deltaMin_nonneg hP hε)
  exact ⟨min_eq_right h1, min_eq_right (h2.trans h1)⟩

private lemma psiConst_small_eps_formula {P : RSDFOParams} (hP : P.IsAdmissible) (f₀ flow : ℝ) :
    ∃ ε₀ > 0, ∃ a_sq a_log a_c a_main : ℝ,
      0 < a_log ∧
      (C3Const P < 1 / 2 → flow ≤ f₀ → 0 ≤ a_sq) ∧
      (C3Const P < 1 / 2 → flow < f₀ → 0 < a_sq ∧ 0 < a_main) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        psiConst P f₀ flow ε = a_sq / ε ^ 2 + a_log * Real.log (1 / ε) + a_c) ∧
      (C3Const P < 1 / 2 → flow ≤ f₀ →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a_main / ε ^ 2 ≤ psiConst P f₀ flow ε) := by
  have hden : 0 < P.κeg * P.μ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one
  set k_g := P.αQ / (P.κeg * P.μ + 1)
  set k_m := min P.γC (min P.γF P.γdec) * P.γincBar⁻¹ * (c0Const P * P.αQ / (P.κeg * P.μ + 1))
  have hk_g_pos : 0 < k_g := div_pos hP.αQ_pos hden
  have hk_m_pos : 0 < k_m := mul_pos
    (mul_pos (lt_min hP.γC_pos (lt_min hP.γF_pos hP.γdec_pos)) (inv_pos.mpr hP.γincBar_pos))
    (div_pos (mul_pos (c0Const_pos hP) hP.αQ_pos) hden)
  set ε₁ := P.εC * (P.κeg * P.μ + 1) / P.αQ
  set ε₂ := P.γincBar⁻¹ * P.Δ₀ / k_m
  set ε₀ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos (mul_pos hP.εC_pos hden) hP.αQ_pos)
    (div_pos (mul_pos (inv_pos.mpr hP.γincBar_pos) hP.Δ₀_pos) hk_m_pos)
  set d₁ := P.η₁ * P.c₁ * k_g * k_m
  set d₂ := P.η₁ * P.c₁ * k_g * (P.γinc⁻¹ * P.γmin * k_m)
  have hd₁_pos : 0 < d₁ := mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) hk_g_pos) hk_m_pos
  have hd₂_pos : 0 < d₂ := mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) hk_g_pos)
    (mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hk_m_pos)
  set a_main := (1 / (1 + C4Const P)) * ((C1Const P + 2) * ((f₀ - flow) / d₁))
  set a_sq := (1 / (1 + C4Const P)) *
    ((C1Const P + 2) * ((f₀ - flow) / d₁) + 4 * ((f₀ - flow) / d₂) / (1 - 2 * C3Const P))
  set a_log := (1 / (1 + C4Const P)) * (1 / Real.log (1 / P.γmax))
  set a_c := (1 / (1 + C4Const P)) *
    (Real.log (P.Δ₀ / (P.γincBar * k_m)) / Real.log (1 / P.γmax) + 2 / (1 - 2 * C3Const P) + 1)
  have h1C4 : 0 < 1 + C4Const P := by linarith [C4Const_pos hP]
  have ha_log_pos : 0 < a_log := mul_pos (one_div_pos.mpr h1C4)
    (one_div_pos.mpr (Real.log_pos ((one_lt_div hP.γmax_pos).mpr hP.γmax_lt_one)))
  have hφ_eq : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      phiConst P f₀ flow (deltaMin P ε) ε = ((f₀ - flow) / d₁) / ε ^ 2 ∧
      phiConst P f₀ flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε = ((f₀ - flow) / d₂) / ε ^ 2 ∧
      C2Const P (P.γincBar * deltaMin P ε) = Real.log (1 / ε) / Real.log (1 / P.γmax) +
        Real.log (P.Δ₀ / (P.γincBar * k_m)) / Real.log (1 / P.γmax) := by
    intro ε hε_pos hε_le
    have hε_le₁ := le_trans hε_le (min_le_left _ _)
    have hε_le₂ := le_trans hε_le (min_le_right _ _)
    have hepsG := epsG_eq_mul_of_le hP hε_le₁
    have hdm := deltaMin_eq_mul_of_le hP hε_pos.le hε_le₁ hε_le₂
    have hmin := min_inv_κH_mul_epsG_eq hP hε_pos.le
    refine ⟨?_, ?_, ?_⟩
    · rw [phiConst_def, hmin.1, hepsG, hdm]; dsimp [d₁, k_g, k_m]; field_simp [hε_pos.ne']
    · rw [phiConst_def, hmin.2, hepsG, hdm]; dsimp [d₂, k_g, k_m]; field_simp [hε_pos.ne']
    · rw [C2Const_def, hdm]
      have hdiv : P.Δ₀ / (P.γincBar * (k_m * ε)) = (P.Δ₀ / (P.γincBar * k_m)) * (1 / ε) := by
        field_simp [hP.γincBar_pos.ne', hk_m_pos.ne', hε_pos.ne']
      rw [hdiv, Real.log_mul (div_pos hP.Δ₀_pos (mul_pos hP.γincBar_pos hk_m_pos)).ne'
        (one_div_pos.mpr hε_pos).ne', add_div, add_comm]
  refine ⟨ε₀, hε₀_pos, a_sq, a_log, a_c, a_main, ha_log_pos, ?_, ?_, ?_, ?_⟩
  · intro hC3 hf₀
    have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
    exact mul_nonneg (one_div_pos.mpr h1C4).le
      (add_nonneg (mul_nonneg (by linarith [C1Const_pos hP])
          (div_nonneg (sub_nonneg.mpr hf₀) hd₁_pos.le))
        (div_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hf₀) hd₂_pos.le))
          h1C3.le))
  · intro hC3 hf₀
    have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
    have hc1 : 0 < C1Const P + 2 := by linarith [C1Const_pos hP]
    refine ⟨mul_pos (one_div_pos.mpr h1C4) (add_pos
        (mul_pos hc1 (div_pos (sub_pos.mpr hf₀) hd₁_pos))
        (div_pos (mul_pos (by norm_num) (div_pos (sub_pos.mpr hf₀) hd₂_pos)) h1C3)),
      mul_pos (one_div_pos.mpr h1C4) (mul_pos hc1 (div_pos (sub_pos.mpr hf₀) hd₁_pos))⟩
  · intro ε hε_pos hε_le
    rcases hφ_eq ε hε_pos hε_le with ⟨hφ1, hφ2, hC2⟩
    rw [psiConst_def, hφ1, hφ2, hC2]
    dsimp [a_sq, a_log, a_c]; ring
  · intro hC3 hf₀ ε hε_pos hε_le
    rcases hφ_eq ε hε_pos hε_le with ⟨hφ1, _, _⟩
    have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
    have hdm := deltaMin_pos hP hε_pos
    have hdm' : 0 < P.γinc⁻¹ * P.γmin * deltaMin P ε :=
      mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hdm
    have ht2 : 0 ≤ 4 * phiConst P f₀ flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε /
        (1 - 2 * C3Const P) :=
      div_nonneg (mul_nonneg (by norm_num) (phiConst_nonneg hP hf₀ hdm' hε_pos)) h1C3.le
    have hdm_ub : P.γincBar * deltaMin P ε ≤ P.Δ₀ :=
      (mul_le_mul_of_nonneg_left (deltaMin_le_inv_γincBar_mul_Δ₀ P ε)
        hP.γincBar_pos.le).trans_eq (by field_simp [hP.γincBar_pos.ne'])
    have ht3 := C2Const_nonneg hP (mul_pos hP.γincBar_pos hdm) hdm_ub
    have ht4 : 0 ≤ 2 / (1 - 2 * C3Const P) := div_nonneg two_pos.le h1C3.le
    rw [psiConst_def, hφ1]
    calc a_main / ε ^ 2 = (1 / (1 + C4Const P)) *
          ((C1Const P + 2) * (((f₀ - flow) / d₁) / ε ^ 2)) := by dsimp [a_main]; ring
      _ ≤ _ := by gcongr; linarith

/-- Exact small-`ε` expansion of `ψ(ε)`: for `0 < ε ≤ ε₀`,
`ψ(ε) = α₁ / ε² + α_log log(1 / ε) + α₂` with `0 < α₁` (when `flow < f₀`) and `0 < α_log`. -/
theorem exists_psiConst_eq_quadratic_add_log {P : RSDFOParams} (hP : P.IsAdmissible)
    (hC3 : C3Const P < 1 / 2) {f₀ flow : ℝ} (hf₀ : flow < f₀) :
    ∃ ε₀ > 0, ∃ α₁ > 0, ∃ αlog > 0, ∃ α₂ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      psiConst P f₀ flow ε = α₁ / ε ^ 2 + αlog * Real.log (1 / ε) + α₂ := by
  rcases psiConst_small_eps_formula hP f₀ flow with
    ⟨ε₀, hε₀, a_sq, a_log, a_c, _, ha_log, _, ha_pos, hfor, _⟩
  exact ⟨ε₀, hε₀, a_sq, (ha_pos hC3 hf₀).1, a_log, ha_log, a_c, hfor⟩

private lemma psiConst_le_quadratic_aux {P : RSDFOParams} (hP : P.IsAdmissible)
    (f₀ flow : ℝ) : ∃ ε₀ > 0, ∃ a_sq a_log α₂ : ℝ, 0 < a_log ∧ 0 < α₂ ∧
      (C3Const P < 1 / 2 → flow ≤ f₀ → 0 ≤ a_sq) ∧
      (C3Const P < 1 / 2 → flow < f₀ → 0 < a_sq) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → psiConst P f₀ flow ε ≤ (a_sq + a_log) / ε ^ 2 + α₂ := by
  rcases psiConst_small_eps_formula hP f₀ flow with
    ⟨ε₁, hε₁, a_sq, a_log, a_c, _, ha_log, ha_nonneg, ha_pos, hfor, _⟩
  refine ⟨min ε₁ 1, lt_min hε₁ zero_lt_one, a_sq, a_log, max a_c 1, ha_log,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ha_nonneg, fun hC3 hf ↦ (ha_pos hC3 hf).1, ?_⟩
  intro ε hε_pos hε_le
  have hε_le_one : ε ≤ 1 := le_trans hε_le (min_le_right _ _)
  rw [hfor ε hε_pos (le_trans hε_le (min_le_left _ _))]
  have hlog_le : Real.log (1 / ε) ≤ 1 / ε ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε_pos)
    have h2 : 1 / ε ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε_pos (sq_pos_of_pos hε_pos), one_mul, one_mul]; nlinarith
    linarith
  calc a_sq / ε ^ 2 + a_log * Real.log (1 / ε) + a_c
      ≤ a_sq / ε ^ 2 + a_log * (1 / ε ^ 2) + max a_c 1 := by
        gcongr; exact le_max_left _ _
    _ = (a_sq + a_log) / ε ^ 2 + max a_c 1 := by ring

/-- Quadratic upper bound on `ψ(ε)` for small `ε` when `flow ≤ f₀`: there exist `ε₀ > 0`,
`0 ≤ α₁`, and `0 < α₂` such that `ψ(ε) ≤ α₁ / ε² + α₂` for all `0 < ε ≤ ε₀`. -/
theorem psiConst_le_quadratic {P : RSDFOParams} (hP : P.IsAdmissible)
    (hC3 : C3Const P < 1 / 2) {f₀ flow : ℝ} (hf₀ : flow ≤ f₀) :
    ∃ ε₀ > 0, ∃ α₁ ≥ 0, ∃ α₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      psiConst P f₀ flow ε ≤ α₁ / ε ^ 2 + α₂ := by
  rcases psiConst_le_quadratic_aux hP f₀ flow with
    ⟨ε₀, hε₀, a_sq, a_log, α₂, ha_log, hα₂, ha_nonneg, _, hle⟩
  exact ⟨ε₀, hε₀, a_sq + a_log, add_nonneg (ha_nonneg hC3 hf₀) ha_log.le, α₂, hα₂, hle⟩

/-- Strict positive-coefficient quadratic upper bound on `ψ(ε)` for small `ε` when `flow < f₀`.
-/
theorem psiConst_le_quadratic_of_lt {P : RSDFOParams} (hP : P.IsAdmissible)
    (hC3 : C3Const P < 1 / 2) {f₀ flow : ℝ} (hf₀ : flow < f₀) :
    ∃ ε₀ > 0, ∃ α₁ > 0, ∃ α₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      psiConst P f₀ flow ε ≤ α₁ / ε ^ 2 + α₂ := by
  rcases psiConst_le_quadratic_aux hP f₀ flow with
    ⟨ε₀, hε₀, a_sq, a_log, α₂, ha_log, hα₂, _, ha_pos, hle⟩
  exact ⟨ε₀, hε₀, a_sq + a_log, add_pos (ha_pos hC3 hf₀) ha_log, α₂, hα₂, hle⟩

/-- Two-sided `Θ(ε⁻²)` asymptotic of `ψ(ε)` for small `ε` when `flow < f₀`. -/
theorem exists_psiConst_theta {P : RSDFOParams} (hP : P.IsAdmissible)
    (hC3 : C3Const P < 1 / 2) {f₀ flow : ℝ} (hf₀ : flow < f₀) :
    ∃ ε₀ > 0, ∃ α₁ > 0, ∃ α₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      α₁ / ε ^ 2 ≤ psiConst P f₀ flow ε ∧ psiConst P f₀ flow ε ≤ α₂ / ε ^ 2 := by
  rcases psiConst_small_eps_formula hP f₀ flow with
    ⟨ε₁, hε₁, _, _, _, a_main, _, _, ha_pos, _, hlower⟩
  rcases psiConst_le_quadratic_of_lt hP hC3 hf₀ with ⟨ε₂, hε₂, β₁, hβ₁, β₂, hβ₂, hupper⟩
  refine ⟨min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) zero_lt_one,
    a_main, (ha_pos hC3 hf₀).2, β₁ + β₂, add_pos hβ₁ hβ₂, fun ε hε_pos hε_le ↦ ?_⟩
  have hε_le₁ := le_trans hε_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le₂ := le_trans hε_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_one := le_trans hε_le (min_le_right _ _)
  refine ⟨hlower hC3 hf₀.le ε hε_pos hε_le₁, ?_⟩
  have h_one_le : 1 ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε_pos)).mpr (by nlinarith)
  calc psiConst P f₀ flow ε ≤ β₁ / ε ^ 2 + β₂ := hupper ε hε_pos hε_le₂
    _ ≤ β₁ / ε ^ 2 + β₂ * (1 / ε ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left h_one_le hβ₂.le]
    _ = (β₁ + β₂) / ε ^ 2 := by ring

/-- `ψ(ε) → ∞` as `ε → 0⁺` whenever `flow ≤ f₀` and `C₃ < 1 / 2`. -/
theorem tendsto_psiConst_atTop {P : RSDFOParams} (hP : P.IsAdmissible)
    (hC3 : C3Const P < 1 / 2) {f₀ flow : ℝ} (hf₀ : flow ≤ f₀) :
    Tendsto (fun ε ↦ psiConst P f₀ flow ε) (𝓝[>] 0) atTop := by
  rcases psiConst_small_eps_formula hP f₀ flow with
    ⟨ε₀, hε₀, a_sq, a_log, a_c, _, ha_log, ha_nonneg, _, hfor, _⟩
  have ha_sq := ha_nonneg hC3 hf₀
  have ht_log : Tendsto (fun ε : ℝ ↦ a_log * Real.log (1 / ε) + a_c) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact (Tendsto.const_mul_atTop ha_log (Real.tendsto_log_atTop.comp h1)).atTop_add
      tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' _ ?_ ht_log
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [hfor ε hε.1 hε.2]
  linarith [div_nonneg ha_sq (sq_nonneg ε)]

/-- Discrepancy witness for `` (`dfbgn.tex` line
845): because `C₂(γ̄_inc Δ_min(ε))` contributes a strictly positive `log(1 / ε)` term for small
`ε > 0`, `ψ(ε)` cannot literally equal `α₁ / ε² + α₂` on any interval `(0, ε₀]`. -/
theorem not_exists_psiConst_eq_quadratic {P : RSDFOParams} (hP : P.IsAdmissible) (f₀ flow : ℝ) :
    ¬ ∃ ε₀ > 0, ∃ α₁ α₂ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      psiConst P f₀ flow ε = α₁ / ε ^ 2 + α₂ := by
  rintro ⟨ε₀, hε₀, α₁, α₂, heq⟩
  rcases psiConst_small_eps_formula hP f₀ flow with
    ⟨ε₁, hε₁, a_sq, a_log, a_c, _, ha_log, _, _, hfor, _⟩
  set δ := min ε₀ ε₁
  have hδ : 0 < δ := lt_min hε₀ hε₁
  have hrel : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (a_sq - α₁) / ε ^ 2 + a_log * Real.log (1 / ε) + (a_c - α₂) = 0 := by
    intro ε hε_pos hε_le
    have h1 := heq ε hε_pos (le_trans hε_le (min_le_left _ _))
    have h2 := hfor ε hε_pos (le_trans hε_le (min_le_right _ _))
    rw [sub_div]; linarith
  have e1 := hrel δ hδ le_rfl
  have e2 := hrel (δ / 2) (by positivity) (by linarith)
  have e4 := hrel (δ / 4) (by positivity) (by linarith)
  have hlog2 : Real.log (1 / (δ / 2)) = Real.log (1 / δ) + Real.log 2 := by
    rw [show 1 / (δ / 2) = (1 / δ) * 2 by field_simp [hδ.ne'],
      Real.log_mul (one_div_pos.mpr hδ).ne' two_pos.ne']
  have hlog4 : Real.log (1 / (δ / 4)) = Real.log (1 / δ) + 2 * Real.log 2 := by
    rw [show 1 / (δ / 4) = (1 / δ) * 2 ^ 2 by field_simp [hδ.ne']; ring,
      Real.log_mul (one_div_pos.mpr hδ).ne' (by norm_num), Real.log_pow]
    norm_num
  have hsq2 : (a_sq - α₁) / (δ / 2) ^ 2 = 4 * ((a_sq - α₁) / δ ^ 2) := by
    field_simp [hδ.ne']; ring
  have hsq4 : (a_sq - α₁) / (δ / 4) ^ 2 = 16 * ((a_sq - α₁) / δ ^ 2) := by
    field_simp [hδ.ne']; ring
  rw [hlog2, hsq2] at e2
  rw [hlog4, hsq4] at e4
  have hmul : a_log * Real.log 2 = 0 := by linarith
  have hpos : 0 < a_log * Real.log 2 := mul_pos ha_log (Real.log_pos one_lt_two)
  linarith

end
end SmallEpsAsymptotics

end Papers.arxiv_2102_12016
