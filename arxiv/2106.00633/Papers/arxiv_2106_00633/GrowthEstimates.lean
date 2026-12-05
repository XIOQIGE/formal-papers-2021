module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.Nondegeneracy

/-!
# Quadratic Dual-Pairing Growth and Lipschitz Continuity of `calK`

Formalizes the quadratic growth and Lipschitz estimates in Section 5.2 of Trautmann–Walter:

- Lipschitz continuity of the dual curve `\bar{p}` on `[0, T]` when `K^* ∈ L(Y; L^∞)`
  (eq. (5.9)) in `dualCurve_sub_norm_le_of_adjointLInfty`.
- Quadratic growth of the linear pairing `β - ⟪pBar t, v⟫` around optimal atoms `(tBar i, vBar i)`
  (Lemma 12) in `quadGrowth_dualPairing`.
- Quantitative Lipschitz estimate for `\mathcal{K}(\mathbf{v}_1\delta_{t_1} -
  \mathbf{v}_2\delta_{t_2}, 0)` (Lemma 13) in `calK_bvDirac_sub_bvDirac_norm_le`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 5.2, lines 933–993):

- Eq. (5.9) — `dualCurve_sub_norm_le_of_adjointLInfty`.
- Lemma 12 — `quadGrowth_dualPairing`.
- Lemma 13 — `calK_bvDirac_sub_bvDirac_norm_le`.

Notation note: line 945 omits the square on `|t - \bar{t}_i|` in the proof (used squared in the
statement and line 958), and line 983 omits the `1/T` factor before integrating over `(0, T)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

section GrowthAndLipschitz

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma ae_norm_le_of_lpTop {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (g : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖(g : α → E) x‖ ≤ ‖g‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (g : α → E)) (μ := μ)] with x hx
  rw [← toReal_eNorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (hx.trans eLpNormEssSup_le_eLpNorm_top)

private lemma integrableOn_lp2_Ioo'
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioo 0 T) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp φ).integrable one_le_two

private lemma integrableOn_lp2_Ioc'
    (φ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ≤ T) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 t) volume :=
  ((integrableOn_lp2_Ioo' φ).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht)

/-- Lipschitz regularity of `dualCurve hT K F u` on `[0, T]` when `HasAdjointLInfty T K K_adj_inf`.
-/
theorem dualCurve_sub_norm_le_of_adjointLInfty {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    (F : Y → ℝ) {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (hK_inf : HasAdjointLInfty T K K_adj_inf)
    (u : BVSpace T d) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖dualCurve hT K F u t₁ - dualCurve hT K F u t₂‖ ≤
      |t₁ - t₂| * ‖K_adj_inf (gradF F (obsOp hT K u))‖ := by
  let g₂ := K.adjoint (gradF F (obsOp hT K u))
  let gInf := K_adj_inf (gradF F (obsOp hT K u))
  have h_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖(g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤ ‖gInf‖ := by
    filter_upwards
      [(hasAdjointLInfty_iff T K K_adj_inf).mp hK_inf (gradF F (obsOp hT K u)),
        ae_norm_le_of_lpTop gInf] with s hs_eq hs_bd
    rwa [← hs_eq]
  have h_aux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      ‖dualCurve hT K F u b - dualCurve hT K F u a‖ ≤ (b - a) * ‖gInf‖ := by
    intro a b ha hab hbT
    rw [dualCurve_def, dualCurve_def]
    have ha_int : IntegrableOn (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 a) volume :=
      integrableOn_lp2_Ioc' g₂ (hab.trans hbT)
    have hb_int : IntegrableOn (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) (Ioc 0 b) volume :=
      integrableOn_lp2_Ioc' g₂ hbT
    have hsplit := MeasureTheory.setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a))
      measurableSet_Ioc ha_int (hb_int.mono_set (Ioc_subset_Ioc_left ha))
    rw [Ioc_union_Ioc_eq_Ioc ha hab] at hsplit
    have h_diff_eq : (∫ s in Ioc 0 b, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s) -
        ∫ s in Ioc 0 a, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s =
        ∫ s in Ioc a b, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s := by
      rw [hsplit]; abel
    rw [h_diff_eq]
    have h_mono : volume.restrict (Ioc a b) ≤ volume.restrict (Ioo 0 T) := by
      calc volume.restrict (Ioc a b) = volume.restrict (Ioo a b) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        _ ≤ volume.restrict (Ioo 0 T) := Measure.restrict_mono (Ioo_subset_Ioo ha hbT) le_rfl
    have h_ae_sub : ∀ᵐ s ∂volume.restrict (Ioc a b),
        ‖(g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ ≤ ‖gInf‖ := h_ae.filter_mono (ae_mono h_mono)
    have h_int_sub : IntegrableOn (fun s ↦ ‖(g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s‖)
        (Ioc a b) volume :=
      (hb_int.mono_set (Ioc_subset_Ioc_left ha)).norm
    have h_const_int : IntegrableOn (fun _s : ℝ ↦ ‖gInf‖) (Ioc a b) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc ‖∫ s in Ioc a b, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s‖
        ≤ ∫ s in Ioc a b, ‖(g₂ : ℝ → EuclideanSpace ℝ (Fin d)) s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioc a b, ‖gInf‖ := integral_mono_ae h_int_sub h_const_int h_ae_sub
      _ = (b - a) * ‖gInf‖ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h12), neg_sub]
    exact h_aux ht₁.1 h12 ht₂.2
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact h_aux ht₂.1 h21 ht₁.2

/-- Quadratic growth of the linear dual pairing `β - ⟪pBar t, v⟫` around each optimal atom
`(tBar i, vBar i)`. -/
theorem quadGrowth_dualPairing {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {uBar : BVSpace T d}
    {N : ℕ} {tBar : Fin N → Ioo (0 : ℝ) T} {σ R θ₀ : ℝ}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (h1 : NondegenerateSourceAssump1 hT K F β uBar tBar)
    (hIsol : IsIsolatedMaximizers hT K F β uBar tBar σ R)
    (h2 : NondegenerateSourceAssump2 hT K F β uBar tBar R θ₀ K_adj_inf) :
    ∃ γ₁ > 0, ∀ (i : Fin N) (t : ℝ), t ∈ Ioo ((tBar i : ℝ) - R) ((tBar i : ℝ) + R) →
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        γ₁ * (|t - (tBar i : ℝ)| ^ 2 + ‖v - optJumpDir hT K F β uBar tBar i‖ ^ 2) ≤
          β - ⟪dualCurve hT K F uBar t, v⟫_ℝ := by
  obtain ⟨hT0, hnorm, _, _⟩ :=
    (nondegenerateSourceAssump1_iff hT K F β uBar tBar).mp h1
  obtain ⟨_, _, hR_sub, _, _⟩ :=
    (isIsolatedMaximizers_iff hT K F β uBar tBar σ R).mp hIsol
  obtain ⟨hθ_pos, _, h_quad, hK_inf⟩ :=
    (nondegenerateSourceAssump2_iff hT K F β uBar tBar R θ₀ K_adj_inf).mp h2
  let C_lip : ℝ := ‖K_adj_inf (gradF F (obsOp hT K uBar))‖
  let K_inv : ℝ := 1 / θ₀ + 4 / β + 2 * C_lip ^ 2 / (β ^ 2 * θ₀)
  have hK_inv_pos : 0 < K_inv := by positivity
  refine ⟨K_inv⁻¹, inv_pos.mpr hK_inv_pos, fun i t ht v hv ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo 0 T := hR_sub i ht
  have hp_le : ‖dualCurve hT K F uBar t‖ ≤ β := by
    have h_bd := (dualCurveC0 hT K F uBar hT0).norm_coe_le_norm ⟨t, ht_Ioo⟩
    rw [dualCurveC0_apply, hnorm] at h_bd
    exact h_bd
  have h_gap_t : θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ‖dualCurve hT K F uBar t‖ := h_quad i t ht
  have h_inner_le : ⟪dualCurve hT K F uBar t, v⟫_ℝ ≤ ‖dualCurve hT K F uBar t‖ := by
    simpa only [hv, mul_one] using real_inner_le_norm (dualCurve hT K F uBar t) v
  have h_t_sq : θ₀ * |t - (tBar i : ℝ)| ^ 2 ≤ β - ⟪dualCurve hT K F uBar t, v⟫_ℝ := by linarith
  have h_v_p : (β / 2) * ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 ≤
      β - ⟪dualCurve hT K F uBar t, v⟫_ℝ := by
    have h_sq_exp : ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 =
        1 - 2 * β⁻¹ * ⟪v, dualCurve hT K F uBar t⟫_ℝ +
          β⁻¹ ^ 2 * ‖dualCurve hT K F uBar t‖ ^ 2 := by
      rw [norm_sub_sq_real, hv, one_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
        real_inner_smul_right, mul_pow]
      ring
    have h_bd_sq : β⁻¹ ^ 2 * ‖dualCurve hT K F uBar t‖ ^ 2 ≤ 1 := by
      rw [← mul_pow]
      have hnonneg : 0 ≤ β⁻¹ * ‖dualCurve hT K F uBar t‖ :=
        mul_nonneg (inv_nonneg.mpr hβ.le) (norm_nonneg _)
      have hle1 : β⁻¹ * ‖dualCurve hT K F uBar t‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hp_le (inv_nonneg.mpr hβ.le)).trans_eq (inv_mul_cancel₀ hβ.ne')
      nlinarith
    have h1' : ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 ≤
        2 * (1 - β⁻¹ * ⟪dualCurve hT K F uBar t, v⟫_ℝ) := by
      rw [h_sq_exp, real_inner_comm]
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1' (half_pos hβ).le
    have heq : (β / 2) * (2 * (1 - β⁻¹ * ⟪dualCurve hT K F uBar t, v⟫_ℝ)) =
        β - ⟪dualCurve hT K F uBar t, v⟫_ℝ := by
      field_simp [hβ.ne']
    linarith
  have h_lip_p : ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖ ≤
      (C_lip / β) * |t - (tBar i : ℝ)| := by
    rw [optJumpDir_def, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
    have h_diff := dualCurve_sub_norm_le_of_adjointLInfty (hT := hT) F hK_inf uBar
      (Ioo_subset_Icc_self ht_Ioo) (Ioo_subset_Icc_self (tBar i).2)
    calc β⁻¹ * ‖dualCurve hT K F uBar t - dualCurve hT K F uBar (tBar i : ℝ)‖
        ≤ β⁻¹ * (|t - (tBar i : ℝ)| * C_lip) :=
          mul_le_mul_of_nonneg_left h_diff (inv_nonneg.mpr hβ.le)
      _ = (C_lip / β) * |t - (tBar i : ℝ)| := by rw [div_eq_mul_inv]; ring
  have h_v_bar_sq : ‖v - optJumpDir hT K F β uBar tBar i‖ ^ 2 ≤
      2 * ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 +
        2 * (C_lip / β) ^ 2 * |t - (tBar i : ℝ)| ^ 2 := by
    have htri : ‖v - optJumpDir hT K F β uBar tBar i‖ ≤
        ‖v - β⁻¹ • dualCurve hT K F uBar t‖ +
          ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (v - β⁻¹ • dualCurve hT K F uBar t)
          (β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i)
    have hsq1 : ‖v - optJumpDir hT K F β uBar tBar i‖ ^ 2 ≤
        (‖v - β⁻¹ • dualCurve hT K F uBar t‖ +
          ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖v - β⁻¹ • dualCurve hT K F uBar t‖ +
          ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖) ^ 2 ≤
        2 * ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 +
          2 * ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v - β⁻¹ • dualCurve hT K F uBar t‖ -
        ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖)]
    have hsq3 : ‖β⁻¹ • dualCurve hT K F uBar t - optJumpDir hT K F β uBar tBar i‖ ^ 2 ≤
        ((C_lip / β) * |t - (tBar i : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h_lip_p 2
    rw [mul_pow] at hsq3
    linarith
  have h1_t : |t - (tBar i : ℝ)| ^ 2 ≤ (1 / θ₀) * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ_pos]; linarith
  have h2_v : ‖v - β⁻¹ • dualCurve hT K F uBar t‖ ^ 2 ≤
      (2 / β) * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
  have h_sum_sq : |t - (tBar i : ℝ)| ^ 2 + ‖v - optJumpDir hT K F β uBar tBar i‖ ^ 2 ≤
      K_inv * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ) := by
    have h_alg : K_inv * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ) =
        (1 / θ₀) * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ) +
          2 * ((2 / β) * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ)) +
          2 * (C_lip / β) ^ 2 * ((1 / θ₀) * (β - ⟪dualCurve hT K F uBar t, v⟫_ℝ)) := by
      dsimp only [K_inv]; field_simp [hβ.ne', hθ_pos.ne']; ring
    have hC_nn : 0 ≤ 2 * (C_lip / β) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left h1_t hC_nn]
  exact (inv_mul_le_iff₀ hK_inv_pos).mpr h_sum_sq

/-- Lipschitz property of `\mathcal{K}(\cdot, 0)` on differences of unit-direction Dirac measures.
-/
theorem calK_bvDirac_sub_bvDirac_norm_le {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {K_adj_inf : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ioo 0 T))}
    (hK_inf : HasAdjointLInfty T K K_adj_inf) :
    ∃ c > 0, ∀ (t₁ t₂ : Ioo (0 : ℝ) T) (v₁ v₂ : EuclideanSpace ℝ (Fin d)),
      ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        ‖calK hT K (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂, 0)‖ ≤
          c * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖) := by
  let c : ℝ := (‖K_adj_inf‖ + 1) * (2 * max 1 T)
  refine ⟨c, by positivity, fun t₁ t₂ v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  let u_diff : BVSpace T d :=
    VectorIntervalBV.operatorB hT (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂, 0)
  let z : Y := calK hT K (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂, 0)
  have hz_bound : ‖z‖ ≤ ‖K_adj_inf‖ * ‖u_diff.toL1‖ := by
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
    · rw [← h0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · let y : Y := ‖z‖⁻¹ • z
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have hz_inner : ‖z‖ = ⟪VectorIntervalBV.toLp2 hT u_diff, K.adjoint y⟫_ℝ := by
        have h1' : ‖z‖ = ⟪z, y⟫_ℝ := by
          rw [show y = ‖z‖⁻¹ • z from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq,
            sq, ← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
        have hz_K : z = K (VectorIntervalBV.toLp2 hT u_diff) := by
          dsimp only [z]; rw [calK_apply, obsOp_apply]
        rw [h1', hz_K]
        exact (ContinuousLinearMap.adjoint_inner_right K (VectorIntervalBV.toLp2 hT u_diff) y).symm
      rw [hz_inner, L2.inner_def]
      let g₂ := K.adjoint y
      let gInf := K_adj_inf y
      have h_int_eq : ∫ t in Ioo 0 T, ⟪(VectorIntervalBV.toLp2 hT u_diff : ℝ →
            EuclideanSpace ℝ (Fin d)) t, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ =
          ∫ t in Ioo 0 T, ⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [VectorIntervalBV.coeFn_toLp2 hT u_diff,
          (hasAdjointLInfty_iff T K K_adj_inf).mp hK_inf y] with s hs1 hs2
        rw [hs1, hs2]
      have h_ae_bd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
          ‖⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ‖ ≤
            ‖gInf‖ * ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := by
        filter_upwards [ae_norm_le_of_lpTop gInf] with s hs
        rw [Real.norm_eq_abs]
        calc |⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s,
              (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ|
            ≤ ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s‖ *
                ‖(gInf : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s‖ * ‖gInf‖ :=
              mul_le_mul_of_nonneg_left hs (norm_nonneg _)
          _ = ‖gInf‖ * ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s‖ := mul_comm _ _
      have hint_lhs : IntegrableOn (fun s ↦ ⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) s,
            (gInf : ℝ → EuclideanSpace ℝ (Fin d)) s⟫_ℝ) (Ioo 0 T) volume :=
        Integrable.mono' (u_diff.integrableOn.norm.const_mul ‖gInf‖)
          (u_diff.integrableOn.aestronglyMeasurable.inner (Lp.aestronglyMeasurable gInf)) h_ae_bd
      calc ∫ t in Ioo 0 T, ⟪(VectorIntervalBV.toLp2 hT u_diff : ℝ →
              EuclideanSpace ℝ (Fin d)) t, (g₂ : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ
          = ∫ t in Ioo 0 T, ⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t,
              (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ := h_int_eq
        _ ≤ ‖∫ t in Ioo 0 T, ⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t,
              (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ‖ := le_abs_self _
        _ ≤ ∫ t in Ioo 0 T, ‖⟪(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t,
              (gInf : ℝ → EuclideanSpace ℝ (Fin d)) t⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo 0 T, ‖gInf‖ * ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t‖ :=
            integral_mono_ae hint_lhs.norm (u_diff.integrableOn.norm.const_mul _) h_ae_bd
        _ = ‖gInf‖ * ∫ t in Ioo 0 T, ‖(u_diff : ℝ → EuclideanSpace ℝ (Fin d)) t‖ :=
            integral_const_mul _ _
        _ = ‖gInf‖ * ‖u_diff.toL1‖ := by rw [L1.norm_eq_integral_norm]
        _ ≤ (‖K_adj_inf‖ * ‖y‖) * ‖u_diff.toL1‖ :=
            mul_le_mul_of_nonneg_right (K_adj_inf.le_opNorm y) (norm_nonneg _)
        _ = ‖K_adj_inf‖ * ‖u_diff.toL1‖ := by rw [hy_norm, mul_one]
  have hu_diff_eq : u_diff =
      (VectorIntervalBV.jumpIndicator hT t₁.2 v₁ - VectorIntervalBV.jumpIndicator hT t₂.2 v₂) -
        VectorIntervalBV.constBV 0 T (((T - (t₁ : ℝ)) / (T - 0)) • v₁ -
          ((T - (t₂ : ℝ)) / (T - 0)) • v₂) := by
    have hp : (VectorMeasure.bvDirac t₁ v₁ - VectorMeasure.bvDirac t₂ v₂,
          (0 : EuclideanSpace ℝ (Fin d))) =
        (VectorMeasure.bvDirac t₁ v₁, (0 : EuclideanSpace ℝ (Fin d))) -
          (VectorMeasure.bvDirac t₂ v₂, (0 : EuclideanSpace ℝ (Fin d))) := by ext <;> simp
    dsimp only [u_diff]
    rw [hp, map_sub, VectorIntervalBV.operatorB_bvDirac_zero,
      VectorIntervalBV.operatorB_bvDirac_zero, VectorIntervalBV.constBV_sub]
    abel
  have hu_L1 : ‖u_diff.toL1‖ ≤ 2 * (|(t₁ : ℝ) - (t₂ : ℝ)| + T * ‖v₁ - v₂‖) := by
    have hsplit : u_diff.toL1 =
        ((VectorIntervalBV.jumpIndicator hT t₁.2 v₁).toL1 -
          (VectorIntervalBV.jumpIndicator hT t₂.2 v₂).toL1) -
        (VectorIntervalBV.constBV 0 T (((T - (t₁ : ℝ)) / (T - 0)) • v₁ -
          ((T - (t₂ : ℝ)) / (T - 0)) • v₂)).toL1 := by
      rw [hu_diff_eq, VectorIntervalBV.toL1_sub, VectorIntervalBV.toL1_sub]
    have h_const_norm : ‖(VectorIntervalBV.constBV 0 T (((T - (t₁ : ℝ)) / (T - 0)) • v₁ -
          ((T - (t₂ : ℝ)) / (T - 0)) • v₂)).toL1‖ ≤
        |(t₁ : ℝ) - (t₂ : ℝ)| + T * ‖v₁ - v₂‖ := by
      have hvec : ((T - (t₁ : ℝ)) / T) • v₁ - ((T - (t₂ : ℝ)) / T) • v₂ =
          T⁻¹ • (((t₂ : ℝ) - (t₁ : ℝ)) • v₁ + (T - (t₂ : ℝ)) • (v₁ - v₂)) := by
        rw [smul_add, smul_smul, smul_smul, smul_sub]
        have h1' : T⁻¹ * ((t₂ : ℝ) - (t₁ : ℝ)) = (T - (t₁ : ℝ)) / T - (T - (t₂ : ℝ)) / T := by
          field_simp [hT.ne']; ring
        have h2' : T⁻¹ * (T - (t₂ : ℝ)) = (T - (t₂ : ℝ)) / T := by ring
        rw [h1', h2', sub_smul]
        abel
      rw [VectorIntervalBV.toL1_norm_constBV, sub_zero, max_eq_left hT.le, hvec, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hT.le), ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
      calc ‖((t₂ : ℝ) - (t₁ : ℝ)) • v₁ + (T - (t₂ : ℝ)) • (v₁ - v₂)‖
          ≤ ‖((t₂ : ℝ) - (t₁ : ℝ)) • v₁‖ + ‖(T - (t₂ : ℝ)) • (v₁ - v₂)‖ := norm_add_le _ _
        _ = |(t₁ : ℝ) - (t₂ : ℝ)| + (T - (t₂ : ℝ)) * ‖v₁ - v₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, hv₁, mul_one,
              Real.norm_of_nonneg (sub_nonneg.mpr t₂.2.2.le)]
        _ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| + T * ‖v₁ - v₂‖ := by
            gcongr; linarith [t₂.2.1]
    have h_ind_norm := VectorIntervalBV.toL1_norm_jumpIndicator_sub hT t₁.2 t₂.2 v₁ v₂
    rw [hv₁, mul_one, sub_zero] at h_ind_norm
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  have hu_L1' : ‖u_diff.toL1‖ ≤ 2 * max 1 T * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖) := by
    have h1' : |(t₁ : ℝ) - (t₂ : ℝ)| + T * ‖v₁ - v₂‖ ≤
        max 1 T * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖) := by
      have ha : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ max 1 T * |(t₁ : ℝ) - (t₂ : ℝ)| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left 1 T)
      have hb : T * ‖v₁ - v₂‖ ≤ max 1 T * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_right (le_max_right 1 T) (norm_nonneg _)
      linarith
    linarith
  calc ‖z‖ ≤ ‖K_adj_inf‖ * ‖u_diff.toL1‖ := hz_bound
    _ ≤ (‖K_adj_inf‖ + 1) * (2 * max 1 T * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖)) := by
        refine mul_le_mul (by linarith [norm_nonneg K_adj_inf]) hu_L1' (norm_nonneg _)
          (by positivity)
    _ = c * (|(t₁ : ℝ) - (t₂ : ℝ)| + ‖v₁ - v₂‖) := by dsimp only [c]; ring

end GrowthAndLipschitz

end Papers.arxiv_2106_00633

end
