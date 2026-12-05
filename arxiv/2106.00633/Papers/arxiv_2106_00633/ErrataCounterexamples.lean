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

public import Papers.arxiv_2106_00633.ErrataRateModel

/-!
# Genuine-Carrier Counterexamples for Formalization Notes

Constructs compiling counterexamples on genuine canonical carriers satisfying all standing and
local assumptions of `arXiv:2106.00633v1` (`SuperfastBV.tex`) for the four verified mathematical
discrepancies recorded in `README.md#formalization-notes`:

1. **Theorem 9, eq. (5.3) (`SuperfastBV.tex` L672, L688):**
   On `(witK, quadF 0, β = 1)` starting from `ActiveSet.empty 1 1`, all standing assumptions
   (Assumption 1 and Assumption 2) hold, the step-`1` iterate is the constant
   global minimizer `u₁ = 0` with `p₁ = 0`, `‖p₁‖ = 0 < 1 = β`, and `auxResidual ... = 0`,
   falsifying `auxResidual ≤ M₁ * (‖p₁‖ - β)` for every `M₁ > 0`
   (`upperforres_literal_false_when_strict_interior`).
2. **Theorem 9, eq. (5.4) (`SuperfastBV.tex` L675–677):**
   On the 1D tracking-plus-moment ROF instance (`roflinK`, `roflinF L`, `β = 1/10`) constructed in
   `ErrataRateModel`, any PDAJ sequence starting from `ActiveSet.empty 1 1` never terminates,
   falsifying eq. (5.4) at `k = 1` (`rate_literal_false_at_one`), and for `L = 10^10`
   falsifying the `1 + q(k-1)` missing-`L` rate at `k = 2` (`rate_missingL_false_at_two`).
3. **Lemma 18 proof (`SuperfastBV.tex` L1071):**
   `witUBar` satisfies `IsBVMinimizer`, `NondegenerateSourceAssump1`, `IsIsolatedMaximizers` with
   `(σ, R) = (1, 1/2)`, and `NondegenerateSourceAssump2` with `(R, θ₀) = (1/2, 4)`, yet no
   `χ ∈ C₀((0, 1))` can equal `1` identically on `(tBar 0 - R, tBar 0 + R) = (0, 1)`
   (`convlocalized_cutoff_impossible`).
4. **Proposition 26 proof (`SuperfastBV.tex` L1349):**
   On `(witK, witUBar)`, for every `ε ∈ (0, 1/2)` with `t = 1/2 - ε`,
   `‖K(χ_{1/2} - χ_t)‖_Y = √(ε² + ε⁴) > ε² = ‖calK(δ_t - δ_{1/2}, 0)‖_Y`
   (`prop_convofjumpheights_step_false`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Disproof of eq. (5.3) (`SuperfastBV.tex` L672, L688) when `‖p_k‖ < β` -/

section UpperForResCounterexample

/-- Radial unboundedness of `bvObjective` on `(witK, quadF 0, 1)`. -/
theorem wit_zeroTarget_radiallyUnbounded :
    IsRadiallyUnbounded (bvObjective zero_lt_one witK (quadF 0) 1) := by
  rw [isRadiallyUnbounded_iff]
  intro M
  refine ⟨2 * max M 0 + 1, fun u hu ↦ ?_⟩
  have hpoinc := VectorIntervalBV.poincare_upper zero_lt_one u
  rw [sub_zero] at hpoinc
  norm_num at hpoinc
  have hmean_le : ‖u.meanValue‖ ≤ ‖obsOp zero_lt_one witK u‖ := by
    have h_abs : ‖u.meanValue‖ = |u.meanValue 0| := by
      conv_lhs => rw [fin1_eq u.meanValue]
      simp [norm_smul, witUnitVec_norm, Real.norm_eq_abs]
    rw [h_abs, obsOp_witK_eq]
    simpa only [Real.norm_eq_abs, Matrix.cons_val_zero] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![u.meanValue 0,
        ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * (u t) 0] : EuclideanSpace ℝ (Fin 2)) 0
  have hsq : ‖obsOp zero_lt_one witK u‖ ≤
      (1 / 2 : ℝ) * ‖obsOp zero_lt_one witK u‖ ^ 2 + 1 / 2 := by
    nlinarith [sq_nonneg (‖obsOp zero_lt_one witK u‖ - 1)]
  rw [bvObjective_def, quadF_def, sub_zero, one_mul]
  linarith [le_max_left M 0]

/-- The zero control is a global minimizer of `(witK, quadF 0, 1)`. -/
theorem wit_zeroTarget_zero_isBVMinimizer :
    IsBVMinimizer zero_lt_one witK (quadF 0) 1 0 := by
  rw [isBVMinimizer_iff]
  intro v
  rw [bvObjective_def, bvObjective_def, map_zero, VectorIntervalBV.derivMeasure_zero, norm_zero,
    quadF_def, quadF_def, sub_zero, sub_zero, norm_zero]
  nlinarith [sq_nonneg ‖obsOp zero_lt_one witK v‖, norm_nonneg v.derivMeasure]

private lemma integrableOn_lp2_Ioo01
    (φ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (φ : ℝ → EuclideanSpace ℝ (Fin 1)) (Ioo 0 1) volume := by
  have h_fin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (Lp.memLp φ).integrable one_le_two

private lemma dualCurve_witK_zeroTarget_constBV (c : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dualCurve zero_lt_one witK (quadF 0) (VectorIntervalBV.constBV 0 1 c) t =
      (c 0 * t) • witUnitVec := by
  let g0 := witK.adjoint (gradF (quadF 0) (obsOp zero_lt_one witK (VectorIntervalBV.constBV 0 1 c)))
  let gw := witK.adjoint (gradF witF (obsOp zero_lt_one witK (VectorIntervalBV.constBV 0 1 c)))
  have hsub_lp : g0 - gw = witK.adjoint witTarget := by
    dsimp only [g0, gw]
    rw [← map_sub, witF_eq, gradF_quadF, gradF_quadF, sub_zero]
    exact congrArg witK.adjoint (by abel)
  have hmono : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hint_g0 : IntegrableOn (g0 : ℝ → EuclideanSpace ℝ (Fin 1)) (Ioc 0 t) volume :=
    ((integrableOn_lp2_Ioo01 g0).mono_set (Ioo_subset_Ioo_right ht.2)).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hint_gw : IntegrableOn (gw : ℝ → EuclideanSpace ℝ (Fin 1)) (Ioc 0 t) volume :=
    ((integrableOn_lp2_Ioo01 gw).mono_set (Ioo_subset_Ioo_right ht.2)).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have hd : dualCurve zero_lt_one witK (quadF 0) (VectorIntervalBV.constBV 0 1 c) t -
      dualCurve zero_lt_one witK witF (VectorIntervalBV.constBV 0 1 c) t =
      -dualCurve zero_lt_one witK witF 0 t := by
    rw [dualCurve_def, dualCurve_def, ← integral_sub hint_g0 hint_gw]
    have hae : (fun s ↦ (g0 : ℝ → EuclideanSpace ℝ (Fin 1)) s -
          (gw : ℝ → EuclideanSpace ℝ (Fin 1)) s) =ᵐ[volume.restrict (Ioc 0 t)]
        fun s ↦ (witK.adjoint witTarget : ℝ → EuclideanSpace ℝ (Fin 1)) s := by
      filter_upwards [(Lp.coeFn_sub g0 gw).filter_mono (ae_mono hmono)] with s hs
      rw [← Pi.sub_apply, ← hs, hsub_lp]
    rw [integral_congr_ae hae]
    have h_zero : dualCurve zero_lt_one witK witF 0 t =
        -∫ s in Ioc 0 t, (witK.adjoint witTarget : ℝ → EuclideanSpace ℝ (Fin 1)) s := by
      rw [dualCurve_def, witF_eq, gradF_quadF, map_zero, zero_sub, map_neg, ← integral_neg]
      exact integral_congr_ae ((Lp.coeFn_neg (witK.adjoint witTarget)).filter_mono (ae_mono hmono))
    rw [h_zero, neg_neg]
  have hw := dualCurve_witK_eq (VectorIntervalBV.constBV 0 1 c) ht
  have h0 := dualCurve_witK_eq (0 : BVSpace 1 1) ht
  rw [obsOp_witK_constBV] at hw
  rw [map_zero, zero_sub] at h0
  rw [eq_add_of_sub_eq hd, h0, hw, ← neg_smul, ← add_smul]
  congr 1
  simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Existence of a valid PDAJ trajectory on `(witK, quadF 0, 1)` starting from
`ActiveSet.empty 1 1`. -/
theorem wit_zeroTarget_exists_pdaj_sequence :
    ∃ (A : ℕ → ActiveSet 1 1) (c : ℕ → EuclideanSpace ℝ (Fin 1)) (tHat : ℕ → Ioo (0 : ℝ) 1),
      IsPDAJSequence zero_lt_one witK (quadF 0) 1 (ActiveSet.empty 1 1) A c tHat :=
  exists_isPDAJSequence zero_lt_one zero_lt_one witK (quadF_strictConvex 0).convexOn
    (quadF_contDiff 0) wit_zeroTarget_radiallyUnbounded (ActiveSet.empty 1 1)

/-- For any PDAJ trajectory on `(witK, quadF 0, 1)` starting from `ActiveSet.empty 1 1`:
all standing convexity, smoothness, Lipschitz-gradient, local strong convexity, and radial
unboundedness assumptions hold, `u₁ = 0` is a global minimizer with `‖u‖ ≤ 1` on its sublevel set,
`‖p₁‖ = 0 < 1`, and `auxResidual = 0`, so `¬ (auxResidual ≤ M₁ * (‖p₁‖ - 1))` for every
`M₁ > 0`. -/
theorem upperforres_literal_false_when_strict_interior
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one witK (quadF 0) 1 (ActiveSet.empty 1 1) A c tHat) :
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence (quadF_strictConvex 0).convexOn
      (quadF_contDiff 0) hseq le_rfl
    let p₁ := dualCurveC0 zero_lt_one witK (quadF 0) ((A 1).iterate zero_lt_one (c 1)) hT0
    StrictConvexOn ℝ Set.univ (quadF (0 : EuclideanSpace ℝ (Fin 2))) ∧
      ContDiff ℝ 1 (quadF (0 : EuclideanSpace ℝ (Fin 2))) ∧
      HasLipschitzGrad (quadF (0 : EuclideanSpace ℝ (Fin 2))) 1 ∧
      (∀ yBar : EuclideanSpace ℝ (Fin 2),
        IsLocallyStronglyConvexAt (quadF 0) yBar Set.univ (1 / 2)) ∧
      IsRadiallyUnbounded (bvObjective zero_lt_one witK (quadF 0) 1) ∧
      (A 1).iterate zero_lt_one (c 1) = 0 ∧
      IsBVMinimizer zero_lt_one witK (quadF 0) 1 ((A 1).iterate zero_lt_one (c 1)) ∧
      (∀ u : BVSpace 1 1,
        bvObjective zero_lt_one witK (quadF 0) 1 u ≤
          quadF 0 (obsOp zero_lt_one witK ((A 1).iterate zero_lt_one (c 1))) +
            1 * (A 1).totalWeight → ‖u‖ ≤ 1) ∧
      ‖p₁‖ = 0 ∧
      auxResidual zero_lt_one witK (quadF 0) 1 (A 1) (c 1) = 0 ∧
      ∀ M₁ : ℝ, 0 < M₁ →
        ¬ (auxResidual zero_lt_one witK (quadF 0) 1 (A 1) (c 1) ≤ M₁ * (‖p₁‖ - 1)) := by
  intro hT0 p₁
  obtain ⟨_, ⟨μ₁, _, hA1⟩, _⟩ :=
    (isPDAJSequence_iff zero_lt_one witK (quadF 0) 1 (ActiveSet.empty 1 1) A c tHat).mp hseq
  have h1_size : (A 1).size = 0 := by
    by_contra hne
    have hpos' : 0 < (pruneActiveSet (ActiveSet.empty 1 1).jump μ₁).size :=
      hA1 ▸ Nat.pos_of_ne_zero hne
    obtain ⟨i, _, _, _⟩ := exists_mem_of_pruneActiveSet (ActiveSet.empty 1 1).jump μ₁ ⟨0, hpos'⟩
    exact Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 (ActiveSet.size_empty 1 1))
  have h1_meas : (A 1).measure = 0 := by
    rw [ActiveSet.measure_def]
    exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 h1_size)).elim
  have h1_w : (A 1).totalWeight = 0 := by
    rw [ActiveSet.totalWeight_def]
    exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 h1_size)).elim
  have hu1_const : (A 1).iterate zero_lt_one (c 1) = VectorIntervalBV.constBV 0 1 (c 1) := by
    apply (VectorIntervalBV.bvEquivMeasureProd zero_lt_one).injective
    refine Prod.ext ?_ ?_
    · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
        ActiveSet.derivMeasure_iterate, h1_meas, VectorIntervalBV.derivMeasure_constBV]
    · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
        ActiveSet.meanValue_iterate, VectorIntervalBV.meanValue_constBV zero_lt_one]
  have hT0' : dualCurve zero_lt_one witK (quadF 0) ((A 1).iterate zero_lt_one (c 1)) 1 = 0 := hT0
  rw [hu1_const, dualCurve_witK_zeroTarget_constBV (c 1) (right_mem_Icc.mpr zero_le_one)] at hT0'
  have hc1_0 : (c 1) 0 = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hT0'
    rw [PiLp.smul_apply, smul_eq_mul, witUnitVec_apply, mul_one, PiLp.zero_apply] at h0
    linarith
  have hc1 : c 1 = 0 := by rw [fin1_eq (c 1), hc1_0, zero_smul]
  have hu1 : (A 1).iterate zero_lt_one (c 1) = 0 := by
    rw [hu1_const, hc1, VectorIntervalBV.constBV_zero]
  have hp1_0 : ‖p₁‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine (ZeroAtInftyContinuousMap.norm_le le_rfl).mpr fun t ↦ ?_
    rw [dualCurveC0_apply, hu1_const, dualCurve_witK_zeroTarget_constBV (c 1)
      (Ioo_subset_Icc_self t.2), hc1_0, zero_mul, zero_smul, norm_zero]
  have haux0 : auxResidual zero_lt_one witK (quadF 0) 1 (A 1) (c 1) = 0 := by
    rw [auxResidual_def, hu1, h1_w, map_zero, quadF_def, sub_zero, norm_zero,
      ← bvObjective_eq_bvMinVal_of_isBVMinimizer zero_lt_one witK wit_zeroTarget_zero_isBVMinimizer,
      bvObjective_def, map_zero, VectorIntervalBV.derivMeasure_zero, norm_zero, quadF_def,
      sub_zero, norm_zero]
    norm_num
  refine ⟨quadF_strictConvex 0, quadF_contDiff 0, quadF_hasLipschitzGrad 0,
    quadF_locallyStronglyConvex 0, wit_zeroTarget_radiallyUnbounded, hu1,
    hu1 ▸ wit_zeroTarget_zero_isBVMinimizer, fun u hu ↦ ?_, hp1_0, haux0, fun M₁ hM₁ hle ↦ ?_⟩
  · rw [hu1, h1_w, map_zero, quadF_def, sub_zero, norm_zero, bvObjective_def, quadF_def,
      sub_zero] at hu
    have hdm0 : ‖u.derivMeasure‖ = 0 := by
      nlinarith [norm_nonneg u.derivMeasure, sq_nonneg ‖obsOp zero_lt_one witK u‖]
    have hobs_sq0 : ‖obsOp zero_lt_one witK u‖ ^ 2 ≤ 0 := by
      nlinarith [norm_nonneg u.derivMeasure]
    have hobs0 : ‖obsOp zero_lt_one witK u‖ = 0 :=
      norm_eq_zero.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm hobs_sq0 (sq_nonneg _))))
    have hmean_le : ‖u.meanValue‖ ≤ ‖obsOp zero_lt_one witK u‖ := by
      have h_abs : ‖u.meanValue‖ = |u.meanValue 0| := by
        conv_lhs => rw [fin1_eq u.meanValue]
        simp [norm_smul, witUnitVec_norm, Real.norm_eq_abs]
      rw [h_abs, obsOp_witK_eq]
      simpa only [Real.norm_eq_abs, Matrix.cons_val_zero] using
        PiLp.norm_apply_le (WithLp.toLp 2 ![u.meanValue 0,
          ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * (u t) 0] : EuclideanSpace ℝ (Fin 2)) 0
    have hpoinc := VectorIntervalBV.poincare_upper zero_lt_one u
    linarith [norm_nonneg u.meanValue]
  · rw [haux0, hp1_0] at hle
    linarith

end UpperForResCounterexample

/-! ### 2. Disproofs of eq. (5.4) (`SuperfastBV.tex` L675–677) at `k = 1` and `k = 2` -/

section RateCounterexample

/-- For any `L > 0`, any PDAJ sequence on `(roflinK, roflinF L, 1 / 10)` starting from
`ActiveSet.empty 1 1` never terminates, has strictly positive residual `r₁ = auxResidual ... > 0`,
and therefore satisfies `¬ (r₁ ≤ r₁ / (1 + q * (1 : ℕ)))` for any `M₀ > 0` and `C_K > 0`. -/
theorem rate_literal_false_at_one {L : ℝ} (hL : 0 < L)
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one roflinK (roflinF L) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat)
    {M₀ C_K : ℝ} (hM₀ : 0 < M₀) (hCK : 0 < C_K) :
    let r₁ := auxResidual zero_lt_one roflinK (roflinF L) (1 / 10) (A 1) (c 1)
    let q := (1 / 2 : ℝ) * min 1 (r₁ / (4 * C_K ^ 2 * M₀ ^ 2))
    (∀ m ≥ 1, ¬ IsBVMinimizer zero_lt_one roflinK (roflinF L) (1 / 10)
        ((A m).iterate zero_lt_one (c m))) ∧
      (A 1).iterate zero_lt_one (c 1) = 0 ∧
      0 < r₁ ∧ 0 < q ∧ ¬ (r₁ ≤ r₁ / (1 + q * (1 : ℕ))) := by
  intro r₁ q
  obtain ⟨_, _, _, hu1, _⟩ := activeSet_one_zero_of_empty hL hseq
  have h_nonterm : ∀ m ≥ 1, ¬ IsBVMinimizer zero_lt_one roflinK (roflinF L) (1 / 10)
      ((A m).iterate zero_lt_one (c m)) := fun m _ ↦
    roflin_not_isBVMinimizer_of_activeSet hL (A m) (c m)
  obtain ⟨uOpt, huOpt⟩ := exists_bvMinimizer zero_lt_one (by norm_num) roflinK
    (roflinF_strictConvex hL).convexOn (roflinF_contDiff L)
    (roflin_bvObjective_radiallyUnbounded hL.le)
  have hmin_eq : bvMinVal zero_lt_one roflinK (roflinF L) (1 / 10) =
      bvObjective zero_lt_one roflinK (roflinF L) (1 / 10) uOpt :=
    (bvObjective_eq_bvMinVal_of_isBVMinimizer zero_lt_one roflinK huOpt).symm
  have hr₁_pos : 0 < r₁ := by
    have hle := primalResidual_le_auxResidual zero_lt_one roflinK (roflinF L)
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (A 1) (c 1)
    have hpr_pos : 0 < primalResidual zero_lt_one roflinK (roflinF L) (1 / 10)
        ((A 1).iterate zero_lt_one (c 1)) := by
      rw [primalResidual_def, hmin_eq]
      have hge := (isBVMinimizer_iff zero_lt_one roflinK (roflinF L) (1 / 10) uOpt).mp huOpt
        ((A 1).iterate zero_lt_one (c 1))
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        apply h_nonterm 1 le_rfl
        rw [isBVMinimizer_iff]
        intro v
        rw [← heq]
        exact (isBVMinimizer_iff zero_lt_one roflinK (roflinF L) (1 / 10) uOpt).mp huOpt v
      · linarith
    exact hpr_pos.trans_le hle
  have hq_pos : 0 < q := mul_pos (by norm_num) (lt_min one_pos (by positivity))
  refine ⟨h_nonterm, hu1, hr₁_pos, hq_pos, fun hle ↦ ?_⟩
  rw [Nat.cast_one, mul_one, le_div_iff₀ (by linarith)] at hle
  nlinarith

private lemma roflin_bvMinVal_le {L : ℝ} (hL : 0 < L) :
    bvMinVal zero_lt_one roflinK (roflinF L) (1 / 10) ≤ 37 := by
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let u_test : BVSpace 1 1 :=
    VectorIntervalBV.jumpIndicator zero_lt_one h34 witUnitVec -
      VectorIntervalBV.jumpIndicator zero_lt_one h14 witUnitVec
  have hbdd : BddBelow (Set.range (bvObjective zero_lt_one roflinK (roflinF L) (1 / 10))) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact roflin_bvObjective_nonneg hL.le u⟩
  have h_le := bvMinVal_le zero_lt_one roflinK hbdd u_test
  have h_dm : ‖u_test.derivMeasure‖ ≤ 2 := by
    let μ₃ : BVMeas 1 1 := VectorMeasure.bvDirac ⟨3 / 4, h34⟩ witUnitVec
    let μ₁ : BVMeas 1 1 := VectorMeasure.bvDirac ⟨1 / 4, h14⟩ witUnitVec
    have hdm_eq : u_test.derivMeasure = μ₃ - μ₁ := by
      rw [VectorIntervalBV.derivMeasure_sub, VectorIntervalBV.derivMeasure_jumpIndicator,
        VectorIntervalBV.derivMeasure_jumpIndicator]
    rw [hdm_eq]
    calc ‖μ₃ - μ₁‖
        ≤ ‖μ₃‖ + ‖μ₁‖ := norm_sub_le μ₃ μ₁
      _ = 2 := by
          dsimp only [μ₃, μ₁]
          rw [VectorMeasure.norm_bvDirac, VectorMeasure.norm_bvDirac, witUnitVec_norm]; norm_num
  have h_k2 : ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u_test⟫_ℝ = 0 := by
    rw [map_sub, inner_sub_right, roflinK2_jumpIndicator h34, roflinK2_jumpIndicator h14]
    norm_num
  have hne34 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ 3 / 4 := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ t ≠ 3 / 4} = {3 / 4} := by ext t; simp
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) (by simp)
  have h_u_ae : (VectorIntervalBV.toLp2 zero_lt_one u_test : ℝ → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ioo 0 1)]
      (Ioo (1 / 4 : ℝ) (3 / 4)).indicator fun _ ↦ -witUnitVec := by
    filter_upwards [VectorIntervalBV.coeFn_toLp2 zero_lt_one u_test,
      VectorIntervalBV.coeFn_sub
        (VectorIntervalBV.jumpIndicator zero_lt_one h34 witUnitVec)
        (VectorIntervalBV.jumpIndicator zero_lt_one h14 witUnitVec),
      VectorIntervalBV.coeFn_jumpIndicator zero_lt_one h34 witUnitVec,
      VectorIntervalBV.coeFn_jumpIndicator zero_lt_one h14 witUnitVec,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)), hne34]
      with t hlp hs h3 h1 hm hne
    rw [hlp, hs, Pi.sub_apply, h3, h1]
    by_cases hlt1 : t ≤ 1 / 4
    · have h1' : t ∉ Ioo (1 / 4 : ℝ) 1 := fun h ↦ not_lt.mpr hlt1 h.1
      have h3' : t ∉ Ioo (3 / 4 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have hm' : t ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ↦ not_lt.mpr hlt1 h.1
      rw [indicator_of_notMem h3', indicator_of_notMem h1', indicator_of_notMem hm', sub_self]
    · push Not at hlt1
      rcases lt_or_gt_of_ne hne with hlt3 | hgt3
      · have h1' : t ∈ Ioo (1 / 4 : ℝ) 1 := ⟨hlt1, hm.2⟩
        have h3' : t ∉ Ioo (3 / 4 : ℝ) 1 := fun h ↦ not_lt.mpr hlt3.le h.1
        have hm' : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨hlt1, hlt3⟩
        rw [indicator_of_notMem h3', indicator_of_mem h1', indicator_of_mem hm', zero_sub]
      · have h1' : t ∈ Ioo (1 / 4 : ℝ) 1 := ⟨hlt1, hm.2⟩
        have h3' : t ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hgt3, hm.2⟩
        have hm' : t ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ↦ not_lt.mpr hgt3.le h.2
        rw [indicator_of_mem h3', indicator_of_mem h1', indicator_of_notMem hm', sub_self]
  have h_unorm_sq : ‖VectorIntervalBV.toLp2 zero_lt_one u_test‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun t ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one u_test :
            ℝ → EuclideanSpace ℝ (Fin 1)) t,
          (VectorIntervalBV.toLp2 zero_lt_one u_test :
            ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        (Ioo (1 / 4 : ℝ) (3 / 4)).indicator fun _ ↦ (1 : ℝ) := by
      filter_upwards [h_u_ae] with t ht
      rw [ht]
      by_cases hm : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
      · rw [indicator_of_mem hm, indicator_of_mem hm, fin1_inner]
        simp
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, inner_zero_left]
    have h_inter : Ioo (0 : ℝ) 1 ∩ Ioo (1 / 4 : ℝ) (3 / 4) = Ioo (1 / 4 : ℝ) (3 / 4) :=
      inter_eq_right.mpr (Ioo_subset_Ioo (by norm_num) (by norm_num))
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, h_inter, setIntegral_const,
      Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
    norm_num
  have h_uyd_inner : ⟪VectorIntervalBV.toLp2 zero_lt_one u_test, roflinYd⟫_ℝ = 15 / 4 := by
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one u_test :
            ℝ → EuclideanSpace ℝ (Fin 1)) t,
          (roflinYd : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        (Ioo (1 / 4 : ℝ) (3 / 4)).indicator fun t ↦ -(120 * ((t - 1 / 2) ^ 2 - 1 / 12)) := by
      filter_upwards [h_u_ae, coeFn_roflinYd,
        ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
        with t ht hy hm
      rw [ht, hy, indicator_of_mem hm]
      by_cases hm' : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
      · rw [indicator_of_mem hm', indicator_of_mem hm', fin1_inner]
        simp
      · rw [indicator_of_notMem hm', indicator_of_notMem hm', inner_zero_left]
    have h_inter : Ioo (0 : ℝ) 1 ∩ Ioo (1 / 4 : ℝ) (3 / 4) = Ioo (1 / 4 : ℝ) (3 / 4) :=
      inter_eq_right.mpr (Ioo_subset_Ioo (by norm_num) (by norm_num))
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, h_inter,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_neg, roflin_yd_integral]
    norm_num
  have h_diff_sq : ‖VectorIntervalBV.toLp2 zero_lt_one u_test - roflinYd‖ ^ 2 = 73 := by
    rw [norm_sub_sq_real, h_unorm_sq, h_uyd_inner, yd_sq_integral]
    norm_num
  have h_obj : bvObjective zero_lt_one roflinK (roflinF L) (1 / 10) u_test ≤ 37 := by
    rw [bvObjective_def, obsOp_apply, roflinK_apply, roflinF_def]
    change (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u_test - roflinYd‖ ^ 2 +
        (L / 2) * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u_test⟫_ℝ ^ 2 +
        (1 / 10 : ℝ) * ‖u_test.derivMeasure‖ ≤ 37
    rw [h_diff_sq, h_k2]
    linarith
  exact h_le.trans h_obj

private lemma norm_obsOp_roflinK_pos : 0 < ‖obsOp zero_lt_one roflinK‖ := by
  by_contra hle
  push Not at hle
  have h0 : ‖obsOp zero_lt_one roflinK‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hop0 : obsOp zero_lt_one roflinK = 0 := norm_eq_zero.mp h0
  let u := VectorIntervalBV.constBV 0 1 witUnitVec
  have h_zero : obsOp zero_lt_one roflinK u = 0 := by rw [hop0]; rfl
  have h_norm_sq : ‖VectorIntervalBV.toLp2 zero_lt_one u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun t ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one u : ℝ → EuclideanSpace ℝ (Fin 1)) t,
          (VectorIntervalBV.toLp2 zero_lt_one u : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ)
        =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [VectorIntervalBV.coeFn_toLp2 zero_lt_one u,
        VectorIntervalBV.coeFn_constBV 0 1 witUnitVec] with t h1 h2
      rw [h1, h2, fin1_inner, witUnitVec_apply, mul_one]
    rw [integral_congr_ae hae]
    simp
  have h1 : (WithLp.ofLp (obsOp zero_lt_one roflinK u)).1 = 0 := by rw [h_zero]; rfl
  rw [obsOp_apply, roflinK_apply] at h1
  change VectorIntervalBV.toLp2 zero_lt_one u = 0 at h1
  rw [h1, norm_zero] at h_norm_sq
  norm_num at h_norm_sq

private lemma roflin_tHat_one_prod {L : ℝ} (hL : 0 < L)
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one roflinK (roflinF L) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat) :
    (tHat 1 : ℝ) * (1 - (tHat 1 : ℝ)) = 1 / 6 ∧
      (1 / 10 : ℝ) < ‖dualCurve zero_lt_one roflinK (roflinF L)
        ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ)‖ := by
  obtain ⟨_, _, _, hu1, _⟩ := activeSet_one_zero_of_empty hL hseq
  have h_zero_const : (0 : BVSpace 1 1) = VectorIntervalBV.constBV 0 1 0 :=
    (VectorIntervalBV.constBV_zero (a := (0 : ℝ)) (b := 1)).symm
  have hp_sq : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualCurve zero_lt_one roflinK (roflinF L) ((A 1).iterate zero_lt_one (c 1)) t‖ ^ 2 =
        100 * (t - 1 / 2) ^ 2 * (1 - 4 * (t - 1 / 2) ^ 2) ^ 2 := fun t ht ↦ by
    rw [hu1, h_zero_const, dualCurve_roflinK_constBV 0 ht, norm_smul, witUnitVec_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    simp only [PiLp.zero_apply, zero_mul, zero_sub]
    ring
  let tStar : ℝ := 1 / 2 + Real.sqrt (1 / 12)
  have hsqrt_pos : 0 < Real.sqrt (1 / 12) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (1 / 12) < 1 / 2 := by
    have hsq : Real.sqrt (1 / 12) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ hsqrt_pos.le (by norm_num)).mp hsq
  have htStar_mem : tStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [tStar]; linarith, by dsimp [tStar]; linarith⟩
  have htStar_sq : ‖dualCurve zero_lt_one roflinK (roflinF L)
      ((A 1).iterate zero_lt_one (c 1)) tStar‖ ^ 2 = 100 / 27 := by
    rw [hp_sq tStar (Ioo_subset_Icc_self htStar_mem)]
    have hsub : (tStar - 1 / 2) ^ 2 = 1 / 12 := by
      dsimp [tStar]; ring_nf; exact Real.sq_sqrt (by norm_num)
    rw [hsub]; norm_num
  have hmax := ((isPDAJSequence_iff zero_lt_one roflinK (roflinF L) (1 / 10)
    (ActiveSet.empty 1 1) A c tHat).mp hseq).2.2 1 le_rfl |>.1 ⟨tStar, htStar_mem⟩
  have hge_sq : 100 / 27 ≤ ‖dualCurve zero_lt_one roflinK (roflinF L)
      ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ)‖ ^ 2 := by
    rw [← htStar_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hmax 2
  set z : ℝ := ((tHat 1 : ℝ) - 1 / 2) ^ 2
  have hz_lt : z < 1 / 4 := by
    have h1 : (tHat 1 : ℝ) ∈ Ioo (0 : ℝ) 1 := (tHat 1).2
    dsimp [z]; nlinarith [h1.1, h1.2]
  have hid : (100 / 27 : ℝ) - 100 * z * (1 - 4 * z) ^ 2 =
      (100 / 27 : ℝ) * (1 - 12 * z) ^ 2 * (1 - 3 * z) := by ring
  have h_le0 : (100 / 27 : ℝ) * (1 - 12 * z) ^ 2 * (1 - 3 * z) ≤ 0 := by
    rw [← hid, ← hp_sq (tHat 1 : ℝ) (Ioo_subset_Icc_self (tHat 1).2)]
    linarith
  have hfac_pos : 0 < (100 / 27 : ℝ) * (1 - 3 * z) := by nlinarith
  have hsq_le0 : (1 - 12 * z) ^ 2 ≤ 0 := by nlinarith
  have hz_eq : z = 1 / 12 := by
    have h0 := sq_eq_zero_iff.mp (le_antisymm hsq_le0 (sq_nonneg _))
    linarith
  have hprod : (tHat 1 : ℝ) * (1 - (tHat 1 : ℝ)) = 1 / 6 := by
    have h_alg : (tHat 1 : ℝ) * (1 - (tHat 1 : ℝ)) = 1 / 4 - z := by dsimp [z]; ring
    linarith
  have hgt_beta : (1 / 10 : ℝ) < ‖dualCurve zero_lt_one roflinK (roflinF L)
       ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ)‖ := by
    have hsq_gt : (1 / 10 : ℝ) ^ 2 < ‖dualCurve zero_lt_one roflinK (roflinF L)
        ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ)‖ ^ 2 := by linarith
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp hsq_gt
  exact ⟨hprod, hgt_beta⟩

private lemma inner_constBV_roflinYd (c : EuclideanSpace ℝ (Fin 1)) :
    ⟪VectorIntervalBV.toLp2 zero_lt_one (VectorIntervalBV.constBV 0 1 c), roflinYd⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun t ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one (VectorIntervalBV.constBV 0 1 c) :
          ℝ → EuclideanSpace ℝ (Fin 1)) t,
        (roflinYd : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ c 0 * (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) := by
    filter_upwards [VectorIntervalBV.coeFn_toLp2 zero_lt_one (VectorIntervalBV.constBV 0 1 c),
      VectorIntervalBV.coeFn_constBV 0 1 c, coeFn_roflinYd,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with t h1 h2 hy hm
    rw [h1, h2, hy, indicator_of_mem hm, fin1_inner, PiLp.smul_apply, smul_eq_mul,
      witUnitVec_apply, mul_one]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    roflin_yd_integral]
  norm_num

private lemma roflin_auxResidual_two_ge {L : ℝ} (hL : 0 < L)
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one roflinK (roflinF L) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat) :
    auxResidual zero_lt_one roflinK (roflinF L) (1 / 10) (A 1) (c 1) - 1458 / L ≤
      auxResidual zero_lt_one roflinK (roflinF L) (1 / 10) (A 2) (c 2) := by
  obtain ⟨h1_size, _, h1_w, hu1, _⟩ := activeSet_one_zero_of_empty hL hseq
  obtain ⟨htHat_prod, hgt_beta⟩ := roflin_tHat_one_prod hL hseq
  have hstep1 := ((isPDAJSequence_iff zero_lt_one roflinK (roflinF L) (1 / 10)
    (ActiveSet.empty 1 1) A c tHat).mp hseq).2.2 1 le_rfl |>.2.2 hgt_beta
  obtain ⟨hpos, μ_next, hmin2, hA2⟩ := hstep1
  let vHat : ActiveJump 1 1 :=
    ⟨tHat 1, ‖dualCurve zero_lt_one roflinK (roflinF L)
        ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ)‖⁻¹ •
      dualCurve zero_lt_one roflinK (roflinF L)
        ((A 1).iterate zero_lt_one (c 1)) (tHat 1 : ℝ), by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
  have hμ_nn : ∀ i, 0 ≤ μ_next i :=
    ((isSubproblemMin_iff zero_lt_one roflinK (roflinF L) (1 / 10) _ _ _).mp hmin2).1
  let μ : ℝ := μ_next (Fin.last (A 1).size)
  have hμ0 : 0 ≤ μ := hμ_nn (Fin.last (A 1).size)
  have h_univ_eq : (Finset.univ : Finset (Fin ((A 1).size + 1))) = {Fin.last (A 1).size} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Fin.lastCases rfl (fun j ↦ ?_) i
    exact (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 h1_size)).elim
  have h_A2_meas : (A 2).measure = μ • vHat.toMeasure := by
    rw [hA2, measure_pruneActiveSet _ hμ_nn, activeCombo_def, h_univ_eq, Finset.sum_singleton,
      Fin.snoc_last]
  have h_A2_w : (A 2).totalWeight = μ := by
    rw [hA2, totalWeight_pruneActiveSet _ hμ_nn, h_univ_eq, Finset.sum_singleton]
  let u2 := (A 2).iterate zero_lt_one (c 2)
  let c' : EuclideanSpace ℝ (Fin 1) := c 2 - (1 - (tHat 1 : ℝ)) • (μ • vHat.dir)
  have hu2_decomp : u2 = VectorIntervalBV.constBV 0 1 c' +
      VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir) := by
    apply (VectorIntervalBV.bvEquivMeasureProd zero_lt_one).injective
    refine Prod.ext ?_ ?_
    · simp only [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.derivMeasure_add,
        VectorIntervalBV.derivMeasure_constBV, zero_add,
        VectorIntervalBV.derivMeasure_jumpIndicator]
      dsimp only [u2]
      rw [ActiveSet.derivMeasure_iterate, h_A2_meas, ActiveJump.toMeasure_def,
        ← VectorMeasure.bvDirac_smul]
    · simp only [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.meanValue_add,
        VectorIntervalBV.meanValue_constBV zero_lt_one,
        VectorIntervalBV.meanValue_jumpIndicator zero_lt_one, sub_zero, div_one]
      dsimp only [u2, c']
      rw [ActiveSet.meanValue_iterate]
      abel
  have hdir_sq : (vHat.dir 0) ^ 2 = 1 := by
    have h1 : ‖vHat.dir‖ = |vHat.dir 0| := by
      conv_lhs => rw [fin1_eq vHat.dir]
      rw [norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs]
    rw [vHat.dir_norm] at h1
    rw [← sq_abs, ← h1, one_pow]
  have hk2_sq : ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u2⟫_ℝ ^ 2 = μ ^ 2 / 36 := by
    rw [hu2_decomp, map_add, inner_add_right, roflinK2_constBV, zero_add,
      roflinK2_jumpIndicator (tHat 1).2, PiLp.smul_apply, smul_eq_mul]
    have hval : (-(μ * vHat.dir 0) * (tHat 1 : ℝ) * (1 - (tHat 1 : ℝ))) ^ 2 =
        μ ^ 2 * (vHat.dir 0) ^ 2 * ((tHat 1 : ℝ) * (1 - (tHat 1 : ℝ))) ^ 2 := by ring
    rw [hval, hdir_sq, htHat_prod]
    ring
  have hj_norm_le : ‖VectorIntervalBV.toLp2 zero_lt_one
      (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir))‖ ≤ μ := by
    have hsq : ‖VectorIntervalBV.toLp2 zero_lt_one
        (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir))‖ ^ 2 ≤ μ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun s ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one
              (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)) :
              ℝ → EuclideanSpace ℝ (Fin 1)) s,
            (VectorIntervalBV.toLp2 zero_lt_one
              (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)) :
              ℝ → EuclideanSpace ℝ (Fin 1)) s⟫_ℝ) ≤ᵐ[volume.restrict (Ioo 0 1)]
          fun _ ↦ μ ^ 2 := by
        filter_upwards [VectorIntervalBV.coeFn_toLp2 zero_lt_one
            (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)),
          VectorIntervalBV.coeFn_jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)]
          with s hlp hj
        rw [hlp, hj]
        by_cases hm : s ∈ Ioo (tHat 1 : ℝ) 1
        · rw [indicator_of_mem hm, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hμ0,
            vHat.dir_norm, mul_one]
        · rw [indicator_of_notMem hm, inner_zero_left]; exact sq_nonneg μ
      have hint : IntegrableOn (fun s ↦ ⟪(VectorIntervalBV.toLp2 zero_lt_one
            (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)) :
            ℝ → EuclideanSpace ℝ (Fin 1)) s,
          (VectorIntervalBV.toLp2 zero_lt_one
            (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)) :
            ℝ → EuclideanSpace ℝ (Fin 1)) s⟫_ℝ) (Ioo 0 1) volume :=
        L2.integrable_inner _ _
      calc ∫ s in Ioo (0 : ℝ) 1, ⟪_, _⟫_ℝ
          ≤ ∫ _s in Ioo (0 : ℝ) 1, μ ^ 2 :=
            integral_mono_ae hint (integrableOn_const measure_Ioo_lt_top.ne) hae
        _ = μ ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg _) hμ0).mp hsq
  have h_inner_bd : ⟪VectorIntervalBV.toLp2 zero_lt_one u2, roflinYd⟫_ℝ ≤ 9 * μ := by
    rw [hu2_decomp, map_add, inner_add_left, inner_constBV_roflinYd, zero_add]
    calc ⟪VectorIntervalBV.toLp2 zero_lt_one
            (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir)), roflinYd⟫_ℝ
        ≤ ‖VectorIntervalBV.toLp2 zero_lt_one
            (VectorIntervalBV.jumpIndicator zero_lt_one (tHat 1).2 (μ • vHat.dir))‖ *
            ‖roflinYd‖ := real_inner_le_norm _ _
      _ ≤ μ * 9 := mul_le_mul hj_norm_le roflinYd_norm_lt_nine.le (norm_nonneg _) hμ0
      _ = 9 * μ := mul_comm _ _
  have h_aux1 :
      roflinF L (obsOp zero_lt_one roflinK ((A 1).iterate zero_lt_one (c 1))) +
        (1 / 10 : ℝ) * (A 1).totalWeight = 40 := by
    rw [hu1, h1_w, map_zero, roflinF_def]
    change (1 / 2 : ℝ) * ‖(0 : Lp _ 2 _) - roflinYd‖ ^ 2 + (L / 2) * (0 : ℝ) ^ 2 +
      (1 / 10 : ℝ) * 0 = 40
    rw [zero_sub, norm_neg, yd_sq_integral]
    norm_num
  have h_aux2_ge : 40 - 1458 / L ≤
      roflinF L (obsOp zero_lt_one roflinK u2) + (1 / 10 : ℝ) * (A 2).totalWeight := by
    rw [obsOp_apply, roflinK_apply, roflinF_def, h_A2_w]
    change 40 - 1458 / L ≤ (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u2 - roflinYd‖ ^ 2 +
      (L / 2) * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u2⟫_ℝ ^ 2 + (1 / 10 : ℝ) * μ
    rw [norm_sub_sq_real, yd_sq_integral, hk2_sq]
    have h_sq_comp : 0 ≤ (L / 72) * (μ - 324 / L) ^ 2 := by positivity
    have h_quad : -(1458 / L) ≤ (L / 72) * μ ^ 2 - 9 * μ := by
      have hid : (L / 72) * μ ^ 2 - 9 * μ + 1458 / L = (L / 72) * (μ - 324 / L) ^ 2 := by
        field_simp [hL.ne']; ring
      linarith
    have h_u2_nn : 0 ≤ ‖VectorIntervalBV.toLp2 zero_lt_one u2‖ ^ 2 := sq_nonneg _
    linarith
  rw [auxResidual_def, auxResidual_def, h_aux1]
  linarith

/-- On `(roflinK, roflinF (10 ^ 10), 1 / 10)` starting from `ActiveSet.empty 1 1`:
- all problem and regularity assumptions hold (`roflinF_strictConvex`, `roflinF_contDiff`,
  `roflinF_hasLipschitzGrad`, `roflinF_locallyStronglyConvex`,
  `roflin_bvObjective_radiallyUnbounded`),
- `M₀ = 500` bounds `‖u‖` uniformly on the initial sublevel set `E_{u₁}`,
- `0 < ‖obsOp zero_lt_one roflinK‖ ≤ 2`,
- PDAJ never terminates finitely,
- yet for every valid sublevel bound `M₀ ∈ (0, 500]`, even after correcting `1 + qk` to
  `1 + q(k - 1)`, the missing-`L` rate bound at `k = 2` fails strictly (both with `r₁` and with
  `r₂` inside `q`). -/
theorem rate_missingL_false_at_two
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one roflinK (roflinF ((10 : ℝ) ^ 10)) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat) :
    let L : ℝ := (10 : ℝ) ^ 10
    let r₁ := auxResidual zero_lt_one roflinK (roflinF L) (1 / 10) (A 1) (c 1)
    let r₂ := auxResidual zero_lt_one roflinK (roflinF L) (1 / 10) (A 2) (c 2)
    let C_K := ‖obsOp zero_lt_one roflinK‖
    StrictConvexOn ℝ Set.univ (roflinF L) ∧
      ContDiff ℝ 1 (roflinF L) ∧
      HasLipschitzGrad (roflinF L) L ∧
      (∀ yBar : RoflinY, IsLocallyStronglyConvexAt (roflinF L) yBar Set.univ (1 / 2)) ∧
      IsRadiallyUnbounded (bvObjective zero_lt_one roflinK (roflinF L) (1 / 10)) ∧
      (∀ u : BVSpace 1 1,
        bvObjective zero_lt_one roflinK (roflinF L) (1 / 10) u ≤
          roflinF L (obsOp zero_lt_one roflinK ((A 1).iterate zero_lt_one (c 1))) +
            (1 / 10 : ℝ) * (A 1).totalWeight → ‖u‖ ≤ 500) ∧
      0 < C_K ∧ C_K ≤ 2 ∧
      (∀ m ≥ 1, ¬ IsBVMinimizer zero_lt_one roflinK (roflinF L) (1 / 10)
        ((A m).iterate zero_lt_one (c m))) ∧
      ∀ M₀ : ℝ, 0 < M₀ → M₀ ≤ 500 →
        let q₁ := (1 / 2 : ℝ) * min 1 (r₁ / (4 * C_K ^ 2 * M₀ ^ 2))
        let q₂ := (1 / 2 : ℝ) * min 1 (r₂ / (4 * C_K ^ 2 * M₀ ^ 2))
        r₁ / (1 + q₁ * ((2 - 1 : ℕ) : ℝ)) < r₂ ∧
          r₁ / (1 + q₂ * ((2 - 1 : ℕ) : ℝ)) < r₂ := by
  intro L r₁ r₂ C_K
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; norm_num
  have hL_pos : (0 : ℝ) < L := by linarith
  obtain ⟨_, _, h1_w, hu1, _⟩ := activeSet_one_zero_of_empty hL_pos hseq
  have h_aux1 : roflinF L (obsOp zero_lt_one roflinK ((A 1).iterate zero_lt_one (c 1))) +
      (1 / 10 : ℝ) * (A 1).totalWeight = 40 := by
    rw [hu1, h1_w, map_zero, roflinF_def]
    change (1 / 2 : ℝ) * ‖(0 : Lp _ 2 _) - roflinYd‖ ^ 2 + (L / 2) * (0 : ℝ) ^ 2 +
      (1 / 10 : ℝ) * 0 = 40
    rw [zero_sub, norm_neg, yd_sq_integral]; norm_num
  have hr₁_ge3 : 3 ≤ r₁ := by
    dsimp only [r₁]
    rw [auxResidual_def, h_aux1]
    linarith [roflin_bvMinVal_le hL_pos]
  have hr₂_ge : r₁ - 1458 / L ≤ r₂ := roflin_auxResidual_two_ge hL_pos hseq
  have hr₂_ge2 : 2 ≤ r₂ := by
    have : 1458 / L ≤ 1 := by dsimp [L]; norm_num
    linarith
  refine ⟨roflinF_strictConvex hL_pos, roflinF_contDiff L, roflinF_hasLipschitzGrad hL_ge1,
    fun yBar ↦ roflinF_locallyStronglyConvex hL_ge1 yBar,
    roflin_bvObjective_radiallyUnbounded hL_pos.le, fun u hu ↦ ?_,
    norm_obsOp_roflinK_pos, norm_obsOp_roflinK_le,
    fun m _ ↦ roflin_not_isBVMinimizer_of_activeSet hL_pos (A m) (c m),
    fun M₀ hM₀_pos hM₀_le ↦ ?_⟩
  · rw [h_aux1] at hu
    have hbd := roflin_sublevel_norm_le hL_pos.le 40 u hu
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 40)] at hbd
    linarith [roflinYd_norm_lt_nine]
  · intro q₁ q₂
    have hden_pos : 0 < 4 * C_K ^ 2 * M₀ ^ 2 :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos norm_obsOp_roflinK_pos))
        (sq_pos_of_pos hM₀_pos)
    have hden_le : 4 * C_K ^ 2 * M₀ ^ 2 ≤ 4 * (10 : ℝ) ^ 6 := by
      have hc2 : C_K ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) norm_obsOp_roflinK_le 2
        linarith
      have hm2 : M₀ ^ 2 ≤ 250000 := by
        have := pow_le_pow_left₀ hM₀_pos.le hM₀_le 2
        linarith
      nlinarith [sq_nonneg C_K, sq_nonneg M₀]
    have hq_fail : ∀ q : ℝ, (1 / (4 * (10 : ℝ) ^ 6)) ≤ q → q ≤ 1 / 2 →
        r₁ / (1 + q * ((2 - 1 : ℕ) : ℝ)) < r₂ := fun q hq_lo hq_hi ↦ by
      have h1q_pos : 0 < 1 + q := by linarith
      have hcast : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hcast, mul_one, div_lt_iff₀ h1q_pos]
      have h_step : 1458 / L * (1 + q) < r₁ * q := by
        have h1 : 1458 / L * (1 + q) ≤ 1458 / L * (3 / 2) := by
          have : 0 ≤ 1458 / L := by positivity
          nlinarith
        have h2 : 3 * (1 / (4 * (10 : ℝ) ^ 6)) ≤ r₁ * q := by
          nlinarith
        have h3 : 1458 / L * (3 / 2) < 3 * (1 / (4 * (10 : ℝ) ^ 6)) := by
          dsimp [L]; norm_num
        linarith
      nlinarith
    have hq₁_lo : 1 / (4 * (10 : ℝ) ^ 6) ≤ q₁ := by
      dsimp only [q₁]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_min (by norm_num : (1 / (2 * (10 : ℝ) ^ 6)) ≤ 1) ?_) (by norm_num))
      · norm_num
      · calc 1 / (2 * (10 : ℝ) ^ 6) ≤ 3 / (4 * (10 : ℝ) ^ 6) := by norm_num
          _ ≤ r₁ / (4 * (10 : ℝ) ^ 6) := div_le_div_of_nonneg_right hr₁_ge3 (by norm_num)
          _ ≤ r₁ / (4 * C_K ^ 2 * M₀ ^ 2) :=
              div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
    have hq₁_hi : q₁ ≤ 1 / 2 := by
      dsimp only [q₁]
      nlinarith [min_le_left (1 : ℝ) (r₁ / (4 * C_K ^ 2 * M₀ ^ 2))]
    have hq₂_lo : 1 / (4 * (10 : ℝ) ^ 6) ≤ q₂ := by
      dsimp only [q₂]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_min (by norm_num : (1 / (2 * (10 : ℝ) ^ 6)) ≤ 1) ?_) (by norm_num))
      · norm_num
      · calc 1 / (2 * (10 : ℝ) ^ 6) = 2 / (4 * (10 : ℝ) ^ 6) := by norm_num
          _ ≤ r₂ / (4 * (10 : ℝ) ^ 6) := div_le_div_of_nonneg_right hr₂_ge2 (by norm_num)
          _ ≤ r₂ / (4 * C_K ^ 2 * M₀ ^ 2) :=
              div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
    have hq₂_hi : q₂ ≤ 1 / 2 := by
      dsimp only [q₂]
      nlinarith [min_le_left (1 : ℝ) (r₂ / (4 * C_K ^ 2 * M₀ ^ 2))]
    exact ⟨hq_fail q₁ hq₁_lo hq₁_hi, hq_fail q₂ hq₂_lo hq₂_hi⟩

end RateCounterexample

/-! ### 3. Boundary-cutoff impossibility in Lemma 18 (`SuperfastBV.tex` L1071) -/

section ConvLocalizedCounterexample

theorem wit_isolated_boundary :
    IsIsolatedMaximizers zero_lt_one witK witF 1 witUBar witTBar 1 (1 / 2) := by
  rw [isIsolatedMaximizers_iff]
  refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr fun t ht ↦ ?_,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun t ht hnot ↦ ?_⟩
  · rw [witTBar_apply] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have ht_not := hnot 0
    rw [witTBar_apply] at ht_not
    have h_end : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · left; rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · right; rfl
        · exfalso; exact ht_not ⟨by linarith, by linarith⟩
    rcases h_end with rfl | rfl
    · rw [dualCurve_zero, norm_zero]; norm_num
    · rw [dualCurve_witUBar_eq (right_mem_Icc.mpr zero_le_one)]; norm_num

theorem wit_nondegenerate2_boundary :
    NondegenerateSourceAssump2 zero_lt_one witK witF 1 witUBar witTBar (1 / 2) 4 witKAdjInf := by
  rw [nondegenerateSourceAssump2_iff]
  refine ⟨by norm_num, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr fun t ht ↦ ?_,
    wit_hasAdjointLInfty⟩
  · exact (nondegenerateSourceAssump2_iff zero_lt_one witK witF 1 witUBar witTBar (1 / 4) 4
      witKAdjInf).mp wit_nondegenerate2 |>.2.1 0
  · have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rw [witTBar_apply] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [dualCurve_witUBar_eq ht01, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 4 * t * (1 - t) by nlinarith [ht01.1, ht01.2]), sq_abs,
      witTBar_apply]
    nlinarith

/-- `witUBar` satisfies `IsBVMinimizer`, `NondegenerateSourceAssump1`, `IsIsolatedMaximizers` with
`(σ, R) = (1, 1 / 2)`, and `NondegenerateSourceAssump2` with `(R, θ₀) = (1 / 2, 4)`, yet no
cutoff `χ ∈ C₀((0, 1); ℝ)` can equal `1` on the full open interval
`(witTBar 0 - 1 / 2, witTBar 0 + 1 / 2) = (0, 1)`. -/
theorem convlocalized_cutoff_impossible :
    IsBVMinimizer zero_lt_one witK witF 1 witUBar ∧
      NondegenerateSourceAssump1 zero_lt_one witK witF 1 witUBar witTBar ∧
      IsIsolatedMaximizers zero_lt_one witK witF 1 witUBar witTBar 1 (1 / 2) ∧
      NondegenerateSourceAssump2 zero_lt_one witK witF 1 witUBar witTBar (1 / 2) 4 witKAdjInf ∧
      ¬ ∃ χ : C₀(Ioo (0 : ℝ) 1, ℝ),
        ∀ t : Ioo (0 : ℝ) 1,
          (t : ℝ) ∈ Ioo ((witTBar 0 : ℝ) - 1 / 2) ((witTBar 0 : ℝ) + 1 / 2) → χ t = 1 := by
  refine ⟨witUBar_isBVMinimizer, wit_nondegenerate1, wit_isolated_boundary,
    wit_nondegenerate2_boundary, ?_⟩
  rintro ⟨χ, hχ⟩
  let x : ℕ → Ioo (0 : ℝ) 1 := fun k ↦
    ⟨1 / ((k : ℝ) + 2), by positivity, by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hx_cocomp : Tendsto x atTop (cocompact (Ioo (0 : ℝ) 1)) := by
    rw [tendsto_def]; intro s hs
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ ↦ hKs (by simp)
    obtain ⟨a, ha_mem, ha_min⟩ :=
      (hK.image continuous_subtype_val).exists_isMinOn (hKne.image Subtype.val) continuousOn_id
    obtain ⟨x₀, _, rfl⟩ := ha_mem
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt x₀.2.1
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ hKs fun hkK ↦ ?_⟩
    have hle : (x₀ : ℝ) ≤ 1 / ((k : ℝ) + 2) := ha_min (Set.mem_image_of_mem Subtype.val hkK)
    have h_lt : 1 / ((k : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
    linarith
  have h_lim0 : Tendsto (fun k ↦ χ (x k)) atTop (𝓝 (0 : ℝ)) :=
    (zero_at_infty χ).comp hx_cocomp
  have h_const1 : ∀ k : ℕ, χ (x k) = 1 := fun k ↦ by
    refine hχ (x k) ?_
    rw [witTBar_apply]
    exact ⟨by linarith [(x k).2.1], by linarith [(x k).2.2]⟩
  have h_lim1 : Tendsto (fun k ↦ χ (x k)) atTop (𝓝 (1 : ℝ)) := by simp [h_const1]
  have h01 := tendsto_nhds_unique h_lim0 h_lim1
  norm_num at h01

end ConvLocalizedCounterexample

/-! ### 4. Omitted mean-value term in Proposition 26 (`SuperfastBV.tex` L1349) -/

section ConvOfJumpHeightsCounterexample

/-- On `(witK, witUBar)`, for every `ε ∈ (0, 1 / 2)` with perturbed jump position
`t = 1 / 2 - ε ∈ (0, 1)`, unit jump `u_k = χ_t e₀`, and lumped iterate
`ũ_k = χ_{1/2} e₀ = witUBar`, we have
`‖K(ũ_k - u_k)‖_Y = √(ε² + ε⁴) > ε² = ‖calK(δ_t e₀ - δ_{1/2} e₀, 0)‖_Y`. -/
theorem prop_convofjumpheights_step_false {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    let ht : (1 / 2 - ε) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    let u_k : BVSpace 1 1 := VectorIntervalBV.jumpIndicator zero_lt_one ht witUnitVec
    let u_tilde : BVSpace 1 1 := witUBar
    ‖obsOp zero_lt_one witK (u_tilde - u_k)‖ = Real.sqrt (ε ^ 2 + ε ^ 4) ∧
      ‖calK zero_lt_one witK
        (VectorMeasure.bvDirac ⟨1 / 2 - ε, ht⟩ witUnitVec -
          VectorMeasure.bvDirac ⟨1 / 2, witHalfMem⟩ witUnitVec, 0)‖ = ε ^ 2 ∧
      ‖calK zero_lt_one witK
        (VectorMeasure.bvDirac ⟨1 / 2 - ε, ht⟩ witUnitVec -
          VectorMeasure.bvDirac ⟨1 / 2, witHalfMem⟩ witUnitVec, 0)‖ <
        ‖obsOp zero_lt_one witK (u_tilde - u_k)‖ := by
  intro ht u_k u_tilde
  have huk_obs : obsOp zero_lt_one witK u_k =
      WithLp.toLp 2 ![1 / 2 + ε, -(1 / 2 - ε) * (1 / 2 + ε)] := by
    have h1 := obsOp_witK_jumpIndicator ht 1
    rw [one_smul] at h1
    rw [show u_k = VectorIntervalBV.jumpIndicator zero_lt_one ht witUnitVec from rfl, h1]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hdiff_obs : obsOp zero_lt_one witK (u_tilde - u_k) =
      WithLp.toLp 2 ![-ε, -ε ^ 2] := by
    rw [map_sub, show u_tilde = witUBar from rfl, obsOp_witK_witUBar, huk_obs]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  have hlhs_sq : ‖obsOp zero_lt_one witK (u_tilde - u_k)‖ ^ 2 = ε ^ 2 + ε ^ 4 := by
    rw [hdiff_obs, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring
  have hlhs : ‖obsOp zero_lt_one witK (u_tilde - u_k)‖ = Real.sqrt (ε ^ 2 + ε ^ 4) := by
    rw [← hlhs_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcalK_dirac : ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1),
      calK zero_lt_one witK (VectorMeasure.bvDirac ⟨t₀, ht₀⟩ witUnitVec, 0) =
        WithLp.toLp 2 ![0, -t₀ * (1 - t₀)] := fun t₀ ht₀ ↦ by
    rw [calK_apply, VectorIntervalBV.operatorB_bvDirac_zero zero_lt_one ht₀ witUnitVec,
      map_sub, sub_zero, div_one]
    have hj := obsOp_witK_jumpIndicator ht₀ 1
    rw [one_smul] at hj
    rw [hj, obsOp_witK_constBV]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, PiLp.smul_apply,
        smul_eq_mul, witUnitVec_apply, mul_one]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  let δt : BVMeas 1 1 := VectorMeasure.bvDirac ⟨1 / 2 - ε, ht⟩ witUnitVec
  let δh : BVMeas 1 1 := VectorMeasure.bvDirac ⟨1 / 2, witHalfMem⟩ witUnitVec
  have hrhs_vec : calK zero_lt_one witK (δt - δh, 0) = WithLp.toLp 2 ![0, ε ^ 2] := by
    have hp : (δt - δh, (0 : EuclideanSpace ℝ (Fin 1))) = (δt, 0) - (δh, 0) :=
      Prod.ext rfl (sub_self _).symm
    rw [hp, map_sub, hcalK_dirac _ ht, hcalK_dirac _ witHalfMem]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  have hrhs_sq : ‖calK zero_lt_one witK (δt - δh, 0)‖ ^ 2 = (ε ^ 2) ^ 2 := by
    rw [hrhs_vec, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hrhs : ‖calK zero_lt_one witK (δt - δh, 0)‖ = ε ^ 2 := by
    have hnn : 0 ≤ ε ^ 2 := sq_nonneg ε
    rw [← Real.sqrt_sq hnn, ← hrhs_sq, Real.sqrt_sq (norm_nonneg _)]
  have hlt : ε ^ 2 < Real.sqrt (ε ^ 2 + ε ^ 4) := by
    have hsq_lt : (ε ^ 2) ^ 2 < ε ^ 2 + ε ^ 4 := by
      have : 0 < ε ^ 2 := sq_pos_of_pos hε.1
      nlinarith
    calc ε ^ 2 = Real.sqrt ((ε ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg ε)).symm
      _ < Real.sqrt (ε ^ 2 + ε ^ 4) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact hlt⟩

end ConvOfJumpHeightsCounterexample

end Papers.arxiv_2106_00633

end
