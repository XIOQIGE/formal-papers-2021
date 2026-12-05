module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.NonlinearLocalBounds

/-!
# Picard Difference Metric and Contraction Estimates

Picard difference energy `picardDiffEnergy`, Lipschitz stability bounds in $L^2_t L^2$ for
`stripReynoldsStress` and $L^1_t L^2$ for `stripTotalNonlinearForcing`, and the two-parameter
and one-step Picard contraction bounds on $[0, T]$ for $T \le \mathrm{contractionStepBound}$
under standard Lean axioms (`arXiv:2108.11602`).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter

/-! ### 4. Picard Difference Metric and Contraction Estimate -/

/-- Supremum of $L^2$ norms on $[0, T]$ plus scaled $L^2_t \dot{H}^1$ norm. -/
def picardDiffEnergy (ν T : ℝ) (v : ℝ → StripL2) : ℝ :=
  (⨆ t ∈ Set.Icc 0 T, ‖v t‖) + Real.sqrt (ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ))

/-- Definitional formula for `picardDiffEnergy`. -/
lemma picardDiffEnergy_def (ν T : ℝ) (v : ℝ → StripL2) :
    picardDiffEnergy ν T v =
      (⨆ t ∈ Set.Icc 0 T, ‖v t‖) +
        Real.sqrt (ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ)) := by rfl

private lemma bddAbove_supIcc {T : ℝ} {v : ℝ → StripL2} (hv : ContinuousOn v (Set.Icc 0 T)) :
    BddAbove (Set.range fun t : ℝ ↦ ⨆ (_ : t ∈ Set.Icc 0 T), ‖v t‖) := by
  by_cases hne : (Set.Icc (0 : ℝ) T).Nonempty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    refine ⟨max C 0, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only; by_cases ht : t ∈ Set.Icc 0 T
    · have : Nonempty (t ∈ Set.Icc 0 T) := ⟨ht⟩; rw [ciSup_const]; exact (hC t ht).trans
        (le_max_left _ _)
    · have : IsEmpty (t ∈ Set.Icc 0 T) := ⟨ht⟩; rw [Real.iSup_of_isEmpty]; exact le_max_right _ _
  · refine ⟨0, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only
    have : IsEmpty (t ∈ Set.Icc 0 T) := ⟨fun h ↦ hne ⟨t, h⟩⟩; rw [Real.iSup_of_isEmpty]

/-- Pointwise norm bound on $[0, T]$ by the supremum over $[0, T]$. -/
lemma norm_le_supIcc {T : ℝ} {v : ℝ → StripL2} (hv : ContinuousOn v (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖v t‖ ≤ ⨆ s ∈ Set.Icc 0 T, ‖v s‖ := by
  have : Nonempty (t ∈ Set.Icc 0 T) := ⟨ht⟩
  exact (ciSup_const (a := ‖v t‖)).symm.le.trans (le_ciSup (bddAbove_supIcc hv) t)

/-- Upper bound on the supremum norm over $[0, T]$. -/
lemma supIcc_le {T C : ℝ} (hC : 0 ≤ C) {v : ℝ → StripL2}
    (hv : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ C) : (⨆ t ∈ Set.Icc 0 T, ‖v t‖) ≤ C :=
  ciSup_le fun t ↦ if ht : t ∈ Set.Icc 0 T then
    let _ : Nonempty (t ∈ Set.Icc 0 T) := ⟨ht⟩; by rw [ciSup_const]; exact hv t ht
  else let _ : IsEmpty (t ∈ Set.Icc 0 T) := ⟨ht⟩; by rw [Real.iSup_of_isEmpty]; exact hC

/-- Nonnegativity of the supremum norm over $[0, T]$ when $T \ge 0$. -/
lemma supIcc_nonneg {T : ℝ} (hT : 0 ≤ T) {v : ℝ → StripL2}
    (hv : ContinuousOn v (Set.Icc 0 T)) : 0 ≤ ⨆ t ∈ Set.Icc 0 T, ‖v t‖ :=
  (norm_nonneg (v 0)).trans (norm_le_supIcc hv ⟨le_rfl, hT⟩)

/-- Bound on the $L^2_t \dot{H}^1$ norm by $\nu^{-1/2} \mathrm{picardDiffEnergy}$. -/
lemma sqrt_grad_le_picardDiffEnergy {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {v : ℝ → StripL2} (hv : ContinuousOn v (Set.Icc 0 T)) :
    Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ)) ≤
      ν ^ (-(1 : ℝ) / 2) * picardDiffEnergy ν T v := by
  have h1 : Real.sqrt (ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ)) ≤ picardDiffEnergy ν T v :=
    le_add_of_nonneg_left (supIcc_nonneg hT hv)
  rw [show Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ)) =
      ν ^ (-(1 : ℝ) / 2) * Real.sqrt (ν * ∫ τ in (0 : ℝ)..T, stripGradNormSq (v τ)) by
    rw [Real.sqrt_mul hν.le, ← mul_assoc, Real.sqrt_eq_rpow ν, ← Real.rpow_add hν,
      show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul]]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hν.le _)

/-- Coefficient for the $L^2_t$ Reynolds-stress difference bound. -/
def reynoldsDiffCoeff (ν R_ω R_H : ℝ) : ℝ :=
  Real.sqrt 2 * biotSavartLinftyConst *
    (R_ω * ν ^ (-(1 : ℝ) / 8) + R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4))

/-- Definitional formula for `reynoldsDiffCoeff`. -/
lemma reynoldsDiffCoeff_def (ν R_ω R_H : ℝ) :
    reynoldsDiffCoeff ν R_ω R_H = Real.sqrt 2 * biotSavartLinftyConst *
      (R_ω * ν ^ (-(1 : ℝ) / 8) + R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4)) := by rfl

/-- Nonnegativity of `reynoldsDiffCoeff`. -/
lemma reynoldsDiffCoeff_nonneg {ν R_ω R_H : ℝ} (hν : 0 < ν) (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) : 0 ≤ reynoldsDiffCoeff ν R_ω R_H := by
  have := biotSavartLinftyConst_pos.le; dsimp only [reynoldsDiffCoeff]; positivity

/-- Coefficient for the $L^1_t$ nonlinear forcing difference bound (bounded away from zero). -/
def contractionCoeff (ν R_ω R_H R_u : ℝ) : ℝ :=
  let cU := (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H
  Real.sqrt ((2 * Real.pi)⁻¹ * cU) * R_H +
    Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * ν ^ (-(1 : ℝ) / 2) +
    biotSavartLinftyConst * ν ^ (-(1 : ℝ) / 8) * R_H +
    biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 2) + 1

/-- Definitional formula for `contractionCoeff`. -/
lemma contractionCoeff_def (ν R_ω R_H R_u : ℝ) :
    contractionCoeff ν R_ω R_H R_u =
      let cU := (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H
      Real.sqrt ((2 * Real.pi)⁻¹ * cU) * R_H +
        Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * ν ^ (-(1 : ℝ) / 2) +
        biotSavartLinftyConst * ν ^ (-(1 : ℝ) / 8) * R_H +
        biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) *
          ν ^ (-(1 : ℝ) / 2) + 1 := by rfl

/-- Strict positivity of `contractionCoeff`. -/
lemma contractionCoeff_pos {ν R_ω R_H R_u : ℝ} (hν : 0 < ν) (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) : 0 < contractionCoeff ν R_ω R_H R_u := by
  have := biotSavartLinftyConst_pos.le; have := reynoldsDiffCoeff_nonneg hν hRω hRH
  dsimp only [contractionCoeff]; positivity

private lemma contractionCoeff_parts {ν R_ω R_H R_u : ℝ} (hν : 0 < ν) (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) :
    let cU := (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H
    Real.sqrt ((2 * Real.pi)⁻¹ * cU) * R_H ≤ contractionCoeff ν R_ω R_H R_u ∧
    Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * ν ^ (-(1 : ℝ) / 2) ≤
      contractionCoeff ν R_ω R_H R_u ∧
    biotSavartLinftyConst * ν ^ (-(1 : ℝ) / 8) * R_H + biotSavartLinftyConst *
      R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 2) ≤
        contractionCoeff ν R_ω R_H R_u := by
  have := biotSavartLinftyConst_pos.le; have := reynoldsDiffCoeff_nonneg hν hRω hRH
  have h1 : 0 ≤ Real.sqrt ((2 * Real.pi)⁻¹ * ((2 * ν) ^ (-(1 : ℝ) / 2) *
      reynoldsDiffCoeff ν R_ω R_H)) * R_H := by positivity
  have h2 : 0 ≤ Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * ν ^ (-(1 : ℝ) / 2) := by positivity
  have h3 : 0 ≤ biotSavartLinftyConst * ν ^ (-(1 : ℝ) / 8) * R_H := by positivity
  have h4 : 0 ≤ biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) *
      ν ^ (-(1 : ℝ) / 2) := by positivity
  dsimp only [contractionCoeff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit local step-size threshold guaranteeing Picard contraction factor $\le 1/2$. -/
def contractionStepBound (ν R_ω R_H R_u : ℝ) : ℝ :=
  min 1 ((18 * contractionCoeff ν R_ω R_H R_u) ^ (-(8 : ℝ) / 3))

/-- Definitional formula for `contractionStepBound`. -/
lemma contractionStepBound_def (ν R_ω R_H R_u : ℝ) :
    contractionStepBound ν R_ω R_H R_u =
      min 1 ((18 * contractionCoeff ν R_ω R_H R_u) ^ (-(8 : ℝ) / 3)) := by rfl

/-- Positivity of `contractionStepBound` for all $\nu > 0$ and $R_\omega, R_H \ge 0$. -/
theorem contractionStepBound_pos {ν : ℝ} (hν : 0 < ν) {R_ω R_H : ℝ} (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) (R_u : ℝ) : 0 < contractionStepBound ν R_ω R_H R_u :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos (mul_pos (by norm_num)
    (contractionCoeff_pos hν hRω hRH)) _)

private lemma stripGradNormSq_sub_integrable {T : ℝ} {ω₁ ω₂ : ℝ → StripL2}
    (hω₁_m : AEStronglyMeasurable ω₁ (volume.restrict (Set.Ioc 0 T)))
    (hω₂_m : AEStronglyMeasurable ω₂ (volume.restrict (Set.Ioc 0 T)))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume) :
    IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ - ω₂ τ)) (Set.Ioc 0 T) volume := by
  have hh := hω₁_h1.mp (hω₂_h1.mono fun _ h2 h1 ↦ memStripH1_sub h1 h2)
  have hm : AEStronglyMeasurable (fun τ ↦ stripGradNormSq (ω₁ τ - ω₂ τ))
      (volume.restrict (Set.Ioc 0 T)) :=
    (((aestronglyMeasurable_stripPartialX_comp (hω₁_m.sub hω₂_m) (hh.mono fun _ h ↦
      memStripH1x_of_memStripH1 h)).norm.pow 2).add ((aestronglyMeasurable_stripPartialY_comp
      (hω₁_m.sub hω₂_m) hh).norm.pow 2)).congr (.of_forall fun τ ↦ (stripGradNormSq_def _).symm)
  refine ((hg₁.add hg₂).const_mul 2).mono' hm ?_
  filter_upwards [hω₁_h1, hω₂_h1] with τ h1 h2; dsimp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (stripGradNormSq_nonneg _), stripGradNormSq_def, stripGradNormSq_def,
    stripGradNormSq_def, stripPartialX_sub (memStripH1x_of_memStripH1 h1)
      (memStripH1x_of_memStripH1 h2), stripPartialY_sub h1 h2]
  have h2sq : ∀ a b : StripL2, ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg a) (norm_nonneg b))).mpr (norm_sub_le a b)]
  linarith [h2sq (stripPartialX (ω₁ τ)) (stripPartialX (ω₂ τ)),
    h2sq (stripPartialY (ω₁ τ)) (stripPartialY (ω₂ τ))]

/-- $L^2_t([0, T]; L^2)$ Lipschitz stability bound for `stripReynoldsStress`. -/
theorem reynoldsStress_sub_integral_sq_le {ν T R_ω R_H : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) {ω₁ ω₂ : ℝ → StripL2}
    (hω₁_cont : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂_cont : ContinuousOn ω₂ (Set.Icc 0 T))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₁_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₁ τ‖ ≤ R_ω) (hω₂_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₂ τ‖ ≤ R_ω)
    (hg₂_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₂ τ)) ≤ R_H) :
    MemLp (fun τ ↦ stripReynoldsStress (ω₁ τ) - stripReynoldsStress (ω₂ τ)) 2
        (volume.restrict (Set.Ioc 0 T)) ∧
      Real.sqrt (∫ τ in (0 : ℝ)..T, ‖stripReynoldsStress (ω₁ τ) - stripReynoldsStress (ω₂ τ)‖ ^ 2) ≤
        reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) *
          picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ) := by
  let μ := volume.restrict (Set.Ioc 0 T); let dω : ℝ → StripL2 := fun τ ↦ ω₁ τ - ω₂ τ
  let E := picardDiffEnergy ν T dω; let g := stripGradNormSq; let R := stripReynoldsStress
  have hω₁_m := aemeas_of_cont hω₁_cont; have hω₂_m := aemeas_of_cont hω₂_cont
  have hgd_int := stripGradNormSq_sub_integrable hω₁_m hω₂_m hω₁_h1 hω₂_h1 hg₁ hg₂
  have hE_nn : 0 ≤ E := add_nonneg (supIcc_nonneg hT (hω₁_cont.sub hω₂_cont)) (Real.sqrt_nonneg _)
  have hD0 : ∀ τ ∈ Set.Icc 0 T, ‖dω τ‖ ≤ E := fun τ hτ ↦
    (norm_le_supIcc (hω₁_cont.sub hω₂_cont) hτ).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hm1 := (memLp_reynoldsStress_and_integral_sq_le hT hRω (Real.sqrt_nonneg _) hω₁_m hω₁_h1 hg₁
    (ae_bd_Ioc hω₁_bd) le_rfl).1
  have hm2 := (memLp_reynoldsStress_and_integral_sq_le hT hRω hRH hω₂_m hω₂_h1 hg₂
    (ae_bd_Ioc hω₂_bd) hg₂_bd).1
  refine ⟨hm1.sub hm2, ?_⟩
  let A := biotSavartLinftyConst * R_ω * E ^ ((3 : ℝ) / 4)
  let B := biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * E
  have hpt : ∀ᵐ τ ∂μ, ‖R (ω₁ τ) - R (ω₂ τ)‖ ^ 2 ≤
      2 * A ^ 2 * g (dω τ) ^ ((1 : ℝ) / 4) + 2 * B ^ 2 * g (ω₂ τ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω₁_h1, hω₂_h1] with τ hτ h1 h2
    have hnorm_le : ‖R (ω₁ τ) - R (ω₂ τ)‖ ≤
        A * g (dω τ) ^ ((1 : ℝ) / 8) + B * g (ω₂ τ) ^ ((1 : ℝ) / 8) :=
      (norm_stripReynoldsStress_sub_le (vel_ne_top h1) (vel_ne_top h2)).trans (add_le_add
        ((mul_le_mul (stripPairLinfty_vel_le hE_nn (memStripH1_sub h1 h2) (hD0 τ ⟨hτ.1.le, hτ.2⟩))
          ((norm_projNonzeroL2_apply_le _).trans (hω₁_bd τ ⟨hτ.1.le, hτ.2⟩)) (norm_nonneg _)
          (mul_nonneg (mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg hE_nn _))
            (Real.rpow_nonneg (stripGradNormSq_nonneg _) _))).trans_eq (by dsimp only [A, g]; ring))
        ((mul_le_mul (stripPairLinfty_vel_le hRω h2 (hω₂_bd τ ⟨hτ.1.le, hτ.2⟩))
          ((norm_projNonzeroL2_apply_le _).trans (hD0 τ ⟨hτ.1.le, hτ.2⟩)) (norm_nonneg _)
          (mul_nonneg (mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg hRω _))
            (Real.rpow_nonneg (stripGradNormSq_nonneg _) _))).trans_eq
              (by dsimp only [B, g]; ring)))
    have hsq_ineq : (A * g (dω τ) ^ ((1 : ℝ) / 8) + B * g (ω₂ τ) ^ ((1 : ℝ) / 8)) ^ 2 ≤
        2 * A ^ 2 * (g (dω τ) ^ ((1 : ℝ) / 8)) ^ 2 + 2 * B ^ 2 * (g (ω₂ τ) ^ ((1 : ℝ) / 8)) ^ 2 :=
      by nlinarith [sq_nonneg (A * g (dω τ) ^ ((1 : ℝ) / 8) - B * g (ω₂ τ) ^ ((1 : ℝ) / 8))]
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hsq_ineq.trans_eq ?_)
    rw [← Real.rpow_natCast (g (dω τ) ^ _) 2, ← Real.rpow_mul (stripGradNormSq_nonneg _),
      ← Real.rpow_natCast (g (ω₂ τ) ^ _) 2, ← Real.rpow_mul (stripGradNormSq_nonneg _),
      show ((1 : ℝ) / 8) * ((2 : ℕ) : ℝ) = 1 / 4 by norm_num]
  obtain ⟨hd_i, hd_l⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hT (by positivity : 0 ≤ ν ^ (-(1 : ℝ) / 2) * E)
    (fun τ ↦ stripGradNormSq_nonneg (dω τ)) hgd_int
    (sqrt_grad_le_picardDiffEnergy hν hT (hω₁_cont.sub hω₂_cont))
  obtain ⟨h2_i, h2_l⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω₂ τ)) hg₂ hg₂_bd
  have hint_mono : ∫ τ in (0 : ℝ)..T, ‖R (ω₁ τ) - R (ω₂ τ)‖ ^ 2 ≤
      2 * A ^ 2 * (∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 4)) +
        2 * B ^ 2 * (∫ τ in (0 : ℝ)..T, g (ω₂ τ) ^ ((1 : ℝ) / 4)) := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd_i.const_mul _) (h2_i.const_mul _)]
    exact integral_mono_ae (hm1.sub hm2).norm.integrable_sq
      ((hd_i.const_mul _).add (h2_i.const_mul _)) hpt
  let a₁ := biotSavartLinftyConst * R_ω * ν ^ (-(1 : ℝ) / 8)
  let b₁ := biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4)
  have h14_d : 2 * A ^ 2 * ∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 4) ≤
      2 * T ^ ((3 : ℝ) / 4) * a₁ ^ 2 * E ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hd_l (by positivity)).trans_eq ?_; dsimp only [A, a₁]
    rw [mul_pow, mul_pow, mul_pow (biotSavartLinftyConst * R_ω), mul_pow biotSavartLinftyConst R_ω,
      Real.mul_rpow (Real.rpow_nonneg hν.le _) hE_nn, ← Real.rpow_natCast (E ^ ((3 : ℝ) / 4)) 2,
      ← Real.rpow_mul hE_nn, Nat.cast_ofNat, ← Real.rpow_mul hν.le,
      ← Real.rpow_natCast (ν ^ (-(1 : ℝ) / 8)) 2, ← Real.rpow_mul hν.le, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show -(1 : ℝ) / 2 * (2 * (1 / 4)) = -(1 : ℝ) / 4
      by norm_num, show -(1 : ℝ) / 8 * 2 = -(1 : ℝ) / 4 by norm_num]
    have hE2 : E ^ ((3 : ℝ) / 4 * 2) * E ^ (2 * ((1 : ℝ) / 4)) = E ^ 2 := by
      rw [← Real.rpow_add' hE_nn (by norm_num)]; norm_num
    linear_combination (2 * T ^ ((3 : ℝ) / 4) * biotSavartLinftyConst ^ 2 * R_ω ^ 2 *
      ν ^ (-(1 : ℝ) / 4)) * hE2
  have h14_2 : 2 * B ^ 2 * ∫ τ in (0 : ℝ)..T, g (ω₂ τ) ^ ((1 : ℝ) / 4) ≤
      2 * T ^ ((3 : ℝ) / 4) * b₁ ^ 2 * E ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h2_l (by positivity)).trans_eq ?_; dsimp only [B, b₁]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (R_ω ^ ((3 : ℝ) / 4)) 2,
      ← Real.rpow_mul hRω, ← Real.rpow_natCast (R_H ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hRH]
    norm_num; ring
  have := biotSavartLinftyConst_pos.le; have ha₁ : 0 ≤ a₁ := by positivity
  have hb₁ : 0 ≤ b₁ := by positivity
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg (reynoldsDiffCoeff_nonneg hν hRω hRH)
    (Real.rpow_nonneg hT _)) hE_nn, ?_⟩
  have hsum_bd : ∫ τ in (0 : ℝ)..T, ‖R (ω₁ τ) - R (ω₂ τ)‖ ^ 2 ≤
      2 * T ^ ((3 : ℝ) / 4) * (a₁ ^ 2 + b₁ ^ 2) * E ^ 2 := by linarith [hint_mono, h14_d, h14_2]
  have hsq_sum : a₁ ^ 2 + b₁ ^ 2 ≤ (a₁ + b₁) ^ 2 := by nlinarith
  refine hsum_bd.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_sum
    (by positivity)) (sq_nonneg E)).trans_eq ?_)
  rw [show reynoldsDiffCoeff ν R_ω R_H = Real.sqrt 2 * (a₁ + b₁) by
      dsimp only [reynoldsDiffCoeff, a₁, b₁]; ring, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, ← Real.rpow_natCast (T ^ ((3 : ℝ) / 8)) 2,
    ← Real.rpow_mul hT, show ((3 : ℝ) / 8) * ((2 : ℕ) : ℝ) = 3 / 4 by norm_num]; ring

/-- $L^1_t([0, T]; L^2)$ Lipschitz stability bound for `stripTotalNonlinearForcing`. -/
theorem forcing_sub_integral_le {ν T R_ω R_H R_u E_u : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) (hRu : 0 ≤ R_u) (hEu : 0 ≤ E_u) {ω₁ ω₂ u₁ u₂ : ℝ → StripL2}
    (hω₁_cont : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂_cont : ContinuousOn ω₂ (Set.Icc 0 T))
    (hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Set.Ioc 0 T)))
    (hu₂_meas : AEStronglyMeasurable u₂ (volume.restrict (Set.Ioc 0 T)))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hu₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₁ τ) = 0 ∧ MemStripH1 (u₁ τ))
    (hu₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₂ τ) = 0 ∧
      MemStripH1 (u₂ τ) ∧ ‖u₂ τ‖ ≤ R_u ∧ ‖stripPartialY (u₂ τ)‖ ≤ R_ω)
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₂_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₂ τ‖ ≤ R_ω)
    (hg₁_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₁ τ)) ≤ R_H)
    (hg₂_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₂ τ)) ≤ R_H)
    (hdu_l2 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖u₁ τ - u₂ τ‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) * E_u)
    (hdu_dy : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖stripPartialY (u₁ τ - u₂ τ)‖ ≤
      picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)) :
    IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ) -
        stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) (Set.Ioc 0 T) volume ∧
      ∫ τ in (0 : ℝ)..T, ‖stripTotalNonlinearForcing (u₁ τ) (ω₁ τ) -
          stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)‖ ≤ contractionCoeff ν R_ω R_H R_u *
        (T ^ ((11 : ℝ) / 16) * ((E_u + picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)) / 2) +
          (T ^ ((3 : ℝ) / 8) + T ^ ((1 : ℝ) / 2)) *
            picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)) := by
  let μ := volume.restrict (Set.Ioc 0 T); let dω : ℝ → StripL2 := fun τ ↦ ω₁ τ - ω₂ τ
  let E := picardDiffEnergy ν T dω; let g := stripGradNormSq
  let F := stripTotalNonlinearForcing
  have hω₁_m := aemeas_of_cont hω₁_cont; have hω₂_m := aemeas_of_cont hω₂_cont
  have hgd_int := stripGradNormSq_sub_integrable hω₁_m hω₂_m hω₁_h1 hω₂_h1 hg₁ hg₂
  have hE_nn : 0 ≤ E := add_nonneg (supIcc_nonneg hT (hω₁_cont.sub hω₂_cont)) (Real.sqrt_nonneg _)
  have hD0 : ∀ τ ∈ Set.Icc 0 T, ‖dω τ‖ ≤ E := fun τ hτ ↦
    (norm_le_supIcc (hω₁_cont.sub hω₂_cont) hτ).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hDH := sqrt_grad_le_picardDiffEnergy hν hT (hω₁_cont.sub hω₂_cont)
  have hF_meas := (aestronglyMeasurable_stripTotalNonlinearForcing_comp hu₁_meas hω₁_m hu₁_h1
    hω₁_h1).sub (aestronglyMeasurable_stripTotalNonlinearForcing_comp hu₂_meas hω₂_m
    (hu₂_h1.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hω₂_h1)
  let cU := (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H
  let hc1 := Real.sqrt ((2 * Real.pi)⁻¹ * cU); let hc2 := Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω)
  let k₁ := hc1 * T ^ ((3 : ℝ) / 16) * Real.sqrt (E_u * E)
  let k₃ := biotSavartLinftyConst * E ^ ((3 : ℝ) / 4); let k₄ :=
    biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4)
  let f₁ : ℝ → ℝ := fun τ ↦ k₁ * g (ω₁ τ) ^ ((1 : ℝ) / 2)
  let f₂ : ℝ → ℝ := fun τ ↦ hc2 * g (dω τ) ^ ((1 : ℝ) / 2)
  let f₃ : ℝ → ℝ := fun τ ↦ k₃ * (g (dω τ) ^ ((1 : ℝ) / 8) * g (ω₁ τ) ^ ((1 : ℝ) / 2))
  let f₄ : ℝ → ℝ := fun τ ↦ k₄ * (g (ω₂ τ) ^ ((1 : ℝ) / 8) * g (dω τ) ^ ((1 : ℝ) / 2))
  have hpt : ∀ᵐ τ ∂μ, ‖F (u₁ τ) (ω₁ τ) - F (u₂ τ) (ω₂ τ)‖ ≤ ((f₁ + f₂) + (f₃ + f₄)) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hω₁_h1, hω₂_h1, hu₁_h1, hu₂_h1,
      hdu_l2, hdu_dy] with τ hτ h1 h2 hu1 hu2 hdu_l2' hdu_dy'
    have hdu_ag : (eLpNorm (u₁ τ - u₂ τ) ⊤ volume).toReal ≤ k₁ := by
      refine le_of_sq_le_sq ((eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero (by
        rw [map_sub, hu1.1, hu2.1, sub_zero]) (memStripH1_sub hu1.2 hu2.2.1)).trans ?_)
        (by positivity)
      have hcU_nn := mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * ν) (-(1 : ℝ) / 2))
        (reynoldsDiffCoeff_nonneg hν hRω hRH)
      dsimp only [k₁, hc1]; rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hcU_nn),
        Real.sq_sqrt (mul_nonneg hEu hE_nn), ← Real.rpow_natCast (T ^ ((3 : ℝ) / 16)) 2,
        ← Real.rpow_mul hT, show ((3 : ℝ) / 16) * ((2 : ℕ) : ℝ) = 3 / 8 by norm_num]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hdu_l2' (by positivity)) hdu_dy'
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [E, cU]; ring)
    have ht1 := mul_le_mul hdu_ag (norm_stripPartialX_projNonzeroL2_le_rpow (ω₁ τ))
      (norm_nonneg _) (by positivity)
    have ht2 := mul_le_mul (eLpNorm_shear_le_agmon hRu hu2.1 hu2.2.1 hu2.2.2.1 hu2.2.2.2)
      (norm_stripPartialX_projNonzeroL2_le_rpow (dω τ)) (norm_nonneg _) (Real.sqrt_nonneg _)
    have ht3 := mul_le_mul (stripPairLinfty_vel_le hE_nn (memStripH1_sub h1 h2)
      (hD0 τ ⟨hτ.1.le, hτ.2⟩)) (by rw [Real.sqrt_eq_rpow] : Real.sqrt (g (ω₁ τ)) ≤
        g (ω₁ τ) ^ ((1 : ℝ) / 2)) (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg
        biotSavartLinftyConst_pos.le (Real.rpow_nonneg hE_nn _))
        (Real.rpow_nonneg (stripGradNormSq_nonneg _) _))
    have ht4 := mul_le_mul (stripPairLinfty_vel_le hRω h2 (hω₂_bd τ ⟨hτ.1.le, hτ.2⟩))
      (by rw [Real.sqrt_eq_rpow] : Real.sqrt (g (dω τ)) ≤ g (dω τ) ^ ((1 : ℝ) / 2))
      (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg biotSavartLinftyConst_pos.le
        (Real.rpow_nonneg hRω _)) (Real.rpow_nonneg (stripGradNormSq_nonneg _) _))
    refine (norm_stripTotalNonlinearForcing_sub_le
      (eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hu1.1 hu1.2)
      (eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hu2.1 hu2.2.1) h1 h2).trans ?_
    dsimp only [Pi.add_apply, f₁, f₂, f₃, f₄, k₃, k₄, hc2, g]; linarith
  obtain ⟨hi1, hl1⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω₁ τ)) hg₁ hg₁_bd
  obtain ⟨hi2, hl2⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hT (by positivity : 0 ≤ ν ^ (-(1 : ℝ) / 2) * E)
    (fun τ ↦ stripGradNormSq_nonneg (dω τ)) hgd_int hDH
  obtain ⟨hi3, hl3⟩ := integral_eighth_half_le_of_sqrt hT
    (by positivity : 0 ≤ ν ^ (-(1 : ℝ) / 2) * E) hRH (fun τ ↦ stripGradNormSq_nonneg (dω τ))
    (fun τ ↦ stripGradNormSq_nonneg (ω₁ τ)) hgd_int hg₁ hDH hg₁_bd
  obtain ⟨hi4, hl4⟩ := integral_eighth_half_le_of_sqrt hT hRH
    (by positivity : 0 ≤ ν ^ (-(1 : ℝ) / 2) * E) (fun τ ↦ stripGradNormSq_nonneg (ω₂ τ))
    (fun τ ↦ stripGradNormSq_nonneg (dω τ)) hg₂ hgd_int hg₂_bd hDH
  have hmaj : Integrable ((f₁ + f₂) + (f₃ + f₄)) μ :=
    ((hi1.const_mul _).add (hi2.const_mul _)).add ((hi3.const_mul _).add (hi4.const_mul _))
  have htot := hmaj.mono' hF_meas hpt; refine ⟨htot, ?_⟩
  have hmono : ∫ τ in (0 : ℝ)..T, ‖F (u₁ τ) (ω₁ τ) - F (u₂ τ) (ω₂ τ)‖ ≤
      k₁ * (∫ τ in (0 : ℝ)..T, g (ω₁ τ) ^ ((1 : ℝ) / 2)) +
        hc2 * (∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 2)) +
        (k₃ * (∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 8) * g (ω₁ τ) ^ ((1 : ℝ) / 2)) +
          k₄ * (∫ τ in (0 : ℝ)..T, g (ω₂ τ) ^ ((1 : ℝ) / 8) * g (dω τ) ^ ((1 : ℝ) / 2))) := by
    rw [intervalIntegral.integral_of_le hT]
    refine (integral_mono_ae htot.norm hmaj hpt).trans_eq ((integral_add ((hi1.const_mul _).add
      (hi2.const_mul _)) ((hi3.const_mul _).add (hi4.const_mul _))).trans (by
      dsimp only [Pi.add_apply]
      rw [integral_add (hi1.const_mul k₁) (hi2.const_mul hc2),
        integral_add (hi3.const_mul k₃) (hi4.const_mul k₄)]
      simp_rw [integral_const_mul, ← intervalIntegral.integral_of_le hT]; rfl))
  have ham : Real.sqrt (E_u * E) ≤ (E_u + E) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (E_u - E)]⟩
  have hb1 : k₁ * (∫ τ in (0 : ℝ)..T, g (ω₁ τ) ^ ((1 : ℝ) / 2)) ≤
      (hc1 * R_H) * (T ^ ((11 : ℝ) / 16) * ((E_u + E) / 2)) := by
    have h1 : k₁ * (∫ τ in (0 : ℝ)..T, g (ω₁ τ) ^ ((1 : ℝ) / 2)) ≤ (hc1 * T ^ ((3 : ℝ) / 16) *
        ((E_u + E) / 2)) * (T ^ (1 - (1 : ℝ) / 2) * R_H ^ (2 * ((1 : ℝ) / 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ham (by positivity)) hl1
        (intervalIntegral.integral_nonneg hT fun _ _ ↦
          Real.rpow_nonneg (stripGradNormSq_nonneg _) _) (by positivity)
    have hT11 : T ^ ((3 : ℝ) / 16) * T ^ ((1 : ℝ) / 2) = T ^ ((11 : ℝ) / 16) := by
      rw [← Real.rpow_add' hT (by norm_num)]; norm_num
    refine h1.trans_eq ?_; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    linear_combination (hc1 * R_H * ((E_u + E) / 2)) * hT11
  have hb2 : hc2 * (∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 2)) ≤
      (hc2 * ν ^ (-(1 : ℝ) / 2)) * (T ^ ((1 : ℝ) / 2) * E) :=
    (mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)).trans_eq (by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        Real.rpow_one]; ring)
  have hk3_nn : 0 ≤ k₃ := mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg hE_nn _)
  have hk4_nn : 0 ≤ k₄ := mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg hRω _)
  have hb3 : k₃ * (∫ τ in (0 : ℝ)..T, g (dω τ) ^ ((1 : ℝ) / 8) * g (ω₁ τ) ^ ((1 : ℝ) / 2)) ≤
      (biotSavartLinftyConst * ν ^ (-(1 : ℝ) / 8) * R_H) * (T ^ ((3 : ℝ) / 8) * E) := by
    refine (mul_le_mul_of_nonneg_left hl3 hk3_nn).trans_eq ?_; dsimp only [k₃]
    rw [Real.mul_rpow (Real.rpow_nonneg hν.le _) hE_nn, ← Real.rpow_mul hν.le,
      show -(1 : ℝ) / 2 * (1 / 4) = -(1 : ℝ) / 8 by norm_num]
    have hE1 : E ^ ((3 : ℝ) / 4) * E ^ ((1 : ℝ) / 4) = E := by
      rw [← Real.rpow_add' hE_nn (by norm_num)]; norm_num
    linear_combination (biotSavartLinftyConst * T ^ ((3 : ℝ) / 8) * ν ^ (-(1 : ℝ) / 8) * R_H) * hE1
  have hb4 : k₄ * (∫ τ in (0 : ℝ)..T, g (ω₂ τ) ^ ((1 : ℝ) / 8) * g (dω τ) ^ ((1 : ℝ) / 2)) ≤
      (biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 2)) *
        (T ^ ((3 : ℝ) / 8) * E) :=
    (mul_le_mul_of_nonneg_left hl4 hk4_nn).trans_eq (by dsimp only [k₄, E, dω]; ring)
  obtain ⟨hc1_le, hc2_le, hc34_le⟩ := contractionCoeff_parts (R_u := R_u) hν hRω hRH
  exact hmono.trans ((add_le_add (add_le_add (hb1.trans (mul_le_mul_of_nonneg_right hc1_le
    (by positivity))) (hb2.trans (mul_le_mul_of_nonneg_right hc2_le (by positivity))))
    (((add_le_add hb3 hb4).trans_eq (add_mul _ _ (T ^ ((3 : ℝ) / 8) * E)).symm).trans
      (mul_le_mul_of_nonneg_right hc34_le (mul_nonneg (Real.rpow_nonneg hT _) hE_nn)))).trans_eq
    (by dsimp only [E, dω]; ring))

/-- Two-parameter Picard contraction bound yielding $\frac{1}{3} E + \frac{1}{18} E_u$. -/
theorem picard_contraction_step_le {ν T R_ω R_H R_u E_u : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hT_bd : T ≤ contractionStepBound ν R_ω R_H R_u) (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H)
    (hRu : 0 ≤ R_u) (hEu : 0 ≤ E_u) (ω₀ : StripL2) {ω₁ ω₂ u₁ u₂ : ℝ → StripL2}
    (hω₁_cont : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂_cont : ContinuousOn ω₂ (Set.Icc 0 T))
    (hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Set.Ioc 0 T)))
    (hu₂_meas : AEStronglyMeasurable u₂ (volume.restrict (Set.Ioc 0 T)))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hu₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₁ τ) = 0 ∧ MemStripH1 (u₁ τ))
    (hu₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₂ τ) = 0 ∧
      MemStripH1 (u₂ τ) ∧ ‖u₂ τ‖ ≤ R_u ∧ ‖stripPartialY (u₂ τ)‖ ≤ R_ω)
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₂_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₂ τ‖ ≤ R_ω)
    (hg₁_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₁ τ)) ≤ R_H)
    (hg₂_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₂ τ)) ≤ R_H)
    (hF₁ : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hF₂ : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hdu_l2 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖u₁ τ - u₂ τ‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) * E_u)
    (hdu_dy : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖stripPartialY (u₁ τ - u₂ τ)‖ ≤
      picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)) :
    picardDiffEnergy ν T (fun t ↦
      duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) t -
        duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) t) ≤
      (1 / 3) * picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ) + (1 / 18) * E_u := by
  let F₁ : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)
  let F₂ : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)
  let E := picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ); let C := contractionCoeff ν R_ω R_H R_u
  have hC := contractionCoeff_pos (R_u := R_u) hν hRω hRH
  have hE_nn : 0 ≤ E := add_nonneg (supIcc_nonneg hT (hω₁_cont.sub hω₂_cont)) (Real.sqrt_nonneg _)
  obtain ⟨_, hI_le⟩ := forcing_sub_integral_le hν hT hRω hRH hRu hEu hω₁_cont hω₂_cont hu₁_meas
    hu₂_meas hω₁_h1 hω₂_h1 hu₁_h1 hu₂_h1 hg₁ hg₂ hω₂_bd hg₁_bd hg₂_bd hdu_l2 hdu_dy
  let I := ∫ τ in (0 : ℝ)..T, ‖F₁ τ - F₂ τ‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hdiff_eq : ∀ t ∈ Set.Icc 0 T,
      duhamelMild ν hν ω₀ F₁ t - duhamelMild ν hν ω₀ F₂ t = duhamelMild ν hν 0 (F₁ - F₂) t :=
    fun _ ht ↦ by rw [duhamelMild_sub_eq ν hν ω₀ ω₀ (hF₁.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (hF₂.mono_set (Set.Ioc_subset_Ioc_right ht.2)), sub_self]
  have hsup_le : (⨆ t ∈ Set.Icc 0 T, ‖duhamelMild ν hν ω₀ F₁ t - duhamelMild ν hν ω₀ F₂ t‖) ≤
      I := supIcc_le hI_nn fun t ht ↦ by
    rw [hdiff_eq t ht]
    refine (norm_duhamelMild_le ν hν 0
      ((hF₁.sub hF₂).mono_set (Set.Ioc_subset_Ioc_right ht.2))).trans ?_
    rw [norm_zero, zero_add]; dsimp only [I]; rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set (hF₁.sub hF₂).norm (.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right ht.2 h)
  have hgrad_le : Real.sqrt (ν * ∫ τ in (0 : ℝ)..T,
      stripGradNormSq (duhamelMild ν hν ω₀ F₁ τ - duhamelMild ν hν ω₀ F₂ τ)) ≤ I := by
    have hen := duhamelMild_energy_le ν hν 0 le_rfl hT (hF₁.sub hF₂)
    rw [duhamelMild_zero, norm_zero, zero_add, show ∫ τ in (0 : ℝ)..T,
        stripGradNormSq (duhamelMild ν hν 0 (F₁ - F₂) τ) = ∫ τ in (0 : ℝ)..T,
          stripGradNormSq (duhamelMild ν hν ω₀ F₁ τ - duhamelMild ν hν ω₀ F₂ τ) by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
          rw [hdiff_eq τ ⟨hτ.1.le, hτ.2⟩], mul_assoc 2 ν] at hen
    dsimp only [Pi.sub_apply] at hen
    exact Real.sqrt_le_iff.mpr ⟨hI_nn, by linarith [sq_nonneg ‖duhamelMild ν hν 0 (F₁ - F₂) T‖]⟩
  have hT1 := hT_bd.trans (min_le_left _ _)
  have hT38 : C * T ^ ((3 : ℝ) / 8) ≤ 1 / 18 := by
    have h1 := Real.rpow_le_rpow hT (hT_bd.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 3 / 8)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 18 * C),
      show (-(8 : ℝ) / 3) * ((3 : ℝ) / 8) = -1 by norm_num, Real.rpow_neg_one] at h1
    exact (mul_le_mul_of_nonneg_left h1 hC.le).trans_eq
      (by field_simp [hC.ne']; exact div_self hC.ne')
  have hrp1 := rpow_le_of_le_one hT hT1 (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 : ℝ) / 8 ≤
    11 / 16)
  have hrp2 := rpow_le_of_le_one hT hT1 (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 : ℝ) / 8 ≤
    1 / 2)
  have hI_simp : I ≤ C * ((1 / 2) * T ^ ((3 : ℝ) / 8) * E_u + (5 / 2) * T ^ ((3 : ℝ) / 8) * E) :=
    hI_le.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hrp1
      (by positivity)) (mul_le_mul_of_nonneg_right (show T ^ ((3 : ℝ) / 8) + T ^ ((1 : ℝ) / 2) ≤
      2 * T ^ ((3 : ℝ) / 8) by linarith) hE_nn) |>.trans_eq (by ring)) hC.le)
  have h2I : picardDiffEnergy ν T (fun t ↦ duhamelMild ν hν ω₀ F₁ t - duhamelMild ν hν ω₀ F₂ t) ≤
      2 * I := by dsimp only [picardDiffEnergy]; linarith
  have hring : 2 * (C * ((1 / 2) * T ^ ((3 : ℝ) / 8) * E_u + (5 / 2) * T ^ ((3 : ℝ) / 8) * E)) =
      (C * T ^ ((3 : ℝ) / 8)) * E_u + 5 * (C * T ^ ((3 : ℝ) / 8)) * E := by ring
  have hbnd : 2 * (C * ((1 / 2) * T ^ ((3 : ℝ) / 8) * E_u + (5 / 2) * T ^ ((3 : ℝ) / 8) * E)) ≤
      (1 / 18) * E_u + 5 * (1 / 18) * E := hring ▸ add_le_add (mul_le_mul_of_nonneg_right hT38 hEu)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT38 (by norm_num)) hE_nn)
  linarith [h2I.trans (mul_le_mul_of_nonneg_left hI_simp (by norm_num)), hbnd]

/-- Picard contraction bound with factor $\le 1/2$ for
$0 \le T \le \mathrm{contractionStepBound}$. -/
theorem picard_contraction_le {ν T R_ω R_H R_u : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (hT_bd : T ≤ contractionStepBound ν R_ω R_H R_u) (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H)
    (hRu : 0 ≤ R_u) (ω₀ : StripL2) {ω₁ ω₂ u₁ u₂ : ℝ → StripL2}
    (hω₁_cont : ContinuousOn ω₁ (Set.Icc 0 T)) (hω₂_cont : ContinuousOn ω₂ (Set.Icc 0 T))
    (hu₁_meas : AEStronglyMeasurable u₁ (volume.restrict (Set.Ioc 0 T)))
    (hu₂_meas : AEStronglyMeasurable u₂ (volume.restrict (Set.Ioc 0 T)))
    (hω₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₁ τ))
    (hω₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω₂ τ))
    (hu₁_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₁ τ) = 0 ∧ MemStripH1 (u₁ τ))
    (hu₂_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u₂ τ) = 0 ∧
      MemStripH1 (u₂ τ) ∧ ‖u₂ τ‖ ≤ R_u ∧ ‖stripPartialY (u₂ τ)‖ ≤ R_ω)
    (hg₁ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hg₂ : IntegrableOn (fun τ ↦ stripGradNormSq (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hω₁_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₁ τ‖ ≤ R_ω) (hω₂_bd : ∀ τ ∈ Set.Icc 0 T, ‖ω₂ τ‖ ≤ R_ω)
    (hg₁_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₁ τ)) ≤ R_H)
    (hg₂_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω₂ τ)) ≤ R_H)
    (hF₁ : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) (Set.Ioc 0 T) volume)
    (hF₂ : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) (Set.Ioc 0 T) volume)
    (hdu_l2 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖u₁ τ - u₂ τ‖ ≤ (2 * ν) ^ (-(1 : ℝ) / 2) *
      Real.sqrt (∫ s in (0 : ℝ)..T, ‖stripReynoldsStress (ω₁ s) - stripReynoldsStress (ω₂ s)‖ ^ 2))
    (hdu_dy : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖stripPartialY (u₁ τ - u₂ τ)‖ ≤
      picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)) :
    picardDiffEnergy ν T (fun t ↦
      duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u₁ τ) (ω₁ τ)) t -
        duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u₂ τ) (ω₂ τ)) t) ≤
      (1 / 2) * picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ) := by
  let E := picardDiffEnergy ν T (fun τ ↦ ω₁ τ - ω₂ τ)
  have hE_nn : 0 ≤ E := add_nonneg (supIcc_nonneg hT (hω₁_cont.sub hω₂_cont)) (Real.sqrt_nonneg _)
  have hrey := (reynoldsStress_sub_integral_sq_le hν hT hRω hRH hω₁_cont hω₂_cont hω₁_h1 hω₂_h1
    hg₁ hg₂ hω₁_bd hω₂_bd hg₂_bd).2
  have hdu_l2' : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖u₁ τ - u₂ τ‖ ≤
      (2 * ν) ^ (-(1 : ℝ) / 2) * reynoldsDiffCoeff ν R_ω R_H * T ^ ((3 : ℝ) / 8) * E :=
    hdu_l2.mono fun _ h ↦ h.trans ((mul_le_mul_of_nonneg_left hrey
      (Real.rpow_nonneg (by positivity : 0 ≤ 2 * ν) _)).trans_eq (by ring))
  linarith [picard_contraction_step_le hν hT hT_bd hRω hRH hRu hE_nn ω₀ hω₁_cont hω₂_cont
    hu₁_meas hu₂_meas hω₁_h1 hω₂_h1 hu₁_h1 hu₂_h1 hg₁ hg₂ hω₂_bd hg₁_bd hg₂_bd
    hF₁ hF₂ hdu_l2' hdu_dy]

end Papers.arxiv_2108_11602
