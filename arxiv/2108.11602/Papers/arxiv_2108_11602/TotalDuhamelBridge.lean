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

public import Papers.arxiv_2108_11602.AdvectionIdentities
public import Papers.arxiv_2108_11602.DuhamelEnergy
public import Papers.arxiv_2108_11602.ShearHeatDuhamel
public import Papers.arxiv_2108_11602.TransitionThreshold

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Total Duhamel and Shear Reynolds-Stress Bridge

Zero-mode weak antiderivative uniqueness, $L^2_{\mathrm{loc}}$ regularity of the shear Reynolds
stress along Duhamel solutions, identification of the shear velocity $u_s$ with `shearVelDuhamel`
from the full Duhamel equation, and derivation of `IsPoiseuilleMildEnergySolution` and
`SatisfiesShearReynoldsEnergy` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Zero-mode weak antiderivative uniqueness:
  `eq_zero_of_memModeH1_modeDerivY_eq_zero`,
  `eq_of_projNonzeroL2_eq_zero_stripPartialY_eq`
- Total Duhamel and shear Reynolds-stress bridges:
  `memLp_stripReynoldsStress_of_eq_duhamelMild_on_Icc`,
  `memLp_stripReynoldsStress_of_eq_duhamelMild`,
  `shearVelDuhamel_eq_of_totalDuhamel_on_Icc`,
  `shearVelDuhamel_eq_of_totalDuhamel`,
  `isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel`

## Source correspondence

- Shear velocity heat-Reynolds Duhamel `(467)` (ll. 460–467) and shear vorticity relation
  `(608)`–`(615)`: `eq_zero_of_memModeH1_modeDerivY_eq_zero`,
  `eq_of_projNonzeroL2_eq_zero_stripPartialY_eq`, `shearVelDuhamel_eq_of_totalDuhamel_on_Icc`,
  `shearVelDuhamel_eq_of_totalDuhamel`,
  `isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Zero-Mode Weak Antiderivative Uniqueness -/

/-- Uniqueness of zero-mode weak antiderivatives on `ModeL2`: if $w \in H^1(\mathbb{R})$ and
$\partial_y w = 0$, then $w = 0$. -/
theorem eq_zero_of_memModeH1_modeDerivY_eq_zero {w : ModeL2}
    (hw : MemModeH1 w) (hd : modeDerivY w = 0) : w = 0 := by
  apply modeFourier.injective
  rw [map_zero]
  refine Lp.ext ?_
  have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff, show {ξ : ℝ | ¬ξ ≠ 0} = {(0 : ℝ)} by ext ξ; simp]
    exact measure_singleton 0
  have hf := coeFn_modeFourier_modeDerivY hw
  rw [hd, map_zero] at hf
  filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hne] with ξ h1 h2 hξ
  have hmul : (2 * Real.pi * Complex.I * (ξ : ℂ)) * modeFourier w ξ = 0 := h1.symm.trans h2
  have hc : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  exact ((mul_eq_zero.mp hmul).resolve_left hc).trans h2.symm

/-- Two shear profiles in $H^1$ with equal vertical derivatives $\partial_y u_1 = \partial_y u_2$
and $\mathbb{P}_{\neq} u_1 = \mathbb{P}_{\neq} u_2 = 0$ are equal in `StripL2`. -/
theorem eq_of_projNonzeroL2_eq_zero_stripPartialY_eq {u₁ u₂ : StripL2}
    (hu₁_nz : projNonzeroL2 u₁ = 0) (hu₂_nz : projNonzeroL2 u₂ = 0)
    (hu₁_h1 : MemStripH1 u₁) (hu₂_h1 : MemStripH1 u₂)
    (hdy : stripPartialY u₁ = stripPartialY u₂) : u₁ = u₂ := by
  refine sub_eq_zero.mp (stripL2_ext_modes fun j ↦ ?_)
  rw [map_zero]
  by_cases hj : j = 0
  · subst hj
    have hsub := memStripH1_sub hu₁_h1 hu₂_h1
    refine eq_zero_of_memModeH1_modeDerivY_eq_zero ((memStripH1_iff.mp hsub).1 0) ?_
    rw [← stripModeCLM_stripPartialY hsub 0, stripPartialY_sub hu₁_h1 hu₂_h1, hdy, sub_self,
      map_zero]
  · have h1 := stripModeCLM_projNonzeroL2 j u₁
    rw [hu₁_nz, map_zero, ite_eq_right hj] at h1
    have h2 := stripModeCLM_projNonzeroL2 j u₂
    rw [hu₂_nz, map_zero, ite_eq_right hj] at h2
    rw [map_sub, ← h1, ← h2, sub_self]

/-! ### 2. Total Duhamel, Reynolds-Stress Measurability, and Shear Heat Equivalence -/

private lemma real_smul_modeL2 (c : ℝ) (w : ModeL2) : c • w = (c : ℂ) • w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul (c : ℂ) w] with y h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

private lemma stripMulLinftyL2_sub_right {a : StripL2} (ha : eLpNorm a ⊤ volume ≠ ⊤)
    (f g : StripL2) :
    stripMulLinftyL2 a (f - g) = stripMulLinftyL2 a f - stripMulLinftyL2 a g :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_stripMulLinftyL2 ha (a := a) (f := f - g),
      Lp.coeFn_sub (stripMulLinftyL2 a f) (stripMulLinftyL2 a g),
      coeFn_stripMulLinftyL2 ha (a := a) (f := f),
      coeFn_stripMulLinftyL2 ha (a := a) (f := g), Lp.coeFn_sub f g] with z h1 h2 hf hg hs
    rw [h1, h2, Pi.sub_apply, hf, hg, hs, Pi.sub_apply, mul_sub]

private lemma inner_stripModeCLM_zero_stripAdvectNonzero_eq_complex {ω : StripL2}
    (hω : MemStripH1 ω) (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤)
    {φ : ModeL2} (hφ : MemModeH2 φ) :
    ⟪stripModeCLM 0 (stripAdvectNonzero ω), φ⟫_ℂ =
      -⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 φ⟫_ℂ := by
  let φ₁ : ModeL2 := (1 / 2 : ℝ) • (φ + modeConj φ)
  let φ₂ : ModeL2 := (1 / 2 : ℝ) • ((-Complex.I) • φ + modeConj ((-Complex.I) • φ))
  have hφ₁_h2 : MemModeH2 φ₁ :=
    memModeH2_smul_real _ (memModeH2_add hφ (memModeH2_modeConj hφ))
  have hφ₂_h2 : MemModeH2 φ₂ :=
    memModeH2_smul_real _ (memModeH2_add (memModeH2_smul _ hφ)
      (memModeH2_modeConj (memModeH2_smul _ hφ)))
  have hφ₁_conj : modeConj φ₁ = φ₁ := by
    dsimp only [φ₁]; rw [map_smul, map_add, modeConj_modeConj, add_comm]
  have hφ₂_conj : modeConj φ₂ = φ₂ := by
    dsimp only [φ₂]; rw [map_smul, map_add, modeConj_modeConj, add_comm]
  have hconj_I : modeConj ((-Complex.I) • φ) = Complex.I • modeConj φ := by
    rw [modeConj_smul_complex, map_neg, Complex.conj_I, neg_neg]
  have h1 : φ₁ = ((1 / 2 : ℝ) : ℂ) • φ + ((1 / 2 : ℝ) : ℂ) • modeConj φ := by
    dsimp only [φ₁]; rw [real_smul_modeL2, smul_add]
  have h2 : Complex.I • φ₂ = ((1 / 2 : ℝ) : ℂ) • φ - ((1 / 2 : ℝ) : ℂ) • modeConj φ := by
    dsimp only [φ₂]
    rw [hconj_I, real_smul_modeL2, smul_comm Complex.I ((1 / 2 : ℝ) : ℂ), smul_add,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg, smul_sub]
  have hφ_eq : φ = φ₁ + Complex.I • φ₂ := by
    rw [h1, h2, ← add_sub_assoc, add_right_comm, add_sub_cancel_right, ← add_smul]
    norm_num
  have hd_eq : modeDerivY2 φ = modeDerivY2 φ₁ + Complex.I • modeDerivY2 φ₂ := by
    conv_lhs => rw [hφ_eq]
    rw [modeDerivY2_add hφ₁_h2 (memModeH2_smul _ hφ₂_h2), modeDerivY2_smul _ hφ₂_h2]
  have hre₁ := inner_stripModeCLM_zero_stripAdvectNonzero_eq hω hinf hφ₁_h2 hφ₁_conj
  have hre₂ := inner_stripModeCLM_zero_stripAdvectNonzero_eq hω hinf hφ₂_h2 hφ₂_conj
  conv_lhs => rw [hφ_eq]
  rw [inner_add_right, inner_smul_right, hre₁, hre₂]
  conv_rhs => rw [hd_eq]
  rw [inner_add_right, inner_smul_right]
  ring

private lemma continuous_modeHeat_uncurry (ν : ℝ) (hν : 0 < ν) :
    Continuous (fun p : ℝ × ModeL2 ↦
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator p.1 p.2) := by
  let S := (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp
    (S.continuous_realOperator_apply x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
  have hp1 : dist p.1 s₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (hp.trans_le (min_le_left _ _))
  have hp2 : dist p.2 x₀ < ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (hp.trans_le (min_le_right _ _))
  have h1 : ‖S.realOperator p.1 (p.2 - x₀)‖ < ε / 2 :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((modePoiseuilleSemigroup ν hν 0).contracting_real p.1))).trans_lt
      (by rwa [← dist_eq_norm])
  have h2 : ‖S.realOperator p.1 x₀ - S.realOperator s₀ x₀‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hcont hp1
  rw [dist_eq_norm, show S.realOperator p.1 p.2 - S.realOperator s₀ x₀ =
      S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator s₀ x₀) by
      rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma integrableOn_modeHeat_sub (ν : ℝ) (hν : 0 < ν) (t : ℝ) {g : ℝ → ModeL2}
    (hg : IntegrableOn g (Set.Ioc 0 t) volume) :
    IntegrableOn (fun τ : ℝ ↦
      (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup.realOperator (t - τ) (g τ))
      (Set.Ioc 0 t) volume := by
  refine hg.norm.mono' ((continuous_modeHeat_uncurry ν hν).comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)) ?_
  filter_upwards with τ
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((modePoiseuilleSemigroup ν hν 0).contracting_real _))

private lemma integral_sq_eq_norm_sq_strip (f : StripL2) :
    ∫ z : PeriodicStrip, f z ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change f z ^ 2 = f z * f z; exact sq (f z))

/-- Localized $L^2([0, T]; \mathrm{StripL2})$ regularity of the Reynolds stress
$R(\tau) = \mathbb{P}_0(\tilde{u}_1 \tilde{u}_2)(\tau)$ along any Duhamel mild solution
`duhamelMild ν hν ω₀ f` on $[0, T]$. -/
theorem memLp_stripReynoldsStress_of_eq_duhamelMild_on_Icc (ν : ℝ) (hν : 0 < ν) {ω₀ : StripL2}
    {f : ℝ → StripL2} {T : ℝ} (hT : 0 ≤ T) (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    MemLp (fun τ : ℝ ↦ stripReynoldsStress (duhamelMild ν hν ω₀ f τ)) 2
      (volume.restrict (Set.Ioc 0 T)) := by
  let ω := duhamelMild ν hν ω₀ f
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hstream := duhamelMild_streamGrad_L2_Linfty_le ν hν hT ω₀ hf
  have hinf_ae : ∀ᵐ τ ∂μ,
      stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ)) ≠ ⊤ := by
    filter_upwards [hstream.1] with τ hτ
    rwa [stripPairLinfty_stripVelNonzero]
  have h_int_linfty : IntegrableOn
      (fun τ : ℝ ↦ (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2)
      (Set.Ioc 0 T) volume := by
    have hii : IntervalIntegrable (fun τ : ℝ ↦
        (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2)
        volume 0 T := by
      simpa only [stripPairLinfty_stripVelNonzero] using hstream.2.1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hii
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ stripReynoldsStress (ω τ)) μ := by
    refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).mpr fun w ↦ ?_
    let v : StripL2 := projZeroL2 w
    let clampN : ℕ → ℝ → ℝ := fun N x ↦ max (-(N : ℝ)) (min (N : ℝ) x)
    have hclamp_bd : ∀ N : ℕ, ∀ x : ℝ, |clampN N x| ≤ (N : ℝ) := fun N x ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (min_le_left _ _)⟩
    have hclamp_abs : ∀ N : ℕ, ∀ x : ℝ, |clampN N x| ≤ |x| := fun N x ↦
      abs_le.mpr ⟨le_max_of_le_right (le_min
        (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) N]) (neg_abs_le x)),
        max_le (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) N])
          ((min_le_right _ _).trans (le_abs_self x))⟩
    have hvN_mem : ∀ N : ℕ, MemLp (fun z : PeriodicStrip ↦ clampN N (v z)) 2 volume := fun N ↦
      (Lp.memLp v).mono ((Continuous.max continuous_const
        (Continuous.min continuous_const continuous_id)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v)) (Eventually.of_forall fun z ↦ by
          simpa only [Real.norm_eq_abs] using hclamp_abs N (v z))
    let vN : ℕ → StripL2 := fun N ↦ (hvN_mem N).toLp (fun z ↦ clampN N (v z))
    have hvN_inf : ∀ N : ℕ, eLpNorm (vN N) ⊤ volume ≠ ⊤ := fun N ↦ by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (vN N))]
      have htop : eLpNormEssSup (vN N) volume ≤ ENNReal.ofReal (N : ℝ) := by
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [(hvN_mem N).coeFn_toLp] with z hz
        rw [hz, Real.norm_eq_abs]; exact hclamp_bd N (v z)
      exact (htop.trans_lt ENNReal.ofReal_lt_top).ne
    have hvN_tendsto : Tendsto vN atTop (𝓝 v) := by
      have hnorm : Tendsto (fun N : ℕ ↦ ‖vN N - v‖ ^ 2) atTop (𝓝 0) := by
        have heq : ∀ N : ℕ, ‖vN N - v‖ ^ 2 = ∫ z : PeriodicStrip, (clampN N (v z) - v z) ^ 2 :=
          fun N ↦ by
            rw [← integral_sq_eq_norm_sq_strip]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (vN N) v, (hvN_mem N).coeFn_toLp] with z hsub hc
            rw [hsub, Pi.sub_apply, hc]
        simp_rw [heq]; rw [← integral_zero (α := PeriodicStrip) (G := ℝ) (μ := volume)]
        refine tendsto_integral_of_dominated_convergence (fun z ↦ 4 * v z ^ 2)
          (fun N ↦ (((hvN_mem N).aestronglyMeasurable.sub
            (Lp.aestronglyMeasurable v)).pow 2).congr (Eventually.of_forall fun _ ↦ rfl))
          ((Lp.memLp v).integrable_sq.const_mul 4) (fun N ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hab : |clampN N (v z) - v z| ≤ 2 * |v z| :=
              (abs_sub _ _).trans (by linarith [hclamp_abs N (v z)])
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
            simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq)
          (Eventually.of_forall fun z ↦ ?_)
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge |v z|
        have hev : ∀ᶠ N in atTop, (clampN N (v z) - v z) ^ 2 = 0 :=
          eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
            have hle : |v z| ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
            obtain ⟨hlo, hhi⟩ := abs_le.mp hle
            simp [clampN, min_eq_right hhi, max_eq_right hlo]⟩
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
    let gN : ℕ → ℝ → ℝ := fun N τ ↦
      ⟪stripVelNonzeroX (ω τ), stripMulLinftyL2 (vN N) (stripVelNonzeroY (ω τ))⟫_ℝ
    have hgN_meas : ∀ N : ℕ, AEStronglyMeasurable (gN N) μ := fun N ↦ by
      have hω_cont := continuousOn_duhamelMild_Icc ν hν ω₀ hT hf
      have hmul_cont : Continuous (fun g : StripL2 ↦ stripMulLinftyL2 (vN N) g) := by
        rw [Metric.continuous_iff]; intro g₀ ε hε
        let C : ℝ := (eLpNorm (vN N) ⊤ volume).toReal
        refine ⟨ε / (C + 1), by positivity, fun g hg ↦ ?_⟩
        rw [dist_eq_norm] at hg ⊢
        rw [← stripMulLinftyL2_sub_right (hvN_inf N)]
        refine (norm_stripMulLinftyL2_le (hvN_inf N)).trans_lt ?_
        have hlt := mul_lt_mul_of_pos_left hg (show 0 < C + 1 by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at hlt
        nlinarith [norm_nonneg (g - g₀), ENNReal.toReal_nonneg (a := eLpNorm (vN N) ⊤ volume)]
      have hc : ContinuousOn (gN N) (Set.Icc 0 T) :=
        (stripVelNonzeroX.continuous.comp_continuousOn hω_cont).inner
          ((hmul_cont.comp stripVelNonzeroY.continuous).comp_continuousOn hω_cont)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine aestronglyMeasurable_of_tendsto_ae atTop hgN_meas ?_
    filter_upwards [hinf_ae] with τ hinf
    have hu₁_inf : eLpNorm (stripVelNonzeroX (ω τ)) ⊤ volume ≠ ⊤ :=
      ne_top_of_le_ne_top hinf (eLpNorm_fst_le_stripPairLinfty _ _)
    have hrewrite : ∀ N : ℕ,
        gN N τ = ⟪vN N, stripMulLinftyL2 (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))⟫_ℝ :=
      fun N ↦ by
        dsimp only [gN]
        rw [real_inner_comm, inner_stripMulLinftyL2_left (hvN_inf N),
          stripMulLinftyL2_comm (hvN_inf N) hu₁_inf, real_inner_comm,
          inner_stripMulLinftyL2_left hu₁_inf]
    simp_rw [hrewrite]
    have hlim : Tendsto (fun N : ℕ ↦
        ⟪vN N, stripMulLinftyL2 (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))⟫_ℝ) atTop
        (𝓝 ⟪v, stripMulLinftyL2 (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))⟫_ℝ) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hvN_tendsto
    simpa only [v, inner_projZeroL2_left, ← stripReynoldsStress_def] using hlim
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  let M : ℝ := ‖ω₀‖ + ∫ s in Set.Ioc 0 T, ‖f s‖
  refine (h_int_linfty.const_mul (M ^ 2)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hinf_ae] with τ hτ hinf
  have hle_M : ‖projNonzeroL2 (ω τ)‖ ≤ M := by
    refine (norm_projNonzeroL2_apply_le _).trans ?_
    refine (norm_duhamelMild_le ν hν ω₀
      (hf.mono_set (Set.Ioc_subset_Ioc_right hτ.2))).trans (add_le_add le_rfl ?_)
    exact setIntegral_mono_set hf.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hτ.2 h)
  have hbd : ‖stripReynoldsStress (ω τ)‖ ≤
      (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal * M :=
    (norm_stripReynoldsStress_le hinf).trans
      (mul_le_mul_of_nonneg_left hle_M ENNReal.toReal_nonneg)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq (by ring)

/-- Automatic $L^2_{\mathrm{loc}}([0,\infty); \mathrm{StripL2})$ regularity of the Reynolds
stress $R(\tau) = \mathbb{P}_0(\tilde{u}_1 \tilde{u}_2)(\tau)$ along any Duhamel mild solution
`duhamelMild ν hν ω₀ f`. -/
theorem memLp_stripReynoldsStress_of_eq_duhamelMild (ν : ℝ) (hν : 0 < ν) {ω₀ : StripL2}
    {f : ℝ → StripL2} (hf : ∀ T : ℝ, 0 ≤ T → IntegrableOn f (Set.Ioc 0 T) volume)
    {T : ℝ} (hT : 0 ≤ T) :
    MemLp (fun τ : ℝ ↦ stripReynoldsStress (duhamelMild ν hν ω₀ f τ)) 2
      (volume.restrict (Set.Ioc 0 T)) :=
  memLp_stripReynoldsStress_of_eq_duhamelMild_on_Icc ν hν hT (hf T hT)

/-- Localized shear velocity Duhamel representation on $[0, t]$: if $\omega$ solves the full
Duhamel equation with `stripTotalNonlinearForcing` on $[0, t]$ and
$\partial_y u_s = -\mathbb{P}_0 \omega$, $\mathbb{P}_{\neq} u_s = 0$ on $[0, t]$, then
$u_s(t) = \mathrm{shearVelDuhamel}\;\nu\;h\nu\;(u_s(0))\;(\mathrm{stripReynoldsStress} \circ
\omega)\;t$. -/
theorem shearVelDuhamel_eq_of_totalDuhamel_on_Icc (ν : ℝ) (hν : 0 < ν) {ω u_s : ℝ → StripL2}
    {t : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 t) volume)
    (hω : ∀ τ ∈ Set.Icc 0 t,
      ω τ = duhamelMild ν hν (ω 0) (fun r ↦ stripTotalNonlinearForcing (u_s r) (ω r)) τ)
    (hu_s : ∀ τ ∈ Set.Icc 0 t, projNonzeroL2 (u_s τ) = 0 ∧ MemStripH1 (u_s τ) ∧
      stripPartialY (u_s τ) = -projZeroL2 (ω τ)) :
    u_s t = shearVelDuhamel ν hν (u_s 0) (fun τ ↦ stripReynoldsStress (ω τ)) t := by
  let f : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)
  let R : ℝ → StripL2 := fun τ ↦ stripReynoldsStress (ω τ)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hω_eq : ∀ τ ∈ Set.Ioc 0 t, ω τ = duhamelMild ν hν (ω 0) f τ := fun τ hτ ↦
    hω τ ⟨hτ.1.le, hτ.2⟩
  have hR_strip : MemLp R 2 μ := by
    have hmem := memLp_stripReynoldsStress_of_eq_duhamelMild_on_Icc ν hν (ω₀ := ω 0) ht hf
    refine hmem.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    dsimp only [R]; rw [hω_eq τ hτ]
  have hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 μ :=
    (stripModeCLM 0).comp_memLp' hR_strip
  let S0 := (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup
  have hweak_eq : ∀ φ : SchwartzMap ℝ ℂ,
      ⟪stripModeCLM 0 (u_s t), modeDerivY (φ.toLp 2 volume)⟫_ℂ =
        ⟪stripModeCLM 0 (shearVelDuhamel ν hν (u_s 0) R t), modeDerivY (φ.toLp 2 volume)⟫_ℂ := by
    intro φ
    set ψ : ModeL2 := φ.toLp 2 volume
    have hψ2 : MemModeH2 ψ := memModeH2_schwartz φ
    have hψ1 : MemModeH1 ψ := memModeH1_of_memModeH2 hψ2
    have hω_h1_ae : ∀ᵐ τ ∂μ, MemStripH1 (ω τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_memStripH1_duhamelMild ν hν ht (ω 0) hf] with τ hτ hmem
      rwa [hω_eq τ hτ]
    have hinf_ae : ∀ᵐ τ ∂μ,
        stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ)) ≠ ⊤ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        (duhamelMild_streamGrad_L2_Linfty_le ν hν ht (ω 0) hf).1] with τ hτ hst
      rw [hω_eq τ hτ, stripPairLinfty_stripVelNonzero]; exact hst
    have hlhs : ⟪stripModeCLM 0 (u_s t), modeDerivY ψ⟫_ℂ = ⟪stripModeCLM 0 (ω t), ψ⟫_ℂ := by
      rw [← neg_neg ⟪stripModeCLM 0 (u_s t), modeDerivY ψ⟫_ℂ,
        ← inner_modeDerivY_left ((memStripH1_iff.mp (hu_s t ⟨ht, le_rfl⟩).2.1).1 0) hψ1,
        ← stripModeCLM_stripPartialY (hu_s t ⟨ht, le_rfl⟩).2.1 0, (hu_s t ⟨ht, le_rfl⟩).2.2,
        map_neg, stripModeCLM_projZeroL2, ite_eq_left rfl, inner_neg_left, neg_neg]
    have hdu : ⟪stripModeCLM 0 (ω t), ψ⟫_ℂ =
        ⟪S0.realOperator t (stripModeCLM 0 (ω 0)), ψ⟫_ℂ +
          ∫ τ in Set.Ioc 0 t, ⟪S0.realOperator (t - τ) (stripModeCLM 0 (f τ)), ψ⟫_ℂ := by
      rw [hω t ⟨ht, le_rfl⟩, stripModeCLM_duhamelMild ν hν 0 (ω 0) hf, modeDuhamel_def,
        inner_add_left, ← integral_inner_left
          (integrableOn_modeHeat_sub ν hν t ((stripModeCLM 0).integrable_comp hf)) ψ]
    have hterm1 : ⟪S0.realOperator t (stripModeCLM 0 (ω 0)), ψ⟫_ℂ =
        ⟪S0.realOperator t (stripModeCLM 0 (u_s 0)), modeDerivY ψ⟫_ℂ := by
      have hproj0 : stripModeCLM 0 (projZeroL2 (ω 0)) = stripModeCLM 0 (ω 0) := by
        rw [stripModeCLM_projZeroL2, ite_eq_left rfl]
      rw [modePoiseuilleSemigroup_zero_selfAdjoint, ← hproj0,
        ← neg_neg (projZeroL2 (ω 0)), ← (hu_s 0 ⟨le_rfl, ht⟩).2.2, map_neg,
        stripModeCLM_stripPartialY (hu_s 0 ⟨le_rfl, ht⟩).2.1 0, inner_neg_left,
        inner_modeDerivY_left ((memStripH1_iff.mp (hu_s 0 ⟨le_rfl, ht⟩).2.1).1 0)
          (memModeH1_modePoiseuilleSemigroup_zero ν hν ht hψ1),
        neg_neg, modeDerivY_modePoiseuilleSemigroup_zero ν hν t hψ1,
        modePoiseuilleSemigroup_zero_selfAdjoint]
    have hterm2 : (∫ τ in Set.Ioc 0 t, ⟪S0.realOperator (t - τ) (stripModeCLM 0 (f τ)), ψ⟫_ℂ) =
        ∫ τ in Set.Ioc 0 t, ⟪stripModeCLM 0 (R τ), S0.realOperator (t - τ) (modeDerivY2 ψ)⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hω_h1_ae, hinf_ae] with τ hτ hωτ hinfτ
      have hus_inf : eLpNorm (u_s τ) ⊤ volume ≠ ⊤ :=
        eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_s τ ⟨hτ.1.le, hτ.2⟩).1
          (hu_s τ ⟨hτ.1.le, hτ.2⟩).2.1
      have hsub_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      have hf0 : stripModeCLM 0 (f τ) = -stripModeCLM 0 (stripAdvectNonzero (ω τ)) := by
        have hf0_proj : stripModeCLM 0 (projZeroL2 (f τ)) = stripModeCLM 0 (f τ) := by
          rw [stripModeCLM_projZeroL2, ite_eq_left rfl]
        rw [← hf0_proj]
        dsimp only [f]
        rw [projZeroL2_stripTotalNonlinearForcing_eq (hu_s τ ⟨hτ.1.le, hτ.2⟩).1 hus_inf, map_neg,
          stripModeCLM_projZeroL2, ite_eq_left rfl]
      rw [modePoiseuilleSemigroup_zero_selfAdjoint, hf0, inner_neg_left,
        inner_stripModeCLM_zero_stripAdvectNonzero_eq_complex hωτ hinfτ
          (memModeH2_modePoiseuilleSemigroup_zero ν hν hsub_nn hψ2),
        neg_neg, modeDerivY2_modePoiseuilleSemigroup_zero ν hν (t - τ) hψ2]
    rw [hlhs, hdu, hterm1, hterm2,
      ← inner_stripModeCLM_zero_shearVelDuhamel_derivY ν hν (u_s 0) ht hR φ]
  have hw_h1 : MemModeH1 (stripModeCLM 0 (shearVelDuhamel ν hν (u_s 0) R t)) ∧
      modeDerivY (stripModeCLM 0 (shearVelDuhamel ν hν (u_s 0) R t)) =
        modeDerivY (stripModeCLM 0 (u_s t)) := by
    rw [memModeH1_iff_weakDeriv]; intro φ
    rw [← hweak_eq φ]
    exact (memModeH1_iff_weakDeriv.mp ⟨(memStripH1_iff.mp (hu_s t ⟨ht, le_rfl⟩).2.1).1 0, rfl⟩)
      φ
  refine stripL2_ext_modes fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    refine sub_eq_zero.mp (eq_zero_of_memModeH1_modeDerivY_eq_zero
      (memModeH1_sub ((memStripH1_iff.mp (hu_s t ⟨ht, le_rfl⟩).2.1).1 0) hw_h1.1) ?_)
    rw [modeDerivY_sub ((memStripH1_iff.mp (hu_s t ⟨ht, le_rfl⟩).2.1).1 0) hw_h1.1, hw_h1.2,
      sub_self]
  · have h1 := stripModeCLM_projNonzeroL2 j (u_s t)
    rw [(hu_s t ⟨ht, le_rfl⟩).1, map_zero, ite_eq_right hj] at h1
    have h2 := stripModeCLM_projNonzeroL2 j (shearVelDuhamel ν hν (u_s 0) R t)
    rw [projNonzeroL2_shearVelDuhamel, map_zero, ite_eq_right hj] at h2
    rw [← h1, ← h2]

/-- Shear velocity Duhamel representation: if $\omega$ solves the full Duhamel equation with
`stripTotalNonlinearForcing` and $\partial_y u_s = -\mathbb{P}_0 \omega$,
$\mathbb{P}_{\neq} u_s = 0$, then
$u_s(t) = \mathrm{shearVelDuhamel}\;\nu\;h\nu\;(u_s(0))\;(\mathrm{stripReynoldsStress} \circ
\omega)\;t$ for all $t \ge 0$. -/
theorem shearVelDuhamel_eq_of_totalDuhamel (ν : ℝ) (hν : 0 < ν) {ω u_s : ℝ → StripL2}
    (hf : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume)
    (hω : ∀ t : ℝ, 0 ≤ t →
      ω t = duhamelMild ν hν (ω 0) (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t)
    (hu_s : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧ stripPartialY (u_s t) = -projZeroL2 (ω t))
    {t : ℝ} (ht : 0 ≤ t) :
    u_s t = shearVelDuhamel ν hν (u_s 0) (fun τ ↦ stripReynoldsStress (ω τ)) t :=
  shearVelDuhamel_eq_of_totalDuhamel_on_Icc ν hν ht (hf t ht) (fun τ hτ ↦ hω τ hτ.1)
    (fun τ hτ ↦ hu_s τ hτ.1)

/-- Any solution of the full `StripL2` Duhamel formulation with
$\partial_y u_s = -\mathbb{P}_0 \omega$ and $\mathbb{P}_{\neq} u_s = 0$ is both an
`IsPoiseuilleMildEnergySolution` and satisfies `SatisfiesShearReynoldsEnergy`. -/
theorem isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel (ν : ℝ) (hν : 0 < ν)
    {ω u_s : ℝ → StripL2}
    (hf : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume)
    (hω : ∀ t : ℝ, 0 ≤ t →
      ω t = duhamelMild ν hν (ω 0) (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t)
    (hu_s : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧ stripPartialY (u_s t) = -projZeroL2 (ω t)) :
    IsPoiseuilleMildEnergySolution ν hν ω u_s ∧ SatisfiesShearReynoldsEnergy ν ω u_s := by
  let f : ℝ → StripL2 := fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)
  rw [isPoiseuilleMildEnergySolution_iff, satisfiesShearReynoldsEnergy_iff]
  refine ⟨⟨hu_s, ?_, ?_, ?_⟩, ?_⟩
  · intro T hT
    simpa only [IntegrableOn, projNonzeroL2_stripTotalNonlinearForcing] using
      projNonzeroL2.integrable_comp (hf T hT)
  · intro t ht
    have h := congrArg projNonzeroL2 (hω t ht)
    rwa [projNonzeroL2_duhamelMild ν hν (ω 0) (hf t ht),
      show (fun s ↦ projNonzeroL2 (f s)) = fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ) from
        funext fun τ ↦ projNonzeroL2_stripTotalNonlinearForcing (u_s τ) (ω τ)] at h
  · intro s t hs hst
    have ht : 0 ≤ t := hs.trans hst
    have hf_t := hf t ht
    have h_int_0t := integrableOn_stripGradNormSq_duhamelMild ν hν ht (ω 0) hf_t
    have h_eq_st : ∀ τ ∈ Set.Ioc s t, ω τ = duhamelMild ν hν (ω 0) f τ := fun τ hτ ↦
      hω τ (hs.trans hτ.1.le)
    refine ⟨(h_int_0t.mono_set (Set.Ioc_subset_Ioc_left hs)).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [h_eq_st τ hτ]) measurableSet_Ioc, ?_⟩
    have hinner : ∀ᵐ τ ∂volume.restrict (Set.Ioc s t),
        ⟪f τ, duhamelMild ν hν (ω 0) f τ⟫_ℝ ≤ 0 := by
      have hae_h1 := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left hs)
        (ae_memStripH1_duhamelMild ν hν ht (ω 0) hf_t)
      have hae_inf := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_left hs)
        (duhamelMild_streamGrad_L2_Linfty_le ν hν ht (ω 0) hf_t).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_h1, hae_inf] with τ hτ h1 hinf
      rw [← h_eq_st τ hτ] at h1 hinf ⊢
      have hτ0 : 0 ≤ τ := hs.trans hτ.1.le
      have hus_inf : eLpNorm (u_s τ) ⊤ volume ≠ ⊤ :=
        eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_s τ hτ0).1 (hu_s τ hτ0).2.1
      rw [← stripPairLinfty_stripVelNonzero] at hinf
      exact (inner_stripTotalNonlinearForcing_self (hu_s τ hτ0).1 hus_inf h1 hinf).le
    have hen := duhamelMild_energy_le_of_inner_nonpos ν hν (ω 0) hs hst hf_t hinner
    rw [← hω t ht, ← hω s hs] at hen
    have hgrad_nn : 0 ≤ ∫ τ in s..t, stripGradNormSq (ω τ) :=
      intervalIntegral.integral_nonneg hst fun τ _ ↦ stripGradNormSq_nonneg (ω τ)
    have hgrad_congr : (∫ τ in s..t, stripGradNormSq (duhamelMild ν hν (ω 0) f τ)) =
        ∫ τ in s..t, stripGradNormSq (ω τ) := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by rw [h_eq_st τ hτ]
    rw [hgrad_congr] at hen
    nlinarith
  · intro t ht
    let R : ℝ → StripL2 := fun τ ↦ stripReynoldsStress (ω τ)
    have hω_eq : ∀ τ ∈ Set.Ioc 0 t, ω τ = duhamelMild ν hν (ω 0) f τ := fun τ hτ ↦
      hω τ hτ.1.le
    have hR_strip : MemLp R 2 (volume.restrict (Set.Ioc 0 t)) := by
      refine (memLp_stripReynoldsStress_of_eq_duhamelMild ν hν (ω₀ := ω 0) hf ht).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      dsimp only [R]; rw [hω_eq τ hτ]
    have hR : MemLp (fun s : ℝ ↦ stripModeCLM 0 (R s)) 2 (volume.restrict (Set.Ioc 0 t)) :=
      (stripModeCLM 0).comp_memLp' hR_strip
    have hbd := norm_shearVelDuhamel_sq_le ν hν (u_s 0) ht hR
    rw [← shearVelDuhamel_eq_of_totalDuhamel ν hν hf hω hu_s ht] at hbd
    have hu0 : projZeroL2 (u_s 0) = u_s 0 := by
      have h := projZeroL2_add_projNonzeroL2 (u_s 0)
      rwa [(hu_s 0 le_rfl).1, add_zero] at h
    rw [hu0] at hbd
    have hint_le : (∫ τ in (0 : ℝ)..t, ‖projZeroL2 (R τ)‖ ^ 2) ≤
        ∫ τ in (0 : ℝ)..t,
          (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
            ‖projNonzeroL2 (ω τ)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
      have hstream := duhamelMild_streamGrad_L2_Linfty_le ν hν ht (ω 0) (hf t ht)
      have hinf_ae : ∀ᵐ τ ∂μ,
          stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ)) ≠ ⊤ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hstream.1] with τ hτ hst
        rw [hω_eq τ hτ, stripPairLinfty_stripVelNonzero]; exact hst
      have hii : Integrable (fun τ : ℝ ↦
          (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2) μ := by
        have h1 : Integrable (fun τ : ℝ ↦
            (stripPairLinfty (stripStreamDx (duhamelMild ν hν (ω 0) f τ))
              (stripStreamDy (duhamelMild ν hν (ω 0) f τ))).toReal ^ 2) μ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hstream.2.1
        refine h1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [← hω_eq τ hτ, ← stripPairLinfty_stripVelNonzero]
      have hrhs_meas : AEStronglyMeasurable (fun τ : ℝ ↦
          (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
            ‖projNonzeroL2 (ω τ)‖ ^ 2) μ := by
        have hω_meas : AEStronglyMeasurable ω μ := by
          have hdu_meas : AEStronglyMeasurable (duhamelMild ν hν (ω 0) f) μ :=
            ((continuousOn_duhamelMild_Icc ν hν (ω 0) ht (hf t ht)).mono
              Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          refine hdu_meas.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          exact (hω_eq τ hτ).symm
        have hm2 : AEStronglyMeasurable (fun τ : ℝ ↦ ‖projNonzeroL2 (ω τ)‖ ^ 2) μ :=
          ((projNonzeroL2.continuous.norm.pow 2).comp_aestronglyMeasurable hω_meas)
        exact hii.aestronglyMeasurable.mul hm2
      let M : ℝ := ‖ω 0‖ + ∫ s in Set.Ioc 0 t, ‖f s‖
      have hrhs_int : Integrable (fun τ : ℝ ↦
          (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
            ‖projNonzeroL2 (ω τ)‖ ^ 2) μ := by
        refine (hii.const_mul (M ^ 2)).mono' hrhs_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hle_M : ‖projNonzeroL2 (ω τ)‖ ≤ M := by
          rw [hω_eq τ hτ]
          refine (norm_projNonzeroL2_apply_le _).trans ?_
          refine (norm_duhamelMild_le ν hν (ω 0)
            ((hf t ht).mono_set (Set.Ioc_subset_Ioc_right hτ.2))).trans (add_le_add le_rfl ?_)
          exact setIntegral_mono_set (hf t ht).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hτ.2 h)
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_M 2
        nlinarith [sq_nonneg
          (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal]
      refine integral_mono_ae ((projZeroL2.comp_memLp' hR_strip).norm.integrable_sq) hrhs_int ?_
      filter_upwards [hinf_ae] with τ hinf
      rw [projZeroL2_stripReynoldsStress]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_stripReynoldsStress_le hinf) 2).trans_eq
        (mul_pow _ _ 2)
    exact hbd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le (by positivity)))

end Papers.arxiv_2108_11602
