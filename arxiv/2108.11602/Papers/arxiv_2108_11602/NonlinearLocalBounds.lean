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

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Local Poiseuille Solution Predicate, Measurability, and Nonlinear Picard Step Bounds

Local-in-time mild-energy solution predicate `IsLocalPoiseuilleSolution`, Hölder interpolation
(`rpow_neg_half_sq`) and strong measurability helpers on the periodic strip, propagation of
shear $H^1$ regularity and $\partial_y u_s = -\mathbb{P}_0 \omega$ along Picard steps, and
$L^2_t L^2$ / $L^1_t L^2$ bounds for the Reynolds stress and nonlinear forcing under standard
Lean axioms (`arXiv:2108.11602`).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

/-! ### 1. Local Poiseuille Solution Predicate -/

/-- Local-in-time mild-energy solution predicate for the Poiseuille perturbation vorticity
system on $[0, T]$ in `StripL2`. -/
def IsLocalPoiseuilleSolution (ν : ℝ) (hν : 0 < ν) (T : ℝ) (ω₀ u_s₀ : StripL2)
    (ω u_s : ℝ → StripL2) : Prop :=
  ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧ ContinuousOn ω (Set.Icc 0 T) ∧ ContinuousOn u_s (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧
    stripPartialY (u_s t) = -projZeroL2 (ω t)) ∧
  IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume ∧
  MemLp (fun τ ↦ stripReynoldsStress (ω τ)) 2 (volume.restrict (Set.Ioc 0 T)) ∧
  (∀ t ∈ Set.Icc 0 T,
    ω t = duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t) ∧
  (∀ t ∈ Set.Icc 0 T, u_s t = shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω τ)) t) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc s t) volume ∧
      ‖ω t‖ ^ 2 + 2 * ν * ∫ τ in s..t, stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2) ∧
  (∀ t ∈ Set.Icc 0 T, ‖u_s t‖ ^ 2 ≤ ‖u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t,
    (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
      ‖projNonzeroL2 (ω τ)‖ ^ 2)

/-- Characterization of `IsLocalPoiseuilleSolution`. -/
@[simp, grind =] lemma isLocalPoiseuilleSolution_iff (ν : ℝ) (hν : 0 < ν) (T : ℝ)
    (ω₀ u_s₀ : StripL2) (ω u_s : ℝ → StripL2) :
    IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s ↔
      ω 0 = ω₀ ∧ u_s 0 = u_s₀ ∧ ContinuousOn ω (Set.Icc 0 T) ∧ ContinuousOn u_s (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧
        stripPartialY (u_s t) = -projZeroL2 (ω t)) ∧
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) (Set.Ioc 0 T) volume ∧
      MemLp (fun τ ↦ stripReynoldsStress (ω τ)) 2 (volume.restrict (Set.Ioc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T,
        ω t = duhamelMild ν hν ω₀ (fun τ ↦ stripTotalNonlinearForcing (u_s τ) (ω τ)) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        u_s t = shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω τ)) t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc s t) volume ∧
          ‖ω t‖ ^ 2 + 2 * ν * ∫ τ in s..t, stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T, ‖u_s t‖ ^ 2 ≤ ‖u_s₀‖ ^ 2 + (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
          ‖projNonzeroL2 (ω τ)‖ ^ 2) := by rfl

/-- Restricting a local Poiseuille solution from $[0, T]$ to $[0, T']$ for $T' \le T$. -/
theorem IsLocalPoiseuilleSolution.mono {ν : ℝ} {hν : 0 < ν} {T T' : ℝ} {ω₀ u_s₀ : StripL2}
    {ω u_s : ℝ → StripL2} (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s)
    (hTT' : T' ≤ T) : IsLocalPoiseuilleSolution ν hν T' ω₀ u_s₀ ω u_s :=
  have hcc := Set.Icc_subset_Icc_right hTT'; have hoc := Set.Ioc_subset_Ioc_right hTT'
  ⟨hsol.1, hsol.2.1, hsol.2.2.1.mono hcc, hsol.2.2.2.1.mono hcc,
    fun _ ht ↦ hsol.2.2.2.2.1 _ (hcc ht), hsol.2.2.2.2.2.1.mono_set hoc,
    hsol.2.2.2.2.2.2.1.mono_measure (Measure.restrict_mono hoc le_rfl),
    fun _ ht ↦ hsol.2.2.2.2.2.2.2.1 _ (hcc ht), fun _ ht ↦ hsol.2.2.2.2.2.2.2.2.1 _ (hcc ht),
    fun s t hs hst ht ↦ hsol.2.2.2.2.2.2.2.2.2.1 s t hs hst (ht.trans hTT'),
    fun _ ht ↦ hsol.2.2.2.2.2.2.2.2.2.2 _ (hcc ht)⟩

/-- Almost-everywhere $H^1$ regularity of a local Poiseuille solution. -/
theorem IsLocalPoiseuilleSolution.ae_memStripH1 {ν : ℝ} {hν : 0 < ν} {T : ℝ} (hT : 0 ≤ T)
    {ω₀ u_s₀ : StripL2} {ω u_s : ℝ → StripL2}
    (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s) :
    ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω τ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_memStripH1_duhamelMild ν hν hT ω₀ hsol.2.2.2.2.2.1] with τ hτ hmem
  rwa [hsol.2.2.2.2.2.2.2.1 τ ⟨hτ.1.le, hτ.2⟩]

/-- $L^2$ norm contraction and enstrophy integral bound for a local Poiseuille solution. -/
theorem IsLocalPoiseuilleSolution.norm_le {ν : ℝ} {hν : 0 < ν} {T : ℝ} {ω₀ u_s₀ : StripL2}
    {ω u_s : ℝ → StripL2} (hsol : IsLocalPoiseuilleSolution ν hν T ω₀ u_s₀ ω u_s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖ω t‖ ≤ ‖ω₀‖ ∧ ∫ τ in (0 : ℝ)..t, stripGradNormSq (ω τ) ≤ (2 * ν)⁻¹ * ‖ω₀‖ ^ 2 := by
  have hen := (hsol.2.2.2.2.2.2.2.2.2.1 0 t le_rfl ht.1 ht.2).2; rw [hsol.1] at hen
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, stripGradNormSq (ω τ) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ stripGradNormSq_nonneg _
  exact ⟨le_of_sq_le_sq (by nlinarith) (norm_nonneg _),
    ((le_mul_inv_iff₀ (by positivity : 0 < 2 * ν)).mpr
      (by linarith [sq_nonneg ‖ω t‖])).trans_eq (mul_comm _ _)⟩

/-! ### 2. Hölder, Measurability, and Weak-Derivative Helpers -/

/-- Almost-everywhere strong measurability on $(0, T]$ from continuity on $[0, T]$. -/
lemma aemeas_of_cont {T : ℝ} {f : ℝ → StripL2} (hf : ContinuousOn f (Set.Icc 0 T)) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)) :=
  (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc

/-- Restrict a uniform pointwise bound on $[0, T]$ to an a.e. bound on $(0, T]$. -/
lemma ae_bd_Ioc {T R : ℝ} {f : ℝ → StripL2} (h : ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ R) :
    ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖f τ‖ ≤ R :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hτ ↦ h _ ⟨hτ.1.le, hτ.2⟩

/-- Finiteness of the velocity $L^\infty$ norm for $H^1$ strip vorticity. -/
lemma vel_ne_top {w : StripL2} (hw : MemStripH1 w) :
    stripPairLinfty (stripVelNonzeroX w) (stripVelNonzeroY w) ≠ ⊤ :=
  stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1 (memStripH1_projNonzeroL2 hw)

/-- Squared $L^2$ Bochner-space norm as the integral of pointwise squared norms. -/
lemma lp_norm_sq_eq {μ : Measure ℝ} {f : Lp StripL2 2 μ} : ‖f‖ ^ 2 = ∫ τ, ‖f τ‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

/-- Monotonicity of the $L^2$-in-time integral over $[0, t] \subseteq [0, T]$. -/
lemma setIntegral_sq_mono {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {g : ℝ → StripL2}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T))) :
    ∫ s in (0 : ℝ)..t, ‖g s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le (ht0.trans htT)]
  exact setIntegral_mono_set hg.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right htT h)

/-- Monotonicity of interval integrals under an a.e. scalar-multiple bound. -/
lemma intervalIntegral_mono_const_mul {T c : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hle : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), f τ ≤ c * g τ) :
    ∫ τ in (0 : ℝ)..T, f τ ≤ c * ∫ τ in (0 : ℝ)..T, g τ := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT, ← integral_const_mul]
  exact integral_mono_ae hf (hg.const_mul c) hle

/-- Almost-everywhere shear $H^1$, $L^2$, and $\partial_y$ bounds on $(0, T]$. -/
lemma ae_u_bounds {T R_u R_ω : ℝ} {ω u : ℝ → StripL2}
    (huh : ∀ t ∈ Set.Icc 0 T,
      projNonzeroL2 (u t) = 0 ∧ MemStripH1 (u t) ∧ stripPartialY (u t) = -projZeroL2 (ω t))
    (hub : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ R_u) (hωb : ∀ t ∈ Set.Icc 0 T, ‖ω t‖ ≤ R_ω) :
    ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u τ) = 0 ∧
      MemStripH1 (u τ) ∧ ‖u τ‖ ≤ R_u ∧ ‖stripPartialY (u τ)‖ ≤ R_ω :=
  (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦
    have h := huh τ ⟨hτ.1.le, hτ.2⟩
    ⟨h.1, h.2.1, hub τ ⟨hτ.1.le, hτ.2⟩,
      by rw [h.2.2, norm_neg]; exact (norm_projZeroL2_apply_le _).trans (hωb _ ⟨hτ.1.le, hτ.2⟩)⟩

private lemma rpow_sq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast (x ^ p) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

/-- Algebraic identity $(x^{-1/2})^2 = x^{-1}$ for $x \ge 0$. -/
lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [rpow_sq hx, show 2 * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

private lemma add_sq_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2]

/-- Reverse monotonicity $T^\alpha \le T^\beta$ for $0 \le T \le 1$ and $0 < \beta \le \alpha$. -/
lemma rpow_le_of_le_one {T α β : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hβ : 0 < β)
    (h : β ≤ α) : T ^ α ≤ T ^ β := by
  rcases hT0.eq_or_lt with rfl | hp
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hβ.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hp hT1 h

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) {u v : α → ℝ}
    (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ a, 0 ≤ v a) (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun a ↦ u a ^ p * v a ^ q) μ ∧
      ∫ a, u a ^ p * v a ^ q ∂μ ≤ (∫ a, u a ∂μ) ^ p * (∫ a, v a ∂μ) ^ q := by
  have hm := ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hu.1).mul
    ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hv.1)
  have hnn : ∀ a, 0 ≤ u a ^ p * v a ^ q := fun a ↦
    mul_nonneg (Real.rpow_nonneg (hu_nn a) _) (Real.rpow_nonneg (hv_nn a) _)
  have hlint : ∫⁻ a, ENNReal.ofReal (u a ^ p * v a ^ q) ∂μ ≤
      ENNReal.ofReal ((∫ a, u a ∂μ) ^ p * (∫ a, v a ∂μ) ^ q) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (f := fun a ↦ ENNReal.ofReal (u a))
      (g := fun a ↦ ENNReal.ofReal (v a))
      (ENNReal.measurable_ofReal.comp_aemeasurable hu.1.aemeasurable)
      (ENNReal.measurable_ofReal.comp_aemeasurable hv.1.aemeasurable) hp hq hpq
    simp_rw [fun a ↦ show ENNReal.ofReal (u a) ^ p * ENNReal.ofReal (v a) ^ q =
      ENNReal.ofReal (u a ^ p * v a ^ q) by rw [ENNReal.ofReal_rpow_of_nonneg (hu_nn a) hp,
        ENNReal.ofReal_rpow_of_nonneg (hv_nn a) hq, ← ENNReal.ofReal_mul (Real.rpow_nonneg
        (hu_nn a) _)]] at h
    rwa [← ofReal_integral_eq_lintegral_ofReal hu (.of_forall hu_nn),
      ← ofReal_integral_eq_lintegral_ofReal hv (.of_forall hv_nn),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hu_nn) hp,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hv_nn) hq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hu_nn) _)] at h
  have hi : Integrable (fun a ↦ u a ^ p * v a ^ q) μ := ⟨hm,
    (hasFiniteIntegral_iff_ofReal (.of_forall hnn)).mpr (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (integral_nonneg hu_nn) _)
    (Real.rpow_nonneg (integral_nonneg hv_nn) _))).mp
    ((ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn)).trans_le hlint)⟩

private lemma int_rpow_of_sqrt_le {α T C : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : ∀ τ, 0 ≤ g τ) (h : Real.sqrt (∫ τ in (0 : ℝ)..T, g τ) ≤ C) :
    (∫ τ in (0 : ℝ)..T, g τ) ^ α ≤ C ^ (2 * α) :=
  (Real.rpow_le_rpow (intervalIntegral.integral_nonneg hT fun τ _ ↦ hg τ)
    (Real.sqrt_le_iff.mp h).2 hα).trans_eq
    (by rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC, Nat.cast_ofNat])

/-- Hölder interpolation bound for $\int_0^T g(\tau)^\alpha \, d\tau$ from
$\sqrt{\int_0^T g} \le C$. -/
lemma integral_rpow_grad_le_of_sqrt_le {α T C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) (hC : 0 ≤ C) {g : ℝ → ℝ} (hg_nn : ∀ τ, 0 ≤ g τ)
    (hg_int : IntegrableOn g (Set.Ioc 0 T) volume)
    (hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, g τ) ≤ C) :
    IntegrableOn (fun τ ↦ g τ ^ α) (Set.Ioc 0 T) volume ∧
      ∫ τ in (0 : ℝ)..T, g τ ^ α ≤ T ^ (1 - α) * C ^ (2 * α) := by
  have hh := integral_rpow_mul_rpow_le hα0.le (sub_nonneg.mpr hα1.le) (add_sub_cancel α 1)
    hg_nn (fun _ ↦ zero_le_one) hg_int (integrableOn_const (hs := by simp [Real.volume_Ioc]))
  have hc : ∫ _ : ℝ, (1 : ℝ) ∂volume.restrict (Set.Ioc 0 T) = T := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]
  simp_rw [Real.one_rpow, mul_one] at hh
  rw [hc, ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT] at hh
  exact ⟨hh.1, (hh.2.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left
    (int_rpow_of_sqrt_le hα0.le hT hC hg_nn hg_bd) (Real.rpow_nonneg hT _))⟩

/-- Mixed $L^8$-in-$g_1$ and $L^2$-in-$g_2$ Hölder bound via square-root energy bounds. -/
lemma integral_eighth_half_le_of_sqrt {T C₁ C₂ : ℝ} (hT : 0 ≤ T) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) {g₁ g₂ : ℝ → ℝ} (hg₁_nn : ∀ τ, 0 ≤ g₁ τ) (hg₂_nn : ∀ τ, 0 ≤ g₂ τ)
    (hg₁_int : IntegrableOn g₁ (Set.Ioc 0 T) volume)
    (hg₂_int : IntegrableOn g₂ (Set.Ioc 0 T) volume)
    (h1 : Real.sqrt (∫ τ in (0 : ℝ)..T, g₁ τ) ≤ C₁)
    (h2 : Real.sqrt (∫ τ in (0 : ℝ)..T, g₂ τ) ≤ C₂) :
    IntegrableOn (fun τ : ℝ ↦ g₁ τ ^ ((1 : ℝ) / 8) * g₂ τ ^ ((1 : ℝ) / 2))
        (Set.Ioc 0 T) volume ∧
      ∫ τ in (0 : ℝ)..T, g₁ τ ^ ((1 : ℝ) / 8) * g₂ τ ^ ((1 : ℝ) / 2) ≤
        T ^ ((3 : ℝ) / 8) * C₁ ^ ((1 : ℝ) / 4) * C₂ := by
  obtain ⟨h14_i, h14_l⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hT hC₁ hg₁_nn hg₁_int h1
  have hcs := integral_rpow_mul_rpow_le (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (fun τ ↦ Real.rpow_nonneg (hg₁_nn τ) _) hg₂_nn h14_i hg₂_int
  simp_rw [fun τ ↦ show (g₁ τ ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 2) = g₁ τ ^ ((1 : ℝ) / 8) by
    rw [← Real.rpow_mul (hg₁_nn τ)]; norm_num] at hcs
  refine ⟨hcs.1, ?_⟩; simp_rw [← intervalIntegral.integral_of_le hT] at hcs
  have hrhs := Real.rpow_le_rpow (intervalIntegral.integral_nonneg hT fun τ _ ↦
    Real.rpow_nonneg (hg₁_nn τ) _) h14_l (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg hT _) (Real.rpow_nonneg hC₁ _), ← Real.rpow_mul hT,
    ← Real.rpow_mul hC₁] at hrhs; norm_num at hrhs
  exact hcs.2.trans ((mul_le_mul hrhs ((int_rpow_of_sqrt_le (by norm_num) hT hC₂ hg₂_nn h2
    ).trans_eq (by rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]))
    (Real.rpow_nonneg (intervalIntegral.integral_nonneg hT fun τ _ ↦ hg₂_nn τ) _)
    (by positivity)).trans_eq (by ring))

/-- Monotonicity of `stripGradNormSq` under the nonzero-mode projection. -/
lemma stripGradNormSq_projNonzeroL2_le {w : StripL2} (hw : MemStripH1 w) :
    stripGradNormSq (projNonzeroL2 w) ≤ stripGradNormSq w := by
  rw [stripGradNormSq_def, stripGradNormSq_def, stripPartialX_projNonzeroL2,
    ← projNonzeroL2_stripPartialY hw]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_projNonzeroL2_apply_le (stripPartialY w)) 2]

/-- Measurability of $\tau \mapsto \partial_x u(\tau)$ under a.e. $H^1_x$ regularity. -/
lemma aestronglyMeasurable_stripPartialX_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → StripL2} (hu : AEStronglyMeasurable u μ)
    (hh1x : ∀ᵐ a ∂μ, MemStripH1x (u a)) : AEStronglyMeasurable (fun a ↦ stripPartialX (u a)) μ := by
  let C : ℕ → StripL2 →L[ℝ] StripL2 := fun N ↦ ∑ k ∈ Finset.range N, (embedModePosCLM (k + 1)).comp
    (((Complex.I * ((k + 1 : ℕ) : ℂ)) • ContinuousLinearMap.id ℝ ModeL2).comp
      (stripModeCLM ((k + 1 : ℕ) : ℤ)))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (C N).continuous.comp_aestronglyMeasurable hu) (hh1x.mono fun a ha ↦ ?_)
  have h0 := hasSum_projModeL2_succ (stripPartialX (u a)); rw [projNonzeroL2_stripPartialX] at h0
  have happ : ∀ N, C N (u a) = ∑ k ∈ Finset.range N, stripPartialX (projModeL2 (k + 1) (u a)) :=
    fun N ↦ by simp only [C, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, stripPartialX_projModeL2]
  simpa only [happ] using
    (h0.congr_fun fun k ↦ (projModeL2_stripPartialX ha (k + 1)).symm).tendsto_sum_nat

/-- Measurability of $\tau \mapsto \partial_y u(\tau)$ under a.e. $H^1$ regularity. -/
lemma aestronglyMeasurable_stripPartialY_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → StripL2} (hu : AEStronglyMeasurable u μ)
    (hh1 : ∀ᵐ a ∂μ, MemStripH1 (u a)) : AEStronglyMeasurable (fun a ↦ stripPartialY (u a)) μ := by
  let C : ℕ → ModeL2 →L[ℂ] ModeL2 := fun M ↦ modeFourierMultiplier
    (Set.indicator {ξ : ℝ | |ξ| ≤ (M : ℝ)} fun ξ : ℝ ↦ 2 * Real.pi * Complex.I * (ξ : ℂ))
    (((by fun_prop : Continuous fun ξ : ℝ ↦
      2 * Real.pi * Complex.I * (ξ : ℂ)).stronglyMeasurable.indicator
        (isClosed_le continuous_abs continuous_const).measurableSet).aestronglyMeasurable)
    (2 * Real.pi * (M : ℝ)) (by positivity) (Eventually.of_forall fun ξ ↦ by
      by_cases hξ : |ξ| ≤ (M : ℝ)
      · simp only [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ),
          norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hξ (by positivity)
      · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ), norm_zero]
        positivity)
  have hmode : ∀ k : ℕ, AEStronglyMeasurable (fun a ↦ modeDerivY (stripModeCLM (k : ℤ) (u a))) μ :=
    fun k ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun M ↦
      (C M).continuous.comp_aestronglyMeasurable
        ((stripModeCLM (k : ℤ)).continuous.comp_aestronglyMeasurable hu)) (hh1.mono fun a ha ↦ by
      have hmk := (memStripH1_iff.mp ha).1 (k : ℤ)
      refine ((tendsto_modeFreqCutoff (modeDerivY (stripModeCLM (k : ℤ) (u a)))).comp
        tendsto_natCast_atTop_atTop).congr fun M ↦ ?_
      symm; apply modeFourier.injective; apply Lp.ext; dsimp only [C, Function.comp_apply]
      filter_upwards [coeFn_modeFourier_modeFourierMultiplier _ _ _ _ _ _,
        coeFn_modeFourier_modeFreqCutoff (M : ℝ) (modeDerivY (stripModeCLM (k : ℤ) (u a))),
        coeFn_modeFourier_modeDerivY hmk] with ξ h1 h2 h3
      rw [h1, h2, h3]; by_cases hξ : |ξ| ≤ (M : ℝ)
      · rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ),
          Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ), one_mul]
      · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ),
          Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | |ξ| ≤ (M : ℝ)} from hξ),
          zero_mul, zero_mul])
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum
    (Finset.range N) fun k _ ↦ (embedModePosCLM k).continuous.comp_aestronglyMeasurable (hmode k))
    (hh1.mono fun a ha ↦ ((hasSum_projModeL2 (stripPartialY (u a))).congr_fun fun k ↦ by
      rw [projModeL2_def, ContinuousLinearMap.comp_apply,
        stripModeCLM_stripPartialY ha]).tendsto_sum_nat)

private lemma aestronglyMeasurable_stripMulLinftyL2_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a f : α → StripL2} (ha : AEStronglyMeasurable a μ)
    (hf : AEStronglyMeasurable f μ) (ha_top : ∀ᵐ x ∂μ, eLpNorm (a x) ⊤ volume ≠ ⊤) :
    AEStronglyMeasurable (fun x ↦ stripMulLinftyL2 (a x) (f x)) μ := by
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).mpr fun w ↦ ?_
  let clampN : ℕ → ℝ → ℝ := fun N t ↦ max (-(N : ℝ)) (min (N : ℝ) t)
  have hca : ∀ N : ℕ, ∀ t : ℝ, |clampN N t| ≤ |t| := fun N t ↦ abs_le.mpr
    ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) N])
      (neg_abs_le t)), max_le (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) N])
      ((min_le_right _ _).trans (le_abs_self t))⟩
  have hwN_mem : ∀ N : ℕ, MemLp (fun z : PeriodicStrip ↦ clampN N (w z)) 2 volume := fun N ↦
    (Lp.memLp w).mono ((continuous_const.max (continuous_const.min
      continuous_id)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
      (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hca N (w z))
  let wN : ℕ → StripL2 := fun N ↦ (hwN_mem N).toLp (fun z ↦ clampN N (w z))
  have hwN_inf : ∀ N : ℕ, eLpNorm (wN N) ⊤ volume ≠ ⊤ := fun N ↦ by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (wN N))]
    refine (eLpNormEssSup_lt_top_of_ae_bound (C := (N : ℝ)) ?_).ne
    filter_upwards [(hwN_mem N).coeFn_toLp] with z hz
    rw [hz, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩
  have hwN_tend : Tendsto wN atTop (𝓝 w) := by
    have hnorm : Tendsto (fun N : ℕ ↦ ‖wN N - w‖ ^ 2) atTop (𝓝 0) := by
      have heq : ∀ N : ℕ, ‖wN N - w‖ ^ 2 = ∫ z : PeriodicStrip, (clampN N (w z) - w z) ^ 2 :=
        fun N ↦ by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (wN N) w, (hwN_mem N).coeFn_toLp] with z h1 h2
          dsimp only [wN] at h1 ⊢
          rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      simp_rw [heq]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (F := fun N : ℕ ↦ fun z : PeriodicStrip ↦ (clampN N (w z) - w z) ^ 2)
        (f := fun _ ↦ (0 : ℝ)) (fun z ↦ 4 * w z ^ 2)
        (fun N ↦ ((hwN_mem N).aestronglyMeasurable.sub (Lp.aestronglyMeasurable w)).pow 2)
        ((Lp.memLp w).integrable_sq.const_mul 4) (fun N ↦ .of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hab : |clampN N (w z) - w z| ≤ 2 * |w z| :=
            (abs_sub _ _).trans (by linarith [hca N (w z)])
          simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
            pow_le_pow_left₀ (abs_nonneg _) hab 2)
        (.of_forall fun z ↦ by
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge |w z|
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN ↦ ?_)
          have hle := abs_le.mp (hN₀.trans (Nat.cast_le.mpr hN))
          simp [clampN, min_eq_right hle.2, max_eq_right hle.1])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  have hmul_cont : ∀ N : ℕ, Continuous (fun g : StripL2 ↦ stripMulLinftyL2 (wN N) g) := fun N ↦ by
    rw [Metric.continuous_iff]; intro g₀ ε hε; let C := (eLpNorm (wN N) ⊤ volume).toReal
    refine ⟨ε / (C + 1), by positivity, fun g hg ↦ ?_⟩; rw [dist_eq_norm] at hg ⊢
    refine (norm_stripMulLinftyL2_sub_le (hwN_inf N) (hwN_inf N) g g₀).trans_lt ?_
    rw [sub_self, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume), eLpNorm_zero,
      ENNReal.toReal_zero, zero_mul, zero_add]
    have hC1 : C + 1 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left hg.le ENNReal.toReal_nonneg).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)).trans_eq
        (by field_simp [hC1]))
  let gN : ℕ → α → ℝ := fun N x ↦ ⟪a x, stripMulLinftyL2 (wN N) (f x)⟫_ℝ
  have hgN : ∀ N : ℕ, AEStronglyMeasurable (gN N) μ := fun N ↦
    (continuous_fst.inner ((hmul_cont N).comp continuous_snd)).comp_aestronglyMeasurable
      (ha.prodMk hf)
  refine aestronglyMeasurable_of_tendsto_ae atTop hgN (ha_top.mono fun x hax ↦ ?_)
  have hrew : ∀ N : ℕ, gN N x = ⟪wN N, stripMulLinftyL2 (a x) (f x)⟫_ℝ := fun N ↦ by
    dsimp only [gN]
    rw [real_inner_comm, inner_stripMulLinftyL2_left (hwN_inf N),
      stripMulLinftyL2_comm (hwN_inf N) hax, real_inner_comm, inner_stripMulLinftyL2_left hax]
  simp_rw [hrew]
  exact (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hwN_tend

private lemma inner_stripModeCLM_zero_stripAdvectNonzero_eq_all {ω : StripL2} (hω : MemStripH1 ω)
    (hinf : stripPairLinfty (stripVelNonzeroX ω) (stripVelNonzeroY ω) ≠ ⊤)
    {φ : ModeL2} (hφ : MemModeH2 φ) : ⟪stripModeCLM 0 (stripAdvectNonzero ω), φ⟫_ℂ =
      -⟪stripModeCLM 0 (stripReynoldsStress ω), modeDerivY2 φ⟫_ℂ := by
  let φr : ModeL2 := (1 / 2 : ℝ) • (φ + modeConj φ)
  let φi : ModeL2 := (1 / 2 : ℝ) • ((-Complex.I) • (φ - modeConj φ))
  have hr2 := memModeH2_smul_real (1 / 2) (memModeH2_add hφ (memModeH2_modeConj hφ))
  have hi2 := memModeH2_smul_real (1 / 2)
    (memModeH2_smul (-Complex.I) (memModeH2_sub hφ (memModeH2_modeConj hφ)))
  have hrc : modeConj φr = φr := by dsimp only [φr]; rw [map_smul, map_add, modeConj_modeConj,
    add_comm]
  have hic : modeConj φi = φi := by
    dsimp only [φi]; rw [map_smul, modeConj_smul_complex, map_sub, modeConj_modeConj, map_neg,
      Complex.conj_I, neg_neg, show Complex.I • (modeConj φ - φ) = (-Complex.I) • (φ - modeConj φ)
        by rw [neg_smul, smul_sub, smul_sub, neg_sub]]
  have hdec : φ = φr + Complex.I • φi := by
    dsimp only [φr, φi]
    rw [smul_comm Complex.I (1 / 2 : ℝ), smul_smul, show Complex.I * (-Complex.I) = 1 by
      rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul, ← smul_add,
      show (φ + modeConj φ) + (φ - modeConj φ) = (2 : ℝ) • φ by rw [two_smul]; abel,
      smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec, modeDerivY2_add hr2 (memModeH2_smul Complex.I hi2), modeDerivY2_smul _ hi2]
  rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_stripModeCLM_zero_stripAdvectNonzero_eq hω hinf hr2 hrc,
    inner_stripModeCLM_zero_stripAdvectNonzero_eq hω hinf hi2 hic]; ring

private lemma memModeH1_and_derivY_shearVelDuhamel_of_weak_pair (ν : ℝ) (hν : 0 < ν) {T : ℝ}
    {ω₀ u_s₀ : StripL2} (hu_h1 : MemStripH1 u_s₀) (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀)
    {F R : ℝ → StripL2} (hF : IntegrableOn F (Set.Ioc 0 T) volume)
    (hR : MemLp (fun τ ↦ stripModeCLM 0 (R τ)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hpair : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ∀ φ : ModeL2, MemModeH2 φ →
      ⟪stripModeCLM 0 (R τ), modeDerivY2 φ⟫_ℂ = ⟪stripModeCLM 0 (F τ), φ⟫_ℂ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemModeH1 (stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t)) ∧
      modeDerivY (stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t)) =
        -stripModeCLM 0 (duhamelMild ν hν ω₀ F t) := by
  let S := (modePoiseuilleSemigroup ν hν 0).toStronglyContinuousSemigroup
  rw [memModeH1_iff_weakDeriv]; intro φ
  have hRt := hR.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
  have hFt := hF.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have h1 := inner_stripModeCLM_zero_shearVelDuhamel_derivY ν hν u_s₀ ht.1 hRt φ
  have hinit : ⟪S.realOperator t (stripModeCLM 0 u_s₀), modeDerivY (φ.toLp 2 volume)⟫_ℂ =
      ⟪S.realOperator t (stripModeCLM 0 ω₀), φ.toLp 2 volume⟫_ℂ := by
    have hm_u := (memStripH1_iff.mp hu_h1).1 0
    rw [← neg_neg (⟪_, modeDerivY (φ.toLp 2 volume)⟫_ℂ), ← inner_modeDerivY_left
        (memModeH1_modePoiseuilleSemigroup_zero ν hν ht.1 hm_u)
        (memModeH1_of_memModeH2 (memModeH2_schwartz φ)),
      modeDerivY_modePoiseuilleSemigroup_zero ν hν t hm_u, ← stripModeCLM_stripPartialY hu_h1 0,
      hdy₀, map_neg, map_neg, inner_neg_left, neg_neg, stripModeCLM_projZeroL2,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hint_eq : ∫ s in Set.Ioc 0 t, ⟪stripModeCLM 0 (R s),
      S.realOperator (t - s) (modeDerivY2 (φ.toLp 2 volume))⟫_ℂ = ∫ s in Set.Ioc 0 t,
      ⟪S.realOperator (t - s) (stripModeCLM 0 (F s)), φ.toLp 2 volume⟫_ℂ := by
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hpair] with s hs hps
    rw [← modeDerivY2_modePoiseuilleSemigroup_zero ν hν (t - s) (memModeH2_schwartz φ),
      hps _ (memModeH2_modePoiseuilleSemigroup_zero ν hν (sub_nonneg.mpr hs.2)
        (memModeH2_schwartz φ)), modePoiseuilleSemigroup_zero_selfAdjoint]
  have hcont : Continuous (fun p : ℝ × ModeL2 ↦ S.realOperator p.1 p.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, w₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.mp
      (S.continuous_realOperator_apply w₀).continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
    have h1 : ‖S.realOperator p.1 (p.2 - w₀)‖ < ε / 2 :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((modePoiseuilleSemigroup ν hν 0).contracting_real p.1))).trans_lt
        (by rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))
    have h2 : ‖S.realOperator p.1 w₀ - S.realOperator s₀ w₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hc ((le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _)))
    rw [dist_eq_norm, show S.realOperator p.1 p.2 - S.realOperator s₀ w₀ =
      S.realOperator p.1 (p.2 - w₀) + (S.realOperator p.1 w₀ - S.realOperator s₀ w₀) by
        rw [map_sub]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hint_m : IntegrableOn (fun s ↦ S.realOperator (t - s) (stripModeCLM 0 (F s)))
      (Set.Ioc 0 t) volume := ((stripModeCLM 0).integrable_comp hFt).norm.mono'
    (hcont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
      ((stripModeCLM 0).integrable_comp hFt).1)) (.of_forall fun s ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((modePoiseuilleSemigroup ν hν 0).contracting_real (t - s))))
  let Lφ : ModeL2 →L[ℝ] ℂ := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪x, φ.toLp 2 volume⟫_ℂ, map_add' := fun x y ↦ inner_add_left x y _,
      map_smul' := fun c x ↦ by rw [RingHom.id_apply, ← algebraMap_smul ℂ c x, inner_smul_left,
        Complex.coe_algebraMap, Complex.conj_ofReal, Complex.real_smul] }
    ‖φ.toLp 2 volume‖ fun x ↦ (norm_inner_le_norm x _).trans_eq (mul_comm _ _)
  have hint_pull := Lφ.integral_comp_comm hint_m
  dsimp only [Lφ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hint_pull
  rw [h1, hinit, hint_eq, hint_pull, ← inner_add_left,
    ← modeDuhamel_def ν hν 0 (stripModeCLM 0 ω₀) (fun s ↦ stripModeCLM 0 (F s)) t,
    ← stripModeCLM_duhamelMild ν hν 0 ω₀ hFt, inner_neg_left, neg_neg]

/-- $L^\infty$ Biot–Savart velocity bound in terms of $L^2$ and $\dot{H}^1$ vorticity norms. -/
lemma stripPairLinfty_vel_le {w : StripL2} {R : ℝ} (hR : 0 ≤ R) (hw1 : MemStripH1 w)
    (hbd : ‖w‖ ≤ R) : (stripPairLinfty (stripVelNonzeroX w) (stripVelNonzeroY w)).toReal ≤
      biotSavartLinftyConst * R ^ ((3 : ℝ) / 4) * (stripGradNormSq w) ^ ((1 : ℝ) / 8) :=
  (stripPairLinfty_stripVelNonzero_le_of_memStripH1 (memStripH1_projNonzeroL2 hw1)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_projNonzeroL2_apply_le _).trans hbd) (by norm_num : (0 : ℝ) ≤ 3 / 4))
      biotSavartLinftyConst_pos.le) (Real.rpow_le_rpow (stripGradNormSq_nonneg _)
      (stripGradNormSq_projNonzeroL2_le hw1) (by norm_num : (0 : ℝ) ≤ 1 / 8))
      (Real.rpow_nonneg (stripGradNormSq_nonneg _) _)
      (mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg hR _)))

/-- One-dimensional $L^\infty$ Agmon bound for pure-shear $H^1$ strip functions. -/
lemma eLpNorm_shear_le_agmon {u : StripL2} {A B : ℝ} (hA : 0 ≤ A)
    (h0 : projNonzeroL2 u = 0) (hu1 : MemStripH1 u) (hAu : ‖u‖ ≤ A) (hBu : ‖stripPartialY u‖ ≤ B) :
    (eLpNorm u ⊤ volume).toReal ≤ Real.sqrt ((2 * Real.pi)⁻¹ * A * B) :=
  Real.le_sqrt_of_sq_le ((eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero h0 hu1).trans (by
    rw [mul_assoc (2 * Real.pi)⁻¹ ‖u‖ _, mul_assoc (2 * Real.pi)⁻¹ A B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hAu hBu (norm_nonneg _) hA) (by positivity)))

/-- Bound on $\|\partial_x \mathbb{P}_{\neq} w\|_{L^2}$ by `stripGradNormSq w ^ (1 / 2)`. -/
lemma norm_stripPartialX_projNonzeroL2_le_rpow (w : StripL2) :
    ‖stripPartialX (projNonzeroL2 w)‖ ≤ (stripGradNormSq w) ^ ((1 : ℝ) / 2) := by
  rw [stripPartialX_projNonzeroL2, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le
    (by rw [stripGradNormSq_def]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma aestronglyMeasurable_stripReynoldsStress_comp {μ : Measure ℝ} {ω : ℝ → StripL2}
    (hω_m : AEStronglyMeasurable ω μ) (hω_h1 : ∀ᵐ τ ∂μ, MemStripH1 (ω τ)) :
    AEStronglyMeasurable (fun τ ↦ stripReynoldsStress (ω τ)) μ :=
  (projZeroL2.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_stripMulLinftyL2_comp
    (stripVelNonzeroX.continuous.comp_aestronglyMeasurable hω_m)
    (stripVelNonzeroY.continuous.comp_aestronglyMeasurable hω_m)
    (hω_h1.mono fun _ h ↦ ne_top_of_le_ne_top (vel_ne_top h)
      (eLpNorm_fst_le_stripPairLinfty _ _)))).congr
    (.of_forall fun _ ↦ (stripReynoldsStress_def _).symm)

private lemma aestronglyMeasurable_stripAdvectNonzero_comp {μ : Measure ℝ} {ω : ℝ → StripL2}
    (hω_m : AEStronglyMeasurable ω μ) (hω_h1 : ∀ᵐ τ ∂μ, MemStripH1 (ω τ)) :
    AEStronglyMeasurable (fun τ ↦ stripAdvectNonzero (ω τ)) μ :=
  ((aestronglyMeasurable_stripMulLinftyL2_comp
    (stripVelNonzeroX.continuous.comp_aestronglyMeasurable hω_m)
    (aestronglyMeasurable_stripPartialX_comp hω_m
      (hω_h1.mono fun _ h ↦ memStripH1x_of_memStripH1 h))
    (hω_h1.mono fun _ h ↦ ne_top_of_le_ne_top (vel_ne_top h)
      (eLpNorm_fst_le_stripPairLinfty _ _))).add
    (aestronglyMeasurable_stripMulLinftyL2_comp
      (stripVelNonzeroY.continuous.comp_aestronglyMeasurable hω_m)
      (aestronglyMeasurable_stripPartialY_comp hω_m hω_h1) (hω_h1.mono fun _ h ↦
        ne_top_of_le_ne_top (vel_ne_top h) (eLpNorm_snd_le_stripPairLinfty _ _)))).congr
    (.of_forall fun τ ↦ (stripAdvectNonzero_def (ω τ)).symm)

/-- Measurability of `stripTotalNonlinearForcing` along measurable $H^1$ trajectories. -/
lemma aestronglyMeasurable_stripTotalNonlinearForcing_comp {μ : Measure ℝ}
    {u ω : ℝ → StripL2} (hu_m : AEStronglyMeasurable u μ) (hω_m : AEStronglyMeasurable ω μ)
    (hu_h1 : ∀ᵐ τ ∂μ, projNonzeroL2 (u τ) = 0 ∧ MemStripH1 (u τ))
    (hω_h1 : ∀ᵐ τ ∂μ, MemStripH1 (ω τ)) :
    AEStronglyMeasurable (fun τ ↦ stripTotalNonlinearForcing (u τ) (ω τ)) μ :=
  (((aestronglyMeasurable_stripMulLinftyL2_comp hu_m (aestronglyMeasurable_stripPartialX_comp
      (projNonzeroL2.continuous.comp_aestronglyMeasurable hω_m)
      (hω_h1.mono fun _ h ↦ memStripH1x_of_memStripH1 (memStripH1_projNonzeroL2 h)))
      (hu_h1.mono fun _ h ↦ eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero h.1 h.2)).add
    (aestronglyMeasurable_stripAdvectNonzero_comp hω_m hω_h1)).neg).congr
    (.of_forall fun τ ↦ (stripTotalNonlinearForcing_def (u τ) (ω τ)).symm)

/-- Pointwise Reynolds-stress quadratic bound in terms of $L^2$ and $\dot{H}^1$ norms. -/
lemma reynoldsBound_pt {R : ℝ} (hR : 0 ≤ R) {w : StripL2} (hw1 : MemStripH1 w)
    (hbd : ‖w‖ ≤ R) : (stripPairLinfty (stripVelNonzeroX w) (stripVelNonzeroY w)).toReal ^ 2 *
      ‖projNonzeroL2 w‖ ^ 2 ≤
      biotSavartLinftyConst ^ 2 * R ^ ((7 : ℝ) / 2) * (stripGradNormSq w) ^ ((1 : ℝ) / 4) := by
  have := biotSavartLinftyConst_pos.le
  have := stripGradNormSq_nonneg w
  have hst := mul_le_mul (stripPairLinfty_vel_le hR hw1 hbd) ((norm_projNonzeroL2_apply_le _).trans
    hbd) (norm_nonneg _) (by positivity)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hst 2).trans_eq ?_
  rw [mul_assoc, mul_mul_mul_comm, ← Real.rpow_add_one' hR (by norm_num), mul_pow, mul_pow,
    rpow_sq hR, rpow_sq (stripGradNormSq_nonneg _)]
  norm_num; ring

/-- Time-integrability of the pointwise Biot–Savart Reynolds-stress bound on $(0, T]$. -/
lemma integrableOn_reynoldsBound_sq {T R_ω R_H : ℝ} (hT : 0 ≤ T) (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) {ω : ℝ → StripL2}
    (hω_m : AEStronglyMeasurable ω (volume.restrict (Set.Ioc 0 T)))
    (hω_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω τ))
    (hg_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc 0 T) volume)
    (hω_bd : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖ω τ‖ ≤ R_ω)
    (hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω τ)) ≤ R_H) :
    IntegrableOn (fun τ ↦ (stripPairLinfty (stripVelNonzeroX (ω τ))
      (stripVelNonzeroY (ω τ))).toReal ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2) (Set.Ioc 0 T) volume := by
  have hmeas : AEStronglyMeasurable (fun τ ↦ (stripPairLinfty (stripVelNonzeroX (ω τ))
      (stripVelNonzeroY (ω τ))).toReal ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2)
      (volume.restrict (Set.Ioc 0 T)) :=
    ((ENNReal.measurable_toReal.comp measurable_stripPairLinfty).comp_aemeasurable
      ((stripVelNonzeroX.continuous.measurable.prodMk stripVelNonzeroY.continuous.measurable
        ).comp_aemeasurable hω_m.aemeasurable)).aestronglyMeasurable.pow 2 |>.mul
      ((projNonzeroL2.continuous.comp_aestronglyMeasurable hω_m).norm.pow 2)
  obtain ⟨h14, _⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω τ)) hg_int hg_bd
  refine (h14.const_mul (biotSavartLinftyConst ^ 2 * R_ω ^ ((7 : ℝ) / 2))).mono' hmeas ?_
  filter_upwards [hω_h1, hω_bd] with τ h1 hbd
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact reynoldsBound_pt hRω h1 hbd

/-! ### 3. Picard Step Shear Regularity, Reynolds $L^2_t L^2$, and Forcing $L^1_t L^2$ Bounds -/

private lemma shearVelDuhamel_memStripH1_and_stripPartialY_of_mode (ν : ℝ) (hν : 0 < ν)
    (u_s₀ : StripL2) {R : ℝ → StripL2} (v : StripL2) {t : ℝ}
    (hm : MemModeH1 (stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t)))
    (hdy : modeDerivY (stripModeCLM 0 (shearVelDuhamel ν hν u_s₀ R t)) = -stripModeCLM 0 v) :
    projNonzeroL2 (shearVelDuhamel ν hν u_s₀ R t) = 0 ∧
      MemStripH1 (shearVelDuhamel ν hν u_s₀ R t) ∧
      stripPartialY (shearVelDuhamel ν hν u_s₀ R t) = -projZeroL2 v := by
  let u := shearVelDuhamel ν hν u_s₀ R t
  have hnz : projNonzeroL2 u = 0 := projNonzeroL2_shearVelDuhamel ν hν u_s₀ R t
  have hh1 : MemStripH1 u := by
    dsimp only [u]; rw [← projZeroL2_shearVelDuhamel ν hν u_s₀ R t, ← projModeL2_zero]
    exact memStripH1_projModeL2_of_memModeH1 hm
  refine ⟨hnz, hh1, stripL2_ext_modes fun j ↦ ?_⟩
  rw [stripModeCLM_stripPartialY hh1 j, map_neg, stripModeCLM_projZeroL2]
  by_cases hj : j = 0
  · subst hj; rwa [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · have hj0 : stripModeCLM j u = 0 := by
      have h := congrArg (stripModeCLM j) hnz
      rwa [stripModeCLM_projNonzeroL2, ite_eq_right_iff.mpr fun h0 ↦ (hj h0).elim, map_zero] at h
    rw [hj0, modeDerivY_zero, ite_eq_right_iff.mpr fun h0 ↦ (hj h0).elim, neg_zero]

/-- Propagation of $H^1$ regularity and $\partial_y u_{\mathrm{next}} = -\mathbb{P}_0
\omega_{\mathrm{next}}$ along a Picard step. -/
theorem memStripH1_and_stripPartialY_shearVelDuhamel_picard (ν : ℝ) (hν : 0 < ν) {T : ℝ}
    {ω₀ u_s₀ : StripL2} (hu_h1 : MemStripH1 u_s₀) (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀)
    {ω_in F_in : ℝ → StripL2} (hω_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω_in τ))
    (hF : IntegrableOn F_in (Set.Ioc 0 T) volume)
    (hF0 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T),
      projZeroL2 (F_in τ) = -projZeroL2 (stripAdvectNonzero (ω_in τ)))
    (hR : MemLp (fun τ ↦ stripModeCLM 0 (stripReynoldsStress (ω_in τ))) 2
      (volume.restrict (Set.Ioc 0 T))) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    projNonzeroL2 (shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω_in τ)) t) = 0 ∧
      MemStripH1 (shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω_in τ)) t) ∧
      stripPartialY (shearVelDuhamel ν hν u_s₀ (fun τ ↦ stripReynoldsStress (ω_in τ)) t) =
        -projZeroL2 (duhamelMild ν hν ω₀ F_in t) := by
  have hp : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ∀ φ : ModeL2, MemModeH2 φ →
      ⟪stripModeCLM 0 (stripReynoldsStress (ω_in τ)), modeDerivY2 φ⟫_ℂ =
        ⟪stripModeCLM 0 (F_in τ), φ⟫_ℂ := by
    filter_upwards [hω_h1, hF0] with τ h1 h2 φ hφ
    have hF0' : stripModeCLM 0 (F_in τ) = -stripModeCLM 0 (stripAdvectNonzero (ω_in τ)) := by
      simpa [stripModeCLM_projZeroL2] using congrArg (stripModeCLM 0) h2
    rw [hF0', inner_neg_left, inner_stripModeCLM_zero_stripAdvectNonzero_eq_all h1
      (vel_ne_top h1) hφ, neg_neg]
  obtain ⟨hm, hdy⟩ := memModeH1_and_derivY_shearVelDuhamel_of_weak_pair ν hν hu_h1 hdy₀ hF hR hp ht
  exact shearVelDuhamel_memStripH1_and_stripPartialY_of_mode ν hν u_s₀ _ hm hdy

/-- Propagation of $H^1$ regularity and $\partial_y u_0 = -\mathbb{P}_0 \omega_0$ for the
homogeneous initial Picard iterate. -/
theorem memStripH1_and_stripPartialY_shearVelDuhamel_zero (ν : ℝ) (hν : 0 < ν) {T : ℝ}
    {ω₀ u_s₀ : StripL2} (hu_h1 : MemStripH1 u_s₀) (hdy₀ : stripPartialY u_s₀ = -projZeroL2 ω₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    projNonzeroL2 (shearVelDuhamel ν hν u_s₀ 0 t) = 0 ∧
      MemStripH1 (shearVelDuhamel ν hν u_s₀ 0 t) ∧
      stripPartialY (shearVelDuhamel ν hν u_s₀ 0 t) = -projZeroL2 (duhamelMild ν hν ω₀ 0 t) := by
  obtain ⟨hm, hdy⟩ := memModeH1_and_derivY_shearVelDuhamel_of_weak_pair ν hν hu_h1 hdy₀
    (F := 0) (R := 0) integrableOn_zero
    (by simp only [Pi.zero_apply, map_zero]; exact MemLp.zero)
    (Eventually.of_forall fun _ _ _ ↦ by simp) ht
  exact shearVelDuhamel_memStripH1_and_stripPartialY_of_mode ν hν u_s₀ _ hm hdy

/-- Coefficient for the $L^2_t L^2$ Reynolds-stress bound. -/
def reynoldsL2Coeff (R_ω R_H : ℝ) : ℝ :=
  biotSavartLinftyConst * R_ω ^ ((7 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4)

/-- Definitional formula for `reynoldsL2Coeff`. -/
lemma reynoldsL2Coeff_def (R_ω R_H : ℝ) :
    reynoldsL2Coeff R_ω R_H =
      biotSavartLinftyConst * R_ω ^ ((7 : ℝ) / 4) * R_H ^ ((1 : ℝ) / 4) := by rfl

/-- Nonnegativity of `reynoldsL2Coeff` for nonnegative norm bounds. -/
theorem reynoldsL2Coeff_nonneg {R_ω R_H : ℝ} (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) :
    0 ≤ reynoldsL2Coeff R_ω R_H := by
  rw [reynoldsL2Coeff_def]; have := biotSavartLinftyConst_pos.le; positivity

/-- Coefficient for the $L^1_t L^2$ self-advection bound. -/
def advectL1Coeff (R_ω R_H : ℝ) : ℝ :=
  biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((5 : ℝ) / 4)

/-- Definitional formula for `advectL1Coeff`. -/
lemma advectL1Coeff_def (R_ω R_H : ℝ) :
    advectL1Coeff R_ω R_H =
      biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * R_H ^ ((5 : ℝ) / 4) := by rfl

/-- Nonnegativity of `advectL1Coeff` for nonnegative norm bounds. -/
theorem advectL1Coeff_nonneg {R_ω R_H : ℝ} (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) :
    0 ≤ advectL1Coeff R_ω R_H := by
  rw [advectL1Coeff_def]; have := biotSavartLinftyConst_pos.le; positivity

/-- Coefficient for the $L^1_t L^2$ shear-advection bound. -/
def shearAdvectL1Coeff (R_ω R_H R_u : ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * R_H

/-- Definitional formula for `shearAdvectL1Coeff`. -/
lemma shearAdvectL1Coeff_def (R_ω R_H R_u : ℝ) :
    shearAdvectL1Coeff R_ω R_H R_u = Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * R_H := by rfl

/-- Nonnegativity of `shearAdvectL1Coeff` for $R_H \ge 0$. -/
theorem shearAdvectL1Coeff_nonneg (R_ω : ℝ) {R_H : ℝ} (hRH : 0 ≤ R_H) (R_u : ℝ) :
    0 ≤ shearAdvectL1Coeff R_ω R_H R_u := by
  rw [shearAdvectL1Coeff_def]; positivity

/-- $L^2_t([0, T]; L^2)$ bound for `stripReynoldsStress` with $T^{3/8}$ scaling. -/
theorem memLp_reynoldsStress_and_integral_sq_le {T R_ω R_H : ℝ} (hT : 0 ≤ T) (hRω : 0 ≤ R_ω)
    (hRH : 0 ≤ R_H) {ω_in : ℝ → StripL2}
    (hω_meas : AEStronglyMeasurable ω_in (volume.restrict (Set.Ioc 0 T)))
    (hω_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω_in τ))
    (hg_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω_in τ)) (Set.Ioc 0 T) volume)
    (hω_bd : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖ω_in τ‖ ≤ R_ω)
    (hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω_in τ)) ≤ R_H) :
    MemLp (fun τ ↦ stripReynoldsStress (ω_in τ)) 2 (volume.restrict (Set.Ioc 0 T)) ∧
      ∫ τ in (0 : ℝ)..T, ‖stripReynoldsStress (ω_in τ)‖ ^ 2 ≤
        reynoldsL2Coeff R_ω R_H ^ 2 * T ^ ((3 : ℝ) / 4) := by
  have hmeas := aestronglyMeasurable_stripReynoldsStress_comp hω_meas hω_h1
  have hpt : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖stripReynoldsStress (ω_in τ)‖ ^ 2 ≤
      biotSavartLinftyConst ^ 2 * R_ω ^ ((7 : ℝ) / 2) *
        (stripGradNormSq (ω_in τ)) ^ ((1 : ℝ) / 4) :=
    hω_h1.mp (hω_bd.mono fun _ hbd h1 ↦ ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_stripReynoldsStress_le (vel_ne_top h1)) 2).trans_eq (mul_pow _ _ 2)).trans
      (reynoldsBound_pt hRω h1 hbd))
  obtain ⟨hi, hl⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω_in τ)) hg_int hg_bd
  have hsq : IntegrableOn (fun τ ↦ ‖stripReynoldsStress (ω_in τ)‖ ^ 2) (Set.Ioc 0 T) volume :=
    (hi.const_mul _).mono' (hmeas.norm.pow 2)
      (hpt.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hsq,
    ((intervalIntegral_mono_const_mul hT hsq hi hpt).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))).trans_eq ?_⟩
  rw [reynoldsL2Coeff, mul_pow, mul_pow, ← Real.rpow_natCast (R_ω ^ _) 2, ← Real.rpow_mul hRω,
    ← Real.rpow_natCast (R_H ^ _) 2, ← Real.rpow_mul hRH]; norm_num; ring

/-- $L^1_t([0, T]; L^2)$ bound for `stripAdvectNonzero` with $T^{3/8}$ scaling. -/
theorem integrableOn_stripAdvectNonzero_and_integral_le {T R_ω R_H : ℝ} (hT : 0 ≤ T)
    (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) {ω_in : ℝ → StripL2}
    (hω_meas : AEStronglyMeasurable ω_in (volume.restrict (Set.Ioc 0 T)))
    (hω_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω_in τ))
    (hg_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω_in τ)) (Set.Ioc 0 T) volume)
    (hω_bd : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖ω_in τ‖ ≤ R_ω)
    (hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω_in τ)) ≤ R_H) :
    IntegrableOn (fun τ ↦ stripAdvectNonzero (ω_in τ)) (Set.Ioc 0 T) volume ∧
      ∫ τ in (0 : ℝ)..T, ‖stripAdvectNonzero (ω_in τ)‖ ≤
        advectL1Coeff R_ω R_H * T ^ ((3 : ℝ) / 8) := by
  have hmeas := aestronglyMeasurable_stripAdvectNonzero_comp hω_meas hω_h1
  have hpt : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖stripAdvectNonzero (ω_in τ)‖ ≤
      biotSavartLinftyConst * R_ω ^ ((3 : ℝ) / 4) * (stripGradNormSq (ω_in τ)) ^ ((5 : ℝ) / 8) := by
    filter_upwards [hω_h1, hω_bd] with τ h1 hbd
    refine ((norm_stripAdvectNonzero_le (vel_ne_top h1)).trans (mul_le_mul_of_nonneg_right
      (stripPairLinfty_vel_le hRω h1 hbd) (Real.sqrt_nonneg _))).trans_eq ?_
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add' (stripGradNormSq_nonneg _) (by norm_num)]
    norm_num
  obtain ⟨hi58, hl58⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 5 / 8)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω_in τ)) hg_int hg_bd
  have hint := (hi58.const_mul _).mono' hmeas hpt
  refine ⟨hint, ((intervalIntegral_mono_const_mul hT hint.norm hi58 hpt).trans
    (mul_le_mul_of_nonneg_left hl58 (mul_nonneg biotSavartLinftyConst_pos.le
      (Real.rpow_nonneg hRω _)))).trans_eq ?_⟩
  rw [advectL1Coeff]; norm_num; ring

/-- $L^1_t([0, T]; L^2)$ bound for `stripTotalNonlinearForcing`. -/
theorem integrableOn_stripTotalNonlinearForcing_and_integral_le {T R_ω R_H R_u : ℝ} (hT : 0 ≤ T)
    (hRω : 0 ≤ R_ω) (hRH : 0 ≤ R_H) (hRu : 0 ≤ R_u) {ω_in u_in : ℝ → StripL2}
    (hω_meas : AEStronglyMeasurable ω_in (volume.restrict (Set.Ioc 0 T)))
    (hu_meas : AEStronglyMeasurable u_in (volume.restrict (Set.Ioc 0 T)))
    (hω_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), MemStripH1 (ω_in τ))
    (hu_h1 : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), projNonzeroL2 (u_in τ) = 0 ∧
      MemStripH1 (u_in τ) ∧ ‖u_in τ‖ ≤ R_u ∧ ‖stripPartialY (u_in τ)‖ ≤ R_ω)
    (hg_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω_in τ)) (Set.Ioc 0 T) volume)
    (hω_bd : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖ω_in τ‖ ≤ R_ω)
    (hg_bd : Real.sqrt (∫ τ in (0 : ℝ)..T, stripGradNormSq (ω_in τ)) ≤ R_H) :
    IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_in τ) (ω_in τ)) (Set.Ioc 0 T) volume ∧
      ∫ τ in (0 : ℝ)..T, ‖stripTotalNonlinearForcing (u_in τ) (ω_in τ)‖ ≤
        shearAdvectL1Coeff R_ω R_H R_u * T ^ ((1 : ℝ) / 2) +
          advectL1Coeff R_ω R_H * T ^ ((3 : ℝ) / 8) := by
  let m : ℝ → StripL2 := fun τ ↦ stripMulLinftyL2 (u_in τ) (stripPartialX (projNonzeroL2 (ω_in τ)))
  obtain ⟨ha_i, ha_l⟩ := integrableOn_stripAdvectNonzero_and_integral_le hT hRω hRH
    hω_meas hω_h1 hg_int hω_bd hg_bd
  have hm_m := aestronglyMeasurable_stripMulLinftyL2_comp hu_meas
    (aestronglyMeasurable_stripPartialX_comp (projNonzeroL2.continuous.comp_aestronglyMeasurable
      hω_meas) (hω_h1.mono fun _ h ↦ memStripH1x_of_memStripH1 (memStripH1_projNonzeroL2 h)))
    (hu_h1.mono fun _ h ↦ eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero h.1 h.2.1)
  have hm_pt : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 T), ‖m τ‖ ≤
      Real.sqrt ((2 * Real.pi)⁻¹ * R_u * R_ω) * (stripGradNormSq (ω_in τ)) ^ ((1 : ℝ) / 2) :=
    hu_h1.mp (hω_h1.mono fun τ _ hu ↦ (norm_stripMulLinftyL2_le
      (eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hu.1 hu.2.1)).trans
      (mul_le_mul (eLpNorm_shear_le_agmon hRu hu.1 hu.2.1 hu.2.2.1 hu.2.2.2)
        (norm_stripPartialX_projNonzeroL2_le_rpow _) (norm_nonneg _) (Real.sqrt_nonneg _)))
  obtain ⟨h12_i, h12_l⟩ := integral_rpow_grad_le_of_sqrt_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hT hRH (fun τ ↦ stripGradNormSq_nonneg (ω_in τ)) hg_int hg_bd
  have hm_i : IntegrableOn m (Set.Ioc 0 T) volume := (h12_i.const_mul _).mono' hm_m hm_pt
  have ht_i : IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_in τ) (ω_in τ))
      (Set.Ioc 0 T) volume := by
    rw [show (fun τ ↦ stripTotalNonlinearForcing (u_in τ) (ω_in τ)) =
      fun τ ↦ -(m τ + stripAdvectNonzero (ω_in τ)) from funext fun τ ↦
        stripTotalNonlinearForcing_def _ _]
    exact (hm_i.add ha_i).neg
  refine ⟨ht_i, ?_⟩
  have hm_l : ∫ τ in (0 : ℝ)..T, ‖m τ‖ ≤ shearAdvectL1Coeff R_ω R_H R_u * T ^ ((1 : ℝ) / 2) := by
    refine ((intervalIntegral_mono_const_mul hT hm_i.norm h12_i hm_pt).trans
      (mul_le_mul_of_nonneg_left h12_l (Real.sqrt_nonneg _))).trans_eq ?_
    rw [shearAdvectL1Coeff]; norm_num; ring
  have hs_l : ∫ τ in (0 : ℝ)..T, ‖stripTotalNonlinearForcing (u_in τ) (ω_in τ)‖ ≤
      (∫ τ in (0 : ℝ)..T, ‖m τ‖) + ∫ τ in (0 : ℝ)..T, ‖stripAdvectNonzero (ω_in τ)‖ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT, ← integral_add hm_i.norm ha_i.norm]
    exact integral_mono_ae ht_i.norm (hm_i.norm.add ha_i.norm) (.of_forall fun _ ↦ by
      dsimp only; rw [stripTotalNonlinearForcing_def, norm_neg]; exact norm_add_le _ _)
  linarith

end Papers.arxiv_2108_11602
