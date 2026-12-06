module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
public import Papers.arxiv_2105_13063.DiskOperators
public import Papers.arxiv_2105_13063.EllipticPDE
public import Papers.arxiv_2105_13063.PerturbationRecursion
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2105_13063.EllipticWeyl
import Papers.arxiv_2105_13063.PoissonSobolev
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Wirtinger Integration by Parts and Perturbation Telescoping on the Unit Disk

This module establishes the anti-holomorphy and interior smoothness of the conjugate disk Beurling
operator $\mathcal{K}_{\overline{z}}$ (`diskBeurlingConjOp`), proves weak Wirtinger integration by
parts on the unit disk against $C_c^1(\mathbb{D})$ test functions, derives the distributional
Laplacian identities for $F_0 = \mathcal{P}[H]$ and $F_{n+1} = \mathcal{K}[\psi]$, and proves the
inductive partial-sum telescoping identity reducing $\langle S_m \mid |\omega'|^2 \mathcal{M}\phi
\rangle$ and $\langle s_m \mid \mathcal{L}\varphi \rangle$ to the single boundary-index remainder
$-\tau^{m+1} \langle (\overline{\omega'}/\omega') \partial F_m \mid \partial \phi \rangle$.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `contDiffOn_ball_diskBeurlingConjOp`, `wirtingerDeriv_diskBeurlingConjOp_eq_zero`: interior
  $C^\infty$ regularity and anti-holomorphy $\partial(\mathcal{K}_{\overline{z}}\varphi) = 0$ on
  `Metric.ball 0 1` for $\varphi \in L^1(\mathbb{D})$.
* `setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn`,
  `setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn`,
  `setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_mrWirtCLM`,
  `setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn_mrWirtCLM`,
  `setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_fderiv`,
  `setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn_fderiv`: weak Wirtinger
  integration by parts on `unitDisk` against $C_c^1(\mathbb{D})$ test functions.
* `wirtingerDeriv_conjWirtingerDeriv_eq_conjWirtingerDeriv_wirtingerDeriv`,
  `isClassicalEllipticSol_zero_diskPoissonOp`,
  `setIntegral_unitDisk_diskPoissonOp_mul_wirtinger_conjWirtinger`,
  `setIntegral_unitDisk_diskGreenDerivOp_mul_wirtinger_conjWirtinger`,
  `setIntegral_unitDisk_diskPerturbTerm_succ_mul_wirtinger_conjWirtinger`: distributional
  $\partial \overline{\partial}$ identities for $\mathcal{P}[H]$, $\mathcal{K}[\psi]$, and
  $F_{n+1}$.
* `hasWeakFDerivOn_diskPoissonOp`, `hasWeakFDerivOn_fderiv_diskGreenDerivOp_of_memLp`,
  `hasWeakFDerivOn_diskPerturbTerm`,
  `setIntegral_unitDisk_diskPerturbPartialSum_mul_diskPulledBackNumOp`,
  `setIntegral_domainPerturbPartialSum_mul_perturbationEllipticOp`,
  `isClassicalEllipticSol_zero_domainPerturbTerm_zero`,
  `setIntegral_domainPerturbTerm_succ_mul_wirtinger_conjWirtinger`: weak differentiability of
  $F_k$, classical/distributional term equations `\eqref{f0-prob}` and `\eqref{fn-prob}`, and the
  partial-sum telescoping identity on $\mathbb{D}$ and $\varOmega$, proved under standard Lean
  axioms.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Section 2 perturbation term
problems `\eqref{f0-prob}`, `\eqref{fn-prob}`, `\eqref{Fn-prob}` (lines 178--210) and Section 3
distributional identities and partial-sum telescoping (lines 396--427).

## Formalization notes

None.
-/

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate Distributions ENNReal NNReal Real Topology

noncomputable section

public section

namespace Papers.arxiv_2105_13063

/-! ### 1. Anti-holomorphy and interior smoothness of `diskBeurlingConjOp` -/

private def diskBeurlingConjHolomorphic (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, φ ζ / (1 - ζ * w) ^ 2

private lemma diskBeurlingConjOp_eq_holomorphic_comp_conj (φ : ℂ → ℂ) (z : ℂ) :
    diskBeurlingConjOp φ z = diskBeurlingConjHolomorphic φ (starRingEnd ℂ z) :=
  diskBeurlingConjOp_def φ z

private lemma one_sub_mul_ne_zero_of_le_of_lt {ζ w : ℂ} (hζ : ‖ζ‖ ≤ 1) (hw : ‖w‖ < 1) :
    1 - ζ * w ≠ 0 := fun h ↦ by
  have h1 : (1 : ℝ) = ‖ζ * w‖ := by rw [← norm_one (α := ℂ), sub_eq_zero.mp h]
  rw [norm_mul] at h1; nlinarith [norm_nonneg ζ, norm_nonneg w]

private lemma integrable_div_pow_two_ball {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1) volume) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    Integrable (fun ζ ↦ φ ζ / (1 - ζ * w₀) ^ 2)
      ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
  have hcont : ContinuousOn (fun ζ ↦ ((1 - ζ * w₀) ^ 2)⁻¹) (Metric.closedBall (0 : ℂ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun ζ hζ ↦ pow_ne_zero 2
      (one_sub_mul_ne_zero_of_le_of_lt (mem_closedBall_zero_iff.mp hζ) hw₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine (hφ.norm.const_mul M).mono'
    (hφ.aestronglyMeasurable.mul
      ((hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  rw [div_eq_mul_inv, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM ζ (ball_subset_closedBall hζ)) (norm_nonneg _)

private lemma hasDerivAt_diskBeurlingConjHolomorphic {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1) volume) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (diskBeurlingConjHolomorphic φ)
      ((Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, 2 * ζ * φ ζ / (1 - ζ * w₀) ^ 3) w₀ := by
  have hw₀1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  let r₀ : ℝ := (1 - ‖w₀‖) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let R₁ : ℝ := (1 + ‖w₀‖) / 2
  have hR₁ : R₁ < 1 := by dsimp [R₁]; linarith
  let s : Set ℂ := Metric.ball w₀ r₀
  let F : ℂ → ℂ → ℂ := fun w ζ ↦ φ ζ / (1 - ζ * w) ^ 2
  let F' : ℂ → ℂ → ℂ := fun w ζ ↦ 2 * ζ * φ ζ / (1 - ζ * w) ^ 3
  have hden_ge : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, 1 - R₁ ≤ ‖1 - ζ * w‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ w hw
    have hw_lt : ‖w‖ < R₁ := by
      have h1 : ‖w - w₀‖ < r₀ := mem_ball_iff_norm.mp hw
      have h2 := norm_add_le (w - w₀) w₀
      simp only [sub_add_cancel] at h2; dsimp [r₀, R₁] at *; linarith
    have hmul_le : ‖ζ * w‖ ≤ R₁ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hζ).le (norm_nonneg _)).trans
        (by linarith)
    linarith [norm_sub_norm_le (1 : ℂ) (ζ * w), norm_one (α := ℂ)]
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (F w) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
    filter_upwards [ball_mem_nhds w₀ hr₀] with w hw
    have hw1 : ‖w‖ < 1 := by
      have h1 := mem_ball_iff_norm.mp hw
      have h2 := norm_add_le (w - w₀) w₀
      simp only [sub_add_cancel] at h2; dsimp [r₀] at *; linarith
    exact (integrable_div_pow_two_ball hφ hw1).aestronglyMeasurable
  have hF_int : Integrable (F w₀) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) :=
    integrable_div_pow_two_ball hφ hw₀1
  have hF'_meas :
      AEStronglyMeasurable (F' w₀) ((volume : Measure ℂ).restrict (Metric.ball 0 1)) := by
    have hker : ContinuousOn (fun ζ ↦ 2 * ζ / (1 - ζ * w₀) ^ 3) (Metric.ball 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦ pow_ne_zero 3
        (one_sub_mul_ne_zero_of_le_of_lt (mem_ball_zero_iff.mp hζ).le hw₀1)
    exact ((hker.aestronglyMeasurable measurableSet_ball).mul hφ.aestronglyMeasurable).congr
      (Eventually.of_forall fun ζ ↦ by dsimp [F']; ring)
  have h_bound : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, ‖F' w ζ‖ ≤ (2 * (1 - R₁)⁻¹ ^ 3) * ‖φ ζ‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hden_ge] with ζ hζ hden w hw
    have hζ1 : ‖ζ‖ ≤ 1 := (mem_ball_zero_iff.mp hζ).le
    have hinv_le : (‖1 - ζ * w‖)⁻¹ ^ 3 ≤ (1 - R₁)⁻¹ ^ 3 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (sub_pos.mpr hR₁) (hden w hw)) 3
    rw [show F' w ζ = 2 * ζ * φ ζ / (1 - ζ * w) ^ 3 from rfl, div_eq_mul_inv, norm_mul, norm_mul,
      norm_mul, norm_ofNat, norm_inv, norm_pow, ← inv_pow]
    calc 2 * ‖ζ‖ * ‖φ ζ‖ * (‖1 - ζ * w‖)⁻¹ ^ 3
        ≤ 2 * 1 * ‖φ ζ‖ * (1 - R₁)⁻¹ ^ 3 := by
          gcongr
      _ = (2 * (1 - R₁)⁻¹ ^ 3) * ‖φ ζ‖ := by ring
  have h_diff : ∀ᵐ ζ ∂(volume : Measure ℂ).restrict (Metric.ball 0 1),
      ∀ w ∈ s, HasDerivAt (fun t ↦ F t ζ) (F' w ζ) w := by
    filter_upwards [hden_ge] with ζ hden w hw
    have hne : 1 - ζ * w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hR₁) (hden w hw))
    have hden_der : HasDerivAt (fun t : ℂ ↦ 1 - ζ * t) (-ζ) w := by
      simpa using ((hasDerivAt_id w).const_mul ζ).const_sub (1 : ℂ)
    exact ((hasDerivAt_const w (φ ζ)).div (hden_der.pow 2) (pow_ne_zero 2 hne)).congr_deriv
      (by dsimp [F']; field_simp [hne]; ring)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr₀)
    hF_meas hF_int hF'_meas h_bound (hφ.norm.const_mul _) h_diff).2).const_mul (Real.pi : ℂ)⁻¹

/-- For any $\varphi \in L^1(\mathbb{D})$, `diskBeurlingConjOp φ` is smooth ($C^n$ for all $n$) on
the open unit disk `Metric.ball 0 1`. -/
theorem contDiffOn_ball_diskBeurlingConjOp {n : WithTop ℕ∞} {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1) volume) :
    ContDiffOn ℝ n (diskBeurlingConjOp φ) (Metric.ball 0 1) := by
  have hd : DifferentiableOn ℂ (diskBeurlingConjHolomorphic φ) (Metric.ball 0 1) := fun w hw ↦
    (hasDerivAt_diskBeurlingConjHolomorphic hφ hw).differentiableAt.differentiableWithinAt
  have hcd : ContDiffOn ℝ ⊤ (diskBeurlingConjOp φ) (Metric.ball 0 1) := by
    rw [funext (diskBeurlingConjOp_eq_holomorphic_comp_conj φ)]
    exact ((hd.contDiffOn isOpen_ball).restrict_scalars ℝ).comp
      Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by
        simpa [mem_ball_zero_iff, Complex.norm_conj] using mem_ball_zero_iff.mp hz
  exact hcd.of_le le_top

/-- For any $\varphi \in L^1(\mathbb{D})$ and $z \in \mathbb{D}$, `diskBeurlingConjOp φ` is
anti-holomorphic at $z$: $\partial(\mathcal{K}_{\overline{z}}\varphi)(z) = 0$. -/
theorem wirtingerDeriv_diskBeurlingConjOp_eq_zero {φ : ℂ → ℂ}
    (hφ : IntegrableOn φ (Metric.ball (0 : ℂ) 1) volume) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.wirtingerDeriv (diskBeurlingConjOp φ) z 1 = 0 := by
  have hconj : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, Complex.norm_conj] using mem_ball_zero_iff.mp hz
  set c := (Real.pi : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1,
    2 * ζ * φ ζ / (1 - ζ * starRingEnd ℂ z) ^ 3
  have hder := (hasDerivAt_diskBeurlingConjHolomorphic hφ hconj).hasFDerivAt.restrictScalars ℝ
  have hfderiv : HasFDerivAt (diskBeurlingConjOp φ) (Complex.mrWirtCLM 0 c) z := by
    rw [funext (diskBeurlingConjOp_eq_holomorphic_comp_conj φ)]
    refine (hder.comp z (Complex.conjCLE.hasFDerivAt (x := z))).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.mr_wirtCLM_apply, zero_mul,
      zero_add]
    ring
  simpa only [Complex.planarWirtingerDeriv_apply] using
    (Complex.beurling_wirtingerDeriv_of_hasFDerivAt hfderiv).1

/-! ### 2. Weak Wirtinger integration by parts on `unitDisk` -/

private lemma tsupport_comp_subset_of_zero {α β : Type*} [Zero α] [Zero β] {g : α → β}
    {f : ℂ → α} (hg0 : g 0 = 0) :
    tsupport (fun z ↦ g (f z)) ⊆ tsupport f :=
  closure_minimal (fun z hz ↦ subset_tsupport f fun hf0 ↦ hz (by dsimp only; rw [hf0, hg0]))
    (isClosed_tsupport f)

private lemma setIntegral_unitDisk_mul_fderiv_real_of_hasWeakLineDerivOn {u u' : ℂ → ℂ} {v : ℂ}
    (h : TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) unitDisk u u' v) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * (fderiv ℝ ψ z v : ℂ) =
      -∫ z in (unitDisk : Set ℂ), u' z * (ψ z : ℂ) := by
  have hψΩ : tsupport ψ ⊆ (unitDisk : Set ℂ) := hψs
  obtain ⟨χ, hχ, -, hχ1, hχc, hχΩ⟩ := hψc.isCompact.exists_contDiff_cutoff unitDisk.isOpen hψΩ
  let Φ : 𝓓(unitDisk, ℝ) := ⟨χ, hχ, hχc, hχΩ⟩
  have hprod := h.contDiffOn_smul_of_ne_zero hψ.contDiffOn one_ne_zero
  have hibp := hprod.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have hlhs : ∫ z, lineDeriv ℝ (Φ : ℂ → ℝ) z v • (ψ z • u z) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz : z ∈ tsupport ψ
    · have hev : (Φ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds (hχ1 hz)] with w hw
        exact interior_subset hw
      rw [hev.lineDeriv_eq, (differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
      simp
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero]
  have hrhs_eq : (fun z ↦ (Φ : ℂ → ℝ) z • (ψ z • u' z + fderiv ℝ ψ z v • u z)) =
      fun z ↦ ψ z • u' z + fderiv ℝ ψ z v • u z := by
    ext z
    by_cases hz : z ∈ tsupport ψ
    · have hz1 : χ z = 1 := interior_subset (hχ1 hz)
      change χ z • _ = _; rw [hz1, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
      simp
  rw [hlhs, hrhs_eq, eq_comm, neg_eq_zero] at hibp
  have hdψ_cont : Continuous (fun z ↦ fderiv ℝ ψ z v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_supp : HasCompactSupport (fun z ↦ fderiv ℝ ψ z v) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) (zero_apply v)
  have hdψ_sub : tsupport (fun z ↦ fderiv ℝ ψ z v) ⊆ (unitDisk : Set ℂ) :=
    (tsupport_comp_subset_of_zero (g := fun L : ℂ →L[ℝ] ℝ ↦ L v)
      (zero_apply v)).trans ((tsupport_fderiv_subset ℝ).trans hψΩ)
  have hint1 : Integrable (fun z ↦ ψ z • u' z) volume :=
    MeasureTheory.LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      h.locallyIntegrableOn_deriv hψ.continuous hψc hψΩ
  have hint2 : Integrable (fun z ↦ fderiv ℝ ψ z v • u z) volume :=
    MeasureTheory.LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
      h.locallyIntegrableOn hdψ_cont hdψ_supp hdψ_sub
  rw [integral_add hint1 hint2] at hibp
  have heq : ∫ z, fderiv ℝ ψ z v • u z = -∫ z, ψ z • u' z := by
    rw [add_comm] at hibp; exact eq_neg_of_add_eq_zero_left hibp
  have hset1 : ∫ z in (unitDisk : Set ℂ), u z * (fderiv ℝ ψ z v : ℂ) =
      ∫ z, fderiv ℝ ψ z v • u z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hdψ_sub hm))]; simp]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [Complex.real_smul, mul_comm])
  have hset2 : ∫ z in (unitDisk : Set ℂ), u' z * (ψ z : ℂ) = ∫ z, ψ z • u' z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hψΩ hm))]; simp]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [Complex.real_smul, mul_comm])
  rw [hset1, hset2, heq]

private lemma integrableOn_unitDisk_mul_of_locallyIntegrableOn {u η : ℂ → ℂ}
    (hu : LocallyIntegrableOn u unitDisk volume) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun z ↦ u z * η z) (unitDisk : Set ℂ) volume :=
  (MeasureTheory.LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport hu
    hη hηc hηs).integrableOn

private lemma setIntegral_unitDisk_mul_fderiv_of_hasWeakLineDerivOn {u u' : ℂ → ℂ} {v : ℂ}
    (h : TauCeti.HasWeakLineDerivOn (volume : Measure ℂ) unitDisk u u' v) {η : ℂ → ℂ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * fderiv ℝ η z v =
      -∫ z in (unitDisk : Set ℂ), u' z * η z := by
  have hfd_split (z : ℂ) : fderiv ℝ η z v =
      (fderiv ℝ (fun w ↦ (η w).re) z v : ℂ) +
        Complex.I * (fderiv ℝ (fun w ↦ (η w).im) z v : ℂ) := by
    have hd := (hη.differentiable one_ne_zero z).hasFDerivAt
    have hre : fderiv ℝ (fun w ↦ (η w).re) z = Complex.reCLM.comp (fderiv ℝ η z) :=
      (Complex.reCLM.hasFDerivAt.comp z hd).fderiv
    have him : fderiv ℝ (fun w ↦ (η w).im) z = Complex.imCLM.comp (fderiv ℝ η z) :=
      (Complex.imCLM.hasFDerivAt.comp z hd).fderiv
    rw [hre, him]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm Complex.I, Complex.re_add_im]
  have hreal (L : ℂ →L[ℝ] ℝ) :
      IntegrableOn (fun z ↦ u z * (fderiv ℝ (fun w ↦ L (η w)) z v : ℂ)) (unitDisk : Set ℂ) volume ∧
      IntegrableOn (fun z ↦ u' z * (L (η z) : ℂ)) (unitDisk : Set ℂ) volume ∧
      ∫ z in (unitDisk : Set ℂ), u z * (fderiv ℝ (fun w ↦ L (η w)) z v : ℂ) =
        -∫ z in (unitDisk : Set ℂ), u' z * (L (η z) : ℂ) := by
    let ψ : ℂ → ℝ := fun w ↦ L (η w)
    have hψ : ContDiff ℝ 1 ψ := L.contDiff.comp hη
    have hc : HasCompactSupport ψ := hηc.comp_left (map_zero L)
    have hs : tsupport ψ ⊆ Metric.ball (0 : ℂ) 1 :=
      (tsupport_comp_subset_of_zero (map_zero L)).trans hηs
    refine ⟨integrableOn_unitDisk_mul_of_locallyIntegrableOn h.locallyIntegrableOn
      (Complex.continuous_ofReal.comp
        ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (((hc.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℝ ↦ T v) (zero_apply v)).comp_left
        Complex.ofReal_zero)
      ((tsupport_comp_subset_of_zero (f := fun z ↦ fderiv ℝ ψ z v) Complex.ofReal_zero).trans
        ((tsupport_comp_subset_of_zero (g := fun T : ℂ →L[ℝ] ℝ ↦ T v)
          (zero_apply v)).trans ((tsupport_fderiv_subset ℝ).trans hs))),
      integrableOn_unitDisk_mul_of_locallyIntegrableOn h.locallyIntegrableOn_deriv
        (Complex.continuous_ofReal.comp hψ.continuous) (hc.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset_of_zero (f := ψ) Complex.ofReal_zero).trans hs),
      setIntegral_unitDisk_mul_fderiv_real_of_hasWeakLineDerivOn h hψ hc hs⟩
  obtain ⟨hl₁, hr₁, hi₁⟩ := hreal Complex.reCLM
  obtain ⟨hl₂, hr₂, hi₂⟩ := hreal Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hl₁ hr₁ hi₁ hl₂ hr₂ hi₂
  have hlhs : (fun z ↦ u z * fderiv ℝ η z v) =
      fun z ↦ u z * (fderiv ℝ (fun w ↦ (η w).re) z v : ℂ) +
        Complex.I * (u z * (fderiv ℝ (fun w ↦ (η w).im) z v : ℂ)) := by
    ext z; rw [hfd_split z]; ring
  have hrhs : (fun z ↦ u' z * η z) =
      fun z ↦ u' z * ((η z).re : ℂ) + Complex.I * (u' z * ((η z).im : ℂ)) := by
    ext z
    calc u' z * η z = u' z * (((η z).re : ℂ) + ((η z).im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
      _ = u' z * ((η z).re : ℂ) + Complex.I * (u' z * ((η z).im : ℂ)) := by ring
  rw [hlhs, hrhs, integral_add hl₁ (hl₂.const_mul Complex.I),
    integral_add hr₁ (hr₂.const_mul Complex.I), integral_const_mul, integral_const_mul, hi₁, hi₂]
  ring

private lemma setIntegral_unitDisk_mul_dirComb_of_hasWeakFDerivOn (s : ℂ) {u : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u D)
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * ((2 : ℂ)⁻¹ * (fderiv ℝ η z 1 + s * fderiv ℝ η z Complex.I)) =
      -∫ z in (unitDisk : Set ℂ), (2 : ℂ)⁻¹ * (D z 1 + s * D z Complex.I) * η z := by
  have hi (v : ℂ) : IntegrableOn (fun z ↦ u z * fderiv ℝ η z v) (unitDisk : Set ℂ) volume :=
    integrableOn_unitDisk_mul_of_locallyIntegrableOn h.locallyIntegrableOn
      ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hηc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) (zero_apply v))
      ((tsupport_comp_subset_of_zero (g := fun L : ℂ →L[ℝ] ℂ ↦ L v)
        (zero_apply v)).trans ((tsupport_fderiv_subset ℝ).trans hηs))
  have hj (v : ℂ) : IntegrableOn (fun z ↦ D z v * η z) (unitDisk : Set ℂ) volume :=
    integrableOn_unitDisk_mul_of_locallyIntegrableOn
      (h.hasWeakLineDerivOn v).locallyIntegrableOn_deriv hη.continuous hηc hηs
  have hlhs : (fun z ↦ u z * ((2 : ℂ)⁻¹ * (fderiv ℝ η z 1 + s * fderiv ℝ η z Complex.I))) =
      fun z ↦ (2 : ℂ)⁻¹ * (u z * fderiv ℝ η z 1 + s * (u z * fderiv ℝ η z Complex.I)) := by
    ext z; ring
  have hrhs : (fun z ↦ (2 : ℂ)⁻¹ * (D z 1 + s * D z Complex.I) * η z) =
      fun z ↦ (2 : ℂ)⁻¹ * (D z 1 * η z + s * (D z Complex.I * η z)) := by ext z; ring
  rw [hlhs, hrhs, integral_const_mul, integral_add (hi 1) ((hi Complex.I).const_mul s),
    integral_const_mul, integral_const_mul, integral_add (hj 1) ((hj Complex.I).const_mul s),
    integral_const_mul,
    setIntegral_unitDisk_mul_fderiv_of_hasWeakLineDerivOn (h.hasWeakLineDerivOn 1) hη hηc hηs,
    setIntegral_unitDisk_mul_fderiv_of_hasWeakLineDerivOn (h.hasWeakLineDerivOn Complex.I)
      hη hηc hηs]
  ring

/-- Weak $\partial$-integration by parts on `unitDisk` against $\eta \in C_c^1(\mathbb{D})$. -/
theorem setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn {u : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u D)
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.wirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), (2 : ℂ)⁻¹ * (D z 1 - Complex.I * D z Complex.I) * η z := by
  simpa only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one, sub_eq_add_neg, neg_mul] using
    setIntegral_unitDisk_mul_dirComb_of_hasWeakFDerivOn (-Complex.I) h hη hηc hηs

/-- Weak $\overline{\partial}$-integration by parts on `unitDisk` against
$\eta \in C_c^1(\mathbb{D})$. -/
theorem setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn {u : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u D)
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.conjWirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), (2 : ℂ)⁻¹ * (D z 1 + Complex.I * D z Complex.I) * η z := by
  simpa only [TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one] using
    setIntegral_unitDisk_mul_dirComb_of_hasWeakFDerivOn Complex.I h hη hηc hηs

/-- Weak $\partial$-integration by parts on `unitDisk` specialized to `Complex.mrWirtCLM`. -/
theorem setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_mrWirtCLM {u a b : ℂ → ℂ}
    (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u
      (fun z ↦ Complex.mrWirtCLM (a z) (b z)))
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.wirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), a z * η z := by
  rw [setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn h hη hηc hηs]
  congr 1; refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
  simp only [Complex.mr_wirtCLM_apply, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Weak $\overline{\partial}$-integration by parts on `unitDisk` specialized to
`Complex.mrWirtCLM`. -/
theorem setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn_mrWirtCLM {u a b : ℂ → ℂ}
    (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u
      (fun z ↦ Complex.mrWirtCLM (a z) (b z)))
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.conjWirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), b z * η z := by
  rw [setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn h hη hηc hηs]
  congr 1; refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
  simp only [Complex.mr_wirtCLM_apply, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Weak $\partial$-integration by parts on `unitDisk` specialized to `fderiv ℝ u`. -/
theorem setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_fderiv {u : ℂ → ℂ}
    (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u (fderiv ℝ u))
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.wirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), TauCeti.wirtingerDeriv u z 1 * η z := by
  rw [setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn h hη hηc hηs]
  congr 1; refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
  rw [TauCeti.wirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]

/-- Weak $\overline{\partial}$-integration by parts on `unitDisk` specialized to `fderiv ℝ u`. -/
theorem setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn_fderiv {u : ℂ → ℂ}
    (h : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u (fderiv ℝ u))
    {η : ℂ → ℂ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), u z * TauCeti.conjWirtingerDeriv η z 1 =
      -∫ z in (unitDisk : Set ℂ), TauCeti.conjWirtingerDeriv u z 1 * η z := by
  rw [setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn h hη hηc hηs]
  congr 1; refine setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ ?_
  rw [TauCeti.conjWirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one]

/-! ### 3. Distributional identities for `diskPoissonOp` and `diskGreenDerivOp` -/

/-- Commutativity of $\partial$ and $\overline{\partial}$ on $C^2$ functions:
$\partial(\overline{\partial}\phi)(z) = \overline{\partial}(\partial\phi)(z)$. -/
theorem wirtingerDeriv_conjWirtingerDeriv_eq_conjWirtingerDeriv_wirtingerDeriv {ϕ : ℂ → ℂ}
    {z : ℂ} (hϕ : ContDiffAt ℝ 2 ϕ z) :
    TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1 =
      TauCeti.conjWirtingerDeriv (fun ζ ↦ TauCeti.wirtingerDeriv ϕ ζ 1) z 1 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ ϕ) z :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfderiv_comb (s v : ℂ) :
      fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ w 1 + s * fderiv ℝ ϕ w Complex.I)) z v =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ ϕ w 1) z v +
          s * fderiv ℝ (fun w ↦ fderiv ℝ ϕ w Complex.I) z v) := by
    have hd : HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ w 1 + s * fderiv ℝ ϕ w Complex.I))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ ϕ w 1) z +
          s • fderiv ℝ (fun w ↦ fderiv ℝ ϕ w Complex.I) z)) z :=
      ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.add
        ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.const_mul s)).const_mul (2 : ℂ)⁻¹
    rw [hd.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]
  have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ ϕ w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ ϕ w Complex.I) z 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const _),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simpa using ((hϕ.isSymmSndFDerivAt (by simp)).eq 1 Complex.I).symm
  have hdbar : (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) =
      fun ζ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ ζ 1 + Complex.I * fderiv ℝ ϕ ζ Complex.I) := by
    ext ζ; rw [TauCeti.conjWirtingerDeriv_apply]; simp [smul_eq_mul]
  have hdz : (fun ζ ↦ TauCeti.wirtingerDeriv ϕ ζ 1) =
      fun ζ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ ζ 1 + (-Complex.I) * fderiv ℝ ϕ ζ Complex.I) := by
    ext ζ; rw [TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul, sub_eq_add_neg, neg_mul]
  rw [hdbar, hdz, TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]
  rw [hfderiv_comb Complex.I 1, hfderiv_comb Complex.I Complex.I,
    hfderiv_comb (-Complex.I) 1, hfderiv_comb (-Complex.I) Complex.I, hsymm]
  ring

/-- For circle-integrable boundary data $H$, `diskPoissonOp H` is a classical solution of
`perturbationEllipticOp 0 f = 0` on `unitDisk`. -/
theorem isClassicalEllipticSol_zero_diskPoissonOp {H : ℂ → ℂ} (hH : CircleIntegrable H 0 1) :
    IsClassicalEllipticSol 0 (diskPoissonOp H) unitDisk := by
  have hcd : ContDiffOn ℝ 2 (diskPoissonOp H) unitDisk :=
    (contDiffOn_ball_diskPoissonOp hH).of_le (by simp)
  refine ⟨hcd, fun z hz ↦ ?_⟩
  have h4 := four_mul_perturbationEllipticOp_zero_eq
    (hcd.contDiffAt (unitDisk.isOpen.mem_nhds hz))
  rw [(harmonicOnNhd_re_diskPoissonOp hH z hz).2.self_of_nhds,
    (harmonicOnNhd_im_diskPoissonOp hH z hz).2.self_of_nhds] at h4
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero] at h4
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- Harmonic base-case distributional identity (`n = 0`): for circle-integrable $H$ and
$\phi \in C_c^2(\mathbb{D})$, $\int_{\mathbb{D}} \mathcal{P}[H](z)\,
\partial\overline{\partial}\phi(z)\, d\mu(z) = 0$. -/
theorem setIntegral_unitDisk_diskPoissonOp_mul_wirtinger_conjWirtinger {H : ℂ → ℂ}
    (hH : CircleIntegrable H 0 1) {ϕ : ℂ → ℂ} (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hϕs : tsupport ϕ ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), diskPoissonOp H z *
        TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1 = 0 := by
  simpa only [perturbationEllipticOp_def, Complex.ofReal_zero, zero_mul, add_zero] using
    ((isClassicalEllipticSol_zero_diskPoissonOp hH).isDistributionalEllipticSol
      unitDisk.isOpen).2 ϕ hϕ hϕc hϕs

private lemma hasWeakFDerivOn_of_contDiffOn_unitDisk {u : ℂ → ℂ}
    (hcd : ContDiffOn ℝ 1 u unitDisk) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk u (fderiv ℝ u) :=
  TauCeti.hasWeakFDerivOn_of_differentiableOn
    ((hcd.continuousOn_fderiv_of_isOpen unitDisk.isOpen le_rfl).locallyIntegrableOn
      unitDisk.isOpen.measurableSet)
    fun _ hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (unitDisk.isOpen.mem_nhds hz)

private lemma contDiff_wirtingerDeriv_one {ϕ : ℂ → ℂ} {m n : WithTop ℕ∞} (hϕ : ContDiff ℝ n ϕ)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (fun z ↦ TauCeti.wirtingerDeriv ϕ z 1) := by
  have heq : (fun z ↦ TauCeti.wirtingerDeriv ϕ z 1) =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ z 1 - Complex.I * fderiv ℝ ϕ z Complex.I) := by
    ext z; rw [TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul]
  rw [heq]
  exact contDiff_const.mul (((hϕ.fderiv_right hmn).clm_apply contDiff_const).sub
    (contDiff_const.mul ((hϕ.fderiv_right hmn).clm_apply contDiff_const)))

private lemma tsupport_wirtingerDeriv_one_subset (ϕ : ℂ → ℂ) :
    tsupport (fun z ↦ TauCeti.wirtingerDeriv ϕ z 1) ⊆ tsupport ϕ :=
  closure_minimal (fun z hz ↦ by
    by_contra hnot; apply hz; dsimp only
    rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]
    simp) (isClosed_tsupport ϕ)

private lemma hasCompactSupport_wirtingerDeriv_one_of {ϕ : ℂ → ℂ} (hϕc : HasCompactSupport ϕ) :
    HasCompactSupport (fun z ↦ TauCeti.wirtingerDeriv ϕ z 1) :=
  hϕc.of_isClosed_subset (isClosed_tsupport _) (tsupport_wirtingerDeriv_one_subset ϕ)

/-- Green-derivative distributional Poisson identity (`main.tex` lines 402--410): for
$\psi \in L^p(\mathbb{D})$ ($2 < p < \infty$) and $\phi \in C_c^2(\mathbb{D})$,
$\int_{\mathbb{D}} \mathcal{K}[\psi](z)\, \partial\overline{\partial}\phi(z)\, d\mu(z)
= \int_{\mathbb{D}} \psi(z)\, \partial\phi(z)\, d\mu(z)$. -/
theorem setIntegral_unitDisk_diskGreenDerivOp_mul_wirtinger_conjWirtinger {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ p ((volume : Measure ℂ).restrict unitDisk)) {ϕ : ℂ → ℂ}
    (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hϕs : tsupport ϕ ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), diskGreenDerivOp ψ z *
        TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1 =
      ∫ z in (unitDisk : Set ℂ), ψ z * TauCeti.wirtingerDeriv ϕ z 1 := by
  let η : ℂ → ℂ := fun z ↦ TauCeti.wirtingerDeriv ϕ z 1
  have hη : ContDiff ℝ 1 η := contDiff_wirtingerDeriv_one hϕ (by norm_num)
  have hηc : HasCompactSupport η := hasCompactSupport_wirtingerDeriv_one_of hϕc
  have hηs : tsupport η ⊆ Metric.ball (0 : ℂ) 1 :=
    (tsupport_wirtingerDeriv_one_subset ϕ).trans hϕs
  have hcomm : ∫ z in (unitDisk : Set ℂ), diskGreenDerivOp ψ z *
        TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1 =
      ∫ z in (unitDisk : Set ℂ), diskGreenDerivOp ψ z * TauCeti.conjWirtingerDeriv η z 1 :=
    setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ by
      rw [wirtingerDeriv_conjWirtingerDeriv_eq_conjWirtingerDeriv_wirtingerDeriv hϕ.contDiffAt]
  have hψ_int : IntegrableOn ψ (Metric.ball (0 : ℂ) 1) volume := by
    let _ : IsFiniteMeasure ((volume : Measure ℂ).restrict unitDisk) :=
      ⟨by rw [unitDisk_def]; simpa using measure_ball_lt_top (x := (0 : ℂ)) (r := 1)⟩
    exact hψ.integrable Fact.out
  have hconj_cd : ContDiffOn ℝ 1 (diskBeurlingConjOp ψ) unitDisk :=
    contDiffOn_ball_diskBeurlingConjOp hψ_int
  have hconj_zero : ∫ z in (unitDisk : Set ℂ), diskBeurlingConjOp ψ z * η z = 0 := by
    rw [setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_fderiv
        (hasWeakFDerivOn_of_contDiffOn_unitDisk hconj_cd) (hϕ.of_le (by norm_num)) hϕc hϕs,
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [wirtingerDeriv_diskBeurlingConjOp_eq_zero hψ_int hz, zero_mul], neg_zero]
  have hint_ψ := integrableOn_unitDisk_mul_of_locallyIntegrableOn hψ_int.locallyIntegrableOn
    hη.continuous hηc hηs
  have hint_conj := integrableOn_unitDisk_mul_of_locallyIntegrableOn
    (hconj_cd.continuousOn.locallyIntegrableOn unitDisk.isOpen.measurableSet) hη.continuous hηc hηs
  rw [hcomm, setIntegral_unitDisk_mul_conjWirtingerDeriv_of_hasWeakFDerivOn_mrWirtCLM
    (hasWeakFDerivOn_diskGreenDerivOp_of_memLp hp2 hptop hψ) hη hηc hηs]
  have hsplit : (fun z ↦ (-ψ z + diskBeurlingConjOp ψ z) * η z) =
      fun z ↦ diskBeurlingConjOp ψ z * η z - ψ z * η z := by ext z; ring
  rw [hsplit, integral_sub hint_conj hint_ψ, hconj_zero, zero_sub, neg_neg]

private lemma memLp_conformalPhase_mul {p : ℝ≥0∞} (ω : ℂ → ℂ) {g : ℂ → ℂ}
    (hg : MemLp g p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (fun z ↦ conformalPhase ω z * g z) p ((volume : Measure ℂ).restrict unitDisk) := by
  have hm : Measurable (conformalPhase ω) := by
    rw [funext (conformalPhase_def ω)]
    exact (Complex.continuous_conj.measurable.comp (measurable_deriv ω)).div (measurable_deriv ω)
  refine hg.norm.mono' (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  calc ‖conformalPhase ω z * g z‖ = ‖conformalPhase ω z‖ * ‖g z‖ := norm_mul _ _
    _ ≤ 1 * ‖g z‖ := mul_le_mul_of_nonneg_right (norm_conformalPhase_le_one ω z) (norm_nonneg _)
    _ = ‖g z‖ := one_mul _

/-- Inductive step PDE `\eqref{Fn-prob}` in the sense of distributions on `unitDisk`:
`∫_𝔻 F_{n+1}(z) ∂∂̄ϕ(z) dμ(z) = ∫_𝔻 (conj ω'(z) / ω'(z)) ∂F_n(z) ∂ϕ(z) dμ(z)` for
`ϕ ∈ C_c^2(𝔻)`. -/
theorem setIntegral_unitDisk_diskPerturbTerm_succ_mul_wirtinger_conjWirtinger {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤) {Ω : Set ℂ} {ω h : ℂ → ℂ} (n : ℕ)
    (hF : MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) p
      ((volume : Measure ℂ).restrict unitDisk))
    {ϕ : ℂ → ℂ} (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hϕs : tsupport ϕ ⊆ Metric.ball (0 : ℂ) 1) :
    ∫ z in (unitDisk : Set ℂ), diskPerturbTerm Ω ω h (n + 1) z *
        TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1 =
      ∫ z in (unitDisk : Set ℂ),
        conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1 *
          TauCeti.wirtingerDeriv ϕ z 1 := by
  rw [diskPerturbTerm_succ]
  exact setIntegral_unitDisk_diskGreenDerivOp_mul_wirtinger_conjWirtinger hp2 hptop
    (memLp_conformalPhase_mul ω hF) hϕ hϕc hϕs

/-! ### 4. Weak differentiability of `diskPerturbTerm` and partial-sum telescoping -/

/-- For circle-integrable $H$, `diskPoissonOp H` has weak Fréchet derivative
`fderiv ℝ (diskPoissonOp H)` on `unitDisk`. -/
theorem hasWeakFDerivOn_diskPoissonOp {H : ℂ → ℂ} (hH : CircleIntegrable H 0 1) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPoissonOp H)
      (fderiv ℝ (diskPoissonOp H)) :=
  hasWeakFDerivOn_of_contDiffOn_unitDisk ((contDiffOn_ball_diskPoissonOp hH).of_le (by simp))

/-- For $\psi \in L^p(\mathbb{D})$ ($2 < p < \infty$), `fderiv ℝ (diskGreenDerivOp ψ)` is a weak
Fréchet derivative of `diskGreenDerivOp ψ` on `unitDisk`. -/
theorem hasWeakFDerivOn_fderiv_diskGreenDerivOp_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp2 : 2 < p) (hptop : p ≠ ⊤) {ψ : ℂ → ℂ}
    (hψ : MemLp ψ p ((volume : Measure ℂ).restrict unitDisk)) :
    TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskGreenDerivOp ψ)
      (fderiv ℝ (diskGreenDerivOp ψ)) :=
  (hasWeakFDerivOn_diskGreenDerivOp_of_memLp hp2 hptop hψ).congr_ae_deriv
    ((ae_hasFDerivAt_diskGreenDerivOp_of_memLp hp2 hptop hψ).mono fun _ hz ↦ hz.fderiv.symm)

/-- Each disk perturbation term $F_k = \text{diskPerturbTerm}\,\Omega\,\omega\,h\,k$ has weak
Fréchet derivative `fderiv ℝ (diskPerturbTerm Ω ω h k)` on `unitDisk` once $H = h \circ
\text{caratheodoryExt}\,\Omega\,\omega$ is circle-integrable and $\partial F_{k-1} \in
L^p(\mathbb{D})$ ($2 < p < \infty$) for $k \ge 1$. -/
theorem hasWeakFDerivOn_diskPerturbTerm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤)
    {Ω : Set ℂ} {ω h : ℂ → ℂ} (hH : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1) :
    ∀ (k : ℕ),
      (∀ j < k, MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h j) z 1) p
        ((volume : Measure ℂ).restrict unitDisk)) →
      TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPerturbTerm Ω ω h k)
        (fderiv ℝ (diskPerturbTerm Ω ω h k))
  | 0, _ => by rw [diskPerturbTerm_zero]; exact hasWeakFDerivOn_diskPoissonOp hH
  | k + 1, hmem => by
      rw [diskPerturbTerm_succ]
      exact hasWeakFDerivOn_fderiv_diskGreenDerivOp_of_memLp hp2 hptop
        (memLp_conformalPhase_mul ω (hmem k (Nat.lt_succ_self k)))

private lemma tsupport_conformalPhase_mul_wirtingerDeriv_subset_of (ω ϕ : ℂ → ℂ) :
    tsupport (fun z ↦ conformalPhase ω z * TauCeti.wirtingerDeriv ϕ z 1) ⊆ tsupport ϕ :=
  closure_minimal (fun z hz ↦ by
    by_contra hnot; apply hz; dsimp only
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hnot (tsupport_wirtingerDeriv_one_subset ϕ hm)), mul_zero]) (isClosed_tsupport ϕ)

/-- Partial-sum Wirtinger telescoping identity on the unit disk (`main.tex` lines 415--426):
$\int_{\mathbb{D}} S_m(z)\, (|\omega'(z)|^2 \mathcal{M}\phi(z))\, d\mu(z) =
-\tau^{m+1} \int_{\mathbb{D}} \frac{\overline{\omega'(z)}}{\omega'(z)}\, \partial F_m(z)\,
\partial\phi(z)\, d\mu(z)$. -/
theorem setIntegral_unitDisk_diskPerturbPartialSum_mul_diskPulledBackNumOp {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤) {Ω : Set ℂ} {ω h : ℂ → ℂ} (τ : ℝ) (m : ℕ)
    (hH : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1)
    (hmem : ∀ k < m, MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h k) z 1) p
      ((volume : Measure ℂ).restrict unitDisk))
    {ϕ : ℂ → ℂ} (hϕ : ContDiff ℝ 2 ϕ) (hϕc : HasCompactSupport ϕ)
    (hϕs : tsupport ϕ ⊆ Metric.ball (0 : ℂ) 1)
    (hψ : ContDiff ℝ 1 (fun z ↦ conformalPhase ω z * TauCeti.wirtingerDeriv ϕ z 1)) :
    ∫ z in (unitDisk : Set ℂ),
        diskPerturbPartialSum Ω ω h τ m z * diskPulledBackNumOp ω τ ϕ z =
      -((τ : ℂ) ^ (m + 1)) *
        ∫ z in (unitDisk : Set ℂ),
          conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1 *
            TauCeti.wirtingerDeriv ϕ z 1 := by
  let ψ_ϕ : ℂ → ℂ := fun z ↦ conformalPhase ω z * TauCeti.wirtingerDeriv ϕ z 1
  let η₁ : ℂ → ℂ := fun z ↦ TauCeti.wirtingerDeriv (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) z 1
  let η₂ : ℂ → ℂ := fun z ↦ TauCeti.wirtingerDeriv ψ_ϕ z 1
  have hψc : HasCompactSupport ψ_ϕ :=
    hϕc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_conformalPhase_mul_wirtingerDeriv_subset_of ω ϕ)
  have hψs : tsupport ψ_ϕ ⊆ Metric.ball (0 : ℂ) 1 :=
    (tsupport_conformalPhase_mul_wirtingerDeriv_subset_of ω ϕ).trans hϕs
  have hdbar_cd : ContDiff ℝ 1 (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) := by
    have heq : (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) =
        fun ζ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ϕ ζ 1 + Complex.I * fderiv ℝ ϕ ζ Complex.I) := by
      ext ζ; rw [TauCeti.conjWirtingerDeriv_apply]; simp [smul_eq_mul]
    rw [heq]
    exact contDiff_const.mul (((hϕ.fderiv_right (by norm_num)).clm_apply contDiff_const).add
      (contDiff_const.mul ((hϕ.fderiv_right (by norm_num)).clm_apply contDiff_const)))
  have hdbar_sub : tsupport (fun ζ ↦ TauCeti.conjWirtingerDeriv ϕ ζ 1) ⊆ tsupport ϕ :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot; apply hz; dsimp only
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_apply]; simp) (isClosed_tsupport ϕ)
  have hη₁_cont : Continuous η₁ :=
    (contDiff_wirtingerDeriv_one (m := 0) hdbar_cd (by simp)).continuous
  have hη₁_supp : HasCompactSupport η₁ :=
    hasCompactSupport_wirtingerDeriv_one_of
      (hϕc.of_isClosed_subset (isClosed_tsupport _) hdbar_sub)
  have hη₁_sub : tsupport η₁ ⊆ Metric.ball (0 : ℂ) 1 :=
    (tsupport_wirtingerDeriv_one_subset _).trans (hdbar_sub.trans hϕs)
  have hη₂_cont : Continuous η₂ :=
    (contDiff_wirtingerDeriv_one (m := 0) hψ (by simp)).continuous
  have hη₂_supp : HasCompactSupport η₂ := hasCompactSupport_wirtingerDeriv_one_of hψc
  have hη₂_sub : tsupport η₂ ⊆ Metric.ball (0 : ℂ) 1 :=
    (tsupport_wirtingerDeriv_one_subset ψ_ϕ).trans hψs
  have hM_cont : Continuous (diskPulledBackNumOp ω τ ϕ) := by
    rw [funext (diskPulledBackNumOp_def ω τ ϕ)]; exact hη₁_cont.add (continuous_const.mul hη₂_cont)
  have hM_sub_ϕ : tsupport (diskPulledBackNumOp ω τ ϕ) ⊆ tsupport ϕ :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot; apply hz
      have h1 : z ∉ tsupport η₁ := fun hm ↦
        hnot (hdbar_sub (tsupport_wirtingerDeriv_one_subset _ hm))
      have h2 : z ∉ tsupport η₂ := fun hm ↦
        hnot (tsupport_conformalPhase_mul_wirtingerDeriv_subset_of ω ϕ
          (tsupport_wirtingerDeriv_one_subset ψ_ϕ hm))
      rw [diskPulledBackNumOp_def]; change η₁ z + (τ : ℂ) * η₂ z = 0
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]; simp)
      (isClosed_tsupport ϕ)
  have hM_sub : tsupport (diskPulledBackNumOp ω τ ϕ) ⊆ Metric.ball (0 : ℂ) 1 :=
    hM_sub_ϕ.trans hϕs
  have hM_supp : HasCompactSupport (diskPulledBackNumOp ω τ ϕ) :=
    hϕc.of_isClosed_subset (isClosed_tsupport _) hM_sub_ϕ
  have hterm_split (k : ℕ)
      (hwk : TauCeti.HasWeakFDerivOn (volume : Measure ℂ) unitDisk (diskPerturbTerm Ω ω h k)
        (fderiv ℝ (diskPerturbTerm Ω ω h k))) :
      ∫ z in (unitDisk : Set ℂ), diskPerturbTerm Ω ω h k z * diskPulledBackNumOp ω τ ϕ z =
        (∫ z in (unitDisk : Set ℂ), diskPerturbTerm Ω ω h k z * η₁ z) -
          (τ : ℂ) * ∫ z in (unitDisk : Set ℂ),
            conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h k) z 1 *
              TauCeti.wirtingerDeriv ϕ z 1 := by
    have hi1 := integrableOn_unitDisk_mul_of_locallyIntegrableOn hwk.locallyIntegrableOn
      hη₁_cont hη₁_supp hη₁_sub
    have hi2 := integrableOn_unitDisk_mul_of_locallyIntegrableOn hwk.locallyIntegrableOn
      hη₂_cont hη₂_supp hη₂_sub
    have hdecomp : (fun z ↦ diskPerturbTerm Ω ω h k z * diskPulledBackNumOp ω τ ϕ z) =
        fun z ↦ diskPerturbTerm Ω ω h k z * η₁ z +
          (τ : ℂ) * (diskPerturbTerm Ω ω h k z * η₂ z) := by
      ext z; rw [diskPulledBackNumOp_def]; dsimp only [η₁, η₂, ψ_ϕ]; ring
    rw [hdecomp, integral_add hi1 (hi2.const_mul (τ : ℂ)), integral_const_mul,
      setIntegral_unitDisk_mul_wirtingerDeriv_of_hasWeakFDerivOn_fderiv hwk hψ hψc hψs,
      show ∫ z in (unitDisk : Set ℂ),
          TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h k) z 1 * ψ_ϕ z =
        ∫ z in (unitDisk : Set ℂ),
          conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h k) z 1 *
            TauCeti.wirtingerDeriv ϕ z 1 from
        setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z _ ↦ by dsimp [ψ_ϕ]; ring]
    ring
  induction m with
  | zero =>
    simp only [diskPerturbPartialSum_zero, zero_add, pow_one]
    rw [hterm_split 0 (hasWeakFDerivOn_diskPerturbTerm hp2 hptop hH 0 nofun), diskPerturbTerm_zero,
      setIntegral_unitDisk_diskPoissonOp_mul_wirtinger_conjWirtinger hH hϕ hϕc hϕs]
    simp
  | succ m ih =>
    have hS_loc : LocallyIntegrableOn (diskPerturbPartialSum Ω ω h τ m) unitDisk volume := by
      rw [funext (diskPerturbPartialSum_def Ω ω h τ m)]
      refine locallyIntegrableOn_finsetSum (Finset.range (m + 1)) fun k hk ↦ ?_
      have hwk := hasWeakFDerivOn_diskPerturbTerm hp2 hptop hH k fun j hj ↦
        hmem j (lt_trans hj (Finset.mem_range.mp hk))
      simpa only [smul_eq_mul, mul_comm ((τ : ℂ) ^ k)] using
        MeasureTheory.LocallyIntegrableOn.continuousOn_smul_of_isOpen unitDisk.isOpen
          hwk.locallyIntegrableOn (continuousOn_const (c := (τ : ℂ) ^ k))
    have hw_succ := hasWeakFDerivOn_diskPerturbTerm hp2 hptop hH (m + 1) hmem
    have hiS := integrableOn_unitDisk_mul_of_locallyIntegrableOn hS_loc hM_cont hM_supp hM_sub
    have hiF := integrableOn_unitDisk_mul_of_locallyIntegrableOn hw_succ.locallyIntegrableOn
      hM_cont hM_supp hM_sub
    have hsum_eq : (fun z ↦ diskPerturbPartialSum Ω ω h τ (m + 1) z *
          diskPulledBackNumOp ω τ ϕ z) =
        fun z ↦ diskPerturbPartialSum Ω ω h τ m z * diskPulledBackNumOp ω τ ϕ z +
          ((τ : ℂ) ^ (m + 1)) * (diskPerturbTerm Ω ω h (m + 1) z *
            diskPulledBackNumOp ω τ ϕ z) := by
      ext z; rw [diskPerturbPartialSum_succ]; ring
    rw [hsum_eq, integral_add hiS (hiF.const_mul ((τ : ℂ) ^ (m + 1))), integral_const_mul,
      ih (fun k hk ↦ hmem k (Nat.lt_succ_of_lt hk)), hterm_split (m + 1) hw_succ,
      diskPerturbTerm_succ, setIntegral_unitDisk_diskGreenDerivOp_mul_wirtinger_conjWirtinger
        hp2 hptop (memLp_conformalPhase_mul ω (hmem m (Nat.lt_succ_self m))) hϕ hϕc hϕs, pow_succ]
    ring

/-- Domain-level partial-sum distributional identity (`main.tex` lines 423--427): for a Jordan
domain $\varOmega$, conformal bijection $\omega : \mathbb{D} \to \varOmega$, and $\varphi \in
C_c^2(\varOmega)$, $\int_{\varOmega} s_m(w)\, \mathcal{L}\varphi(w)\, d\mu(w) = -\tau^{m+1}
\int_{\mathbb{D}} \frac{\overline{\omega'(z)}}{\omega'(z)}\, \partial F_m(z)\,
\partial(\varphi \circ \omega)(z)\, d\mu(z)$. -/
theorem setIntegral_domainPerturbPartialSum_mul_perturbationEllipticOp {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤) {Ω : Set ℂ} {ω h : ℂ → ℂ} (τ : ℝ) (m : ℕ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hH : CircleIntegrable (h ∘ caratheodoryExt Ω ω) 0 1)
    (hmem : ∀ k < m, MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h k) z 1) p
      ((volume : Measure ℂ).restrict unitDisk))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    ∫ w in Ω, domainPerturbPartialSum Ω ω h τ m w * perturbationEllipticOp τ φ w =
      -((τ : ℂ) ^ (m + 1)) *
        ∫ z in (unitDisk : Set ℂ),
          conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h m) z 1 *
            TauCeti.wirtingerDeriv (pullbackTestFun ω φ) z 1 := by
  rw [setIntegral_mul_perturbationEllipticOp_eq_unitDisk τ _ hωd hωb hφ,
    setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z hz ↦ by
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hz
      rw [← caratheodoryExt_eqOn_ball hΩ hωd hωb hz_ball,
        domainPerturbPartialSum_comp_caratheodoryExt τ m hΩ hωd hωb
          (ball_subset_closedBall hz_ball)]]
  exact setIntegral_unitDisk_diskPerturbPartialSum_mul_diskPulledBackNumOp hp2 hptop τ m hH hmem
    (contDiff_pullbackTestFun hωd hωb hφ hφc hφs)
    (hasCompactSupport_pullbackTestFun hωd hωb hφc hφs)
    (tsupport_pullbackTestFun_subset_ball hωd hωb hφc hφs)
    (contDiff_conformalPhase_mul_wirtingerDeriv_pullbackTestFun hωd hωb hφ hφc hφs)

/-- Base-case Dirichlet problem `\eqref{f0-prob}` on `Ω`: `f_0 = domainPerturbTerm Ω ω h 0`
satisfies `∂∂̄ f_0 = 0` classically in `Ω` and `f_0 = h` on `frontier Ω`. -/
theorem isClassicalEllipticSol_zero_domainPerturbTerm_zero {Ω : Set ℂ} {ω h : ℂ → ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω) (hh : ContinuousOn h (frontier Ω)) :
    IsClassicalEllipticSol 0 (domainPerturbTerm Ω ω h 0) Ω ∧
      Set.EqOn (domainPerturbTerm Ω ω h 0) h (frontier Ω) := by
  let H : ℂ → ℂ := h ∘ caratheodoryExt Ω ω
  have hH_cont : ContinuousOn H (Metric.sphere 0 1) :=
    hh.comp ((caratheodoryExt_continuousOn hΩ hωd hωb).mono sphere_subset_closedBall)
      (caratheodoryExt_bijOn_sphere hΩ hωd hωb).mapsTo
  have hH : CircleIntegrable H 0 1 := hH_cont.circleIntegrable zero_le_one
  have hinv : DifferentiableOn ℂ (Function.invFunOn ω (Metric.ball 0 1)) Ω :=
    hωb.image_eq ▸ hωd.invFunOn isOpen_ball hωb.injOn
  have hinv_cd : ContDiffOn ℝ 2 (Function.invFunOn ω (Metric.ball 0 1)) Ω :=
    ((hinv.contDiffOn hΩ.isOpen).restrict_scalars ℝ).of_le le_top
  have hP_cd : ContDiffOn ℝ 2 (diskPoissonOp H) (Metric.ball 0 1) :=
    (contDiffOn_ball_diskPoissonOp hH).of_le (by simp)
  have hf_eq : Set.EqOn (domainPerturbTerm Ω ω h 0)
      (diskPoissonOp H ∘ Function.invFunOn ω (Metric.ball 0 1)) Ω := fun w hw ↦ by
    rw [domainPerturbTerm_eq_invFunOn_ball 0 hΩ hωd hωb hw, diskPerturbTerm_zero]; rfl
  have hf_cd : ContDiffOn ℝ 2 (domainPerturbTerm Ω ω h 0) Ω :=
    (hP_cd.comp hinv_cd hωb.surjOn.mapsTo_invFunOn).congr hf_eq
  refine ⟨⟨hf_cd, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
  · let z : ℂ := Function.invFunOn ω (Metric.ball 0 1) w
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := hωb.surjOn.mapsTo_invFunOn hw
    have hωz : ω z = w := hωb.surjOn.rightInvOn_invFunOn hw
    have hdz : deriv ω z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hωd isOpen_ball hωb.injOn hz
    have hcomp_ev : (domainPerturbTerm Ω ω h 0 ∘ ω) =ᶠ[𝓝 z] diskPoissonOp H := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      rw [Function.comp_apply, ← caratheodoryExt_eqOn_ball hΩ hωd hωb hζ,
        domainPerturbTerm_comp_caratheodoryExt 0 hΩ hωd hωb (ball_subset_closedBall hζ),
        diskPerturbTerm_zero]
    have hpde := perturbationEllipticOp_comp_eq_diskPulledBackOp 0 isOpen_ball hωd hz hdz
      (hf_cd.contDiffAt (hΩ.isOpen.mem_nhds (hωz ▸ hw)))
    have hnum_eq : diskPulledBackNumOp ω 0 (domainPerturbTerm Ω ω h 0 ∘ ω) z =
        perturbationEllipticOp 0 (diskPoissonOp H) z := by
      have h1 : (fun ζ ↦ TauCeti.conjWirtingerDeriv (domainPerturbTerm Ω ω h 0 ∘ ω) ζ 1) =ᶠ[𝓝 z]
          fun ζ ↦ TauCeti.conjWirtingerDeriv (diskPoissonOp H) ζ 1 :=
        (eventually_eventually_nhds.mpr hcomp_ev).mono fun _ hζ ↦ by
          dsimp only; rw [Filter.EventuallyEq.conjWirtingerDeriv_eq hζ]
      rw [diskPulledBackNumOp_def, perturbationEllipticOp_def, h1.wirtingerDeriv_eq]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [← hωz, hpde, diskPulledBackOp_def, hnum_eq,
      (isClassicalEllipticSol_zero_diskPoissonOp hH).2 z hz, mul_zero]
  · obtain ⟨z, hz, rfl⟩ := (caratheodoryExt_bijOn_sphere hΩ hωd hωb).surjOn hw
    rw [domainPerturbTerm_comp_caratheodoryExt 0 hΩ hωd hωb (sphere_subset_closedBall hz),
      diskPerturbTerm_zero, diskPoissonOp_eqOn_sphere H hz]; rfl

/-- Domain-level distributional step `\eqref{fn-prob}`: for `φ ∈ C_c^2(Ω)`,
`∫_Ω f_{n+1}(w) ∂∂̄φ(w) dμ(w) = ∫_𝔻 (conj ω'(z) / ω'(z)) ∂F_n(z) ∂(φ ∘ ω)(z) dμ(z)`. -/
theorem setIntegral_domainPerturbTerm_succ_mul_wirtinger_conjWirtinger {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 < p) (hptop : p ≠ ⊤) {Ω : Set ℂ} {ω h : ℂ → ℂ} (n : ℕ)
    (hΩ : TauCeti.IsJordanDomain Ω) (hωd : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hωb : Set.BijOn ω (Metric.ball 0 1) Ω)
    (hF : MemLp (fun z ↦ TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1) p
      ((volume : Measure ℂ).restrict unitDisk))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    ∫ w in Ω, domainPerturbTerm Ω ω h (n + 1) w *
        TauCeti.wirtingerDeriv (fun y ↦ TauCeti.conjWirtingerDeriv φ y 1) w 1 =
      ∫ z in (unitDisk : Set ℂ),
        conformalPhase ω z * TauCeti.wirtingerDeriv (diskPerturbTerm Ω ω h n) z 1 *
          TauCeti.wirtingerDeriv (pullbackTestFun ω φ) z 1 := by
  have hlhs : ∫ w in Ω, domainPerturbTerm Ω ω h (n + 1) w *
        TauCeti.wirtingerDeriv (fun y ↦ TauCeti.conjWirtingerDeriv φ y 1) w 1 =
      ∫ w in Ω, domainPerturbTerm Ω ω h (n + 1) w * perturbationEllipticOp 0 φ w := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun w _ ↦ ?_
    simp only [perturbationEllipticOp_def, Complex.ofReal_zero, zero_mul, add_zero]
  rw [hlhs, setIntegral_mul_perturbationEllipticOp_eq_unitDisk 0
      (domainPerturbTerm Ω ω h (n + 1)) hωd hωb hφ,
    setIntegral_congr_fun unitDisk.isOpen.measurableSet fun z hz ↦ by
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hz
      rw [← caratheodoryExt_eqOn_ball hΩ hωd hωb hz_ball,
        domainPerturbTerm_comp_caratheodoryExt (n + 1) hΩ hωd hωb
          (ball_subset_closedBall hz_ball),
        diskPulledBackNumOp_def, Complex.ofReal_zero, zero_mul, add_zero]]
  exact setIntegral_unitDisk_diskPerturbTerm_succ_mul_wirtinger_conjWirtinger hp2 hptop n hF
    (contDiff_pullbackTestFun hωd hωb hφ hφc hφs)
    (hasCompactSupport_pullbackTestFun hωd hωb hφc hφs)
    (tsupport_pullbackTestFun_subset_ball hωd hωb hφc hφs)

end Papers.arxiv_2105_13063
end
end
