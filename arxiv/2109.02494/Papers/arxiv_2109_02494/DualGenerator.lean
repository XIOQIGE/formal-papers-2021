module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.SpectralBounds

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Dual Generators in Shift-Invariant Spaces

Formalization of **Theorem 2.3** (`thm:dual_generator`) and Section 5.1 from Section 2.1 of
Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`):

- Dual spectral symbol `dualSymbolFun`:
  $\theta(\omega) = \frac{\beta \hat{\phi}(\omega)}{\Psi_\beta(\omega)} \mathbf{1}_D(\omega)$,
  its $L^2(\mathbb{R})$ integrability `memLp_two_dualSymbolFun`, and `dualGeneratorLp`.
- **Theorem 2.3** (`thm_dual_generator`, `thm_dual_generator_family`,
  `thm_dual_generator_of_integrable`): $\tilde{\phi} = \mathcal{F}^{-1}\theta = S^{-1}\phi$,
  $T_{\beta n}\tilde{\phi} = S^{-1}(T_{\beta n}\phi)$, biorthogonality, and
  $V_\beta^2(\tilde{\phi}) = V_\beta^2(\phi)$ (`shiftInvariantSubspaceLp_dualGenerator_eq`).
- Biorthogonal $L^2$-series expansions `hasSum_inner_phi_dualGeneratorLp` and
  `hasSum_inner_dualGeneratorLp_phi`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. The Dual Spectral Symbol $\theta(\omega)$ -/

/-- Dual generator spectral symbol
$\theta(\omega) = \frac{\beta \hat{\phi}(\omega)}{\Psi_\beta(\omega)} \mathbf{1}_D(\omega)$,
where $D = \{\omega : \Psi_\beta(\omega) \neq 0\}$. -/
def dualSymbolFun (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) : ℂ :=
  if psiPeriodizationLp β φhat ω = 0 then 0
  else ((β : ℂ) * φhat ω) / ((psiPeriodizationLp β φhat ω : ℝ) : ℂ)

theorem dualSymbolFun_def (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    dualSymbolFun β φhat ω =
      if psiPeriodizationLp β φhat ω = 0 then 0
      else ((β : ℂ) * φhat ω) / ((psiPeriodizationLp β φhat ω : ℝ) : ℂ) := rfl

theorem dualSymbolFun_eq_indicator (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    dualSymbolFun β φhat ω =
      {t : ℝ | psiPeriodizationLp β φhat t ≠ 0}.indicator
        (fun t ↦ ((β : ℂ) * φhat t) / ((psiPeriodizationLp β φhat t : ℝ) : ℂ)) ω := by
  rw [dualSymbolFun_def]
  by_cases h : psiPeriodizationLp β φhat ω = 0 <;> simp [h]

private theorem measurable_dualSymbolFun (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) :
    Measurable (dualSymbolFun β φhat) := by
  rw [funext (dualSymbolFun_def β φhat)]
  have hΨ : Measurable (psiPeriodizationLp β φhat) := measurable_psiPeriodizationLp β φhat
  have hφ : Measurable (φhat : ℝ → ℂ) := (Lp.stronglyMeasurable φhat).measurable
  refine Measurable.ite (hΨ (MeasurableSet.singleton 0)) measurable_const ?_
  exact (measurable_const.mul hφ).div (Complex.continuous_ofReal.measurable.comp hΨ)

private theorem psiPeriodizationLp_bounds_of_isRieszBasis {β A B : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    0 < A ∧ A ≤ B ∧
      ∀ᵐ ω ∂(volume : Measure ℝ),
        β * A ≤ psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω ∧
        psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω ≤ β * B := by
  have hseq := isRieszSequence_translateLp_of_isRieszBasis hφ hBasis
  have hAB := isRieszSequence_iff.1 hseq
  exact ⟨hAB.1, hAB.2.1, psiPeriodizationLp_bounds_of_isRieszSequence hβ hφ hseq⟩

/-- Whenever $(T_{\beta n}\phi)_n$ is an $(A, B)$-Riesz basis with $\beta > 0$, the dual symbol
`dualSymbolFun` lies in $L^2(\mathbb{R})$. -/
theorem memLp_two_dualSymbolFun {β A B : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    MemLp (dualSymbolFun β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ))) 2 volume := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  obtain ⟨hA, -, hbd⟩ := psiPeriodizationLp_bounds_of_isRieszBasis hβ hφ hBasis
  have h1 : AEStronglyMeasurable (dualSymbolFun β φhat) volume :=
    (measurable_dualSymbolFun β φhat).aestronglyMeasurable
  have h2 : ∀ᵐ ω ∂volume,
      ‖dualSymbolFun β φhat ω‖ ≤ ‖(((A⁻¹ : ℝ) : ℂ) • (φhat : ℝ → ℂ)) ω‖ := by
    filter_upwards [hbd] with ω hω
    have hΨ_pos : 0 < psiPeriodizationLp β φhat ω := (mul_pos hβ hA).trans_le hω.1
    rw [dualSymbolFun_def, ite_eq_right hΨ_pos.ne', norm_div, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hΨ_pos.le, Pi.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hA).le,
      mul_comm (A⁻¹), div_le_iff₀ hΨ_pos]
    calc β * ‖φhat ω‖ = ‖φhat ω‖ * (β * A) * A⁻¹ := by field_simp [hA.ne']
      _ ≤ ‖φhat ω‖ * psiPeriodizationLp β φhat ω * A⁻¹ := by
          gcongr
          exact hω.1
      _ = ‖φhat ω‖ * A⁻¹ * psiPeriodizationLp β φhat ω := by ring
  exact MemLp.mono ((Lp.memLp φhat).const_smul ((A⁻¹ : ℝ) : ℂ)) h1 h2

/-- The dual spectral symbol `dualSymbolFun` packaged as an element of $L^2(\mathbb{R})$. -/
def dualSymbolLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_dualSymbolFun hβ hφ hBasis).toLp
    (dualSymbolFun β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)))

theorem coeFn_dualSymbolLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    (⇑(dualSymbolLp β hφ hβ hBasis) : ℝ → ℂ) =ᵐ[volume]
      dualSymbolFun β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) :=
  (memLp_two_dualSymbolFun hβ hφ hBasis).coeFn_toLp

/-- Explicit dual generator $\tilde{\phi} = \mathcal{F}^{-1} \theta \in L^2(\mathbb{R})$. -/
def dualGeneratorLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm (dualSymbolLp β hφ hβ hBasis)

theorem fourierTransform_dualGeneratorLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ}
    (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    Lp.fourierTransformₗᵢ ℝ ℂ (dualGeneratorLp β hφ hβ hBasis) =
      dualSymbolLp β hφ hβ hBasis :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _

/-! ### 2. Trigonometric Approximation and Membership in $V_\beta^2(\phi)$ -/

private theorem trigPoly_addCircle_approx {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
    let g₀ : ℝ → ℝ := fun ω ↦
      if psiPeriodizationLp β φhat ω < β * A then 0 else β / psiPeriodizationLp β φhat ω
    ∃ (s : ℕ → Finset ℤ) (c : ℕ → ℤ → ℂ),
      Tendsto (fun m ↦ ∫ ω in Set.Ioc 0 (1 / β),
        ‖(∑ k ∈ s m, c m k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))) - (g₀ ω : ℂ)‖ ^ 2) atTop (𝓝 0) := by
  intro φhat g₀
  have : Fact (0 < 1 / β) := ⟨by positivity⟩
  have hΨ_meas : Measurable (psiPeriodizationLp β φhat) := measurable_psiPeriodizationLp β φhat
  have hg₀_meas : Measurable g₀ := by
    refine Measurable.ite (measurableSet_lt hΨ_meas measurable_const) measurable_const ?_
    exact measurable_const.div hΨ_meas
  have hg₀_bound : ∀ ω : ℝ, 0 ≤ g₀ ω ∧ g₀ ω ≤ 1 / A := fun ω ↦ by
    dsimp only [g₀]
    split_ifs with hlt
    · exact ⟨le_rfl, by positivity⟩
    · have hge : β * A ≤ psiPeriodizationLp β φhat ω := not_lt.1 hlt
      have hpos : 0 < psiPeriodizationLp β φhat ω := (mul_pos hβ hA).trans_le hge
      refine ⟨div_nonneg hβ.le hpos.le, ?_⟩
      rw [div_le_div_iff₀ hpos hA]
      nlinarith
  let u : ℝ → ℂ := fun ω ↦ (g₀ ω : ℂ)
  let U : AddCircle (1 / β) → ℂ := AddCircle.liftIoc (1 / β) 0 u
  have hu_mem : MemLp u 2 (volume.restrict (Set.Ioc 0 (0 + 1 / β))) := by
    rw [zero_add]
    have hμ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (1 / β))) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hg₀_meas).aestronglyMeasurable
      (1 / A) (.of_forall fun ω ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀_bound ω).1]
    exact (hg₀_bound ω).2
  have hU_mem : MemLp U 2 (@AddCircle.haarAddCircle (1 / β) _) :=
    hu_mem.memLp_liftIoc.haarAddCircle
  let ULp : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _) := hU_mem.toLp U
  have hdense : ULp ∈ (Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _))).topologicalClosure := by
    rw [span_fourierLp_closure_eq_top (T := 1 / β) (p := 2) ENNReal.ofNat_ne_top]
    trivial
  have hmem_cl : ULp ∈ closure (Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _)) :
      Set (Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _))) := by
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hdense
  have hex : ∀ m : ℕ, ∃ v ∈ Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _)), dist ULp v < 1 / ((m : ℝ) + 1) :=
    fun m ↦ Metric.mem_closure_iff.1 hmem_cl (1 / ((m : ℝ) + 1)) (by positivity)
  choose v hv_mem hv_dist using hex
  have hv_lim : Tendsto v atTop (𝓝 ULp) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ by rw [dist_comm]; exact (hv_dist m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hcoeff : ∀ n : ℕ, ∃ f₀ : ℤ →₀ ℂ,
      v n = ∑ j ∈ f₀.support, f₀ j • @fourierLp (1 / β) _ 2 _ j := by
    intro n
    obtain ⟨f₀, hf₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hv_mem n)
    exact ⟨f₀, hf₀.symm⟩
  choose f₀ hf₀ using hcoeff
  let s : ℕ → Finset ℤ := fun n ↦ (f₀ n).support.map ⟨Neg.neg, neg_injective⟩
  let c : ℕ → ℤ → ℂ := fun n k ↦ f₀ n (-k)
  refine ⟨s, c, ?_⟩
  have hsum_ae : ∀ (f₀' : ℤ →₀ ℂ),
      ((∑ j ∈ f₀'.support, f₀' j • @fourierLp (1 / β) _ 2 _ j :
          Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _)) : AddCircle (1 / β) → ℂ) =ᵐ[
        AddCircle.haarAddCircle]
        fun x ↦ ∑ j ∈ f₀'.support, f₀' j * @fourier (1 / β) j x := fun f₀' ↦ by
    generalize f₀'.support = t
    induction t using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 _
    | cons a t ha ih =>
      have h1 := Lp.coeFn_add (f₀' a • @fourierLp (1 / β) _ 2 _ a)
        (∑ j ∈ t, f₀' j • @fourierLp (1 / β) _ 2 _ j)
      have h2 := Lp.coeFn_smul (f₀' a) (@fourierLp (1 / β) _ 2 _ a)
      have h3 := coeFn_fourierLp (T := 1 / β) 2 a
      filter_upwards [h1, h2, h3, ih] with x hx1 hx2 hx3 hx4
      simp only [Finset.sum_cons] at hx1 ⊢
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]
  have hfourier_neg_eq : ∀ (k : ℤ) (ω : ℝ),
      @fourier (1 / β) (-k) (ω : AddCircle (1 / β)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ)) := by
    intro k ω; rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hβ.ne']
  have hinv_cancel : (1 / β) * (1 / β)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hlp_sq : ∀ w : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _),
      ‖w‖ ^ 2 = ∫ x : AddCircle (1 / β), ‖(w : AddCircle (1 / β) → ℂ) x‖ ^ 2
        ∂AddCircle.haarAddCircle := fun w ↦ by
    have hre : ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner w w)]
    exact integral_congr_ae (.of_forall fun a ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (w a))
  have hdiff_sq : ∀ m : ℕ, (∫ ω in Set.Ioc 0 (1 / β),
      ‖(∑ k ∈ s m, c m k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
        (ω : ℂ))) - u ω‖ ^ 2) = (1 / β) * ‖v m - ULp‖ ^ 2 := fun m ↦ by
    have hv_ae : (v m : AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ∑ k ∈ s m, c m k * @fourier (1 / β) (-k) x := by
      rw [hf₀ m]
      filter_upwards [hsum_ae (f₀ m)] with x hx
      rw [hx, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c]
    have hdiff_ae : ((v m - ULp : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _)) :
          AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ (∑ k ∈ s m, c m k * @fourier (1 / β) (-k) x) - U x := by
      filter_upwards [Lp.coeFn_sub (v m) ULp, hv_ae, hU_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hlp_sq (v m - ULp), integral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx),
      AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc, hinv_cancel, one_mul,
      ← AddCircle.integral_preimage (1 / β) 0
        (fun x ↦ ‖(∑ k ∈ s m, c m k * @fourier (1 / β) (-k) x) - U x‖ ^ 2), zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
    have hU_eq : U (ω : AddCircle (1 / β)) = u ω := by
      dsimp only [U]; rw [AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hω)]
    rw [hU_eq]
    congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfourier_neg_eq k ω]
  have htend0 : Tendsto (fun m ↦ (1 / β) * ‖v m - ULp‖ ^ 2) atTop (𝓝 0) := by
    have hlim := (hv_lim.sub (tendsto_const_nhds (x := ULp))).norm.pow 2
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using hlim.const_mul (1 / β)
  exact htend0.congr fun m ↦ (hdiff_sq m).symm

/-- For every $n \in \mathbb{Z}$, the shifted dual generator $T_{\beta n}\tilde{\phi}$ lies in
the closed shift-invariant subspace $V_\beta^2(\phi)$. -/
theorem translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp (β : ℝ) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) (n : ℤ) :
    Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis) ∈
      shiftInvariantSubspaceLp β hφ := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  obtain ⟨hA, -, hbd⟩ := psiPeriodizationLp_bounds_of_isRieszBasis hβ hφ hBasis
  let g₀ : ℝ → ℝ := fun ω ↦
    if psiPeriodizationLp β φhat ω < β * A then 0 else β / psiPeriodizationLp β φhat ω
  obtain ⟨s, c, hlim⟩ := trigPoly_addCircle_approx hβ hA hφ
  let u : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m ↦
    ∑ k ∈ s m, c m k • Gabor.translateLp (β * (k + n : ℤ)) (hφ.toLp φ)
  have hu_mem : ∀ m : ℕ, u m ∈ shiftInvariantSubspaceLp β hφ := fun m ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + n, rfl⟩))
  have hΨ_meas : Measurable (psiPeriodizationLp β φhat) := measurable_psiPeriodizationLp β φhat
  have hg₀_meas : Measurable g₀ :=
    Measurable.ite (measurableSet_lt hΨ_meas measurable_const) measurable_const
      (measurable_const.div hΨ_meas)
  have hg₀_per : ∀ (j : ℤ) (ω : ℝ), g₀ (ω + (j : ℝ) / β) = g₀ ω := fun j ω ↦ by
    dsimp only [g₀]; rw [psiPeriodizationLp_periodic hβ.ne' φhat ω j]
  have hg₀_bd : ∀ ω : ℝ, 0 ≤ g₀ ω ∧ g₀ ω ≤ 1 / A := fun ω ↦ by
    dsimp only [g₀]; split_ifs with hlt
    · exact ⟨le_rfl, by positivity⟩
    · have hge := not_lt.1 hlt
      have hpos : 0 < psiPeriodizationLp β φhat ω := (mul_pos hβ hA).trans_le hge
      exact ⟨div_nonneg hβ.le hpos.le, (div_le_div_iff₀ hpos hA).2 (by nlinarith)⟩
  let P : ℕ → ℝ → ℂ := fun m ω ↦
    ∑ k ∈ s m, c m k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
      (ω : ℂ))
  have hnorm_sq : ∀ m : ℕ,
      ‖u m - Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis)‖ ^ 2 =
        ∫ ω in Set.Ioc 0 (1 / β), ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * psiPeriodizationLp β φhat ω := by
    intro m
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, map_sub]
    have hre : ∀ v : Lp ℂ 2 (volume : Measure ℝ), ‖v‖ ^ 2 = ∫ ω : ℝ, ‖v ω‖ ^ 2 := fun v ↦ by
      have h1 : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
      rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
      exact integral_congr_ae (.of_forall fun ω ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v ω))
    rw [hre]
    have hft_u : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (u m)) : ℝ → ℂ) =ᵐ[volume]
        fun ω ↦ P m ω * Complex.exp (-2 * Real.pi * Complex.I * ((β * (n : ℝ) : ℝ) : ℂ) *
          (ω : ℂ)) * φhat ω := by
      have hmap : Lp.fourierTransformₗᵢ ℝ ℂ (u m) =
          ∑ k ∈ s m, c m k • Gabor.modulateLp (-(β * ((k + n : ℤ) : ℝ))) φhat := by
        dsimp only [u]; rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Gabor.fourierTransform_translateLp]
      have hsum_ae : ∀ t : Finset ℤ,
          (⇑(∑ k ∈ t, c m k • Gabor.modulateLp (-(β * ((k + n : ℤ) : ℝ))) φhat) : ℝ → ℂ) =ᵐ[
            volume]
          fun ω ↦ ∑ k ∈ t, c m k *
            Complex.exp (-2 * Real.pi * Complex.I * ((β * ((k + n : ℤ) : ℝ) : ℝ) : ℂ) *
              (ω : ℂ)) * φhat ω := fun t ↦ by
        induction t using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
        | cons a t ha ih =>
          have h1 := Lp.coeFn_add
            (c m a • Gabor.modulateLp (-(β * ((a + n : ℤ) : ℝ))) φhat)
            (∑ k ∈ t, c m k • Gabor.modulateLp (-(β * ((k + n : ℤ) : ℝ))) φhat)
          have h2 := Lp.coeFn_smul (c m a) (Gabor.modulateLp (-(β * ((a + n : ℤ) : ℝ))) φhat)
          have h3 := Gabor.coeFn_modulateLp (-(β * ((a + n : ℤ) : ℝ))) φhat
          filter_upwards [h1, h2, h3, ih] with ω hx1 hx2 hx3 hx4
          simp only [Finset.sum_cons] at hx1 ⊢
          rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, Gabor.modulateFun_apply,
            hx4]
          have hexp_a :
              (2 : ℂ) * Real.pi * Complex.I * ((-(β * ((a + n : ℤ) : ℝ)) : ℝ) : ℂ) * (ω : ℂ) =
              -2 * Real.pi * Complex.I * ((β * ((a + n : ℤ) : ℝ) : ℝ) : ℂ) * (ω : ℂ) := by
            push_cast; ring
          rw [hexp_a]
          ring
      rw [hmap]
      filter_upwards [hsum_ae (s m)] with ω hω
      rw [hω]; dsimp only [P]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (c m k) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 3; push_cast; ring
    have hft_d : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ
          (Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis))) : ℝ → ℂ) =ᵐ[volume]
        fun ω ↦ (g₀ ω : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((β * (n : ℝ) : ℝ) : ℂ) *
          (ω : ℂ)) * φhat ω := by
      rw [Gabor.fourierTransform_translateLp, fourierTransform_dualGeneratorLp]
      filter_upwards [Gabor.coeFn_modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis),
        coeFn_dualSymbolLp β hφ hβ hBasis, hbd] with ω hm hs hω
      have hge := hω.1
      have hpos : 0 < psiPeriodizationLp β φhat ω := (mul_pos hβ hA).trans_le hge
      have hds : dualSymbolFun β φhat ω = (g₀ ω : ℂ) * φhat ω := by
        rw [dualSymbolFun_def, ite_eq_right hpos.ne']
        dsimp only [g₀]; rw [ite_eq_right (not_lt.2 hge), Complex.ofReal_div]
        ring
      rw [hm, Gabor.modulateFun_apply, hs, hds]
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((-(β * (n : ℝ)) : ℝ) : ℂ) * (ω : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ((β * (n : ℝ) : ℝ) : ℂ) * (ω : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp_eq]
      ring
    have hae_diff : (fun ω : ℝ ↦
          ‖(Lp.fourierTransformₗᵢ ℝ ℂ (u m) -
            Lp.fourierTransformₗᵢ ℝ ℂ
              (Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis))) ω‖ ^ 2) =ᵐ[volume]
        fun ω : ℝ ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * ‖φhat ω‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (Lp.fourierTransformₗᵢ ℝ ℂ (u m))
          (Lp.fourierTransformₗᵢ ℝ ℂ
            (Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis))),
        hft_u, hft_d] with ω hsub hu hd
      rw [hsub, Pi.sub_apply, hu, hd, ← sub_mul, ← sub_mul, norm_mul, norm_mul,
        show -2 * Real.pi * Complex.I * ((β * (n : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
          ((-2 * Real.pi * (β * (n : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
    rw [integral_congr_ae hae_diff]
    have hP_cont : Continuous (P m) := by
      dsimp only [P]
      generalize s m = t
      induction t using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add ih
    have hM_bound : ∀ ω : ℝ, 0 ≤ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 ∧
        ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 ≤ (∑ k ∈ s m, ‖c m k‖ + 1 / A) ^ 2 := fun ω ↦ by
      refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le (s m) _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
            ((-2 * Real.pi * (β * (k : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [Complex.norm_real, Real.norm_of_nonneg (hg₀_bd ω).1]; exact (hg₀_bd ω).2
    refine integral_shiftPeriodic_mul_norm_sq hβ φhat
      ((hP_cont.measurable.sub (Complex.continuous_ofReal.measurable.comp hg₀_meas)).norm.pow_const
        2)
      (fun j ω ↦ ?_) ⟨_, hM_bound⟩
    have hP_per : P m (ω + (j : ℝ) / β) = P m ω := by
      dsimp only [P]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * ((ω + (j : ℝ) / β : ℝ) : ℂ) =
          (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ)) +
            ((-(k * j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hβ.ne']; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hP_per, hg₀_per j ω]
  have hnorm_le : ∀ m : ℕ,
      ‖u m - Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis)‖ ^ 2 ≤
        (β * B) * ∫ ω in Set.Ioc 0 (1 / β), ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 := fun m ↦ by
    rw [hnorm_sq m]
    have hP_cont : Continuous (P m) := by
      dsimp only [P]
      generalize s m = t
      induction t using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add ih
    let M : ℝ := (∑ k ∈ s m, ‖c m k‖ + 1 / A) ^ 2
    have hM_bound : ∀ ω : ℝ, ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 ≤ M := fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        ((norm_sum_le (s m) _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
              ((-2 * Real.pi * (β * (k : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (hg₀_bd ω).1]; exact (hg₀_bd ω).2))) 2
    let μ := volume.restrict (Set.Ioc 0 (1 / β))
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hm_sq : Measurable fun ω ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 :=
      (hP_cont.measurable.sub (Complex.continuous_ofReal.measurable.comp hg₀_meas)).norm.pow_const 2
    have hint1 : Integrable (fun ω ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * psiPeriodizationLp β φhat ω) μ :=
      ((integrable_psiPeriodizationLp_Ioc hβ φhat).const_mul M).mono'
        (hm_sq.aestronglyMeasurable.mul (measurable_psiPeriodizationLp β φhat).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          have hnn : 0 ≤ psiPeriodizationLp β φhat ω := tsum_nonneg fun _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
          exact mul_le_mul_of_nonneg_right (hM_bound ω) hnn)
    have hint2 : Integrable (fun ω ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * (β * B)) μ :=
      ((integrable_const M).mul_const (β * B)).mono'
        (hm_sq.aestronglyMeasurable.mul_const _)
        (.of_forall fun ω ↦ by
          have hBB : 0 ≤ β * B := mul_nonneg hβ.le ((isRieszSequence_iff.1
            (isRieszSequence_translateLp_of_isRieszBasis hφ hBasis)).1.trans_le
            (isRieszSequence_iff.1
              (isRieszSequence_translateLp_of_isRieszBasis hφ hBasis)).2.1).le
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hBB)]
          exact mul_le_mul_of_nonneg_right (hM_bound ω) hBB)
    have hae_le : (fun ω ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * psiPeriodizationLp β φhat ω) ≤ᵐ[μ]
        fun ω ↦ ‖P m ω - (g₀ ω : ℂ)‖ ^ 2 * (β * B) := by
      filter_upwards [ae_restrict_of_ae hbd] with ω hω
      exact mul_le_mul_of_nonneg_left hω.2 (sq_nonneg _)
    exact (integral_mono_ae hint1 hint2 hae_le).trans_eq
      ((integral_mul_const _ _).trans (mul_comm _ _))
  have htend_sq : Tendsto (fun m ↦ ‖u m - Gabor.translateLp (β * n)
      (dualGeneratorLp β hφ hβ hBasis)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_le
      (by dsimp only [P, g₀]; simpa using hlim.const_mul (β * B))
  have htend_u : Tendsto u atTop
      (𝓝 (Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have heq :
        (fun m ↦ dist (u m) (Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis))) =
        fun m ↦ Real.sqrt
          (‖u m - Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis)‖ ^ 2) :=
      funext fun m ↦ by rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp htend_sq
  exact (isClosed_shiftInvariantSubspaceLp β hφ).mem_of_tendsto htend_u
    (Eventually.of_forall hu_mem)

/-- `dualGeneratorLp` belongs to the closed shift-invariant subspace $V_\beta^2(\phi)$. -/
theorem dualGeneratorLp_mem_shiftInvariantSubspaceLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    {A B : ℝ} (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    dualGeneratorLp β hφ hβ hBasis ∈ shiftInvariantSubspaceLp β hφ := by
  have h := translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp β hφ hβ hBasis 0
  simpa only [Int.cast_zero, mul_zero, Gabor.translateLp_zero] using h

/-! ### 3. Biorthogonality and Theorem 2.3 -/

/-- Biorthogonality of $(T_{\beta n} \tilde{\phi})_{n \in \mathbb{Z}}$ and
$(T_{\beta j} \phi)_{j \in \mathbb{Z}}$ in $L^2(\mathbb{R})$. -/
theorem inner_translateLp_dualGeneratorLp_translateLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    {A B : ℝ} (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) (n j : ℤ) :
    ⟪Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis),
      Gabor.translateLp (β * j) (hφ.toLp φ)⟫_ℂ = if n = j then 1 else 0 := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  obtain ⟨hA, -, hbd⟩ := psiPeriodizationLp_bounds_of_isRieszBasis hβ hφ hBasis
  have hint_eq :
      (∫ a : ℝ, ⟪(Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis)) a,
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) a⟫_ℂ) =
      ∫ ω : ℝ, star ((Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis)) ω) *
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) ω :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [RCLike.inner_apply (𝕜 := ℂ), Complex.star_def, mul_comm])
  rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, Gabor.fourierTransform_translateLp,
    Gabor.fourierTransform_translateLp, fourierTransform_dualGeneratorLp, L2.inner_def, hint_eq]
  have hint_prod : Integrable (fun ω : ℝ ↦
      star ((Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis)) ω) *
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) ω) volume := by
    have hli := L2.integrable_inner (𝕜 := ℂ)
      (Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis))
      (Gabor.modulateLp (-(β * (j : ℝ))) φhat)
    exact hli.congr (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [RCLike.inner_apply (𝕜 := ℂ), Complex.star_def, mul_comm])
  have hfold := integral_tsum_shift_Ioc_eq hβ hint_prod
  have h_ae : (fun ω : ℝ ↦ ∑' k : ℤ,
        star ((Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis))
          (ω + (k : ℝ) / β)) *
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) (ω + (k : ℝ) / β)) =ᵐ[
      volume.restrict (Set.Ioc 0 (1 / β))]
      fun ω : ℝ ↦ (β : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        ((n - j : ℤ) : ℂ) * (ω : ℂ)) := by
    have hq_fn (k : ℤ) := (measurePreserving_add_right (volume : Measure ℝ) ((k : ℝ) / β)
      ).quasiMeasurePreserving
    have hall : ∀ᵐ ω ∂volume, ∀ k : ℤ,
        (Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis)) (ω + (k : ℝ) / β) =
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ)) * dualSymbolFun β φhat (ω + (k : ℝ) / β) ∧
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) (ω + (k : ℝ) / β) =
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ)) * φhat (ω + (k : ℝ) / β) ∧
        (β * A ≤ psiPeriodizationLp β φhat (ω + (k : ℝ) / β) ∧
          psiPeriodizationLp β φhat (ω + (k : ℝ) / β) ≤ β * B) := ae_all_iff.2 fun k ↦ by
      filter_upwards [(hq_fn k).ae_eq_comp (Gabor.coeFn_modulateLp (-(β * (n : ℝ)))
          (dualSymbolLp β hφ hβ hBasis)),
        (hq_fn k).ae_eq_comp (coeFn_dualSymbolLp β hφ hβ hBasis),
        (hq_fn k).ae_eq_comp (Gabor.coeFn_modulateLp (-(β * (j : ℝ))) φhat),
        (hq_fn k).ae hbd] with ω hmn hds hmj hbdω
      dsimp only [Function.comp_apply] at hmn hds hmj
      refine ⟨?_, ?_, hbdω⟩
      · rw [hmn, Gabor.modulateFun_apply, hds]; congr 2; push_cast; ring
      · rw [hmj, Gabor.modulateFun_apply]; congr 2; push_cast; ring
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_of_ae hbd,
      ae_restrict_of_ae (ae_summable_psiPeriodizationLp hβ φhat)] with ω hk hω hsum_ψ
    have hterm : ∀ k : ℤ,
        star ((Gabor.modulateLp (-(β * (n : ℝ))) (dualSymbolLp β hφ hβ hBasis))
          (ω + (k : ℝ) / β)) *
        (Gabor.modulateLp (-(β * (j : ℝ))) φhat) (ω + (k : ℝ) / β) =
        ((β : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) *
          (ω : ℂ)) / ((psiPeriodizationLp β φhat ω : ℝ) : ℂ)) *
          ((‖φhat (ω + (k : ℝ) / β)‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      obtain ⟨h1, h2, hbd_k⟩ := hk k
      have hpos_k : 0 < psiPeriodizationLp β φhat (ω + (k : ℝ) / β) :=
        (mul_pos hβ hA).trans_le hbd_k.1
      rw [h1, h2, dualSymbolFun_def, ite_eq_right hpos_k.ne',
        psiPeriodizationLp_periodic hβ.ne' φhat ω k]
      have hconj_exp : star (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
          ((ω + (k : ℝ) / β : ℝ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
      have hexp_per :
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) * (ω : ℂ)) := by
        rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
            ((ω + (k : ℝ) / β : ℝ) : ℂ) +
            (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ) *
              ((ω + (k : ℝ) / β : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) * (ω : ℂ) +
              (((n - j) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hβ.ne']; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hconj_real : star ((psiPeriodizationLp β φhat ω : ℝ) : ℂ) =
          ((psiPeriodizationLp β φhat ω : ℝ) : ℂ) := by simp
      have hmul_star : star (φhat (ω + (k : ℝ) / β)) * φhat (ω + (k : ℝ) / β) =
          ((‖φhat (ω + (k : ℝ) / β)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      rw [star_mul', star_div₀, star_mul', hconj_exp, hconj_real, Complex.star_def,
        Complex.conj_ofReal]
      calc (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
              ((ω + (k : ℝ) / β : ℝ) : ℂ)) *
            (((β : ℂ) * star (φhat (ω + (k : ℝ) / β))) /
              ((psiPeriodizationLp β φhat ω : ℝ) : ℂ))) *
            (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ) *
              ((ω + (k : ℝ) / β : ℝ) : ℂ)) * φhat (ω + (k : ℝ) / β))
          = ((β : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) *
                ((ω + (k : ℝ) / β : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ) *
                ((ω + (k : ℝ) / β : ℝ) : ℂ))) /
              ((psiPeriodizationLp β φhat ω : ℝ) : ℂ)) *
              (star (φhat (ω + (k : ℝ) / β)) * φhat (ω + (k : ℝ) / β)) := by ring
        _ = _ := by rw [hexp_per, hmul_star]
    simp_rw [hterm, tsum_mul_left]
    have hsum_c : (∑' k : ℤ, ((‖φhat (ω + (k : ℝ) / β)‖ ^ 2 : ℝ) : ℂ)) =
        ((psiPeriodizationLp β φhat ω : ℝ) : ℂ) := by
      have hhas := hsum_ψ.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous
      exact hhas.tsum_eq
    have hpos_ω : 0 < psiPeriodizationLp β φhat ω := (mul_pos hβ hA).trans_le hω.1
    rw [hsum_c, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos_ω.ne')]
  rw [← hfold.2, integral_congr_ae h_ae, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const_mul]
  by_cases hnj : n = j
  · subst hnj
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, ↓reduceIte]
    rw [Complex.real_smul]
    norm_cast
    rw [mul_one]
    exact mul_one_div_cancel hβ.ne'
  · have hne : (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hβ.ne')) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hnj))
    have hderiv : ∀ ω ∈ Set.uIcc 0 (1 / β),
        HasDerivAt (fun x : ℝ ↦ (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) * (x : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) * (ω : ℂ)))
          ω := fun ω _ ↦ by
      have hd := (((hasDerivAt_id' (ω : ℂ)).const_mul
        (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ))).cexp.const_mul
        (2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ))⁻¹).comp_ofReal
      convert hd using 1
      field_simp [hne]
      exact (div_self (Complex.ofReal_ne_zero.mpr hβ.ne')).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show 2 * Real.pi * Complex.I * (β : ℂ) * ((n - j : ℤ) : ℂ) * ((1 / β : ℝ) : ℂ) =
        ((n - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hβ.ne'],
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, mul_zero, ite_eq_right hnj]

/-- Dual frame family characterization: the $\beta\mathbb{Z}$-shifts of `dualGeneratorLp` agree
with the canonical dual Riesz basis $n \mapsto S^{-1}(T_{\beta n}\phi)$ inside
$V_\beta^2(\phi)$. -/
theorem thm_dual_generator_family (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ}
    (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) (n : ℤ) :
    (⟨Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis),
      translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp β hφ hβ hBasis n⟩ :
        shiftInvariantSubspaceLp β hφ) =
      hBasis.isHilbertFrame.frameEquiv.symm (shiftBasisLp β hφ n) := by
  let d : ℤ → shiftInvariantSubspaceLp β hφ := fun k ↦
    ⟨Gabor.translateLp (β * k) (dualGeneratorLp β hφ hβ hBasis),
      translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp β hφ hβ hBasis k⟩
  have hbio : ∀ i j : ℤ, ⟪d i, shiftBasisLp β hφ j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦
    inner_translateLp_dualGeneratorLp_translateLp β hφ hβ hBasis i j
  have heq := congrFun (hBasis.eq_dualFamily_of_biorthogonal hbio) n
  exact heq.trans (hBasis.isHilbertFrame.dualFamily_apply n)

/-- Canonical dual generator formula: if $(T_{\beta n}\phi)_n$ is an $(A, B)$-Riesz basis for
$V_\beta^2(\phi)$ with frame operator $S$, then $\tilde{\phi} = \mathcal{F}^{-1}\theta$ equals
$S^{-1}\phi$. -/
theorem thm_dual_generator (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    (⟨dualGeneratorLp β hφ hβ hBasis,
      dualGeneratorLp_mem_shiftInvariantSubspaceLp β hφ hβ hBasis⟩ :
        shiftInvariantSubspaceLp β hφ) =
      hBasis.isHilbertFrame.frameEquiv.symm (shiftBasisLp β hφ 0) := by
  have h := thm_dual_generator_family β hφ hβ hBasis 0
  simpa only [Int.cast_zero, mul_zero, Gabor.translateLp_zero] using h

/-- Almost-everywhere formula for `dualSymbolLp` when
$\phi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$: `dualSymbolLp` agrees a.e. with
$\frac{\beta \mathcal{F}\phi(\omega)}{\Psi_\beta(\omega)}
\mathbf{1}_{\{\Psi_\beta \neq 0\}}(\omega)$. -/
theorem thm_dual_generator_of_integrable (β : ℝ) {φ : ℝ → ℂ} (hφ₁ : Integrable φ volume)
    (hφ₂ : MemLp φ 2 volume) {A B : ℝ} (hβ : 0 < β)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ₂) A B) :
    (⇑(dualSymbolLp β hφ₂ hβ hBasis) : ℝ → ℂ) =ᵐ[volume]
      fun ω ↦ if psiPeriodization β φ ω = 0 then 0
        else ((β : ℂ) * 𝓕 φ ω) / ((psiPeriodization β φ ω : ℝ) : ℂ) := by
  filter_upwards [coeFn_dualSymbolLp β hφ₂ hβ hBasis, hφ₁.coeFn_fourier_toLp hφ₂,
    psiPeriodization_ae_eq_psiPeriodizationLp β hφ₁ hφ₂] with ω hs hf hψ
  rw [hs, dualSymbolFun_def, hψ,
    show (Lp.fourierTransformₗᵢ ℝ ℂ (hφ₂.toLp φ)) ω = 𝓕 φ ω from hf]

/-- The dual generator spans the same closed shift-invariant space:
$V_\beta^2(\tilde{\phi}) = V_\beta^2(\phi)$. -/
theorem shiftInvariantSubspaceLp_dualGenerator_eq (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    {A B : ℝ} (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    shiftInvariantSubspaceLp β (Lp.memLp (dualGeneratorLp β hφ hβ hBasis)) =
      shiftInvariantSubspaceLp β hφ := by
  have hto : (Lp.memLp (dualGeneratorLp β hφ hβ hBasis)).toLp
        (dualGeneratorLp β hφ hβ hBasis : ℝ → ℂ) =
      dualGeneratorLp β hφ hβ hBasis :=
    Lp.ext_iff.mpr (Lp.memLp (dualGeneratorLp β hφ hβ hBasis)).coeFn_toLp
  refine le_antisymm ?_ ?_
  · rw [shiftInvariantSubspaceLp_def]
    refine (Submodule.span ℂ _).topologicalClosure_minimal (Submodule.span_le.2 ?_)
      (isClosed_shiftInvariantSubspaceLp β hφ)
    rintro _ ⟨n, rfl⟩
    rw [hto]
    exact translateLp_dualGeneratorLp_mem_shiftInvariantSubspaceLp β hφ hβ hBasis n
  · rw [shiftInvariantSubspaceLp_def]
    refine (Submodule.span ℂ _).topologicalClosure_minimal (Submodule.span_le.2 ?_)
      (isClosed_shiftInvariantSubspaceLp β (Lp.memLp (dualGeneratorLp β hφ hβ hBasis)))
    rintro _ ⟨n, rfl⟩
    have hsum_d : HasSum (fun k : ℤ ↦
          ⟪shiftBasisLp β hφ k, shiftBasisLp β hφ n⟫_ℂ •
            hBasis.isHilbertFrame.dualFamily k) (shiftBasisLp β hφ n) :=
      hBasis.isHilbertFrame.hasSum_inner_dualFamily (shiftBasisLp β hφ n)
    have hmap := hsum_d.mapL (shiftInvariantSubspaceLp β hφ).subtypeL
    have hterm_eq : (fun k : ℤ ↦ ((shiftInvariantSubspaceLp β hφ).subtypeL)
          (⟪shiftBasisLp β hφ k, shiftBasisLp β hφ n⟫_ℂ •
            hBasis.isHilbertFrame.dualFamily k)) =
        fun k : ℤ ↦ ⟪Gabor.translateLp (β * k) (hφ.toLp φ),
          Gabor.translateLp (β * n) (hφ.toLp φ)⟫_ℂ •
            Gabor.translateLp (β * k)
              ((Lp.memLp (dualGeneratorLp β hφ hβ hBasis)).toLp
                (dualGeneratorLp β hφ hβ hBasis : ℝ → ℂ)) := by
      ext k
      have hfam := thm_dual_generator_family β hφ hβ hBasis k
      rw [← hBasis.isHilbertFrame.dualFamily_apply k] at hfam
      have hval : (hBasis.isHilbertFrame.dualFamily k : Lp ℂ 2 (volume : Measure ℝ)) =
          Gabor.translateLp (β * k) (dualGeneratorLp β hφ hβ hBasis) :=
        congrArg Subtype.val hfam.symm
      simp only [Submodule.coe_subtypeL, Submodule.coe_smul_of_tower, Submodule.coe_subtype,
        hval, hto]
      rfl
    rw [hterm_eq] at hmap
    exact (isClosed_shiftInvariantSubspaceLp β (Lp.memLp (dualGeneratorLp β hφ hβ hBasis))
      ).mem_of_tendsto hmap (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)))

/-- Biorthogonal $L^2$-expansion of any $f \in V_\beta^2(\phi)$ in terms of the dual generator:
$f = \sum_{n \in \mathbb{Z}} \langle f, T_{\beta n}\phi\rangle T_{\beta n}\tilde{\phi}$
(up to conjugate convention in the first slot). -/
theorem hasSum_inner_phi_dualGeneratorLp (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ}
    (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ shiftInvariantSubspaceLp β hφ) :
    HasSum (fun n : ℤ ↦ ⟪Gabor.translateLp (β * n) (hφ.toLp φ), f⟫_ℂ •
      Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis)) f := by
  have h := (hBasis.isHilbertFrame.hasSum_inner_dualFamily ⟨f, hf⟩).mapL
    (shiftInvariantSubspaceLp β hφ).subtypeL
  refine h.congr_fun fun n ↦ ?_
  have hfam := thm_dual_generator_family β hφ hβ hBasis n
  rw [← hBasis.isHilbertFrame.dualFamily_apply n] at hfam
  have hval : (hBasis.isHilbertFrame.dualFamily n : Lp ℂ 2 (volume : Measure ℝ)) =
      Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis) :=
    congrArg Subtype.val hfam.symm
  simp only [Submodule.coe_subtypeL, Submodule.coe_smul_of_tower, Submodule.coe_subtype, hval]
  rfl

/-- Primal $L^2$-expansion of any $f \in V_\beta^2(\phi)$ via dual-generator inner products:
$f = \sum_{n \in \mathbb{Z}} \langle f, T_{\beta n}\tilde{\phi}\rangle T_{\beta n}\phi$. -/
theorem hasSum_inner_dualGeneratorLp_phi (β : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) {A B : ℝ}
    (hβ : 0 < β) (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ∈ shiftInvariantSubspaceLp β hφ) :
    HasSum (fun n : ℤ ↦
      ⟪Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis), f⟫_ℂ •
        Gabor.translateLp (β * n) (hφ.toLp φ)) f := by
  have h := (hBasis.isHilbertFrame.hasSum_dualFamily_inner ⟨f, hf⟩).mapL
    (shiftInvariantSubspaceLp β hφ).subtypeL
  refine h.congr_fun fun n ↦ ?_
  have hfam := thm_dual_generator_family β hφ hβ hBasis n
  rw [← hBasis.isHilbertFrame.dualFamily_apply n] at hfam
  have hval : (hBasis.isHilbertFrame.dualFamily n : Lp ℂ 2 (volume : Measure ℝ)) =
      Gabor.translateLp (β * n) (dualGeneratorLp β hφ hβ hBasis) :=
    congrArg Subtype.val hfam.symm
  simp only [Submodule.coe_subtypeL, Submodule.coe_smul_of_tower, Submodule.coe_subtype]
  congr 1
  exact congrArg (⟪·, f⟫_ℂ) hval.symm

end Papers.arxiv_2109_02494
