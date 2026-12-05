module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_00409.MainOptimization

/-!
# Continuous-Time RKHS Bridges, Kernel Stability, Continuity, and Riemann-Sum Integrability

This module formalizes the zero-extension and domain-restriction bridges between `[0, ∞)` and `ℝ`
for continuous-time reproducing kernel Hilbert spaces, the sufficiency of continuous-time kernel
integrability for BIBO stability, continuity of RKHS functions from joint continuity of the kernel,
uniform Riemann-sum approximations on compact squares `[0, r]²`, and the Riemann-quadrature
criterion showing that quadratic-form bounds yield `L¹([0, ∞))` membership, from Sections IV-A,
IV-C, and Appendix A-B of Mohammad Khosravi and Roy S. Smith, *"Kernel-based Impulse Response
Identification with Side-Information on Steady-State Gain"* (`arXiv:2111.00409v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.extendIciZero`, `Papers.arxiv_2111_00409.restrictKernelIci`, and
  `Papers.arxiv_2111_00409.rkhsKernelCT`: zero-extension of functions from `[0, ∞)` to `ℝ`,
  kernel restriction to `[0, ∞)²`, and zero-extended reproducing kernel on `ℝ × ℝ`.
* `Papers.arxiv_2111_00409.integral_abs_integral_mul_le_of_isIntegrableKernelCT` and
  `Papers.arxiv_2111_00409.isStableKernelCT_of_isIntegrableKernelCT_of_row`: continuous-time
  `L¹`-`L^∞` convolution bound and integrability-implies-stability criterion.
* `Papers.arxiv_2111_00409.continuous_apply_of_continuousOn_rkhsKernelCT`,
  `Papers.arxiv_2111_00409.continuousOn_param_intervalIntegral`,
  `Papers.arxiv_2111_00409.approx_doubleRiemannSum_Icc`,
  `Papers.arxiv_2111_00409.weightedRiemannSectionSum`,
  `Papers.arxiv_2111_00409.riemannSectionSum`,
  `Papers.arxiv_2111_00409.inner_weightedRiemannSectionSum`,
  `Papers.arxiv_2111_00409.inner_riemannSectionSum`,
  `Papers.arxiv_2111_00409.inner_riemannSectionSum_riemannSectionSum`, and
  `Papers.arxiv_2111_00409.integrableOn_and_le_of_quadForm_bound`: continuity of RKHS elements,
  uniform double Riemann-sum approximations, Riemann-sum kernel-section vectors `f_n^{(r)}`, and
  the criterion implying `L¹([0, ∞))` integrability from uniform quadratic-form bounds.

## Source correspondence

* `sec_04_MainOptimization.tex`, lines 191–228:
  `integral_abs_integral_mul_le_of_isIntegrableKernelCT`,
  `isStableKernelCT_of_isIntegrableKernelCT_of_row`.
* `sec_99_Appendix.tex`, lines 56–240: `continuous_apply_of_continuousOn_rkhsKernelCT`,
  `continuousOn_param_intervalIntegral`, `approx_doubleRiemannSum_Icc`,
  `weightedRiemannSectionSum`, `riemannSectionSum`, `riemannSectionSum_apply`,
  `inner_riemannSectionSum`, `inner_riemannSectionSum_riemannSectionSum`,
  `integrableOn_and_le_of_quadForm_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### Section 1: Continuous-Time Domain (`[0, ∞) = Set.Ici (0 : ℝ)`) Bridge Helpers -/

section ContinuousTimeBridges

/-- Zero-extension of a function `f : Set.Ici (0 : ℝ) → ℝ` on `[0, ∞)` to `ℝ`, taking `f ⟨t, ht⟩`
for `0 ≤ t` and `0` for `t < 0`. -/
noncomputable def extendIciZero (f : Set.Ici (0 : ℝ) → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then f ⟨t, ht⟩ else 0

/-- Definitional expansion of `extendIciZero`. -/
theorem extendIciZero_def (f : Set.Ici (0 : ℝ) → ℝ) (t : ℝ) :
    extendIciZero f t = if ht : 0 ≤ t then f ⟨t, ht⟩ else 0 := by rfl

@[simp, grind =]
theorem extendIciZero_of_nonneg (f : Set.Ici (0 : ℝ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    extendIciZero f t = f ⟨t, ht⟩ := by
  simp [extendIciZero, ht]

@[simp, grind =]
theorem extendIciZero_coe (f : Set.Ici (0 : ℝ) → ℝ) (t : Set.Ici (0 : ℝ)) :
    extendIciZero f t.1 = f t :=
  extendIciZero_of_nonneg f t.2

@[simp, grind =]
theorem extendIciZero_of_neg (f : Set.Ici (0 : ℝ) → ℝ) {t : ℝ} (ht : t < 0) :
    extendIciZero f t = 0 := by
  simp [extendIciZero, not_le.mpr ht]

@[simp, grind =]
theorem extendIciZero_zero : extendIciZero 0 = 0 := by
  ext t
  by_cases ht : 0 ≤ t <;> simp [extendIciZero, ht]

/-- Linearity of `extendIciZero` with respect to addition. -/
theorem extendIciZero_add (f₁ f₂ : Set.Ici (0 : ℝ) → ℝ) :
    extendIciZero (f₁ + f₂) = extendIciZero f₁ + extendIciZero f₂ := by
  ext t
  by_cases ht : 0 ≤ t <;> simp [extendIciZero, ht]

/-- Linearity of `extendIciZero` with respect to scalar multiplication. -/
theorem extendIciZero_smul (c : ℝ) (f : Set.Ici (0 : ℝ) → ℝ) :
    extendIciZero (c • f) = c • extendIciZero f := by
  ext t
  by_cases ht : 0 ≤ t <;> simp [extendIciZero, ht]

/-- Restriction of a scalar kernel `k : ℝ → ℝ → ℝ` to `[0, ∞) × [0, ∞)` (`Set.Ici (0 : ℝ)`). -/
def restrictKernelIci (k : ℝ → ℝ → ℝ) (s t : Set.Ici (0 : ℝ)) : ℝ :=
  k s.1 t.1

/-- Definitional expansion of `restrictKernelIci`. -/
theorem restrictKernelIci_def (k : ℝ → ℝ → ℝ) (s t : Set.Ici (0 : ℝ)) :
    restrictKernelIci k s t = k s.1 t.1 := by rfl

@[simp, grind =]
theorem restrictKernelIci_apply (k : ℝ → ℝ → ℝ) (s t : Set.Ici (0 : ℝ)) :
    restrictKernelIci k s t = k s.1 t.1 := by rfl

/-- Zero-extended continuous-time reproducing kernel `k : ℝ → ℝ → ℝ` of a scalar RKHS `H` over
`[0, ∞) = Set.Ici (0 : ℝ)`, equal to `rkhsScalarKernel H ⟨s, hs⟩ ⟨t, ht⟩` when `0 ≤ s` and
`0 ≤ t`, and `0` otherwise. -/
noncomputable def rkhsKernelCT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] (s t : ℝ) : ℝ :=
  if hs : 0 ≤ s then if ht : 0 ≤ t then rkhsScalarKernel H ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0

/-- Definitional expansion of `rkhsKernelCT`. -/
theorem rkhsKernelCT_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] (s t : ℝ) :
    rkhsKernelCT H s t =
      if hs : 0 ≤ s then if ht : 0 ≤ t then rkhsScalarKernel H ⟨s, hs⟩ ⟨t, ht⟩ else 0 else 0 := by
  rfl

@[simp, grind =]
theorem rkhsKernelCT_of_nonneg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rkhsKernelCT H s t = rkhsScalarKernel H ⟨s, hs⟩ ⟨t, ht⟩ := by
  simp [rkhsKernelCT_def, hs, ht]

@[simp, grind =]
theorem rkhsKernelCT_coe (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] (s t : Set.Ici (0 : ℝ)) :
    rkhsKernelCT H s.1 t.1 = rkhsScalarKernel H s t :=
  rkhsKernelCT_of_nonneg H s.2 t.2

/-- Symmetry of the zero-extended continuous-time reproducing kernel `rkhsKernelCT H`. -/
theorem rkhsKernelCT_symm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] (s t : ℝ) :
    rkhsKernelCT H s t = rkhsKernelCT H t s := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · rw [rkhsKernelCT_of_nonneg H hs ht, rkhsKernelCT_of_nonneg H ht hs, rkhsScalarKernel_symm]
  · simp [rkhsKernelCT_def, hs, ht]
  · simp [rkhsKernelCT_def, hs, ht]
  · simp [rkhsKernelCT_def, hs, ht]

/-- On `[0, ∞) × [0, ∞)`, `rkhsKernelCT` of `ScalarRKHS (restrictKernelIci k)` recovers `k`. -/
theorem rkhsKernelCT_scalarRKHS (k : ℝ → ℝ → ℝ)
    [Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rkhsKernelCT (ScalarRKHS (restrictKernelIci k)) s t = k s t := by
  rw [rkhsKernelCT_of_nonneg _ hs ht, rkhsScalarKernel_scalarRKHS, restrictKernelIci_apply]

private lemma eqOn_uncurry_rkhsKernelCT_scalarRKHS (k : ℝ → ℝ → ℝ)
    [Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef] :
    Set.EqOn (Function.uncurry (rkhsKernelCT (ScalarRKHS (restrictKernelIci k))))
      (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  exact rkhsKernelCT_scalarRKHS k hs ht

/-- `rkhsKernelCT (ScalarRKHS (restrictKernelIci k))` is integrable on `[0, ∞)²` if and only if
`k` satisfies `IsIntegrableKernelCT k`. -/
theorem isIntegrableKernelCT_rkhsKernelCT_iff (k : ℝ → ℝ → ℝ)
    [Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef] :
    IsIntegrableKernelCT (rkhsKernelCT (ScalarRKHS (restrictKernelIci k))) ↔
      IsIntegrableKernelCT k := by
  rw [isIntegrableKernelCT_iff, isIntegrableKernelCT_iff]
  exact integrableOn_congr_fun (eqOn_uncurry_rkhsKernelCT_scalarRKHS k)
    (measurableSet_Ici.prod measurableSet_Ici)

/-- `rkhsKernelCT (ScalarRKHS (restrictKernelIci k))` is continuous on `[0, ∞)²` if and only if
`k` is continuous on `[0, ∞)²`. -/
theorem continuousOn_uncurry_rkhsKernelCT_iff (k : ℝ → ℝ → ℝ)
    [Fact (scalarKernelMatrix (restrictKernelIci k)).PosSemidef] :
    ContinuousOn (Function.uncurry (rkhsKernelCT (ScalarRKHS (restrictKernelIci k))))
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↔
      ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  continuousOn_congr (eqOn_uncurry_rkhsKernelCT_scalarRKHS k)

end ContinuousTimeBridges

/-! ### Section 2: Continuous-Time Kernel Integrability Implies BIBO Stability -/

section ContinuousTimeKernelIntegrability

private lemma integrable_uncurry_prod_of_isIntegrableKernelCT {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k) :
    Integrable (Function.uncurry k)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
  have hk' := (isIntegrableKernelCT_iff k).mp hk
  rw [IntegrableOn, Measure.volume_eq_prod] at hk'
  rwa [Measure.prod_restrict]

private lemma integrable_mul_uncurry_of_isIntegrableKernelCT {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k) {u : ℝ → ℝ} {M : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))))
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), |u s| ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ u p.2 * k p.1 p.2)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hk_prod := integrable_uncurry_prod_of_isIntegrableKernelCT hk
  refine (hk_prod.norm.const_mul M).mono'
    (hu_meas.comp_snd.mul hk_prod.aestronglyMeasurable) ?_
  have hs_ae : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Set.Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)
  filter_upwards [hs_ae] with p hp
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hu p.2 hp) (abs_nonneg _)

/-- Explicit `L¹`-`L^∞` bound for an integrable continuous-time kernel on `[0, ∞)²`: if `u` is
measurable on `[0, ∞)` and `|u s| ≤ M` for all `s ≥ 0`, then
`∫ t in [0, ∞), |∫ s in [0, ∞), u s * k t s| ≤ M * ∫ t in [0, ∞), ∫ s in [0, ∞), |k t s|`. -/
theorem integral_abs_integral_mul_le_of_isIntegrableKernelCT {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k) {u : ℝ → ℝ} {M : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))))
    (hu : ∀ s ∈ Set.Ici (0 : ℝ), |u s| ≤ M) :
    (∫ t in Set.Ici (0 : ℝ), |∫ s in Set.Ici (0 : ℝ), u s * k t s|) ≤
      M * ∫ t in Set.Ici (0 : ℝ), ∫ s in Set.Ici (0 : ℝ), |k t s| := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hk_prod := integrable_uncurry_prod_of_isIntegrableKernelCT hk
  have hF := integrable_mul_uncurry_of_isIntegrableKernelCT hk hu_meas hu
  have hLHS_int : Integrable (fun t ↦ |∫ s, u s * k t s ∂μ|) μ := hF.integral_prod_left.abs
  have hRHS_int : Integrable (fun t ↦ M * ∫ s, |k t s| ∂μ) μ :=
    hk_prod.integral_norm_prod_left.const_mul M
  calc
    (∫ t, |∫ s, u s * k t s ∂μ| ∂μ) ≤ ∫ t, M * (∫ s, |k t s| ∂μ) ∂μ := by
      refine integral_mono_ae hLHS_int hRHS_int ?_
      filter_upwards [hF.prod_right_ae, hk_prod.prod_right_ae] with t hFt hkt
      calc
        |∫ s, u s * k t s ∂μ| ≤ ∫ s, |u s * k t s| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ u s * k t s)
        _ ≤ ∫ s, M * |k t s| ∂μ := by
          refine integral_mono_ae hFt.abs (hkt.abs.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hu s hs) (abs_nonneg _)
        _ = M * ∫ s, |k t s| ∂μ := integral_const_mul M _
    _ = M * ∫ t, ∫ s, |k t s| ∂μ ∂μ := integral_const_mul M _

/-- Every integrable continuous-time kernel `k` whose sections `s ↦ k(t, s)` (`t ≥ 0`) are
integrable on `[0, ∞)` satisfies `IsStableKernelCT k`. -/
theorem isStableKernelCT_of_isIntegrableKernelCT_of_row {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k)
    (hrow : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun s ↦ k t s) (Set.Ici (0 : ℝ))) :
    IsStableKernelCT k := by
  rw [isStableKernelCT_iff]
  exact ⟨hrow, fun _ _ hu_meas hu ↦
    (integrable_mul_uncurry_of_isIntegrableKernelCT hk hu_meas hu).integral_prod_left⟩

end ContinuousTimeKernelIntegrability

/-! ### Section 3: Continuity, Riemann-Sum Approximations, and Quadratic-Form Integrability -/

section ContinuityAndRiemannApproximation

/-- In a continuous-time scalar RKHS `H` over `[0, ∞)`, if `rkhsKernelCT H` is continuous on
`[0, ∞)²`, then every function `g ∈ H` is continuous on `[0, ∞)`. -/
theorem continuous_apply_of_continuousOn_rkhsKernelCT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (g : H) :
    Continuous (g : Set.Ici (0 : ℝ) → ℝ) := by
  have hk_cont : Continuous fun p : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
      rkhsScalarKernel H p.1 p.2 := by
    have h := hcont.comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ ⟨p.1.2, p.2.2⟩
    refine h.congr fun p ↦ ?_
    simp [Function.uncurry]
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  have hquad : Tendsto (fun s : Set.Ici (0 : ℝ) ↦
      ‖g‖ * Real.sqrt (rkhsScalarKernel H s s - 2 * rkhsScalarKernel H s t +
        rkhsScalarKernel H t t)) (𝓝 t) (𝓝 0) := by
    have hdiag : Continuous fun s : Set.Ici (0 : ℝ) ↦ rkhsScalarKernel H s s :=
      hk_cont.comp (continuous_id.prodMk continuous_id)
    have hsec : Continuous fun s : Set.Ici (0 : ℝ) ↦ rkhsScalarKernel H s t :=
      hk_cont.comp (continuous_id.prodMk continuous_const)
    have hinner_cont : Continuous fun s : Set.Ici (0 : ℝ) ↦
        ‖g‖ * Real.sqrt (rkhsScalarKernel H s s - 2 * rkhsScalarKernel H s t +
          rkhsScalarKernel H t t) :=
      continuous_const.mul (Real.continuous_sqrt.comp
        ((hdiag.sub (continuous_const.mul hsec)).add continuous_const))
    have hval : ‖g‖ * Real.sqrt (rkhsScalarKernel H t t - 2 * rkhsScalarKernel H t t +
        rkhsScalarKernel H t t) = 0 := by
      have h0 : rkhsScalarKernel H t t - 2 * rkhsScalarKernel H t t +
          rkhsScalarKernel H t t = 0 := by ring
      rw [h0, Real.sqrt_zero, mul_zero]
    have hlim := (hinner_cont.continuousAt (x := t)).tendsto
    rw [hval] at hlim
    exact hlim
  refine squeeze_zero_norm (fun s ↦ ?_) hquad
  rw [Real.norm_eq_abs]
  have hsub : g s - g t = ⟪g, rkhsSection H s - rkhsSection H t⟫_ℝ := by
    rw [inner_sub_right, inner_rkhsSection, inner_rkhsSection]
  rw [hsub]
  calc
    |⟪g, rkhsSection H s - rkhsSection H t⟫_ℝ| ≤
        ‖g‖ * ‖rkhsSection H s - rkhsSection H t‖ := abs_real_inner_le_norm _ _
    _ = ‖g‖ * Real.sqrt (rkhsScalarKernel H s s - 2 * rkhsScalarKernel H s t +
          rkhsScalarKernel H t t) := by
      rw [← Real.sqrt_sq (norm_nonneg (rkhsSection H s - rkhsSection H t)),
        norm_rkhsSection_sub_sq]

private lemma continuousOn_extendIciZero_of_continuousOn_rkhsKernelCT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (g : H) :
    ContinuousOn (extendIciZero g) (Set.Ici (0 : ℝ)) := by
  have hg := continuous_apply_of_continuousOn_rkhsKernelCT hcont g
  have htot : Continuous fun x : ℝ ↦ g ⟨max x 0, le_max_right x 0⟩ :=
    hg.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  refine htot.continuousOn.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  simp [extendIciZero_of_nonneg g hx0, max_eq_left hx0]

private lemma intervalIntegral_sum_subintervals {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Set.Icc 0 r)) {n : ℕ} (hn : 0 < n) :
    ∫ s in (0 : ℝ)..r, f s =
      ∑ i ∈ Finset.range n,
        ∫ s in ((i : ℝ) / (n : ℝ) * r)..(((i + 1 : ℕ) : ℝ) / (n : ℝ) * r), f s := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ) * r
  have hint : ∀ k < n, IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    have ha : 0 ≤ a k := by dsimp [a]; positivity
    have hb : a (k + 1) ≤ r := by
      have h1 : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hk)
      dsimp [a]; nlinarith
    have hle : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact Nat.le_succ k
    exact (hf.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hle
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) hint
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = r := by
    dsimp [a]; rw [div_self (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [ha0, han] at hsum
  exact hsum.symm

private lemma tendsto_riemannSum_Icc {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Set.Icc 0 r)) :
    Tendsto (fun n : ℕ ↦ (r / (n : ℝ)) * ∑ i ∈ Finset.range n, f ((i : ℝ) / (n : ℝ) * r))
      atTop (𝓝 (∫ s in Set.Icc 0 r, f s)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hzero : ∫ s in Set.Icc (0 : ℝ) 0, f s = 0 := by
      rw [Set.Icc_self, integral_singleton, Measure.real, Real.volume_singleton,
        ENNReal.toReal_zero, zero_smul]
    rw [hzero]
    simp
  · have hIcc_eq : ∫ s in Set.Icc 0 r, f s = ∫ s in (0 : ℝ)..r, f s := by
      rw [intervalIntegral.integral_of_le hr, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq, Metric.tendsto_atTop]
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * r)) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / δ)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hrn_lt : r / (n : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have h1 : r < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hn
      nlinarith
    rw [Real.dist_eq, intervalIntegral_sum_subintervals hr hf hn_pos, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    let a := fun i : ℕ ↦ (i : ℝ) / (n : ℝ) * r
    let b := fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) / (n : ℝ) * r
    have hterm : ∀ i ∈ Finset.range n,
        |(r / (n : ℝ)) * f (a i) - ∫ s in (a i)..(b i), f s| ≤
          (ε / (2 * r)) * (r / (n : ℝ)) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hab : a i ≤ b i := by dsimp [a, b]; gcongr; exact Nat.le_succ i
      have hba : b i - a i = r / (n : ℝ) := by dsimp [a, b]; push_cast; ring
      have ha_mem : a i ∈ Set.Icc 0 r := by
        refine ⟨by dsimp [a]; positivity, ?_⟩
        have h1 : (i : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast hi_lt.le)
        dsimp [a]; nlinarith
      have hb_le : b i ≤ r := by
        have h1 : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast hi_lt)
        dsimp [b]; nlinarith
      have hint : IntervalIntegrable f volume (a i) (b i) :=
        (hf.mono (Set.Icc_subset_Icc ha_mem.1 hb_le)).intervalIntegrable_of_Icc hab
      have hconst : (r / (n : ℝ)) * f (a i) = ∫ _ in (a i)..(b i), f (a i) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
      have hbound : ∀ s ∈ Set.uIoc (a i) (b i), ‖f (a i) - f s‖ ≤ ε / (2 * r) := by
        intro s hs
        rw [Set.uIoc_of_le hab] at hs
        have hs_mem : s ∈ Set.Icc 0 r := ⟨ha_mem.1.trans hs.1.le, hs.2.trans hb_le⟩
        have hdist : dist (a i) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
          exact lt_of_le_of_lt (sub_le_sub_right hs.2 (a i)) (hba ▸ hrn_lt)
        exact le_of_lt (by simpa [Real.dist_eq] using hδ (a i) ha_mem s hs_mem hdist)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs, hba, abs_of_nonneg (show 0 ≤ r / (n : ℝ) by positivity)] at hle
      exact hle
    calc
      |∑ i ∈ Finset.range n, ((r / (n : ℝ)) * f (a i) - ∫ s in (a i)..(b i), f s)| ≤
          ∑ i ∈ Finset.range n, |(r / (n : ℝ)) * f (a i) - ∫ s in (a i)..(b i), f s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, (ε / (2 * r)) * (r / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_ne, hr_pos.ne']
      _ < ε := half_lt_self hε

/-- Parameterized interval integral `t ↦ ∫ s in c..d, K t s` of a jointly continuous kernel on
`[0, r]²` is continuous on `[0, r]`. -/
theorem continuousOn_param_intervalIntegral {K : ℝ → ℝ → ℝ} {r c d : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc 0 r ×ˢ Set.Icc 0 r))
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdr : d ≤ r) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in c..d, K t s) (Set.Icc 0 r) := by
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK)
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  rcases eq_or_lt_of_le hcd with rfl | hcd_pos
  · refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
    simp [hε]
  · obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (d - c))) (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have hKs_t : ContinuousOn (fun s ↦ K t s) (Set.Icc c d) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht, ⟨hc.trans hs.1, hs.2.trans hdr⟩⟩
    have hint_t : IntervalIntegrable (fun s ↦ K t s) volume c d :=
      hKs_t.intervalIntegrable_of_Icc hcd
    have hKs_t0 : ContinuousOn (fun s ↦ K t₀ s) (Set.Icc c d) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ht₀, ⟨hc.trans hs.1, hs.2.trans hdr⟩⟩
    have hint_t0 : IntervalIntegrable (fun s ↦ K t₀ s) volume c d :=
      hKs_t0.intervalIntegrable_of_Icc hcd
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_t hint_t0]
    have hbound : ∀ s ∈ Set.uIoc c d, ‖K t s - K t₀ s‖ ≤ ε / (2 * (d - c)) := by
      intro s hs
      rw [Set.uIoc_of_le hcd] at hs
      have hs_mem : s ∈ Set.Icc 0 r := ⟨hc.trans hs.1.le, hs.2.trans hdr⟩
      have hp : dist (t, s) (t₀, s) < δ := by simpa [Prod.dist_eq] using hdist
      have hlt := hδ (t, s) ⟨ht, hs_mem⟩ (t₀, s) ⟨ht₀, hs_mem⟩ hp
      rw [Function.uncurry, Function.uncurry, Real.dist_eq] at hlt
      exact le_of_lt (by simpa only [Real.norm_eq_abs] using hlt)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hcd_pos)] at hle
    calc
      |∫ s in c..d, (K t s - K t₀ s)| ≤ ε / (2 * (d - c)) * (d - c) := hle
      _ = ε / 2 := by
        have hne : d - c ≠ 0 := sub_ne_zero.mpr hcd_pos.ne'
        field_simp [hne]
      _ < ε := half_lt_self hε

/-- Double Riemann-sum approximation on `[0, r]²` for any jointly continuous function `K` on
`[0, r] × [0, r]` (`0 ≤ r`). -/
theorem approx_doubleRiemannSum_Icc {K : ℝ → ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hK : ContinuousOn (Function.uncurry K) (Set.Icc 0 r ×ˢ Set.Icc 0 r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      |(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          K ((i : ℝ) / (n : ℝ) * r) ((j : ℝ) / (m : ℝ) * r) * (r ^ 2 / ((n : ℝ) * (m : ℝ)))) -
        ∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s| < ε := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine ⟨1, fun n _ m _ ↦ ?_⟩
    have hzero : (∫ t in Set.Icc (0 : ℝ) 0, ∫ s in Set.Icc (0 : ℝ) 0, K t s) = 0 := by
      rw [Set.Icc_self, integral_singleton, Measure.real, Real.volume_singleton,
        ENNReal.toReal_zero, zero_smul]
    rw [hzero]
    simpa using hε
  · have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK)
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * r ^ 2)) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / δ)
    refine ⟨max N₀ 1, fun n hn m hm ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hm)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hrn_lt : r / (n : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have h1 : r < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hn
      nlinarith
    have hrm_lt : r / (m : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
      have h1 : r < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hm
      nlinarith
    let a := fun i : ℕ ↦ (i : ℝ) / (n : ℝ) * r
    let b := fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) / (n : ℝ) * r
    let c := fun j : ℕ ↦ (j : ℝ) / (m : ℝ) * r
    let d := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (m : ℝ) * r
    have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ by dsimp [c]; positivity
    have hcd : ∀ j, c j ≤ d j := fun j ↦ by dsimp [c, d]; gcongr; exact Nat.le_succ j
    have hdr : ∀ j ∈ Finset.range m, d j ≤ r := by
      intro j hj
      have h1 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast Finset.mem_range.mp hj)
      dsimp [d]; nlinarith
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; positivity
    have hab : ∀ i, a i ≤ b i := fun i ↦ by dsimp [a, b]; gcongr; exact Nat.le_succ i
    have hbr : ∀ i ∈ Finset.range n, b i ≤ r := by
      intro i hi
      have h1 : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast Finset.mem_range.mp hi)
      dsimp [b]; nlinarith
    have hinner_eq : ∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s := by
      have h1 : (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s) =
          ∫ t in (0 : ℝ)..r, ∫ s in (0 : ℝ)..r, K t s := by
        rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        rw [intervalIntegral.integral_of_le hr, MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [h1]
      have hF_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..r, K t s) (Set.Icc 0 r) :=
        continuousOn_param_intervalIntegral hK le_rfl hr le_rfl
      rw [intervalIntegral_sum_subintervals hr hF_cont hn_pos]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsum_fn : Set.EqOn (fun t ↦ ∫ s in (0 : ℝ)..r, K t s)
          (fun t ↦ ∑ j ∈ Finset.range m, ∫ s in (c j)..(d j), K t s)
          (Set.uIcc (a i) (b i)) := by
        intro t ht
        rw [Set.uIcc_of_le (hab i)] at ht
        have ht_mem : t ∈ Set.Icc 0 r := ⟨(ha_nonneg i).trans ht.1, ht.2.trans (hbr i hi)⟩
        have hKt_cont : ContinuousOn (fun s ↦ K t s) (Set.Icc 0 r) :=
          hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht_mem, hs⟩
        exact intervalIntegral_sum_subintervals hr hKt_cont hm_pos
      rw [intervalIntegral.integral_congr hsum_fn, intervalIntegral.integral_finsetSum]
      intro j hj
      exact ((continuousOn_param_intervalIntegral hK (hc_nonneg j) (hcd j) (hdr j hj)).mono
        (Set.Icc_subset_Icc (ha_nonneg i) (hbr i hi))).intervalIntegrable_of_Icc (hab i)
    rw [hinner_eq, ← Finset.sum_sub_distrib]
    have hcell : ∀ i ∈ Finset.range n,
        |(∑ j ∈ Finset.range m, K (a i) (c j) * (r ^ 2 / ((n : ℝ) * (m : ℝ)))) -
            ∑ j ∈ Finset.range m, ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s| ≤
          (m : ℝ) * ((ε / (2 * r ^ 2)) * (r ^ 2 / ((n : ℝ) * (m : ℝ)))) := by
      intro i hi
      rw [← Finset.sum_sub_distrib]
      have hba : b i - a i = r / (n : ℝ) := by dsimp [a, b]; push_cast; ring
      have ha_mem : a i ∈ Set.Icc 0 r := ⟨ha_nonneg i, (hab i).trans (hbr i hi)⟩
      have hj_bound : ∀ j ∈ Finset.range m,
          |K (a i) (c j) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) -
              ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s| ≤
            (ε / (2 * r ^ 2)) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) := by
        intro j hj
        have hdc : d j - c j = r / (m : ℝ) := by dsimp [c, d]; push_cast; ring
        have hc_mem : c j ∈ Set.Icc 0 r := ⟨hc_nonneg j, (hcd j).trans (hdr j hj)⟩
        have hconst : K (a i) (c j) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) =
            ∫ _ in (a i)..(b i), (r / (m : ℝ)) * K (a i) (c j) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hba]
          ring
        have hint_outer : IntervalIntegrable (fun t ↦ ∫ s in (c j)..(d j), K t s)
            volume (a i) (b i) :=
          ((continuousOn_param_intervalIntegral hK (hc_nonneg j) (hcd j) (hdr j hj)).mono
            (Set.Icc_subset_Icc (ha_nonneg i) (hbr i hi))).intervalIntegrable_of_Icc (hab i)
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint_outer]
        have h_in : ∀ t ∈ Set.uIoc (a i) (b i),
            ‖(r / (m : ℝ)) * K (a i) (c j) - ∫ s in (c j)..(d j), K t s‖ ≤
              (ε / (2 * r ^ 2)) * (r / (m : ℝ)) := by
          intro t ht
          rw [Set.uIoc_of_le (hab i)] at ht
          have ht_mem : t ∈ Set.Icc 0 r := ⟨(ha_nonneg i).trans ht.1.le, ht.2.trans (hbr i hi)⟩
          have hconst_in : (r / (m : ℝ)) * K (a i) (c j) =
              ∫ _ in (c j)..(d j), K (a i) (c j) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hdc]
          have hint_in : IntervalIntegrable (fun s ↦ K t s) volume (c j) (d j) :=
            ((hK.comp (continuousOn_const.prodMk continuousOn_id)
              fun s hs ↦ ⟨ht_mem, hs⟩).mono
              (Set.Icc_subset_Icc (hc_nonneg j) (hdr j hj))).intervalIntegrable_of_Icc (hcd j)
          rw [hconst_in, ← intervalIntegral.integral_sub intervalIntegrable_const hint_in]
          have hle_in := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := c j) (b := d j) (C := ε / (2 * r ^ 2)) fun s hs ↦ by
              rw [Set.uIoc_of_le (hcd j)] at hs
              have hs_mem : s ∈ Set.Icc 0 r := ⟨(hc_nonneg j).trans hs.1.le, hs.2.trans (hdr j hj)⟩
              have hdt : dist (a i) t < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
                exact lt_of_le_of_lt (sub_le_sub_right ht.2 (a i)) (hba ▸ hrn_lt)
              have hds : dist (c j) s < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
                exact lt_of_le_of_lt (sub_le_sub_right hs.2 (c j)) (hdc ▸ hrm_lt)
              have hp : dist (a i, c j) (t, s) < δ := by
                rw [Prod.dist_eq]; exact max_lt hdt hds
              have hlt := hδ (a i, c j) ⟨ha_mem, hc_mem⟩ (t, s) ⟨ht_mem, hs_mem⟩ hp
              rw [Function.uncurry, Function.uncurry, Real.dist_eq] at hlt
              exact le_of_lt (by rw [Real.norm_eq_abs]; exact hlt)
          rw [Real.norm_eq_abs, hdc, abs_of_nonneg (show 0 ≤ r / (m : ℝ) by positivity)] at hle_in
          exact hle_in
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const h_in
        rw [Real.norm_eq_abs, hba, abs_of_nonneg (show 0 ≤ r / (n : ℝ) by positivity)] at hle
        exact hle.trans_eq (by ring)
      calc
        |∑ j ∈ Finset.range m, (K (a i) (c j) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) -
            ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s)| ≤
            ∑ j ∈ Finset.range m, |K (a i) (c j) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) -
              ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range m, (ε / (2 * r ^ 2)) * (r ^ 2 / ((n : ℝ) * (m : ℝ))) :=
          Finset.sum_le_sum hj_bound
        _ = (m : ℝ) * ((ε / (2 * r ^ 2)) * (r ^ 2 / ((n : ℝ) * (m : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      |∑ i ∈ Finset.range n, ((∑ j ∈ Finset.range m, K (a i) (c j) *
            (r ^ 2 / ((n : ℝ) * (m : ℝ)))) -
          ∑ j ∈ Finset.range m, ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s)| ≤
          ∑ i ∈ Finset.range n, |(∑ j ∈ Finset.range m, K (a i) (c j) *
              (r ^ 2 / ((n : ℝ) * (m : ℝ)))) -
            ∑ j ∈ Finset.range m, ∫ t in (a i)..(b i), ∫ s in (c j)..(d j), K t s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n,
            (m : ℝ) * ((ε / (2 * r ^ 2)) * (r ^ 2 / ((n : ℝ) * (m : ℝ)))) :=
        Finset.sum_le_sum hcell
      _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_ne, hm_ne, hr_pos.ne']
      _ < ε := half_lt_self hε

section WeightedRiemannSectionSums

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]

/-- The weighted Riemann-sum kernel-section approximation
`(r / n) • ∑_{i=0}^{n-1} w((i / n) r) • k_{(i / n) r} ∈ H` on `[0, r]`. -/
noncomputable def weightedRiemannSectionSum (w : ℝ → ℝ) (r : ℝ) (n : ℕ) : H :=
  (r / (n : ℝ)) • ∑ i ∈ Finset.range n,
    w (max ((i : ℝ) / (n : ℝ) * r) 0) •
      rkhsSection H ⟨max ((i : ℝ) / (n : ℝ) * r) 0, le_max_right _ _⟩

/-- Definitional expansion of `weightedRiemannSectionSum`. -/
theorem weightedRiemannSectionSum_def (w : ℝ → ℝ) (r : ℝ) (n : ℕ) :
    weightedRiemannSectionSum H w r n =
      (r / (n : ℝ)) • ∑ i ∈ Finset.range n,
        w (max ((i : ℝ) / (n : ℝ) * r) 0) •
          rkhsSection H ⟨max ((i : ℝ) / (n : ℝ) * r) 0, le_max_right _ _⟩ := by rfl

/-- The Riemann-sum kernel-section approximation
`f_n^{(r)} = (r / n) • ∑_{i=0}^{n-1} k_{(i / n) r} ∈ H` on `[0, r]`. -/
noncomputable def riemannSectionSum (r : ℝ) (n : ℕ) : H :=
  weightedRiemannSectionSum H (fun _ ↦ 1) r n

/-- Definitional expansion of `riemannSectionSum`. -/
theorem riemannSectionSum_def (r : ℝ) (n : ℕ) :
    riemannSectionSum H r n =
      (r / (n : ℝ)) • ∑ i ∈ Finset.range n,
        rkhsSection H ⟨max ((i : ℝ) / (n : ℝ) * r) 0, le_max_right _ _⟩ := by
  simp [riemannSectionSum, weightedRiemannSectionSum]

variable {H}

/-- Pointwise evaluation of `riemannSectionSum H r n` at `s ∈ [0, ∞)` for `0 ≤ r`. -/
theorem riemannSectionSum_apply {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (s : Set.Ici (0 : ℝ)) :
    ⇑(riemannSectionSum H r n) s =
      (r / (n : ℝ)) *
        ∑ i ∈ Finset.range n, rkhsKernelCT H s.1 ((i : ℝ) / (n : ℝ) * r) := by
  have hval := congrArg (RKHS.eval H s) (riemannSectionSum_def H r n)
  rw [map_smul, map_sum] at hval
  simp only [RKHS.eval_apply, smul_eq_mul, rkhsSection_apply] at hval
  rw [hval]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 0 ≤ (i : ℝ) / (n : ℝ) * r := by positivity
  simp [max_eq_left hi, rkhsKernelCT_of_nonneg H s.2 hi]

/-- The inner product of `g ∈ H` with `weightedRiemannSectionSum H w r n` equals the weighted
Riemann sum `(r / n) ∑_{i=0}^{n-1} w((i / n) r) g((i / n) r)` when `0 ≤ r`. -/
theorem inner_weightedRiemannSectionSum (w : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : H) :
    ⟪g, weightedRiemannSectionSum H w r n⟫_ℝ =
      (r / (n : ℝ)) * ∑ i ∈ Finset.range n,
        w ((i : ℝ) / (n : ℝ) * r) * extendIciZero g ((i : ℝ) / (n : ℝ) * r) := by
  rw [weightedRiemannSectionSum_def, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : 0 ≤ (i : ℝ) / (n : ℝ) * r := by positivity
  rw [inner_smul_right, inner_rkhsSection]
  simp only [max_eq_left hi, extendIciZero_of_nonneg _ hi]

/-- The inner product of `riemannSectionSum H r n` with any `g ∈ H` equals the Riemann sum
`(r / n) ∑_{i=0}^{n-1} g((i / n) r)` when `0 ≤ r`. -/
theorem inner_riemannSectionSum {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : H) :
    ⟪riemannSectionSum H r n, g⟫_ℝ =
      (r / (n : ℝ)) * ∑ i ∈ Finset.range n, extendIciZero g ((i : ℝ) / (n : ℝ) * r) := by
  rw [real_inner_comm, riemannSectionSum, inner_weightedRiemannSectionSum _ hr n g]
  simp

/-- The inner product of two weighted Riemann-sum section vectors on `[0, r]` equals the weighted
double Riemann sum of `rkhsKernelCT H` over `[0, r]²`. -/
theorem inner_weightedRiemannSectionSum_weightedRiemannSectionSum (w : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (n m : ℕ) :
    ⟪weightedRiemannSectionSum H w r n, weightedRiemannSectionSum H w r m⟫_ℝ =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        (w ((i : ℝ) / (n : ℝ) * r) * w ((j : ℝ) / (m : ℝ) * r) *
          rkhsKernelCT H ((i : ℝ) / (n : ℝ) * r) ((j : ℝ) / (m : ℝ) * r)) *
          (r ^ 2 / ((n : ℝ) * (m : ℝ))) := by
  rw [weightedRiemannSectionSum_def, weightedRiemannSectionSum_def, real_inner_smul_left,
    real_inner_smul_right, sum_inner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : 0 ≤ (i : ℝ) / (n : ℝ) * r := by positivity
  have hj : 0 ≤ (j : ℝ) / (m : ℝ) * r := by positivity
  rw [real_inner_smul_left, real_inner_smul_right, inner_rkhsSection_rkhsSection,
    rkhsScalarKernel_symm, rkhsKernelCT_of_nonneg H hi hj]
  simp only [max_eq_left hi, max_eq_left hj]
  ring

/-- The inner product of two Riemann-sum section vectors `riemannSectionSum H r n` and
`riemannSectionSum H r m` equals the double Riemann sum of `rkhsKernelCT H` over `[0, r]²`. -/
theorem inner_riemannSectionSum_riemannSectionSum {r : ℝ} (hr : 0 ≤ r) (n m : ℕ) :
    ⟪riemannSectionSum H r n, riemannSectionSum H r m⟫_ℝ =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
        rkhsKernelCT H ((i : ℝ) / (n : ℝ) * r) ((j : ℝ) / (m : ℝ) * r) *
          (r ^ 2 / ((n : ℝ) * (m : ℝ))) := by
  simpa [riemannSectionSum] using
    inner_weightedRiemannSectionSum_weightedRiemannSectionSum (H := H) (fun _ ↦ 1) hr n m

end WeightedRiemannSectionSums

/-- Quadratic-form `L¹([0, ∞))` integrability criterion for a continuous-time scalar RKHS `H` with
continuous kernel `rkhsKernelCT H`: if every quadratic form
`∫_{[0,r]} ∫_{[0,r]} w(t) w(s) k(t, s)` with continuous `|w| ≤ 1` is bounded by `C ≥ 0`, then
every `g ∈ H` is integrable on `[0, ∞)` with `∫_{[0,∞)} |g| ≤ ‖g‖ √C`. -/
theorem integrableOn_and_le_of_quadForm_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {C : ℝ}
    (hquad : ∀ r : ℝ, 0 < r → ∀ w : ℝ → ℝ,
      ContinuousOn w (Set.Icc 0 r) → (∀ s ∈ Set.Icc 0 r, |w s| ≤ 1) →
      (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, w t * w s * rkhsKernelCT H t s) ≤ C)
    (g : H) :
    IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ)) ∧
      (∫ s in Set.Ici (0 : ℝ), |extendIciZero g s|) ≤ ‖g‖ * Real.sqrt C := by
  have hg_cont : ContinuousOn (extendIciZero g) (Set.Ici (0 : ℝ)) :=
    continuousOn_extendIciZero_of_continuousOn_rkhsKernelCT hcont g
  have hIcc_bound : ∀ r : ℝ, 0 < r →
      (∫ s in Set.Icc 0 r, |extendIciZero g s|) ≤ ‖g‖ * Real.sqrt C := by
    intro r hr
    have hg_Icc : ContinuousOn (extendIciZero g) (Set.Icc 0 r) :=
      hg_cont.mono Set.Icc_subset_Ici_self
    have hstep_m : ∀ m : ℕ,
        (∫ s in Set.Icc 0 r,
          max (-1 : ℝ) (min 1 ((m : ℝ) * extendIciZero g s)) * extendIciZero g s) ≤
        ‖g‖ * Real.sqrt C := by
      intro m
      let w : ℝ → ℝ := fun s ↦ max (-1 : ℝ) (min 1 ((m : ℝ) * extendIciZero g s))
      have hw_cont : ContinuousOn w (Set.Icc 0 r) :=
        continuousOn_const.sup (continuousOn_const.inf (continuousOn_const.mul hg_Icc))
      have hw_le : ∀ s : ℝ, |w s| ≤ 1 := by
        intro s
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      let hn_vec : ℕ → H := weightedRiemannSectionSum H w r
      have hlim_lhs : Tendsto (fun n ↦ ⟪g, hn_vec n⟫_ℝ) atTop
          (𝓝 (∫ s in Set.Icc 0 r, w s * extendIciZero g s)) := by
        simp_rw [hn_vec, inner_weightedRiemannSectionSum w hr.le _ g]
        exact tendsto_riemannSum_Icc hr.le (hw_cont.mul hg_Icc)
      let K : ℝ → ℝ → ℝ := fun t s ↦ w t * w s * rkhsKernelCT H t s
      have hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc 0 r ×ˢ Set.Icc 0 r) := by
        have hw1 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
          hw_cont.comp continuousOn_fst fun _ hp ↦ hp.1
        have hw2 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
          hw_cont.comp continuousOn_snd fun _ hp ↦ hp.2
        have hk_box : ContinuousOn (Function.uncurry (rkhsKernelCT H))
            (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
          hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self)
        exact (hw1.mul hw2).mul hk_box
      have hlim_sq : Tendsto (fun n ↦ ‖hn_vec n‖ ^ 2) atTop
          (𝓝 (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := approx_doubleRiemannSum_Icc hr.le hK_cont hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, ← real_inner_self_eq_norm_sq]
        dsimp only [hn_vec]
        rw [inner_weightedRiemannSectionSum_weightedRiemannSectionSum w hr.le n n]
        exact hN n hn n hn
      have hlim_rhs : Tendsto (fun n ↦ ‖g‖ * ‖hn_vec n‖) atTop
          (𝓝 (‖g‖ * Real.sqrt (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s))) := by
        have hsqrt : Tendsto (fun n ↦ ‖hn_vec n‖) atTop
            (𝓝 (Real.sqrt (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s))) := by
          have h := (Real.continuous_sqrt.tendsto _).comp hlim_sq
          refine h.congr fun n ↦ ?_
          exact Real.sqrt_sq (norm_nonneg _)
        exact tendsto_const_nhds.mul hsqrt
      have hle_lim : (∫ s in Set.Icc 0 r, w s * extendIciZero g s) ≤
          ‖g‖ * Real.sqrt (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s) :=
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
          (Eventually.of_forall fun n ↦ real_inner_le_norm g (hn_vec n))
      refine hle_lim.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg g))
      exact hquad r hr w hw_cont fun s _ ↦ hw_le s
    have h_dct : Tendsto (fun m : ℕ ↦ ∫ s in Set.Icc 0 r,
        max (-1 : ℝ) (min 1 ((m : ℝ) * extendIciZero g s)) * extendIciZero g s)
        atTop (𝓝 (∫ s in Set.Icc 0 r, |extendIciZero g s|)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun s ↦ |extendIciZero g s|) ?_ hg_Icc.abs.integrableOn_Icc ?_ ?_
      · intro m
        exact ((continuousOn_const.sup (continuousOn_const.inf
          (continuousOn_const.mul hg_Icc))).mul hg_Icc).aestronglyMeasurable measurableSet_Icc
      · intro m
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |max (-1 : ℝ) (min 1 ((m : ℝ) * extendIciZero g s))| ≤ 1 :=
          abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · refine Eventually.of_forall fun s ↦ ?_
        rcases lt_trichotomy (extendIciZero g s) 0 with hneg | hzero | hpos
        · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (-extendIciZero g s))
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
          have hm_le : (m : ℝ) * extendIciZero g s ≤ -1 := by
            have h1 : 1 < (M : ℝ) * (-extendIciZero g s) :=
              (div_lt_iff₀ (neg_pos.mpr hneg)).mp hM
            have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            nlinarith
          rw [min_eq_right (hm_le.trans (by norm_num)), max_eq_left hm_le, neg_one_mul,
            abs_of_neg hneg]
        · simp [hzero]
        · obtain ⟨M, hM⟩ := exists_nat_gt (1 / extendIciZero g s)
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
          have hm_ge : 1 ≤ (m : ℝ) * extendIciZero g s := by
            have h1 : 1 < (M : ℝ) * extendIciZero g s := (div_lt_iff₀ hpos).mp hM
            have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            nlinarith
          rw [min_eq_left hm_ge, max_eq_right (by norm_num), one_mul, abs_of_pos hpos]
    exact le_of_tendsto h_dct (Eventually.of_forall hstep_m)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hg_meas : AEStronglyMeasurable (extendIciZero g) μ :=
    hg_cont.aestronglyMeasurable measurableSet_Ici
  let fn : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
    (Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ)).indicator (fun x ↦ ‖extendIciZero g x‖ₑ) s
  have hfn_mono : Monotone fn := by
    intro N₁ N₂ hle s
    have hsub_icc : ((N₁ + 1 : ℕ) : ℝ) ≤ ((N₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hle 1
    dsimp [fn]
    exact Set.indicator_le_indicator_of_subset
      (Set.Icc_subset_Icc_right hsub_icc) (fun _ ↦ zero_le) s
  have hfn_meas : ∀ N, AEMeasurable (fn N) μ :=
    fun N ↦ hg_meas.eNorm.indicator measurableSet_Icc
  have hiSup_eq : ∀ᵐ s ∂μ, (⨆ N : ℕ, fn N s) = ‖extendIciZero g s‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    refine le_antisymm (iSup_le fun N ↦ Set.indicator_le_self _ _ s) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt s
    refine le_iSup_of_le N ?_
    have hmem : s ∈ Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) := ⟨hs, by push_cast; linarith⟩
    dsimp [fn]
    rw [Set.indicator_of_mem hmem]
  have hlint_le : (∫⁻ s, ‖extendIciZero g s‖ₑ ∂μ) ≤ ENNReal.ofReal (‖g‖ * Real.sqrt C) := by
    rw [← lintegral_congr_ae hiSup_eq, lintegral_iSup' hfn_meas (ae_of_all _ fun s N₁ N₂ h ↦
      hfn_mono h s)]
    refine iSup_le fun N ↦ ?_
    have hrestrict : (∫⁻ s, fn N s ∂μ) =
        ∫⁻ s in Set.Icc 0 ((N + 1 : ℕ) : ℝ), ‖extendIciZero g s‖ₑ := by
      dsimp [fn, μ]
      rw [lintegral_indicator measurableSet_Icc,
        Measure.restrict_restrict_of_subset Set.Icc_subset_Ici_self]
    rw [hrestrict]
    have hIcc_int : IntegrableOn (fun s ↦ |extendIciZero g s|)
        (Set.Icc 0 ((N + 1 : ℕ) : ℝ)) :=
      (hg_cont.mono Set.Icc_subset_Ici_self).abs.integrableOn_Icc
    have heq_ofReal : (∫⁻ s in Set.Icc 0 ((N + 1 : ℕ) : ℝ), ‖extendIciZero g s‖ₑ) =
        ENNReal.ofReal (∫ s in Set.Icc 0 ((N + 1 : ℕ) : ℝ), |extendIciZero g s|) := by
      rw [ofReal_integral_eq_lintegral_ofReal hIcc_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      refine lintegral_congr fun s ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
    rw [heq_ofReal]
    exact ENNReal.ofReal_le_ofReal (hIcc_bound ((N + 1 : ℕ) : ℝ) (by positivity))
  have hint : IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ)) :=
    ⟨hg_meas, lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hpos_rhs : 0 ≤ ‖g‖ * Real.sqrt C := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hpos_rhs,
    ofReal_integral_eq_lintegral_ofReal hint.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  refine le_trans ?_ hlint_le
  refine lintegral_mono fun s ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs]

end ContinuityAndRiemannApproximation

end Papers.arxiv_2111_00409
