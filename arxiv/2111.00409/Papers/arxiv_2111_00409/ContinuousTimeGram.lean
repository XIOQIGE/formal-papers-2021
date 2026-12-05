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

public import Papers.arxiv_2111_00409.ContinuousTimePsi
public import Papers.arxiv_2111_00409.SteadyStateRKHS

/-!
# Continuous-Time Step-Input Representers and Gram Matrix Configuration

This module formalizes the verification of the boundedness assumption for continuous-time
piecewise-constant step inputs, the closed-form step-response representer expansion `φ_τ^u` in
terms of `psiKernel` and `shiftedBreakpoint`, the double-integral kernel functionals `ν` and `ν̄`,
the step-interval Gram kernels `κ_{ij}` and `κ̄_i`, the analytical inner-product formulas
`⟪φ₀, φ_τ^u⟫_H` and `⟪φ_{τ₁}^u, φ_{τ₂}^u⟫_H`, and the block characterization of the
continuous-time Gram matrix `Φ` (along with `a₀` and `A`) from Section V-B of Mohammad Khosravi
and Roy S. Smith, *"Kernel-based Impulse Response Identification with Side-Information on
Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.aestronglyMeasurable_stepInputCT_sub`,
  `Papers.arxiv_2111_00409.stepConvCLM`, `Papers.arxiv_2111_00409.stepConvCLM_apply`,
  `Papers.arxiv_2111_00409.stepConvRep`, `Papers.arxiv_2111_00409.inner_stepConvRep`,
  `Papers.arxiv_2111_00409.existsUnique_stepConvRep`, and
  `Papers.arxiv_2111_00409.stepConvRep_apply`: boundedness of the causal step-input convolution
  functional `L_τ^u` and the closed-form representer expansion `φ_τ^u`.
* `Papers.arxiv_2111_00409.nuKernel`, `Papers.arxiv_2111_00409.barNuKernel`,
  `Papers.arxiv_2111_00409.kappaStep`, and `Papers.arxiv_2111_00409.barKappaStep`: general
  double-integral kernel functionals `ν(x, y)` and `ν̄(x)` and their step-breakpoint increments
  `κ_{ij}(τ₁, τ₂)` and `κ̄_i(τ)`.
* `Papers.arxiv_2111_00409.intervalIntegral_intervalIntegral_eq_nuKernel`,
  `Papers.arxiv_2111_00409.integral_Icc_Icc_eq_nuKernel`,
  `Papers.arxiv_2111_00409.intervalIntegral_Ici_eq_barNuKernel`, and
  `Papers.arxiv_2111_00409.integral_Icc_Ici_eq_barNuKernel`: rectangle and strip splitting
  identities for `nuKernel` and `barNuKernel`.
* `Papers.arxiv_2111_00409.inner_dcRepCT_stepConvRep`,
  `Papers.arxiv_2111_00409.inner_stepConvRep_stepConvRep_two`,
  `Papers.arxiv_2111_00409.inner_stepConvRep_stepConvRep`, and
  `Papers.arxiv_2111_00409.gramMatrixPhi_continuousTime_step_blocks`: closed-form inner products
  and four-block Gram matrix decomposition for continuous-time step inputs.

## Source correspondence

* `sec_04_MainOptimization.tex` (`\label{ass:Lu_bounded}`,
  lines 288–314), `sec_05_SettingUpOptimization.tex` (`\label{eqn:psi_def_general}`, lines
  64–78), and
  `sec_99_Appendix.tex` (`\label{sec:appendix_proof_Lu_bounded}`, line 380;
  `\label{sec:appendix_proof_phiu_tau_t_general}`, lines 749–766):
  `aestronglyMeasurable_stepInputCT_sub`, `stepConvCLM`, `stepConvRep`, `inner_stepConvRep`,
  `existsUnique_stepConvRep`, `stepConvRep_apply`.
* `sec_05_SettingUpOptimization.tex` (`\label{eqn:nu_def_general}`, lines 236–278, 308–338) and
  `sec_99_Appendix.tex`
  (`\label{sec:appendix_proof_inner_phi_0i_ij_CT}`, lines 924–1039): `nuKernel`, `barNuKernel`,
  `kappaStep`, `barKappaStep`, `inner_dcRepCT_stepConvRep`, `inner_stepConvRep_stepConvRep`.
* `sec_04_MainOptimization.tex` (`\label{eqn:Phi}`, lines 324–335):
  `gramMatrixPhi_continuousTime_step_blocks`, `firstColA0_continuousTime_step`,
  `subMatrixA_continuousTime_step`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix Interval Topology
open MeasureTheory Filter Set

/-! ### Section 1: Continuous-Time Step-Input Boundedness and Representer Formula -/

section ContinuousTimeStepRep

/-- For any piecewise-constant step input `stepInputCT ξ s` and observation time `τ`, the shifted
reversed function `t ↦ stepInputCT ξ s (τ - t)` is `AEStronglyMeasurable` on `[0, ∞)`. -/
theorem aestronglyMeasurable_stepInputCT_sub {nS : ℕ} (ξ : Fin nS → ℝ)
    (s : Fin (nS + 1) → ℝ) (τ : ℝ) :
    AEStronglyMeasurable (fun t ↦ stepInputCT ξ s (τ - t))
      (volume.restrict (Set.Ici (0 : ℝ))) :=
  ((measurable_stepInputCT ξ s).comp (measurable_const.sub measurable_id)).aestronglyMeasurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
variable (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
  (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
variable (hk : IsIntegrableKernelCT (rkhsKernelCT H))

/-- Continuous linear causal convolution functional `L_τ^u : H →L[ℝ] ℝ` associated with a
continuous-time step input `stepInputCT ξ s` at time `τ` on an integrable continuous RKHS `H`. -/
noncomputable def stepConvCLM {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) :
    H →L[ℝ] ℝ :=
  convOpCTBoundedCLM hcont hk (aestronglyMeasurable_stepInputCT_sub ξ s τ)
    (fun t _ ↦ abs_stepInputCT_le ξ s (τ - t))

/-- Definitional expansion of `stepConvCLM`. -/
theorem stepConvCLM_def {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) :
    stepConvCLM hcont hk ξ s τ =
      convOpCTBoundedCLM hcont hk (aestronglyMeasurable_stepInputCT_sub ξ s τ)
        (fun t _ ↦ abs_stepInputCT_le ξ s (τ - t)) := by rfl

/-- Evaluation of `stepConvCLM` equals the causal continuous-time convolution `convOpCT`. -/
@[simp, grind =]
theorem stepConvCLM_apply {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) (g : H) :
    stepConvCLM hcont hk ξ s τ g = convOpCT (stepInputCT ξ s) τ (extendIciZero g) :=
  convOpCTBoundedCLM_apply hcont hk (aestronglyMeasurable_stepInputCT_sub ξ s τ)
    (fun t _ ↦ abs_stepInputCT_le ξ s (τ - t)) g

/-- Riesz representer `φ_τ^u ∈ H` of the continuous-time step-input convolution functional
`stepConvCLM hcont hk ξ s τ`. -/
noncomputable def stepConvRep {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) : H :=
  inputConvRep (stepConvCLM hcont hk ξ s τ)

/-- Definitional expansion of `stepConvRep`. -/
theorem stepConvRep_def {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) :
    stepConvRep hcont hk ξ s τ = inputConvRep (stepConvCLM hcont hk ξ s τ) := by rfl

/-- Riesz inner-product identity for `stepConvRep`:
`⟪stepConvRep hcont hk ξ s τ, g⟫_H = convOpCT (stepInputCT ξ s) τ (extendIciZero g)`. -/
@[simp, grind =]
theorem inner_stepConvRep {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) (g : H) :
    ⟪stepConvRep hcont hk ξ s τ, g⟫_ℝ = convOpCT (stepInputCT ξ s) τ (extendIciZero g) := by
  rw [stepConvRep_def, inner_inputConvRep, stepConvCLM_apply]

include hcont hk in
/-- Uniqueness and existence of the step-input Riesz representer `φ_τ^u ∈ H`. -/
theorem existsUnique_stepConvRep {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ) (τ : ℝ) :
    ∃! φ : H, ∀ g : H, convOpCT (stepInputCT ξ s) τ (extendIciZero g) = ⟪φ, g⟫_ℝ := by
  refine ⟨stepConvRep hcont hk ξ s τ, fun g ↦ (inner_stepConvRep hcont hk ξ s τ g).symm,
    fun φ hφ ↦ ?_⟩
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [← hφ g, inner_stepConvRep]

/-- Integral representation of `stepConvRep` at any `t ∈ [0, ∞)`. -/
theorem stepConvRep_apply_eq_integral {nS : ℕ} (ξ : Fin nS → ℝ) (s : Fin (nS + 1) → ℝ)
    (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∫ s' in Set.Ici (0 : ℝ), rkhsKernelCT H t.1 s' * stepInputCT ξ s (τ - s') := by
  rw [stepConvRep_def, stepConvCLM_def]
  exact inputConvRep_convOpCTBoundedCLM_apply hcont hk
    (aestronglyMeasurable_stepInputCT_sub ξ s τ)
    (fun s' _ ↦ abs_stepInputCT_le ξ s (τ - s')) t

/-- Closed-form step-response representer expansion:
for monotone breakpoints `s` and any `t ∈ [0, ∞)`,
`φ_τ^u(t) = ∑_{i=0}^{n_s - 1} ξ_{i+1} ψ(t, s̄_{i+1}(τ), s̄_i(τ))`. -/
theorem stepConvRep_apply {nS : ℕ} (ξ : Fin nS → ℝ) {s : Fin (nS + 1) → ℝ}
    (hs_mono : Monotone s) (τ : ℝ) (t : Set.Ici (0 : ℝ)) :
    ⇑(stepConvRep hcont hk ξ s τ) t =
      ∑ i : Fin nS, ξ i *
        psiKernel (rkhsKernelCT H) t.1 (shiftedBreakpoint s i.succ τ)
          (shiftedBreakpoint s i.castSucc τ) := by
  rw [stepConvRep_apply_eq_integral]
  exact integral_kernel_stepInputCT_eq_sum_psiKernel_of_continuousOn
    (rkhsKernelCT H) ξ hs_mono t.1 τ
    (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs' ↦ ⟨t.2, hs'⟩)

end ContinuousTimeStepRep

/-! ### Section 2: General Continuous-Time Gram Functionals `ν`, `ν̄`, `κ`, and `κ̄` -/

section ContinuousTimeGramFunctionals

/-- General continuous-time double-integral Gram functional
`ν(x, y) = ∫_0^x ∫_0^y k(s, t) dt ds`. -/
noncomputable def nuKernel (k : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t

/-- Definitional expansion of `nuKernel`. -/
theorem nuKernel_def (k : ℝ → ℝ → ℝ) :
    nuKernel k = fun x y ↦ ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t := by rfl

/-- Pointwise evaluation of `nuKernel`. -/
@[simp, grind =]
theorem nuKernel_apply (k : ℝ → ℝ → ℝ) (x y : ℝ) :
    nuKernel k x y = ∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, k s t := by rfl

/-- Vanishing of `nuKernel` at left endpoint `0`. -/
theorem nuKernel_zero_left (k : ℝ → ℝ → ℝ) (y : ℝ) :
    nuKernel k 0 y = 0 := by
  simp [nuKernel]

/-- Vanishing of `nuKernel` at right endpoint `0`. -/
theorem nuKernel_zero_right (k : ℝ → ℝ → ℝ) (x : ℝ) :
    nuKernel k x 0 = 0 := by
  simp [nuKernel]

/-- Symmetry of `nuKernel k x y` on `[0, ∞)²` for continuous symmetric kernels. -/
theorem nuKernel_symm {k : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hsym : ∀ s ∈ Set.Ici (0 : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), k s t = k t s)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nuKernel k x y = nuKernel k y x := by
  rw [nuKernel_apply, nuKernel_apply, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hy]
  simp_rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hx]
  have hbox : Set.Ioc (0 : ℝ) x ×ˢ Set.Ioc (0 : ℝ) y ⊆ Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hIcc : Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
  have hint : Integrable (Function.uncurry k)
      ((volume.restrict (Set.Ioc (0 : ℝ) x)).prod (volume.restrict (Set.Ioc (0 : ℝ) y))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hcont.mono hIcc).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hbox
  rw [MeasureTheory.integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  exact hsym s (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self hs)
    t (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self ht)

private lemma intervalIntegrable_param_nu {k : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r c d a b : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdr : d ≤ r)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
    IntervalIntegrable (fun s ↦ ∫ t in c..d, k s t) volume a b := by
  have hk_box : ContinuousOn (Function.uncurry k) (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r) :=
    hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self)
  exact ((continuousOn_param_intervalIntegral hk_box hc hcd hdr).mono
    (Set.Icc_subset_Icc ha hbr)).intervalIntegrable_of_Icc hab

/-- Rectangle splitting identity for `nuKernel`: for any kernel `k` continuous on `[0, ∞)²` and
intervals `0 ≤ a ≤ b`, `0 ≤ c ≤ d`, `∫ s in a..b, ∫ t in c..d, k s t` equals
`nuKernel k b d - nuKernel k a d - nuKernel k b c + nuKernel k a c`. -/
theorem intervalIntegral_intervalIntegral_eq_nuKernel {k : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫ s in a..b, ∫ t in c..d, k s t =
      nuKernel k b d - nuKernel k a d - nuKernel k b c + nuKernel k a c := by
  let r : ℝ := max b d
  have hbr : b ≤ r := le_max_left b d
  have hdr : d ≤ r := le_max_right b d
  have hinner : ∀ s ∈ Set.uIcc a b,
      ∫ t in c..d, k s t = (∫ t in (0 : ℝ)..d, k s t) - ∫ t in (0 : ℝ)..c, k s t := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_mem : s ∈ Set.Ici (0 : ℝ) := ha.trans hs.1
    have hk_s : ContinuousOn (fun t ↦ k s t) (Set.Ici (0 : ℝ)) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hs_mem, ht⟩
    have h0c : IntervalIntegrable (fun t ↦ k s t) volume 0 c :=
      (hk_s.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hc
    have hcd_int : IntervalIntegrable (fun t ↦ k s t) volume c d :=
      (hk_s.mono fun t (ht : t ∈ Set.Icc c d) ↦ hc.trans ht.1).intervalIntegrable_of_Icc hcd
    linarith [intervalIntegral.integral_add_adjacent_intervals h0c hcd_int]
  have hint_d : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..d, k s t) volume a b :=
    intervalIntegrable_param_nu hcont le_rfl (hc.trans hcd) hdr ha hab hbr
  have hint_c : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..c, k s t) volume a b :=
    intervalIntegrable_param_nu hcont le_rfl hc (hcd.trans hdr) ha hab hbr
  have hsplit : ∀ {u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r),
      ∫ s in a..b, ∫ t in (0 : ℝ)..u, k s t = nuKernel k b u - nuKernel k a u := by
    intro u hu hur
    have h0a := intervalIntegrable_param_nu hcont le_rfl hu hur le_rfl ha (hab.trans hbr)
    have hab' := intervalIntegrable_param_nu hcont le_rfl hu hur ha hab hbr
    have hadj := intervalIntegral.integral_add_adjacent_intervals h0a hab'
    simp only [nuKernel_apply]
    linarith
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_sub hint_d hint_c,
    hsplit (hc.trans hcd) hdr, hsplit hc (hcd.trans hdr)]
  ring

/-- `Set.Icc` rectangle integral formula for `nuKernel` when `k` is continuous on `[0, ∞)²` and
`0 ≤ a ≤ b`, `0 ≤ c ≤ d`. -/
theorem integral_Icc_Icc_eq_nuKernel {k : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫ s in Set.Icc a b, ∫ t in Set.Icc c d, k s t =
      nuKernel k b d - nuKernel k a d - nuKernel k b c + nuKernel k a c := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcongr : Set.EqOn (fun s ↦ ∫ t in Set.Icc c d, k s t) (fun s ↦ ∫ t in c..d, k s t)
      (Set.uIcc a b) := fun s _ ↦ by
    dsimp only
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral_intervalIntegral_eq_nuKernel hcont ha hab hc hcd

/-- Product-set rectangle integral formula for `nuKernel` over `Set.Icc a b ×ˢ Set.Icc c d`. -/
theorem integral_prod_Icc_eq_nuKernel {k : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry k) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫ p in Set.Icc a b ×ˢ Set.Icc c d, k p.1 p.2 =
      nuKernel k b d - nuKernel k a d - nuKernel k b c + nuKernel k a c := by
  have hint : IntegrableOn (Function.uncurry k) (Set.Icc a b ×ˢ Set.Icc c d)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont.mono (Set.prod_mono (fun x (hx : x ∈ Set.Icc a b) ↦ ha.trans hx.1)
      (fun y (hy : y ∈ Set.Icc c d) ↦ hc.trans hy.1))).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  have hprod := MeasureTheory.setIntegral_prod (Function.uncurry k) hint
  simp only [Function.uncurry] at hprod
  rw [← Measure.volume_eq_prod] at hprod
  rw [hprod, integral_Icc_Icc_eq_nuKernel hcont ha hab hc hcd]

/-- General continuous-time half-line-strip Gram functional
`ν̄(x) = ∫_0^x ∫_{t ∈ [0, ∞)} k(s, t) dt ds`. -/
noncomputable def barNuKernel (k : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), k s t

/-- Definitional expansion of `barNuKernel`. -/
theorem barNuKernel_def (k : ℝ → ℝ → ℝ) :
    barNuKernel k = fun x ↦ ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), k s t := by rfl

/-- Pointwise evaluation of `barNuKernel`. -/
@[simp, grind =]
theorem barNuKernel_apply (k : ℝ → ℝ → ℝ) (x : ℝ) :
    barNuKernel k x = ∫ s in (0 : ℝ)..x, ∫ t in Set.Ici (0 : ℝ), k s t := by rfl

/-- Vanishing of `barNuKernel` at `0`. -/
theorem barNuKernel_zero (k : ℝ → ℝ → ℝ) :
    barNuKernel k 0 = 0 := by
  simp [barNuKernel]

/-- Interval splitting identity for `barNuKernel` assuming interval integrability of
`s ↦ ∫ t in [0, ∞), k s t` on `[0, b]`. -/
theorem intervalIntegral_Ici_eq_barNuKernel_of_intervalIntegrable {k : ℝ → ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun s ↦ ∫ t in Set.Ici (0 : ℝ), k s t) volume 0 b) :
    ∫ s in a..b, ∫ t in Set.Ici (0 : ℝ), k s t = barNuKernel k b - barNuKernel k a := by
  have h0b : Set.uIcc 0 a ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc_right hab
  have hab_sub : Set.uIcc a b ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc_left ha
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set h0b) (hint.mono_set hab_sub)
  simp only [barNuKernel_apply]
  linarith

/-- Interval splitting identity for `barNuKernel` under `IsIntegrableKernelCT k` and
`0 ≤ a ≤ b`. -/
theorem intervalIntegral_Ici_eq_barNuKernel {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, ∫ t in Set.Ici (0 : ℝ), k s t = barNuKernel k b - barNuKernel k a := by
  have hk_prod : Integrable (Function.uncurry k)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod (volume.restrict (Set.Ici (0 : ℝ)))) := by
    have hk' := (isIntegrableKernelCT_iff k).mp hk
    rw [IntegrableOn, Measure.volume_eq_prod] at hk'
    rwa [Measure.prod_restrict]
  have hrow : IntegrableOn (fun s ↦ ∫ t in Set.Ici (0 : ℝ), k s t) (Set.Ici (0 : ℝ)) :=
    hk_prod.integral_prod_left
  have hint : IntervalIntegrable (fun s ↦ ∫ t in Set.Ici (0 : ℝ), k s t) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)]
    exact hrow.mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
  exact intervalIntegral_Ici_eq_barNuKernel_of_intervalIntegrable ha hab hint

/-- `Set.Icc` strip integral formula for `barNuKernel` under `IsIntegrableKernelCT k` and
`0 ≤ a ≤ b`. -/
theorem integral_Icc_Ici_eq_barNuKernel {k : ℝ → ℝ → ℝ}
    (hk : IsIntegrableKernelCT k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in Set.Icc a b, ∫ t in Set.Ici (0 : ℝ), k s t = barNuKernel k b - barNuKernel k a := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_Ici_eq_barNuKernel hk ha hab

/-- Step-input Gram kernel `κ_{ij}(τ₁, τ₂)`:
`ν(s̄_i(τ₁), s̄_j(τ₂)) - ν(s̄_{i+1}(τ₁), s̄_j(τ₂)) - ν(s̄_i(τ₁), s̄_{j+1}(τ₂))`
`+ ν(s̄_{i+1}(τ₁), s̄_{j+1}(τ₂))`. -/
noncomputable def kappaStep (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ)
    (i j : Fin nS) (τ₁ τ₂ : ℝ) : ℝ :=
  nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
    nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
    nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.succ τ₂) +
    nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.succ τ₂)

/-- Definitional expansion of `kappaStep`. -/
theorem kappaStep_def (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ) :
    kappaStep k s = fun i j τ₁ τ₂ ↦
      nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
        nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
        nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.succ τ₂) +
        nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.succ τ₂) := by rfl

/-- Pointwise evaluation of `kappaStep`. -/
@[simp, grind =]
theorem kappaStep_apply (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ)
    (i j : Fin nS) (τ₁ τ₂ : ℝ) :
    kappaStep k s i j τ₁ τ₂ =
      nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
        nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.castSucc τ₂) -
        nuKernel k (shiftedBreakpoint s i.castSucc τ₁) (shiftedBreakpoint s j.succ τ₂) +
        nuKernel k (shiftedBreakpoint s i.succ τ₁) (shiftedBreakpoint s j.succ τ₂) := by rfl

/-- Step-input steady-state cross-Gram kernel `κ̄_i(τ)`:
`ν̄(s̄_i(τ)) - ν̄(s̄_{i+1}(τ))`. -/
noncomputable def barKappaStep (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ)
    (i : Fin nS) (τ : ℝ) : ℝ :=
  barNuKernel k (shiftedBreakpoint s i.castSucc τ) -
    barNuKernel k (shiftedBreakpoint s i.succ τ)

/-- Definitional expansion of `barKappaStep`. -/
theorem barKappaStep_def (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ) :
    barKappaStep k s = fun i τ ↦
      barNuKernel k (shiftedBreakpoint s i.castSucc τ) -
        barNuKernel k (shiftedBreakpoint s i.succ τ) := by rfl

/-- Pointwise evaluation of `barKappaStep`. -/
@[simp, grind =]
theorem barKappaStep_apply (k : ℝ → ℝ → ℝ) {nS : ℕ} (s : Fin (nS + 1) → ℝ)
    (i : Fin nS) (τ : ℝ) :
    barKappaStep k s i τ =
      barNuKernel k (shiftedBreakpoint s i.castSucc τ) -
        barNuKernel k (shiftedBreakpoint s i.succ τ) := by rfl

end ContinuousTimeGramFunctionals

/-! ### Section 3: Inner Products and Gram Matrix Blocks -/

section ContinuousTimeGramTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
variable (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
  (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
variable (hk : IsIntegrableKernelCT (rkhsKernelCT H))

include hcont in
private lemma continuousOn_extendIciZero_of_continuousOn_rkhsKernelCT (g : H) :
    ContinuousOn (extendIciZero ⇑g) (Set.Ici (0 : ℝ)) := by
  have hg := continuous_apply_of_continuousOn_rkhsKernelCT hcont g
  have htot : Continuous fun x : ℝ ↦ g ⟨max x 0, le_max_right x 0⟩ :=
    hg.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  refine htot.continuousOn.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  simp [extendIciZero_of_nonneg (⇑g) hx0, max_eq_left hx0]

/-- Closed-form steady-state cross-Gram inner product (`\label{thm:inner_phi_0i_ij_CT}`, first
identity): `⟪φ₀, φ_τ^u⟫_H = ∑_{i=0}^{n_s - 1} ξ_{i+1} κ̄_i(τ)`. -/
theorem inner_dcRepCT_stepConvRep {nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : ℝ) :
    ⟪dcRepCT hcont hk, stepConvRep hcont hk ξ s τ⟫_ℝ =
      ∑ i : Fin nS, ξ i * barKappaStep (rkhsKernelCT H) s i τ := by
  rw [real_inner_comm, inner_stepConvRep, convOpCT_def]
  let k0 : ℝ → ℝ → ℝ := fun _ s' ↦ extendIciZero ⇑(dcRepCT hcont hk) s'
  have hk0_cont : ContinuousOn (fun s' ↦ k0 0 s') (Set.Ici (0 : ℝ)) :=
    continuousOn_extendIciZero_of_continuousOn_rkhsKernelCT hcont (dcRepCT hcont hk)
  change ∫ s' in Set.Ici (0 : ℝ), k0 0 s' * stepInputCT ξ s (τ - s') = _
  rw [integral_kernel_stepInputCT_eq_sum_psiKernel_of_continuousOn k0 ξ hs_mono 0 τ hk0_cont]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let a : ℝ := shiftedBreakpoint s i.succ τ
  let b : ℝ := shiftedBreakpoint s i.castSucc τ
  have ha0 : 0 ≤ a := shiftedBreakpoint_nonneg s i.succ τ
  have hab : a ≤ b := shiftedBreakpoint_antitone hs_mono τ (Fin.castSucc_le_succ i)
  have hcongr : Set.EqOn (fun s' ↦ k0 0 s')
      (fun s' ↦ ∫ t' in Set.Ici (0 : ℝ), rkhsKernelCT H s' t') (Set.uIcc a b) := by
    intro s' hs'
    rw [Set.uIcc_of_le hab] at hs'
    have hs'0 : 0 ≤ s' := ha0.trans hs'.1
    dsimp only [k0]
    rw [extendIciZero_of_nonneg _ hs'0, dcRepCT_apply hcont hk ⟨s', hs'0⟩]
  rw [psiKernel_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral_Ici_eq_barNuKernel hk ha0 hab, barKappaStep_apply]

/-- Symmetric form of `inner_dcRepCT_stepConvRep`:
`⟪φ_τ^u, φ₀⟫_H = ∑_{i=0}^{n_s - 1} ξ_{i+1} κ̄_i(τ)`. -/
theorem inner_stepConvRep_dcRepCT {nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : ℝ) :
    ⟪stepConvRep hcont hk ξ s τ, dcRepCT hcont hk⟫_ℝ =
      ∑ i : Fin nS, ξ i * barKappaStep (rkhsKernelCT H) s i τ := by
  rw [real_inner_comm]
  exact inner_dcRepCT_stepConvRep hcont hk ξ hs_mono τ

/-- General inner product between two continuous-time step-input representers with possibly
distinct step inputs `(ξ₁, s₁)` and `(ξ₂, s₂)` at observation times `τ₁` and `τ₂`. -/
theorem inner_stepConvRep_stepConvRep_two {nS₁ nS₂ : ℕ}
    (ξ₁ : Fin nS₁ → ℝ) {s₁ : Fin (nS₁ + 1) → ℝ} (hs₁ : Monotone s₁) (τ₁ : ℝ)
    (ξ₂ : Fin nS₂ → ℝ) {s₂ : Fin (nS₂ + 1) → ℝ} (hs₂ : Monotone s₂) (τ₂ : ℝ) :
    ⟪stepConvRep hcont hk ξ₁ s₁ τ₁, stepConvRep hcont hk ξ₂ s₂ τ₂⟫_ℝ =
      ∑ i : Fin nS₁, ∑ j : Fin nS₂, ξ₁ i * ξ₂ j *
        (nuKernel (rkhsKernelCT H) (shiftedBreakpoint s₁ i.castSucc τ₁)
            (shiftedBreakpoint s₂ j.castSucc τ₂) -
          nuKernel (rkhsKernelCT H) (shiftedBreakpoint s₁ i.succ τ₁)
            (shiftedBreakpoint s₂ j.castSucc τ₂) -
          nuKernel (rkhsKernelCT H) (shiftedBreakpoint s₁ i.castSucc τ₁)
            (shiftedBreakpoint s₂ j.succ τ₂) +
          nuKernel (rkhsKernelCT H) (shiftedBreakpoint s₁ i.succ τ₁)
            (shiftedBreakpoint s₂ j.succ τ₂)) := by
  rw [inner_stepConvRep, convOpCT_def]
  let φ₂ : H := stepConvRep hcont hk ξ₂ s₂ τ₂
  let k2 : ℝ → ℝ → ℝ := fun _ s' ↦ extendIciZero ⇑φ₂ s'
  have hk2_cont : ContinuousOn (fun s' ↦ k2 0 s') (Set.Ici (0 : ℝ)) :=
    continuousOn_extendIciZero_of_continuousOn_rkhsKernelCT hcont φ₂
  change ∫ s' in Set.Ici (0 : ℝ), k2 0 s' * stepInputCT ξ₁ s₁ (τ₁ - s') = _
  rw [integral_kernel_stepInputCT_eq_sum_psiKernel_of_continuousOn k2 ξ₁ hs₁ 0 τ₁ hk2_cont]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let a : ℝ := shiftedBreakpoint s₁ i.succ τ₁
  let b : ℝ := shiftedBreakpoint s₁ i.castSucc τ₁
  have ha0 : 0 ≤ a := shiftedBreakpoint_nonneg s₁ i.succ τ₁
  have hab : a ≤ b := shiftedBreakpoint_antitone hs₁ τ₁ (Fin.castSucc_le_succ i)
  have hcongr : Set.EqOn (fun s' ↦ k2 0 s')
      (fun s' ↦ ∑ j : Fin nS₂, ξ₂ j *
        ∫ t' in (shiftedBreakpoint s₂ j.succ τ₂)..(shiftedBreakpoint s₂ j.castSucc τ₂),
          rkhsKernelCT H s' t')
      (Set.uIcc a b) := by
    intro s' hs'
    rw [Set.uIcc_of_le hab] at hs'
    have hs'0 : 0 ≤ s' := ha0.trans hs'.1
    dsimp only [k2, φ₂]
    rw [extendIciZero_of_nonneg _ hs'0, stepConvRep_apply hcont hk ξ₂ hs₂ τ₂ ⟨s', hs'0⟩]
    simp_rw [psiKernel_apply]
  have hint_j : ∀ j ∈ Finset.univ,
      IntervalIntegrable (fun s' ↦ ξ₂ j *
        ∫ t' in (shiftedBreakpoint s₂ j.succ τ₂)..(shiftedBreakpoint s₂ j.castSucc τ₂),
          rkhsKernelCT H s' t') volume a b := by
    intro j _
    let c : ℝ := shiftedBreakpoint s₂ j.succ τ₂
    let d : ℝ := shiftedBreakpoint s₂ j.castSucc τ₂
    have hc0 : 0 ≤ c := shiftedBreakpoint_nonneg s₂ j.succ τ₂
    have hcd : c ≤ d := shiftedBreakpoint_antitone hs₂ τ₂ (Fin.castSucc_le_succ j)
    exact (intervalIntegrable_param_nu hcont hc0 hcd (le_max_right b d) ha0 hab
      (le_max_left b d)).const_mul (ξ₂ j)
  rw [psiKernel_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum hint_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let c : ℝ := shiftedBreakpoint s₂ j.succ τ₂
  let d : ℝ := shiftedBreakpoint s₂ j.castSucc τ₂
  have hc0 : 0 ≤ c := shiftedBreakpoint_nonneg s₂ j.succ τ₂
  have hcd : c ≤ d := shiftedBreakpoint_antitone hs₂ τ₂ (Fin.castSucc_le_succ j)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_eq_nuKernel hcont ha0 hab hc0 hcd, mul_assoc]

/-- Closed-form Gram inner product between two continuous-time step-input representers
(`\label{thm:inner_phi_0i_ij_CT}`, second identity):
`⟪φ_{τ₁}^u, φ_{τ₂}^u⟫_H = ∑_{i=0}^{n_s - 1} ∑_{j=0}^{n_s - 1} ξ_{i+1} ξ_{j+1} κ_{ij}(τ₁, τ₂)`. -/
theorem inner_stepConvRep_stepConvRep {nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ₁ τ₂ : ℝ) :
    ⟪stepConvRep hcont hk ξ s τ₁, stepConvRep hcont hk ξ s τ₂⟫_ℝ =
      ∑ i : Fin nS, ∑ j : Fin nS, ξ i * ξ j * kappaStep (rkhsKernelCT H) s i j τ₁ τ₂ :=
  inner_stepConvRep_stepConvRep_two hcont hk ξ hs_mono τ₁ ξ hs_mono τ₂

/-- Top-left `(0, 0)` entry of the continuous-time Gram matrix equals `‖φ₀‖²`. -/
theorem gramMatrixPhi_continuousTime_zero_zero {nD : ℕ} (φ : Fin nD → H) :
    gramMatrixPhi (dcRepCT hcont hk) φ 0 0 = ‖dcRepCT hcont hk‖ ^ 2 := by
  simp only [gramMatrixPhi_apply, augBasis_zero, (dcRepCT_norm_sq hcont hk).1]

/-- Bottom-left `(i.succ, 0)` block of the continuous-time Gram matrix for step inputs. -/
theorem gramMatrixPhi_continuousTime_step_succ_zero {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) (i : Fin nD) :
    gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i.succ 0 =
      ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ i) := by
  simp only [gramMatrixPhi_apply, augBasis_succ, augBasis_zero]
  exact inner_stepConvRep_dcRepCT hcont hk ξ hs_mono (τ i)

/-- Top-right `(0, j.succ)` block of the continuous-time Gram matrix for step inputs. -/
theorem gramMatrixPhi_continuousTime_step_zero_succ {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) (j : Fin nD) :
    gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 j.succ =
      ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ j) := by
  simp only [gramMatrixPhi_apply, augBasis_zero, augBasis_succ]
  exact inner_dcRepCT_stepConvRep hcont hk ξ hs_mono (τ j)

/-- Bottom-right `(i.succ, j.succ)` block of the continuous-time Gram matrix for step inputs. -/
theorem gramMatrixPhi_continuousTime_step_succ_succ {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) (i j : Fin nD) :
    gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i.succ j.succ =
      ∑ k : Fin nS, ∑ l : Fin nS,
        ξ k * ξ l * kappaStep (rkhsKernelCT H) s k l (τ i) (τ j) := by
  simp only [gramMatrixPhi_apply, augBasis_succ]
  exact inner_stepConvRep_stepConvRep hcont hk ξ hs_mono (τ i) (τ j)

/-- Complete four-block characterization of the `(n_D + 1) × (n_D + 1)` continuous-time Gram
matrix `Φ = gramMatrixPhi (dcRepCT hcont hk) φ` for `φ i = stepConvRep hcont hk ξ s (τ i)`. -/
theorem gramMatrixPhi_continuousTime_step_blocks {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) :
    gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 0 =
        ‖dcRepCT hcont hk‖ ^ 2 ∧
      gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 0 =
        ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), rkhsKernelCT H p.1 p.2 ∧
      gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 0 =
        ∫ t in Set.Ici (0 : ℝ), ∫ s' in Set.Ici (0 : ℝ), rkhsKernelCT H t s' ∧
      (∀ i : Fin nD,
        gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i.succ 0 =
          ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ i)) ∧
      (∀ j : Fin nD,
        gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 j.succ =
          ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ j)) ∧
      (∀ i j : Fin nD,
        gramMatrixPhi (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i.succ j.succ =
          ∑ k : Fin nS, ∑ l : Fin nS,
            ξ k * ξ l * kappaStep (rkhsKernelCT H) s k l (τ i) (τ j)) :=
  ⟨gramMatrixPhi_continuousTime_zero_zero hcont hk _,
    by rw [gramMatrixPhi_continuousTime_zero_zero, (dcRepCT_norm_sq hcont hk).2.1],
    by rw [gramMatrixPhi_continuousTime_zero_zero, (dcRepCT_norm_sq hcont hk).2.2],
    gramMatrixPhi_continuousTime_step_succ_zero hcont hk ξ hs_mono τ,
    gramMatrixPhi_continuousTime_step_zero_succ hcont hk ξ hs_mono τ,
    gramMatrixPhi_continuousTime_step_succ_succ hcont hk ξ hs_mono τ⟩

/-- Explicit entries of the first column `a₀ = firstColA0 (dcRepCT hcont hk) φ` in the
continuous-time step-input case. -/
theorem firstColA0_continuousTime_step {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) :
    firstColA0 (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) 0 =
        ‖dcRepCT hcont hk‖ ^ 2 ∧
      ∀ j : Fin nD,
        firstColA0 (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) j.succ =
          ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ j) :=
  ⟨by rw [firstColA0_eq_gramMatrixPhi_zero, gramMatrixPhi_continuousTime_zero_zero],
    fun j ↦ by
      rw [firstColA0_eq_gramMatrixPhi_zero]
      exact gramMatrixPhi_continuousTime_step_zero_succ hcont hk ξ hs_mono τ j⟩

/-- Explicit entries of the evaluation submatrix `A = subMatrixA (dcRepCT hcont hk) φ` in the
continuous-time step-input case. -/
theorem subMatrixA_continuousTime_step {nD nS : ℕ} (ξ : Fin nS → ℝ)
    {s : Fin (nS + 1) → ℝ} (hs_mono : Monotone s) (τ : Fin nD → ℝ) :
    (∀ i : Fin nD,
        subMatrixA (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i 0 =
          ∑ k : Fin nS, ξ k * barKappaStep (rkhsKernelCT H) s k (τ i)) ∧
      (∀ i j : Fin nD,
        subMatrixA (dcRepCT hcont hk) (fun q ↦ stepConvRep hcont hk ξ s (τ q)) i j.succ =
          ∑ k : Fin nS, ∑ l : Fin nS,
            ξ k * ξ l * kappaStep (rkhsKernelCT H) s k l (τ i) (τ j)) :=
  ⟨fun i ↦ by
      rw [subMatrixA_eq_gramMatrixPhi_succ]
      exact gramMatrixPhi_continuousTime_step_succ_zero hcont hk ξ hs_mono τ i,
    fun i j ↦ by
      rw [subMatrixA_eq_gramMatrixPhi_succ]
      exact gramMatrixPhi_continuousTime_step_succ_succ hcont hk ξ hs_mono τ i j⟩

end ContinuousTimeGramTheorem

end Papers.arxiv_2111_00409
