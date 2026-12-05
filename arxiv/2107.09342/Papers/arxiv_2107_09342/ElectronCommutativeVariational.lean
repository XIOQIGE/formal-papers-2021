module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_09342.ElectronCommutative

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Electron Commutative Variational Operators, Rescaling Bridge, and `σ₀ = 0`

Variational analysis for the 3+1-dimensional relativistic electron from Section "Commutative space
for electrons" of Joydeep Majhi and Subir Ghosh, "Uncertainty Relations for the Relativistic
Jackiw-Nair Anyon: A First Principles Derivation" (`arXiv:2107.09342v2`,
`EPL_clean.tex:391-437`).

## Main declarations

- `radialNormSq`, `radialEnergyD0`, `radialEnergy`, `radialEnergyDInfty`, `rayleighD0`,
  `rayleighElectron`, `rayleighDInfty`: weighted `L²((0, ∞), q² dq)` quadratic forms and Rayleigh
  quotients for `d = 0`, finite `d`, and `d = ∞`.
- `electronMomentumNormSq`, `electronMomentumRadialDispersion`,
  `electronMomentumRadialDispersion_eq`, `electronMomentumRadialDispersion_rescaling`: exact
  radial dispersion identity from `EPL_clean.tex:393-395` (`Eq. 40`) and `p = m * d * q` scaling
  bridge yielding `(m * d) ^ 2 * Δx² = (1 / 3) * rayleighElectron d w`.
- `electronRadLaplacianOp`, `electronOpD0`, `electronOp`, `electronOpDInfty`: 3D radial
  differential operators `-∂_q² - (2 / q) ∂_q + V_d(q)` (`EPL_clean.tex:412`,
  `EPL_clean.tex:430-434`), ODE rescaling from `EPL_clean.tex:406`,
  integration-by-parts identities `integral_sq_mul_conj_mul_electronRadOp_eq`,
  `rayleighD0_eq_operator_expectation`, `rayleighElectron_eq_operator_expectation`,
  `rayleighDInfty_eq_operator_expectation`, Dirichlet-interval eigenfunction Rayleigh identities
  `rayleighRadOp_eq_of_eigen_on_Icc`, `rayleighD0_eq_of_eigen_on_Icc`,
  `rayleighElectron_eq_of_eigen_on_Icc`, `rayleighDInfty_eq_of_eigen_on_Icc`, and non-vacuity
  witness `exists_dirichlet_eigenfunction_electronOpD0`.
- `rayleighD0_lt_rayleighDInfty`, `rayleighElectron_lt_rayleighDInfty`,
  `rayleighD0_lt_rayleighElectron`, `exists_smooth_radial_rayleighD0_lt`,
  `sInf_rayleighD0_eq_zero`: strict variational separation and proof that `σ₀ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open scoped ContDiff Topology

open Filter MeasureTheory

/-! ### Weighted Radial Quadratic Forms and Rayleigh Quotients -/

/-- Weighted radial `L²` norm squared `∫_0^∞ q² |f(q)|² dq`. -/
def radialNormSq (f : ℝ → ℂ) : ℝ := ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖f q‖ ^ 2

theorem radialNormSq_def :
    radialNormSq = fun f ↦ ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖f q‖ ^ 2 := by rfl

@[simp] theorem radialNormSq_apply (f : ℝ → ℂ) :
    radialNormSq f = ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖f q‖ ^ 2 := by rfl

/-- Radial Dirichlet kinetic energy at `d = 0`: `∫_0^∞ q² |f'(q)|² dq`
(`EPL_clean.tex:430-431`). -/
def radialEnergyD0 (f : ℝ → ℂ) : ℝ := ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖deriv f q‖ ^ 2

theorem radialEnergyD0_def :
    radialEnergyD0 = fun f ↦ ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖deriv f q‖ ^ 2 := by rfl

@[simp] theorem radialEnergyD0_apply (f : ℝ → ℂ) :
    radialEnergyD0 f = ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖deriv f q‖ ^ 2 := by rfl

/-- Radial energy quadratic form for finite `d`: `∫_0^∞ q² (|f'(q)|² + V_d(q) |f(q)|²) dq`. -/
def radialEnergy (d : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + electronPotential d q * ‖f q‖ ^ 2)

theorem radialEnergy_def : radialEnergy = fun d f ↦
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + electronPotential d q * ‖f q‖ ^ 2) := by rfl

@[simp] theorem radialEnergy_apply (d : ℝ) (f : ℝ → ℂ) : radialEnergy d f =
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + electronPotential d q * ‖f q‖ ^ 2) := by rfl

/-- Radial energy quadratic form at `d = ∞`: `∫_0^∞ q² (|f'(q)|² + q⁻² |f(q)|²) dq`
(`EPL_clean.tex:432-434`). -/
def radialEnergyDInfty (f : ℝ → ℂ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + (1 / q ^ 2) * ‖f q‖ ^ 2)

theorem radialEnergyDInfty_def : radialEnergyDInfty = fun f ↦
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + (1 / q ^ 2) * ‖f q‖ ^ 2) := by rfl

@[simp] theorem radialEnergyDInfty_apply (f : ℝ → ℂ) : radialEnergyDInfty f =
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + (1 / q ^ 2) * ‖f q‖ ^ 2) := by rfl

/-- Rayleigh quotient for the `d = 0` radial operator. -/
def rayleighD0 (f : ℝ → ℂ) : ℝ := radialEnergyD0 f / radialNormSq f

theorem rayleighD0_def : rayleighD0 = fun f ↦ radialEnergyD0 f / radialNormSq f := by rfl

@[simp] theorem rayleighD0_apply (f : ℝ → ℂ) :
    rayleighD0 f = radialEnergyD0 f / radialNormSq f := by rfl

/-- Rayleigh quotient for finite `d`. -/
def rayleighElectron (d : ℝ) (f : ℝ → ℂ) : ℝ := radialEnergy d f / radialNormSq f

theorem rayleighElectron_def :
    rayleighElectron = fun d f ↦ radialEnergy d f / radialNormSq f := by rfl

@[simp] theorem rayleighElectron_apply (d : ℝ) (f : ℝ → ℂ) :
    rayleighElectron d f = radialEnergy d f / radialNormSq f := by rfl

/-- Rayleigh quotient for the `d = ∞` radial operator. -/
def rayleighDInfty (f : ℝ → ℂ) : ℝ := radialEnergyDInfty f / radialNormSq f

theorem rayleighDInfty_def :
    rayleighDInfty = fun f ↦ radialEnergyDInfty f / radialNormSq f := by rfl

@[simp] theorem rayleighDInfty_apply (f : ℝ → ℂ) :
    rayleighDInfty f = radialEnergyDInfty f / radialNormSq f := by rfl

private lemma eq_zero_of_not_mem_tsupport {f : ℝ → ℂ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Set.Icc a b) (hq : q ∉ Set.Icc a b) : f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp h)

private lemma deriv_eq_zero_of_not_mem_tsupport {f : ℝ → ℂ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Set.Icc a b) (hq : q ∉ Set.Icc a b) : deriv f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp (tsupport_deriv_subset h))

private lemma mem_tsupport_of_ne {f : ℝ → ℂ} {a b q₀ : ℝ}
    (hsupp : tsupport f ⊆ Set.Icc a b) (hq₀ : f q₀ ≠ 0) : q₀ ∈ Set.Icc a b := by
  by_contra hnot
  exact hq₀ (eq_zero_of_not_mem_tsupport hsupp hnot)

private lemma setIntegral_Ioi_eq_intervalIntegral_of_tsupport {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hg_supp : ∀ q, q ∉ Set.Icc a b → g q = 0) :
    ∫ q in Set.Ioi (0 : ℝ), g q = ∫ q in (a / 2)..(b + 1), g q := by
  have hIoi_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun q hq ↦ lt_of_lt_of_le ha hq.1
  have hfull1 : ∫ q in Set.Ioi (0 : ℝ), g q = ∫ q, g q :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
      hg_supp q fun hmem ↦ hq (hIoi_sub hmem)
  by_cases hab : a ≤ b
  · have hlt : a / 2 < b + 1 := by linarith
    have hIoc_sub : Set.Icc a b ⊆ Set.Ioc (a / 2) (b + 1) := fun q hq ↦
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hfull2 : ∫ q in Set.Ioc (a / 2) (b + 1), g q = ∫ q, g q :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
        hg_supp q fun hmem ↦ hq (hIoc_sub hmem)
    rw [hfull1, ← hfull2, intervalIntegral.integral_of_le hlt.le]
  · have hg0 : g = 0 := by ext q; exact hg_supp q fun hmem ↦ hab (hmem.1.trans hmem.2)
    simp [hg0]

private lemma integrableOn_Ioi_of_tsupport {g : ℝ → ℝ} (a b : ℝ)
    (hg_cont : Continuous g) (hg_supp : ∀ q, q ∉ Set.Icc a b → g q = 0) :
    IntegrableOn g (Set.Ioi (0 : ℝ)) := by
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun q hq ↦ by by_contra hnot; exact hq (hg_supp q hnot)
  exact (hg_cont.integrable_of_hasCompactSupport hcs).integrableOn

private lemma integrableOn_Ioi_comp_mul {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun q : ℝ ↦ g (c * q)) (Set.Ioi (0 : ℝ)) := by
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hg
  have h2 : Integrable (fun q : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (c * q)) :=
    (integrable_comp_mul_left_iff ((Set.Ioi (0 : ℝ)).indicator g) hc.ne').2 h1
  have heq : (fun q : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (c * q)) =
      (Set.Ioi (0 : ℝ)).indicator (fun q : ℝ ↦ g (c * q)) := by
    ext q; by_cases hq : 0 < q <;> simp [Set.indicator, hq, mul_pos_iff_of_pos_left hc]
  rwa [heq, integrable_indicator_iff measurableSet_Ioi] at h2

private lemma pos_integral_Ioi_of_tsupport {g : ℝ → ℝ} {a b q₀ : ℝ}
    (ha : 0 < a) (hg_cont : Continuous g) (hg_nonneg : ∀ q, 0 ≤ g q)
    (hg_supp : ∀ q, q ∉ Set.Icc a b → g q = 0) (hq₀_mem : q₀ ∈ Set.Icc a b) (hq₀_pos : 0 < g q₀) :
    0 < ∫ q in Set.Ioi (0 : ℝ), g q := by
  have hab : a ≤ b := hq₀_mem.1.trans hq₀_mem.2
  rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hg_supp]
  have hq₀_in : q₀ ∈ Set.Icc (a / 2) (b + 1) :=
    ⟨by linarith [hq₀_mem.1], by linarith [hq₀_mem.2]⟩
  exact intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
    (fun x _ ↦ hg_nonneg x) ⟨q₀, hq₀_in, hq₀_pos⟩

private lemma pos_integral_Ioi_norm_sq {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    0 < ∫ q in Set.Ioi (0 : ℝ), ‖f q‖ ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hne
  exact pos_integral_Ioi_of_tsupport ha (by fun_prop) (fun q ↦ sq_nonneg _)
    (fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq])
    (mem_tsupport_of_ne hsupp hq₀) (by positivity)

/-- Weighted radial `L²` norm squared is strictly positive for any nonzero compactly supported
profile in `(0, ∞)`. -/
theorem radialNormSq_pos {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    0 < radialNormSq f := by
  rw [radialNormSq_apply]
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_mem : q₀ ∈ Set.Icc a b := mem_tsupport_of_ne hsupp hq₀
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le ha hq₀_mem.1
  have hf_cont : Continuous f := hf.continuous
  exact pos_integral_Ioi_of_tsupport ha (by fun_prop) (fun q ↦ by positivity)
    (fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]) hq₀_mem (by positivity)

/-- For any `C¹` nonzero radial profile supported in `[a, b] ⊂ (0, ∞)`, the `d = 0` Dirichlet
energy is strictly smaller than the `d = ∞` energy. -/
theorem radialEnergyD0_lt_radialEnergyDInfty {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    radialEnergyD0 f < radialEnergyDInfty f := by
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hint_d0 : IntegrableOn (fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_n0 : IntegrableOn (fun q ↦ ‖f q‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hcongr : radialEnergyDInfty f =
      ∫ q in Set.Ioi (0 : ℝ), (q ^ 2 * ‖deriv f q‖ ^ 2 + ‖f q‖ ^ 2) := by
    rw [radialEnergyDInfty_apply]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
  rw [hcongr, MeasureTheory.integral_add hint_d0 hint_n0, ← radialEnergyD0_apply]
  linarith [pos_integral_Ioi_norm_sq ha hf_cont hsupp hne]

/-- Nonnegativity of the `d = 0` Rayleigh quotient. -/
theorem rayleighD0_nonneg (f : ℝ → ℂ) : 0 ≤ rayleighD0 f := by
  rw [rayleighD0_apply, radialEnergyD0_apply, radialNormSq_apply]
  exact div_nonneg (MeasureTheory.integral_nonneg fun q ↦ by positivity)
    (MeasureTheory.integral_nonneg fun q ↦ by positivity)

/-- Strict variational separation `σ₀ < σ_∞` on any `C¹` nonzero profile supported in
`[a, b] ⊂ (0, ∞)`. -/
theorem rayleighD0_lt_rayleighDInfty {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    rayleighD0 f < rayleighDInfty f := by
  rw [rayleighD0_apply, rayleighDInfty_apply]
  exact div_lt_div_of_pos_right (radialEnergyD0_lt_radialEnergyDInfty ha hf hsupp hne)
    (radialNormSq_pos ha hf hsupp hne)

private noncomputable def scaledElectronPot (d q : ℝ) : ℝ :=
  q ^ 2 * d ^ 2 / (√(1 + d ^ 2 * q ^ 2) * (1 + √(1 + d ^ 2 * q ^ 2))) +
    q ^ 2 * d ^ 2 / (4 * (1 + q ^ 2 * d ^ 2) ^ 2)

private lemma continuous_scaledElectronPot (d : ℝ) : Continuous (scaledElectronPot d) := by
  unfold scaledElectronPot
  refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun q ↦ ?_)
    (Continuous.div (by fun_prop) (by fun_prop) fun q ↦ by positivity)
  have hs : 0 < √(1 + d ^ 2 * q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma scaledElectronPot_eq {d q : ℝ} (hq : q ≠ 0) :
    scaledElectronPot d q = q ^ 2 * electronPotential d q := by
  rw [electronPotential_eq_sum d hq, scaledElectronPot]; ring

/-- For finite `d ≥ 0`, the Rayleigh quotient lies strictly below the `d = ∞` quotient. -/
theorem rayleighElectron_lt_rayleighDInfty {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    rayleighElectron d f < rayleighDInfty f := by
  rw [rayleighElectron_apply, rayleighDInfty_apply]
  refine div_lt_div_of_pos_right ?_ (radialNormSq_pos ha hf hsupp hne)
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv_one
  let gap : ℝ → ℝ := fun q ↦ (1 - scaledElectronPot d q) * ‖f q‖ ^ 2
  have hgap_cont : Continuous gap :=
    (continuous_const.sub (continuous_scaledElectronPot d)).mul (by fun_prop)
  have hgap_supp : ∀ q, q ∉ Set.Icc a b → gap q = 0 := by
    intro q hq; simp [gap, eq_zero_of_not_mem_tsupport hsupp hq]
  have hgap_nonneg : ∀ q : ℝ, 0 ≤ gap q := by
    intro q
    by_cases hq : q = 0
    · simp [gap, scaledElectronPot, hq]
    · dsimp only [gap]
      rw [scaledElectronPot_eq hq]
      have hlt : q ^ 2 * electronPotential d q ≤ 1 := by
        by_cases hqpos : 0 < q
        · have := (electronPotential_lt_inv_sq hd hqpos).le
          calc q ^ 2 * electronPotential d q ≤ q ^ 2 * (1 / q ^ 2) := by gcongr
            _ = 1 := by field_simp
        · have hneg : 0 < -q := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hqpos) hq)
          have hve : electronPotential d (-q) = electronPotential d q := by
            simp only [electronPotential_apply, neg_sq]
          have := (electronPotential_lt_inv_sq hd hneg).le
          calc q ^ 2 * electronPotential d q = (-q) ^ 2 * electronPotential d (-q) := by
                rw [hve, neg_sq]
            _ ≤ (-q) ^ 2 * (1 / (-q) ^ 2) := by gcongr
            _ = 1 := by field_simp
      exact mul_nonneg (sub_nonneg.mpr hlt) (sq_nonneg _)
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_mem : q₀ ∈ Set.Icc a b := mem_tsupport_of_ne hsupp hq₀
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le ha hq₀_mem.1
  have hgap_pos_q0 : 0 < gap q₀ := by
    simp only [gap, scaledElectronPot_eq hq₀_pos.ne']
    have hlt : q₀ ^ 2 * electronPotential d q₀ < 1 := by
      have := electronPotential_lt_inv_sq hd hq₀_pos
      calc q₀ ^ 2 * electronPotential d q₀ < q₀ ^ 2 * (1 / q₀ ^ 2) := by gcongr
        _ = 1 := by field_simp
    exact mul_pos (sub_pos.mpr hlt) (by positivity)
  have hgap_int_pos : 0 < ∫ q in Set.Ioi (0 : ℝ), gap q :=
    pos_integral_Ioi_of_tsupport ha hgap_cont hgap_nonneg hgap_supp hq₀_mem hgap_pos_q0
  have hint_d : IntegrableOn
      (fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2 + scaledElectronPot d q * ‖f q‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b
      ((by fun_prop : Continuous fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2).add
        ((continuous_scaledElectronPot d).mul (by fun_prop)))
      fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq,
        eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_gap : IntegrableOn gap (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b hgap_cont hgap_supp
  have hd_eq : radialEnergy d f =
      ∫ q in Set.Ioi (0 : ℝ), (q ^ 2 * ‖deriv f q‖ ^ 2 + scaledElectronPot d q * ‖f q‖ ^ 2) := by
    rw [radialEnergy_apply]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    rw [scaledElectronPot_eq hq.ne']; ring
  have hinf_eq : radialEnergyDInfty f =
      ∫ q in Set.Ioi (0 : ℝ),
        ((q ^ 2 * ‖deriv f q‖ ^ 2 + scaledElectronPot d q * ‖f q‖ ^ 2) + gap q) := by
    rw [radialEnergyDInfty_apply]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    have hq0 : q ≠ 0 := hq.ne'; simp only [gap]; field_simp; ring
  rw [hinf_eq, MeasureTheory.integral_add hint_d hint_gap, ← hd_eq]
  linarith

/-- For `d > 0`, the `d = 0` Rayleigh quotient is strictly smaller than `rayleighElectron d f`. -/
theorem rayleighD0_lt_rayleighElectron {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    rayleighD0 f < rayleighElectron d f := by
  rw [rayleighD0_apply, rayleighElectron_apply]
  refine div_lt_div_of_pos_right ?_ (radialNormSq_pos ha hf hsupp hne)
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv_one
  let potTerm : ℝ → ℝ := fun q ↦ scaledElectronPot d q * ‖f q‖ ^ 2
  have hpot_cont : Continuous potTerm := (continuous_scaledElectronPot d).mul (by fun_prop)
  have hpot_supp : ∀ q, q ∉ Set.Icc a b → potTerm q = 0 := by
    intro q hq; simp [potTerm, eq_zero_of_not_mem_tsupport hsupp hq]
  have hpot_nonneg : ∀ q : ℝ, 0 ≤ potTerm q := by
    intro q
    have hsc : 0 ≤ scaledElectronPot d q := by
      unfold scaledElectronPot
      have hs : 0 < √(1 + d ^ 2 * q ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    exact mul_nonneg hsc (sq_nonneg _)
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_mem : q₀ ∈ Set.Icc a b := mem_tsupport_of_ne hsupp hq₀
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le ha hq₀_mem.1
  have hpot_pos_q0 : 0 < potTerm q₀ := by
    simp only [potTerm, scaledElectronPot_eq hq₀_pos.ne']
    exact mul_pos (mul_pos (sq_pos_of_pos hq₀_pos) (electronPotential_pos hd hq₀_pos))
      (by positivity)
  have hpot_int_pos : 0 < ∫ q in Set.Ioi (0 : ℝ), potTerm q :=
    pos_integral_Ioi_of_tsupport ha hpot_cont hpot_nonneg hpot_supp hq₀_mem hpot_pos_q0
  have hint_d0 : IntegrableOn (fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_pot : IntegrableOn potTerm (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b hpot_cont hpot_supp
  have hd_eq : radialEnergy d f =
      ∫ q in Set.Ioi (0 : ℝ), (q ^ 2 * ‖deriv f q‖ ^ 2 + potTerm q) := by
    rw [radialEnergy_apply]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    simp only [potTerm, scaledElectronPot_eq hq.ne']; ring
  rw [hd_eq, MeasureTheory.integral_add hint_d0 hint_pot, ← radialEnergyD0_apply]
  linarith

/-- For every `ε > 0`, there exists a smooth (`C^∞`) nonzero radial function `f` compactly
supported in `(0, ∞)` whose `d = 0` Rayleigh quotient is strictly less than `ε` (`σ₀ = 0`). -/
theorem exists_smooth_radial_rayleighD0_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℝ) (f : ℝ → ℂ), 0 < a ∧ a < b ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.Icc a b ∧ (∃ q, f q ≠ 0) ∧ 0 ≤ rayleighD0 f ∧ rayleighD0 f < ε := by
  obtain ⟨φ, hφ_tsupp, _hφ_cs, hφ_smooth, _hφ_range, hφ_val⟩ :=
    exists_contDiff_tsupport_subset (s := Set.Ioo (1 : ℝ) 3) (x := (2 : ℝ)) (n := (⊤ : ℕ∞))
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  let φc : ℝ → ℂ := fun u ↦ (φ u : ℂ)
  have hφc_smooth : ContDiff ℝ ∞ φc := Complex.ofRealCLM.contDiff.comp hφ_smooth
  have hφc_one : ContDiff ℝ 1 φc := hφc_smooth.of_le (by simp)
  have hφc_tsupp : tsupport φc ⊆ Set.Icc (1 : ℝ) 3 := by
    intro u hu
    have hsub : tsupport φc ⊆ tsupport φ := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      rw [Function.mem_support] at hx
      exact subset_closure (by simpa [φc] using hx)
    exact Set.Ioo_subset_Icc_self (hφ_tsupp (hsub hu))
  let I_den : ℝ := radialNormSq φc
  let I_num : ℝ := radialEnergyD0 φc
  have hI_den_pos : 0 < I_den :=
    radialNormSq_pos (by norm_num) hφc_one hφc_tsupp ⟨2, by simp [φc, hφ_val]⟩
  let R : ℝ := √(I_num / (ε * I_den) + 1)
  have hI_num_nonneg : 0 ≤ I_num := by
    rw [show I_num = radialEnergyD0 φc from rfl, radialEnergyD0_apply]
    exact MeasureTheory.integral_nonneg fun q ↦ by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = I_num / (ε * I_den) + 1 := Real.sq_sqrt (by positivity)
  let f : ℝ → ℂ := fun q ↦ φc (q / R)
  have hf_smooth : ContDiff ℝ ∞ f := hφc_smooth.comp (contDiff_id.div_const R)
  have hf_tsupp : tsupport f ⊆ Set.Icc R (3 * R) := by
    refine closure_minimal ?_ isClosed_Icc
    intro q hq
    rw [Function.mem_support] at hq
    have hcc := hφc_tsupp (subset_closure (by simpa [f] using hq))
    exact ⟨by linarith [(le_div_iff₀ hR_pos).mp hcc.1],
      by linarith [(div_le_iff₀ hR_pos).mp hcc.2]⟩
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := R) (b := 3 * R))
      fun q hq ↦ hf_tsupp (subset_closure hq)
  have hf_ne : ∃ q, f q ≠ 0 :=
    ⟨2 * R, by simp [f, φc, mul_div_cancel_right₀ _ hR_pos.ne', hφ_val]⟩
  have hf_deriv : ∀ q : ℝ, deriv f q = ((R⁻¹ : ℝ) : ℂ) * deriv φc (q / R) := by
    intro q
    have hd1 : HasDerivAt φc (deriv φc (q / R)) (q / R) :=
      (hφc_one.differentiable_one (q / R)).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ q := by
      simpa using (hasDerivAt_id q).div_const R
    have hd3 : HasDerivAt f (R⁻¹ • deriv φc (q / R)) q := hd1.scomp q hd2
    rw [hd3.deriv, Complex.real_smul]
  have hnorm_scale : radialNormSq f = R ^ 3 * I_den := by
    rw [radialNormSq_apply]
    have hfn : (fun q : ℝ ↦ q ^ 2 * ‖f q‖ ^ 2) =
        fun q ↦ R ^ 2 * ((R⁻¹ * q) ^ 2 * ‖φc (R⁻¹ * q)‖ ^ 2) := by
      ext q
      have hdiv : q / R = R⁻¹ * q := by ring
      simp only [f, hdiv]
      have hR0 : R ≠ 0 := hR_pos.ne'; field_simp
    rw [hfn, MeasureTheory.integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ 2 * ‖φc u‖ ^ 2) 0 (inv_pos.mpr hR_pos)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [hcomp, ← radialNormSq_apply]; ring
  have henergy_scale : radialEnergyD0 f = R * I_num := by
    rw [radialEnergyD0_apply]
    have hfn : (fun q : ℝ ↦ q ^ 2 * ‖deriv f q‖ ^ 2) =
        fun q ↦ (R⁻¹ * q) ^ 2 * ‖deriv φc (R⁻¹ * q)‖ ^ 2 := by
      ext q
      rw [hf_deriv q, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      have hdiv : q / R = R⁻¹ * q := by ring
      rw [hdiv]
      have hR0 : R ≠ 0 := hR_pos.ne'; field_simp
    rw [hfn]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ 2 * ‖deriv φc u‖ ^ 2) 0 (inv_pos.mpr hR_pos)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [hcomp, ← radialEnergyD0_apply]
  have hrayleigh : rayleighD0 f = (I_num / I_den) / R ^ 2 := by
    rw [rayleighD0_apply, hnorm_scale, henergy_scale]
    have hR0 : R ≠ 0 := hR_pos.ne'; have hIden0 : I_den ≠ 0 := hI_den_pos.ne'; field_simp
  refine ⟨R, 3 * R, f, hR_pos, by linarith, hf_smooth, hf_cs, hf_tsupp, hf_ne,
    rayleighD0_nonneg f, ?_⟩
  rw [hrayleigh, div_lt_iff₀ (sq_pos_of_pos hR_pos), hR_sq]
  have hIden0 : I_den ≠ 0 := hI_den_pos.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  have hid : ε * (I_num / (ε * I_den) + 1) = I_num / I_den + ε := by field_simp
  linarith

/-- The infimum of the `d = 0` radial Rayleigh quotient over smooth compactly supported profiles
in `(0, ∞)` equals `0`, proving `σ₀ = 0` (`3+1`-dimensional electrons live in commutative space). -/
theorem sInf_rayleighD0_eq_zero :
    sInf { r : ℝ | ∃ (a b : ℝ) (f : ℝ → ℂ), 0 < a ∧ a ≤ b ∧ ContDiff ℝ ∞ f ∧
        tsupport f ⊆ Set.Icc a b ∧ (∃ q, f q ≠ 0) ∧ r = rayleighD0 f } = 0 := by
  set S : Set ℝ :=
    { r : ℝ | ∃ (a b : ℝ) (f : ℝ → ℂ), 0 < a ∧ a ≤ b ∧ ContDiff ℝ ∞ f ∧
        tsupport f ⊆ Set.Icc a b ∧ (∃ q, f q ≠ 0) ∧ r = rayleighD0 f }
  have hne : S.Nonempty := by
    obtain ⟨a, b, f, ha, hab, hf, _hcs, hsupp, hne_f, _hnn, _hlt⟩ :=
      exists_smooth_radial_rayleighD0_lt zero_lt_one
    exact ⟨rayleighD0 f, a, b, f, ha, hab.le, hf, hsupp, hne_f, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases hr with ⟨_a, _b, f, _ha, _hab, _hf, _hsupp, _hne, rfl⟩
    exact rayleighD0_nonneg f
  refine le_antisymm ?_ (le_csInf hne fun r hr ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, b, f, ha, hab, hf, _hcs, hsupp, hne_f, _hnn, hlt⟩ :=
      exists_smooth_radial_rayleighD0_lt hε
    exact (csInf_le hbdd ⟨a, b, f, ha, hab.le, hf, hsupp, hne_f, rfl⟩).trans hlt.le |>.trans
      (by linarith)
  · rcases hr with ⟨_a, _b, f, _ha, _hab, _hf, _hsupp, _hne, rfl⟩
    exact rayleighD0_nonneg f

/-! ### Spherical Radial Dispersion and `p = m * d * q` Rescaling Bridge -/

/-- Spherical momentum normalization `N² = 4 π ∫_0^∞ p² |f(p)|² dp` (`EPL_clean.tex:393`). -/
def electronMomentumNormSq (f : ℝ → ℂ) : ℝ :=
  (4 * Real.pi) * ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2

theorem electronMomentumNormSq_def :
    electronMomentumNormSq =
      fun f ↦ (4 * Real.pi) * ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2 := by rfl

@[simp] theorem electronMomentumNormSq_apply (f : ℝ → ℂ) :
    electronMomentumNormSq f =
      (4 * Real.pi) * ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2 := by rfl

/-- Normalized 3D spherical dispersion `Δx²` (`EPL_clean.tex:391-395`) obtained by integrating
the radial-profile angular integrand (with spin parameter `s`) over `(θ, φ) ∈ [0, π] × [0, 2π]`
and `p ∈ (0, ∞)` and dividing by `electronMomentumNormSq f`. -/
def electronMomentumRadialDispersion (m s : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ p in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Real.sin θ * (electronXGradTerm p (deriv f) θ φ + electronXCurvTerm m p f θ φ +
      electronXSpinOrbitTerm m p s f (deriv f) θ φ +
      electronXHelicityTerm m p f (deriv f) f (deriv f) θ φ)) /
    electronMomentumNormSq f

theorem electronMomentumRadialDispersion_def :
    electronMomentumRadialDispersion = fun m s f ↦
      (∫ p in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (electronXGradTerm p (deriv f) θ φ + electronXCurvTerm m p f θ φ +
          electronXSpinOrbitTerm m p s f (deriv f) θ φ +
          electronXHelicityTerm m p f (deriv f) f (deriv f) θ φ)) /
        electronMomentumNormSq f := by rfl

@[simp] theorem electronMomentumRadialDispersion_apply (m s : ℝ) (f : ℝ → ℂ) :
    electronMomentumRadialDispersion m s f =
      (∫ p in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (electronXGradTerm p (deriv f) θ φ + electronXCurvTerm m p f θ φ +
          electronXSpinOrbitTerm m p s f (deriv f) θ φ +
          electronXHelicityTerm m p f (deriv f) f (deriv f) θ φ)) /
        electronMomentumNormSq f := by rfl

/-- Spherical momentum normalization `electronMomentumNormSq f` is strictly positive for any
nonzero `C¹` radial profile compactly supported in `(0, ∞)`. -/
theorem electronMomentumNormSq_pos {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ p, f p ≠ 0) :
    0 < electronMomentumNormSq f := by
  rw [electronMomentumNormSq_apply, ← radialNormSq_apply]
  exact mul_pos (by positivity) (radialNormSq_pos ha hf hsupp hne)

/-- Integrability of `p² |f(p)|²` on `(0, ∞)` for `C¹` profiles compactly supported in `[a, b]`. -/
theorem integrableOn_electronRadialNormSq (a b : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : tsupport f ⊆ Set.Icc a b) :
    IntegrableOn (fun p : ℝ ↦ p ^ 2 * ‖f p‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hf_cont : Continuous f := hf.continuous
  exact integrableOn_Ioi_of_tsupport a b (by fun_prop)
    fun p hp ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hp]

/-- Integrability of `p² |f'(p)|² + electronRadialCoeff m p |f(p)|²` on `(0, ∞)` for `C¹`
profiles compactly supported in `[a, b] ⊂ (0, ∞)`. -/
theorem integrableOn_electronRadialIntegrand (m : ℝ) {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Set.Icc a b) :
    IntegrableOn (fun p : ℝ ↦ p ^ 2 * ‖deriv f p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2)
      (Set.Ioi (0 : ℝ)) := by
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hkin : Continuous fun p : ℝ ↦ p ^ 2 * ‖deriv f p‖ ^ 2 := by fun_prop
  have hpot : Continuous fun p : ℝ ↦ electronRadialCoeff m p * ‖f p‖ ^ 2 := by
    rw [continuous_iff_continuousAt]; intro p
    by_cases hpa : p < a
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [Iio_mem_nhds hpa] with t ht
      simp [eq_zero_of_not_mem_tsupport hsupp fun h ↦ absurd h.1 (not_le.mpr ht)]
    · have hp_pos : 0 < p := lt_of_lt_of_le ha (not_lt.mp hpa)
      have hE_pos : 0 < electronEnergy m p := electronEnergy_pos_of_pos_mom hp_pos
      have hE_cont : ContinuousAt (fun t : ℝ ↦ electronEnergy m t) p := by
        simp only [electronEnergy_def]; fun_prop
      have hcoeff_cont : ContinuousAt (fun t : ℝ ↦ electronRadialCoeff m t) p := by
        simp only [electronRadialCoeff_def]
        exact (continuousAt_const.sub (continuousAt_const.div hE_cont hE_pos.ne')).add
          ((continuousAt_const.mul (continuousAt_id.pow 2)).div
            (continuousAt_const.mul (hE_cont.pow 4)) (by positivity))
      exact hcoeff_cont.mul (by fun_prop)
  exact integrableOn_Ioi_of_tsupport a b (hkin.add hpot) fun p hp ↦ by
    simp [deriv_eq_zero_of_not_mem_tsupport hsupp hp, eq_zero_of_not_mem_tsupport hsupp hp]

/-- Exact 1D radial reduction of `electronMomentumRadialDispersion m s f` (`EPL_clean.tex:393-395`),
exhibiting the `1 / 3` angular normalization ratio `(4 * π / 3) / (4 * π)`. -/
theorem electronMomentumRadialDispersion_eq (m s : ℝ) (f : ℝ → ℂ) :
    electronMomentumRadialDispersion m s f =
      (1 / 3 : ℝ) *
        ((∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 * ‖deriv f p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2) /
          ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2) := by
  rw [electronMomentumRadialDispersion_apply, electronMomentumNormSq_apply]
  have hnum :
      (∫ p in Set.Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ * (electronXGradTerm p (deriv f) θ φ + electronXCurvTerm m p f θ φ +
            electronXSpinOrbitTerm m p s f (deriv f) θ φ +
            electronXHelicityTerm m p f (deriv f) f (deriv f) θ φ)) =
        (4 * Real.pi / 3) *
          ∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 * ‖deriv f p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2 := by
    simp_rw [electronXAngularIntegral_eq, MeasureTheory.integral_const_mul]
  rw [hnum, mul_div_mul_comm, electronAngularNormalizationRatio]

/-- Exact `p = m * d * q` rescaling bridge connecting `electronMomentumRadialDispersion m s f`
(`EPL_clean.tex:393-395`) to `(1 / 3) * rayleighElectron d w` (`EPL_clean.tex:412-417`), with
strict positivity of both `L²` denominators. -/
theorem electronMomentumRadialDispersion_rescaling {m d a b : ℝ} (s : ℝ) (hm : 0 < m)
    (hd : 0 < d) (ha : 0 < a) {w f : ℝ → ℂ} (hw : ContDiff ℝ 1 w)
    (hsupp : tsupport w ⊆ Set.Icc a b) (hne : ∃ q, w q ≠ 0)
    (hf : ∀ p ∈ Set.Ioi (0 : ℝ), f p = w (p / (m * d))) :
    0 < electronMomentumNormSq f ∧ 0 < radialNormSq w ∧
      (m * d) ^ 2 * electronMomentumRadialDispersion m s f =
        (1 / 3 : ℝ) * rayleighElectron d w := by
  set c : ℝ := m * d
  have hc : 0 < c := mul_pos hm hd
  have hw_cont : Continuous w := hw.continuous
  have hdw_cont : Continuous (deriv w) := hw.continuous_deriv_one
  have hw_norm : 0 < radialNormSq w := radialNormSq_pos ha hw hsupp hne
  have hdf : ∀ p ∈ Set.Ioi (0 : ℝ),
      deriv f p = ((c⁻¹ : ℝ) : ℂ) * deriv w (p / c) := fun p hp ↦ by
    have hev : f =ᶠ[𝓝 p] fun s ↦ w (s / c) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hp) fun s hs ↦ hf s hs
    have hd1 : HasDerivAt w (deriv w (p / c)) (p / c) :=
      (hw.differentiable_one (p / c)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ s / c) c⁻¹ p := by
      simpa using (hasDerivAt_id p).div_const c
    rw [((hd1.scomp p hd2).congr_of_eventuallyEq hev).deriv, Complex.real_smul]
  have hden : ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2 = c ^ 3 * radialNormSq w := by
    have hcongr : ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖f p‖ ^ 2 =
        c ^ 2 * ∫ p in Set.Ioi (0 : ℝ), (c⁻¹ * p) ^ 2 * ‖w (c⁻¹ * p)‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
      rw [hf p hp, show p / c = c⁻¹ * p by ring]; have hc0 : c ≠ 0 := hc.ne'; field_simp
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun q : ℝ ↦ q ^ 2 * ‖w q‖ ^ 2) 0 (inv_pos.mpr hc)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [hcongr, hcomp, ← radialNormSq_apply]; ring
  have hf_norm : 0 < electronMomentumNormSq f := by
    rw [electronMomentumNormSq_apply, hden]; positivity
  have hint_kin_w : IntegrableOn (fun q : ℝ ↦ q ^ 2 * ‖deriv w q‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_pot_w : IntegrableOn (fun q : ℝ ↦ scaledElectronPot d q * ‖w q‖ ^ 2)
      (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b ((continuous_scaledElectronPot d).mul (by fun_prop))
      fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hnum :
      (∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖deriv f p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2) =
        c * radialEnergy d w := by
    have hcongr_f :
        (∫ p in Set.Ioi (0 : ℝ), p ^ 2 * ‖deriv f p‖ ^ 2 + electronRadialCoeff m p * ‖f p‖ ^ 2) =
          ∫ p in Set.Ioi (0 : ℝ), ((c⁻¹ * p) ^ 2 * ‖deriv w (c⁻¹ * p)‖ ^ 2 +
            scaledElectronPot d (c⁻¹ * p) * ‖w (c⁻¹ * p)‖ ^ 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
      have hq_pos : 0 < c⁻¹ * p := mul_pos (inv_pos.mpr hc) hp
      have hp_eq : m * d * (c⁻¹ * p) = p := by
        dsimp only [c]; have hm0 : m ≠ 0 := hm.ne'; have hd0 : d ≠ 0 := hd.ne'; field_simp
      have hsc := electronRadialCoeff_div_sq_rescaling hm hd hq_pos
      rw [hp_eq] at hsc
      have hpot_eq : electronRadialCoeff m p = scaledElectronPot d (c⁻¹ * p) := by
        rw [scaledElectronPot_eq hq_pos.ne', ← hsc]
        have hc0 : c ≠ 0 := hc.ne'; have hp0 : p ≠ 0 := hp.ne'
        dsimp only [c] at *; field_simp
      rw [hdf p hp, hf p hp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), show p / c = c⁻¹ * p by ring, hpot_eq]
      have hc0 : c ≠ 0 := hc.ne'; field_simp
    have hcomp_kin := MeasureTheory.integral_comp_mul_left_Ioi
      (fun q : ℝ ↦ q ^ 2 * ‖deriv w q‖ ^ 2) 0 (inv_pos.mpr hc)
    have hcomp_pot := MeasureTheory.integral_comp_mul_left_Ioi
      (fun q : ℝ ↦ scaledElectronPot d q * ‖w q‖ ^ 2) 0 (inv_pos.mpr hc)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp_kin hcomp_pot
    have henergy_w : radialEnergy d w =
        ∫ q in Set.Ioi (0 : ℝ), (q ^ 2 * ‖deriv w q‖ ^ 2 + scaledElectronPot d q * ‖w q‖ ^ 2) := by
      rw [radialEnergy_apply]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
      rw [scaledElectronPot_eq hq.ne']; ring
    rw [hcongr_f, MeasureTheory.integral_add
        (integrableOn_Ioi_comp_mul (inv_pos.mpr hc) hint_kin_w)
        (integrableOn_Ioi_comp_mul (inv_pos.mpr hc) hint_pot_w),
      hcomp_kin, hcomp_pot, ← mul_add, ← MeasureTheory.integral_add hint_kin_w hint_pot_w,
      ← henergy_w]
  refine ⟨hf_norm, hw_norm, ?_⟩
  rw [electronMomentumRadialDispersion_eq, hnum, hden, rayleighElectron_apply]
  rw [show (m * d) ^ 2 * ((1 / 3 : ℝ) * (c * radialEnergy d w / (c ^ 3 * radialNormSq w))) =
      (1 / 3 : ℝ) * ((c ^ 3 * radialEnergy d w) / (c ^ 3 * radialNormSq w)) by
    dsimp only [c]; ring]
  rw [mul_div_mul_left _ _ (pow_ne_zero 3 hc.ne')]

/-- Equivalent `w q = f (m * d * q)` formulation of `electronMomentumRadialDispersion_rescaling`. -/
theorem electronMomentumRadialDispersion_rescaling_of_comp {m d a b : ℝ} (s : ℝ) (hm : 0 < m)
    (hd : 0 < d) (ha : 0 < a) {w f : ℝ → ℂ} (hw : ContDiff ℝ 1 w)
    (hsupp : tsupport w ⊆ Set.Icc a b) (hne : ∃ q, w q ≠ 0)
    (hw_eq : ∀ q ∈ Set.Ioi (0 : ℝ), w q = f (m * d * q)) :
    0 < electronMomentumNormSq f ∧ 0 < radialNormSq w ∧
      (m * d) ^ 2 * electronMomentumRadialDispersion m s f =
        (1 / 3 : ℝ) * rayleighElectron d w := by
  refine electronMomentumRadialDispersion_rescaling s hm hd ha hw hsupp hne fun p hp ↦ ?_
  have hq : p / (m * d) ∈ Set.Ioi (0 : ℝ) := div_pos hp (mul_pos hm hd)
  have h := hw_eq (p / (m * d)) hq
  rw [mul_div_cancel₀ _ (mul_pos hm hd).ne'] at h
  exact h.symm

/-! ### 3D Radial Differential Operators and Integration-by-Parts Bridge -/

/-- 3D radial Laplacian operator `-∂_q² - (2 / q) ∂_q` (`EPL_clean.tex:406, 412, 430-434`). -/
def electronRadLaplacianOp (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  -(deriv (deriv f) q) - (2 / (q : ℂ)) * deriv f q

theorem electronRadLaplacianOp_def : electronRadLaplacianOp = fun (f : ℝ → ℂ) (q : ℝ) ↦
    -(deriv (deriv f) q) - (2 / (q : ℂ)) * deriv f q := by rfl

@[simp] theorem electronRadLaplacianOp_apply (f : ℝ → ℂ) (q : ℝ) :
    electronRadLaplacianOp f q = -(deriv (deriv f) q) - (2 / (q : ℂ)) * deriv f q := by rfl

/-- `d = 0` 3D radial differential operator `-∂_q² - (2 / q) ∂_q` (`EPL_clean.tex:430-431`). -/
def electronOpD0 (f : ℝ → ℂ) (q : ℝ) : ℂ := electronRadLaplacianOp f q

theorem electronOpD0_def :
    electronOpD0 = fun (f : ℝ → ℂ) (q : ℝ) ↦ electronRadLaplacianOp f q := by rfl

@[simp] theorem electronOpD0_apply (f : ℝ → ℂ) (q : ℝ) :
    electronOpD0 f q = electronRadLaplacianOp f q := by rfl

/-- Finite-`d` 3D radial Sturm-Liouville operator `-∂_q² - (2 / q) ∂_q + V_d^{(x,y)}(q)`
(`EPL_clean.tex:412`). -/
def electronOp (d : ℝ) (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  electronRadLaplacianOp f q + (electronPotential d q : ℂ) * f q

theorem electronOp_def : electronOp = fun d (f : ℝ → ℂ) (q : ℝ) ↦
    electronRadLaplacianOp f q + (electronPotential d q : ℂ) * f q := by rfl

@[simp] theorem electronOp_apply (d : ℝ) (f : ℝ → ℂ) (q : ℝ) :
    electronOp d f q = electronRadLaplacianOp f q + (electronPotential d q : ℂ) * f q := by rfl

/-- `d = ∞` 3D radial Sturm-Liouville operator `-∂_q² - (2 / q) ∂_q + q⁻²`
(`EPL_clean.tex:432-434`). -/
def electronOpDInfty (f : ℝ → ℂ) (q : ℝ) : ℂ :=
  electronRadLaplacianOp f q + ((1 / q ^ 2 : ℝ) : ℂ) * f q

theorem electronOpDInfty_def : electronOpDInfty = fun (f : ℝ → ℂ) (q : ℝ) ↦
    electronRadLaplacianOp f q + ((1 / q ^ 2 : ℝ) : ℂ) * f q := by rfl

@[simp] theorem electronOpDInfty_apply (f : ℝ → ℂ) (q : ℝ) :
    electronOpDInfty f q = electronRadLaplacianOp f q + ((1 / q ^ 2 : ℝ) : ℂ) * f q := by rfl

/-- Rescaling of the 3D radial Laplacian under `w(q) = f(m * d * q)`. -/
theorem electronRadLaplacianOp_rescaling {m d q : ℝ} (hm : 0 < m) (hd : 0 < d) (hq : 0 < q)
    {f w : ℝ → ℂ} (hf : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f r)
    (hdf : DifferentiableAt ℝ (deriv f) (m * d * q))
    (hw : ∀ t ∈ Set.Ioi (0 : ℝ), w t = f (m * d * t)) :
    electronRadLaplacianOp w q =
      ((m * d) ^ 2 : ℂ) * electronRadLaplacianOp f (m * d * q) := by
  set c : ℝ := m * d
  have hc : 0 < c := mul_pos hm hd
  have hdw_eq : ∀ t ∈ Set.Ioi (0 : ℝ), deriv w t = (c : ℂ) * deriv f (c * t) := fun t ht ↦ by
    have hev : w =ᶠ[𝓝 t] fun s ↦ f (c * s) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hw s hs
    have hd1 : HasDerivAt f (deriv f (c * t)) (c * t) :=
      (hf (c * t) (mul_pos hc ht)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    rw [((hd1.scomp t hd2).congr_of_eventuallyEq hev).deriv, Complex.real_smul]
  have hdw_ev : deriv w =ᶠ[𝓝 q] fun t ↦ (c : ℂ) * deriv f (c * t) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hq) fun t ht ↦ hdw_eq t ht
  have hd2_base : HasDerivAt (fun t : ℝ ↦ (c : ℂ) * deriv f (c * t))
      ((c : ℂ) * (c • deriv (deriv f) (c * q))) q := by
    have hd1 : HasDerivAt (deriv f) (deriv (deriv f) (c * q)) (c * q) := hdf.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ c * s) c q := by simpa using (hasDerivAt_id q).const_mul c
    exact (hd1.scomp q hd2).const_mul (c : ℂ)
  have hd2_w : deriv (deriv w) q = ((c ^ 2 : ℝ) : ℂ) * deriv (deriv f) (c * q) := by
    rw [(hd2_base.congr_of_eventuallyEq hdw_ev).deriv, Complex.real_smul]; push_cast; ring
  rw [electronRadLaplacianOp_apply, electronRadLaplacianOp_apply, hd2_w, hdw_eq q hq]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  dsimp only [c] at *; push_cast; field_simp

/-- Exact ODE rescaling linking the `p`-space operator of `EPL_clean.tex:406` (with corrected
`- m / E` sign) to `electronOp d w q` (`EPL_clean.tex:412`). -/
theorem electronOp_rescaling {m d q : ℝ} (hm : 0 < m) (hd : 0 < d) (hq : 0 < q)
    {f w : ℝ → ℂ} (hf : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f r)
    (hdf : DifferentiableAt ℝ (deriv f) (m * d * q))
    (hw : ∀ t ∈ Set.Ioi (0 : ℝ), w t = f (m * d * t)) :
    ((m * d) ^ 2 : ℂ) *
        (electronRadLaplacianOp f (m * d * q) +
          ((electronRadialCoeff m (m * d * q) / (m * d * q) ^ 2 : ℝ) : ℂ) * f (m * d * q)) =
      electronOp d w q := by
  have hlap := electronRadLaplacianOp_rescaling hm hd hq hf hdf hw
  have hpot := congrArg (fun x : ℝ ↦ (x : ℂ)) (electronRadialCoeff_div_sq_rescaling hm hd hq)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul] at hpot
  rw [electronOp_apply, hlap, hw q hq, mul_add, ← mul_assoc, ← hpot]

private lemma star_mul_ofReal_mul_re (c : ℝ) (z : ℂ) :
    (star z * ((c : ℂ) * z)).re = c * ‖z‖ ^ 2 := by
  rw [show star z * ((c : ℂ) * z) = (c : ℂ) * (star z * z) by ring, Complex.re_ofReal_mul]
  simp [Complex.sq_norm, Complex.normSq_apply]

private lemma continuous_sq_mul_V_sq_of_tsupport {a b : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hsupp : tsupport f ⊆ Set.Icc a b) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Set.Ioi (0 : ℝ))) :
    Continuous fun q : ℝ ↦ q ^ 2 * (V q * ‖f q‖ ^ 2) := by
  rw [continuous_iff_continuousAt]; intro q
  by_cases hqa : q < a
  · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [Iio_mem_nhds hqa] with t ht
    simp [eq_zero_of_not_mem_tsupport hsupp fun h ↦ absurd h.1 (not_le.mpr ht)]
  · have hqpos : 0 < q := lt_of_lt_of_le ha (not_lt.mp hqa)
    exact (continuousAt_id.pow 2).mul
      ((hV.continuousAt (isOpen_Ioi.mem_nhds hqpos)).mul (by fun_prop))

private lemma continuousOn_electronPotential_Ioi (d : ℝ) :
    ContinuousOn (fun q : ℝ ↦ electronPotential d q) (Set.Ioi (0 : ℝ)) := by
  intro q (hq : 0 < q)
  simp only [electronPotential_def]
  have hsq : ContinuousAt (fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q := by fun_prop
  have hden1 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
  have hdens : √((fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q) ≠ 0 := by
    dsimp only; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden2 : q ^ 2 * √((fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q) ≠ 0 := mul_ne_zero hden1 hdens
  have hden3 : 4 * (1 + q ^ 2 * d ^ 2) ^ 2 ≠ 0 := by positivity
  exact (((continuousAt_const.div (continuousAt_id.pow 2) hden1).sub
    (continuousAt_const.div ((continuousAt_id.pow 2).mul hsq.sqrt) hden2)).add
    (continuousAt_const.div (by fun_prop) hden3)).continuousWithinAt

private lemma hasDerivAt_sq_mul_conj_mul_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {q : ℝ}
    (hq_pos : 0 < q) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * (star (f t) * deriv f t).re)
      (q ^ 2 * ‖deriv f q‖ ^ 2 -
        q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re) q := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hstar_q : HasDerivAt (fun t ↦ star (f t)) (star (deriv f q)) q :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt q
      (hf1.differentiable_one q).hasDerivAt
  have hq2 : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) ((2 * q : ℝ) : ℂ) q :=
    ((hasDerivAt_pow 2 q).congr_deriv (by norm_num)).ofReal_comp
  have hFc : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) * (star (f t) * deriv f t))
      (((2 * q : ℝ) : ℂ) * (star (f q) * deriv f q) +
        ((q ^ 2 : ℝ) : ℂ) * (star (deriv f q) * deriv f q + star (f q) * deriv (deriv f) q)) q :=
    (hq2.mul (hstar_q.mul (hdf.differentiable_one q).hasDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hFre : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (star (f t) * deriv f t).re)
      (Complex.reCLM (((2 * q : ℝ) : ℂ) * (star (f q) * deriv f q) +
        ((q ^ 2 : ℝ) : ℂ) * (star (deriv f q) * deriv f q + star (f q) * deriv (deriv f) q)))
      q := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.re_ofReal_mul] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hFc
  refine hFre.congr_deriv ?_
  have hst : star (deriv f q) * deriv f q = ((‖deriv f q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2q : (2 : ℂ) / (q : ℂ) = ((2 / q : ℝ) : ℂ) := by push_cast; rfl
  have hin : (star (f q) * ((2 / (q : ℂ)) * deriv f q)).re =
      (2 / q) * (star (f q) * deriv f q).re := by
    rw [h2q, ← mul_assoc, mul_comm (star (f q)) ((2 / q : ℝ) : ℂ), mul_assoc, Complex.re_ofReal_mul]
  have hcancel : q ^ 2 * ((2 / q) * (star (f q) * deriv f q).re) =
      2 * q * (star (f q) * deriv f q).re := by
    have hq0 : q ≠ 0 := hq_pos.ne'; field_simp
  have hop_eq : (star (f q) * electronRadLaplacianOp f q).re =
      -(star (f q) * deriv (deriv f) q).re - (2 / q) * (star (f q) * deriv f q).re := by
    simp only [electronRadLaplacianOp_apply, mul_sub, mul_neg, Complex.sub_re, Complex.neg_re, hin]
  have hmul_q : Complex.reCLM (((2 * q : ℝ) : ℂ) * (star (f q) * deriv f q) +
      ((q ^ 2 : ℝ) : ℂ) * (star (deriv f q) * deriv f q + star (f q) * deriv (deriv f) q)) =
      2 * q * (star (f q) * deriv f q).re +
        q ^ 2 * (‖deriv f q‖ ^ 2 + (star (f q) * deriv (deriv f) q).re) := by
    rw [hst]
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hop_eq, hmul_q]; linarith

private lemma continuousOn_inv_sq_Ioi :
    ContinuousOn (fun q : ℝ ↦ 1 / q ^ 2) (Set.Ioi (0 : ℝ)) := fun q (hq : 0 < q) ↦
  (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hq.ne')).continuousWithinAt

/-- Integration by parts for 3D radial Sturm-Liouville operators on `C²` profiles compactly
supported in `(0, ∞)`:
`∫_0^∞ q² Re(f*(q) (L₀ + V(q)) f(q)) dq = ∫_0^∞ q² (|f'(q)|² + V(q) |f(q)|²) dq`. -/
theorem integral_sq_mul_conj_mul_electronRadOp_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Set.Ioi (0 : ℝ))) :
    ∫ q in Set.Ioi (0 : ℝ),
        q ^ 2 * (star (f q) * (electronRadLaplacianOp f q + (V q : ℂ) * f q)).re =
      ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (‖deriv f q‖ ^ 2 + V q * ‖f q‖ ^ 2) := by
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hdf.continuous
  have hdf2_cont : Continuous (deriv (deriv f)) := (hdf.deriv' (n := 0)).continuous
  have hkin_supp : ∀ q, q ∉ Set.Icc a b → q ^ 2 * ‖deriv f q‖ ^ 2 = 0 := fun q hq ↦ by
    simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hop0_supp : ∀ q, q ∉ Set.Icc a b →
      q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re = 0 := fun q hq ↦ by
    simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hop0_cont : Continuous fun q : ℝ ↦
      q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re := by
    rw [continuous_iff_continuousAt]; intro q
    by_cases hqa : q < a
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [Iio_mem_nhds hqa] with t ht
      simp [eq_zero_of_not_mem_tsupport hsupp fun h ↦ absurd h.1 (not_le.mpr ht)]
    · have hqpos : 0 < q := lt_of_lt_of_le ha (not_lt.mp hqa)
      have hdiv_cont : ContinuousAt (fun t : ℝ ↦ (2 / (t : ℂ))) q :=
        continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr hqpos.ne')
      refine (continuousAt_id.pow 2).mul (Complex.continuous_re.continuousAt.comp
        ((continuous_star.continuousAt.comp hf_cont.continuousAt).mul ?_))
      simp only [electronRadLaplacianOp_def]
      exact hdf2_cont.continuousAt.neg.sub (hdiv_cont.mul hdf_cont.continuousAt)
  have hkin_cont : Continuous fun q : ℝ ↦ q ^ 2 * ‖deriv f q‖ ^ 2 := by fun_prop
  have hF_deriv : ∀ q ∈ Set.uIcc (a / 2) (b + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 * (star (f t) * deriv f t).re)
        (q ^ 2 * ‖deriv f q‖ ^ 2 -
          q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re) q := fun q hq ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hq
    exact hasDerivAt_sq_mul_conj_mul_deriv hf (by linarith [hq.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hkin_cont.sub hop0_cont).intervalIntegrable _ _)
  have hfa : f (a / 2) = 0 := eq_zero_of_not_mem_tsupport hsupp fun h ↦ by linarith [h.1]
  have hfb : f (b + 1) = 0 := eq_zero_of_not_mem_tsupport hsupp fun h ↦ by linarith [h.2]
  simp only [hfa, hfb, star_zero, zero_mul, Complex.zero_re, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub (hkin_cont.intervalIntegrable _ _)
      (hop0_cont.intervalIntegrable _ _)] at hftc
  have hibp : ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re =
      ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * ‖deriv f q‖ ^ 2 := by
    rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hop0_supp,
      setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hkin_supp]; linarith
  have hV_cont := continuous_sq_mul_V_sq_of_tsupport ha hf_cont hsupp hV
  have hV_supp : ∀ q, q ∉ Set.Icc a b → q ^ 2 * (V q * ‖f q‖ ^ 2) = 0 := fun q hq ↦ by
    simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_op0 := integrableOn_Ioi_of_tsupport a b hop0_cont hop0_supp
  have hint_kin := integrableOn_Ioi_of_tsupport a b hkin_cont hkin_supp
  have hint_V := integrableOn_Ioi_of_tsupport a b hV_cont hV_supp
  have hcongr_lhs : (fun q : ℝ ↦
      q ^ 2 * (star (f q) * (electronRadLaplacianOp f q + (V q : ℂ) * f q)).re) =
      fun q ↦ q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re +
        q ^ 2 * (V q * ‖f q‖ ^ 2) := by
    ext q; rw [mul_add, Complex.add_re, star_mul_ofReal_mul_re, mul_add]
  have hcongr_rhs : (fun q : ℝ ↦ q ^ 2 * (‖deriv f q‖ ^ 2 + V q * ‖f q‖ ^ 2)) =
      fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2 + q ^ 2 * (V q * ‖f q‖ ^ 2) := by ext q; ring
  rw [hcongr_lhs, hcongr_rhs, MeasureTheory.integral_add hint_op0 hint_V,
    MeasureTheory.integral_add hint_kin hint_V, hibp]

/-- Integration by parts for `electronOpD0`: on `C²` profiles compactly supported in `(0, ∞)`,
`∫_0^∞ q² Re(f*(q) electronOpD0 f q) dq = radialEnergyD0 f`. -/
theorem integral_sq_mul_conj_mul_electronOpD0_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOpD0 f q).re = radialEnergyD0 f := by
  have h := integral_sq_mul_conj_mul_electronRadOp_eq ha hab hf hsupp
    (V := fun _ ↦ 0) continuousOn_const
  simpa only [electronOpD0_apply, Complex.ofReal_zero, zero_mul, add_zero,
    radialEnergyD0_apply] using h

/-- Integration by parts for `electronOp d`: on `C²` profiles compactly supported in `(0, ∞)`,
`∫_0^∞ q² Re(f*(q) electronOp d f q) dq = radialEnergy d f`. -/
theorem integral_sq_mul_conj_mul_electronOp_eq (d : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOp d f q).re = radialEnergy d f := by
  have h := integral_sq_mul_conj_mul_electronRadOp_eq ha hab hf hsupp
    (continuousOn_electronPotential_Ioi d)
  simpa only [electronOp_apply, radialEnergy_apply] using h

/-- Integration by parts for `electronOpDInfty`: on `C²` profiles compactly supported in `(0, ∞)`,
`∫_0^∞ q² Re(f*(q) electronOpDInfty f q) dq = radialEnergyDInfty f`. -/
theorem integral_sq_mul_conj_mul_electronOpDInfty_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOpDInfty f q).re =
      radialEnergyDInfty f := by
  have h := integral_sq_mul_conj_mul_electronRadOp_eq ha hab hf hsupp continuousOn_inv_sq_Ioi
  simpa only [electronOpDInfty_apply, radialEnergyDInfty_apply] using h

/-- Unconditional `C²_c((0, ∞)) \ {0}` operator-expectation identity for `rayleighD0`. -/
theorem rayleighD0_eq_operator_expectation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    0 < radialNormSq f ∧
      rayleighD0 f =
        (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOpD0 f q).re) /
          radialNormSq f := by
  refine ⟨radialNormSq_pos ha (hf.of_le (by norm_num)) hsupp hne, ?_⟩
  rw [rayleighD0_apply, integral_sq_mul_conj_mul_electronOpD0_eq ha hab hf hsupp]

/-- Unconditional `C²_c((0, ∞)) \ {0}` operator-expectation identity for `rayleighElectron d`. -/
theorem rayleighElectron_eq_operator_expectation (d : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    0 < radialNormSq f ∧
      rayleighElectron d f =
        (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOp d f q).re) /
          radialNormSq f := by
  refine ⟨radialNormSq_pos ha (hf.of_le (by norm_num)) hsupp hne, ?_⟩
  rw [rayleighElectron_apply, integral_sq_mul_conj_mul_electronOp_eq d ha hab hf hsupp]

/-- Unconditional `C²_c((0, ∞)) \ {0}` operator-expectation identity for `rayleighDInfty`. -/
theorem rayleighDInfty_eq_operator_expectation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hsupp : tsupport f ⊆ Set.Icc a b) (hne : ∃ q, f q ≠ 0) :
    0 < radialNormSq f ∧
      rayleighDInfty f =
        (∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (star (f q) * electronOpDInfty f q).re) /
          radialNormSq f := by
  refine ⟨radialNormSq_pos ha (hf.of_le (by norm_num)) hsupp hne, ?_⟩
  rw [rayleighDInfty_apply, integral_sq_mul_conj_mul_electronOpDInfty_eq ha hab hf hsupp]

private lemma integral_sq_mul_conj_mul_electronRadOp_Icc_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfa : f a = 0) (hfb : f b = 0)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Set.Ioi (0 : ℝ))) :
    ∫ q in a..b, q ^ 2 * (star (f q) * (electronRadLaplacianOp f q + (V q : ℂ) * f q)).re =
      ∫ q in a..b, q ^ 2 * (‖deriv f q‖ ^ 2 + V q * ‖f q‖ ^ 2) := by
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hdf.continuous
  have hdf2_cont : Continuous (deriv (deriv f)) := (hdf.deriv' (n := 0)).continuous
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := fun q hq ↦ by
    rw [Set.uIcc_of_le hab] at hq; exact lt_of_lt_of_le ha hq.1
  have hop0_cont : ContinuousOn
      (fun q : ℝ ↦ q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re) (Set.uIcc a b) := by
    intro q hq
    have hqpos : 0 < q := hsub hq
    have hdiv_cont : ContinuousAt (fun t : ℝ ↦ (2 / (t : ℂ))) q :=
      continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr hqpos.ne')
    refine ((continuousAt_id.pow 2).mul (Complex.continuous_re.continuousAt.comp
      ((continuous_star.continuousAt.comp hf_cont.continuousAt).mul ?_))).continuousWithinAt
    simp only [electronRadLaplacianOp_def]
    exact hdf2_cont.continuousAt.neg.sub (hdiv_cont.mul hdf_cont.continuousAt)
  have hkin_cont : Continuous fun q : ℝ ↦ q ^ 2 * ‖deriv f q‖ ^ 2 := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q hq ↦ hasDerivAt_sq_mul_conj_mul_deriv hf (hsub hq))
    (hkin_cont.continuousOn.intervalIntegrable.sub hop0_cont.intervalIntegrable)
  simp only [hfa, hfb, star_zero, zero_mul, Complex.zero_re, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_sub hkin_cont.continuousOn.intervalIntegrable
      hop0_cont.intervalIntegrable] at hftc
  have hibp : ∫ q in a..b, q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re =
      ∫ q in a..b, q ^ 2 * ‖deriv f q‖ ^ 2 := by linarith
  have hV_cont : ContinuousOn (fun q : ℝ ↦ q ^ 2 * (V q * ‖f q‖ ^ 2)) (Set.uIcc a b) :=
    (continuous_pow 2).continuousOn.mul ((hV.mono hsub).mul (by fun_prop))
  have hcongr_lhs : (fun q : ℝ ↦
      q ^ 2 * (star (f q) * (electronRadLaplacianOp f q + (V q : ℂ) * f q)).re) =
      fun q ↦ q ^ 2 * (star (f q) * electronRadLaplacianOp f q).re +
        q ^ 2 * (V q * ‖f q‖ ^ 2) := by
    ext q; rw [mul_add, Complex.add_re, star_mul_ofReal_mul_re, mul_add]
  have hcongr_rhs : (fun q : ℝ ↦ q ^ 2 * (‖deriv f q‖ ^ 2 + V q * ‖f q‖ ^ 2)) =
      fun q ↦ q ^ 2 * ‖deriv f q‖ ^ 2 + q ^ 2 * (V q * ‖f q‖ ^ 2) := by ext q; ring
  rw [hcongr_lhs, hcongr_rhs,
    intervalIntegral.integral_add hop0_cont.intervalIntegrable hV_cont.intervalIntegrable,
    intervalIntegral.integral_add hkin_cont.continuousOn.intervalIntegrable
      hV_cont.intervalIntegrable, hibp]

/-- Dirichlet-interval `[a, b]` eigenfunction Rayleigh identity for a 3D radial operator with
potential `V`: if `f ∈ C²` satisfies `f a = f b = 0`, `f ≠ 0` on `(a, b)`, and
`(L₀ + V) f = σ f` on `[a, b]`, then the interval norm is positive and the interval Rayleigh
quotient equals `σ`. -/
theorem rayleighRadOp_eq_of_eigen_on_Icc {a b σ : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfa : f a = 0) (hfb : f b = 0) (hne : ∃ q ∈ Set.Ioo a b, f q ≠ 0)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Set.Ioi (0 : ℝ)))
    (heig : ∀ q ∈ Set.Icc a b, electronRadLaplacianOp f q + (V q : ℂ) * f q = (σ : ℂ) * f q) :
    0 < (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) ∧
      (∫ q in a..b, q ^ 2 * (‖deriv f q‖ ^ 2 + V q * ‖f q‖ ^ 2)) /
          (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) = σ := by
  have hf_cont : Continuous f := hf.continuous
  obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := hne
  have hq₀_pos : 0 < q₀ := lt_trans ha hq₀_mem.1
  have hnorm : 0 < ∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2 :=
    intervalIntegral.integral_pos hab
      (by fun_prop : Continuous fun q : ℝ ↦ q ^ 2 * ‖f q‖ ^ 2).continuousOn
      (fun _ _ ↦ by positivity) ⟨q₀, Set.Ioo_subset_Icc_self hq₀_mem, by positivity⟩
  refine ⟨hnorm, ?_⟩
  rw [← integral_sq_mul_conj_mul_electronRadOp_Icc_eq ha hab.le hf hfa hfb hV]
  have hcongr : ∫ q in a..b,
      q ^ 2 * (star (f q) * (electronRadLaplacianOp f q + (V q : ℂ) * f q)).re =
      σ * ∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hq
    rw [heig q hq, star_mul_ofReal_mul_re]; ring
  rw [hcongr, mul_div_cancel_right₀ _ hnorm.ne']

/-- Dirichlet-interval `[a, b]` eigenfunction Rayleigh identity for `electronOpD0`. -/
theorem rayleighD0_eq_of_eigen_on_Icc {a b σ : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfa : f a = 0) (hfb : f b = 0) (hne : ∃ q ∈ Set.Ioo a b, f q ≠ 0)
    (heig : ∀ q ∈ Set.Icc a b, electronOpD0 f q = (σ : ℂ) * f q) :
    0 < (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) ∧
      (∫ q in a..b, q ^ 2 * ‖deriv f q‖ ^ 2) / (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) = σ := by
  have h := rayleighRadOp_eq_of_eigen_on_Icc ha hab hf hfa hfb hne
    (V := fun _ ↦ 0) continuousOn_const fun q hq ↦ by
      simpa only [electronOpD0_apply, Complex.ofReal_zero, zero_mul, add_zero] using heig q hq
  simpa only [zero_mul, add_zero] using h

/-- Dirichlet-interval `[a, b]` eigenfunction Rayleigh identity for `electronOp d`. -/
theorem rayleighElectron_eq_of_eigen_on_Icc (d : ℝ) {a b σ : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfa : f a = 0) (hfb : f b = 0)
    (hne : ∃ q ∈ Set.Ioo a b, f q ≠ 0)
    (heig : ∀ q ∈ Set.Icc a b, electronOp d f q = (σ : ℂ) * f q) :
    0 < (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) ∧
      (∫ q in a..b, q ^ 2 * (‖deriv f q‖ ^ 2 + electronPotential d q * ‖f q‖ ^ 2)) /
          (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) = σ :=
  rayleighRadOp_eq_of_eigen_on_Icc ha hab hf hfa hfb hne (continuousOn_electronPotential_Ioi d)
    fun q hq ↦ by simpa only [electronOp_apply] using heig q hq

/-- Dirichlet-interval `[a, b]` eigenfunction Rayleigh identity for `electronOpDInfty`. -/
theorem rayleighDInfty_eq_of_eigen_on_Icc {a b σ : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfa : f a = 0) (hfb : f b = 0) (hne : ∃ q ∈ Set.Ioo a b, f q ≠ 0)
    (heig : ∀ q ∈ Set.Icc a b, electronOpDInfty f q = (σ : ℂ) * f q) :
    0 < (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) ∧
      (∫ q in a..b, q ^ 2 * (‖deriv f q‖ ^ 2 + (1 / q ^ 2) * ‖f q‖ ^ 2)) /
          (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) = σ :=
  rayleighRadOp_eq_of_eigen_on_Icc ha hab hf hfa hfb hne continuousOn_inv_sq_Ioi
    fun q hq ↦ by simpa only [electronOpDInfty_apply] using heig q hq

/-- Explicit non-vacuity witness for `rayleighD0_eq_of_eigen_on_Icc`: on `[π, 2π]`, the smoothly
cutoff spherical Bessel mode `sin q / q` is `C²`, vanishes at the endpoints, is nonzero at
`3π / 2`, solves `electronOpD0 f q = (1 : ℂ) * f q` on `[π, 2π]`, and has Dirichlet Rayleigh
quotient `1`. -/
theorem exists_dirichlet_eigenfunction_electronOpD0 :
    ∃ (a b σ : ℝ) (f : ℝ → ℂ),
      0 < a ∧ a < b ∧ ContDiff ℝ 2 f ∧ f a = 0 ∧ f b = 0 ∧
        (∃ q ∈ Set.Ioo a b, f q ≠ 0) ∧
        (∀ q ∈ Set.Icc a b, electronOpD0 f q = (σ : ℂ) * f q) ∧
        0 < (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) ∧
        (∫ q in a..b, q ^ 2 * ‖deriv f q‖ ^ 2) / (∫ q in a..b, q ^ 2 * ‖f q‖ ^ 2) = σ := by
  let χ : ContDiffBump ((3 : ℝ) * Real.pi / 2) :=
    ⟨Real.pi, 5 * Real.pi / 4, Real.pi_pos, by linarith [Real.pi_pos]⟩
  let g : ℝ → ℝ := fun t ↦ Real.sin t / t
  let g' : ℝ → ℝ := fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2
  let f : ℝ → ℂ := fun q ↦ ((χ q * g q : ℝ) : ℂ)
  have hf2 : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]; intro q
    by_cases hq : q < Real.pi / 4
    · have hev : f =ᶠ[𝓝 q] 0 := by
        filter_upwards [Iio_mem_nhds hq] with t (ht : t < Real.pi / 4)
        have hdist : χ.rOut ≤ dist t (3 * Real.pi / 2) := by
          rw [Real.dist_eq, abs_of_neg (by linarith [Real.pi_pos, ht])]
          change 5 * Real.pi / 4 ≤ -(t - 3 * Real.pi / 2); linarith [Real.pi_pos, ht]
        simp [f, χ.zero_of_le_dist hdist]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hq0 : q ≠ 0 := by linarith [Real.pi_pos, not_lt.mp hq]
      have hχ2 : ContDiff ℝ 2 χ := χ.contDiff
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp q
        ((hχ2.contDiffAt.mul (Real.contDiff_sin.contDiffAt.div contDiffAt_id hq0)))
  have hf_ev : ∀ q ∈ Set.Icc Real.pi (2 * Real.pi),
      f =ᶠ[𝓝 q] fun t : ℝ ↦ (g t : ℂ) := fun q hq ↦ by
    have hball : q ∈ Metric.ball (3 * Real.pi / 2) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [Real.pi_pos, hq.2], by linarith [Real.pi_pos, hq.1]⟩
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hball] with t ht
    simp only [f, ht, Pi.one_apply, one_mul]
  have hfa : f Real.pi = 0 := by
    rw [(hf_ev Real.pi ⟨le_rfl, by linarith [Real.pi_pos]⟩).eq_of_nhds]
    simp [g, Real.sin_pi]
  have hfb : f (2 * Real.pi) = 0 := by
    rw [(hf_ev (2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩).eq_of_nhds]
    simp [g, Real.sin_two_pi]
  have hq0_mem : (3 * Real.pi / 2 : ℝ) ∈ Set.Ioo Real.pi (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne : ∃ q ∈ Set.Ioo Real.pi (2 * Real.pi), f q ≠ 0 := by
    refine ⟨3 * Real.pi / 2, hq0_mem, ?_⟩
    rw [(hf_ev (3 * Real.pi / 2) (Set.Ioo_subset_Icc_self hq0_mem)).eq_of_nhds]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    simp [g, hsin]
  have heig : ∀ q ∈ Set.Icc Real.pi (2 * Real.pi), electronOpD0 f q = (1 : ℂ) * f q := by
    intro q hq
    have hq_pos : 0 < q := lt_of_lt_of_le Real.pi_pos hq.1
    have hdg : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun s : ℝ ↦ (g s : ℂ)) (g' t : ℂ) t :=
      fun t ht ↦ (((Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht).congr_deriv
        (by simp only [id_eq]; ring)).ofReal_comp
    have hderiv_ev : deriv f =ᶠ[𝓝 q] fun t : ℝ ↦ (g' t : ℂ) := by
      have hsub := (hf_ev q hq).deriv
      have hpos_ev : ∀ᶠ t in 𝓝 q, (0 : ℝ) < t := isOpen_Ioi.mem_nhds hq_pos
      filter_upwards [hsub, hpos_ev] with t h1 h2
      rw [h1, (hdg t h2.ne').deriv]
    have hd1 : deriv f q = (g' q : ℂ) := hderiv_ev.eq_of_nhds
    have hnum_d : HasDerivAt (fun t : ℝ ↦ t * Real.cos t - Real.sin t)
        (-q * Real.sin q) q := by
      have h := ((hasDerivAt_id q).mul (Real.hasDerivAt_cos q)).sub (Real.hasDerivAt_sin q)
      refine h.congr_deriv ?_
      simp only [id_eq, one_mul]; ring
    have hg'_d : HasDerivAt (fun t : ℝ ↦ (g' t : ℂ))
        ((((-q * Real.sin q) * q ^ 2 - (q * Real.cos q - Real.sin q) * (2 * q)) /
          (q ^ 2) ^ 2 : ℝ) : ℂ) q := by
      have hden_d : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * q) q := by
        simpa using hasDerivAt_pow 2 q
      exact (hnum_d.div hden_d (pow_ne_zero 2 hq_pos.ne')).ofReal_comp
    have hd2 : deriv (deriv f) q =
        ((((-q * Real.sin q) * q ^ 2 - (q * Real.cos q - Real.sin q) * (2 * q)) /
          (q ^ 2) ^ 2 : ℝ) : ℂ) := (hg'_d.congr_of_eventuallyEq hderiv_ev).deriv
    rw [electronOpD0_apply, electronRadLaplacianOp_apply, hd2, hd1, (hf_ev q hq).eq_of_nhds]
    have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    simp only [g, g']
    push_cast; field_simp; ring
  obtain ⟨hnorm, hray⟩ := rayleighD0_eq_of_eigen_on_Icc Real.pi_pos
    (by linarith [Real.pi_pos]) hf2 hfa hfb hne heig
  exact ⟨Real.pi, 2 * Real.pi, 1, f, Real.pi_pos, by linarith [Real.pi_pos], hf2, hfa, hfb, hne,
    heig, hnorm, hray⟩

end Papers.arxiv_2107_09342

end

end
