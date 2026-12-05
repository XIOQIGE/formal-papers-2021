module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Generalized Potential and Extremal Minimizers

This module formalizes the boundary generalized potential functional $G(\tau, x, t)$, its minimum
value $G(x, t) = \inf_{\tau \ge 0} G(\tau, x, t)$, the compact set of boundary minimizers, and the
extremal boundary minimizers $\tau_*(x, t)$ and $\tau^*(x, t)$ for the one-dimensional
initial-boundary value problem of pressureless gas dynamics (`arXiv:2104.10537v1`) under standard
Lean axioms.

## Main declarations

* `bdryPotentialFun`, `bdryPotential`, `bdryArgmin`, `tauMin`, `tauMax`,
  `bdryPotentialFun_eq_affine`, `continuousOn_bdryPotentialFun`, `isCompact_bdryArgmin`,
  `tauMin_mem_bdryArgmin`, `tauMax_mem_bdryArgmin`, `bdryPotential_eq_zero_of_large_x`: boundary
  potential functional, minimum, compact minimizer set, attainment, and large-$x$ vanishing.
* `tauMax_le_tauMin_of_time_lt`, `tauMax_le_tauMin_of_space_lt`, `lowerSemicontinuousOn_tauMin`,
  `upperSemicontinuousOn_tauMax`, `bdryPotential_eq_zero_on_Icc_of_eq`,
  `bdryPotentialFun_lt_along_segment`, `bdryArgmin_eq_singleton_along_segment`: monotonicity,
  antitonicity, semicontinuity, constancy rigidity, and characteristic-segment uniqueness.
* `lipschitzOnWith_bdryPotential`, `locallyLipschitzOn_bdryPotential`,
  `continuousOn_bdryPotential`, `countable_tauMin_lt_tauMax`,
  `tendsto_bdryPotential_nhdsGT_zero_time`: Lipschitz regularity, one-sided spatial limits, shock
  countability, and small-time continuity.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Equations `\eqref{e2.2}` and `\eqref{e2.5}`: `bdryPotentialFun`, `bdryPotential`, `bdryArgmin`,
    `tauMin`, `tauMax`.
  - Lemma `` (items 1, 3, 5): `tauMax_le_tauMin_of_time_lt`, `monotone_tauMin_time`,
    `monotone_tauMax_time`, `tauMax_le_tauMin_of_space_lt`, `antitoneOn_tauMin_space`,
    `antitoneOn_tauMax_space`, `tauMin_zero_space`, `tauMax_zero_space`,
    `lowerSemicontinuousOn_tauMin`, `upperSemicontinuousOn_tauMax`.
  - Remark ``: `bdryPotential_eq_zero_on_Icc_of_eq`,
    `tauMin_tauMax_eq_zero_on_Ioc_of_eq`, `tauMin_left_eq_zero_of_eq`.
  - Lemma ``: `bdryPotentialFun_lt_along_segment`,
    `bdryArgmin_eq_singleton_along_segment`, `tauMin_eq_along_segment`, `tauMax_eq_along_segment`.
  - Lemma `` (boundary part): `monotoneOn_bdryPotential_space`,
    `lipschitzOnWith_bdryPotential`, `locallyLipschitzOn_bdryPotential`,
    `continuousOn_bdryPotential`.
  - Remark `` (item a): `tendsto_tauMin_nhdsGT`, `tendsto_tauMax_nhdsGT`,
    `continuousWithinAt_tauMin_Ici`, `tendsto_tauMin_nhdsLT`, `tendsto_tauMax_nhdsLT`,
    `continuousWithinAt_tauMax_Iic`, `countable_tauMin_lt_tauMax`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### Boundedness, integrability, and positivity helpers for boundary data -/

section Helpers

/-- Boundedness of $u_b$ on $[0, \infty)$ yields a strictly positive norm bound on $[0, \infty)$. -/
theorem exists_pos_norm_ub_le {u_b : ℝ → ℝ}
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) :
    ∃ M > 0, ∀ t ≥ 0, ‖u_b t‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hub_bdd
  exact ⟨max 1 C, by positivity, fun t ht ↦ (hC (u_b t) ⟨t, ht, rfl⟩).trans (le_max_right 1 C)⟩

/-- Boundedness of $u_b$ on $[0, \infty)$ yields a strictly positive upper bound on $[0, \infty)$.
-/
theorem exists_pos_ub_le {u_b : ℝ → ℝ}
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) :
    ∃ M > 0, ∀ t ≥ 0, u_b t ≤ M := by
  obtain ⟨M, hM, hle⟩ := exists_pos_norm_ub_le hub_bdd
  exact ⟨M, hM, fun t ht ↦ (Real.le_norm_self _).trans (hle t ht)⟩

/-- Local boundedness of $\rho_b$ yields a strictly positive norm bound on $[0, R]$ for $R \ge 0$.
-/
theorem exists_pos_norm_rhob_le {ρ_b : ℝ → ℝ}
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K > 0, ∀ t ∈ Set.Icc 0 R, ‖ρ_b t‖ ≤ K := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hρb_bdd R hR)
  exact ⟨max 1 C, by positivity,
    fun t ht ↦ (hC (ρ_b t) ⟨t, ht, rfl⟩).trans (le_max_right 1 C)⟩

/-- Local boundedness of $\rho_b$ yields a strictly positive upper bound on $[0, R]$ for $R \ge 0$.
-/
theorem exists_pos_rhob_le {ρ_b : ℝ → ℝ}
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K > 0, ∀ t ∈ Set.Icc 0 R, ρ_b t ≤ K := by
  obtain ⟨K, hK, hle⟩ := exists_pos_norm_rhob_le hρb_bdd hR
  exact ⟨K, hK, fun t ht ↦ (Real.le_norm_self _).trans (hle t ht)⟩

private lemma intervalIntegrable_of_measurable_norm_le {f : ℝ → ℝ} (hf : Measurable f)
    {a b C : ℝ} (hC : ∀ η ∈ Set.uIcc a b, ‖f η‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with η hη
  exact hC η (Set.uIoc_subset_uIcc hη)

private lemma intervalIntegral_pos_of_pos_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hint : IntervalIntegrable f volume a b) (hpos : ∀ η ∈ Set.Ioo a b, 0 < f η) :
    0 < ∫ η in a..b, f η := by
  rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint_Ioo : IntegrableOn f (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint_Ioo]
  · have hsub : Set.Ioo a b ⊆ Function.support f ∩ Set.Ioo a b :=
      fun η hη ↦ ⟨(hpos η hη).ne', hη⟩
    have hvol : 0 < volume (Set.Ioo a b) := by simp [hab]
    exact hvol.trans_le (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with η hη using (hpos η hη).le

private lemma continuousOn_primitive_Ici {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ R ≥ 0, ∃ C ≥ 0, ∀ η ∈ Set.Icc 0 R, ‖f η‖ ≤ C) :
    ContinuousOn (fun τ ↦ ∫ η in (0 : ℝ)..τ, f η) (Set.Ici 0) := by
  have hint : ∀ τ₁ τ₂, 0 ≤ τ₁ → 0 ≤ τ₂ → IntervalIntegrable f volume τ₁ τ₂ := fun τ₁ τ₂ h₁ h₂ ↦ by
    obtain ⟨C, _, hC⟩ := hbdd (max τ₁ τ₂) (le_max_of_le_left h₁)
    exact intervalIntegrable_of_measurable_norm_le hf fun η hη ↦
      hC η ⟨(le_min h₁ h₂).trans hη.1, hη.2⟩
  intro τ₀ hτ₀
  have hτ₀' : 0 ≤ τ₀ := hτ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := hbdd (τ₀ + 1) (by linarith)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun τ hτ hdist ↦ ?_⟩
  have hτ' : 0 ≤ τ := hτ
  have hτ_le : τ ≤ τ₀ + 1 := by
    have h1 : |τ - τ₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hsub := intervalIntegral.integral_interval_sub_left (hint 0 τ le_rfl hτ')
    (hint 0 τ₀ le_rfl hτ₀')
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
  have hle : ‖∫ η in τ₀..τ, f η‖ ≤ C * |τ - τ₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun η hη ↦ hC η
      (Set.uIoc_subset_uIcc.trans
        (Set.Icc_subset_Icc (le_min hτ₀' hτ') (max_le (by linarith) hτ_le)) hη)
  have hlt : |τ - τ₀| < ε / (C + 1) :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
  calc
    ‖∫ η in τ₀..τ, f η‖ ≤ (C + 1) * |τ - τ₀| := by nlinarith [abs_nonneg (τ - τ₀)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

end Helpers

section Integrability

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρb_meas hub_meas hρb_bdd hub_bdd

/-- The boundary mass flux $\rho_b u_b$ is interval-integrable between any two nonnegative times. -/
theorem intervalIntegrable_rhob_mul_ub {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    IntervalIntegrable (fun η ↦ ρ_b η * u_b η) volume τ₁ τ₂ := by
  obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd (show 0 ≤ max τ₁ τ₂ from
    le_max_of_le_left hτ₁)
  obtain ⟨M, _, hu⟩ := exists_pos_norm_ub_le hub_bdd
  refine intervalIntegrable_of_measurable_norm_le (f := fun η ↦ ρ_b η * u_b η)
    (by fun_prop) (C := K * M) fun η hη ↦ ?_
  have hη0 : 0 ≤ η := (le_min hτ₁ hτ₂).trans hη.1
  rw [norm_mul]
  exact mul_le_mul (hρ η ⟨hη0, hη.2⟩) (hu η hη0) (norm_nonneg _) hK.le

/-- The boundary mass flux $\rho_b u_b$ is interval-integrable on $[0, \tau]$ for $\tau \ge 0$. -/
theorem intervalIntegrable_zero_rhob_mul_ub {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun η ↦ ρ_b η * u_b η) volume 0 τ :=
  intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hτ

/-- The boundary momentum flux $\rho_b u_b^2$ is interval-integrable between any two nonnegative
times. -/
theorem intervalIntegrable_rhob_mul_ub_sq {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    IntervalIntegrable (fun η ↦ ρ_b η * u_b η ^ 2) volume τ₁ τ₂ := by
  obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd (show 0 ≤ max τ₁ τ₂ from
    le_max_of_le_left hτ₁)
  obtain ⟨M, _, hu⟩ := exists_pos_norm_ub_le hub_bdd
  refine intervalIntegrable_of_measurable_norm_le (f := fun η ↦ ρ_b η * u_b η ^ 2)
    (by fun_prop) (C := K * M ^ 2) fun η hη ↦ ?_
  have hη0 : 0 ≤ η := (le_min hτ₁ hτ₂).trans hη.1
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hρ η ⟨hη0, hη.2⟩) (pow_le_pow_left₀ (norm_nonneg _) (hu η hη0) 2)
    (by positivity) hK.le

/-- The boundary momentum flux $\rho_b u_b^2$ is interval-integrable on $[0, \tau]$ for
$\tau \ge 0$. -/
theorem intervalIntegrable_zero_rhob_mul_ub_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun η ↦ ρ_b η * u_b η ^ 2) volume 0 τ :=
  intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hτ

/-- The time-weighted momentum flux $\eta \mapsto \eta \rho_b(\eta) u_b(\eta)^2$ is
interval-integrable between any two nonnegative times. -/
theorem intervalIntegrable_id_mul_rhob_mul_ub_sq {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    IntervalIntegrable (fun η ↦ η * ρ_b η * u_b η ^ 2) volume τ₁ τ₂ := by
  let R := max τ₁ τ₂
  have hR : 0 ≤ R := le_max_of_le_left hτ₁
  obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd hR
  obtain ⟨M, _, hu⟩ := exists_pos_norm_ub_le hub_bdd
  refine intervalIntegrable_of_measurable_norm_le (f := fun η ↦ η * ρ_b η * u_b η ^ 2)
    (by fun_prop) (C := R * K * M ^ 2) fun η hη ↦ ?_
  have hη0 : 0 ≤ η := (le_min hτ₁ hτ₂).trans hη.1
  have hηR : ‖η‖ ≤ R := by rw [Real.norm_of_nonneg hη0]; exact hη.2
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul (mul_le_mul hηR (hρ η ⟨hη0, hη.2⟩) (norm_nonneg _) hR)
    (pow_le_pow_left₀ (norm_nonneg _) (hu η hη0) 2) (by positivity) (mul_nonneg hR hK.le)

/-- The time-weighted momentum flux $\eta \mapsto \eta \rho_b(\eta) u_b(\eta)^2$ is
interval-integrable on $[0, \tau]$ for $\tau \ge 0$. -/
theorem intervalIntegrable_zero_id_mul_rhob_mul_ub_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun η ↦ η * ρ_b η * u_b η ^ 2) volume 0 τ :=
  intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hτ

/-- The integrand $\eta \mapsto (x - u_b(\eta)(t - \eta)) \rho_b(\eta) u_b(\eta)$ of the boundary
potential is interval-integrable between any two nonnegative times. -/
theorem intervalIntegrable_bdryPotentialIntegrand (x t : ℝ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    IntervalIntegrable (fun η ↦ (x - u_b η * (t - η)) * ρ_b η * u_b η) volume τ₁ τ₂ := by
  have h1 := (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂).const_mul x
  have h2 :=
    (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂).const_mul t
  have h3 := intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂
  exact ((h1.sub h2).add h3).congr fun η _ ↦ by ring

/-- The integrand $\eta \mapsto (x - u_b(\eta)(t - \eta)) \rho_b(\eta) u_b(\eta)$ of the boundary
potential is interval-integrable on $[0, \tau]$ for $\tau \ge 0$. -/
theorem intervalIntegrable_zero_bdryPotentialIntegrand (x t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun η ↦ (x - u_b η * (t - η)) * ρ_b η * u_b η) volume 0 τ :=
  intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t le_rfl hτ

end Integrability

section Positivity

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Strict positivity of the boundary mass-flux integral on $[\tau_1, \tau_2]$ for
$0 \le \tau_1 < \tau_2$. -/
theorem integral_rhob_mul_ub_pos {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) :
    0 < ∫ η in τ₁..τ₂, ρ_b η * u_b η :=
  intervalIntegral_pos_of_pos_Ioo hτ
    (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ (hτ₁.trans hτ.le))
    fun η hη ↦ mul_pos (hρb_pos η (hτ₁.trans hη.1.le)) (hub_pos η (hτ₁.trans hη.1.le))

/-- Strict positivity of the boundary momentum-flux integral on $[\tau_1, \tau_2]$ for
$0 \le \tau_1 < \tau_2$. -/
theorem integral_rhob_mul_ub_sq_pos {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) :
    0 < ∫ η in τ₁..τ₂, ρ_b η * u_b η ^ 2 :=
  intervalIntegral_pos_of_pos_Ioo hτ
    (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ (hτ₁.trans hτ.le))
    fun η hη ↦ mul_pos (hρb_pos η (hτ₁.trans hη.1.le)) (pow_pos (hub_pos η (hτ₁.trans hη.1.le)) 2)

/-- Nonnegativity of the boundary mass-flux integral on $[\tau_1, \tau_2]$ for
$0 \le \tau_1 \le \tau_2$. -/
theorem integral_rhob_mul_ub_nonneg {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    0 ≤ ∫ η in τ₁..τ₂, ρ_b η * u_b η := by
  rcases hτ.eq_or_lt with rfl | hlt
  · simp
  · exact (integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₁ hlt).le

/-- Nonnegativity of the boundary momentum-flux integral on $[\tau_1, \tau_2]$ for
$0 \le \tau_1 \le \tau_2$. -/
theorem integral_rhob_mul_ub_sq_nonneg {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    0 ≤ ∫ η in τ₁..τ₂, ρ_b η * u_b η ^ 2 := by
  rcases hτ.eq_or_lt with rfl | hlt
  · simp
  · exact (integral_rhob_mul_ub_sq_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₁ hlt).le

end Positivity

/-! ### 1. Boundary potential functional -/

/-- The boundary generalized potential functional
$G(\tau, x, t) = \int_0^\tau (x - u_b(\eta)(t - \eta)) \rho_b(\eta) u_b(\eta)\, d\eta$. -/
noncomputable def bdryPotentialFun (ρ_b u_b : ℝ → ℝ) (τ x t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η

theorem bdryPotentialFun_def (ρ_b u_b : ℝ → ℝ) :
    bdryPotentialFun ρ_b u_b =
      fun τ x t ↦ ∫ η in (0 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η :=
  rfl

@[simp, grind =]
theorem bdryPotentialFun_apply (ρ_b u_b : ℝ → ℝ) (τ x t : ℝ) :
    bdryPotentialFun ρ_b u_b τ x t =
      ∫ η in (0 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η :=
  rfl

/-- At $\tau = 0$, the boundary potential functional vanishes identically. -/
theorem bdryPotentialFun_zero (ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    bdryPotentialFun ρ_b u_b 0 x t = 0 := by
  simp

section BdryPotentialFunAPI

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρb_meas hub_meas hρb_bdd hub_bdd

/-- Three-term affine decomposition of $G(\tau, x, t)$ in $(x, t)$ for $\tau \ge 0$. -/
theorem bdryPotentialFun_eq_affine {τ : ℝ} (hτ : 0 ≤ τ) (x t : ℝ) :
    bdryPotentialFun ρ_b u_b τ x t =
      x * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) -
        t * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..τ, η * ρ_b η * u_b η ^ 2 := by
  have h1 := intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have h2 := intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have h3 := intervalIntegrable_zero_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have hcongr :
      (∫ η in (0 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in (0 : ℝ)..τ,
          ((x * (ρ_b η * u_b η) - t * (ρ_b η * u_b η ^ 2)) + η * ρ_b η * u_b η ^ 2) :=
    intervalIntegral.integral_congr fun η _ ↦ by ring
  rw [bdryPotentialFun_apply, hcongr,
    intervalIntegral.integral_add ((h1.const_mul x).sub (h2.const_mul t)) h3,
    intervalIntegral.integral_sub (h1.const_mul x) (h2.const_mul t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Joint continuity of $(\tau, x, t) \mapsto G(\tau, x, t)$ on
$\{(\tau, x, t) \mid \tau \ge 0\}$. -/
theorem continuousOn_bdryPotentialFun :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ bdryPotentialFun ρ_b u_b p.1 p.2.1 p.2.2)
      {p | 0 ≤ p.1} := by
  obtain ⟨M, _, hu⟩ := exists_pos_norm_ub_le hub_bdd
  have hA : ContinuousOn (fun τ ↦ ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) (Set.Ici 0) :=
    continuousOn_primitive_Ici (by fun_prop) fun R hR ↦ by
      obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd hR
      exact ⟨K * M, by positivity, fun η hη ↦ by
        rw [norm_mul]; exact mul_le_mul (hρ η hη) (hu η hη.1) (norm_nonneg _) hK.le⟩
  have hB : ContinuousOn (fun τ ↦ ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2) (Set.Ici 0) :=
    continuousOn_primitive_Ici (by fun_prop) fun R hR ↦ by
      obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd hR
      exact ⟨K * M ^ 2, by positivity, fun η hη ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_mul (hρ η hη)
          (pow_le_pow_left₀ (norm_nonneg _) (hu η hη.1) 2) (by positivity) hK.le⟩
  have hC : ContinuousOn (fun τ ↦ ∫ η in (0 : ℝ)..τ, η * ρ_b η * u_b η ^ 2) (Set.Ici 0) :=
    continuousOn_primitive_Ici (by fun_prop) fun R hR ↦ by
      obtain ⟨K, hK, hρ⟩ := exists_pos_norm_rhob_le hρb_bdd hR
      exact ⟨R * K * M ^ 2, by positivity, fun η hη ↦ by
        have hηR : ‖η‖ ≤ R := by rw [Real.norm_of_nonneg hη.1]; exact hη.2
        rw [norm_mul, norm_mul, norm_pow]
        exact mul_le_mul (mul_le_mul hηR (hρ η hη) (norm_nonneg _) hR)
          (pow_le_pow_left₀ (norm_nonneg _) (hu η hη.1) 2) (by positivity) (mul_nonneg hR hK.le)⟩
  have hfst : Set.MapsTo (Prod.fst : ℝ × ℝ × ℝ → ℝ) {p | 0 ≤ p.1} (Set.Ici 0) := fun _ hp ↦ hp
  refine ((((continuous_fst.comp continuous_snd).continuousOn.mul
      (hA.comp continuous_fst.continuousOn hfst)).sub
    ((continuous_snd.comp continuous_snd).continuousOn.mul
      (hB.comp continuous_fst.continuousOn hfst))).add
    (hC.comp continuous_fst.continuousOn hfst)).congr fun p hp ↦
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hp p.2.1 p.2.2

/-- Continuity of $\tau \mapsto G(\tau, x, t)$ on $[0, \infty)$ for fixed $(x, t)$. -/
theorem continuousOn_bdryPotentialFun_tau (x t : ℝ) :
    ContinuousOn (fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) (Set.Ici 0) := by
  have hg : ContinuousOn (fun τ : ℝ ↦ (τ, x, t)) (Set.Ici 0) := by fun_prop
  exact (continuousOn_bdryPotentialFun hρb_meas hub_meas hρb_bdd hub_bdd).comp hg fun _ hτ ↦ hτ

/-- Spatial difference identity for $G(\tau, \cdot, t)$ when $\tau \ge 0$. -/
theorem bdryPotentialFun_sub_space {τ : ℝ} (hτ : 0 ≤ τ) (x₁ x₂ t : ℝ) :
    bdryPotentialFun ρ_b u_b τ x₁ t - bdryPotentialFun ρ_b u_b τ x₂ t =
      (x₁ - x₂) * ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η := by
  rw [bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ x₁ t,
    bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ x₂ t]
  ring

/-- Temporal difference identity for $G(\tau, x, \cdot)$ when $\tau \ge 0$. -/
theorem bdryPotentialFun_sub_time {τ : ℝ} (hτ : 0 ≤ τ) (x t₁ t₂ : ℝ) :
    bdryPotentialFun ρ_b u_b τ x t₁ - bdryPotentialFun ρ_b u_b τ x t₂ =
      (t₂ - t₁) * ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2 := by
  rw [bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ x t₁,
    bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ x t₂]
  ring

/-- Difference of $G(\cdot, x, t)$ between two nonnegative boundary times expressed as an interval
integral. -/
theorem bdryPotentialFun_sub_eq_intervalIntegral {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (x t : ℝ) :
    bdryPotentialFun ρ_b u_b τ₂ x t - bdryPotentialFun ρ_b u_b τ₁ x t =
      ∫ η in τ₁..τ₂, (x - u_b η * (t - η)) * ρ_b η * u_b η :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_zero_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t hτ₂)
    (intervalIntegrable_zero_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t hτ₁)

end BdryPotentialFunAPI

/-! ### 2. Minimum boundary potential, argmin set, and extremal minimizers -/

/-- Minimum boundary generalized potential $G(x, t) = \inf_{\tau \ge 0} G(\tau, x, t)$. -/
noncomputable def bdryPotential (ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf ((fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) '' Set.Ici 0)

theorem bdryPotential_def (ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    bdryPotential ρ_b u_b x t = sInf ((fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) '' Set.Ici 0) :=
  rfl

/-- Set of nonnegative boundary times $\tau \ge 0$ attaining the minimum potential $G(x, t)$. -/
def bdryArgmin (ρ_b u_b : ℝ → ℝ) (x t : ℝ) : Set ℝ :=
  {τ ∈ Set.Ici 0 | bdryPotentialFun ρ_b u_b τ x t = bdryPotential ρ_b u_b x t}

theorem bdryArgmin_def (ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    bdryArgmin ρ_b u_b x t =
      {τ ∈ Set.Ici 0 | bdryPotentialFun ρ_b u_b τ x t = bdryPotential ρ_b u_b x t} :=
  rfl

@[simp, grind =]
theorem mem_bdryArgmin_iff {ρ_b u_b : ℝ → ℝ} {τ x t : ℝ} :
    τ ∈ bdryArgmin ρ_b u_b x t ↔
      0 ≤ τ ∧ bdryPotentialFun ρ_b u_b τ x t = bdryPotential ρ_b u_b x t :=
  Iff.rfl

/-- Lowermost minimizer $\tau_*(x, t) = \inf \mathrm{bdryArgmin}(x, t)$ on the boundary axis. -/
noncomputable def tauMin (ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf (bdryArgmin ρ_b u_b x t)

theorem tauMin_def (ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    tauMin ρ_b u_b x t = sInf (bdryArgmin ρ_b u_b x t) :=
  rfl

/-- Uppermost minimizer $\tau^*(x, t) = \sup \mathrm{bdryArgmin}(x, t)$ on the boundary axis. -/
noncomputable def tauMax (ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sSup (bdryArgmin ρ_b u_b x t)

theorem tauMax_def (ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    tauMax ρ_b u_b x t = sSup (bdryArgmin ρ_b u_b x t) :=
  rfl

/-- Every boundary minimizer $\tau \in \mathrm{bdryArgmin}(x, t)$ satisfies
$\tau_*(x, t) \le \tau$. -/
theorem tauMin_le_of_mem_bdryArgmin {ρ_b u_b : ℝ → ℝ} {τ x t : ℝ}
    (hτ : τ ∈ bdryArgmin ρ_b u_b x t) :
    tauMin ρ_b u_b x t ≤ τ :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hτ

/-- For $x \ge 0$, the factor $x - u_b(\eta)(t - \eta)$ is strictly positive whenever
$\eta > \max(0, t)$ and $u_b > 0$ on $[0, \infty)$. -/
theorem sub_ub_mul_sub_pos_of_gt_max {u_b : ℝ → ℝ} (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    {x t η : ℝ} (hx : 0 ≤ x) (hη : max 0 t < η) :
    0 < x - u_b η * (t - η) := by
  have hη0 : 0 ≤ η := (le_max_left 0 t).trans hη.le
  have hmul : u_b η * (t - η) < 0 :=
    mul_neg_of_pos_of_neg (hub_pos η hη0) (sub_neg.mpr ((le_max_right 0 t).trans_lt hη))
  linarith

section ExtremalMinimizers

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Compact cutoff at $T_0 = \max(0, t)$: for $x \ge 0$ and $\tau > \max(0, t)$,
$G(\max(0, t), x, t) < G(\tau, x, t)$. -/
theorem bdryPotentialFun_max_zero_lt {x t τ : ℝ} (hx : 0 ≤ x) (hτ : max 0 t < τ) :
    bdryPotentialFun ρ_b u_b (max 0 t) x t < bdryPotentialFun ρ_b u_b τ x t := by
  have hT₀ : 0 ≤ max 0 t := le_max_left 0 t
  rw [← sub_pos, bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hT₀
    (hT₀.trans hτ.le) x t]
  refine intervalIntegral_pos_of_pos_Ioo hτ
    (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t hT₀
      (hT₀.trans hτ.le)) fun η hη ↦ ?_
  have hη0 : 0 ≤ η := hT₀.trans hη.1.le
  exact mul_pos (mul_pos (sub_ub_mul_sub_pos_of_gt_max hub_pos hx hη.1) (hρb_pos η hη0))
    (hub_pos η hη0)

/-- Refined compact cutoff at $T_1 = \max(0, t - x / M)$ when $u_b \le M$ on $[0, \infty)$:
for $x \ge 0$ and $\tau > \max(0, t - x / M)$, $G(T_1, x, t) < G(\tau, x, t)$. -/
theorem bdryPotentialFun_max_sub_div_lt {M x t τ : ℝ} (hM : 0 < M)
    (hub_le : ∀ η ≥ 0, u_b η ≤ M) (hx : 0 ≤ x) (hτ : max 0 (t - x / M) < τ) :
    bdryPotentialFun ρ_b u_b (max 0 (t - x / M)) x t < bdryPotentialFun ρ_b u_b τ x t := by
  set T₁ := max 0 (t - x / M)
  have hT₁ : 0 ≤ T₁ := le_max_left 0 _
  rw [← sub_pos, bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hT₁
    (hT₁.trans hτ.le) x t]
  refine intervalIntegral_pos_of_pos_Ioo hτ
    (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t hT₁
      (hT₁.trans hτ.le)) fun η hη ↦ ?_
  have hη0 : 0 ≤ η := hT₁.trans hη.1.le
  have hfactor : 0 < x - u_b η * (t - η) := by
    have hlt : t - x / M < η := (le_max_right 0 (t - x / M)).trans_lt hη.1
    rcases le_or_gt (t - η) 0 with hnonpos | hpos
    · rcases hx.eq_or_lt with rfl | hxpos
      · simp only [zero_div, sub_zero] at hlt
        linarith [mul_neg_of_pos_of_neg (hub_pos η hη0) (sub_neg.mpr hlt)]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (hub_pos η hη0).le hnonpos]
    · have h1 : u_b η * (t - η) ≤ M * (t - η) := mul_le_mul_of_nonneg_right (hub_le η hη0) hpos.le
      have h2 : M * (t - η) < x :=
        (mul_lt_mul_of_pos_left (by linarith : t - η < x / M) hM).trans_eq
          (mul_div_cancel₀ x hM.ne')
      linarith
  exact mul_pos (mul_pos hfactor (hρb_pos η hη0)) (hub_pos η hη0)

private lemma exists_global_min_Icc {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    ∃ τ₀ ∈ Set.Icc 0 (max 0 t), ∀ τ ≥ 0,
      bdryPotentialFun ρ_b u_b τ₀ x t ≤ bdryPotentialFun ρ_b u_b τ x t := by
  have hcont : ContinuousOn (fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) (Set.Icc 0 (max 0 t)) :=
    (continuousOn_bdryPotentialFun_tau hρb_meas hub_meas hρb_bdd hub_bdd x t).mono
      Set.Icc_subset_Ici_self
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_max_left 0 t))
    hcont
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ (max 0 t) with hle | hgt
  · exact hmin ⟨hτ, hle⟩
  · exact (hmin ⟨le_max_left 0 t, le_rfl⟩).trans
      (bdryPotentialFun_max_zero_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hgt).le

/-- For $x \ge 0$, the values $\{G(\tau, x, t) \mid \tau \ge 0\}$ are bounded from below. -/
theorem bdryPotential_bddBelow {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    BddBelow ((fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) '' Set.Ici 0) := by
  obtain ⟨τ₀, _, hmin⟩ := exists_global_min_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hx t
  exact ⟨bdryPotentialFun ρ_b u_b τ₀ x t, by rintro _ ⟨τ, hτ, rfl⟩; exact hmin τ hτ⟩

/-- Lower-bound property $G(x, t) \le G(\tau, x, t)$ for $x \ge 0$ and $\tau \ge 0$. -/
theorem bdryPotential_le {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) (t : ℝ) :
    bdryPotential ρ_b u_b x t ≤ bdryPotentialFun ρ_b u_b τ x t :=
  csInf_le (bdryPotential_bddBelow hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t)
    ⟨τ, hτ, rfl⟩

/-- Nonpositivity $G(x, t) \le 0$ of the minimum boundary potential for $x \ge 0$. -/
theorem bdryPotential_nonpos {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    bdryPotential ρ_b u_b x t ≤ 0 :=
  (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx le_rfl t).trans_eq
    (bdryPotentialFun_zero ρ_b u_b x t)

/-- For $x \ge 0$, every boundary minimizer lies in $[0, \max(0, t)]$. -/
theorem bdryArgmin_subset_Icc {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    bdryArgmin ρ_b u_b x t ⊆ Set.Icc 0 (max 0 t) := by
  intro τ ⟨hτ0, hτeq⟩
  refine ⟨hτ0, le_of_not_gt fun hgt ↦ ?_⟩
  have h1 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx
    (le_max_left 0 t) t
  have h2 := bdryPotentialFun_max_zero_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hgt
  linarith

/-- Nonemptiness of the boundary minimizer set for $x \ge 0$. -/
theorem bdryArgmin_nonempty {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (bdryArgmin ρ_b u_b x t).Nonempty := by
  obtain ⟨τ₀, hτ₀, hmin⟩ := exists_global_min_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hx t
  refine ⟨τ₀, hτ₀.1, le_antisymm ?_
    (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hτ₀.1 t)⟩
  exact le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact hmin τ hτ)

/-- Compactness of the boundary minimizer set for $x \ge 0$. -/
theorem isCompact_bdryArgmin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    IsCompact (bdryArgmin ρ_b u_b x t) := by
  have hsub := bdryArgmin_subset_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have heq : bdryArgmin ρ_b u_b x t =
      Set.Icc 0 (max 0 t) ∩
        (fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) ⁻¹' {bdryPotential ρ_b u_b x t} := by
    ext τ; exact ⟨fun h ↦ ⟨hsub h, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [heq]
  have hcont : ContinuousOn (fun τ ↦ bdryPotentialFun ρ_b u_b τ x t) (Set.Icc 0 (max 0 t)) :=
    (continuousOn_bdryPotentialFun_tau hρb_meas hub_meas hρb_bdd hub_bdd x t).mono
      Set.Icc_subset_Ici_self
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left

/-- Boundedness from below of the boundary minimizer set for $x \ge 0$. -/
theorem bddBelow_bdryArgmin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    BddBelow (bdryArgmin ρ_b u_b x t) :=
  (isCompact_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).bddBelow

/-- Boundedness from above of the boundary minimizer set for $x \ge 0$. -/
theorem bddAbove_bdryArgmin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    BddAbove (bdryArgmin ρ_b u_b x t) :=
  (isCompact_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).bddAbove

/-- For $x \ge 0$, the lowermost minimizer $\tau_*(x, t)$ belongs to $\mathrm{bdryArgmin}(x, t)$. -/
theorem tauMin_mem_bdryArgmin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    tauMin ρ_b u_b x t ∈ bdryArgmin ρ_b u_b x t :=
  (isCompact_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).sInf_mem
    (bdryArgmin_nonempty hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t)

/-- For $x \ge 0$, the uppermost minimizer $\tau^*(x, t)$ belongs to $\mathrm{bdryArgmin}(x, t)$. -/
theorem tauMax_mem_bdryArgmin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    tauMax ρ_b u_b x t ∈ bdryArgmin ρ_b u_b x t :=
  (isCompact_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).sSup_mem
    (bdryArgmin_nonempty hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t)

/-- Evaluation of $G(\cdot, x, t)$ at $\tau_*(x, t)$ equals $G(x, t)$ for $x \ge 0$. -/
theorem bdryPotentialFun_tauMin {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x t) x t = bdryPotential ρ_b u_b x t :=
  (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).2

/-- Evaluation of $G(\cdot, x, t)$ at $\tau^*(x, t)$ equals $G(x, t)$ for $x \ge 0$. -/
theorem bdryPotentialFun_tauMax {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    bdryPotentialFun ρ_b u_b (tauMax ρ_b u_b x t) x t = bdryPotential ρ_b u_b x t :=
  (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).2

/-- Every boundary minimizer $\tau \in \mathrm{bdryArgmin}(x, t)$ for $x \ge 0$ satisfies
$\tau \le \tau^*(x, t)$. -/
theorem le_tauMax_of_mem_bdryArgmin {τ x t : ℝ} (hx : 0 ≤ x) (hτ : τ ∈ bdryArgmin ρ_b u_b x t) :
    τ ≤ tauMax ρ_b u_b x t :=
  le_csSup (bddAbove_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t) hτ

/-- Nonnegativity $0 \le \tau_*(x, t)$ for $x \ge 0$. -/
theorem tauMin_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ tauMin ρ_b u_b x t :=
  (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).1

/-- Nonnegativity $0 \le \tau^*(x, t)$ for $x \ge 0$. -/
theorem tauMax_nonneg {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ tauMax ρ_b u_b x t :=
  (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).1

/-- Ordering $\tau_*(x, t) \le \tau^*(x, t)$ between the extremal minimizers for $x \ge 0$. -/
theorem tauMin_le_tauMax {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    tauMin ρ_b u_b x t ≤ tauMax ρ_b u_b x t :=
  tauMin_le_of_mem_bdryArgmin
    (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t)

/-- Upper bound $\tau^*(x, t) \le \max(0, t)$ for $x \ge 0$. -/
theorem tauMax_le_max_zero {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    tauMax ρ_b u_b x t ≤ max 0 t :=
  (bdryArgmin_subset_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
    (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t)).2

/-- Upper bound $\tau^*(x, t) \le t$ for $x \ge 0$ and $t \ge 0$. -/
theorem tauMax_le_self {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    tauMax ρ_b u_b x t ≤ t :=
  (tauMax_le_max_zero hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).trans_eq
    (max_eq_right ht)

/-- Strict upper bound $\tau^*(x, t) < t$ in the interior $x > 0$, $t > 0$. -/
theorem tauMax_lt_self {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    tauMax ρ_b u_b x t < t := by
  obtain ⟨M, hM, hub_le⟩ := exists_pos_ub_le hub_bdd
  have hT₁_lt : max 0 (t - x / M) < t := max_lt ht (sub_lt_self t (div_pos hx hM))
  by_contra! hge
  have hmem := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hlt := bdryPotentialFun_max_sub_div_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hM hub_le hx.le (hT₁_lt.trans_le hge)
  have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le
    (le_max_left 0 (t - x / M)) t
  linarith [hmem.2]

/-- Beyond the maximal boundary signal speed ($x \ge t M$ with $t \ge 0$ and $u_b \le M$), both
$G(x, t)$ and $\tau^*(x, t)$ vanish. -/
theorem bdryPotential_eq_zero_of_large_x {M x t : ℝ} (hM : 0 < M)
    (hub_le : ∀ η ≥ 0, u_b η ≤ M) (ht : 0 ≤ t) (hx : t * M ≤ x) :
    bdryPotential ρ_b u_b x t = 0 ∧ tauMax ρ_b u_b x t = 0 := by
  have hx0 : 0 ≤ x := (mul_nonneg ht hM.le).trans hx
  have hmax : max (0 : ℝ) (t - x / M) = 0 := max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hM).mpr hx))
  have hmem := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 t
  have hτ_zero : tauMax ρ_b u_b x t = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hmem.1
    have hlt := bdryPotentialFun_max_sub_div_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hM hub_le hx0 (hmax.symm ▸ hpos)
    rw [hmax, bdryPotentialFun_zero, hmem.2] at hlt
    linarith [bdryPotential_nonpos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 t]
  exact ⟨by rw [← hmem.2, hτ_zero, bdryPotentialFun_zero], hτ_zero⟩

private lemma bdryArgmin_eq_singleton_of_strict_min {x t τ_star : ℝ} (hx : 0 ≤ x)
    (hτ_star : 0 ≤ τ_star)
    (hstrict : ∀ τ ≥ 0, τ ≠ τ_star →
      bdryPotentialFun ρ_b u_b τ_star x t < bdryPotentialFun ρ_b u_b τ x t) :
    bdryArgmin ρ_b u_b x t = {τ_star} := by
  obtain ⟨τ₀, hτ₀⟩ := bdryArgmin_nonempty hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have hτ₀_eq : τ₀ = τ_star := by
    by_contra hne
    have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hτ_star t
    linarith [hstrict τ₀ hτ₀.1 hne, hτ₀.2]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hτ₀_eq ▸ hτ₀, fun τ hτ ↦ by
    by_contra hne
    linarith [hstrict τ hτ.1 hne, hτ.2, (hτ₀_eq ▸ hτ₀).2]⟩

/-! ### 3. Monotonicity, boundary/initial values, and semicontinuity of extremal minimizers -/

/-- Strict-time separation $\tau^*(x, t_1) \le \tau_*(x, t_2)$ for $x \ge 0$ and $t_1 < t_2$. -/
theorem tauMax_le_tauMin_of_time_lt {x t₁ t₂ : ℝ} (hx : 0 ≤ x) (ht : t₁ < t₂) :
    tauMax ρ_b u_b x t₁ ≤ tauMin ρ_b u_b x t₂ := by
  set τ₁ := tauMax ρ_b u_b x t₁
  set τ₂ := tauMin ρ_b u_b x t₂
  have h1 := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₁
  have h2 := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₂
  by_contra! hlt
  have hineq1 := h1.2.trans_le
    (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx h2.1 t₁)
  have hineq2 := h2.2.trans_le
    (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx h1.1 t₂)
  have hdiff1 := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd h1.1 x t₂ t₁
  have hdiff2 := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd h2.1 x t₂ t₁
  have hint := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd h1.1)
    (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd h2.1)
  have hpos := integral_rhob_mul_ub_sq_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    h2.1 hlt
  nlinarith [mul_pos (sub_pos.mpr ht) hpos]

/-- Monotonicity of $t \mapsto \tau_*(x, t)$ for fixed $x \ge 0$. -/
theorem monotone_tauMin_time {x : ℝ} (hx : 0 ≤ x) :
    Monotone (tauMin ρ_b u_b x) := fun t₁ t₂ ht ↦ by
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₁).trans
      (tauMax_le_tauMin_of_time_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hlt)

/-- Monotonicity of $t \mapsto \tau^*(x, t)$ for fixed $x \ge 0$. -/
theorem monotone_tauMax_time {x : ℝ} (hx : 0 ≤ x) :
    Monotone (tauMax ρ_b u_b x) := fun t₁ t₂ ht ↦ by
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (tauMax_le_tauMin_of_time_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx
      hlt).trans (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₂)

/-- Strict-space separation $\tau^*(x_2, t) \le \tau_*(x_1, t)$ for $0 \le x_1 < x_2$. -/
theorem tauMax_le_tauMin_of_space_lt {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂) (t : ℝ) :
    tauMax ρ_b u_b x₂ t ≤ tauMin ρ_b u_b x₁ t := by
  have hx₂ : 0 ≤ x₂ := hx₁.trans hx.le
  set τ₁ := tauMin ρ_b u_b x₁ t
  set τ₂ := tauMax ρ_b u_b x₂ t
  have h1 := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t
  have h2 := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t
  by_contra! hlt
  have hineq1 := h1.2.trans_le
    (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ h2.1 t)
  have hineq2 := h2.2.trans_le
    (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ h1.1 t)
  have hdiff1 := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd h1.1 x₂ x₁ t
  have hdiff2 := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd h2.1 x₂ x₁ t
  have hint := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd h2.1)
    (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd h1.1)
  have hpos := integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1.1 hlt
  nlinarith [mul_pos (sub_pos.mpr hx) hpos]

/-- Antitonicity of $x \mapsto \tau_*(x, t)$ on $[0, \infty)$ for fixed $t$. -/
theorem antitoneOn_tauMin_space (t : ℝ) :
    AntitoneOn (fun x ↦ tauMin ρ_b u_b x t) (Set.Ici 0) := fun x₁ hx₁ x₂ _ hx ↦ by
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (hx₁.trans hlt.le) t).trans
      (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hlt t)

/-- Antitonicity of $x \mapsto \tau^*(x, t)$ on $[0, \infty)$ for fixed $t$. -/
theorem antitoneOn_tauMax_space (t : ℝ) :
    AntitoneOn (fun x ↦ tauMax ρ_b u_b x t) (Set.Ici 0) := fun x₁ hx₁ x₂ _ hx ↦ by
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hlt
      t).trans (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t)

/-- Strict minimizer property at $x = 0$: for $t \ge 0$, $\tau = t$ strictly minimizes
$\tau \mapsto G(\tau, 0, t)$ over $\tau \ge 0$. -/
theorem bdryPotentialFun_zero_space_lt {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hne : τ ≠ t) :
    bdryPotentialFun ρ_b u_b t 0 t < bdryPotentialFun ρ_b u_b τ 0 t := by
  rw [← sub_pos,
    bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd ht hτ 0 t]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have hcongr : (∫ η in τ..t, -((0 - u_b η * (t - η)) * ρ_b η * u_b η)) =
        ∫ η in τ..t, (t - η) * ρ_b η * u_b η ^ 2 :=
      intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [hcongr]
    have hi : IntervalIntegrable (fun η ↦ (t - η) * ρ_b η * u_b η ^ 2) volume τ t :=
      (((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ ht).const_mul t
        ).sub (intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ ht)
        ).congr fun η _ ↦ by ring
    refine intervalIntegral_pos_of_pos_Ioo hlt hi fun η hη ↦ ?_
    have hη0 : 0 ≤ η := hτ.trans hη.1.le
    exact mul_pos (mul_pos (sub_pos.mpr hη.2) (hρb_pos η hη0)) (pow_pos (hub_pos η hη0) 2)
  · have hcongr : (∫ η in t..τ, (0 - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in t..τ, (η - t) * ρ_b η * u_b η ^ 2 :=
      intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [hcongr]
    have hi : IntervalIntegrable (fun η ↦ (η - t) * ρ_b η * u_b η ^ 2) volume t τ :=
      ((intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ht hτ).sub
        ((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ht hτ).const_mul t)
        ).congr fun η _ ↦ by ring
    refine intervalIntegral_pos_of_pos_Ioo hgt hi fun η hη ↦ ?_
    have hη0 : 0 ≤ η := ht.trans hη.1.le
    exact mul_pos (mul_pos (sub_pos.mpr hη.1) (hρb_pos η hη0)) (pow_pos (hub_pos η hη0) 2)

/-- At $x = 0$ and $t \ge 0$, the boundary minimizer set is the singleton $\{t\}$. -/
theorem bdryArgmin_zero_space {t : ℝ} (ht : 0 ≤ t) :
    bdryArgmin ρ_b u_b 0 t = {t} :=
  bdryArgmin_eq_singleton_of_strict_min hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl ht fun _ hτ hne ↦
      bdryPotentialFun_zero_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hτ hne

/-- Exact boundary value $\tau_*(0, t) = t$ for $t \ge 0$. -/
theorem tauMin_zero_space {t : ℝ} (ht : 0 ≤ t) :
    tauMin ρ_b u_b 0 t = t := by
  rw [tauMin_def, bdryArgmin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    csInf_singleton]

/-- Exact boundary value $\tau^*(0, t) = t$ for $t \ge 0$. -/
theorem tauMax_zero_space {t : ℝ} (ht : 0 ≤ t) :
    tauMax ρ_b u_b 0 t = t := by
  rw [tauMax_def, bdryArgmin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    csSup_singleton]

/-- Exact boundary value $G(0, t) = G(t, 0, t)$ for $t \ge 0$. -/
theorem bdryPotential_zero_space {t : ℝ} (ht : 0 ≤ t) :
    bdryPotential ρ_b u_b 0 t = bdryPotentialFun ρ_b u_b t 0 t := by
  rw [← bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl t,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]

/-- Strict negativity $G(0, t) < 0$ at the boundary for $t > 0$. -/
theorem bdryPotential_zero_space_neg {t : ℝ} (ht : 0 < t) :
    bdryPotential ρ_b u_b 0 t < 0 := by
  have hmem : t ∈ bdryArgmin ρ_b u_b 0 t := by
    rw [bdryArgmin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le]; rfl
  rw [← hmem.2]
  exact (bdryPotentialFun_zero_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    ht.le le_rfl ht.ne).trans_eq (bdryPotentialFun_zero ρ_b u_b 0 t)

/-- Strict spatial increase from the boundary: $G(0, t) < G(x, t)$ for $x > 0$ and $t > 0$. -/
theorem bdryPotential_zero_lt_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    bdryPotential ρ_b u_b 0 t < bdryPotential ρ_b u_b x t := by
  set τ := tauMin ρ_b u_b x t
  have hmem := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  rcases hmem.1.eq_or_lt with h0 | hpos
  · rw [← hmem.2, ← h0, bdryPotentialFun_zero]
    exact bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  · have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hmem.1 t
    have hdiff := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hmem.1 x 0 t
    have hint := integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl hpos
    linarith [hmem.2, mul_pos hx hint]

/-- At $t = 0$ and $x \ge 0$, the boundary minimizer set is $\{0\}$. -/
theorem bdryArgmin_zero_time {x : ℝ} (hx : 0 ≤ x) :
    bdryArgmin ρ_b u_b x 0 = {0} := by
  have hsub := bdryArgmin_subset_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx 0
  rw [max_self, Set.Icc_self] at hsub
  obtain ⟨τ₀, hτ₀⟩ := bdryArgmin_nonempty hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx 0
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_singleton_iff.mp (hsub hτ₀) ▸ hτ₀,
    fun τ hτ ↦ hsub hτ⟩

/-- At $t = 0$ and $x \ge 0$, the minimum boundary potential vanishes: $G(x, 0) = 0$. -/
theorem bdryPotential_zero_time {x : ℝ} (hx : 0 ≤ x) :
    bdryPotential ρ_b u_b x 0 = 0 := by
  have hmem : (0 : ℝ) ∈ bdryArgmin ρ_b u_b x 0 := by
    rw [bdryArgmin_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx]; rfl
  rw [← hmem.2, bdryPotentialFun_zero]

/-- At $t = 0$ and $x \ge 0$, $\tau_*(x, 0) = 0$. -/
theorem tauMin_zero_time {x : ℝ} (hx : 0 ≤ x) :
    tauMin ρ_b u_b x 0 = 0 := by
  rw [tauMin_def, bdryArgmin_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx,
    csInf_singleton]

/-- At $t = 0$ and $x \ge 0$, $\tau^*(x, 0) = 0$. -/
theorem tauMax_zero_time {x : ℝ} (hx : 0 ≤ x) :
    tauMax ρ_b u_b x 0 = 0 := by
  rw [tauMax_def, bdryArgmin_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx,
    csSup_singleton]

private lemma abs_bdryPotentialFun_sub_le {R τ : ℝ} (hτ0 : 0 ≤ τ) (hτR : τ ≤ R)
    (x t x₀ t₀ : ℝ) :
    |bdryPotentialFun ρ_b u_b τ x t - bdryPotentialFun ρ_b u_b τ x₀ t₀| ≤
      |x - x₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η) +
        |t - t₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η ^ 2) := by
  have hR : 0 ≤ R := hτ0.trans hτR
  have hsplit : bdryPotentialFun ρ_b u_b τ x t - bdryPotentialFun ρ_b u_b τ x₀ t₀ =
      (bdryPotentialFun ρ_b u_b τ x t - bdryPotentialFun ρ_b u_b τ x₀ t) +
        (bdryPotentialFun ρ_b u_b τ x₀ t - bdryPotentialFun ρ_b u_b τ x₀ t₀) := by ring
  rw [hsplit, bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ0 x x₀ t,
    bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ0 x₀ t t₀]
  have hA0 := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl hτ0
  have hAR : (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) ≤ ∫ η in (0 : ℝ)..R, ρ_b η * u_b η := by
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ0)
      (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ0 hR)
    linarith [integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hτ0 hτR]
  have hB0 := integral_rhob_mul_ub_sq_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl hτ0
  have hBR : (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2) ≤ ∫ η in (0 : ℝ)..R, ρ_b η * u_b η ^ 2 := by
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ0)
      (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ0 hR)
    linarith [integral_rhob_mul_ub_sq_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hτ0 hτR]
  calc
    |(x - x₀) * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) +
        (t₀ - t) * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2)|
      ≤ |(x - x₀) * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η)| +
          |(t₀ - t) * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2)| := abs_add_le _ _
    _ = |x - x₀| * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) +
          |t - t₀| * (∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0, abs_sub_comm t₀ t]
    _ ≤ |x - x₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η) +
          |t - t₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η ^ 2) := by gcongr

private lemma eventually_disjoint_bdryArgmin_Icc {x₀ t₀ a b : ℝ} (hx₀ : 0 ≤ x₀) (ht₀ : 0 ≤ t₀)
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hdisj : ∀ τ ∈ Set.Icc a b, τ ∉ bdryArgmin ρ_b u_b x₀ t₀) :
    ∀ᶠ p in 𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (x₀, t₀),
      ∀ τ ∈ Set.Icc a b, τ ∉ bdryArgmin ρ_b u_b p.1 p.2 := by
  let R := max b t₀
  have hcontK : ContinuousOn (fun τ ↦
      bdryPotentialFun ρ_b u_b τ x₀ t₀ - bdryPotential ρ_b u_b x₀ t₀) (Set.Icc a b) :=
    ((continuousOn_bdryPotentialFun_tau hρb_meas hub_meas hρb_bdd hub_bdd x₀ t₀).mono
      (fun τ (hτ : τ ∈ Set.Icc a b) ↦ ha0.trans hτ.1)).sub continuousOn_const
  obtain ⟨τ_m, hτ_m, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcontK
  have hδ : 0 < bdryPotentialFun ρ_b u_b τ_m x₀ t₀ - bdryPotential ρ_b u_b x₀ t₀ :=
    sub_pos.mpr (lt_of_le_of_ne
      (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀
        (ha0.trans hτ_m.1) t₀) fun heq ↦ hdisj τ_m hτ_m ⟨ha0.trans hτ_m.1, heq.symm⟩)
  set δ := bdryPotentialFun ρ_b u_b τ_m x₀ t₀ - bdryPotential ρ_b u_b x₀ t₀
  let E : ℝ × ℝ → ℝ := fun p ↦
    |p.1 - x₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η) +
      |p.2 - t₀| * (∫ η in (0 : ℝ)..R, ρ_b η * u_b η ^ 2)
  have hE_cont : Continuous E := by fun_prop
  have hev : ∀ᶠ p in 𝓝 (x₀, t₀), E p < δ / 2 :=
    hE_cont.continuousAt.eventually (gt_mem_nhds (by simp [E]; linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with p hp hEp τ hτ hmem
  have hgap : δ ≤ bdryPotentialFun ρ_b u_b τ x₀ t₀ - bdryPotential ρ_b u_b x₀ t₀ := hmin hτ
  have hb1 := abs_bdryPotentialFun_sub_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (ha0.trans hτ.1) (hτ.2.trans (le_max_left b t₀)) p.1 p.2 x₀ t₀
  have hτ₀_mem := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ t₀
  have hτ₀_le : tauMin ρ_b u_b x₀ t₀ ≤ R :=
    (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ t₀).trans
      ((tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ ht₀).trans
        (le_max_right b t₀))
  have hb2 := abs_bdryPotentialFun_sub_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hτ₀_mem.1 hτ₀_le p.1 p.2 x₀ t₀
  have hupper := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1
    hτ₀_mem.1 p.2
  linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2, hmem.2, hτ₀_mem.2]

/-- Joint lower semicontinuity of $(x, t) \mapsto \tau_*(x, t)$ on $[0, \infty) \times [0, \infty)$.
-/
theorem lowerSemicontinuousOn_tauMin :
    LowerSemicontinuousOn (fun p : ℝ × ℝ ↦ tauMin ρ_b u_b p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩ y hy
  rcases lt_or_ge y 0 with hy0 | hy0
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact hy0.trans_le (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 p.2)
  · obtain ⟨z, hyz, hzt⟩ := exists_between hy
    have hev := eventually_disjoint_bdryArgmin_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx₀ ht₀ le_rfl (hy0.trans hyz.le) fun τ hτ hmem ↦
      not_le_of_gt (hτ.2.trans_lt hzt) (tauMin_le_of_mem_bdryArgmin hmem)
    filter_upwards [self_mem_nhdsWithin, hev] with p hp hdisj
    have hmem_p := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 p.2
    exact hyz.trans (lt_of_not_ge fun hle ↦ hdisj _ ⟨hmem_p.1, hle⟩ hmem_p)

/-- Joint upper semicontinuity of $(x, t) \mapsto \tau^*(x, t)$ on $[0, \infty) \times [0, \infty)$.
-/
theorem upperSemicontinuousOn_tauMax :
    UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ tauMax ρ_b u_b p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩ y hy
  change 0 ≤ x₀ at hx₀
  change 0 ≤ t₀ at ht₀
  let T := t₀ + 1
  have ht_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p.2 < T :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (by linarith))
  rcases lt_or_ge T y with hTy | hyT
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ht_ev] with p hp hpT
    exact (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 hp.2).trans_lt
      (hpT.trans hTy)
  · obtain ⟨z, htz, hzy⟩ := exists_between hy
    have hz0 : 0 ≤ z :=
      ((tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ t₀).trans
        (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ t₀)).trans htz.le
    have hev := eventually_disjoint_bdryArgmin_Icc hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx₀ ht₀ hz0 (hzy.le.trans hyT) fun τ hτ hmem ↦
      not_le_of_gt (htz.trans_le hτ.1)
        (le_tauMax_of_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀ hmem)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ht_ev, hev] with p hp hpT hdisj
    have hmem_p := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 p.2
    have hp_le_T : tauMax ρ_b u_b p.1 p.2 ≤ T :=
      (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 hp.2).trans hpT.le
    exact (lt_of_not_ge fun hge ↦ hdisj _ ⟨hge, hp_le_T⟩ hmem_p).trans hzy

/-! ### 4. Spatial constancy rigidity and uniqueness along characteristic segments -/

/-- Spatial monotonicity of $x \mapsto G(x, t)$ on $[0, \infty)$ for fixed $t$. -/
theorem monotoneOn_bdryPotential_space (t : ℝ) :
    MonotoneOn (fun x ↦ bdryPotential ρ_b u_b x t) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hx
  set τ₂ := tauMin ρ_b u_b x₂ t
  have hmem := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t
  have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hmem.1 t
  have hdiff := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hmem.1 x₂ x₁ t
  have hint := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl hmem.1
  linarith [hmem.2, mul_nonneg (sub_nonneg.mpr hx) hint]

/-- If $G(x_1, t) = G(x_2, t)$ for $0 \le x_1$, then $\tau_*(x, t) = \tau^*(x, t) = 0$ for every
$x \in (x_1, x_2]$. -/
theorem tauMin_tauMax_eq_zero_on_Ioc_of_eq {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁)
    (heq : bdryPotential ρ_b u_b x₁ t = bdryPotential ρ_b u_b x₂ t) :
    ∀ x ∈ Set.Ioc x₁ x₂, tauMin ρ_b u_b x t = 0 ∧ tauMax ρ_b u_b x t = 0 := by
  intro x ⟨hx_gt, hx_le⟩
  have hx0 : 0 ≤ x := hx₁.trans hx_gt.le
  have hmono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hGx : bdryPotential ρ_b u_b x t = bdryPotential ρ_b u_b x₁ t :=
    le_antisymm ((hmono hx0 (hx0.trans hx_le) hx_le).trans_eq heq.symm) (hmono hx₁ hx0 hx_gt.le)
  have hmem := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 t
  have hτ_max : tauMax ρ_b u_b x t = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hmem.1
    have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hmem.1 t
    have hdiff := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hmem.1 x₁ x t
    have hint := integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl hpos
    linarith [hmem.2, mul_neg_of_neg_of_pos (sub_neg.mpr hx_gt) hint]
  exact ⟨le_antisymm ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx0 t).trans_eq hτ_max)
    (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 t), hτ_max⟩

/-- If $G(x_1, t) = G(x_2, t)$ for $0 \le x_1 < x_2$, then $G(x, t) = 0$ on $[x_1, x_2]$. -/
theorem bdryPotential_eq_zero_on_Icc_of_eq {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂)
    (heq : bdryPotential ρ_b u_b x₁ t = bdryPotential ρ_b u_b x₂ t) :
    ∀ x ∈ Set.Icc x₁ x₂, bdryPotential ρ_b u_b x t = 0 := by
  have hx₂0 : 0 ≤ x₂ := hx₁.trans hx.le
  have hzero₂ : bdryPotential ρ_b u_b x₂ t = 0 := by
    have hτ := (tauMin_tauMax_eq_zero_on_Ioc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx₁ heq x₂ ⟨hx, le_rfl⟩).2
    rw [← bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂0 t,
      hτ, bdryPotentialFun_zero]
  have hzero₁ : bdryPotential ρ_b u_b x₁ t = 0 := heq.trans hzero₂
  have hmono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  exact fun x ⟨h1, h2⟩ ↦ le_antisymm ((hmono (hx₁.trans h1) hx₂0 h2).trans_eq hzero₂)
    (hzero₁ ▸ hmono hx₁ (hx₁.trans h1) h1)

/-- If $G(x_1, t) = G(x_2, t)$ for $0 \le x_1 < x_2$, then $\tau_*(x_1, t) = 0$. -/
theorem tauMin_left_eq_zero_of_eq {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ < x₂)
    (heq : bdryPotential ρ_b u_b x₁ t = bdryPotential ρ_b u_b x₂ t) :
    tauMin ρ_b u_b x₁ t = 0 := by
  have h0 := bdryPotential_eq_zero_on_Icc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hx₁ hx heq x₁ ⟨le_rfl, hx.le⟩
  exact le_antisymm (tauMin_le_of_mem_bdryArgmin ⟨le_rfl,
    (bdryPotentialFun_zero ρ_b u_b x₁ t).trans h0.symm⟩)
    (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t)

/-- Along the line segment joining $(x, t)$ to $(0, \tau_1)$ for any minimizer
$\tau_1 \in \mathrm{bdryArgmin}(x, t)$ with $x \ge 0$, every point $(x', t') \neq (x, t)$ has
$\tau_1$ as strict minimizer: $G(\tau_1, x', t') < G(\tau, x', t')$ for all $\tau \ge 0$ with
$\tau \neq \tau_1$. -/
theorem bdryPotentialFun_lt_along_segment {x t τ₁ x' t' τ : ℝ} (hx : 0 ≤ x)
    (hτ₁ : τ₁ ∈ bdryArgmin ρ_b u_b x t) (hseg : (x', t') ∈ segment ℝ (x, t) ((0 : ℝ), τ₁))
    (hne : (x', t') ≠ (x, t)) (hτ : 0 ≤ τ) (hτ_ne : τ ≠ τ₁) :
    bdryPotentialFun ρ_b u_b τ₁ x' t' < bdryPotentialFun ρ_b u_b τ x' t' := by
  obtain ⟨a, b, ha, hb, hab, hp⟩ := hseg
  have hx' : x' = a * x := by simpa [Prod.ext_iff] using (Prod.ext_iff.mp hp).1.symm
  have ht' : t' = a * t + b * τ₁ := by simpa [Prod.ext_iff] using (Prod.ext_iff.mp hp).2.symm
  have hb_pos : 0 < b := hb.lt_of_ne' fun hb0 ↦ by
    subst hb0; have ha1 : a = 1 := by linarith
    exact hne (by simp [hx', ht', ha1])
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    have hx'0 : x' = 0 := by simp [hx']
    have ht'1 : t' = τ₁ := by simp [ht', hb1]
    rw [hx'0, ht'1]
    exact bdryPotentialFun_zero_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hτ₁.1 hτ hτ_ne
  · rw [← sub_pos,
      bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hτ₁.1 hτ x' t']
    have h1 := (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t
      hτ₁.1 hτ).const_mul a
    have h2_inner : IntervalIntegrable (fun η ↦ (η - τ₁) * ρ_b η * u_b η ^ 2) volume τ₁ τ :=
      ((intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁.1 hτ).sub
        ((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd
          hτ₁.1 hτ).const_mul τ₁)).congr fun η _ ↦ by ring
    have hcongr :
        (∫ η in τ₁..τ, (x' - u_b η * (t' - η)) * ρ_b η * u_b η) =
          ∫ η in τ₁..τ,
            (a * ((x - u_b η * (t - η)) * ρ_b η * u_b η) +
              b * ((η - τ₁) * ρ_b η * u_b η ^ 2)) := by
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      have hη : η = (a + b) * η := by rw [hab, one_mul]
      rw [hx', ht']
      calc
        (a * x - u_b η * (a * t + b * τ₁ - η)) * ρ_b η * u_b η
          = (a * x - u_b η * (a * t + b * τ₁ - (a + b) * η)) * ρ_b η * u_b η := by rw [← hη]
        _ = a * ((x - u_b η * (t - η)) * ρ_b η * u_b η) +
              b * ((η - τ₁) * ρ_b η * u_b η ^ 2) := by ring
    rw [hcongr, intervalIntegral.integral_add h1 (h2_inner.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hτ₁.1 hτ x t]
    have hfirst_nonneg :
        0 ≤ a * (bdryPotentialFun ρ_b u_b τ x t - bdryPotentialFun ρ_b u_b τ₁ x t) := by
      rw [hτ₁.2]
      exact mul_nonneg ha_pos.le (sub_nonneg.mpr
        (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hτ t))
    have hsecond_pos : 0 < ∫ η in τ₁..τ, (η - τ₁) * ρ_b η * u_b η ^ 2 := by
      rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
      · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        have hcongr_neg : (∫ η in τ..τ₁, -((η - τ₁) * ρ_b η * u_b η ^ 2)) =
            ∫ η in τ..τ₁, (τ₁ - η) * ρ_b η * u_b η ^ 2 :=
          intervalIntegral.integral_congr fun η _ ↦ by ring
        rw [hcongr_neg]
        refine intervalIntegral_pos_of_pos_Ioo hlt
          (h2_inner.symm.neg.congr fun η _ ↦ by simp only [Pi.neg_apply]; ring) fun η hη ↦ ?_
        have hη0 : 0 ≤ η := hτ.trans hη.1.le
        exact mul_pos (mul_pos (sub_pos.mpr hη.2) (hρb_pos η hη0)) (pow_pos (hub_pos η hη0) 2)
      · refine intervalIntegral_pos_of_pos_Ioo hgt h2_inner fun η hη ↦ ?_
        have hη0 : 0 ≤ η := hτ₁.1.trans hη.1.le
        exact mul_pos (mul_pos (sub_pos.mpr hη.1) (hρb_pos η hη0)) (pow_pos (hub_pos η hη0) 2)
    linarith [mul_pos hb_pos hsecond_pos]

/-- Along the characteristic segment from $(x, t)$ to $(0, \tau_1)$, the boundary minimizer set at
any point $(x', t') \neq (x, t)$ collapses to the singleton $\{\tau_1\}$. -/
theorem bdryArgmin_eq_singleton_along_segment {x t τ₁ x' t' : ℝ} (hx : 0 ≤ x)
    (hτ₁ : τ₁ ∈ bdryArgmin ρ_b u_b x t) (hseg : (x', t') ∈ segment ℝ (x, t) ((0 : ℝ), τ₁))
    (hne : (x', t') ≠ (x, t)) :
    bdryArgmin ρ_b u_b x' t' = {τ₁} := by
  have hx'0 : 0 ≤ x' := by
    obtain ⟨a, _, ha, _, _, hp⟩ := hseg
    have hx'_eq : x' = a * x := by simpa [Prod.ext_iff] using (Prod.ext_iff.mp hp).1.symm
    exact hx'_eq ▸ mul_nonneg ha hx
  exact bdryArgmin_eq_singleton_of_strict_min hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hx'0 hτ₁.1 fun τ hτ hτ_ne ↦ bdryPotentialFun_lt_along_segment hρb_meas hub_meas hρb_pos
      hub_pos hρb_bdd hub_bdd hx hτ₁ hseg hne hτ hτ_ne

/-- Along the characteristic segment from $(x, t)$ to $(0, \tau_1)$, $\tau_*(x', t') = \tau_1$ for
every $(x', t') \neq (x, t)$. -/
theorem tauMin_eq_along_segment {x t τ₁ x' t' : ℝ} (hx : 0 ≤ x)
    (hτ₁ : τ₁ ∈ bdryArgmin ρ_b u_b x t) (hseg : (x', t') ∈ segment ℝ (x, t) ((0 : ℝ), τ₁))
    (hne : (x', t') ≠ (x, t)) :
    tauMin ρ_b u_b x' t' = τ₁ := by
  rw [tauMin_def,
    bdryArgmin_eq_singleton_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx hτ₁ hseg hne, csInf_singleton]

/-- Along the characteristic segment from $(x, t)$ to $(0, \tau_1)$, $\tau^*(x', t') = \tau_1$ for
every $(x', t') \neq (x, t)$. -/
theorem tauMax_eq_along_segment {x t τ₁ x' t' : ℝ} (hx : 0 ≤ x)
    (hτ₁ : τ₁ ∈ bdryArgmin ρ_b u_b x t) (hseg : (x', t') ∈ segment ℝ (x, t) ((0 : ℝ), τ₁))
    (hne : (x', t') ≠ (x, t)) :
    tauMax ρ_b u_b x' t' = τ₁ := by
  rw [tauMax_def,
    bdryArgmin_eq_singleton_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx hτ₁ hseg hne, csSup_singleton]

/-! ### 5. Lipschitz regularity, one-sided spatial limits, shock countability, and witnesses -/

/-- Explicit Lipschitz continuity of $(x, t) \mapsto G(x, t)$ on $[0, X] \times [0, T]$. -/
theorem lipschitzOnWith_bdryPotential (X T : ℝ) :
    LipschitzOnWith
      (Real.toNNReal
        ((∫ η in (0 : ℝ)..max 0 T, ρ_b η * u_b η) +
          ∫ η in (0 : ℝ)..max 0 T, ρ_b η * u_b η ^ 2))
      (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2)
      (Set.Icc 0 X ×ˢ Set.Icc 0 T) := by
  set T' := max 0 T
  set A := ∫ η in (0 : ℝ)..T', ρ_b η * u_b η
  set B := ∫ η in (0 : ℝ)..T', ρ_b η * u_b η ^ 2
  have hA0 := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl
    (le_max_left 0 T)
  have hB0 := integral_rhob_mul_ub_sq_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl (le_max_left 0 T)
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Real.coe_toNNReal (A + B) (add_nonneg hA0 hB0), Real.dist_eq]
  have hbound : ∀ q₁ ∈ Set.Icc 0 X ×ˢ Set.Icc 0 T, ∀ q₂ ∈ Set.Icc 0 X ×ˢ Set.Icc 0 T,
      bdryPotential ρ_b u_b q₁.1 q₁.2 - bdryPotential ρ_b u_b q₂.1 q₂.2 ≤
        (A + B) * dist q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    have hmem₂ := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hq₂.1.1 q₂.2
    have hτ₂_le : tauMin ρ_b u_b q₂.1 q₂.2 ≤ T' :=
      (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hq₂.1.1 q₂.2).trans
        ((tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hq₂.1.1 hq₂.2.1).trans
          (hq₂.2.2.trans (le_max_right 0 T)))
    have hle1 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hq₁.1.1 hmem₂.1 q₁.2
    have hb := abs_bdryPotentialFun_sub_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hmem₂.1 hτ₂_le q₁.1 q₁.2 q₂.1 q₂.2
    have hd1 : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |q₁.2 - q₂.2| ≤ dist q₁ q₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hcomb : |q₁.1 - q₂.1| * A + |q₁.2 - q₂.2| * B ≤ (A + B) * dist q₁ q₂ := by
      calc
        |q₁.1 - q₂.1| * A + |q₁.2 - q₂.2| * B
          ≤ dist q₁ q₂ * A + dist q₁ q₂ * B :=
            add_le_add (mul_le_mul_of_nonneg_right hd1 hA0) (mul_le_mul_of_nonneg_right hd2 hB0)
        _ = (A + B) * dist q₁ q₂ := by ring
    linarith [(abs_le.mp hb).2, hmem₂.2]
  exact abs_sub_le_iff.mpr ⟨hbound p₁ hp₁ p₂ hp₂, dist_comm p₂ p₁ ▸ hbound p₂ hp₂ p₁ hp₁⟩

/-- Local Lipschitz continuity of $(x, t) \mapsto G(x, t)$ on $[0, \infty) \times [0, \infty)$. -/
theorem locallyLipschitzOn_bdryPotential :
    LocallyLipschitzOn (Set.Ici 0 ×ˢ Set.Ici 0)
      (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2) := by
  rintro ⟨x, t⟩ _
  refine ⟨_, Set.Icc 0 (x + 1) ×ˢ Set.Icc 0 (t + 1), ?_,
    lipschitzOnWith_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x + 1) (t + 1)⟩
  have hopen : Set.Iio (x + 1) ×ˢ Set.Iio (t + 1) ∈ 𝓝 (x, t) :=
    (isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨lt_add_one x, lt_add_one t⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with p hp₁ hp₂
  exact ⟨⟨hp₁.1, hp₂.1.le⟩, ⟨hp₁.2, hp₂.2.le⟩⟩

/-- Joint continuity of $(x, t) \mapsto G(x, t)$ on $[0, \infty) \times [0, \infty)$. -/
theorem continuousOn_bdryPotential :
    ContinuousOn (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) :=
  (locallyLipschitzOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).continuousOn

/-- Right-hand spatial limit $\lim_{z \to x^+} \tau_*(z, t) = \tau_*(x, t)$ for $x, t \ge 0$. -/
theorem tendsto_tauMin_nhdsGT {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ tauMin ρ_b u_b z t) (𝓝[>] x) (𝓝 (tauMin ρ_b u_b x t)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlsc : LowerSemicontinuousWithinAt (fun z ↦ tauMin ρ_b u_b z t) (Set.Ioi x) x :=
      LowerSemicontinuousWithinAt.comp (g := fun z : ℝ ↦ (z, t))
        (lowerSemicontinuousOn_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (x, t) ⟨hx, ht⟩)
        (by fun_prop) fun z (hz : x < z) ↦ ⟨hx.trans hz.le, ht⟩
    exact hlsc b hb
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (hx.trans (Set.mem_Ioi.mp hz).le) t).trans
      (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx (Set.mem_Ioi.mp hz) t)).trans_lt hb

/-- Right-hand spatial limit $\lim_{z \to x^+} \tau^*(z, t) = \tau_*(x, t)$ for $x, t \ge 0$. -/
theorem tendsto_tauMax_nhdsGT {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ tauMax ρ_b u_b z t) (𝓝[>] x) (𝓝 (tauMin ρ_b u_b x t)) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_order.mp (tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx ht)).1 b hb] with z hz hbz
    exact hbz.trans_le (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (hx.trans (Set.mem_Ioi.mp hz).le) t)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx (Set.mem_Ioi.mp hz) t).trans_lt hb

/-- Right-continuity of $z \mapsto \tau_*(z, t)$ at every $x \ge 0$ for $t \ge 0$. -/
theorem continuousWithinAt_tauMin_Ici {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun z ↦ tauMin ρ_b u_b z t) (Set.Ici x) x := by
  rw [ContinuousWithinAt, show Set.Ici x = insert x (Set.Ioi x) by ext; simp [le_iff_eq_or_lt],
    nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds _ _,
    tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht⟩

/-- Left-hand spatial limit $\lim_{z \to x^-} \tau^*(z, t) = \tau^*(x, t)$ for $x > 0$,
$t \ge 0$. -/
theorem tendsto_tauMax_nhdsLT {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ tauMax ρ_b u_b z t) (𝓝[<] x) (𝓝 (tauMax ρ_b u_b x t)) := by
  have hIoo_eq : 𝓝[Set.Ioo 0 x] x = 𝓝[<] x :=
    le_antisymm (nhdsWithin_mono _ Set.Ioo_subset_Iio_self)
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hx))
  rw [← hIoo_eq, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hb.trans_le ((tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hz.1.le hz.2 t).trans
      (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz.1.le t))
  · have husc : UpperSemicontinuousWithinAt (fun z ↦ tauMax ρ_b u_b z t) (Set.Ioo 0 x) x :=
      UpperSemicontinuousWithinAt.comp (g := fun z : ℝ ↦ (z, t))
        (upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (x, t) ⟨hx.le, ht⟩)
        (by fun_prop) fun z (hz : z ∈ Set.Ioo 0 x) ↦ ⟨hz.1.le, ht⟩
    exact husc b hb

/-- Left-hand spatial limit $\lim_{z \to x^-} \tau_*(z, t) = \tau^*(x, t)$ for $x > 0$,
$t \ge 0$. -/
theorem tendsto_tauMin_nhdsLT {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ tauMin ρ_b u_b z t) (𝓝[<] x) (𝓝 (tauMax ρ_b u_b x t)) := by
  have hIoo : Set.Ioo 0 x ∈ 𝓝[<] x := Ioo_mem_nhdsLT hx
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hIoo] with z hz
    exact hb.trans_le (tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hz.1.le hz.2 t)
  · filter_upwards [hIoo,
      (tendsto_order.mp (tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx ht)).2 b hb] with z hz hzb
    exact (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz.1.le t).trans_lt
      hzb

/-- Left-continuity of $z \mapsto \tau^*(z, t)$ at every $x > 0$ for $t \ge 0$. -/
theorem continuousWithinAt_tauMax_Iic {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun z ↦ tauMax ρ_b u_b z t) (Set.Iic x) x := by
  rw [ContinuousWithinAt, show Set.Iic x = insert x (Set.Iio x) by ext; simp [le_iff_lt_or_eq],
    nhdsWithin_insert, tendsto_sup]
  exact ⟨tendsto_pure_nhds _ _,
    tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht⟩

/-- For any fixed time $t$, the set $\{x > 0 \mid \tau_*(x, t) < \tau^*(x, t)\}$ of boundary shock
positions is countable. -/
theorem countable_tauMin_lt_tauMax (t : ℝ) :
    Set.Countable {x ∈ Set.Ioi (0 : ℝ) | tauMin ρ_b u_b x t < tauMax ρ_b u_b x t} := by
  classical
  let S := {x ∈ Set.Ioi (0 : ℝ) | tauMin ρ_b u_b x t < tauMax ρ_b u_b x t}
  let f : S → ℚ := fun x ↦ (exists_rat_btwn x.2.2).choose
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfeq
    have hq₁ := (exists_rat_btwn x₁.2.2).choose_spec
    have hq₂ := (exists_rat_btwn x₂.2.2).choose_spec
    have hval : ((f x₁ : ℚ) : ℝ) = ((f x₂ : ℚ) : ℝ) := congrArg Rat.cast hfeq
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.ext_iff.not.mp hne) with hlt | hgt
    · linarith [tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        x₁.2.1.le hlt t, hq₁.1, hq₂.2]
    · linarith [tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        x₂.2.1.le hgt t, hq₂.1, hq₁.2]
  exact Set.countable_coe_iff.mp hf_inj.countable

/-- Initial-time limit $\lim_{t \to 0^+} G(x, t) = 0$ for every $x \ge 0$. -/
theorem tendsto_bdryPotential_nhdsGT_zero_time {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (bdryPotential ρ_b u_b x) (𝓝[>] 0) (𝓝 0) := by
  have hg : ContinuousWithinAt (fun t : ℝ ↦ (x, t)) (Set.Ioi 0) 0 := by fun_prop
  have hcont : ContinuousWithinAt (bdryPotential ρ_b u_b x) (Set.Ioi 0) 0 :=
    (continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (x, 0) ⟨hx, le_rfl⟩).comp hg fun t (ht : 0 < t) ↦ ⟨hx, ht.le⟩
  simpa [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx]
    using hcont.tendsto

end ExtremalMinimizers

/-! ### Non-vacuity witnesses: unique minimizer and boundary shock regimes -/

section Witnesses

/-- Piecewise-constant positive boundary velocity jumping from $1$ on $(-\infty, 1]$ to $2$ on
$(1, \infty)$, generating a genuine boundary shock with $\tau_* < \tau^*$. -/
noncomputable def shockUb (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else 2

theorem shockUb_def (t : ℝ) : shockUb t = if t ≤ 1 then 1 else 2 := rfl

@[simp, grind =]
theorem shockUb_of_le_one {t : ℝ} (ht : t ≤ 1) : shockUb t = 1 := by
  simp [shockUb_def, ht]

@[simp, grind =]
theorem shockUb_of_gt_one {t : ℝ} (ht : 1 < t) : shockUb t = 2 := by
  simp [shockUb_def, not_le.mpr ht]

private lemma measurable_shockUb : Measurable shockUb :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma shockUb_pos : ∀ t ≥ 0, 0 < shockUb t := by
  intro t _; rw [shockUb_def]; split_ifs <;> norm_num

private lemma isBounded_shockUb : Bornology.IsBounded (shockUb '' Set.Ici 0) :=
  isBounded_iff_forall_norm_le.mpr ⟨2, by
    rintro _ ⟨t, _, rfl⟩; rw [shockUb_def]; split_ifs <;> norm_num⟩

private lemma isBounded_const_one :
    ∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R) :=
  fun _ _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩

private lemma integral_affine (a b c₁ c₀ : ℝ) :
    (∫ η in a..b, (c₁ * η + c₀)) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]
  ring

/-- Active non-vacuity witness for the unique-minimizer regime: for constant unit boundary data
$\rho_b \equiv 1$, $u_b \equiv 1$ at $(x, t) = (1, 2)$, the minimizer is uniquely
$\tau_*(1, 2) = \tau^*(1, 2) = 1$ with $G(1, 2) = -1/2$. -/
theorem tauMin_eq_tauMax_const_witness :
    tauMin (fun _ ↦ 1) (fun _ ↦ 1) 1 2 = 1 ∧
      tauMax (fun _ ↦ 1) (fun _ ↦ 1) 1 2 = 1 ∧
      bdryPotential (fun _ ↦ 1) (fun _ ↦ 1) 1 2 = -1 / 2 := by
  have hval : ∀ τ : ℝ, bdryPotentialFun (fun _ ↦ 1) (fun _ ↦ 1) τ 1 2 =
      (τ - 1) ^ 2 / 2 - 1 / 2 := by
    intro τ
    rw [bdryPotentialFun_apply]
    have hcongr : (∫ η in (0 : ℝ)..τ, (1 - 1 * (2 - η)) * 1 * 1) =
        ∫ η in (0 : ℝ)..τ, (1 * η + (-1)) :=
      intervalIntegral.integral_congr fun η _ ↦ by ring
    rw [hcongr, integral_affine]; ring
  have hpot : bdryPotential (fun _ ↦ 1) (fun _ ↦ 1) 1 2 = -1 / 2 := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
    · have hle := bdryPotential_le measurable_const measurable_const
        (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) isBounded_const_one
        (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) 2
      linarith [hval 1]
    · rintro _ ⟨τ, _, rfl⟩; dsimp only; rw [hval τ]; nlinarith [sq_nonneg (τ - 1)]
  have harg : bdryArgmin (fun _ ↦ 1) (fun _ ↦ 1) 1 2 = {1} := by
    ext τ
    rw [mem_bdryArgmin_iff, hval τ, hpot, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by nlinarith [sq_nonneg (τ - 1)], fun h ↦ ⟨by linarith, by rw [h]; ring⟩⟩
  rw [tauMin_def, tauMax_def, harg, csInf_singleton, csSup_singleton]
  exact ⟨rfl, rfl, hpot⟩

private lemma bdryPotentialFun_shockUb_eval {τ : ℝ} (hτ : 0 ≤ τ) :
    bdryPotentialFun (fun _ ↦ 1) shockUb τ (3 / 2) 2 =
      if τ ≤ 1 then (τ - 1 / 2) ^ 2 / 2 - 1 / 8 else 2 * (τ - 5 / 4) ^ 2 - 1 / 8 := by
  have h_le : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      bdryPotentialFun (fun _ ↦ 1) shockUb s (3 / 2) 2 = (s - 1 / 2) ^ 2 / 2 - 1 / 8 := by
    intro s hs0 hs1
    rw [bdryPotentialFun_apply]
    have hcongr : (∫ η in (0 : ℝ)..s, (3 / 2 - shockUb η * (2 - η)) * 1 * shockUb η) =
        ∫ η in (0 : ℝ)..s, (1 * η + (-1 / 2)) := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [Set.uIcc_of_le hs0] at hη
      rw [shockUb_of_le_one (hη.2.trans hs1)]; ring
    rw [hcongr, integral_affine]; ring
  split_ifs with hle
  · exact h_le τ hτ hle
  · have hgt : 1 < τ := not_le.mp hle
    have hsub := bdryPotentialFun_sub_eq_intervalIntegral measurable_const measurable_shockUb
      isBounded_const_one isBounded_shockUb zero_le_one hτ (3 / 2) 2
    have h1 : bdryPotentialFun (fun _ ↦ 1) shockUb 1 (3 / 2) 2 = 0 := by
      rw [h_le 1 zero_le_one le_rfl]; norm_num
    have h2 : (∫ η in (1 : ℝ)..τ, (3 / 2 - shockUb η * (2 - η)) * 1 * shockUb η) =
        ∫ η in (1 : ℝ)..τ, (4 * η + (-5)) := by
      rw [intervalIntegral.integral_of_le hgt.le, intervalIntegral.integral_of_le hgt.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      rw [shockUb_of_gt_one hη.1]; ring
    rw [h1, sub_zero, h2, integral_affine] at hsub
    linarith

/-- Active non-vacuity witness for the boundary-shock regime: for $\rho_b \equiv 1$ and `shockUb`
jumping from $1$ to $2$ at $t = 1$, at $(x, t) = (3/2, 2)$ all boundary hypotheses hold and
$\tau_*(3/2, 2) = 1/2 < 5/4 = \tau^*(3/2, 2)$. -/
theorem tauMin_lt_tauMax_shock_witness :
    tauMin (fun _ ↦ 1) shockUb (3 / 2) 2 = 1 / 2 ∧
      tauMax (fun _ ↦ 1) shockUb (3 / 2) 2 = 5 / 4 ∧
      tauMin (fun _ ↦ 1) shockUb (3 / 2) 2 < tauMax (fun _ ↦ 1) shockUb (3 / 2) 2 := by
  have hpot : bdryPotential (fun _ ↦ 1) shockUb (3 / 2) 2 = -1 / 8 := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_)
    · have hle := bdryPotential_le measurable_const measurable_shockUb
        (fun _ _ ↦ zero_lt_one) shockUb_pos isBounded_const_one isBounded_shockUb
        (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) 2
      have hev := bdryPotentialFun_shockUb_eval (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [hev] at hle
      norm_num at hle
      linarith
    · rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [bdryPotentialFun_shockUb_eval hτ]
      split_ifs
      · nlinarith [sq_nonneg (τ - 1 / 2)]
      · nlinarith [sq_nonneg (τ - 5 / 4)]
  have harg : bdryArgmin (fun _ ↦ 1) shockUb (3 / 2) 2 = {1 / 2, 5 / 4} := by
    ext τ
    simp only [mem_bdryArgmin_iff, hpot, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hτ, heq⟩ ↦ ?_, ?_⟩
    · rw [bdryPotentialFun_shockUb_eval hτ] at heq
      split_ifs at heq
      · left; nlinarith [sq_nonneg (τ - 1 / 2)]
      · right; nlinarith [sq_nonneg (τ - 5 / 4)]
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, by rw [bdryPotentialFun_shockUb_eval (by norm_num)]; norm_num⟩
      · exact ⟨by norm_num, by rw [bdryPotentialFun_shockUb_eval (by norm_num)]; norm_num⟩
  have hmin : tauMin (fun _ ↦ 1) shockUb (3 / 2) 2 = 1 / 2 := by
    rw [tauMin_def, harg, csInf_pair]; exact min_eq_left (by norm_num)
  have hmax : tauMax (fun _ ↦ 1) shockUb (3 / 2) 2 = 5 / 4 := by
    rw [tauMax_def, harg, csSup_pair]; exact max_eq_right (by norm_num)
  exact ⟨hmin, hmax, by rw [hmin, hmax]; norm_num⟩

end Witnesses

end Papers.arxiv_2104_10537
