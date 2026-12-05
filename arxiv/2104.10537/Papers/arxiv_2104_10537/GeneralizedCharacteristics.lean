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

public import Papers.arxiv_2104_10537.GeneralizedCharacteristicRegularity

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Generalized Characteristic Curves: Measurability, a.e. ODEs, and Initial Uniqueness

Formalizes Lemma `` (`arXiv:2104.10537v1`, Section 3, lines 780--902) on
canonical carriers under standard Lean axioms:
1. Borel measurability in time of `velocity` composed with `initCharCurve` and `bdryCharCurve`.
2. Unconditional a.e. characteristic ODEs `HasDerivAt X (velocity ... (X t) t) t` on `(0, ∞)`
   and `HasDerivAt Y (velocity ... (Y t) t) t` on `(ξ, ∞)` outside `exceptionalSet` via a local
   monotonicity and local-minimum argument avoiding global nesting.
3. Conditional global triangle monotonicity (`∀ τ > 0, G(0, τ) < F(0, τ)` and `u₀ ≥ 0`
   corollaries) and unconditional uniqueness of monotone-triangle extensions `X`
   (`eq_initCharCurve_of_monotoneOn_charTriangle`).

Boundary-curve uniqueness (`eq_bdryCharCurve_of_monotoneOn_charTriangle`) and Section 3 errata
counterexamples live in `GeneralizedCharacteristicUniqueness`.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Time Measurability of Composed Velocity -/

section TimeMeasurability

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Time measurability of `t ↦ if 0 < t then velocity (initCharCurve η t) t else 0`. -/
theorem measurable_velocity_comp_initCharCurve_time (η : ℝ) :
    Measurable (fun t ↦
      if 0 < t then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t else 0) :=
  (measurable_ite_velocity_comp_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp (measurable_const.prodMk measurable_id)

/-- Time measurability of `t ↦ if ξ < t then velocity (bdryCharCurve ξ t) t else 0`
for `ξ ≥ 0`. -/
theorem measurable_velocity_comp_bdryCharCurve_time {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Measurable (fun t ↦
      if ξ < t then velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t else 0) := by
  have hm := (measurable_ite_velocity_comp_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    ((measurable_const (a := ξ)).prodMk measurable_id)
  convert hm using 1
  ext t
  simp [Function.comp_apply, hξ]

end TimeMeasurability

/-! ### 2. Unconditional a.e. Characteristic ODEs (`lem:contcurves`) -/

section AlmostEverywhereODE

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma horiz_mem_of_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b x s : ℝ}
    (ha : (a, s) ∈ S) (hb : (b, s) ∈ S) (hx : x ∈ Set.Icc a b) : (x, s) ∈ S := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · obtain rfl : x = a := le_antisymm hx.2 hx.1; exact ha
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hcomb : ((b - x) / (b - a)) • (a, s) + ((x - a) / (b - a)) • (b, s) = (x, s) := by
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
        field_simp [hba.ne'] <;> ring
    exact hcomb ▸ hS ha hb (div_nonneg (sub_nonneg.mpr hx.2) hba.le)
      (div_nonneg (sub_nonneg.mpr hx.1) hba.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hba.ne'])

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma bdry_seg_mem {x₂ t₂ τ t₁ : ℝ} (hτt : τ < t₁) (hlt : t₁ < t₂) :
    (((t₁ - τ) / (t₂ - τ)) * x₂, t₁) ∈ segment ℝ (x₂, t₂) ((0 : ℝ), τ) := by
  have hden : 0 < t₂ - τ := sub_pos.mpr (hτt.trans hlt)
  refine ⟨(t₁ - τ) / (t₂ - τ), 1 - (t₁ - τ) / (t₂ - τ),
    div_nonneg (sub_nonneg.mpr hτt.le) hden.le,
    sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), add_sub_cancel _ 1, ?_⟩
  ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
  field_simp [hden.ne']; ring

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma countable_rightIsolated_zero (C : ℝ → ℝ) :
    ({t : ℝ | C t = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), C s ≠ 0} : Set ℝ).Countable := by
  classical
  let E : Set ℝ := {t : ℝ | C t = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ), C s ≠ 0}
  choose δ hδ_pos hδ_ne using fun t (ht : t ∈ E) ↦ ht.2
  let J (t : ℝ) : Set ℝ := if ht : t ∈ E then Set.Ioo t (t + δ t ht) else ∅
  have hdisj : E.PairwiseDisjoint J := by
    intro t₁ ht₁ t₂ ht₂ hne; dsimp only [Function.onFun, J]; split_ifs
    rw [Set.disjoint_left]; intro s hs₁ hs₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd ht₂.1 (hδ_ne t₁ ht₁ t₂ ⟨h12, hs₂.1.trans hs₁.2⟩)
    · exact absurd ht₁.1 (hδ_ne t₂ ht₂ t₁ ⟨h21, hs₁.1.trans hs₂.2⟩)
  exact hdisj.countable_of_isOpen (fun t ht ↦ by dsimp only [J]; split_ifs; exact isOpen_Ioo)
    (fun t ht ↦ by
      dsimp only [J]; split_ifs
      exact ⟨t + δ t ht / 2, by linarith [hδ_pos t ht], by linarith [hδ_pos t ht]⟩)

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma countable_isolated_eq (S : Set ℝ) :
    ({t ∈ S | ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), s ∈ S → s = t} : Set ℝ).Countable := by
  classical
  let Iso : Set ℝ := {t ∈ S | ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), s ∈ S → s = t}
  choose ε hε_pos hε_eq using fun t (ht : t ∈ Iso) ↦ ht.2
  let J (t : ℝ) : Set ℝ := if ht : t ∈ Iso then Set.Ioo (t - ε t ht / 2) (t + ε t ht / 2) else ∅
  have hdisj : Iso.PairwiseDisjoint J := by
    intro t₁ ht₁ t₂ ht₂ hne; dsimp only [Function.onFun, J]; split_ifs
    rw [Set.disjoint_left]; intro s hs₁ hs₂
    rcases le_total (ε t₁ ht₁) (ε t₂ ht₂) with hε | hε
    · exact hne (hε_eq t₂ ht₂ t₁
        ⟨by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hε],
         by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hε]⟩ ht₁.1)
    · exact hne.symm (hε_eq t₁ ht₁ t₂
        ⟨by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hε],
         by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hε]⟩ ht₂.1)
  exact hdisj.countable_of_isOpen (fun t ht ↦ by dsimp only [J]; split_ifs; exact isOpen_Ioo)
    (fun t ht ↦ by
      dsimp only [J]; split_ifs
      exact ⟨t, by linarith [hε_pos t ht], by linarith [hε_pos t ht]⟩)

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma deriv_eq_of_not_isolated_eq {f g : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (htS : t ∈ S) (hfg : ∀ s ∈ S, f s = g s)
    (hnot_iso : ¬ ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), s ∈ S → s = t) :
    deriv f t = deriv g t := by
  push Not at hnot_iso
  choose sn hsn_ball hsn_seq hsn_ne using fun n : ℕ ↦ hnot_iso (1 / (n + 1 : ℝ)) (by positivity)
  have hsn_lim : Tendsto sn atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hnb := hsn_ball n
        have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hnb.1], by linarith [hnb.2]⟩)
      (Eventually.of_forall hsn_ne)
  have hslope_lim : Tendsto (fun n : ℕ ↦ slope (fun s ↦ f s - g s) t (sn n)) atTop
      (𝓝 (deriv f t - deriv g t)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hf.hasDerivAt.sub hg.hasDerivAt)).comp hsn_lim).congr
      (fun _ ↦ rfl)
  have hslope_zero : (fun n : ℕ ↦ slope (fun s ↦ f s - g s) t (sn n)) = fun _ ↦ 0 := by
    ext n; simp only [slope_def_field, hfg t htS, hfg (sn n) (hsn_seq n), sub_self, zero_div]
  exact sub_eq_zero.mp (tendsto_nhds_unique hslope_lim (hslope_zero ▸ tendsto_const_nhds))

private lemma deriv_eq_velocity_of_equal_potential {C : ℝ → ℝ} {a T t : ℝ} (ht : t ∈ Set.Ioo a T)
    (hC_nn : ∀ s ∈ Set.Icc a T, 0 ≤ C s) (hCt_pos : 0 < C t)
    (hC_diff : DifferentiableAt ℝ C t)
    (hf_diff : DifferentiableAt ℝ (fun s ↦ initPotential ρ₀ u₀ (C s) s) t)
    (hg_diff : DifferentiableAt ℝ (fun s ↦ bdryPotential ρ_b u_b (C s) s) t)
    (hFG_eq : initPotential ρ₀ u₀ (C t) t = bdryPotential ρ_b u_b (C t) t)
    (hderiv_eq : deriv (fun s ↦ initPotential ρ₀ u₀ (C s) s) t =
      deriv (fun s ↦ bdryPotential ρ_b u_b (C s) s) t)
    (hne : yMax ρ₀ u₀ (C t) t ≠ 0 ∨ tauMax ρ_b u_b (C t) t ≠ 0) :
    HasDerivAt C (velocity ρ₀ u₀ ρ_b u_b (C t) t) t := by
  let y₀ : ℝ := yMax ρ₀ u₀ (C t) t
  let τ₀ : ℝ := tauMax ρ_b u_b (C t) t
  have hy₀0 : 0 ≤ y₀ := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (C t) t
  have hτ₀0 : 0 ≤ τ₀ :=
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hCt_pos.le t
  let A₁ := ∫ η in (0 : ℝ)..y₀, u₀ η * ρ₀ η
  let B₁ := ∫ η in (0 : ℝ)..y₀, η * ρ₀ η
  let D₁ := ∫ η in (0 : ℝ)..y₀, ρ₀ η
  let A₂ := ∫ η in (0 : ℝ)..τ₀, ρ_b η * u_b η
  let B₂ := ∫ η in (0 : ℝ)..τ₀, ρ_b η * u_b η ^ 2
  let D₂ := ∫ η in (0 : ℝ)..τ₀, η * ρ_b η * u_b η ^ 2
  have hφ_aff : HasDerivAt (fun s ↦ initPotentialFun ρ₀ u₀ y₀ (C s) s)
      (A₁ - deriv C t * D₁) t := by
    have h1 := (((hasDerivAt_id t).mul_const A₁).add_const B₁).sub
      (hC_diff.hasDerivAt.mul_const D₁)
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.sub_apply, id_eq]
    rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀0 (C s) s]
  have hφ_min : IsLocalMin (fun s ↦ initPotentialFun ρ₀ u₀ y₀ (C s) s -
      initPotential ρ₀ u₀ (C s) s) t := Eventually.of_forall fun s ↦ by
    dsimp only
    rw [initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (C t) t, sub_self]
    exact sub_nonneg.mpr (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₀0 _ _)
  have hderiv_f₁ : deriv (fun s ↦ initPotential ρ₀ u₀ (C s) s) t = A₁ - deriv C t * D₁ := by
    have h0 := hφ_min.deriv_eq_zero
    have hd : deriv (fun s ↦ initPotentialFun ρ₀ u₀ y₀ (C s) s -
        initPotential ρ₀ u₀ (C s) s) t = A₁ - deriv C t * D₁ -
          deriv (fun s ↦ initPotential ρ₀ u₀ (C s) s) t :=
      (hφ_aff.sub hf_diff.hasDerivAt).deriv
    linarith
  have hψ_aff : HasDerivAt (fun s ↦ bdryPotentialFun ρ_b u_b τ₀ (C s) s)
      (deriv C t * A₂ - B₂) t := by
    have h1 := ((hC_diff.hasDerivAt.mul_const A₂).sub
      ((hasDerivAt_id t).mul_const B₂)).add_const D₂
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.sub_apply, id_eq]
    rw [bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀0 (C s) s]
  have hψ_min : IsLocalMin (fun s ↦ bdryPotentialFun ρ_b u_b τ₀ (C s) s -
      bdryPotential ρ_b u_b (C s) s) t :=
    (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ by
      dsimp only
      rw [bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hCt_pos.le t, sub_self]
      exact sub_nonneg.mpr (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        (hC_nn s ⟨hs.1.le, hs.2.le⟩) hτ₀0 s)
  have hderiv_g₁ : deriv (fun s ↦ bdryPotential ρ_b u_b (C s) s) t = deriv C t * A₂ - B₂ := by
    have h0 := hψ_min.deriv_eq_zero
    have hd : deriv (fun s ↦ bdryPotentialFun ρ_b u_b τ₀ (C s) s -
        bdryPotential ρ_b u_b (C s) s) t = deriv C t * A₂ - B₂ -
          deriv (fun s ↦ bdryPotential ρ_b u_b (C s) s) t :=
      (hψ_aff.sub hg_diff.hasDerivAt).deriv
    linarith
  have hden_pos := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hCt_pos.le hne
  have hbal : deriv C t * (A₂ + D₁) = B₂ + A₁ := by linarith
  rw [velocity_of_eq_of_ne hCt_pos.ne' hFG_eq hne]
  change HasDerivAt C ((B₂ + A₁) / (A₂ + D₁)) t
  rw [← hbal, mul_div_cancel_right₀ _ hden_pos.ne']
  exact hC_diff.hasDerivAt

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma ae_differentiableAt_Ioo_of_lipschitzOnWith {a T : ℝ} {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc a T)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a T)), DifferentiableAt ℝ f t := by
  obtain ⟨ext, hext_lip, hext_eq⟩ := hf.extend_real
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hext_lip.ae_differentiableAt_real] with t ht hd
  exact hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hext_eq ⟨hs.1.le, hs.2.le⟩)

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma lipschitzOnWith_comp_curve {a T : ℝ} {K_G K_C : ℝ≥0}
    {G : ℝ × ℝ → ℝ} {C : ℝ → ℝ} {R_C : ℝ}
    (hG : LipschitzOnWith K_G G (Set.Icc 0 R_C ×ˢ Set.Icc 0 T))
    (hC : LipschitzOnWith K_C C (Set.Icc a T))
    (hmaps : Set.MapsTo (fun s : ℝ ↦ (C s, s)) (Set.Icc a T)
      (Set.Icc 0 R_C ×ˢ Set.Icc 0 T)) :
    LipschitzOnWith (K_G * (K_C ⊔ 1)) (fun s ↦ G (C s, s)) (Set.Icc a T) := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  have hp := (lipschitzOnWith_iff_dist_le_mul.mp hG)
    (C s₁, s₁) (hmaps hs₁) (C s₂, s₂) (hmaps hs₂)
  have hd_pair : dist (C s₁, s₁) (C s₂, s₂) ≤ ↑(K_C ⊔ 1) * dist s₁ s₂ := by
    rw [Prod.dist_eq]
    refine max_le ?_ (le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_sup_right))
    exact (lipschitzOnWith_iff_dist_le_mul.mp hC s₁ hs₁ s₂ hs₂).trans
      (by gcongr; exact le_sup_left)
  exact hp.trans (by
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd_pair K_G.coe_nonneg)

private lemma ae_hasDerivAt_of_local_monotoneOn {a T : ℝ} (ha : 0 < a) (haT : a < T)
    {C : ℝ → ℝ} (hC_nn : ∀ t ∈ Set.Icc a T, 0 ≤ C t)
    (hC_lip : ∃ K : ℝ≥0, LipschitzOnWith K C (Set.Icc a T))
    (hC_0_imp : ∀ t ∈ Set.Ioo a T, C t = 0 →
      initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t)
    (hC_denom : ∀ t ∈ Set.Ioo a T, 0 < C t →
      initPotential ρ₀ u₀ (C t) t = bdryPotential ρ_b u_b (C t) t →
      yMax ρ₀ u₀ (C t) t ≠ 0 ∨ tauMax ρ_b u_b (C t) t ≠ 0)
    (hC_mono : ∀ t ∈ Set.Ioo a T, 0 < C t →
      initPotential ρ₀ u₀ (C t) t ≠ bdryPotential ρ_b u_b (C t) t →
      ∃ δ > 0, t + δ ≤ T ∧
        MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (C s) s) (Set.Icc t (t + δ))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a T)),
      HasDerivAt C (velocity ρ₀ u₀ ρ_b u_b (C t) t) t := by
  classical
  obtain ⟨K_C, hK_C⟩ := hC_lip
  have hC_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a T)), DifferentiableAt ℝ C t :=
    ae_differentiableAt_Ioo_of_lipschitzOnWith hK_C
  have hFG_ae :
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a T)),
        DifferentiableAt ℝ (fun s ↦ initPotential ρ₀ u₀ (C s) s) t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a T)),
        DifferentiableAt ℝ (fun s ↦ bdryPotential ρ_b u_b (C s) s) t) := by
    set R_C : ℝ := C a + (K_C : ℝ) * (T - a)
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (C s, s)) (Set.Icc a T)
        (Set.Icc 0 R_C ×ˢ Set.Icc 0 T) := fun s hs ↦ by
      have hdist := hK_C.dist_le_mul s hs a ⟨le_rfl, haT.le⟩
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hdist
      have hmul : (K_C : ℝ) * (s - a) ≤ (K_C : ℝ) * (T - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (NNReal.coe_nonneg K_C)
      refine ⟨⟨hC_nn s hs, ?_⟩, ⟨ha.le.trans hs.1, hs.2⟩⟩
      dsimp only [R_C]
      linarith [(abs_le.mp hdist).2, hmul]
    obtain ⟨K_F, hLip_F⟩ := exists_lipschitzOnWith_initPotential_Icc hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd R_C T
    obtain ⟨K_G, hLip_G⟩ : ∃ K : ℝ≥0, LipschitzOnWith K
        (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2) (Set.Icc 0 R_C ×ˢ Set.Icc 0 T) :=
      ⟨_, lipschitzOnWith_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        R_C T⟩
    have hLip_f₁ : LipschitzOnWith (K_F * (K_C ⊔ 1))
        (fun s ↦ initPotential ρ₀ u₀ (C s) s) (Set.Icc a T) :=
      lipschitzOnWith_comp_curve hLip_F hK_C hmaps
    have hLip_g₁ : LipschitzOnWith (K_G * (K_C ⊔ 1))
        (fun s ↦ bdryPotential ρ_b u_b (C s) s) (Set.Icc a T) :=
      lipschitzOnWith_comp_curve hLip_G hK_C hmaps
    exact ⟨ae_differentiableAt_Ioo_of_lipschitzOnWith hLip_f₁,
      ae_differentiableAt_Ioo_of_lipschitzOnWith hLip_g₁⟩
  have hE₁_cnt :
      ({t | initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧
        ∃ δ > 0, ∀ s ∈ Set.Ioo t (t + δ),
          initPotential ρ₀ u₀ 0 s < bdryPotential ρ_b u_b 0 s} : Set ℝ).Countable :=
    countable_zero_eq_of_eventually_init_lt
  set Seq : Set ℝ :=
    {t ∈ Set.Ioo a T | initPotential ρ₀ u₀ (C t) t = bdryPotential ρ_b u_b (C t) t}
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hE₁_cnt.measure_zero volume)),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((countable_rightIsolated_zero C).measure_zero volume)),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((countable_isolated_eq Seq).measure_zero volume)),
    hC_ae, hFG_ae.1, hFG_ae.2] with t ht htE₁ htZr htIso hC_diff hf₁_diff hg₁_diff
  have ht_pos : 0 < t := ha.trans ht.1
  have hnhds_Ioo : Set.Ioo a T ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  rcases (hC_nn t ⟨ht.1.le, ht.2.le⟩).eq_or_lt with hCt0 | hCt_pos
  · have hCt0' : C t = 0 := hCt0.symm
    have hmin : IsLocalMin C t :=
      Filter.Eventually.mono hnhds_Ioo fun s hs ↦ hCt0' ▸ hC_nn s ⟨hs.1.le, hs.2.le⟩
    have hC_has : HasDerivAt C 0 t := hmin.deriv_eq_zero ▸ hC_diff.hasDerivAt
    rcases (hC_0_imp t ht hCt0').lt_or_eq with hF0 | hEq0
    · rwa [hCt0', velocity_zero_of_init_lt hF0]
    · have hnot_ev : ¬ ∀ᶠ s in 𝓝[>] t, 0 < C s := fun hev ↦ by
        obtain ⟨δ, hδ, _, hpos⟩ := exists_pos_forall_Ioc_of_nhdsGT (lt_add_one t) hev
        exact htZr ⟨hCt0', δ, hδ, fun s hs ↦ (hpos s ⟨hs.1, hs.2.le⟩).ne'⟩
      have hvel0 := velocity_zero_eq_zero_of_not_eventually_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha ht hC_nn hC_0_imp hCt0'
        hEq0 hnot_ev fun h ↦ htE₁ ⟨hEq0, h⟩
      rwa [hvel0]
  · by_cases hFG_eq :
        initPotential ρ₀ u₀ (C t) t = bdryPotential ρ_b u_b (C t) t
    · have hderiv_eq := deriv_eq_of_not_isolated_eq (S := Seq) hf₁_diff hg₁_diff ⟨ht, hFG_eq⟩
        (fun _ hs ↦ hs.2) fun h ↦ htIso ⟨⟨ht, hFG_eq⟩, h⟩
      exact deriv_eq_velocity_of_equal_potential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hC_nn hCt_pos hC_diff hf₁_diff
        hg₁_diff hFG_eq hderiv_eq (hC_denom t ht hCt_pos hFG_eq)
    · obtain ⟨δ, hδ, hδT, hmono⟩ := hC_mono t ht hCt_pos hFG_eq
      have hdr := hasDerivWithinAt_velocity_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos
        (lt_add_of_pos_right t hδ) (fun s hs ↦ hC_nn s ⟨ht.1.le.trans hs.1, hs.2.trans hδT⟩)
        hmono (Or.inl hCt_pos)
      rw [← UniqueDiffWithinAt.eq_deriv (Set.Ici t) (uniqueDiffWithinAt_Ici t)
        hC_diff.hasDerivAt.hasDerivWithinAt hdr]
      exact hC_diff.hasDerivAt

private lemma yMin_le_param_of_init_lt {η t : ℝ} (ht : 0 < t)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) (hη : 0 < η)
    (hX_pos : 0 < initCharCurve ρ₀ u₀ ρ_b u_b η t)
    (hFG : initPotential ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η t) t <
      bdryPotential ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) :
    yMin ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η t) t ≤ η := by
  let x := initCharCurve ρ₀ u₀ ρ_b u_b η t
  have hx_L : x = initCharLeft ρ₀ u₀ ρ_b u_b η t :=
    (initCharCurve_of_pos η ht).trans (initCharLeft_eq_initCharRight_of_notMem hη ht hnot).symm
  by_contra! hlt
  have hcont : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht.le⟩) x
      hX_pos.le).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  have hcont_lt : Tendsto (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t)
      (𝓝[<] x) (𝓝 (bdryPotential ρ_b u_b x t - initPotential ρ₀ u₀ x t)) :=
    (hcont.continuousAt (mem_nhds_iff.mpr
      ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hX_pos⟩)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev1 : ∀ᶠ z in 𝓝[<] x, initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t :=
    (hcont_lt.eventually (lt_mem_nhds (sub_pos.mpr hFG))).mono fun _ h ↦ sub_pos.mp h
  have hev2 : ∀ᶠ z in 𝓝[<] x, η < yMin ρ₀ u₀ z t :=
    (tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).eventually
      (lt_mem_nhds hlt)
  obtain ⟨z, hz, hz_FG, hz_y⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hX_pos)).and (hev1.and hev2)).exists
  have hz_lt : z < initCharLeft ρ₀ u₀ ρ_b u_b η t := hx_L ▸ (hz.2 : z < x)
  have hz_mem := mem_initLowerSet_of_lt_initCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hz.1 hz_lt
  rw [mem_initLowerSet_iff] at hz_mem
  rcases hz_mem.2 with hGF | hy
  · exact hz_FG.not_gt hGF
  · exact hz_y.not_gt hy

private lemma tauMin_le_param_of_bdry_lt {ξ t : ℝ} (hξ : 0 < ξ) (hξt : ξ < t)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    (hY_pos : 0 < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t)
    (hGF : bdryPotential ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t <
      initPotential ρ₀ u₀ (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) :
    tauMin ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t ≤ ξ := by
  let y := bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t
  have hy_R : y = bdryCharRight ρ₀ u₀ ρ_b u_b ξ t :=
    (bdryCharCurve_of_lt hξt).trans
      (bdryCharLeft_eq_bdryCharRight_of_notMem hξ (hξ.trans hξt) hnot)
  by_contra! hlt
  have hcont : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) y :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, (hξ.trans hξt).le⟩) y hY_pos.le)
  have hcont_gt : Tendsto (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t)
      (𝓝[>] y) (𝓝 (initPotential ρ₀ u₀ y t - bdryPotential ρ_b u_b y t)) :=
    (hcont.continuousAt (mem_nhds_iff.mpr
      ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hY_pos⟩)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev1 : ∀ᶠ z in 𝓝[>] y, bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t :=
    (hcont_gt.eventually (lt_mem_nhds (sub_pos.mpr hGF))).mono fun _ h ↦ sub_pos.mp h
  have hev2 : ∀ᶠ z in 𝓝[>] y, ξ < tauMin ρ_b u_b z t :=
    (tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hY_pos.le (hξ.trans hξt).le).eventually (lt_mem_nhds hlt)
  obtain ⟨z, hz, hz_GF, hz_τ⟩ := (eventually_mem_nhdsWithin.and (hev1.and hev2)).exists
  have hz_mem := mem_bdryUpperSet_of_bdryCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hξ.trans hξt).le (hy_R ▸ hz)
  rw [mem_bdryUpperSet_iff] at hz_mem
  rcases hz_mem.2 with hFG | hτ
  · exact hz_GF.not_gt hFG
  · exact hz_τ.not_gt hτ

private lemma seg_le_initCharCurve {η s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ < s₂)
    (hy : yMin ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂ ≤ η) :
    (1 - s₁ / s₂) * yMin ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂ +
      (s₁ / s₂) * initCharCurve ρ₀ u₀ ρ_b u_b η s₂ ≤ initCharCurve ρ₀ u₀ ρ_b u_b η s₁ := by
  let X := initCharCurve ρ₀ u₀ ρ_b u_b η
  have hseg : ((1 - s₁ / s₂) * yMin ρ₀ u₀ (X s₂) s₂ + (s₁ / s₂) * X s₂, s₁) ∈
      segment ℝ (yMin ρ₀ u₀ (X s₂) s₂, (0 : ℝ)) (X s₂, s₂) :=
    ⟨1 - s₁ / s₂, s₁ / s₂, sub_nonneg.mpr ((div_le_one (hs₁.trans h12)).mpr h12.le),
      (div_pos hs₁ (hs₁.trans h12)).le, sub_add_cancel 1 _, by
        ext <;> simp [Prod.smul_mk, smul_eq_mul, div_mul_cancel₀ s₁ (hs₁.trans h12).ne']⟩
  by_contra! hlt
  rw [initCharCurve_of_pos η hs₁] at hlt
  have hmemU := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁.le hlt
  rw [mem_initUpperSet_iff] at hmemU
  have hym := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s₂) s₂)
    hseg (fun h ↦ h12.ne (Prod.ext_iff.mp h).2)
  linarith [hmemU.2.2]

private lemma initCharCurve_le_seg_of_init_lt {η s₁ s₂ : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) (hs₁ : 0 < s₁) (h12 : s₁ < s₂)
    (hy : η ≤ yMax ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂)
    (hxR_pos : 0 < (1 - s₁ / s₂) * yMax ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂ +
      (s₁ / s₂) * initCharCurve ρ₀ u₀ ρ_b u_b η s₂)
    (hFG_R : initPotential ρ₀ u₀ ((1 - s₁ / s₂) * yMax ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂)
      s₂ + (s₁ / s₂) * initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₁ <
      bdryPotential ρ_b u_b ((1 - s₁ / s₂) * yMax ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂ +
        (s₁ / s₂) * initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₁) :
    initCharCurve ρ₀ u₀ ρ_b u_b η s₁ ≤
      (1 - s₁ / s₂) * yMax ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η s₂) s₂ +
        (s₁ / s₂) * initCharCurve ρ₀ u₀ ρ_b u_b η s₂ := by
  let X := initCharCurve ρ₀ u₀ ρ_b u_b η
  have hseg : ((1 - s₁ / s₂) * yMax ρ₀ u₀ (X s₂) s₂ + (s₁ / s₂) * X s₂, s₁) ∈
      segment ℝ (yMax ρ₀ u₀ (X s₂) s₂, (0 : ℝ)) (X s₂, s₂) :=
    ⟨1 - s₁ / s₂, s₁ / s₂, sub_nonneg.mpr ((div_le_one (hs₁.trans h12)).mpr h12.le),
      (div_pos hs₁ (hs₁.trans h12)).le, sub_add_cancel 1 _, by
        ext <;> simp [Prod.smul_mk, smul_eq_mul, div_mul_cancel₀ s₁ (hs₁.trans h12).ne']⟩
  by_contra! hlt
  have hlt_L : (1 - s₁ / s₂) * yMax ρ₀ u₀ (X s₂) s₂ + (s₁ / s₂) * X s₂ <
      initCharLeft ρ₀ u₀ ρ_b u_b η s₁ := by
    rw [initCharLeft_eq_initCharRight_of_notMem hη hs₁ hnot, ← initCharCurve_of_pos η hs₁]
    exact hlt
  have hmemL := mem_initLowerSet_of_lt_initCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁.le hxR_pos hlt_L
  rw [mem_initLowerSet_iff] at hmemL
  have hym := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s₂) s₂)
    hseg (fun h ↦ h12.ne (Prod.ext_iff.mp h).2)
  rcases hmemL.2 with hGF | hy'
  · exact hFG_R.not_gt hGF
  · linarith

private lemma seg_le_bdryCharCurve_of_bdry_lt {ξ s₁ s₂ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) (hs₁ : ξ < s₁) (h12 : s₁ < s₂)
    (hy₂ : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂)
    (hτ : ξ ≤ tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂)
    (hτ_lt : tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂ < s₁)
    (hGF_L : bdryPotential ρ_b u_b (((s₁ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂) /
      (s₂ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂)) *
        bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₁ <
      initPotential ρ₀ u₀ (((s₁ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂) /
        (s₂ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂)) *
          bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₁) :
    ((s₁ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂) /
      (s₂ - tauMax ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂)) *
        bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂ ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₁ := by
  let Y := bdryCharCurve ρ₀ u₀ ρ_b u_b ξ
  have hs₁_pos : 0 < s₁ := hξ.trans hs₁
  by_contra! hlt
  have hlt_R : bdryCharRight ρ₀ u₀ ρ_b u_b ξ s₁ <
      ((s₁ - tauMax ρ_b u_b (Y s₂) s₂) / (s₂ - tauMax ρ_b u_b (Y s₂) s₂)) * Y s₂ := by
    rw [← bdryCharLeft_eq_bdryCharRight_of_notMem hξ hs₁_pos hnot, ← bdryCharCurve_of_lt hs₁]
    exact hlt
  have hmemU := mem_bdryUpperSet_of_bdryCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos.le hlt_R
  rw [mem_bdryUpperSet_iff] at hmemU
  have hτm := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂
    (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂ s₂)
    (bdry_seg_mem hτ_lt h12) (fun h ↦ h12.ne (Prod.ext_iff.mp h).2)
  rcases hmemU.2 with hFG | hτ'
  · exact hGF_L.not_gt hFG
  · linarith

private lemma bdryCharCurve_le_seg {ξ s₁ s₂ : ℝ} (hξ : 0 < ξ) (hs₁ : ξ < s₁) (h12 : s₁ < s₂)
    (hy₂ : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂)
    (hτ : tauMin ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂ ≤ ξ) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₁ ≤
      ((s₁ - tauMin ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂) /
        (s₂ - tauMin ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂) s₂)) *
          bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s₂ := by
  let Y := bdryCharCurve ρ₀ u₀ ρ_b u_b ξ
  let τL := tauMin ρ_b u_b (Y s₂) s₂
  have hs₁_pos : 0 < s₁ := hξ.trans hs₁
  have hτL_lt : τL < s₁ := hτ.trans_lt hs₁
  have hxR_nn : 0 ≤ ((s₁ - τL) / (s₂ - τL)) * Y s₂ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hτL_lt.le) (sub_nonneg.mpr (hτL_lt.trans h12).le)) hy₂
  by_contra! hlt
  rw [bdryCharCurve_of_lt hs₁] at hlt
  have hmemL := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos.le hxR_nn hlt
  rw [mem_bdryLowerSet_iff] at hmemL
  have hτm := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂
    (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂ s₂)
    (bdry_seg_mem hτL_lt h12) (fun h ↦ h12.ne (Prod.ext_iff.mp h).2)
  linarith [hmemL.2.2]

private lemma initCharCurve_local_monotoneOn {η a T t : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) (ha : 0 < a) (ht : t ∈ Set.Ioo a T)
    (hX_pos : 0 < initCharCurve ρ₀ u₀ ρ_b u_b η t)
    (hFG : initPotential ρ₀ u₀ (initCharCurve ρ₀ u₀ ρ_b u_b η t) t <
      bdryPotential ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) :
    ∃ δ > 0, t + δ ≤ T ∧
      MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η s) s)
        (Set.Icc t (t + δ)) := by
  let X := initCharCurve ρ₀ u₀ ρ_b u_b η
  have ht_pos : 0 < t := ha.trans ht.1
  have hprod_nhds : Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (X t, t) :=
    mem_nhds_prod_iff.mpr ⟨Set.Ici 0, mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self,
        isOpen_Ioi, hX_pos⟩,
      Set.Ici 0, mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, ht_pos⟩,
      Subset.rfl⟩
  have hcont_at : ContinuousAt
      (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2 - initPotential ρ₀ u₀ p.1 p.2) (X t, t) :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).continuousAt
      hprod_nhds).sub
      (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuousAt
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at.eventually (lt_mem_nhds (sub_pos.mpr hFG)))
  let r : ℝ := min r₀ (min (X t) t)
  have hr : 0 < r := lt_min hr₀ (lt_min hX_pos ht_pos)
  obtain ⟨M₀, hM₀, hu₀_bound⟩ := exists_abs_u₀_le hu₀_bdd
  let V : ℝ := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hX_lip := lipschitzWith_initCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η
  let C_lip : ℝ := M₀ + V + 1
  have hC_pos : 0 < C_lip := by positivity
  let δ : ℝ := min (T - t) (r / (2 * C_lip))
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) (div_pos hr (by positivity))
  have hδT : t + δ ≤ T := by linarith [min_le_left (T - t) (r / (2 * C_lip))]
  have hCδ_lt : C_lip * δ < r := by
    have h1 : δ ≤ r / (2 * C_lip) := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_left h1 hC_pos.le,
      mul_div_cancel₀ r (by positivity : 2 * C_lip ≠ 0), hr]
  have hball_ok : ∀ p : ℝ × ℝ, dist p (X t, t) < r →
      0 < p.1 ∧ 0 < p.2 ∧ initPotential ρ₀ u₀ p.1 p.2 < bdryPotential ρ_b u_b p.1 p.2 := by
    intro p hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp
    have hdx : |p.1 - X t| < X t := hp.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdt : |p.2 - t| < t := hp.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp hdx).1], by linarith [(abs_lt.mp hdt).1],
      sub_pos.mp (hr₀_ball ((max_lt hp.1 hp.2).trans_le (min_le_left _ _)))⟩
  have hX_dist : ∀ s ∈ Set.Icc t (t + δ), |X s - X t| ≤ V * δ := fun s hs ↦ by
    have h := hX_lip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hV_nn] at h
    have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    exact h.trans (mul_le_mul_of_nonneg_left hst hV_nn)
  have hX_ball : ∀ s ∈ Set.Icc t (t + δ),
      0 < X s ∧ initPotential ρ₀ u₀ (X s) s < bdryPotential ρ_b u_b (X s) s := fun s hs ↦ by
    have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hCδ_lt' : (M₀ + V + 1) * δ < r := hCδ_lt
    have hdist : dist (X s, s) (X t, t) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ((hX_dist s hs).trans_lt (by nlinarith [hδ, hM₀.le]))
        (hst.trans_lt (by nlinarith [hδ, hM₀.le, hV_nn]))
    exact ⟨(hball_ok _ hdist).1, (hball_ok _ hdist).2.2⟩
  refine ⟨δ, hδ, hδT, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
  rcases h12.eq_or_lt with rfl | h12_lt; · exact Subset.rfl
  have hs₁_pos : 0 < s₁ := ht_pos.trans_le hs₁.1
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans h12_lt
  obtain ⟨hx₁_pos, _⟩ := hX_ball s₁ hs₁
  obtain ⟨hx₂_pos, hFG₂⟩ := hX_ball s₂ hs₂
  have hy_lo := yMin_le_param_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hs₂_pos hnot hη hx₂_pos hFG₂
  have hy_hi : η ≤ yMax ρ₀ u₀ (X s₂) s₂ := by
    have h := yMax_ge_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd η hs₂_pos.le
    simpa [X, initCharCurve_of_pos η hs₂_pos] using h
  let c : ℝ := s₁ / s₂
  have hc_pos : 0 < c := div_pos hs₁_pos hs₂_pos
  have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one hs₂_pos).mpr h12_lt)
  have hct : c * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂_pos.ne'
  let yL := yMin ρ₀ u₀ (X s₂) s₂
  let yR := yMax ρ₀ u₀ (X s₂) s₂
  let xL : ℝ := (1 - c) * yL + c * X s₂
  let xR : ℝ := (1 - c) * yR + c * X s₂
  have hxR_pos : 0 < xR := by
    have hyR0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s₂) s₂
    dsimp only [xR]; nlinarith [mul_pos hc_pos hx₂_pos]
  have hdist_xR : dist (xR, s₁) (X t, t) < r := by
    have hslope := abs_sub_div_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hM₀ hx₂_pos.le hs₂_pos hu₀_bound
      (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s₂) s₂)
    have hxR_sub : xR - X s₂ = (1 - c) * (yR - X s₂) := by dsimp only [xR]; ring
    have hc_eq : 1 - c = (s₂ - s₁) / s₂ := by dsimp only [c]; field_simp [hs₂_pos.ne']
    have hdiff1 : |xR - X s₂| ≤ M₀ * δ := by
      rw [hxR_sub, abs_mul, abs_of_pos hc1, hc_eq]
      calc ((s₂ - s₁) / s₂) * |yR - X s₂|
        _ = (s₂ - s₁) * |(X s₂ - yR) / s₂| := by
            rw [abs_div, abs_of_pos hs₂_pos, abs_sub_comm]; ring
        _ ≤ δ * M₀ := mul_le_mul (by linarith [hs₁.1, hs₂.2]) hslope (abs_nonneg _) hδ.le
        _ = M₀ * δ := mul_comm _ _
    have hdiff_x : |xR - X t| ≤ (M₀ + V) * δ :=
      (abs_sub_le _ (X s₂) _).trans (by linarith [add_le_add hdiff1 (hX_dist s₂ hs₂)])
    have hdiff_t : |s₁ - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs₁.1)]; linarith [hs₁.2]
    have hCδ_lt' : (M₀ + V + 1) * δ < r := hCδ_lt
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hdiff_x.trans_lt (by nlinarith [hδ])) (hdiff_t.trans_lt (by nlinarith [hδ]))
  have hFG_R := (hball_ok _ hdist_xR).2.2
  have hxL_le := seg_le_initCharCurve (η := η) hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos h12_lt hy_lo
  have hx₁_le := initCharCurve_le_seg_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη hnot hs₁_pos h12_lt hy_hi hxR_pos hFG_R
  have hseg (y : ℝ) : ((1 - c) * y + c * X s₂, s₁) ∈ segment ℝ (y, (0 : ℝ)) (X s₂, s₂) :=
    ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
      ext <;> simp [Prod.smul_mk, smul_eq_mul, hct]⟩
  have hmem₁₂ : (X s₁, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂ :=
    horiz_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂)
      ((mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₂_pos.ne'
        hFG₂).mpr ⟨yL, ⟨le_rfl, yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _⟩,
          hseg yL⟩)
      ((mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₂_pos.ne'
        hFG₂).mpr ⟨yR, ⟨yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _, le_rfl⟩,
          hseg yR⟩)
      ⟨hxL_le, hx₁_le⟩
  exact charTriangle_subset_of_mem_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁_pos.le hx₂_pos.le hs₁_pos h12_lt.le hFG₂ hmem₁₂

private lemma bdryCharCurve_local_monotoneOn {ξ a T t : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) (ha : ξ ≤ a) (ht : t ∈ Set.Ioo a T)
    (hY_pos : 0 < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t)
    (hGF : bdryPotential ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t <
      initPotential ρ₀ u₀ (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) :
    ∃ δ > 0, t + δ ≤ T ∧
      MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ s) s)
        (Set.Icc t (t + δ)) := by
  let Y := bdryCharCurve ρ₀ u₀ ρ_b u_b ξ
  have ht_gt_ξ : ξ < t := ha.trans_lt ht.1
  have ht_pos : 0 < t := hξ.trans ht_gt_ξ
  have hτM_lt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hY_pos ht_pos
  let τ_hi : ℝ := (tauMax ρ_b u_b (Y t) t + t) / 2
  have hτ_hi1 : tauMax ρ_b u_b (Y t) t < τ_hi := by dsimp only [τ_hi]; linarith
  have hτ_hi2 : τ_hi < t := by dsimp only [τ_hi]; linarith
  have hprod_nhds : Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (Y t, t) :=
    mem_nhds_prod_iff.mpr ⟨Set.Ici 0, mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self,
        isOpen_Ioi, hY_pos⟩,
      Set.Ici 0, mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, ht_pos⟩,
      Subset.rfl⟩
  have hcont_at : ContinuousAt
      (fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2 - bdryPotential ρ_b u_b p.1 p.2) (Y t, t) :=
    (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuousAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).continuousAt
        hprod_nhds)
  have husc_within := upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (Y t, t) ⟨hY_pos.le, ht_pos.le⟩ τ_hi hτ_hi1
  have husc_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (Y t, t), tauMax ρ_b u_b p.1 p.2 < τ_hi :=
    ((eventually_nhdsWithin_iff.mp husc_within).and hprod_nhds).mono fun _ ⟨h1, h2⟩ ↦ h1 h2
  have hgood_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (Y t, t),
      0 < p.1 ∧ τ_hi < p.2 ∧ tauMax ρ_b u_b p.1 p.2 < τ_hi ∧
        bdryPotential ρ_b u_b p.1 p.2 < initPotential ρ₀ u₀ p.1 p.2 :=
    ((continuous_fst.continuousAt.eventually (lt_mem_nhds hY_pos)).and
      ((continuous_snd.continuousAt.eventually (lt_mem_nhds hτ_hi2)).and
        (husc_nhds.and (hcont_at.eventually (lt_mem_nhds (sub_pos.mpr hGF)))))).mono
      fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, sub_pos.mp h4⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hgood_nhds
  let V : ℝ := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hY_lip := lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le
  let C_lip : ℝ := (Y t + V) / (t - τ_hi) + V + 1
  have hYV_nn : 0 ≤ (Y t + V) / (t - τ_hi) :=
    div_nonneg (add_nonneg hY_pos.le hV_nn) (sub_pos.mpr hτ_hi2).le
  have hC_pos : 0 < C_lip := by dsimp only [C_lip]; linarith
  let δ : ℝ := min (T - t) (min 1 (r / (2 * C_lip)))
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.2) (lt_min zero_lt_one (div_pos hr (by positivity)))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδT : t + δ ≤ T := by linarith [min_le_left (T - t) (min 1 (r / (2 * C_lip)))]
  have hCδ_lt : ((Y t + V) / (t - τ_hi) + V + 1) * δ < r := by
    have h1 : δ ≤ r / (2 * C_lip) := (min_le_right _ _).trans (min_le_right _ _)
    change C_lip * δ < r
    linarith [mul_le_mul_of_nonneg_left h1 hC_pos.le,
      mul_div_cancel₀ r (by positivity : 2 * C_lip ≠ 0), hr]
  have hY_dist : ∀ s ∈ Set.Icc t (t + δ), |Y s - Y t| ≤ V * δ := fun s hs ↦ by
    have h := hY_lip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hV_nn] at h
    have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    exact h.trans (mul_le_mul_of_nonneg_left hst hV_nn)
  have hY_ball : ∀ s ∈ Set.Icc t (t + δ),
      0 < Y s ∧ τ_hi < s ∧ tauMax ρ_b u_b (Y s) s < τ_hi ∧
        bdryPotential ρ_b u_b (Y s) s < initPotential ρ₀ u₀ (Y s) s := fun s hs ↦ by
    have hst : |s - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
    have hdist : dist (Y s, s) (Y t, t) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ((hY_dist s hs).trans_lt (by nlinarith [hδ, hYV_nn]))
        (hst.trans_lt (by nlinarith [hδ, hYV_nn, hV_nn]))
    exact hr_ball hdist
  refine ⟨δ, hδ, hδT, fun s₁ hs₁ s₂ hs₂ h12 ↦ ?_⟩
  rcases h12.eq_or_lt with rfl | h12_lt; · exact Subset.rfl
  have hs₁_gt : ξ < s₁ := ht_gt_ξ.trans_le hs₁.1
  have hs₂_gt : ξ < s₂ := hs₁_gt.trans h12_lt
  have hs₁_pos : 0 < s₁ := hξ.trans hs₁_gt
  obtain ⟨hy₁_pos, hτ₁_gt, _, hGF₁⟩ := hY_ball s₁ hs₁
  obtain ⟨hy₂_pos, _, hτ₂_lt, hGF₂⟩ := hY_ball s₂ hs₂
  let τL := tauMin ρ_b u_b (Y s₂) s₂
  let τU := tauMax ρ_b u_b (Y s₂) s₂
  have hτL0 : 0 ≤ τL :=
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le s₂
  have hτle : τL ≤ τU :=
    tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le s₂
  have hτ_lo := tauMin_le_param_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₂_gt hnot hy₂_pos hGF₂
  have hτ_hi' : ξ ≤ τU := by
    have h := tauMax_ge_of_pos_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hξ.trans hs₂_gt).le
      (by simpa [Y, bdryCharCurve_of_lt hs₂_gt] using hy₂_pos)
    change ξ ≤ tauMax ρ_b u_b (Y s₂) s₂
    simpa [Y, bdryCharCurve_of_lt hs₂_gt] using h
  have hL_ok : bdryPotential ρ_b u_b (((s₁ - τU) / (s₂ - τU)) * Y s₂) s₁ <
      initPotential ρ₀ u₀ (((s₁ - τU) / (s₂ - τU)) * Y s₂) s₁ := by
    let xτ : ℝ := ((s₁ - τU) / (s₂ - τU)) * Y s₂
    have hden_s : 0 < t - τ_hi := sub_pos.mpr hτ_hi2
    have hden2 : t - τ_hi ≤ s₂ - τU := by linarith [hs₂.1]
    have hden2_pos : 0 < s₂ - τU := hden_s.trans_le hden2
    have hY₂_ub : Y s₂ ≤ Y t + V := by
      linarith [(abs_le.mp (hY_dist s₂ hs₂)).2, mul_le_mul_of_nonneg_left hδ1 hV_nn]
    have hx_sub : xτ - Y s₂ = -(((s₂ - s₁) / (s₂ - τU)) * Y s₂) := by
      dsimp only [xτ]; field_simp [hden2_pos.ne']; ring
    have hdiff1 : |xτ - Y s₂| ≤ ((Y t + V) / (t - τ_hi)) * δ := by
      rw [hx_sub, abs_neg, abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr h12_lt.le),
        abs_of_pos hden2_pos, abs_of_pos hy₂_pos]
      calc ((s₂ - s₁) / (s₂ - τU)) * Y s₂
        _ ≤ (δ / (t - τ_hi)) * (Y t + V) := mul_le_mul
            (div_le_div₀ hδ.le (by linarith [hs₁.1, hs₂.2]) hden_s hden2)
            hY₂_ub hy₂_pos.le (div_nonneg hδ.le hden_s.le)
        _ = ((Y t + V) / (t - τ_hi)) * δ := by ring
    have hdiff_x : |xτ - Y t| ≤ ((Y t + V) / (t - τ_hi) + V) * δ :=
      (abs_sub_le _ (Y s₂) _).trans (by linarith [add_le_add hdiff1 (hY_dist s₂ hs₂)])
    have hdiff_t : |s₁ - t| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hs₁.1)]; linarith [hs₁.2]
    have hdist : dist (xτ, s₁) (Y t, t) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hdiff_x.trans_lt (by nlinarith [hδ]))
        (hdiff_t.trans_lt (by nlinarith [hδ, hYV_nn, hV_nn]))
    exact (hr_ball hdist).2.2.2
  have hxL_le := seg_le_bdryCharCurve_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hnot hs₁_gt h12_lt hy₂_pos.le hτ_hi'
    (hτ₂_lt.trans hτ₁_gt) hL_ok
  have hx₁_le := bdryCharCurve_le_seg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₁_gt h12_lt hy₂_pos.le hτ_lo
  have hmem₁₂ : (Y s₁, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (Y s₂) s₂ :=
    horiz_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b (Y s₂) s₂)
      ((mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hy₂_pos.le hGF₂).mpr ⟨τU, ⟨hτle, le_rfl⟩, bdry_seg_mem (hτ₂_lt.trans hτ₁_gt) h12_lt⟩)
      ((mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hy₂_pos.le hGF₂).mpr ⟨τL, ⟨le_rfl, hτle⟩, bdry_seg_mem (hτ_lo.trans_lt hs₁_gt) h12_lt⟩)
      ⟨hxL_le, hx₁_le⟩
  exact charTriangle_subset_of_mem_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₁_pos.le hy₂_pos.le hs₁_pos h12_lt.le hGF₁ hGF₂
    hmem₁₂

/-- Unconditional a.e. characteristic ODE `HasDerivAt (initCharCurve η) (velocity (X t) t) t` on
`(0, ∞)` whenever `(η, 0) ∉ exceptionalSet`. -/
theorem initCharCurve_ae_hasDerivAt {η : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (initCharCurve ρ₀ u₀ ρ_b u_b η)
        (velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) t := by
  have hi : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (1 / (n + 1 : ℝ)) (n + 2 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ht ↦ ?_, fun ⟨_, h1, _⟩ ↦ lt_trans (by positivity) h1⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt ht
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt t
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · have hle : (1 : ℝ) / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ 1 / (n₁ + 1 : ℝ) := by
        gcongr; exact le_max_left _ _
      exact hle.trans_lt hn₁
    · have hle : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) + 2 := by
        exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_add_right _ 2)
      exact hn₂.trans_le hle
  rw [hi, ae_restrict_iUnion_iff]; intro n
  let a : ℝ := 1 / (n + 1 : ℝ)
  have ha : 0 < a := by positivity
  have haT : a < (n + 2 : ℝ) := by
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 1) (by positivity)
    linarith
  exact ae_hasDerivAt_of_local_monotoneOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha haT
    (fun s _ ↦ initCharCurve_nonneg η s)
    ⟨_, (lipschitzWith_initCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η).lipschitzOnWith⟩
    (fun t ht hXt0 ↦ by
      have ht_pos : 0 < t := ha.trans ht.1
      have h := initPotential_le_bdryPotential_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht_pos.le
      rwa [← initCharCurve_of_pos η ht_pos, hXt0] at h)
    (fun t ht _ _ ↦ by
      have ht_pos : 0 < t := ha.trans ht.1
      have h := yMax_ge_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd η ht_pos.le
      rw [← initCharCurve_of_pos η ht_pos] at h
      exact Or.inl (hη.trans_le h).ne')
    (fun t ht hXt_pos hne ↦ by
      have ht_pos : 0 < t := ha.trans ht.1
      have hle := initPotential_le_bdryPotential_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht_pos.le
      rw [← initCharCurve_of_pos η ht_pos] at hle
      exact initCharCurve_local_monotoneOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη hnot ha ht hXt_pos (lt_of_le_of_ne hle hne))

/-- Unconditional a.e. characteristic ODE `HasDerivAt (bdryCharCurve ξ) (velocity (Y t) t) t` on
`(ξ, ∞)` whenever `0 < ξ` and `(0, ξ) ∉ exceptionalSet`. -/
theorem bdryCharCurve_ae_hasDerivAt {ξ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi ξ)),
      HasDerivAt (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ)
        (velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) t := by
  have hi : Set.Ioi ξ = ⋃ n : ℕ, Set.Ioo ξ (ξ + (n + 1 : ℝ)) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - ξ); ⟨n, ht, by linarith⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [hi, ae_restrict_iUnion_iff]; intro n
  exact ae_hasDerivAt_of_local_monotoneOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ (by linarith : ξ < ξ + (n + 1 : ℝ))
    (fun s _ ↦ bdryCharCurve_nonneg ξ s)
    ⟨_, (lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le).lipschitzOnWith⟩
    (fun t ht hYt0 ↦ by
      by_contra! hG
      have hpos := bdryCharLeft_pos_of_bdry_lt_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.1 hξ.le hG
      rw [← bdryCharCurve_of_lt ht.1, hYt0] at hpos
      exact lt_irrefl 0 hpos)
    (fun t ht hYt_pos _ ↦ by
      have ht_pos : 0 < t := hξ.trans ht.1
      have h := tauMax_ge_of_pos_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le
        (by simpa [bdryCharCurve_of_lt ht.1] using hYt_pos)
      rw [← bdryCharCurve_of_lt ht.1] at h
      exact Or.inr (hξ.trans_le h).ne')
    (fun t ht hYt_pos hne ↦ by
      have hle := (bdryPotential_le_initPotential_at_bdryCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.1 hξ.le).resolve_right
        hYt_pos.ne'
      exact bdryCharCurve_local_monotoneOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hnot le_rfl ht hYt_pos
        (lt_of_le_of_ne hle hne.symm))

end AlmostEverywhereODE

/-! ### 3. Conditional Global Nesting and Unconditional Uniqueness -/

section ConditionalNestingAndUniqueness

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Whenever `G(0, t) < F(0, t)` (`t > 0`), `initCharCurve ρ₀ u₀ ρ_b u_b η t > 0` for all `η`. -/
theorem initCharCurve_pos_of_bdry_lt (η : ℝ) {t : ℝ} (ht : 0 < t)
    (hG : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    0 < initCharCurve ρ₀ u₀ ρ_b u_b η t := by
  rw [initCharCurve_of_pos η ht, initCharRight_def]
  have hcont : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) 0 :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht.le⟩) 0 le_rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hcont.eventually (lt_mem_nhds (sub_pos.mpr hG))))
  refine lt_of_lt_of_le hδ (le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht.le) fun x hx ↦ ?_)
  rw [mem_initUpperSet_iff] at hx
  by_contra! hx_lt
  have hdist : dist x 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx.1]
  have hlt := sub_pos.mp (hball hdist hx.1.le)
  exact hlt.not_ge hx.2.1

/-- Whenever `0 ≤ ξ < t` and `G(0, t) < F(0, t)`, `bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t > 0`. -/
theorem bdryCharCurve_pos_of_bdry_lt {ξ t : ℝ} (hξ : 0 ≤ ξ) (hξt : ξ < t)
    (hG : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    0 < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
  rw [bdryCharCurve_of_lt hξt]
  exact bdryCharLeft_pos_of_bdry_lt_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξt hξ hG

private lemma initPotential_lt_along_init_ray_of_le {x₂ t₂ y₀ x' t' : ℝ} (hx₂ : 0 ≤ x₂)
    (hy₀ : y₀ ∈ initArgmin ρ₀ u₀ x₂ t₂)
    (hFG : initPotential ρ₀ u₀ x₂ t₂ ≤ bdryPotential ρ_b u_b x₂ t₂)
    (hseg : (x', t') ∈ segment ℝ (y₀, (0 : ℝ)) (x₂, t₂)) (_ht' : 0 < t') (htt : t' < t₂)
    (hy₀_pos : 0 < y₀) :
    initPotential ρ₀ u₀ x' t' < bdryPotential ρ_b u_b x' t' := by
  have hne : (x', t') ≠ (x₂, t₂) := fun h ↦ htt.ne (Prod.ext_iff.mp h).2
  rcases hseg with ⟨a, b, ha, hb, hab, hq⟩
  have hx'_eq : x' = a * y₀ + b * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht'_eq : t' = b * t₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have ha_pos : 0 < a := ha.lt_of_ne' fun h0 ↦ by
    have hb1 : b = 1 := by linarith
    rw [hb1, one_mul] at ht'_eq; linarith
  have hx'0 : 0 ≤ x' := by rw [hx'_eq]; positivity
  have hyMin' := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₀
    ⟨a, b, ha, hb, hab, hq⟩ hne
  have hy₀_neg : initPotentialFun ρ₀ u₀ y₀ y₀ 0 < 0 := by
    have hy0_eq := yMin_zero_time (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hy₀_pos.le
    have hval := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd y₀ 0
    rw [hy0_eq] at hval
    exact hval.trans_lt (initPotential_zero_time_neg hρ₀_meas hρ₀_pos hρ₀_bdd (u₀ := u₀) hy₀_pos)
  have hF_aff : initPotential ρ₀ u₀ x' t' =
      a * initPotentialFun ρ₀ u₀ y₀ y₀ 0 + b * initPotential ρ₀ u₀ x₂ t₂ := by
    rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t', hyMin',
      ← (mem_initArgmin_iff.mp hy₀).2,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀_pos.le x' t',
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀_pos.le y₀ 0,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₀_pos.le x₂ t₂, hx'_eq,
      ht'_eq]
    have hB₁ := congrArg (· * ∫ η in (0 : ℝ)..y₀, η * ρ₀ η) hab
    ring_nf at hB₁ ⊢; linarith
  have hτ'_mem := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'0 t'
  have hG_aff : bdryPotential ρ_b u_b x' t' =
      a * bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x' t') y₀ 0 +
        b * bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x' t') x₂ t₂ := by
    rw [← hτ'_mem.2, bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x' t',
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 y₀ 0,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x₂ t₂, hx'_eq, ht'_eq]
    have hB₂ := congrArg (· * ∫ η in (0 : ℝ)..tauMin ρ_b u_b x' t', η * ρ_b η * u_b η ^ 2) hab
    rw [hx'_eq, ht'_eq] at hB₂
    ring_nf at hB₂ ⊢; linarith
  have hG0 : 0 ≤ bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x' t') y₀ 0 := by
    have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₀_pos.le
      hτ'_mem.1 0
    rwa [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₀_pos.le]
      at hle
  have hG2 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ'_mem.1 t₂
  nlinarith [mul_neg_of_pos_of_neg ha_pos hy₀_neg, mul_nonneg ha hG0,
    mul_le_mul_of_nonneg_left hFG hb, mul_le_mul_of_nonneg_left hG2 hb]

private lemma bdryPotential_lt_along_bdry_ray_of_le {x₂ t₂ τ₀ x' t' : ℝ} (hx₂ : 0 < x₂)
    (hτ₀ : τ₀ ∈ bdryArgmin ρ_b u_b x₂ t₂)
    (hGF : bdryPotential ρ_b u_b x₂ t₂ ≤ initPotential ρ₀ u₀ x₂ t₂)
    (hseg : (x', t') ∈ segment ℝ (x₂, t₂) ((0 : ℝ), τ₀)) (hx' : 0 < x') (htt : t' < t₂)
    (_hτ₀_pos : 0 < τ₀) (hGlt0 : bdryPotential ρ_b u_b 0 τ₀ < initPotential ρ₀ u₀ 0 τ₀) :
    bdryPotential ρ_b u_b x' t' < initPotential ρ₀ u₀ x' t' := by
  have hne : (x', t') ≠ (x₂, t₂) := fun h ↦ htt.ne (Prod.ext_iff.mp h).2
  rcases hseg with ⟨a, b, ha, hb, hab, hq⟩
  have hx'_eq : x' = a * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht'_eq : t' = a * t₂ + b * τ₀ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have hb_pos : 0 < b := hb.lt_of_ne' fun h0 ↦ by
    have ha1 : a = 1 := by linarith
    rw [ha1, h0, one_mul, zero_mul, add_zero] at ht'_eq; linarith
  have hτMin' := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂.le
    hτ₀ ⟨a, b, ha, hb, hab, hq⟩ hne
  have hG_aff : bdryPotential ρ_b u_b x' t' =
      a * bdryPotential ρ_b u_b x₂ t₂ + b * bdryPotential ρ_b u_b 0 τ₀ := by
    rw [← bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'.le t',
      hτMin', ← hτ₀.2,
      bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₀.1,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 x' t',
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 x₂ t₂,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ₀.1 0 τ₀, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..τ₀, η * ρ_b η * u_b η ^ 2) hab]
  have hy'0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t'
  have hF_aff : initPotential ρ₀ u₀ x' t' =
      a * initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x' t') x₂ t₂ +
        b * initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x' t') 0 τ₀ := by
    rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x' t',
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 x' t',
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 x₂ t₂,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy'0 0 τ₀, hx'_eq, ht'_eq]
    have hB := congrArg (· * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x' t', η * ρ₀ η) hab
    rw [hx'_eq, ht'_eq] at hB
    ring_nf at hB ⊢; linarith
  have hF2 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy'0 x₂ t₂
  have hF0 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy'0 0 τ₀
  nlinarith [mul_le_mul_of_nonneg_left hGF ha, mul_lt_mul_of_pos_left hGlt0 hb_pos,
    mul_le_mul_of_nonneg_left hF2 ha, mul_le_mul_of_nonneg_left hF0 hb]

/-- Conditional global triangle monotonicity along `initCharCurve η` on `[0, ∞)` whenever
`0 < η`, `(η, 0) ∉ exceptionalSet`, and `∀ τ > 0, G(0, τ) < F(0, τ)`. -/
theorem monotoneOn_charTriangle_initCharCurve_of_bdry_lt {η : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    (hbd0 : ∀ τ > 0, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
      (Set.Ici 0) := by
  let X := initCharCurve ρ₀ u₀ ρ_b u_b η
  intro s₁ hs₁ s₂ hs₂ h12
  rcases h12.eq_or_lt with rfl | h12_lt; · exact Subset.rfl
  have hs₂_pos : 0 < s₂ := lt_of_le_of_lt hs₁ h12_lt
  have hx₂_pos := initCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η hs₂_pos (hbd0 s₂ hs₂_pos)
  have hFG₂ : initPotential ρ₀ u₀ (X s₂) s₂ ≤ bdryPotential ρ_b u_b (X s₂) s₂ := by
    have h := initPotential_le_bdryPotential_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η hs₂_pos.le
    simpa [X, initCharCurve_of_pos η hs₂_pos] using h
  have hy₂_ge : η ≤ yMax ρ₀ u₀ (X s₂) s₂ := by
    have h := yMax_ge_at_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd η hs₂_pos.le
    simpa [X, initCharCurve_of_pos η hs₂_pos] using h
  rcases (Set.mem_Ici.mp hs₁).eq_or_lt with rfl | hs₁_pos
  · have hX0 : X 0 = η := by simp [X, hη.le]
    have hF0 : initPotential ρ₀ u₀ η 0 < bdryPotential ρ_b u_b η 0 := by
      rw [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη.le]
      exact initPotential_zero_time_neg hρ₀_meas hρ₀_pos hρ₀_bdd (u₀ := u₀) hη
    have hΔ0 : charTriangle ρ₀ u₀ ρ_b u_b (X 0) 0 = {(η, 0)} := by
      rw [hX0, charTriangle_of_init_lt_pos hη.ne' hF0,
        yMin_zero_time (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hη.le,
        yMax_zero_time (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hη.le]
      simp [convexHull_singleton]
    dsimp only; rw [hΔ0, Set.singleton_subset_iff]
    rcases hFG₂.lt_or_eq with hFlt₂ | hFeq₂
    · have hy_lo := yMin_le_param_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂_pos hnot hη hx₂_pos hFlt₂
      exact (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hx₂_pos.ne' hFlt₂).mpr ⟨η, ⟨hy_lo, hy₂_ge⟩, left_mem_segment ℝ _ _⟩
    · exact (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le hs₂_pos hFeq₂).mpr
        (Or.inl ⟨η, ⟨hη.le, hy₂_ge⟩, left_mem_segment ℝ _ _⟩)
  have hx₁_pos := initCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η hs₁_pos (hbd0 s₁ hs₁_pos)
  let c : ℝ := s₁ / s₂
  have hc_pos : 0 < c := div_pos hs₁_pos hs₂_pos
  have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one hs₂_pos).mpr h12_lt)
  have hct : c * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂_pos.ne'
  let yR := yMax ρ₀ u₀ (X s₂) s₂
  have hyR_pos : 0 < yR := hη.trans_le hy₂_ge
  let xR : ℝ := (1 - c) * yR + c * X s₂
  have hxR_pos : 0 < xR := by dsimp only [xR]; nlinarith [mul_pos hc_pos hx₂_pos]
  have hxR_seg : (xR, s₁) ∈ segment ℝ (yR, (0 : ℝ)) (X s₂, s₂) :=
    ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
      ext <;> simp [Prod.smul_mk, smul_eq_mul, xR, hct]⟩
  have hFG_R := initPotential_lt_along_init_ray_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le
    (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s₂) s₂) hFG₂
    hxR_seg hs₁_pos h12_lt hyR_pos
  have hx₁_le := initCharCurve_le_seg_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη hnot hs₁_pos h12_lt hy₂_ge hxR_pos hFG_R
  have hR_mem : (xR, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂ := by
    rcases hFG₂.lt_or_eq with hFlt₂ | hFeq₂
    · exact (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hx₂_pos.ne' hFlt₂).mpr ⟨yR, ⟨yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _,
          le_rfl⟩, hxR_seg⟩
    · exact (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le hs₂_pos hFeq₂).mpr
        (Or.inl ⟨yR, ⟨hyR_pos.le, le_rfl⟩, hxR_seg⟩)
  have hL_pair : ∃ xL ≤ X s₁, (xL, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂ := by
    rcases hFG₂.lt_or_eq with hFlt₂ | hFeq₂
    · let yL := yMin ρ₀ u₀ (X s₂) s₂
      let xL : ℝ := (1 - c) * yL + c * X s₂
      have hy_lo := yMin_le_param_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂_pos hnot hη hx₂_pos hFlt₂
      have hxL_seg : (xL, s₁) ∈ segment ℝ (yL, (0 : ℝ)) (X s₂, s₂) :=
        ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
          ext <;> simp [Prod.smul_mk, smul_eq_mul, xL, hct]⟩
      have hxL_le := seg_le_initCharCurve (η := η) hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos h12_lt hy_lo
      exact ⟨xL, hxL_le, (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hx₂_pos.ne' hFlt₂).mpr ⟨yL, ⟨le_rfl, yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd _ _⟩, hxL_seg⟩⟩
    · let τU := tauMax ρ_b u_b (X s₂) s₂
      have hτU0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le s₂
      rcases le_or_gt s₁ τU with htle | htgt
      · refine ⟨0, hx₁_pos.le, (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le hs₂_pos
          hFeq₂).mpr (Or.inr ⟨s₁, ⟨hs₁_pos.le, htle⟩, right_mem_segment ℝ _ _⟩)⟩
      · let xL : ℝ := ((s₁ - τU) / (s₂ - τU)) * X s₂
        have hxL_pos : 0 < xL := mul_pos (div_pos (sub_pos.mpr htgt)
          (sub_pos.mpr (htgt.trans h12_lt))) hx₂_pos
        have hxL_seg : (xL, s₁) ∈ segment ℝ (X s₂, s₂) ((0 : ℝ), τU) := bdry_seg_mem htgt h12_lt
        have hxL_le : xL ≤ X s₁ := by
          by_contra! hlt
          rw [show X s₁ = initCharRight ρ₀ u₀ ρ_b u_b η s₁ from
            initCharCurve_of_pos η hs₁_pos] at hlt
          have hmemU := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos.le hlt
          rw [mem_initUpperSet_iff] at hmemU
          rcases hτU0.eq_or_lt with hτ0 | hτ_pos
          · have hτ0' : tauMax ρ_b u_b (X s₂) s₂ = 0 := hτ0.symm
            have hG0 : bdryPotential ρ_b u_b (X s₂) s₂ = 0 := by
              rw [← bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hx₂_pos.le s₂, hτ0', bdryPotentialFun_zero]
            have hxL0_seg : (xL, s₁) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (X s₂, s₂) := by
              have h := hxL_seg
              change (xL, s₁) ∈ segment ℝ (X s₂, s₂) ((0 : ℝ), tauMax ρ_b u_b (X s₂) s₂) at h
              rwa [hτ0', segment_symm] at h
            have hym := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              ⟨le_rfl, (initPotentialFun_zero _ _ _ _).trans (hFeq₂.trans hG0).symm⟩
              hxL0_seg (fun h ↦ h12_lt.ne (Prod.ext_iff.mp h).2)
            linarith [hmemU.2.2]
          · have hGL_lt := bdryPotential_lt_along_bdry_ray_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
              hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos
              (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hx₂_pos.le s₂) hFeq₂.symm.le hxL_seg hxL_pos h12_lt hτ_pos (hbd0 τU hτ_pos)
            exact hGL_lt.not_ge hmemU.2.1
        exact ⟨xL, hxL_le, (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos.le hs₂_pos hFeq₂).mpr
          (Or.inr ⟨τU, ⟨hτU0, le_rfl⟩, hxL_seg⟩)⟩
  obtain ⟨xL, hxL_le, hL_mem⟩ := hL_pair
  have hmem₁₂ := horiz_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂) hL_mem hR_mem
    ⟨hxL_le, hx₁_le⟩
  exact charTriangle_subset_of_mem_of_bdry_le_init_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁_pos hx₂_pos.le hs₁_pos h12_lt.le
    (fun τ hτ ↦ (hbd0 τ hτ.1).le) hmem₁₂

/-- Conditional global triangle monotonicity along `bdryCharCurve ξ` on `[ξ, ∞)` whenever
`0 < ξ`, `(0, ξ) ∉ exceptionalSet`, and `∀ τ > 0, G(0, τ) < F(0, τ)`. -/
theorem monotoneOn_charTriangle_bdryCharCurve_of_bdry_lt {ξ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    (hbd0 : ∀ τ > 0, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      (Set.Ici ξ) := by
  let Y := bdryCharCurve ρ₀ u₀ ρ_b u_b ξ
  intro s₁ hs₁ s₂ hs₂ h12
  rcases h12.eq_or_lt with rfl | h12_lt; · exact Subset.rfl
  have hs₂_gt : ξ < s₂ := lt_of_le_of_lt hs₁ h12_lt
  have hs₂_pos : 0 < s₂ := hξ.trans hs₂_gt
  have hy₂_pos := bdryCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le hs₂_gt (hbd0 s₂ hs₂_pos)
  have hGF₂ : bdryPotential ρ_b u_b (Y s₂) s₂ ≤ initPotential ρ₀ u₀ (Y s₂) s₂ :=
    (bdryPotential_le_initPotential_at_bdryCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂_gt hξ.le).resolve_right hy₂_pos.ne'
  have hτ₂_ge : ξ ≤ tauMax ρ_b u_b (Y s₂) s₂ := by
    have h := tauMax_ge_of_pos_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₂_pos.le
      (by simpa [Y, bdryCharCurve_of_lt hs₂_gt] using hy₂_pos)
    change ξ ≤ tauMax ρ_b u_b (Y s₂) s₂
    simpa [Y, bdryCharCurve_of_lt hs₂_gt] using h
  rcases (Set.mem_Ici.mp hs₁).eq_or_lt with rfl | hs₁_gt
  · have hΔξ : charTriangle ρ₀ u₀ ρ_b u_b (Y ξ) ξ = {(0, ξ)} := by
      rw [show Y ξ = 0 from bdryCharCurve_self _ _ _ _ ξ,
        charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le
          (hbd0 ξ hξ)]
    dsimp only; rw [hΔξ, Set.singleton_subset_iff]
    rcases hGF₂.lt_or_eq with hGlt₂ | hGeq₂
    · have hτ_lo := tauMin_le_param_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₂_gt hnot hy₂_pos hGlt₂
      exact (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hy₂_pos.le hGlt₂).mpr ⟨ξ, ⟨hτ_lo, hτ₂_ge⟩, right_mem_segment ℝ _ _⟩
    · exact (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le hs₂_pos hGeq₂.symm).mpr
        (Or.inr ⟨ξ, ⟨hξ.le, hτ₂_ge⟩, right_mem_segment ℝ _ _⟩)
  have hs₁_pos : 0 < s₁ := hξ.trans hs₁_gt
  have hy₁_pos := bdryCharCurve_pos_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ.le hs₁_gt (hbd0 s₁ hs₁_pos)
  let τU := tauMax ρ_b u_b (Y s₂) s₂
  have hτU_pos : 0 < τU := hξ.trans_le hτ₂_ge
  have hτU_lt_s₂ := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos hs₂_pos
  have hL_pair : ∃ xL ≤ Y s₁, (xL, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (Y s₂) s₂ := by
    rcases le_or_gt s₁ τU with htle | htgt
    · refine ⟨0, hy₁_pos.le, ?_⟩
      rcases hGF₂.lt_or_eq with hGlt₂ | hGeq₂
      · have hτ_lo := tauMin_le_param_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₂_gt hnot hy₂_pos hGlt₂
        exact (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hy₂_pos.le hGlt₂).mpr ⟨s₁, ⟨hτ_lo.trans hs₁_gt.le, htle⟩, right_mem_segment ℝ _ _⟩
      · exact (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le hs₂_pos hGeq₂.symm).mpr
          (Or.inr ⟨s₁, ⟨hs₁_pos.le, htle⟩, right_mem_segment ℝ _ _⟩)
    · let xL : ℝ := ((s₁ - τU) / (s₂ - τU)) * Y s₂
      have hxL_pos : 0 < xL := mul_pos (div_pos (sub_pos.mpr htgt)
        (sub_pos.mpr hτU_lt_s₂)) hy₂_pos
      have hxL_seg : (xL, s₁) ∈ segment ℝ (Y s₂, s₂) ((0 : ℝ), τU) := bdry_seg_mem htgt h12_lt
      have hGL_lt := bdryPotential_lt_along_bdry_ray_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos
        (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le s₂)
        hGF₂ hxL_seg hxL_pos h12_lt hτU_pos (hbd0 τU hτU_pos)
      have hxL_le := seg_le_bdryCharCurve_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hnot hs₁_gt h12_lt hy₂_pos.le
        hτ₂_ge htgt hGL_lt
      refine ⟨xL, hxL_le, ?_⟩
      rcases hGF₂.lt_or_eq with hGlt₂ | hGeq₂
      · exact (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hy₂_pos.le hGlt₂).mpr ⟨τU, ⟨tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd hy₂_pos.le s₂, le_rfl⟩, hxL_seg⟩
      · exact (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le hs₂_pos hGeq₂.symm).mpr
          (Or.inr ⟨τU, ⟨hτU_pos.le, le_rfl⟩, hxL_seg⟩)
  have hR_pair : ∃ xR, Y s₁ ≤ xR ∧ (xR, s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (Y s₂) s₂ := by
    rcases hGF₂.lt_or_eq with hGlt₂ | hGeq₂
    · let τL := tauMin ρ_b u_b (Y s₂) s₂
      have hτ_lo := tauMin_le_param_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₂_gt hnot hy₂_pos hGlt₂
      have hy₁_le := bdryCharCurve_le_seg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hs₁_gt h12_lt hy₂_pos.le hτ_lo
      exact ⟨_, hy₁_le, (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos
        hρb_bdd hub_bdd hy₂_pos.le hGlt₂).mpr ⟨τL, ⟨le_rfl, tauMin_le_tauMax hρb_meas hub_meas
          hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le s₂⟩,
          bdry_seg_mem (hτ_lo.trans_lt hs₁_gt) h12_lt⟩⟩
    · let yR := yMax ρ₀ u₀ (Y s₂) s₂
      have hyR0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (Y s₂) s₂
      let c : ℝ := s₁ / s₂
      have hc_pos : 0 < c := div_pos hs₁_pos hs₂_pos
      have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one hs₂_pos).mpr h12_lt)
      have hct : c * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂_pos.ne'
      let xR : ℝ := (1 - c) * yR + c * Y s₂
      have hxR_pos : 0 < xR := by dsimp only [xR]; nlinarith [mul_pos hc_pos hy₂_pos]
      have hxR_seg : (xR, s₁) ∈ segment ℝ (yR, (0 : ℝ)) (Y s₂, s₂) :=
        ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
          ext <;> simp [Prod.smul_mk, smul_eq_mul, xR, hct]⟩
      have hy₁_le : Y s₁ ≤ xR := by
        by_contra! hlt
        rw [show Y s₁ = bdryCharLeft ρ₀ u₀ ρ_b u_b ξ s₁ from bdryCharCurve_of_lt hs₁_gt] at hlt
        have hmemL := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs₁_pos.le hxR_pos.le hlt
        rw [mem_bdryLowerSet_iff] at hmemL
        rcases hyR0.eq_or_lt with hy0 | hy_pos
        · have hy0' : yMax ρ₀ u₀ (Y s₂) s₂ = 0 := hy0.symm
          have hF0 : initPotential ρ₀ u₀ (Y s₂) s₂ = 0 := by
            rw [← initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (Y s₂) s₂,
              hy0', initPotentialFun_zero]
          have hxR0_seg : (xR, s₁) ∈ segment ℝ (Y s₂, s₂) ((0 : ℝ), (0 : ℝ)) := by
            have h := hxR_seg
            change (xR, s₁) ∈ segment ℝ (yMax ρ₀ u₀ (Y s₂) s₂, (0 : ℝ)) (Y s₂, s₂) at h
            rwa [hy0', segment_symm] at h
          have hτm := tauMin_eq_along_segment hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
            hy₂_pos.le ⟨le_rfl, (bdryPotentialFun_zero _ _ _ _).trans (hGeq₂.trans hF0).symm⟩
            hxR0_seg (fun h ↦ h12_lt.ne (Prod.ext_iff.mp h).2)
          linarith [hmemL.2.2]
        · have hFR_lt := initPotential_lt_along_init_ray_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le
            (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (Y s₂) s₂) hGeq₂.symm.le
            hxR_seg hs₁_pos h12_lt hy_pos
          exact hFR_lt.not_ge hmemL.2.1
      exact ⟨xR, hy₁_le, (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₂_pos.le hs₂_pos hGeq₂.symm).mpr
        (Or.inl ⟨yR, ⟨hyR0, le_rfl⟩, hxR_seg⟩)⟩
  obtain ⟨xL, hxL_le, hL_mem⟩ := hL_pair
  obtain ⟨xR, hx₁_le, hR_mem⟩ := hR_pair
  have hmem₁₂ := horiz_mem_of_convex (convex_charTriangle ρ₀ u₀ ρ_b u_b (Y s₂) s₂) hL_mem hR_mem
    ⟨hxL_le, hx₁_le⟩
  exact charTriangle_subset_of_mem_of_bdry_le_init_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy₁_pos hy₂_pos.le hs₁_pos h12_lt.le
    (fun τ hτ ↦ (hbd0 τ hτ.1).le) hmem₁₂

/-- When `u₀ ≥ 0` on `[0, ∞)` and `(η, 0) ∉ exceptionalSet` (`η > 0`), characteristic triangles
are globally monotone along `initCharCurve η` on `[0, ∞)`. -/
theorem monotoneOn_charTriangle_initCharCurve_of_u₀_nonneg {η : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    (hu₀_nonneg : ∀ y ≥ 0, 0 ≤ u₀ y) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t)
      (Set.Ici 0) :=
  monotoneOn_charTriangle_initCharCurve_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hη hnot fun _ hτ ↦
      bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_nonneg hτ

/-- When `u₀ ≥ 0` on `[0, ∞)` and `(0, ξ) ∉ exceptionalSet` (`ξ > 0`), characteristic triangles
are globally monotone along `bdryCharCurve ξ` on `[ξ, ∞)`. -/
theorem monotoneOn_charTriangle_bdryCharCurve_of_u₀_nonneg {ξ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    (hu₀_nonneg : ∀ y ≥ 0, 0 ≤ u₀ y) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t)
      (Set.Ici ξ) :=
  monotoneOn_charTriangle_bdryCharCurve_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hξ hnot fun _ hτ ↦
      bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_nonneg hτ

/-- Unconditional uniqueness of initial monotone-triangle extensions (`lem:contcurves` `(i)`):
if `X 0 = η > 0`, `(η, 0) ∉ exceptionalSet`, `X t ≥ 0`, and `t ↦ Δ(X t, t)` is monotone on
`[0, ∞)`, then `X t = initCharCurve ρ₀ u₀ ρ_b u_b η t` for all `t ≥ 0`. -/
theorem eq_initCharCurve_of_monotoneOn_charTriangle {η : ℝ} (hη : 0 < η)
    (hnot : (η, (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    {X : ℝ → ℝ} (hX0 : X 0 = η) (hX_nn : ∀ t ≥ 0, 0 ≤ X t)
    (hmono : MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    X t = initCharCurve ρ₀ u₀ ρ_b u_b η t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [initCharCurve_zero, max_eq_right hη.le] using hX0
  rw [initCharCurve_of_pos η ht_pos]
  let x := X t
  have hx0 : 0 ≤ x := hX_nn t ht
  have hmem : (η, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b x t := by
    have h := hmono Set.self_mem_Ici ht ht (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X 0) 0)
    rwa [hX0] at h
  have hno_bdry : ∀ τ₀ ≥ 0, (η, (0 : ℝ)) ∉ segment ℝ (x, t) ((0 : ℝ), τ₀) :=
    fun τ₀ hτ₀ ⟨u, v, hu, hv, huv, hq⟩ ↦ by
      have hx_eq := (Prod.ext_iff.mp hq).1
      have ht_eq := (Prod.ext_iff.mp hq).2
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
        add_zero] at hx_eq ht_eq
      have hu0 : u = 0 := le_antisymm (le_of_not_gt fun hu_pos ↦ by
        nlinarith [mul_pos hu_pos ht_pos, mul_nonneg hv hτ₀]) hu
      rw [hu0, zero_mul] at hx_eq
      linarith
  have hseg_y : ∀ {y₀ : ℝ}, (η, (0 : ℝ)) ∈ segment ℝ (y₀, (0 : ℝ)) (x, t) → η = y₀ :=
    fun {y₀} ⟨u, v, hu, hv, huv, hq⟩ ↦ by
      have hx_eq := (Prod.ext_iff.mp hq).1
      have ht_eq := (Prod.ext_iff.mp hq).2
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
        zero_add] at hx_eq ht_eq
      have hv0 : v = 0 := le_antisymm (le_of_not_gt fun hv_pos ↦ by
        nlinarith [mul_pos hv_pos ht_pos]) hv
      have hu1 : u = 1 := by linarith
      rw [hu1, hv0, one_mul, zero_mul, add_zero] at hx_eq
      exact hx_eq.symm
  have hFG_le : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t := by
    by_contra! hG
    obtain ⟨τ₀, hτ₀, hseg⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos hub_pos
      hρb_bdd hub_bdd hx0 hG).mp hmem
    have hτ₀0 :=
      (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 t).trans hτ₀.1
    exact hno_bdry τ₀ hτ₀0 hseg
  have hη_le_yMax : η ≤ yMax ρ₀ u₀ x t := by
    rcases hFG_le.lt_or_eq with hFlt | hFeq
    · rcases hx0.eq_or_lt with hx0' | hx_pos
      · have hmem' : (η, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b 0 t := hx0' ▸ hmem
        have hFlt' : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t := hx0' ▸ hFlt
        obtain ⟨y₀, hy₀, hseg⟩ := (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hFlt').mp hmem'
        have hseg' : (η, (0 : ℝ)) ∈ segment ℝ (y₀, (0 : ℝ)) (x, t) := by rwa [← hx0']
        rw [← hx0']
        exact (hseg_y hseg').symm ▸ hy₀.2
      · obtain ⟨y₀, hy₀, hseg⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hx_pos.ne' hFlt).mp hmem
        exact (hseg_y hseg).symm ▸ hy₀.2
    · rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0 ht_pos hFeq).mp hmem with
        ⟨y₀, hy₀, hseg⟩ | ⟨τ₀, hτ₀, hseg⟩
      · exact (hseg_y hseg).symm ▸ hy₀.2
      · exact False.elim (hno_bdry τ₀ hτ₀.1 hseg)
  let L := initCharLeft ρ₀ u₀ ρ_b u_b η t
  let R := initCharRight ρ₀ u₀ ρ_b u_b η t
  have hLR : L = R := initCharLeft_eq_initCharRight_of_notMem hη ht_pos hnot
  change x = R
  refine le_antisymm ?_ ?_
  · by_contra! hRx
    let x' := (R + x) / 2
    have hR0 : 0 ≤ R := initCharRight_nonneg η t
    have hx'_pos : 0 < x' := by dsimp only [x']; linarith
    have hx'x : x' < x := by dsimp only [x']; linarith
    have hRx' : R < x' := by dsimp only [x']; linarith
    have hx'_mem := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hRx'
    rw [mem_initUpperSet_iff] at hx'_mem
    rcases hFG_le.lt_or_eq with hFlt | hFeq
    · have hy_le : yMin ρ₀ u₀ x t ≤ η := by
        rcases hx0.eq_or_lt with hx0' | hx_pos
        · exfalso; linarith
        · obtain ⟨y₀, hy₀, hseg⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas
            hρ₀_pos hρ₀_bdd hu₀_bdd hx_pos.ne' hFlt).mp hmem
          exact (hseg_y hseg).symm ▸ hy₀.1
      have hy_mono := monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx'x.le
      linarith [hx'_mem.2.2]
    · have hF_mono := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
        hx'x.le
      have hG_mono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd t hx'_pos.le hx0 hx'x.le
      have hx'_memE : x' ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr
          ⟨hx'_pos.le, le_antisymm hx'_mem.2.1 (hG_mono.trans (hFeq.symm.trans_le hF_mono))⟩
      have hx_memE : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hx0, hFeq⟩
      have hneE : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hx_memE⟩
      have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hneE
      have hx'_Icc : x' ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hx'_memE
      have hx_Icc : x ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hx_memE
      have hint_ne : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
        (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le).mpr
          ⟨hneE, hx'_Icc.1.trans_lt (hx'x.trans_le hx_Icc.2)⟩
      have hy'_zero := (yMin_equalRight_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos hint_ne).2 x' hx'_memE
      linarith [hx'_mem.2.2]
  · rw [← hLR]
    by_contra! hxL
    let x' := (x + L) / 2
    have hx'_pos : 0 < x' := by dsimp only [x']; linarith
    have hxx' : x < x' := by dsimp only [x']; linarith
    have hx'L : x' < L := by dsimp only [x']; linarith
    have hx'_mem := mem_initLowerSet_of_lt_initCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hx'_pos hx'L
    rw [mem_initLowerSet_iff] at hx'_mem
    have hy_lt := yMax_le_yMin_of_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hxx' t
    rcases hx'_mem.2 with hGF' | hy_mem
    · have hF_mono := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
        hxx'.le
      have hG_mono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd t hx0 hx'_pos.le hxx'.le
      linarith
    · linarith

end ConditionalNestingAndUniqueness

end Papers.arxiv_2104_10537
