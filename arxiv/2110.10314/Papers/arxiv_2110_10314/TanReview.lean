module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar and Hailiang Liu,
"Global dynamics of the Euler-alignment system with weakly singular kernel",
arXiv:2110.10314 (v1), https://arxiv.org/abs/2110.10314.
Original paper copyright (c) 2021 Manas Bhatnagar and Hailiang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.EulerAlignment.Characteristics
public import PaperLib.Analysis.PDE.EulerAlignment.Defs
public import Papers.arxiv_2110_10314.AprioriBounds

import PaperLib.Analysis.PDE.EulerAlignment.Conservation
import PaperLib.Analysis.PDE.EulerAlignment.RiccatiBarriers
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Section 2 Review of Characteristic ODEs, Tan's Nonlinear Maximum Principle, and Remark 1.3

Formalization of the Section 2 characteristic identities (`eqs. (2.2)–(2.6)` ``,
``, ``), C. Tan's nonlinear maximum principle (``,
`(ψ * f)(x_*) ≤ C₁ f(x_*)^s`) and maximum-point density differential inequality
`∂_t ρ(t, x_*) ≤ -C₀ ρ(t, x_*)^2 + C₁ ρ(t, x_*)^{1+s}`, together with the borderline `0 ≤ inf G₀`
bounded-kernel recovery of Carrillo–Choi–Tadmor–Tan (`Remark 1.3`) for `arXiv:2110.10314v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10314.flux_le_max_of_memLp_top_of_flux_nonneg`
* `Papers.arxiv_2110_10314.flux_along_alignCharFlow_eq_div_mul_periodic`,
  `Papers.arxiv_2110_10314.hasDerivWithinAt_density_riccati_periodic`,
  `Papers.arxiv_2110_10314.flux_along_alignCharFlow_le_max_of_conv_le`
* `Papers.arxiv_2110_10314.tanNonlinearMaxConst`,
  `Papers.arxiv_2110_10314.torusConv_le_rpow_at_max_of_kernel_le`,
  `Papers.arxiv_2110_10314.hasDerivWithinAt_density_at_max_le_rpow`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`):
  * Section 1, Remark 1.3 (lines 212–218): borderline subcritical threshold `0 ≤ inf_x G(0, x)`
    for bounded kernels (`\cite{CCTT16}`), yielding
    `0 ≤ G(t, x) ≤ max (⨆ y, G₀ y) (M * ‖ψ‖_{L^∞})`.
  * Section 2 (``, lines 277–326): characteristic system ``,
    invariant ratio `G = (ρ / ρ₀) G₀` for `ρ₀ > 0`, characteristic Riccati ODE ``,
    flux barrier ``, nonlinear maximum principle `(ψ * f)(x_*) ≤ C₁ f^s(x_*)` under
    ``, and maximum-point differential inequality
    `∂_t ρ(t, x_*) ≤ -C₀ ρ^2(t, x_*) + C₁ ρ^{1+s}(t, x_*)` (line 324).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory PDE.EulerAlignment Set
open scoped ENNReal Topology

/-! ### Part 1. Borderline `0 ≤ inf G₀` bounded-kernel recovery (`Remark 1.3`) -/

section BorderlineCCTT

private lemma continuous_slice_of_contDiffOn' {f : ℝ × ℝ → ℝ} {T : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun x : ℝ ↦ f (t, x)) :=
  continuousOn_univ.mp
    (hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y _ ↦ ⟨ht, mem_univ y⟩)

/-- **Remark 1.3 (Borderline CCTT16 Bound)**: for an a.e. nonnegative bounded kernel
`ψ ∈ L^∞(𝕋)` (`MemLp ψ ∞ volume`) and a classical `1`-periodic effective-flux solution on `[0, T]`
with `0 ≤ ρ₀` and `0 ≤ G₀` (covering the borderline case `⨅ x, G₀ x = 0` where `C₀ = 0`),
`0 ≤ G(t, x) ≤ max (⨆ y, G₀ y) (M * lpNorm ψ ∞ volume)` on `[0, T] × ℝ`. -/
theorem flux_le_max_of_memLp_top_of_flux_nonneg {ψ : UnitAddCircle → ℝ}
    (hψ_top : MemLp ψ ∞ (volume : Measure UnitAddCircle))
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ G (t, x) ∧
      G (t, x) ≤
        max (⨆ y : ℝ, G₀ y)
          ((∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
            lpNorm ψ ∞ (volume : Measure UnitAddCircle)) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, hρ_cd, _, hG_cd, hper, hinit, _⟩
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hG₀_cont : Continuous G₀ :=
    hG₀_eq ▸ continuous_slice_of_contDiffOn' hG_cd (left_mem_Icc.mpr hT.le)
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 (left_mem_Icc.mpr hT.le)).2.2
  have hG₀_bdd : BddAbove (range G₀) := bddAbove_range_of_continuous_periodic hG₀_cont hG₀_per
  set M : ℝ := ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hρ₀_nn y
  set γ : ℝ := M * lpNorm ψ ∞ (volume : Measure UnitAddCircle)
  have hγ_nn : 0 ≤ γ := mul_nonneg hM_nn lpNorm_nonneg
  have hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ := fun t ht x ↦ by
    have hle := torusConv_le_lpNorm_top_mul_mass hψ_top (continuous_slice_of_contDiffOn' hρ_cd ht)
      (hper t ht).1 (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht)
      (periodicMass_const_of_isClassicalPeriodicEffectiveSolOn hsol ht) x
    simpa only [γ, mul_comm] using hle
  have hbar := (flux_le_max_of_conv_le_periodic hsol hγ_nn hG₀_nn (le_ciSup hG₀_bdd) hconv).2
  have hG_nn := flux_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hG₀_nn
  exact fun t ht x ↦ ⟨hG_nn t ht x, (le_abs_self _).trans (hbar t ht x)⟩

end BorderlineCCTT

/-! ### Part 2. Section 2 characteristic identities (`eqs. (2.2)–(2.4)`) -/

section CharacteristicIdentities

/-- **Section 2 invariant ratio** (`main.tex` line 293): along the characteristic path
`X(t) = alignCharFlow u T x₀ t` starting from `x₀` with `0 < ρ₀ x₀`,
`G(t, X(t)) = (ρ(t, X(t)) / ρ₀ x₀) * G₀ x₀`. -/
theorem flux_along_alignCharFlow_eq_div_mul_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    G (t, alignCharFlow u T x₀ t) =
      (ρ (t, alignCharFlow u T x₀ t) / ρ₀ x₀) * G₀ x₀ := by
  rw [density_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht,
    flux_along_alignCharFlow_eq_mul_exp_periodic hsol x₀ ht,
    mul_div_cancel_left₀ _ hx₀.ne']
  ring

/-- **Section 2 characteristic Riccati ODE** (`eq. (2.3)` ``): along the characteristic
path `X(t) = alignCharFlow u T x₀ t` with `0 < ρ₀ x₀`,
`d/dt ρ(t, X(t)) = -(G₀ x₀ / ρ₀ x₀) * ρ(t, X(t))^2 + ρ(t, X(t)) * (ψ * ρ)(t, X(t))`. -/
theorem hasDerivWithinAt_density_riccati_periodic {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    {x₀ : ℝ} (hx₀ : 0 < ρ₀ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ ρ (τ, alignCharFlow u T x₀ τ))
      (-(G₀ x₀ / ρ₀ x₀) * ρ (t, alignCharFlow u T x₀ t) ^ 2 +
        ρ (t, alignCharFlow u T x₀ t) *
          torusConv ψ (fun y ↦ ρ (t, y)) (alignCharFlow u T x₀ t))
      (Icc 0 T) t := by
  have hd := hasDerivWithinAt_density_along_alignCharFlow_periodic hsol x₀ ht
  have hG := flux_along_alignCharFlow_eq_div_mul_periodic hsol hx₀ ht
  convert hd using 1
  rw [hG]; ring

/-- **Section 2 characteristic flux barrier** (`eq. (2.4)` ``): if `0 ≤ G₀` and
`ψ * ρ ≤ γ` (`0 ≤ γ`) on `[0, T] × ℝ`, then `0 ≤ G(t, X(t)) ≤ max (G₀ x₀) γ`. -/
theorem flux_along_alignCharFlow_le_max_of_conv_le {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T γ : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hγ : 0 ≤ γ) (hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x)
    (hconv : ∀ t ∈ Icc 0 T, ∀ x : ℝ, torusConv ψ (fun y ↦ ρ (t, y)) x ≤ γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    0 ≤ G (t, alignCharFlow u T x₀ t) ∧ G (t, alignCharFlow u T x₀ t) ≤ max (G₀ x₀) γ := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with ⟨hT, _, _, hG_cd, hper, hinit, _⟩
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hG₀_cont : Continuous G₀ :=
    hG₀_eq ▸ continuous_slice_of_contDiffOn' hG_cd (left_mem_Icc.mpr hT.le)
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 (left_mem_Icc.mpr hT.le)).2.2
  have hG₀_bdd : BddAbove (range G₀) := bddAbove_range_of_continuous_periodic hG₀_cont hG₀_per
  exact (flux_le_max_of_conv_le_periodic hsol hγ hG₀_nn (le_ciSup hG₀_bdd) hconv).1 t ht x₀

end CharacteristicIdentities

/-! ### Part 3. Tan's nonlinear maximum principle (``, ``) -/

section TanNonlinearMaximumPrinciple

/-- Explicit constant
`C₁ = (2 * Λ / (1 - s) + Λ * max 1 (r₀ ^ (-s)) + K_out * max (r₀ ^ s) 1) * M ^ (1 - s)`
in C. Tan's nonlinear maximum principle `(ψ * f)(x_*) ≤ C₁ * f(x_*) ^ s` (``,
`main.tex` line 318). -/
noncomputable def tanNonlinearMaxConst (Λ K_out r₀ s M : ℝ) : ℝ :=
  (2 * Λ / (1 - s) + Λ * max 1 (r₀ ^ (-s)) + K_out * max (r₀ ^ s) 1) * M ^ (1 - s)

theorem tanNonlinearMaxConst_def (Λ K_out r₀ s M : ℝ) :
    tanNonlinearMaxConst Λ K_out r₀ s M =
      (2 * Λ / (1 - s) + Λ * max 1 (r₀ ^ (-s)) + K_out * max (r₀ ^ s) 1) * M ^ (1 - s) := by rfl

theorem tanNonlinearMaxConst_nonneg {Λ K_out r₀ s M : ℝ}
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out) (hs₁ : s < 1) (hM : 0 ≤ M) :
    0 ≤ tanNonlinearMaxConst Λ K_out r₀ s M := by
  rw [tanNonlinearMaxConst_def]
  have h1 : 0 ≤ 2 * Λ / (1 - s) := div_nonneg (mul_nonneg two_pos.le hΛ) (sub_pos.mpr hs₁).le
  have h2 : 0 ≤ Λ * max 1 (r₀ ^ (-s)) := mul_nonneg hΛ (le_max_of_le_left zero_le_one)
  have h3 : 0 ≤ K_out * max (r₀ ^ s) 1 := mul_nonneg hK (le_max_of_le_right zero_le_one)
  exact mul_nonneg (add_nonneg (add_nonneg h1 h2) h3) (Real.rpow_nonneg hM _)

private lemma ae_ne_zero_unitAddCircle' : ∀ᵐ z : UnitAddCircle ∂volume, z ≠ 0 := by
  rw [ae_iff]; simp

private lemma continuous_shift_lift {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Periodic f 1)
    (x_star : ℝ) :
    Continuous (fun z : UnitAddCircle ↦ hf_per.lift ((x_star : UnitAddCircle) - z)) := by
  have hcont_lift : Continuous hf_per.lift := by
    rw [(QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    exact hf_cont
  exact hcont_lift.comp (continuous_sub_left (x_star : UnitAddCircle))

private lemma integrable_shift_lift {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Periodic f 1)
    (x_star : ℝ) :
    Integrable (fun z : UnitAddCircle ↦ hf_per.lift ((x_star : UnitAddCircle) - z)) volume := by
  refine ⟨(continuous_shift_lift hf_cont hf_per x_star).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← AddCircle.lintegral_preimage (1 : ℝ) (-1 / 2) _,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hcongr : IntegrableOn
      (fun y : ℝ ↦ hf_per.lift ((x_star : UnitAddCircle) - (y : UnitAddCircle)))
      (Ioc (-1 / 2 : ℝ) (1 / 2)) volume :=
    ((hf_cont.comp (continuous_sub_left x_star)).integrableOn_Ioc).congr_fun
      (fun y _ ↦ by rw [← AddCircle.coe_sub (1 : ℝ) x_star y, hf_per.lift_coe]; rfl)
      measurableSet_Ioc
  exact hcongr.hasFiniteIntegral

private lemma torusConv_le_split_r_of_kernel_le {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    {Λ K_out r₀ r s M : ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_half : r₀ ≤ 1 / 2)
    (hr_pos : 0 < r) (hr_le : r ≤ r₀)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    (hf_cont : Continuous f) (hf_per : Periodic f 1) (hf_nn : ∀ y : ℝ, 0 ≤ f y)
    (hM : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f y) = M)
    {x_star : ℝ} (hmax : ∀ y : ℝ, f y ≤ f x_star) :
    torusConv ψ f x_star ≤
      f x_star * (2 * Λ * r ^ (1 - s) / (1 - s)) + M * max (Λ * r ^ (-s)) K_out := by
  let B : Set UnitAddCircle := {z : UnitAddCircle | ‖z‖ ≤ r}
  have hB_meas : MeasurableSet B := measurableSet_norm_le_unitAddCircle r
  let g : UnitAddCircle → ℝ := fun z ↦ ψ z * hf_per.lift ((x_star : UnitAddCircle) - z)
  have hf_lift_nn : ∀ z : UnitAddCircle, 0 ≤ hf_per.lift z := fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa [hf_per.lift_coe] using hf_nn y
  have hf_lift_le : ∀ z : UnitAddCircle, hf_per.lift z ≤ f x_star := fun z ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa [hf_per.lift_coe] using hmax y
  have hg_int : Integrable g volume := by
    have hbdd : ∀ z : UnitAddCircle,
        ‖hf_per.lift ((x_star : UnitAddCircle) - z)‖ ≤ f x_star := fun z ↦ by
      rw [Real.norm_of_nonneg (hf_lift_nn _)]; exact hf_lift_le _
    exact (hψ_int.bdd_mul (continuous_shift_lift hf_cont hf_per x_star).aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)).congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hconv_eq : torusConv ψ f x_star =
      (∫ z in B, g z) + (∫ z in Bᶜ, g z) := by
    rw [torusConv_eq_scalarConv_lift ψ hf_per x_star, MeasureTheory.scalarConv_apply,
      ← integral_add_compl hB_meas hg_int]
  obtain ⟨_, hball_val⟩ :=
    setIntegral_norm_rpow_neg_unitAddCircle hs₁ hr_pos.le (hr_le.trans hr₀_half)
  have hnear_int : (∫ z in B, g z) ≤ f x_star * (2 * Λ * r ^ (1 - s) / (1 - s)) := by
    have hdom : IntegrableOn (fun z : UnitAddCircle ↦ f x_star * Λ * ‖z‖ ^ (-s)) B volume := by
      obtain ⟨hint, _⟩ :=
        setIntegral_norm_rpow_neg_unitAddCircle hs₁ hr_pos.le (hr_le.trans hr₀_half)
      exact hint.const_mul (f x_star * Λ)
    have hae : ∀ᵐ z ∂volume.restrict B,
        g z ≤ f x_star * Λ * ‖z‖ ^ (-s) := by
      rw [ae_restrict_iff' hB_meas]
      filter_upwards [hψ_nn, ae_ne_zero_unitAddCircle'] with z _ hz_ne hzB
      have hz_r₀ : ‖z‖ ≤ r₀ := (show ‖z‖ ≤ r from hzB).trans hr_le
      calc
        g z = ψ z * hf_per.lift ((x_star : UnitAddCircle) - z) := rfl
        _ ≤ (Λ * ‖z‖ ^ (-s)) * f x_star :=
          mul_le_mul (hψ_near z hz_ne hz_r₀) (hf_lift_le _) (hf_lift_nn _)
            (mul_nonneg hΛ (Real.rpow_nonneg (norm_nonneg z) _))
        _ = f x_star * Λ * ‖z‖ ^ (-s) := by ring
    calc
      (∫ z in B, g z) ≤ ∫ z in B, f x_star * Λ * ‖z‖ ^ (-s) :=
        integral_mono_ae hg_int.integrableOn hdom hae
      _ = (f x_star * Λ) * (∫ z in B, ‖z‖ ^ (-s)) := integral_const_mul _ _
      _ = f x_star * (2 * Λ * r ^ (1 - s) / (1 - s)) := by rw [hball_val]; ring
  let C : ℝ := max (Λ * r ^ (-s)) K_out
  have hC_nn : 0 ≤ C := le_max_of_le_right hK
  have hfar_int : (∫ z in Bᶜ, g z) ≤ M * C := by
    have hf_shift_int := integrable_shift_lift hf_cont hf_per x_star
    have hae : ∀ᵐ z ∂volume.restrict Bᶜ,
        g z ≤ C * hf_per.lift ((x_star : UnitAddCircle) - z) := by
      rw [ae_restrict_iff' hB_meas.compl]
      filter_upwards [ae_ne_zero_unitAddCircle'] with z hz_ne hzBc
      have hz_gt_r : r < ‖z‖ := not_le.mp hzBc
      have hψ_le_C : ψ z ≤ C := by
        rcases le_or_gt ‖z‖ r₀ with hz_le_r₀ | hz_gt_r₀
        · refine (hψ_near z hz_ne hz_le_r₀).trans ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hr_pos hz_gt_r.le (neg_nonpos.mpr hs₀.le)) hΛ).trans
            (le_max_left _ _))
        · exact (hψ_far z hz_gt_r₀).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hψ_le_C (hf_lift_nn _)
    have hshift_val : (∫ z : UnitAddCircle, hf_per.lift ((x_star : UnitAddCircle) - z)) = M := by
      rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2)
        (fun z ↦ hf_per.lift ((x_star : UnitAddCircle) - z)),
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [← AddCircle.coe_sub (1 : ℝ) x_star y, hf_per.lift_coe],
        intervalIntegral.integral_comp_sub_left f x_star,
        show x_star - -1 / 2 = (x_star - 1 / 2) + 1 by ring]
      simp_rw [← hf_per.lift_coe]
      rw [AddCircle.intervalIntegral_preimage (1 : ℝ) (x_star - 1 / 2) hf_per.lift,
        integral_lift_eq_intervalIntegral hf_per, hM]
    calc
      (∫ z in Bᶜ, g z) ≤ ∫ z in Bᶜ, C * hf_per.lift ((x_star : UnitAddCircle) - z) :=
        integral_mono_ae hg_int.integrableOn (hf_shift_int.const_mul C).integrableOn hae
      _ ≤ ∫ z : UnitAddCircle, C * hf_per.lift ((x_star : UnitAddCircle) - z) :=
        setIntegral_le_integral (hf_shift_int.const_mul C)
          (Filter.Eventually.of_forall fun z ↦ mul_nonneg hC_nn (hf_lift_nn _))
      _ = C * ∫ z : UnitAddCircle, hf_per.lift ((x_star : UnitAddCircle) - z) :=
        integral_const_mul _ _
      _ = M * C := by rw [hshift_val, mul_comm]
  linarith

private lemma pos_intervalIntegral_of_pos_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) (hf_nn : ∀ y : ℝ, 0 ≤ f y) {x_star : ℝ} (hfx : 0 < f x_star) :
    0 < ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f y := by
  have heq : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f y) =
      ∫ y in (x_star - 1 / 2)..(x_star + 1 / 2), f y := by
    rw [← integral_lift_eq_intervalIntegral hf_per,
      show x_star + 1 / 2 = (x_star - 1 / 2) + 1 by ring]
    simp_rw [← hf_per.lift_coe]
    rw [AddCircle.intervalIntegral_preimage (1 : ℝ) (x_star - 1 / 2) hf_per.lift]
  rw [heq, intervalIntegral.integral_of_le (by linarith),
    setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ hf_nn y)
      (hf_cont.integrableOn_Ioc)]
  let U : Set ℝ := Ioo (x_star - 1 / 2) (x_star + 1 / 2) ∩ {y : ℝ | 0 < f y}
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)
  have hU_ne : U.Nonempty := ⟨x_star, ⟨by linarith, by linarith⟩, hfx⟩
  refine (hU_open.measure_pos volume hU_ne).trans_le (measure_mono ?_)
  rintro y ⟨hy1, hy2⟩
  exact ⟨ne_of_gt (show 0 < f y from hy2), Ioo_subset_Ioc_self hy1⟩

/-- **Tan's Nonlinear Maximum Principle** (``, ``, `main.tex`
line 318): if `ψ ∈ L¹(𝕋)` is a.e. nonnegative with upper algebraic singularity
`ψ(z) ≤ Λ * ‖z‖ ^ (-s)` (`0 < s < 1`) near `0` and `ψ(z) ≤ K_out` away from `0`, then at any
global maximizer `x_*` of a continuous `1`-periodic nonnegative function `f` of period mass `M`,
`torusConv ψ f x_* ≤ tanNonlinearMaxConst Λ K_out r₀ s M * f x_* ^ s`. -/
theorem torusConv_le_rpow_at_max_of_kernel_le {ψ : UnitAddCircle → ℝ} {f : ℝ → ℝ}
    {Λ K_out r₀ s M : ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    (hf_cont : Continuous f) (hf_per : Periodic f 1) (hf_nn : ∀ y : ℝ, 0 ≤ f y)
    (hM : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f y) = M)
    {x_star : ℝ} (hmax : ∀ y : ℝ, f y ≤ f x_star) :
    torusConv ψ f x_star ≤ tanNonlinearMaxConst Λ K_out r₀ s M * f x_star ^ s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hM_nn : 0 ≤ M := hM ▸ intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hf_nn y
  have hM_le_fx : M ≤ f x_star := by
    calc
      M = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f y := hM.symm
      _ ≤ ∫ _y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x_star :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun y _ ↦ hmax y
      _ = f x_star := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rcases (hf_nn x_star).eq_or_lt with hfx0 | hfx_pos
  · have hf_zero : ∀ y : ℝ, f y = 0 := fun y ↦ le_antisymm (hfx0 ▸ hmax y) (hf_nn y)
    have hconv0 : torusConv ψ f x_star = 0 := by
      rw [torusConv_eq_scalarConv_lift ψ hf_per x_star, MeasureTheory.scalarConv_apply]
      have hlift0 : hf_per.lift = fun _ : UnitAddCircle ↦ (0 : ℝ) := by
        ext z; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
        simp [hf_per.lift_coe, hf_zero y]
      simp [hlift0]
    rw [hconv0, ← hfx0, Real.zero_rpow hs₀.ne', mul_zero]
  · have hM_pos : 0 < M := hM ▸ pos_intervalIntegral_of_pos_periodic hf_cont hf_per hf_nn hfx_pos
    have hM_split : M = M ^ (1 - s) * M ^ s := by
      rw [← Real.rpow_add hM_pos, show (1 - s) + s = 1 by ring, Real.rpow_one]
    have hfx_split : f x_star = f x_star ^ (1 - s) * f x_star ^ s := by
      rw [← Real.rpow_add hfx_pos, show (1 - s) + s = 1 by ring, Real.rpow_one]
    rcases le_or_gt M (r₀ * f x_star) with hcase1 | hcase2
    · let r : ℝ := M / f x_star
      have hr_pos : 0 < r := div_pos hM_pos hfx_pos
      have hr_le : r ≤ r₀ := (div_le_iff₀ hfx_pos).mpr hcase1
      have hsplit := torusConv_le_split_r_of_kernel_le hψ_int hψ_nn hs₀ hs₁ hr₀_half
        hr_pos hr_le hΛ hK hψ_near hψ_far hf_cont hf_per hf_nn hM hmax
      have hr_1s : f x_star * r ^ (1 - s) = M ^ (1 - s) * f x_star ^ s := by
        calc
          f x_star * r ^ (1 - s) =
              (f x_star ^ (1 - s) * f x_star ^ s) * (M ^ (1 - s) / f x_star ^ (1 - s)) := by
            rw [← hfx_split]; dsimp only [r]; rw [Real.div_rpow hM_nn hfx_pos.le]
          _ = M ^ (1 - s) * f x_star ^ s * (f x_star ^ (1 - s) / f x_star ^ (1 - s)) := by ring
          _ = M ^ (1 - s) * f x_star ^ s := by
            rw [div_self (Real.rpow_pos_of_pos hfx_pos _).ne', mul_one]
      have hterm1 : f x_star * (2 * Λ * r ^ (1 - s) / (1 - s)) =
          (2 * Λ / (1 - s)) * M ^ (1 - s) * f x_star ^ s := by
        calc
          f x_star * (2 * Λ * r ^ (1 - s) / (1 - s)) =
              (2 * Λ / (1 - s)) * (f x_star * r ^ (1 - s)) := by ring
          _ = (2 * Λ / (1 - s)) * M ^ (1 - s) * f x_star ^ s := by rw [hr_1s]; ring
      have hM_r_neg : M * r ^ (-s) = M ^ (1 - s) * f x_star ^ s := by
        have hr_pow : r ^ (-s) = f x_star ^ s / M ^ s := by
          dsimp only [r]
          rw [Real.div_rpow hM_nn hfx_pos.le, Real.rpow_neg hM_nn, Real.rpow_neg hfx_pos.le,
            div_inv_eq_mul, ← div_eq_inv_mul]
        calc
          M * r ^ (-s) = (M ^ (1 - s) * M ^ s) * (f x_star ^ s / M ^ s) := by
            rw [← hM_split, hr_pow]
          _ = M ^ (1 - s) * f x_star ^ s * (M ^ s / M ^ s) := by ring
          _ = M ^ (1 - s) * f x_star ^ s := by
            rw [div_self (Real.rpow_pos_of_pos hM_pos _).ne', mul_one]
      have hterm2a : M * (Λ * r ^ (-s)) ≤
          (Λ * max 1 (r₀ ^ (-s))) * M ^ (1 - s) * f x_star ^ s := by
        calc
          M * (Λ * r ^ (-s)) = Λ * (M * r ^ (-s)) := by ring
          _ = (Λ * 1) * M ^ (1 - s) * f x_star ^ s := by rw [hM_r_neg]; ring
          _ ≤ (Λ * max 1 (r₀ ^ (-s))) * M ^ (1 - s) * f x_star ^ s := by
            gcongr; exact le_max_left _ _
      have hM_le_r0fx : M ≤ (r₀ ^ s) * M ^ (1 - s) * f x_star ^ s := by
        have h2 : M ^ s ≤ (r₀ * f x_star) ^ s :=
          Real.rpow_le_rpow hM_nn hcase1 hs₀.le
        rw [Real.mul_rpow hr₀_pos.le hfx_pos.le] at h2
        calc
          M = M ^ (1 - s) * M ^ s := hM_split
          _ ≤ M ^ (1 - s) * (r₀ ^ s * f x_star ^ s) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM_nn _)
          _ = (r₀ ^ s) * M ^ (1 - s) * f x_star ^ s := by ring
      have hterm2b : M * K_out ≤
          (K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by
        calc
          M * K_out = K_out * M := by ring
          _ ≤ K_out * ((r₀ ^ s) * M ^ (1 - s) * f x_star ^ s) :=
            mul_le_mul_of_nonneg_left hM_le_r0fx hK
          _ = (K_out * r₀ ^ s) * M ^ (1 - s) * f x_star ^ s := by ring
          _ ≤ (K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by
            gcongr; exact le_max_left _ _
      have hterm2 : M * max (Λ * r ^ (-s)) K_out ≤
          (Λ * max 1 (r₀ ^ (-s)) + K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by
        rw [mul_max_of_nonneg _ _ hM_nn, add_mul, add_mul]
        exact max_le
          (hterm2a.trans (le_add_of_nonneg_right (mul_nonneg
            (mul_nonneg (mul_nonneg hK (le_max_of_le_right zero_le_one))
              (Real.rpow_nonneg hM_nn _)) (Real.rpow_nonneg hfx_pos.le _))))
          (hterm2b.trans (le_add_of_nonneg_left (mul_nonneg
            (mul_nonneg (mul_nonneg hΛ (le_max_of_le_left zero_le_one))
              (Real.rpow_nonneg hM_nn _)) (Real.rpow_nonneg hfx_pos.le _))))
      rw [tanNonlinearMaxConst_def]
      linarith
    · have hsplit := torusConv_le_split_r_of_kernel_le hψ_int hψ_nn hs₀ hs₁ hr₀_half
        hr₀_pos le_rfl hΛ hK hψ_near hψ_far hf_cont hf_per hf_nn hM hmax
      have hr0_1s : f x_star * r₀ ^ (1 - s) ≤ M ^ (1 - s) * f x_star ^ s := by
        have h1 : (r₀ * f x_star) ^ (1 - s) ≤ M ^ (1 - s) :=
          Real.rpow_le_rpow (mul_nonneg hr₀_pos.le hfx_pos.le) hcase2.le h1s.le
        rw [Real.mul_rpow hr₀_pos.le hfx_pos.le] at h1
        calc
          f x_star * r₀ ^ (1 - s) =
              (r₀ ^ (1 - s) * f x_star ^ (1 - s)) * f x_star ^ s := by
            conv_lhs => rw [hfx_split]
            ring
          _ ≤ M ^ (1 - s) * f x_star ^ s :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hfx_pos.le _)
      have hterm1 : f x_star * (2 * Λ * r₀ ^ (1 - s) / (1 - s)) ≤
          (2 * Λ / (1 - s)) * M ^ (1 - s) * f x_star ^ s := by
        calc
          f x_star * (2 * Λ * r₀ ^ (1 - s) / (1 - s)) =
              (2 * Λ / (1 - s)) * (f x_star * r₀ ^ (1 - s)) := by ring
          _ ≤ (2 * Λ / (1 - s)) * (M ^ (1 - s) * f x_star ^ s) :=
            mul_le_mul_of_nonneg_left hr0_1s
              (div_nonneg (mul_nonneg two_pos.le hΛ) h1s.le)
          _ = (2 * Λ / (1 - s)) * M ^ (1 - s) * f x_star ^ s := by ring
      have hM_le_split : M ≤ M ^ (1 - s) * f x_star ^ s := by
        calc
          M = M ^ (1 - s) * M ^ s := hM_split
          _ ≤ M ^ (1 - s) * f x_star ^ s :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hM_nn hM_le_fx hs₀.le) (Real.rpow_nonneg hM_nn _)
      have hterm2a : M * (Λ * r₀ ^ (-s)) ≤
          (Λ * max 1 (r₀ ^ (-s))) * M ^ (1 - s) * f x_star ^ s := by
        have hle : Λ * r₀ ^ (-s) ≤ Λ * max 1 (r₀ ^ (-s)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hΛ
        have hnn : 0 ≤ M ^ (1 - s) * f x_star ^ s :=
          mul_nonneg (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg hfx_pos.le _)
        calc
          M * (Λ * r₀ ^ (-s)) = (Λ * r₀ ^ (-s)) * M := by ring
          _ ≤ (Λ * r₀ ^ (-s)) * (M ^ (1 - s) * f x_star ^ s) :=
            mul_le_mul_of_nonneg_left hM_le_split
              (mul_nonneg hΛ (Real.rpow_nonneg hr₀_pos.le _))
          _ ≤ (Λ * max 1 (r₀ ^ (-s))) * (M ^ (1 - s) * f x_star ^ s) :=
            mul_le_mul_of_nonneg_right hle hnn
          _ = (Λ * max 1 (r₀ ^ (-s))) * M ^ (1 - s) * f x_star ^ s := by ring
      have hterm2b : M * K_out ≤
          (K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by
        calc
          M * K_out = (K_out * 1) * M := by ring
          _ ≤ (K_out * max (r₀ ^ s) 1) * (M ^ (1 - s) * f x_star ^ s) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) hM_le_split
              hM_nn (mul_nonneg hK (le_max_of_le_right zero_le_one))
          _ = (K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by ring
      have hterm2 : M * max (Λ * r₀ ^ (-s)) K_out ≤
          (Λ * max 1 (r₀ ^ (-s)) + K_out * max (r₀ ^ s) 1) * M ^ (1 - s) * f x_star ^ s := by
        rw [mul_max_of_nonneg _ _ hM_nn, add_mul, add_mul]
        exact max_le
          (hterm2a.trans (le_add_of_nonneg_right (mul_nonneg
            (mul_nonneg (mul_nonneg hK (le_max_of_le_right zero_le_one))
              (Real.rpow_nonneg hM_nn _)) (Real.rpow_nonneg hfx_pos.le _))))
          (hterm2b.trans (le_add_of_nonneg_left (mul_nonneg
            (mul_nonneg (mul_nonneg hΛ (le_max_of_le_left zero_le_one))
              (Real.rpow_nonneg hM_nn _)) (Real.rpow_nonneg hfx_pos.le _))))
      rw [tanNonlinearMaxConst_def]
      linarith

/-- **Section 2 maximum-point density differential inequality** (`eq. (2.6)`, `main.tex`
line 324): for a classical `1`-periodic effective-flux solution on `[0, T]` with `0 ≤ ρ₀`,
`0 < ⨅ x, G₀ x`, and a weakly singular kernel satisfying ``, at any `(t, x_*)`
where `x_*` maximizes `ρ(t, ·)`,
`∂_t ρ(t, x_*) ≤ -C₀ * ρ(t, x_*)^2 + C₁ * ρ(t, x_*)^{1 + s}`. -/
theorem hasDerivWithinAt_density_at_max_le_rpow {ψ : UnitAddCircle → ℝ}
    {ρ₀ G₀ : ℝ → ℝ} {T Λ K_out r₀ s : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (hsol : IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G)
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr₀_pos : 0 < r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K_out)
    (hψ_near : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → ψ z ≤ Λ * ‖z‖ ^ (-s))
    (hψ_far : ∀ z : UnitAddCircle, r₀ < ‖z‖ → ψ z ≤ K_out)
    (hρ₀_nn : ∀ x : ℝ, 0 ≤ ρ₀ x) (hG₀_pos : 0 < ⨅ x : ℝ, G₀ x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x_star : ℝ} (hmax : ∀ y : ℝ, ρ (t, y) ≤ ρ (t, x_star)) :
    ∃ dρ : ℝ, HasDerivWithinAt (fun τ ↦ ρ (τ, x_star)) dρ (Icc 0 T) t ∧
      dρ ≤ -(initialRatioInf G₀ ρ₀) * ρ (t, x_star) ^ 2 +
        tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
          ρ (t, x_star) ^ (1 + s) := by
  rcases isClassicalPeriodicEffectiveSolOn_iff.mp hsol with
    ⟨hT, hρ_cd, hu_cd, hG_cd, hper, hinit, hpde⟩
  refine ⟨-deriv (fun y ↦ ρ (t, y) * u (t, y)) x_star, (hpde t ht x_star).1, ?_⟩
  have contDiff_slice : ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 1 f (Icc 0 T ×ˢ univ) → ContDiff ℝ 1 (fun y : ℝ ↦ f (t, y)) := fun hf ↦
    contDiffOn_univ.mp (hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ y⟩)
  have hρ_diff : DifferentiableAt ℝ (fun y : ℝ ↦ ρ (t, y)) x_star :=
    (contDiff_slice hρ_cd).differentiable one_ne_zero x_star
  have hu_diff : DifferentiableAt ℝ (fun y : ℝ ↦ u (t, y)) x_star :=
    (contDiff_slice hu_cd).differentiable one_ne_zero x_star
  have hderiv_ρ0 : deriv (fun y : ℝ ↦ ρ (t, y)) x_star = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax)
  have hprod : -deriv (fun y : ℝ ↦ ρ (t, y) * u (t, y)) x_star =
      -ρ (t, x_star) * G (t, x_star) +
        ρ (t, x_star) * torusConv ψ (fun y ↦ ρ (t, y)) x_star := by
    rw [deriv_fun_mul hρ_diff hu_diff, hderiv_ρ0, zero_mul, zero_add, (hpde t ht x_star).2.2]
    ring
  rw [hprod]
  have hG₀_eq : G₀ = fun x ↦ G (0, x) := funext fun x ↦ (hinit x).2.symm
  have hG₀_cont : Continuous G₀ :=
    hG₀_eq ▸ continuous_slice_of_contDiffOn' hG_cd (left_mem_Icc.mpr hT.le)
  have hG₀_per : Periodic G₀ 1 := hG₀_eq ▸ (hper 0 (left_mem_Icc.mpr hT.le)).2.2
  have hG₀_nn : ∀ x : ℝ, 0 ≤ G₀ x :=
    fun x ↦ ((ciInf_pos_iff_forall_pos_of_periodic hG₀_cont hG₀_per).mp hG₀_pos x).le
  obtain ⟨x₀, hx₀_flow⟩ := (bijective_alignCharFlow_of_periodic hsol ht).2 x_star
  rcases (hρ₀_nn x₀).eq_or_lt with hρ₀_zero | hρ₀_pos
  · have hρ_zero : ρ (t, x_star) = 0 := by
      rw [← hx₀_flow]
      exact density_along_alignCharFlow_eq_zero_periodic hsol hρ₀_zero.symm ht
    have h1s_ne : (1 + s : ℝ) ≠ 0 := by linarith
    simp [hρ_zero, Real.zero_rpow h1s_ne]
  · have hρ_nn : 0 ≤ ρ (t, x_star) :=
      density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht x_star
    have hG_ratio : G (t, x_star) = (ρ (t, x_star) / ρ₀ x₀) * G₀ x₀ := by
      rw [← hx₀_flow]
      exact flux_along_alignCharFlow_eq_div_mul_periodic hsol hρ₀_pos ht
    have hC₀_le : initialRatioInf G₀ ρ₀ ≤ G₀ x₀ / ρ₀ x₀ :=
      initialRatioInf_le_div hρ₀_pos fun y _ ↦ hG₀_nn y
    have hterm1 : -ρ (t, x_star) * G (t, x_star) ≤
        -(initialRatioInf G₀ ρ₀) * ρ (t, x_star) ^ 2 := by
      have hG_ge : initialRatioInf G₀ ρ₀ * ρ (t, x_star) ≤ G (t, x_star) := by
        calc
          initialRatioInf G₀ ρ₀ * ρ (t, x_star) ≤ (G₀ x₀ / ρ₀ x₀) * ρ (t, x_star) :=
            mul_le_mul_of_nonneg_right hC₀_le hρ_nn
          _ = (ρ (t, x_star) / ρ₀ x₀) * G₀ x₀ := by ring
          _ = G (t, x_star) := hG_ratio.symm
      nlinarith
    have hconv_le := torusConv_le_rpow_at_max_of_kernel_le hψ_int hψ_nn hs₀ hs₁ hr₀_pos hr₀_half
      hΛ hK hψ_near hψ_far (continuous_slice_of_contDiffOn' hρ_cd ht) (hper t ht).1
      (density_nonneg_of_isClassicalPeriodicEffectiveSolOn hsol hρ₀_nn t ht)
      (periodicMass_const_of_isClassicalPeriodicEffectiveSolOn hsol ht) hmax
    have hpow_eq : ρ (t, x_star) * ρ (t, x_star) ^ s = ρ (t, x_star) ^ (1 + s) := by
      rcases hρ_nn.eq_or_lt with h0 | hpos
      · have h1s_ne : (1 + s : ℝ) ≠ 0 := by linarith
        simp [← h0, Real.zero_rpow h1s_ne]
      · rw [Real.rpow_add hpos, Real.rpow_one]
    have hterm2 : ρ (t, x_star) * torusConv ψ (fun y ↦ ρ (t, y)) x_star ≤
        tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
          ρ (t, x_star) ^ (1 + s) := by
      calc
        ρ (t, x_star) * torusConv ψ (fun y ↦ ρ (t, y)) x_star ≤
            ρ (t, x_star) *
              (tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
                ρ (t, x_star) ^ s) :=
          mul_le_mul_of_nonneg_left hconv_le hρ_nn
        _ = tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
              (ρ (t, x_star) * ρ (t, x_star) ^ s) := by ring
        _ = tanNonlinearMaxConst Λ K_out r₀ s (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ y) *
              ρ (t, x_star) ^ (1 + s) := by rw [hpow_eq]
    linarith

end TanNonlinearMaximumPrinciple

end Papers.arxiv_2110_10314
