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

public import Papers.arxiv_2104_10537.SolutionMeasures

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Combined Potential and Weak Potential Conservation Identity

This module formalizes the combined minimum potential $\mu(x, t) = \min(F(x, t), G(x, t))$, its
local Lipschitz regularity, its difference-quotient and integral identities with the mass and
momentum potentials, and the weak first equation $\partial_t m + \partial_x q = 0$ of the
generalized potential system on $(0, \infty)^2$ (`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `combinedPotential`, `combinedPotential_def`, `combinedPotential_apply`: combined generalized
  potential $\mu(x, t) = \min(F(x, t), G(x, t))$.
- `exists_lipschitzOnWith_combinedPotential_Icc`, `locallyLipschitzOn_combinedPotential`,
  `continuousOn_combinedPotential`: Lipschitz and continuity regularity on $[0, \infty)^2$.
- `combinedPotential_sub_space_bounds`, `combinedPotential_sub_time_bounds`,
  `antitone_momentumPotential_time`: spatial and temporal difference-quotient sandwiches for $\mu$
  and temporal antitonicity of $q(x, \cdot)$.
- `integral_massPotential_eq_combinedPotential_sub`,
  `integral_momentumPotential_eq_combinedPotential_sub`,
  `integral_fderiv_massPotential_add_momentumPotential_eq_zero`: integral identities
  $\int_{x_1}^{x_2} m(x, t)\,dx = \mu(x_1, t) - \mu(x_2, t)$,
  $\int_{t_1}^{t_2} q(x, t)\,dt = \mu(x, t_2) - \mu(x, t_1)$, and weak conservation identity
  $\iint (\varphi_t m + \varphi_x q)\,dx\,dt = 0$ on $(0, \infty)^2$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma ``, equations `\eqref{e3.13}`--`\eqref{eq3.20}` and first equality
    of `\eqref{e3.22}` (lines 1016--1124): `combinedPotential`,
    `combinedPotential_sub_space_bounds`, `combinedPotential_sub_time_bounds`,
    `integral_massPotential_eq_combinedPotential_sub`,
    `integral_momentumPotential_eq_combinedPotential_sub`,
    `integral_fderiv_massPotential_add_momentumPotential_eq_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Combined Potential $\mu(x, t)$ and Integral Identities -/

/-- Combined generalized potential $\mu(x, t) = \min(F(x, t), G(x, t))$. -/
noncomputable def combinedPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  min (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t)

/-- Unfolding equation for `combinedPotential`. -/
theorem combinedPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) :
    combinedPotential ρ₀ u₀ ρ_b u_b =
      fun x t ↦ min (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) := by
  rfl

/-- Evaluation formula for `combinedPotential`. -/
@[simp, grind =]
theorem combinedPotential_apply (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    combinedPotential ρ₀ u₀ ρ_b u_b x t =
      min (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) := by
  rfl

section GeneralCalculusHelpers

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases le_total a₁ b₁ with h | h
    · rw [min_eq_left h]
      linarith [min_le_left a₂ b₂, neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h]
      linarith [min_le_right a₂ b₂, neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
  · rcases le_total a₂ b₂ with h | h
    · rw [min_eq_left h]
      linarith [min_le_left a₁ b₁, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    · rw [min_eq_right h]
      linarith [min_le_right a₁ b₁, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]

private lemma ae_eq_stieltjesFunction {g : ℝ → ℝ} (hg : Monotone g) :
    (fun z ↦ hg.stieltjesFunction z) =ᵐ[volume] g := by
  have hsub : {z | hg.stieltjesFunction z ≠ g z} ⊆ {z | ¬ ContinuousAt g z} :=
    fun z hneq hcont ↦ hneq (hg.continuousWithinAt_Ioi_iff_rightLim_eq.mp hcont.continuousWithinAt)
  exact MeasureTheory.ae_iff.mpr ((hg.countable_not_continuousAt.mono hsub).measure_zero volume)

private lemma intervalIntegrable_of_monotone {g : ℝ → ℝ} (hg : Monotone g) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  set C := max |g (min a b)| |g (max a b)|
  refine (intervalIntegrable_const (c := C)).mono_fun' hg.measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun z hz ↦ ?_
  have hIcc := Set.uIoc_subset_uIcc hz
  dsimp only; rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hg hIcc.1, neg_abs_le (g (min a b)), le_max_left |g (min a b)| |g (max a b)|]
  · linarith [hg hIcc.2, le_abs_self (g (max a b)), le_max_right |g (min a b)| |g (max a b)|]

private lemma hasDerivWithinAt_right_of_monotone_sandwich {G g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn G (Set.uIcc a b)) (hg : Monotone g)
    (hsand : ∀ x ∈ Set.Ioo (min a b) (max a b), ∀ y ∈ Set.Ioo x (max a b),
      (y - x) * g x ≤ G y - G x ∧ G y - G x ≤ (y - x) * g y) :
    ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt G (hg.stieltjesFunction x) (Set.Ioi x) x := by
  intro x hx
  rw [hasDerivWithinAt_iff_tendsto_slope, show (Set.Ioi x \ {x}) = Set.Ioi x from
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (lt_irrefl x))]
  have hcont_at : ContinuousAt G x := (hcont x ⟨hx.1.le, hx.2.le⟩).continuousAt
    (Icc_mem_nhds hx.1 hx.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg.tendsto_rightLim x)
    ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy.1)]
    have hlim_lhs : Tendsto (fun w ↦ (y - w) * g w) (𝓝[>] x)
        (𝓝 ((y - x) * hg.stieltjesFunction x)) :=
      (tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).mul
        (hg.tendsto_rightLim x)
    have hlim_rhs : Tendsto (fun w ↦ G y - G w) (𝓝[>] x) (𝓝 (G y - G x)) :=
      tendsto_const_nhds.sub (hcont_at.tendsto.mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ w in 𝓝[>] x, (y - w) * g w ≤ G y - G w := by
      filter_upwards [Ioo_mem_nhdsGT hy.1] with w hw
      exact (hsand w ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩ y ⟨hw.2, hy.2⟩).1
    linarith [le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev]
  · filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy.1)]
    linarith [(hsand x hx y hy).2]

private lemma integral_eq_sub_of_monotone_sandwich {G g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn G (Set.uIcc a b)) (hg : Monotone g)
    (hsand : ∀ x ∈ Set.Ioo (min a b) (max a b), ∀ y ∈ Set.Ioo x (max a b),
      (y - x) * g x ≤ G y - G x ∧ G y - G x ≤ (y - x) * g y) :
    (∫ x in a..b, g x) = G b - G a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont
    (hasDerivWithinAt_right_of_monotone_sandwich hcont hg hsand)
    (intervalIntegrable_of_monotone hg.stieltjesFunction.mono a b)
  rwa [intervalIntegral.integral_congr_ae ((ae_eq_stieltjesFunction hg).symm.mono fun _ hx _ ↦ hx)]

private lemma setIntegral_Ioc_mul_eq_neg_deriv_mul_of_monotone {G g ψ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hψ : ContDiff ℝ 1 ψ) (hψ_a : ψ a = 0) (hψ_b : ψ b = 0)
    (hcont : ContinuousOn G (Set.Icc a b)) (hg : Monotone g)
    (hsand : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo x b,
      (y - x) * g x ≤ G y - G x ∧ G y - G x ≤ (y - x) * g y) :
    (∫ x in Set.Ioc a b, ψ x * g x) = -∫ x in Set.Ioc a b, deriv ψ x * G x := by
  have hcont_u : ContinuousOn G (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hdG := hasDerivWithinAt_right_of_monotone_sandwich hcont_u hg
    (by simpa [min_eq_left hab, max_eq_right hab] using hsand)
  have hd_prod : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt (fun z ↦ ψ z * G z)
      (deriv ψ x * G x + ψ x * hg.stieltjesFunction x) (Set.Ioi x) x := fun x hx ↦
    ((hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt).mul
      (hdG x (by simpa [min_eq_left hab, max_eq_right hab] using hx))
  have hint1 : IntervalIntegrable (fun x ↦ deriv ψ x * G x) volume a b :=
    (hψ.continuous_deriv_one.continuousOn.mul hcont).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ ψ x * hg.stieltjesFunction x) volume a b :=
    (intervalIntegrable_of_monotone hg.stieltjesFunction.mono a b).continuousOn_mul
      (by rw [Set.uIcc_of_le hab]; exact hψ.continuous.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hψ.continuous.continuousOn.mul hcont) hd_prod (hint1.add hint2)
  dsimp only [Pi.mul_apply] at hftc
  rw [hψ_a, hψ_b, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab] at hftc
  have hae : (fun x ↦ ψ x * g x) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun x ↦ ψ x * hg.stieltjesFunction x :=
    ae_restrict_of_ae ((ae_eq_stieltjesFunction hg).symm.mono fun x hx ↦ congrArg (ψ x * ·) hx)
  rw [MeasureTheory.integral_congr_ae hae]
  linarith

private lemma fderiv_eq_zero_of_notMem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {z : E}
    (hz : z ∉ tsupport g) : fderiv ℝ g z = 0 :=
  ((hasFDerivAt_const (0 : F) z).congr_of_eventuallyEq
    (by filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hz] with _ hw
        exact image_eq_zero_of_notMem_tsupport hw)).fderiv

private lemma exists_compact_box_subset_Ioi_prod {φ : ℝ × ℝ → ℝ}
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ < b₁ ∧ 0 < a₂ ∧ a₂ < b₂ ∧
      tsupport φ ⊆ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp [hemp]⟩
  · have hK : IsCompact (tsupport φ) := hφ_supp
    obtain ⟨p₁, hp₁, hmin₁⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q₁, hq₁, hmax₁⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨p₂, hp₂, hmin₂⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨q₂, hq₂, hmax₂⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hp₁_pos : 0 < p₁.1 := (hφ_pos hp₁).1
    have hp₂_pos : 0 < p₂.2 := (hφ_pos hp₂).2
    have hle₁ : p₁.1 ≤ q₁.1 := hmin₁ hq₁
    have hle₂ : p₂.2 ≤ q₂.2 := hmin₂ hq₂
    refine ⟨p₁.1 / 2, q₁.1 + 1, p₂.2 / 2, q₂.2 + 1, by linarith, by linarith,
      by linarith, by linarith, fun z hz ↦ Set.mem_prod.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [show p₁.1 ≤ z.1 from hmin₁ hz]
    · linarith [show z.1 ≤ q₁.1 from hmax₁ hz]
    · linarith [show p₂.2 ≤ z.2 from hmin₂ hz]
    · linarith [show z.2 ≤ q₂.2 from hmax₂ hz]

end GeneralCalculusHelpers

section CombinedPotentialProperties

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

/-- `combinedPotential` is Lipschitz on every compact rectangle `[0, X] × [0, T]`. -/
theorem exists_lipschitzOnWith_combinedPotential_Icc (X T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : ℝ × ℝ ↦ combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2)
      (Set.Icc 0 X ×ˢ Set.Icc 0 T) := by
  rcases exists_lipschitzOnWith_initPotential_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd X T
    with ⟨K₁, hK₁⟩
  have hK₂ := lipschitzOnWith_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd X T
  set K₂ := Real.toNNReal ((∫ η in (0 : ℝ)..max 0 T, ρ_b η * u_b η) +
    ∫ η in (0 : ℝ)..max 0 T, ρ_b η * u_b η ^ 2)
  refine ⟨max K₁ K₂, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hK₁) p₁ hp₁ p₂ hp₂
  have h2 := (lipschitzOnWith_iff_dist_le_mul.mp hK₂) p₁ hp₁ p₂ hp₂
  have hm : dist (combinedPotential ρ₀ u₀ ρ_b u_b p₁.1 p₁.2)
      (combinedPotential ρ₀ u₀ ρ_b u_b p₂.1 p₂.2) ≤
      max (dist (initPotential ρ₀ u₀ p₁.1 p₁.2) (initPotential ρ₀ u₀ p₂.1 p₂.2))
        (dist (bdryPotential ρ_b u_b p₁.1 p₁.2) (bdryPotential ρ_b u_b p₂.1 p₂.2)) := by
    simpa only [combinedPotential_apply, Real.dist_eq] using
      abs_min_sub_min_le (initPotential ρ₀ u₀ p₁.1 p₁.2) (bdryPotential ρ_b u_b p₁.1 p₁.2)
        (initPotential ρ₀ u₀ p₂.1 p₂.2) (bdryPotential ρ_b u_b p₂.1 p₂.2)
  exact hm.trans (max_le
    (h1.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)) dist_nonneg))
    (h2.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right K₁ K₂))
      dist_nonneg)))

/-- `combinedPotential` is locally Lipschitz on `[0, ∞) × [0, ∞)`. -/
theorem locallyLipschitzOn_combinedPotential :
    LocallyLipschitzOn (Set.Ici 0 ×ˢ Set.Ici 0)
      (fun p : ℝ × ℝ ↦ combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2) := by
  intro p hp
  rcases exists_lipschitzOnWith_combinedPotential_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (p.1 + 1) (p.2 + 1) with ⟨K, hK⟩
  refine ⟨K, Set.Icc 0 (p.1 + 1) ×ˢ Set.Icc 0 (p.2 + 1), ?_, hK⟩
  rw [nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod
    (by rw [← Set.Ici_inter_Iic]; exact Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one p.1))))
    (by rw [← Set.Ici_inter_Iic]; exact Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one p.2))))

/-- Joint continuity of `combinedPotential` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_combinedPotential :
    ContinuousOn (fun p : ℝ × ℝ ↦ combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  simpa only [combinedPotential_apply] using
    (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuousOn.inf
      (continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)

private lemma combinedPotential_sub_le_space_supergrad {x x' : ℝ} (hx : 0 < x) (hx' : 0 ≤ x')
    (t : ℝ) :
    combinedPotential ρ₀ u₀ ρ_b u_b x' t - combinedPotential ρ₀ u₀ ρ_b u_b x t ≤
      (x - x') * massPotential ρ₀ u₀ ρ_b u_b x t := by
  rcases le_or_gt (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hle | hgt
  · have hy := yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hμx : combinedPotential ρ₀ u₀ ρ_b u_b x t = initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x t) x t :=
      (combinedPotential_apply _ _ _ _ x t).trans ((min_eq_left hle).trans hy.2.symm)
    have hμx' : combinedPotential ρ₀ u₀ ρ_b u_b x' t ≤
        initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x t) x' t := by
      rw [combinedPotential_apply]
      exact (min_le_left _ _).trans
        (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy.1 x' t)
    have hdiff := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy.1 x' x t
    rw [massPotential_of_pos_of_le hx hle]; linarith
  · have hτ := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hμx : combinedPotential ρ₀ u₀ ρ_b u_b x t =
        bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x t) x t :=
      (combinedPotential_apply _ _ _ _ x t).trans ((min_eq_right hgt.le).trans hτ.2.symm)
    have hμx' : combinedPotential ρ₀ u₀ ρ_b u_b x' t ≤
        bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x t) x' t := by
      rw [combinedPotential_apply]
      exact (min_le_right _ _).trans
        (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx' hτ.1 t)
    have hdiff := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ.1 x' x t
    rw [massPotential_of_bdry_lt hx.le hgt]; linarith

/-- Spatial difference-quotient sandwich for `combinedPotential`: for `0 < x`, `0 < x'`, and any
`t : ℝ`, `(x - x') * m(x', t) ≤ μ(x', t) - μ(x, t) ≤ (x - x') * m(x, t)`. -/
theorem combinedPotential_sub_space_bounds {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (t : ℝ) :
    (x - x') * massPotential ρ₀ u₀ ρ_b u_b x' t ≤
        combinedPotential ρ₀ u₀ ρ_b u_b x' t - combinedPotential ρ₀ u₀ ρ_b u_b x t ∧
      combinedPotential ρ₀ u₀ ρ_b u_b x' t - combinedPotential ρ₀ u₀ ρ_b u_b x t ≤
        (x - x') * massPotential ρ₀ u₀ ρ_b u_b x t := by
  have h1 := combinedPotential_sub_le_space_supergrad hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hx'.le t
  have h2 := combinedPotential_sub_le_space_supergrad hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx' hx.le t
  exact ⟨by linarith, h1⟩

/-- Temporal difference-quotient sandwich for `combinedPotential`: for `0 < x` and any `t, t' : ℝ`,
`(t' - t) * q(x, t') ≤ μ(x, t') - μ(x, t) ≤ (t' - t) * q(x, t)`. -/
theorem combinedPotential_sub_time_bounds {x : ℝ} (hx : 0 < x) (t t' : ℝ) :
    (t' - t) * momentumPotential ρ₀ u₀ ρ_b u_b x t' ≤
        combinedPotential ρ₀ u₀ ρ_b u_b x t' - combinedPotential ρ₀ u₀ ρ_b u_b x t ∧
      combinedPotential ρ₀ u₀ ρ_b u_b x t' - combinedPotential ρ₀ u₀ ρ_b u_b x t ≤
        (t' - t) * momentumPotential ρ₀ u₀ ρ_b u_b x t := by
  have hsup : ∀ s s' : ℝ,
      combinedPotential ρ₀ u₀ ρ_b u_b x s' - combinedPotential ρ₀ u₀ ρ_b u_b x s ≤
        (s' - s) * momentumPotential ρ₀ u₀ ρ_b u_b x s := fun s s' ↦ by
    rcases le_or_gt (initPotential ρ₀ u₀ x s) (bdryPotential ρ_b u_b x s) with hle | hgt
    · have hy := yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x s
      have hμs : combinedPotential ρ₀ u₀ ρ_b u_b x s =
          initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x s) x s :=
        (combinedPotential_apply _ _ _ _ x s).trans ((min_eq_left hle).trans hy.2.symm)
      have hμs' : combinedPotential ρ₀ u₀ ρ_b u_b x s' ≤
          initPotentialFun ρ₀ u₀ (yMin ρ₀ u₀ x s) x s' := by
        rw [combinedPotential_apply]
        exact (min_le_left _ _).trans
          (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy.1 x s')
      have hdiff := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy.1 x s' s
      have hcomm : (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x s, ρ₀ η * u₀ η) =
          ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x s, u₀ η * ρ₀ η :=
        intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
      rw [momentumPotential_of_pos_of_le hx hle, hcomm]; linarith
    · have hτ := tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le s
      have hμs : combinedPotential ρ₀ u₀ ρ_b u_b x s =
          bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x s) x s :=
        (combinedPotential_apply _ _ _ _ x s).trans ((min_eq_right hgt.le).trans hτ.2.symm)
      have hμs' : combinedPotential ρ₀ u₀ ρ_b u_b x s' ≤
          bdryPotentialFun ρ_b u_b (tauMin ρ_b u_b x s) x s' := by
        rw [combinedPotential_apply]
        exact (min_le_right _ _).trans
          (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hτ.1 s')
      have hdiff := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ.1 x s' s
      rw [momentumPotential_of_bdry_lt hx.le hgt]; linarith
  exact ⟨by linarith [hsup t' t], hsup t t'⟩

/-- For every fixed `x > 0`, `t ↦ momentumPotential ρ₀ u₀ ρ_b u_b x t` is antitone on `ℝ`
(reflecting concavity of `t ↦ combinedPotential ρ₀ u₀ ρ_b u_b x t`). -/
theorem antitone_momentumPotential_time {x : ℝ} (hx : 0 < x) :
    Antitone (fun t ↦ momentumPotential ρ₀ u₀ ρ_b u_b x t) := by
  intro t₁ t₂ ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hb := combinedPotential_sub_time_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₁ t₂
    exact le_of_mul_le_mul_left (hb.1.trans hb.2) (sub_pos.mpr hlt)

/-- Spatial potential integral identity: for `x₁ ≥ 0`, `x₂ ≥ 0`, and `t ≥ 0`,
`∫ x in x₁..x₂, massPotential x t = combinedPotential x₁ t - combinedPotential x₂ t`. -/
theorem integral_massPotential_eq_combinedPotential_sub {x₁ x₂ t : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (ht : 0 ≤ t) :
    (∫ x in x₁..x₂, massPotential ρ₀ u₀ ρ_b u_b x t) =
      combinedPotential ρ₀ u₀ ρ_b u_b x₁ t - combinedPotential ρ₀ u₀ ρ_b u_b x₂ t := by
  have hcont : ContinuousOn (fun x ↦ -combinedPotential ρ₀ u₀ ρ_b u_b x t) (Set.uIcc x₁ x₂) :=
    ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun z hz ↦ ⟨(le_min hx₁ hx₂).trans (Set.mem_Icc.mp hz).1, ht⟩).neg
  have h := integral_eq_sub_of_monotone_sandwich hcont
    (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
    fun x hx y hy ↦ by
      have hx_pos : 0 < x := (le_min hx₁ hx₂).trans_lt hx.1
      have hb := combinedPotential_sub_space_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos (hx_pos.trans hy.1) t
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  linarith

/-- Temporal potential integral identity: for `x > 0`, `t₁ ≥ 0`, and `t₂ ≥ 0`,
`∫ t in t₁..t₂, momentumPotential x t = combinedPotential x t₂ - combinedPotential x t₁`. -/
theorem integral_momentumPotential_eq_combinedPotential_sub {x t₁ t₂ : ℝ}
    (hx : 0 < x) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (∫ t in t₁..t₂, momentumPotential ρ₀ u₀ ρ_b u_b x t) =
      combinedPotential ρ₀ u₀ ρ_b u_b x t₂ - combinedPotential ρ₀ u₀ ρ_b u_b x t₁ := by
  have hcont : ContinuousOn (fun t ↦ -combinedPotential ρ₀ u₀ ρ_b u_b x t) (Set.uIcc t₁ t₂) :=
    ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hx.le, (le_min ht₁ ht₂).trans (Set.mem_Icc.mp hs).1⟩).neg
  have h := integral_eq_sub_of_monotone_sandwich hcont
    (antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx).neg
    fun t _ s _ ↦ by
      have hb := combinedPotential_sub_time_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t s
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma integrableOn_potentials_box {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) {φ : ℝ × ℝ → ℝ} (hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ)) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2)
        ((volume.restrict (Set.Ioc a₁ b₁)).prod (volume.restrict (Set.Ioc a₂ b₂))) ∧
      Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2)
        ((volume.restrict (Set.Ioc a₁ b₁)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
  have hb₁_pos : 0 ≤ b₁ + 1 := by linarith
  have hb₂_pos : 0 ≤ b₂ + 1 := by linarith
  have hμ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2‖)
      (Set.Icc 0 (b₁ + 1) ×ˢ Set.Icc 0 (b₂ + 1)) :=
    continuous_norm.comp_continuousOn
      ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).mono
        (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
  obtain ⟨qM, _, hqM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((Set.nonempty_Icc.mpr hb₁_pos).prod (Set.nonempty_Icc.mpr hb₂_pos)) hμ_cont
  set Cμ := ‖combinedPotential ρ₀ u₀ ρ_b u_b qM.1 qM.2‖
  have hμ_le : ∀ x ∈ Set.Icc 0 (b₁ + 1), ∀ t ∈ Set.Icc 0 (b₂ + 1),
      |combinedPotential ρ₀ u₀ ρ_b u_b x t| ≤ Cμ := fun x hx t ht ↦
    Real.norm_eq_abs _ ▸ (@hqM (x, t) ⟨hx, ht⟩ :
      ‖combinedPotential ρ₀ u₀ ρ_b u_b x t‖ ≤ Cμ)
  have hK : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hne := (Set.nonempty_Icc.mpr hab₁.le).prod (Set.nonempty_Icc.mpr hab₂.le)
  have hc₁ : Continuous (fun p ↦ ‖fderiv ℝ φ p (0, 1)‖) :=
    (hφ_c1.continuous.clm_apply continuous_const).norm
  have hc₂ : Continuous (fun p ↦ ‖fderiv ℝ φ p (1, 0)‖) :=
    (hφ_c1.continuous.clm_apply continuous_const).norm
  obtain ⟨p₁, _, hp₁⟩ := hK.exists_isMaxOn hne hc₁.continuousOn
  obtain ⟨p₂, _, hp₂⟩ := hK.exists_isMaxOn hne hc₂.continuousOn
  have hclamp : Measurable (fun p : ℝ × ℝ ↦
      (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
        ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
    ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
      fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
  have hm_meas : Measurable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) *
      massPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
    (hφ_c1.continuous.clm_apply continuous_const).measurable.mul
      ((measurable_massPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
  have hq_meas : Measurable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0) *
      momentumPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
    (hφ_c1.continuous.clm_apply continuous_const).measurable.mul
      ((measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
  have hmeas_B : MeasurableSet (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  set Cm := max (2 * Cμ) (4 * Cμ / a₁)
  set Cq := max (2 * Cμ) (4 * Cμ / a₂)
  refine ⟨?_, ?_⟩
  · refine (Integrable.of_bound hm_meas.aestronglyMeasurable
      (‖fderiv ℝ φ p₁ (0, 1)‖ * Cm) ?_).congr ?_
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hmeas_B] with p hp
      have hx_pos : 0 < p.1 := ha₁.trans hp.1.1
      have ht0 : 0 ≤ p.2 := (ha₂.trans hp.2.1).le
      have hb_up := (combinedPotential_sub_space_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by linarith [hp.1.1] : 0 < p.1 - a₁ / 2)
        hx_pos p.2).1
      have hb_low := (combinedPotential_sub_space_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos (by linarith : 0 < p.1 + 1) p.2).2
      have hring_up : p.1 - a₁ / 2 - p.1 = -(a₁ / 2) := by ring
      have hring_low : p.1 - (p.1 + 1) = -1 := by ring
      rw [hring_up] at hb_up
      rw [hring_low] at hb_low
      have h1 := hμ_le p.1 ⟨hx_pos.le, by linarith [hp.1.2]⟩ p.2 ⟨ht0, by linarith [hp.2.2]⟩
      have h2 := hμ_le (p.1 - a₁ / 2) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        p.2 ⟨ht0, by linarith [hp.2.2]⟩
      have h3 := hμ_le (p.1 + 1) ⟨by linarith, by linarith [hp.1.2]⟩
        p.2 ⟨ht0, by linarith [hp.2.2]⟩
      have hm_up : massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 ≤ 2 * Cμ := by
        linarith [neg_abs_le (combinedPotential ρ₀ u₀ ρ_b u_b (p.1 + 1) p.2),
          le_abs_self (combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2)]
      have hm_low : -(4 * Cμ / a₁) ≤ massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
        rw [← neg_div, div_le_iff₀ ha₁]
        have : -(2 * Cμ) ≤ (a₁ / 2) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
          linarith [le_abs_self (combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2),
            neg_abs_le (combinedPotential ρ₀ u₀ ρ_b u_b (p.1 - a₁ / 2) p.2)]
        linarith
      have hm_abs : |massPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cm := abs_le.mpr
        ⟨by linarith [le_max_right (2 * Cμ) (4 * Cμ / a₁)],
          hm_up.trans (le_max_left (2 * Cμ) (4 * Cμ / a₁))⟩
      rw [max_eq_right ht0, norm_mul]
      exact mul_le_mul (hp₁ ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩)
        (by simpa [Real.norm_eq_abs] using hm_abs) (norm_nonneg _) (norm_nonneg _)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hmeas_B] with p hp
      rw [max_eq_right (ha₂.trans hp.2.1).le]
  · refine (Integrable.of_bound hq_meas.aestronglyMeasurable
      (‖fderiv ℝ φ p₂ (1, 0)‖ * Cq) ?_).congr ?_
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hmeas_B] with p hp
      have hx_pos : 0 < p.1 := ha₁.trans hp.1.1
      have ht0 : 0 ≤ p.2 := (ha₂.trans hp.2.1).le
      have hb_up := (combinedPotential_sub_time_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos (p.2 - a₂ / 2) p.2).1
      have hb_low := (combinedPotential_sub_time_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos p.2 (p.2 + 1)).2
      have hring_up : p.2 - (p.2 - a₂ / 2) = a₂ / 2 := by ring
      have hring_low : p.2 + 1 - p.2 = 1 := by ring
      rw [hring_up] at hb_up
      rw [hring_low] at hb_low
      have h1 := hμ_le p.1 ⟨hx_pos.le, by linarith [hp.1.2]⟩ p.2 ⟨ht0, by linarith [hp.2.2]⟩
      have h2 := hμ_le p.1 ⟨hx_pos.le, by linarith [hp.1.2]⟩
        (p.2 - a₂ / 2) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have h3 := hμ_le p.1 ⟨hx_pos.le, by linarith [hp.1.2]⟩
        (p.2 + 1) ⟨by linarith, by linarith [hp.2.2]⟩
      have hq_up : momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 ≤ 4 * Cμ / a₂ := by
        rw [le_div_iff₀ ha₂]
        have : (a₂ / 2) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 ≤ 2 * Cμ := by
          linarith [le_abs_self (combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2),
            neg_abs_le (combinedPotential ρ₀ u₀ ρ_b u_b p.1 (p.2 - a₂ / 2))]
        linarith
      have hq_low : -(2 * Cμ) ≤ momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
        linarith [neg_abs_le (combinedPotential ρ₀ u₀ ρ_b u_b p.1 (p.2 + 1)),
          le_abs_self (combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2)]
      have hq_abs : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cq := abs_le.mpr
        ⟨by linarith [le_max_left (2 * Cμ) (4 * Cμ / a₂)],
          hq_up.trans (le_max_right (2 * Cμ) (4 * Cμ / a₂))⟩
      rw [max_eq_right ht0, norm_mul]
      exact mul_le_mul (hp₂ ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩)
        (by simpa [Real.norm_eq_abs] using hq_abs) (norm_nonneg _) (norm_nonneg _)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem hmeas_B] with p hp
      rw [max_eq_right (ha₂.trans hp.2.1).le]

/-- Weak first equation of the potential system: for any `C²` test function `φ : ℝ × ℝ → ℝ` with
compact support contained in `(0, ∞) × (0, ∞)`,
`(∫ p, ∂_t φ(p) * m(p.1, p.2)) + (∫ p, ∂_x φ(p) * q(p.1, p.2)) = 0`. -/
theorem integral_fderiv_massPotential_add_momentumPotential_eq_zero
    {φ : ℝ × ℝ → ℝ} (hφ_diff : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) +
      (∫ p, fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2) = 0 := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_subset_Ioi_prod hφ_supp hφ_pos
  have hB_meas : MeasurableSet (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hfderiv_notMem : ∀ p, p ∉ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ → fderiv ℝ φ p = 0 :=
    fun p hp ↦ fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hsupp hm)
  have hfderiv_zero : ∀ p ∉ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂, fderiv ℝ φ p = 0 :=
    fun p hp ↦ hfderiv_notMem p fun hm ↦ hp ⟨⟨hm.1.1, hm.1.2.le⟩, ⟨hm.2.1, hm.2.2.le⟩⟩
  have hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_diff.fderiv_right (by norm_num)
  obtain ⟨hF₁_B, hF₂_B⟩ := integrableOn_potentials_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hab₁ ha₂ hab₂ hφ_c1
  have hred₁ : (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
      ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
    rw [← MeasureTheory.integral_indicator hB_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ <;> simp [hp, hfderiv_zero p]
  have hred₂ : (∫ p, fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
      ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
    rw [← MeasureTheory.integral_indicator hB_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂ <;> simp [hp, hfderiv_zero p]
  rw [hred₁, hred₂, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hF₁_B, MeasureTheory.integral_prod _ hF₂_B]
  let H : ℝ × ℝ → ℝ := fun p ↦
    fderiv ℝ (fderiv ℝ φ) p (1, 0) (0, 1) * combinedPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  have hH_int : Integrable H ((volume.restrict (Set.Ioc a₁ b₁)).prod
      (volume.restrict (Set.Ioc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((((hφ_c1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
      continuous_const).continuousOn.mul
      ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).mono
        (Set.prod_mono (fun _ hx ↦ ha₁.le.trans (Set.mem_Icc.mp hx).1)
          (fun _ ht ↦ ha₂.le.trans (Set.mem_Icc.mp ht).1)))
      ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hslice₁ : ∀ t ∈ Set.Ioc a₂ b₂,
      (∫ x in Set.Ioc a₁ b₁, fderiv ℝ φ (x, t) (0, 1) * massPotential ρ₀ u₀ ρ_b u_b x t) =
        ∫ x in Set.Ioc a₁ b₁, H (x, t) := by
    intro t ht
    have ht0 : 0 ≤ t := (ha₂.trans ht.1).le
    let ψ₁ : ℝ → ℝ := fun x ↦ fderiv ℝ φ (x, t) (0, 1)
    have hψ₁ : ContDiff ℝ 1 ψ₁ :=
      (hφ_c1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have hG₁ : ContinuousOn (fun x ↦ -combinedPotential ρ₀ u₀ ρ_b u_b x t) (Set.Icc a₁ b₁) :=
      ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨ha₁.le.trans (Set.mem_Icc.mp hx).1, ht0⟩).neg
    have hibp := setIntegral_Ioc_mul_eq_neg_deriv_mul_of_monotone hab₁.le hψ₁
      (by dsimp only [ψ₁]; rw [hfderiv_notMem (a₁, t) (by simp)]; simp)
      (by dsimp only [ψ₁]; rw [hfderiv_notMem (b₁, t) (by simp)]; simp) hG₁
      (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
      fun x hx y hy ↦ by
        have hb := combinedPotential_sub_space_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (ha₁.trans hx.1)
          ((ha₁.trans hx.1).trans hy.1) t
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [hibp, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hd : HasDerivAt ψ₁ (fderiv ℝ (fderiv ℝ φ) (x, t) (1, 0) (0, 1)) x :=
      ((hφ_c1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
        (x := (x, t)).comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).clm_apply
        (hasDerivAt_const x ((0 : ℝ), (1 : ℝ))) |>.congr_deriv (by simp)
    dsimp only [H]; rw [hd.deriv]; ring
  have hslice₂ : ∀ x ∈ Set.Ioc a₁ b₁,
      (∫ t in Set.Ioc a₂ b₂, fderiv ℝ φ (x, t) (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b x t) =
        -∫ t in Set.Ioc a₂ b₂, H (x, t) := by
    intro x hx
    have hx_pos : 0 < x := ha₁.trans hx.1
    let ψ₂ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x, t) (1, 0)
    have hψ₂ : ContDiff ℝ 1 ψ₂ :=
      (hφ_c1.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hG₂ : ContinuousOn (fun t ↦ -combinedPotential ρ₀ u₀ ρ_b u_b x t) (Set.Icc a₂ b₂) :=
      ((continuousOn_combinedPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx_pos.le, ha₂.le.trans (Set.mem_Icc.mp ht).1⟩).neg
    have hibp := setIntegral_Ioc_mul_eq_neg_deriv_mul_of_monotone hab₂.le hψ₂
      (by dsimp only [ψ₂]; rw [hfderiv_notMem (x, a₂) (by simp)]; simp)
      (by dsimp only [ψ₂]; rw [hfderiv_notMem (x, b₂) (by simp)]; simp) hG₂
      (antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos).neg
      fun t _ s _ ↦ by
        have hb := combinedPotential_sub_time_bounds hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos t s
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have hlhs : (∫ t in Set.Ioc a₂ b₂, ψ₂ t * momentumPotential ρ₀ u₀ ρ_b u_b x t) =
        -∫ t in Set.Ioc a₂ b₂, ψ₂ t * (-momentumPotential ρ₀ u₀ ρ_b u_b x t) := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    rw [hlhs, hibp, neg_neg]
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hd : HasDerivAt ψ₂ (fderiv ℝ (fderiv ℝ φ) (x, t) (0, 1) (1, 0)) t :=
      ((hφ_c1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
        (x := (x, t)).comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).clm_apply
        (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))) |>.congr_deriv (by simp)
    have hsymm : fderiv ℝ (fderiv ℝ φ) (x, t) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ φ) (x, t) (1, 0) (0, 1) :=
      (hφ_diff.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    dsimp only [H]; rw [hd.deriv, hsymm]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hslice₁,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hslice₂,
    MeasureTheory.integral_neg, ← MeasureTheory.integral_prod_symm H hH_int,
    ← MeasureTheory.integral_prod H hH_int, add_neg_cancel]

end CombinedPotentialProperties

end Papers.arxiv_2104_10537
