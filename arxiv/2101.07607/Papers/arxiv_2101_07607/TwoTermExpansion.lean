module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Asymptotics.DeHaanZero
public import Papers.arxiv_2101_07607.Occupancy

/-!
# Karlin's First-Order Asymptotic and Two-Term De Haan Expansion

This module proves Karlin's first-order asymptotic equivalence $\Phi(1/x) \sim \vec\nu(x)$ and
$\mathrm{E}(K_n) \sim \vec\nu(1/n)$ under slow variation at $0^+$, and Theorem 1
(`\label{th:2nd-order}`) establishing the two-term Euler–Mascheroni asymptotic expansion
$\mathrm{E}(K_n) = \vec\nu(1/n) - c \gamma \ell(1/n) + o(\ell(1/n))$ for both random and fixed
probability weights on $\mathbb{N}$.

## Main declarations

- `Papers.«arxiv-2101.07607».karlin_isEquivalent_poissonizedMean`,
  `Papers.«arxiv-2101.07607».karlin_isEquivalent_expectedDistinct`,
  `Papers.«arxiv-2101.07607».karlin_isEquivalent_poissonizedMeanFixed`,
  `Papers.«arxiv-2101.07607».karlin_isEquivalent_expectedDistinctFixed`:
  Karlin's first-order equivalence $\Phi(1/x) \sim \vec\nu(x)$ and
  $\mathrm{E}(K_n) \sim \vec\nu(1/n)$.
- `Papers.«arxiv-2101.07607».tendsto_poissonizedMean_sub_meanTailCount_div`,
  `Papers.«arxiv-2101.07607».tendsto_expectedDistinct_two_term_div`,
  `Papers.«arxiv-2101.07607».isLittleO_expectedDistinct_two_term`,
  `Papers.«arxiv-2101.07607».theorem_two_term_expansion`:
  two-term Euler–Mascheroni expansion for random frequencies.
- `Papers.«arxiv-2101.07607».tendsto_expectedDistinctFixed_two_term_div`,
  `Papers.«arxiv-2101.07607».isLittleO_expectedDistinctFixed_two_term`,
  `Papers.«arxiv-2101.07607».theorem_two_term_expansion_fixed`:
  two-term Euler–Mascheroni expansion for fixed frequencies.

## Source correspondence

* `knasymptotics-210119.tex` (`arXiv:2101.07607v1`):
  - Karlin's first-order asymptotic (Section 2, lines 252–262):
    `karlin_isEquivalent_poissonizedMean`, `karlin_isEquivalent_expectedDistinct`,
    `karlin_isEquivalent_poissonizedMeanFixed`, `karlin_isEquivalent_expectedDistinctFixed`.
  - Theorem 1 (`\label{th:2nd-order}`, Section 2, lines 263–281, Appendix lines 944–980):
    `tendsto_poissonizedMean_sub_meanTailCount_div`, `tendsto_expectedDistinct_two_term_div`,
    `isLittleO_expectedDistinct_two_term`, `theorem_two_term_expansion`,
    `tendsto_expectedDistinctFixed_two_term_div`, `isLittleO_expectedDistinctFixed_two_term`,
    `theorem_two_term_expansion_fixed`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2101_07607
private lemma tendsto_one_div_natCast_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ (one_div (n : ℝ)).symm
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact one_div_pos.mpr (Nat.cast_pos.mpr hn)

/-- Karlin–Tauberian equivalence for the Poissonized mean: when `meanTailCount μ w` is slowly
varying at $0^+$, $\Phi(1 / x) \sim \vec\nu(x)$ as $x \to 0^+$. -/
theorem karlin_isEquivalent_poissonizedMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hsv : IsSlowlyVaryingAtZero (meanTailCount μ w)) :
    (fun x : ℝ ↦ poissonizedMean μ w x⁻¹) ~[𝓝[>] (0 : ℝ)] meanTailCount μ w := by
  let f : ℝ → ℝ := meanTailCount μ w
  have hf_anti : AntitoneOn f (Ioi 0) := meanTailCount_antitoneOn hw_meas hw_ae
  have hf_nn : ∀ x > 0, 0 ≤ f x := fun x _ ↦ meanTailCount_nonneg μ w x
  let L : ℝ → ℝ := fun u ↦ if 0 < u then f u⁻¹ else 0
  have hL_pos_eval : ∀ {u : ℝ}, 0 < u → L u = f u⁻¹ := fun hu ↦ by
    dsimp only [L]; split_ifs; rfl
  have hL_mono : Monotone L := by
    intro u₁ u₂ hu
    dsimp only [L]
    split_ifs with h₁ h₂ h₂
    · exact hf_anti (inv_pos.mpr h₂) (inv_pos.mpr h₁) (inv_anti₀ h₁ hu)
    · exact absurd (h₁.trans_le hu) h₂
    · exact hf_nn u₂⁻¹ (inv_pos.mpr h₂)
    · exact le_rfl
  have hL_sv : IsSlowlyVarying L :=
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hsv).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ (hL_pos_eval hu).symm)
  obtain ⟨T, hT_pos, hL_pos, hL_pot⟩ :=
    hL_sv.exists_potter_bound hL_mono.measurable one_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (-u) * (f (u * x) / f x)
  let bound : ℝ → ℝ := fun u ↦ Real.exp (-u) * (2 * u ^ (-(1 / 2 : ℝ)) + 1)
  have h_bound_int : Integrable bound ν := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u) * u ^ (-(1 / 2 : ℝ))) ν :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun _ _ ↦ by norm_num) measurableSet_Ioi
    exact ((h1.const_mul 2).add (integrableOn_exp_neg_Ioi 0)).congr
      (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply, bound]; ring)
  have hF_meas : ∀ᶠ x in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F x) ν := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h_int := integrableOn_exp_neg_mul_meanTailCount hw_meas hw_ae (inv_pos.mpr hx)
    have h_comp : IntegrableOn (fun u ↦ Real.exp (-(x⁻¹ * (x * u))) * f (x * u)) (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (fun y ↦ Real.exp (-(x⁻¹ * y)) * f y) 0 hx).mpr
        (by simpa only [mul_zero] using h_int)
    have h_u : Integrable (fun u ↦ Real.exp (-u) * f (u * x)) ν :=
      h_comp.congr_fun (fun u _ ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul, mul_comm x u])
        measurableSet_Ioi
    exact (h_u.div_const (f x)).aestronglyMeasurable.congr
      (Eventually.of_forall fun u ↦ by dsimp only [F]; ring)
  have hF_bd : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂ν, ‖F x u‖ ≤ bound u := by
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr hT_pos)] with x hx
    have hx_pos : 0 < x := hx.1
    have hx_inv_ge : T ≤ x⁻¹ := (le_inv_comm₀ hx_pos hT_pos).mp hx.2
    have hfx_pos : 0 < f x := by
      have hp := hL_pos x⁻¹ hx_inv_ge
      rwa [hL_pos_eval (inv_pos.mpr hx_pos), inv_inv] at hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hfux_nn : 0 ≤ f (u * x) := hf_nn (u * x) (mul_pos hu hx_pos)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (div_nonneg hfux_nn hfx_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    by_cases hu1 : u ≤ 1
    · have hux_pos : 0 < u * x := mul_pos hu hx_pos
      have hux_le : u * x ≤ T⁻¹ := (mul_le_of_le_one_left hx_pos.le hu1).trans hx.2
      have hp := hL_pot x⁻¹ hx_inv_ge (u * x)⁻¹ ((le_inv_comm₀ hux_pos hT_pos).mp hux_le)
      rw [hL_pos_eval (inv_pos.mpr hx_pos), hL_pos_eval (inv_pos.mpr hux_pos), inv_inv, inv_inv,
        show (u * x)⁻¹ / x⁻¹ = u⁻¹ by field_simp [hx_pos.ne', hu.ne'],
        max_rpow_eq_of_one_le ((one_le_inv₀ hu).mpr hu1) (by norm_num),
        Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hp
      linarith
    · push Not at hu1
      have hle1 : f (u * x) / f x ≤ 1 :=
        (div_le_one hfx_pos).mpr
          (hf_anti hx_pos (mul_pos hu hx_pos) (le_mul_of_one_le_left hx_pos.le hu1.le))
      have hpos_rpow : 0 ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
  have hF_lim : ∀ᵐ u ∂ν, Tendsto (fun x ↦ F x u) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-u) * 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact tendsto_const_nhds.mul (hsv.tendsto_div hu)
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd h_bound_int hF_lim
  have hint1 : ∫ u, Real.exp (-u) * (1 : ℝ) ∂ν = 1 := by
    simpa only [mul_one] using integral_exp_neg_Ioi_zero
  rw [hint1] at hdct
  refine isEquivalent_of_tendsto_one (hdct.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  change ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (f (u * x) / f x) = poissonizedMean μ w x⁻¹ / f x
  rw [poissonizedMean_eq_integral hw_meas hw_ae (inv_pos.mpr hx)]
  have hcov := integral_comp_mul_left_Ioi (fun y ↦ Real.exp (-(x⁻¹ * y)) * f y) 0 hx
  rw [mul_zero, smul_eq_mul] at hcov
  have hlhs : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * f (u * x) =
      x⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-(x⁻¹ * y)) * f y := by
    rw [← hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul, mul_comm u x]
  rw [show (fun u : ℝ ↦ Real.exp (-u) * (f (u * x) / f x)) =
      fun u ↦ (Real.exp (-u) * f (u * x)) / f x by ext u; ring,
    integral_div, hlhs]

/-- **Karlin's first-order asymptotic theorem** (random frequencies): if `meanTailCount μ w` is
slowly varying at $0^+$, then $\mathrm{E}(K_n) \sim \vec\nu(1 / n)$ as $n \to \infty$. -/
theorem karlin_isEquivalent_expectedDistinct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hsv : IsSlowlyVaryingAtZero (meanTailCount μ w)) :
    (fun n : ℕ ↦ expectedDistinct μ w n) ~[atTop]
      (fun n : ℕ ↦ meanTailCount μ w (1 / (n : ℝ))) := by
  have hphi_eq : (fun n : ℕ ↦ poissonizedMean μ w n) ~[atTop]
      (fun n : ℕ ↦ meanTailCount μ w (1 / (n : ℝ))) := by
    have hc := (karlin_isEquivalent_poissonizedMean hw_meas hw_ae hsv).comp_tendsto
      tendsto_one_div_natCast_nhdsGT_zero
    exact hc.congr_left (Eventually.of_forall fun n ↦ by simp [Function.comp_apply])
  have hdiff_o : (fun n : ℕ ↦ expectedDistinct μ w n - poissonizedMean μ w n) =o[atTop]
      (fun n : ℕ ↦ poissonizedMean μ w n) := by
    refine isLittleO_iff.mpr fun ε hε ↦ ?_
    have h2lim : Tendsto (fun t : ℝ ↦ 2 * t⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h2lim.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil N))] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN : N ≤ (n : ℝ) := Nat.le_of_ceil_le ((le_max_right _ _).trans hn)
    have h2n : 2 / (n : ℝ) ≤ ε := by
      simpa only [div_eq_mul_inv] using (hN (n : ℝ) hnN).le
    have hphi_nn : 0 ≤ poissonizedMean μ w n :=
      poissonizedMean_nonneg hw_ae (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hphi_nn]
    exact (abs_expectedDistinct_sub_poissonizedMean_le hw_meas hw_ae hn1).trans
      (mul_le_mul_of_nonneg_right h2n hphi_nn)
  exact hdiff_o.isEquivalent.trans hphi_eq

/-- Karlin–Tauberian equivalence for fixed frequencies: if `tailCountFixed w` is slowly varying at
$0^+$, then $\Phi(1 / x) \sim \vec\nu(x)$ as $x \to 0^+$. -/
theorem karlin_isEquivalent_poissonizedMeanFixed {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) (hsv : IsSlowlyVaryingAtZero (tailCountFixed w)) :
    (fun x : ℝ ↦ poissonizedMeanFixed w x⁻¹) ~[𝓝[>] (0 : ℝ)] tailCountFixed w := by
  have hm_eq : meanTailCount (Measure.dirac ()) (fun _ : Unit ↦ w) = tailCountFixed w :=
    funext (meanTailCount_dirac () (fun _ ↦ w))
  have hp_eq : poissonizedMean (Measure.dirac ()) (fun _ : Unit ↦ w) = poissonizedMeanFixed w :=
    funext (poissonizedMean_dirac () (fun _ ↦ w))
  have h := karlin_isEquivalent_poissonizedMean (μ := Measure.dirac ()) (w := fun _ : Unit ↦ w)
    (fun _ ↦ measurable_const) (Eventually.of_forall fun _ ↦ ⟨hw_nn, hw_sum⟩)
    (hm_eq.symm ▸ hsv)
  simpa only [hm_eq, hp_eq] using h

/-- **Karlin's first-order asymptotic theorem** (fixed frequencies): if `tailCountFixed w` is
slowly varying at $0^+$, then $\mathrm{E}(K_n) \sim \vec\nu(1 / n)$ as $n \to \infty$. -/
theorem karlin_isEquivalent_expectedDistinctFixed {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) (hsv : IsSlowlyVaryingAtZero (tailCountFixed w)) :
    (fun n : ℕ ↦ expectedDistinctFixed w n) ~[atTop]
      (fun n : ℕ ↦ tailCountFixed w (1 / (n : ℝ))) := by
  have hm_eq : meanTailCount (Measure.dirac ()) (fun _ : Unit ↦ w) = tailCountFixed w :=
    funext (meanTailCount_dirac () (fun _ ↦ w))
  have he_eq : expectedDistinct (Measure.dirac ()) (fun _ : Unit ↦ w) = expectedDistinctFixed w :=
    funext (expectedDistinct_dirac () (fun _ ↦ w))
  have h := karlin_isEquivalent_expectedDistinct (μ := Measure.dirac ()) (w := fun _ : Unit ↦ w)
    (fun _ ↦ measurable_const) (Eventually.of_forall fun _ ↦ ⟨hw_nn, hw_sum⟩)
    (hm_eq.symm ▸ hsv)
  simpa only [hm_eq, he_eq] using h

/-- Tauberian remainder limit for the Poissonized mean: when `meanTailCount μ w` belongs to
de Haan's class at $0^+$ with Borel measurable auxiliary function $\ell$ and index
$c \in \mathbb{R}$, $(\Phi(1 / x) - \vec\nu(x)) / \ell(x) \to -c \gamma$ as $x \to 0^+$. -/
theorem tendsto_poissonizedMean_sub_meanTailCount_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero (meanTailCount μ w) ℓ c) :
    Tendsto (fun x : ℝ ↦ (poissonizedMean μ w x⁻¹ - meanTailCount μ w x) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-c * Real.eulerMascheroniConstant)) := by
  have hlap := hdeHaan.tendsto_laplace_sub_div (meanTailCount_antitoneOn hw_meas hw_ae)
    (fun x _ ↦ meanTailCount_nonneg μ w x) hℓ_meas
  refine hlap.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [poissonizedMean_eq_integral hw_meas hw_ae (inv_pos.mpr hx)]

/-- Normalized two-term Euler–Mascheroni remainder limit for random frequencies: under de Haan
slow variation of `meanTailCount μ w` at $0^+$ with Borel measurable auxiliary function $\ell$ and
index $c \in \mathbb{R}$,
$(\mathrm{E}(K_n) - (\vec\nu(1 / n) - c \gamma \ell(1 / n))) / \ell(1 / n) \to 0$ as
$n \to \infty$. -/
theorem tendsto_expectedDistinct_two_term_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero (meanTailCount μ w) ℓ c) :
    Tendsto (fun n : ℕ ↦
      (expectedDistinct μ w n -
        (meanTailCount μ w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ)))) /
        ℓ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have hphi_sub := (tendsto_poissonizedMean_sub_meanTailCount_div hw_meas hw_ae hℓ_meas
    hdeHaan).comp tendsto_one_div_natCast_nhdsGT_zero
  have hmul_zero : Tendsto (fun x : ℝ ↦ (x * poissonizedMean μ w x⁻¹) / ℓ x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (hdeHaan.tendsto_mul_laplace_div_zero (meanTailCount_antitoneOn hw_meas hw_ae)
      (fun x _ ↦ meanTailCount_nonneg μ w x) hℓ_meas).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [poissonizedMean_eq_integral hw_meas hw_ae (inv_pos.mpr hx)]
  have hpoiss_err : Tendsto (fun n : ℕ ↦
      (expectedDistinct μ w n - poissonizedMean μ w n) / ℓ (1 / (n : ℝ))) atTop (𝓝 0) := by
    have hnorm := ((hmul_zero.comp tendsto_one_div_natCast_nhdsGT_zero).norm).const_mul 2
    rw [norm_zero, mul_zero] at hnorm
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr hn
    have hphi_nn : 0 ≤ poissonizedMean μ w n := poissonizedMean_nonneg hw_ae hn_pos.le
    dsimp only [Function.comp_apply]
    have hinv_n : (1 / (n : ℝ))⁻¹ = (n : ℝ) := by rw [one_div, inv_inv]
    rw [hinv_n, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), abs_of_nonneg hphi_nn]
    calc |expectedDistinct μ w n - poissonizedMean μ w n| / |ℓ (1 / (n : ℝ))|
        ≤ ((2 / (n : ℝ)) * poissonizedMean μ w n) / |ℓ (1 / (n : ℝ))| :=
          div_le_div_of_nonneg_right
            (abs_expectedDistinct_sub_poissonizedMean_le hw_meas hw_ae hn) (abs_nonneg _)
      _ = 2 * (1 / (n : ℝ) * poissonizedMean μ w n / |ℓ (1 / (n : ℝ))|) := by ring
  have hℓ_ne : ∀ᶠ n : ℕ in atTop, ℓ (1 / (n : ℝ)) ≠ 0 :=
    tendsto_one_div_natCast_nhdsGT_zero.eventually
      hdeHaan.isSignedSlowlyVaryingAtZero.eventually_ne_zero
  have hcomb := (hpoiss_err.add hphi_sub).sub
    (tendsto_const_nhds (x := -c * Real.eulerMascheroniConstant))
  rw [zero_add, sub_self] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hℓ_ne] with n hℓn
  dsimp only [Function.comp_apply]
  have hinv_n : (1 / (n : ℝ))⁻¹ = (n : ℝ) := by rw [one_div, inv_inv]
  rw [hinv_n]
  field_simp [hℓn]
  ring

/-- Little-$o$ form of the two-term Euler–Mascheroni expansion for random frequencies:
$\mathrm{E}(K_n) - (\vec\nu(1 / n) - c \gamma \ell(1 / n)) = o(\ell(1 / n))$ as $n \to \infty$. -/
theorem isLittleO_expectedDistinct_two_term {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero (meanTailCount μ w) ℓ c) :
    (fun n : ℕ ↦ expectedDistinct μ w n -
      (meanTailCount μ w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ))))
      =o[atTop] (fun n : ℕ ↦ ℓ (1 / (n : ℝ))) := by
  have hℓ_ne : ∀ᶠ n : ℕ in atTop, ℓ (1 / (n : ℝ)) ≠ 0 :=
    tendsto_one_div_natCast_nhdsGT_zero.eventually
      hdeHaan.isSignedSlowlyVaryingAtZero.eventually_ne_zero
  exact (isLittleO_iff_tendsto' (hℓ_ne.mono fun _ hn h0 ↦ absurd h0 hn)).mpr
    (tendsto_expectedDistinct_two_term_div hw_meas hw_ae hℓ_meas hdeHaan)

/-- **Two-term occupancy expansion (random frequencies)**: if `meanTailCount μ w` belongs to
de Haan's class at $0^+$ with Borel measurable signed slowly varying auxiliary function $\ell$ and
index $c \in \mathbb{R}$, then both the normalized quotient limit to $0$ and the little-$o$
expansion $\mathrm{E}(K_n) = \vec\nu(1 / n) - c \gamma \ell(1 / n) + o(\ell(1 / n))$ hold as
$n \to \infty$. -/
theorem theorem_two_term_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1)
    (hℓ_meas : Measurable ℓ) (hdeHaan : IsDeHaanAtZero (meanTailCount μ w) ℓ c) :
    Tendsto (fun n : ℕ ↦
        (expectedDistinct μ w n -
          (meanTailCount μ w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ)))) /
          ℓ (1 / (n : ℝ))) atTop (𝓝 0) ∧
      ((fun n : ℕ ↦ expectedDistinct μ w n -
        (meanTailCount μ w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ))))
        =o[atTop] (fun n : ℕ ↦ ℓ (1 / (n : ℝ)))) :=
  ⟨tendsto_expectedDistinct_two_term_div hw_meas hw_ae hℓ_meas hdeHaan,
    isLittleO_expectedDistinct_two_term hw_meas hw_ae hℓ_meas hdeHaan⟩

/-- Normalized two-term Euler–Mascheroni remainder limit for fixed frequencies:
$(\mathrm{E}(K_n) - (\vec\nu(1 / n) - c \gamma \ell(1 / n))) / \ell(1 / n) \to 0$ as
$n \to \infty$. -/
theorem tendsto_expectedDistinctFixed_two_term_div {w : ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1) (hℓ_meas : Measurable ℓ)
    (hdeHaan : IsDeHaanAtZero (tailCountFixed w) ℓ c) :
    Tendsto (fun n : ℕ ↦
      (expectedDistinctFixed w n -
        (tailCountFixed w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ)))) /
        ℓ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have hm_eq : meanTailCount (Measure.dirac ()) (fun _ : Unit ↦ w) = tailCountFixed w :=
    funext (meanTailCount_dirac () (fun _ ↦ w))
  have he_eq : expectedDistinct (Measure.dirac ()) (fun _ : Unit ↦ w) = expectedDistinctFixed w :=
    funext (expectedDistinct_dirac () (fun _ ↦ w))
  have h := tendsto_expectedDistinct_two_term_div (μ := Measure.dirac ()) (w := fun _ : Unit ↦ w)
    (fun _ ↦ measurable_const) (Eventually.of_forall fun _ ↦ ⟨hw_nn, hw_sum⟩) hℓ_meas
    (hm_eq.symm ▸ hdeHaan)
  simpa only [hm_eq, he_eq] using h

/-- Little-$o$ form of the two-term Euler–Mascheroni expansion for fixed frequencies:
$\mathrm{E}(K_n) - (\vec\nu(1 / n) - c \gamma \ell(1 / n)) = o(\ell(1 / n))$ as $n \to \infty$. -/
theorem isLittleO_expectedDistinctFixed_two_term {w : ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1) (hℓ_meas : Measurable ℓ)
    (hdeHaan : IsDeHaanAtZero (tailCountFixed w) ℓ c) :
    (fun n : ℕ ↦ expectedDistinctFixed w n -
      (tailCountFixed w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ))))
      =o[atTop] (fun n : ℕ ↦ ℓ (1 / (n : ℝ))) := by
  have hm_eq : meanTailCount (Measure.dirac ()) (fun _ : Unit ↦ w) = tailCountFixed w :=
    funext (meanTailCount_dirac () (fun _ ↦ w))
  have he_eq : expectedDistinct (Measure.dirac ()) (fun _ : Unit ↦ w) = expectedDistinctFixed w :=
    funext (expectedDistinct_dirac () (fun _ ↦ w))
  have h := isLittleO_expectedDistinct_two_term (μ := Measure.dirac ()) (w := fun _ : Unit ↦ w)
    (fun _ ↦ measurable_const) (Eventually.of_forall fun _ ↦ ⟨hw_nn, hw_sum⟩) hℓ_meas
    (hm_eq.symm ▸ hdeHaan)
  simpa only [hm_eq, he_eq] using h

/-- **Two-term occupancy expansion (fixed frequencies)**: if `tailCountFixed w` belongs to
de Haan's class at $0^+$ with Borel measurable signed slowly varying auxiliary function $\ell$ and
index $c \in \mathbb{R}$, then both the normalized quotient limit to $0$ and the little-$o$
expansion $\mathrm{E}(K_n) = \vec\nu(1 / n) - c \gamma \ell(1 / n) + o(\ell(1 / n))$ hold as
$n \to \infty$. -/
theorem theorem_two_term_expansion_fixed {w : ℕ → ℝ} {ℓ : ℝ → ℝ} {c : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1) (hℓ_meas : Measurable ℓ)
    (hdeHaan : IsDeHaanAtZero (tailCountFixed w) ℓ c) :
    Tendsto (fun n : ℕ ↦
        (expectedDistinctFixed w n -
          (tailCountFixed w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ)))) /
          ℓ (1 / (n : ℝ))) atTop (𝓝 0) ∧
      ((fun n : ℕ ↦ expectedDistinctFixed w n -
        (tailCountFixed w (1 / (n : ℝ)) - c * Real.eulerMascheroniConstant * ℓ (1 / (n : ℝ))))
        =o[atTop] (fun n : ℕ ↦ ℓ (1 / (n : ℝ)))) :=
  ⟨tendsto_expectedDistinctFixed_two_term_div hw_nn hw_sum hℓ_meas hdeHaan,
    isLittleO_expectedDistinctFixed_two_term hw_nn hw_sum hℓ_meas hdeHaan⟩

end Papers.arxiv_2101_07607
