module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Ducrot, Hao Kang, Pierre Magal, "A
   short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model",
   arXiv:2105.07478, https://arxiv.org/abs/2105.07478, DOI: https://doi.org/10.1090/proc/15892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07478.HopfBifurcation
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Intended-Domain Ricker Witness and Formal Errata Counterexamples

Concrete biological Hopf witness (`f(ν, w) = ν w e^{-w}`, `m = 1/2`, `b(a) = (1/6) a³ e^{-a/2}`,
`(ν₀, ω₀) = (e⁵, 1)`) for Theorem 4.1, plus formal counterexamples for `arXiv:2105.07478`
at `main.tex:275, 419, 580-589, 624`.

## Main declarations
- `Papers.«arxiv-2105.07478».rickerMortality`, `rickerFertility`, `isFertilityRegular_ricker`,
  `rickerBirth`, `isEquilibriumBranch_ricker`, `charFun_ricker`,
  `isHopfBifurcationPoint_ricker`, `exists_ricker_hopf_periodic_family`: Ricker + Gamma-3 witness.
- `Papers.«arxiv-2105.07478».erratum1_folland_endpoint_discrepancy`,
  `erratum1_printed_alpha_fails`, `erratum1_repaired_alpha_solves`: Erratum 1 counterexamples.
- `Papers.«arxiv-2105.07478».not_differentiableAt_delayAvgMap_zero_absSin`,
  `erratum2_delayAvg_deriv_ne_stieltjesDelay`: Erratum 2 counterexamples.

## Source correspondence & notes
- Assumption 3.2, Assumption 3.4, Assumption 3.7, Theorem 4.1 (`main.tex:279-535`):
  Ricker + Gamma-3 witness and `exists_ricker_hopf_periodic_family`.
- `main.tex:275, 419, 580-589, 624`: formal disproofs of the printed Erratum 1–2 formulas.
-/

public section

namespace Papers.arxiv_2105_07478

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

local instance instFactTwoPiPosEx : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Ioi0 : Set ℝ := Ioi (0 : ℝ)

private lemma integral_Ioi_eq_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g F : ℝ → E} (hg : Continuous g) (hint : IntegrableOn g Ioi0 volume)
    (hd : ∀ x, HasDerivAt F (g x) x) (hF : Tendsto F atTop (𝓝 0)) :
    (∫ x in Ioi0, g x) = -F 0 := by
  have hI (R : ℝ) : (∫ x in (0 : ℝ)..R, g x) = F R - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hg.intervalIntegrable 0 R)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
    (by simpa [hI] using hF.sub_const (F 0))

private theorem isBoundedVariationHalfLine_of_deriv {τ : ℝ → ℝ} (g g' : ℝ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hτ : ∀ x ≥ 0, τ x = g x) (hg : Continuous g) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Ioo 0 c, 0 ≤ g' x) (hneg : ∀ x ∈ Ioi c, g' x ≤ 0)
    (hg0 : ∀ x ≥ c, 0 ≤ g x) : IsBoundedVariationHalfLine τ := by
  have hmono : MonotoneOn g (Icc 0 c) := monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
    hg.continuousOn (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x).deriv]; exact hpos x hx
  have hanti : AntitoneOn g (Ici c) := antitoneOn_of_deriv_nonpos (convex_Ici c)
    hg.continuousOn (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hneg x hx
  have hext (x : ℝ) : halfLineConstExtend τ x = g (max x 0) := by
    by_cases hx : 0 ≤ x
    · rw [halfLineConstExtend_of_nonneg τ hx, hτ x hx, max_eq_left hx]
    · rw [halfLineConstExtend_of_neg τ (not_le.mp hx), hτ 0 le_rfl, max_eq_right (le_of_not_ge hx)]
  have hbv_left : BoundedVariationOn (halfLineConstExtend τ) (Iic c) :=
    MonotoneOn.boundedVariationOn (C := |g 0| + |g c|) (fun x hx y hy hxy ↦ by
      rw [hext x, hext y]; exact hmono ⟨le_max_right _ _, max_le hx hc⟩
        ⟨le_max_right _ _, max_le hy hc⟩ (max_le_max_right 0 hxy)) fun x hx ↦ by
      have h0 := hmono ⟨le_rfl, hc⟩ ⟨le_max_right _ _, max_le hx hc⟩ (le_max_right x 0)
      have h1 := hmono ⟨le_max_right _ _, max_le hx hc⟩ ⟨hc, le_rfl⟩ (max_le hx hc)
      rw [hext x]; exact abs_le.mpr ⟨by linarith [neg_abs_le (g 0), abs_nonneg (g c)],
        by linarith [le_abs_self (g c), abs_nonneg (g 0)]⟩
  have hbv_right : BoundedVariationOn (halfLineConstExtend τ) (Ici c) := by
    have hbg := MonotoneOn.boundedVariationOn (f := fun x ↦ -halfLineConstExtend τ x) (s := Ici c)
      (C := |g c|) (fun x hx y hy hxy ↦ neg_le_neg (by
        rw [hext x, hext y, max_eq_left (hc.trans hx), max_eq_left (hc.trans hy)]
        exact hanti hx hy hxy)) fun x hx ↦ by
          rw [abs_neg, hext x, max_eq_left (hc.trans hx), abs_of_nonneg (hg0 x hx)]
          exact (hanti (mem_Ici.mpr le_rfl) hx hx).trans (le_abs_self (g c))
    rw [show halfLineConstExtend τ = Neg.neg ∘ fun x ↦ -halfLineConstExtend τ x from
      funext fun x ↦ (neg_neg _).symm]
    exact isometry_neg.lipschitzWith.comp_boundedVariationOn hbg
  rw [← boundedVariationOn_halfLineConstExtend_iff, BoundedVariationOn, ← Iic_union_Ici (a := c),
    eVariationOn.union _ isGreatest_Iic isLeast_Ici]
  exact ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩

/-- Constant unit fertility rate `b(a) = 1` used in the Erratum 1 and Erratum 2 witnesses. -/
def expUnitFertility (_ : ℝ) : ℝ := 1

/-- Essential boundedness `expUnitFertility ∈ L^∞(0, ∞)`. -/
theorem memLp_expUnitFertility : MemLp expUnitFertility ⊤ halfLineMeasure :=
  memLp_top_of_bound aestronglyMeasurable_const 1 <|
    Eventually.of_forall fun _ ↦ by simp [expUnitFertility]

private theorem integrableOn_id_mul_exp_neg :
    IntegrableOn (fun a : ℝ ↦ a * Real.exp (-a)) Ioi0 volume := by
  simpa [fertilityKernel_apply, expUnitFertility] using
    integrableOn_pow_mul_fertilityKernel zero_lt_one memLp_expUnitFertility 1

/-! ### 1. Ricker + Gamma-3 Biological Witness -/

/-- Mortality rate `m = 1/2` for the concrete Ricker + Gamma-3 Gurtin-MacCamy witness. -/
noncomputable def rickerMortality : ℝ := 1 / 2

/-- Positivity of the Ricker mortality rate `m = 1/2`. -/
theorem rickerMortality_pos : 0 < rickerMortality := by rw [rickerMortality]; norm_num

/-- Gamma-3 fertility rate `b(a) = (1/6) a³ e^{-a/2}` on `[0, ∞)` (extended by `0` on `a < 0`). -/
noncomputable def rickerFertility (a : ℝ) : ℝ :=
  if 0 ≤ a then (1 / 6 : ℝ) * a ^ 3 * Real.exp (-(a / 2)) else 0

@[simp] theorem rickerFertility_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    rickerFertility a = (1 / 6 : ℝ) * a ^ 3 * Real.exp (-(a / 2)) := by simp [rickerFertility, ha]

/-- Nonnegativity of `rickerFertility`. -/
theorem rickerFertility_nonneg (a : ℝ) : 0 ≤ rickerFertility a := by
  by_cases ha : 0 ≤ a; · rw [rickerFertility_of_nonneg ha]; positivity
  · simp [rickerFertility, ha]

/-- Pointwise upper bound `rickerFertility a ≤ 8` on `ℝ`. -/
theorem rickerFertility_le_eight (a : ℝ) : rickerFertility a ≤ 8 := by
  by_cases ha : 0 ≤ a
  · rw [rickerFertility_of_nonneg ha, Real.exp_neg]
    have hpow := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 3
    norm_num [Nat.factorial] at hpow
    exact (mul_inv_le_iff₀ (Real.exp_pos (a / 2))).mpr (by linarith)
  · simp [rickerFertility, ha]

/-- Essential boundedness `rickerFertility ∈ L^∞(0, ∞)`. -/
theorem memLp_rickerFertility : MemLp rickerFertility ⊤ halfLineMeasure := by
  refine memLp_top_of_bound (Measurable.ite measurableSet_Ici ((measurable_const.mul
    (measurable_id.pow_const 3)).mul (measurable_id.div_const 2).neg.exp)
    measurable_const).aestronglyMeasurable 8 (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rickerFertility_nonneg a)]; exact rickerFertility_le_eight a

theorem fertilityKernel_ricker_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    fertilityKernel rickerMortality rickerFertility a = (1 / 6 : ℝ) * a ^ 3 * Real.exp (-a) := by
  rw [fertilityKernel_apply, rickerFertility_of_nonneg ha, rickerMortality, mul_assoc,
    ← Real.exp_add]; congr 2; ring_nf

private theorem integrableOn_cube_mul_exp_complex {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun l : ℝ ↦ (l : ℂ) ^ 3 * Complex.exp (-(w * (l : ℂ)))) Ioi0 volume := by
  refine (integrableOn_pow_mul_fertilityKernel hw memLp_expUnitFertility 3).mono'
    ((by fun_prop : Continuous fun l : ℝ ↦
      (l : ℂ) ^ 3 * Complex.exp (-(w * (l : ℂ)))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  rw [fertilityKernel_apply, expUnitFertility, one_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg hl.le,
    show (-(w * (l : ℂ))).re = -w.re * l by simp]

private theorem integral_Ioi_cube_mul_exp_complex {w : ℂ} (hw : 0 < w.re) :
    (∫ l in Ioi0, (l : ℂ) ^ 3 * Complex.exp (-(w * (l : ℂ)))) = 6 / w ^ 4 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let g : ℝ → ℂ := fun l ↦ (l : ℂ) ^ 3 * Complex.exp (-(w * (l : ℂ)))
  let F : ℝ → ℂ := fun l ↦ -(((l : ℂ) ^ 3 / w + 3 * (l : ℂ) ^ 2 / w ^ 2 +
    6 * (l : ℂ) / w ^ 3 + 6 / w ^ 4) * Complex.exp (-(w * (l : ℂ))))
  have hderiv (l : ℝ) : HasDerivAt F (g l) l := by
    have hl : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 l := Complex.ofRealCLM.hasDerivAt
    have hp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 3 / w + 3 * (x : ℂ) ^ 2 / w ^ 2 +
        6 * (x : ℂ) / w ^ 3 + 6 / w ^ 4)
        (3 * (l : ℂ) ^ 2 / w + 6 * (l : ℂ) / w ^ 2 + 6 / w ^ 3) l :=
      ((((hl.pow 3).div_const w).add (((hl.pow 2).const_mul 3).div_const (w ^ 2))).add
        ((hl.const_mul 6).div_const (w ^ 3))).add (hasDerivAt_const l _) |>.congr_deriv (by ring)
    have hin : HasDerivAt (fun x : ℝ ↦ -(w * (x : ℂ))) (-w) l := by
      simpa using (hl.const_mul (-w)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
    refine ((hp.mul hin.cexp).neg).congr_deriv ?_; dsimp only [g]; field_simp [hw0]; ring
  have hpow (n : ℕ) :
      Tendsto (fun R : ℝ ↦ (R : ℂ) ^ n * Complex.exp (-(w * (R : ℂ)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
      n).comp (tendsto_id.const_mul_atTop hw)).const_mul (w.re ^ n)⁻¹)
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, Complex.norm_exp,
      show (-(w * (R : ℂ))).re = -w.re * R by simp]
    simp only [mul_pow, ← neg_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hw.ne'),
      one_mul, le_rfl]
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    simpa using (((((hpow 3).const_mul w⁻¹).add ((hpow 2).const_mul (3 / w ^ 2))).add
      ((hpow 1).const_mul (6 / w ^ 3))).add ((hpow 0).const_mul (6 / w ^ 4))).neg.congr
      fun R ↦ by dsimp only [F]; ring
  simpa [g, F] using integral_Ioi_eq_neg_zero (by fun_prop : Continuous g)
    (integrableOn_cube_mul_exp_complex hw) hderiv hF_lim

private theorem integrableOn_rickerKernel :
    IntegrableOn (fertilityKernel rickerMortality rickerFertility) Ioi0 volume :=
  IntegrableOn.congr_fun (((integrableOn_cube_mul_exp_complex (w := 1) (by simp)).norm.const_mul
    (1 / 6 : ℝ)).mono' (by fun_prop : Continuous fun a : ℝ ↦ (1 / 6 : ℝ) * (a ^ 3 *
      Real.exp (-a))).aestronglyMeasurable <| Eventually.of_forall fun a ↦ by
        simp [Real.norm_eq_abs, Complex.norm_exp, Complex.norm_real])
    (fun a ha ↦ by rw [fertilityKernel_ricker_of_nonneg (le_of_lt ha)]; ring) measurableSet_Ioi

/-- Regularity and normalization (Assumption 3.2) for the Ricker + Gamma-3 kernel. -/
theorem isFertilityRegular_ricker : IsFertilityRegular rickerMortality rickerFertility where
  integrable_kernel := integrableOn_rickerKernel
  integral_kernel_eq_one := by
    have hc := Complex.ofRealCLM.integral_comp_comm integrableOn_rickerKernel
    have hfun : (fun a : ℝ ↦ (fertilityKernel rickerMortality rickerFertility a : ℂ)) =ᵐ[
        volume.restrict Ioi0]
        fun a : ℝ ↦ ((1 / 6 : ℝ) : ℂ) * ((a : ℂ) ^ 3 * Complex.exp (-((1 : ℂ) * (a : ℂ)))) :=
      (ae_restrict_iff' measurableSet_Ioi).2 <| Eventually.of_forall fun a ha ↦ by
        dsimp only; rw [fertilityKernel_ricker_of_nonneg (le_of_lt ha)]; push_cast; simp; ring
    simp only [Complex.ofRealCLM_apply] at hc
    rw [integral_congr_ae hfun, integral_const_mul,
      integral_Ioi_cube_mul_exp_complex (w := 1) (by simp)] at hc
    exact_mod_cast (by rw [← hc]; norm_num :
      ((∫ a in Ioi0, fertilityKernel rickerMortality rickerFertility a : ℝ) : ℂ) = 1)
  rightContinuous_ageWeighted a ha :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 4 * Real.exp (-t)).continuousWithinAt
      |>.congr (fun x hx ↦ by rw [ageWeightedKernel_def,
        fertilityKernel_ricker_of_nonneg (ha.trans hx)]; ring)
      (by rw [ageWeightedKernel_def, fertilityKernel_ricker_of_nonneg ha]; ring)
  bv_ageWeighted := isBoundedVariationHalfLine_of_deriv
    (fun t : ℝ ↦ (1 / 6 : ℝ) * t ^ 4 * Real.exp (-t))
    (fun x : ℝ ↦ (1 / 6 : ℝ) * x ^ 3 * (4 - x) * Real.exp (-x)) (c := 4) (by norm_num)
    (fun x hx ↦ by rw [ageWeightedKernel_def, fertilityKernel_ricker_of_nonneg hx]; ring)
    (by fun_prop) (fun x ↦ (((hasDerivAt_pow 4 x).const_mul (1 / 6 : ℝ)).mul
      (by simpa using (hasDerivAt_neg x).exp)).congr_deriv (by ring))
    (fun x hx ↦ by have : 0 ≤ x := hx.1.le; have : 0 ≤ 4 - x := sub_nonneg.mpr hx.2.le; positivity)
    (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (by
      have := pow_nonneg (by linarith [mem_Ioi.mp hx] : 0 ≤ x) 3
      nlinarith [mem_Ioi.mp hx]) (Real.exp_pos _).le)
    (fun x hx ↦ by have : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 4).trans hx; positivity)

/-- Ricker birth nonlinearity `f(ν, w) = ν w e^{-w}`. -/
noncomputable def rickerBirth (p : ℝ × ℝ) : ℝ := p.1 * p.2 * Real.exp (-p.2)

/-- `C²` regularity of `rickerBirth`. -/
theorem contDiff_rickerBirth : ContDiff ℝ 2 rickerBirth :=
  (contDiff_fst.mul contDiff_snd).mul contDiff_snd.neg.exp

/-- Partial derivative `∂_w f(ν, w) = ν (1 - w) e^{-w}` of the Ricker birth law. -/
theorem partialW_rickerBirth (ν w : ℝ) :
    partialW rickerBirth ν w = ν * (1 - w) * Real.exp (-w) := by
  rw [partialW_def]; exact (((hasDerivAt_id' w).const_mul ν |>.mul
    (by simpa using (hasDerivAt_neg w).exp)).congr_deriv (by ring) :
    HasDerivAt (fun y : ℝ ↦ rickerBirth (ν, y)) _ w).deriv

/-- Equilibrium parameter interval `I = (1, ∞)` for the positive Ricker equilibrium branch. -/
def rickerInterval : Set ℝ := Ioi 1

/-- Positive Ricker equilibrium branch `w̄_ν = log ν` on `(1, ∞)`. -/
noncomputable def rickerEquilibrium (ν : ℝ) : ℝ := Real.log ν

/-- Verification of Assumption 3.4 for `rickerBirth`, `rickerInterval`, `rickerEquilibrium`. -/
theorem isEquilibriumBranch_ricker :
    IsEquilibriumBranch rickerBirth rickerInterval rickerEquilibrium where
  isOpen_interval := isOpen_Ioi; ordConnected_interval := ordConnected_Ioi
  fixedPoint_eq ν hν := by
    have hν0 : 0 < ν := lt_trans zero_lt_one hν
    rw [rickerEquilibrium, rickerBirth, Real.exp_neg, Real.exp_log hν0]; field_simp [hν0.ne']
  contDiffOn_wBar := Real.contDiffOn_log.mono fun _ hx ↦ (lt_trans zero_lt_one hx).ne'

/-- Derivative along the positive Ricker equilibrium branch: `∂_w f(ν, log ν) = 1 - log ν`. -/
theorem partialW_rickerBirth_equilibrium {ν : ℝ} (hν : 0 < ν) :
    partialW rickerBirth ν (rickerEquilibrium ν) = 1 - Real.log ν := by
  rw [partialW_rickerBirth, rickerEquilibrium, Real.exp_neg, Real.exp_log hν]; field_simp [hν.ne']

/-- Critical Hopf bifurcation parameter `ν₀ = e⁵` for the Ricker + Gamma-3 model. -/
noncomputable def rickerCritParam : ℝ := Real.exp 5

/-- Critical Hopf bifurcation frequency `ω₀ = 1` for the Ricker + Gamma-3 model. -/
noncomputable def rickerCritFreq : ℝ := 1

/-- At `ν₀ = e⁵`, the equilibrium birth rate is `w̄_{e⁵} = 5 > 0`. -/
theorem rickerEquilibrium_critParam : rickerEquilibrium rickerCritParam = 5 := by
  rw [rickerEquilibrium, rickerCritParam, Real.log_exp]

/-- Exact closed-form characteristic function `Δ(ν, z) = 1 - (1 - log ν) / (1 + z)⁴` on
`ν > 1` and `z ∈ spectralHalfPlane rickerMortality`. -/
theorem charFun_ricker {ν : ℝ} (hν : 1 < ν) {z : ℂ} (hz : z ∈ spectralHalfPlane rickerMortality) :
    charFun rickerMortality rickerFertility rickerBirth rickerEquilibrium ν z =
      1 - ((1 - Real.log ν : ℝ) : ℂ) / (1 + z) ^ 4 := by
  have hwre : 0 < (1 + z).re := by
    rw [mem_spectralHalfPlane_iff, rickerMortality] at hz
    simp only [Complex.add_re, Complex.one_re]; linarith
  rw [charFun_def, partialW_rickerBirth_equilibrium (lt_trans zero_lt_one hν)]
  have hcongr : Set.EqOn (fun l : ℝ ↦ (rickerFertility l : ℂ) *
      Complex.exp (-(((rickerMortality : ℂ) + z) * (l : ℂ))))
      (fun l : ℝ ↦ ((1 / 6 : ℝ) : ℂ) * ((l : ℂ) ^ 3 * Complex.exp (-((1 + z) * (l : ℂ)))))
      Ioi0 := fun l hl ↦ by
    dsimp only; rw [rickerFertility_of_nonneg (le_of_lt hl), rickerMortality]; push_cast
    simp only [mul_assoc, ← Complex.exp_add]; congr 3; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_cube_mul_exp_complex hwre]
  have hz4 : (1 + z) ^ 4 ≠ 0 := pow_ne_zero 4 fun h ↦ by
    have hre := congrArg Complex.re h; simp only [Complex.zero_re] at hre; linarith
  field_simp [hz4]; norm_num; ring

/-- Verification of Assumption 3.7 at `(ν₀, ω₀) = (e⁵, 1)` for the Ricker + Gamma-3 model. -/
theorem isHopfBifurcationPoint_ricker :
    IsHopfBifurcationPoint rickerMortality rickerFertility rickerBirth
      rickerInterval rickerEquilibrium rickerCritParam rickerCritFreq := by
  have hmem : rickerCritParam ∈ rickerInterval := by
    rw [rickerCritParam, rickerInterval, mem_Ioi]; exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hΩ (y : ℝ) : (y : ℂ) * Complex.I ∈ spectralHalfPlane rickerMortality := by
    simp [rickerMortality]
  have hI4 : (1 + Complex.I) ^ 4 = -4 := by apply Complex.ext <;> norm_num [pow_succ]
  have h1I : (1 + Complex.I) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hchar (z : ℂ) (hz : z ∈ spectralHalfPlane rickerMortality) :
      charFun rickerMortality rickerFertility rickerBirth rickerEquilibrium rickerCritParam z =
        1 + 4 / (1 + z) ^ 4 := by
    rw [charFun_ricker hmem hz, rickerCritParam, Real.log_exp]; push_cast; ring
  have hdz : deriv (charFun rickerMortality rickerFertility rickerBirth rickerEquilibrium
      rickerCritParam) Complex.I = -16 / (1 + Complex.I) ^ 5 := by
    have hΩ_open : IsOpen (spectralHalfPlane rickerMortality) := by
      rw [spectralHalfPlane_def]; exact isOpen_Ioi.preimage Complex.continuous_re
    have hev : charFun rickerMortality rickerFertility rickerBirth rickerEquilibrium rickerCritParam
        =ᶠ[𝓝 Complex.I] fun z : ℂ ↦ 1 + 4 / (1 + z) ^ 4 :=
      Eventually.mono (hΩ_open.mem_nhds (by simpa using hΩ 1 : Complex.I ∈ _)) hchar
    have hpow : HasDerivAt (fun z : ℂ ↦ (1 + z) ^ 4) (4 * (1 + Complex.I) ^ 3) Complex.I := by
      simpa using ((hasDerivAt_id Complex.I).const_add (1 : ℂ)).fun_pow 4
    have hfull : HasDerivAt (fun z : ℂ ↦ 1 + 4 / (1 + z) ^ 4) (-16 / (1 + Complex.I) ^ 5)
        Complex.I :=
      (((hpow.inv (pow_ne_zero 4 h1I)).const_mul 4).const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]) |>.congr_deriv
          (by field_simp [h1I]; ring)
    exact (hfull.congr_of_eventuallyEq hev).deriv
  refine
    { mem_interval := hmem, omega_pos := by rw [rickerCritFreq]; exact zero_lt_one
      charFun_eq_zero := by
        rw [hchar _ (by simpa [rickerCritFreq] using hΩ 1), rickerCritFreq, Complex.ofReal_one,
          one_mul, hI4]; norm_num
      nonresonance := fun k hk hzero ↦ by
        rw [hchar _ (by simpa [rickerCritFreq, mul_assoc] using hΩ k), rickerCritFreq,
          Complex.ofReal_one, mul_one] at hzero
        have hne : (1 + (k : ℂ) * Complex.I) ^ 4 ≠ 0 := pow_ne_zero 4 fun h ↦ by
          have := congrArg Complex.re h; simp at this
        have hmul := congrArg (· * (1 + (k : ℂ) * Complex.I) ^ 4) hzero
        rw [add_mul, one_mul, div_mul_cancel₀ _ hne, zero_mul, add_eq_zero_iff_eq_neg] at hmul
        have hnorm := congrArg Complex.normSq hmul
        rw [map_pow, show Complex.normSq (1 + (k : ℂ) * Complex.I) = 1 + (k : ℝ) ^ 2 by
          simp [Complex.normSq_apply, sq], show Complex.normSq (-4 : ℂ) = 16 by norm_num] at hnorm
        have h16 : (1 + k ^ 2) ^ 4 = 2 ^ 4 := by exact_mod_cast hnorm
        have h2 := Nat.pow_left_injective (by norm_num : 4 ≠ 0) h16
        apply hk; nlinarith
      simple_root := by
        rw [rickerCritFreq, Complex.ofReal_one, one_mul, hdz]
        exact div_ne_zero (by norm_num) (pow_ne_zero 5 h1I)
      transversality := ?_ }
  have hp : rickerCritParam ≠ 0 := by rw [rickerCritParam]; positivity
  have hdnu : deriv (fun ν : ℝ ↦ charFun rickerMortality rickerFertility rickerBirth
      rickerEquilibrium ν ((rickerCritFreq : ℂ) * Complex.I)) rickerCritParam =
      -((4 * rickerCritParam : ℝ) : ℂ)⁻¹ := by
    have hev : (fun ν : ℝ ↦ charFun rickerMortality rickerFertility rickerBirth rickerEquilibrium ν
        ((rickerCritFreq : ℂ) * Complex.I)) =ᶠ[𝓝 rickerCritParam]
        fun ν : ℝ ↦ ((1 + (1 - Real.log ν) / 4 : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hmem] with ν hν
      rw [charFun_ricker hν (by simpa [rickerCritFreq] using hΩ 1), rickerCritFreq,
        Complex.ofReal_one, one_mul, hI4]; push_cast; ring
    have hreal : HasDerivAt (fun ν : ℝ ↦ 1 + (1 - Real.log ν) / 4)
        (-(4 * rickerCritParam)⁻¹) rickerCritParam :=
      (((hasDerivAt_const rickerCritParam (1 : ℝ)).sub (Real.hasDerivAt_log hp)).div_const
        4).const_add 1 |>.congr_deriv (by rw [zero_sub]; ring)
    simpa [Complex.ofReal_neg] using ((hreal.ofReal_comp).congr_of_eventuallyEq hev).deriv
  have h4div : (-16 : ℂ) / (1 + Complex.I) ^ 5 = 2 - 2 * Complex.I := by
    rw [pow_succ, hI4]; field_simp [h1I]; apply Complex.ext <;> norm_num
  rw [hdnu, rickerCritFreq, Complex.ofReal_one, one_mul, hdz, h4div,
    show star (2 - 2 * Complex.I) = 2 + 2 * Complex.I by apply Complex.ext <;> norm_num,
    ← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  norm_num [hp]

/-- End-to-end instantiation of Theorem 4.1 on the Ricker + Gamma-3 witness. -/
theorem exists_ricker_hopf_periodic_family :
    ∃ (δ : ℝ) (ν ω : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → StateSpaceZero),
      0 < δ ∧ (ContDiffOn ℝ 1 ν (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 ω (Ioo (-δ) δ)) ∧
      (ν 0 = rickerCritParam ∧ ω 0 = rickerCritFreq) ∧
      (∀ s ∈ Ioo (-δ) δ, ν s ∈ rickerInterval ∧ 0 < ω s ∧
        IsClassicalPeriodicSolution rickerMortality rickerFertility rickerBirth
          (ν s) (2 * Real.pi / ω s) (u s) ∧
        ∃ hv : IsAbstractCauchySolution rickerMortality rickerFertility rickerBirth (ν s) (v s),
          ∀ t, (TauCeti.W1p.value (ageSobolevEquivDomain.symm
            ⟨(v s t : StateSpace), hv.mem_domain t⟩) : ℝ → ℝ) =ᵐ[halfLineMeasure] u s t) ∧
      (∀ t, ∀ a ≥ 0, u 0 t a = 5 * Real.exp (-(1 / 2 : ℝ) * a)) ∧
      (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → ¬ ∃ c : ℝ, ∀ t, u s t 0 = c) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t a, 0 < u s t a) := by
  have hw0 : 0 < rickerEquilibrium rickerCritParam := by rw [rickerEquilibrium_critParam]; norm_num
  obtain ⟨δ, ν, ω, u, v, hδ, hc1, h0, hsol, heq0, hnc, hpos⟩ :=
    hopf_bifurcation_gurtin_maccamy rickerMortality_pos memLp_rickerFertility
      contDiff_rickerBirth isFertilityRegular_ricker isEquilibriumBranch_ricker
      isHopfBifurcationPoint_ricker
  exact ⟨δ, ν, ω, u, v, hδ, hc1, h0, hsol, fun t a ha ↦ by
    simpa [equilibriumDensity_apply, rickerEquilibrium_critParam, rickerMortality] using
      heq0 t a ha, hnc, hpos hw0⟩

/-! ### 2. Erratum 1 Counterexamples (`main.tex:275, 419`) -/

/-- Right-continuous unit step function `1_{[1, ∞)}` used to test the endpoint of `(3.1)`. -/
noncomputable def unitStepAtOne (a : ℝ) : ℝ := if 1 ≤ a then 1 else 0

/-- Right-continuity of `unitStepAtOne` on `ℝ`. -/
theorem unitStepAtOne_rightContinuous (a : ℝ) :
    ContinuousWithinAt unitStepAtOne (Ici a) a := by
  by_cases ha1 : 1 ≤ a
  · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun x hx ↦ by simp [unitStepAtOne, ha1.trans hx]) (by simp [unitStepAtOne, ha1])
  · exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp ha1)))
        fun x hx ↦ by simp [unitStepAtOne, not_le.mpr hx]) (by simp [unitStepAtOne, ha1])

/-- Bounded variation of `unitStepAtOne` on `[0, ∞)`. -/
theorem unitStepAtOne_bv : IsBoundedVariationHalfLine unitStepAtOne := by
  rw [← boundedVariationOn_halfLineConstExtend_iff]
  have heq (z : ℝ) : halfLineConstExtend unitStepAtOne z = unitStepAtOne z := by
    by_cases hz : 0 ≤ z; · exact halfLineConstExtend_of_nonneg unitStepAtOne hz
    · rw [halfLineConstExtend_of_neg unitStepAtOne (not_le.mp hz)]
      simp [unitStepAtOne, show ¬(1 ≤ z) by linarith [not_le.mp hz]]
  exact (Monotone.monotoneOn (fun x y hxy ↦ by
    rw [heq x, heq y]; by_cases hx : 1 ≤ x; · simp [unitStepAtOne, hx, hx.trans hxy]
    · by_cases hy : 1 ≤ y <;> simp [unitStepAtOne, hx, hy]) univ).boundedVariationOn (C := 1)
    fun x _ ↦ by rw [heq x]; by_cases hx1 : 1 ≤ x <;> simp [unitStepAtOne, hx1]

/-- Left limit of `unitStepAtOne` at `1` equals `0`. -/
theorem unitStepAtOne_leftLim_one : Function.leftLim unitStepAtOne 1 = 0 :=
  leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
    Eventually.mono self_mem_nhdsWithin fun x hx ↦ by simp [unitStepAtOne, not_le.mpr hx])

/-- Counterexample for `main.tex:275`: on `(0, 1]` with `F = 1_{[1, ∞)}` and `G ≡ 1`,
`∫_{(0, 1]} 1 dμ_F = 1 ≠ 0 = [G(1) F(1-) - G(0) F(0+)] - ∫_0^1 G' F ds`. -/
theorem erratum1_folland_endpoint_discrepancy :
    ∫ᵛ s, Set.indicator (Ioc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)) s
        ∂•halfLineStieltjesMeasure unitStepAtOne ≠
      (1 : ℝ) * Function.leftLim unitStepAtOne 1 - (1 : ℝ) * unitStepAtOne 0 -
        ∫ s in (0 : ℝ)..1, deriv (fun _ : ℝ ↦ (1 : ℝ)) s * unitStepAtOne s := by
  have hibp := integral_Ioc_halfLineStieltjesMeasure_ibp unitStepAtOne_bv
    (fun a _ ↦ unitStepAtOne_rightContinuous a) (contDiff_const (c := (1 : ℝ))) le_rfl zero_lt_one
  rw [show unitStepAtOne 1 = 1 by simp [unitStepAtOne],
    show unitStepAtOne 0 = 0 by simp [unitStepAtOne]] at hibp
  rw [unitStepAtOne_leftLim_one, show unitStepAtOne 0 = 0 by simp [unitStepAtOne]]
  simp only [deriv_const', zero_mul, intervalIntegral.integral_zero, sub_zero, mul_one,
    mul_zero] at hibp ⊢
  rw [hibp]; norm_num

/-- Regularity (Assumption 3.2) for `m = 1` and `b ≡ 1`. -/
theorem isFertilityRegular_expUnit : IsFertilityRegular 1 expUnitFertility where
  integrable_kernel := (integrableOn_exp_neg_Ioi 0).congr_fun
    (fun a _ ↦ by simp [fertilityKernel_apply, expUnitFertility]) measurableSet_Ioi
  integral_kernel_eq_one := (setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
    simp [fertilityKernel_apply, expUnitFertility]).trans integral_exp_neg_Ioi_zero
  rightContinuous_ageWeighted a _ :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousWithinAt.congr
      (fun x _ ↦ by simp [ageWeightedKernel_apply, expUnitFertility])
      (by simp [ageWeightedKernel_apply, expUnitFertility])
  bv_ageWeighted := isBoundedVariationHalfLine_of_deriv
    (fun t : ℝ ↦ t * Real.exp (-t)) (fun x : ℝ ↦ (1 - x) * Real.exp (-x)) (c := 1) zero_le_one
    (fun x _ ↦ by simp [ageWeightedKernel_apply, expUnitFertility]) (by fun_prop)
    (fun x ↦ ((hasDerivAt_id' x).mul (by simpa using (hasDerivAt_neg x).exp)).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le)
    (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.mp hx]) (Real.exp_pos _).le)
    (fun x hx ↦ mul_nonneg (zero_le_one.trans hx) (Real.exp_pos _).le)

/-- Linear birth nonlinearity `f(ν, w) = (1/2) w` for the Erratum 1 resolvent sign check. -/
noncomputable def erratum1Birth (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * p.2

/-- Nonhomogeneous RHS density `ψ(s) = e^{-s}` for the Erratum 1 resolvent sign check. -/
noncomputable def erratum1RhsDensity (s : ℝ) : ℝ := Real.exp (-s)

private theorem memLp_erratum1RhsDensity : MemLp erratum1RhsDensity 1 halfLineMeasure :=
  memLp_one_iff_integrable.mpr (integrableOn_exp_neg_Ioi 0)

/-- Nonhomogeneous RHS state `(0, ψ)` in `StateSpace` with `ψ(s) = e^{-s}`. -/
noncomputable def erratum1RhsState : StateSpace :=
  WithLp.toLp 1 (0, memLp_erratum1RhsDensity.toLp erratum1RhsDensity)

/-- Candidate boundary scalar `α₁` produced by the printed `-` sign at `main.tex:419` for
`m = 1, b ≡ 1, f(ν, w) = (1/2) w, w̄ ≡ 0, ν = 0, z = 0, α = 0, ψ(s) = e^{-s}` (`= -1`). -/
noncomputable def erratum1AlphaPrinted : ℂ :=
  (charFun 1 expUnitFertility erratum1Birth (fun _ ↦ 0) 0 0)⁻¹ *
    ((0 : ℂ) - (partialW erratum1Birth 0 0 : ℂ) * ∫ a in Ioi0, (expUnitFertility a : ℂ) *
      ∫ s in (0 : ℝ)..a, Complex.exp (-(((0 : ℂ) + 1) * ((a - s : ℝ) : ℂ))) *
        (erratum1RhsDensity s : ℂ))

/-- Repaired boundary scalar `α₁` with the `+` sign from `(1 - K)⁻¹ = 1 + Δ⁻¹ K` (`= 1`). -/
noncomputable def erratum1AlphaRepaired : ℂ :=
  (charFun 1 expUnitFertility erratum1Birth (fun _ ↦ 0) 0 0)⁻¹ *
    ((0 : ℂ) + (partialW erratum1Birth 0 0 : ℂ) * ∫ a in Ioi0, (expUnitFertility a : ℂ) *
      ∫ s in (0 : ℝ)..a, Complex.exp (-(((0 : ℂ) + 1) * ((a - s : ℝ) : ℂ))) *
        (erratum1RhsDensity s : ℂ))

private theorem partialW_erratum1Birth : partialW erratum1Birth 0 0 = 1 / 2 := by
  rw [partialW_def]; exact (by simpa [erratum1Birth] using
    (hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2 : ℝ) :
    HasDerivAt (fun y : ℝ ↦ erratum1Birth (0, y)) (1 / 2 : ℝ) 0).deriv

private theorem integral_Ioi_id_mul_exp_neg : (∫ a in Ioi0, a * Real.exp (-a)) = 1 := by
  let F : ℝ → ℝ := fun a ↦ -(a + 1) * Real.exp (-a)
  have hsum : Tendsto (fun R : ℝ ↦ -(R ^ 1 * Real.exp (-R)) - Real.exp (-R)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.sub
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
  simpa [F] using integral_Ioi_eq_neg_zero (F := F)
    (by fun_prop : Continuous fun a : ℝ ↦ a * Real.exp (-a)) integrableOn_id_mul_exp_neg
    (fun a ↦ (((hasDerivAt_id' a).add_const 1).fun_neg.mul
      (by simpa using (hasDerivAt_neg a).exp)).congr_deriv (by ring))
    (hsum.congr fun R ↦ by dsimp only [F]; ring)

private theorem erratum1_volterra_eq :
    (∫ a in Ioi0, (expUnitFertility a : ℂ) *
      ∫ s in (0 : ℝ)..a, Complex.exp (-(((0 : ℂ) + 1) * ((a - s : ℝ) : ℂ))) *
        (erratum1RhsDensity s : ℂ)) = 1 := by
  have hinner (a : ℝ) : (∫ s in (0 : ℝ)..a, Complex.exp (-(((0 : ℂ) + 1) * ((a - s : ℝ) : ℂ))) *
      (erratum1RhsDensity s : ℂ)) = ((a * Real.exp (-a) : ℝ) : ℂ) := by
    rw [show (fun s : ℝ ↦ Complex.exp (-(((0 : ℂ) + 1) * ((a - s : ℝ) : ℂ))) *
        (erratum1RhsDensity s : ℂ)) = fun _ ↦ (Real.exp (-a) : ℂ) from funext fun s ↦ by
      rw [erratum1RhsDensity, zero_add, one_mul, Complex.ofReal_exp, Complex.ofReal_exp,
        ← Complex.exp_add]; congr 1; push_cast; ring,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, Complex.ofReal_mul,
      Complex.ofReal_exp]
  simp_rw [hinner, expUnitFertility, Complex.ofReal_one, one_mul]
  have hc := Complex.ofRealCLM.integral_comp_comm integrableOn_id_mul_exp_neg
  simp only [Complex.ofRealCLM_apply] at hc
  rw [hc, integral_Ioi_id_mul_exp_neg, Complex.ofReal_one]

/-- At `z = 0`, `0 ∈ spectralHalfPlane 1` and `charFun 1 expUnitFertility erratum1Birth 0 0 0`
equals `1/2`. -/
theorem erratum1_charFun_zero :
    (0 : ℂ) ∈ spectralHalfPlane 1 ∧
      charFun 1 expUnitFertility erratum1Birth (fun _ ↦ 0) 0 0 = 1 / 2 := by
  refine ⟨by simp, ?_⟩
  rw [charFun_def, partialW_erratum1Birth, show (fun l : ℝ ↦ (expUnitFertility l : ℂ) *
      Complex.exp (-((((1 : ℝ) : ℂ) + 0) * (l : ℂ)))) = fun l : ℝ ↦ ((Real.exp (-l) : ℝ) : ℂ)
    from funext fun l ↦ by simp [expUnitFertility, Complex.ofReal_exp]]
  have hc := Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_Ioi 0)
  simp only [Complex.ofRealCLM_apply] at hc; rw [hc, integral_exp_neg_Ioi_zero]; norm_num

/-- Exact evaluation `erratum1AlphaPrinted = -1` and `erratum1AlphaRepaired = 1`. -/
theorem erratum1_alpha_values : erratum1AlphaPrinted = -1 ∧ erratum1AlphaRepaired = 1 := by
  rw [erratum1AlphaPrinted, erratum1AlphaRepaired, erratum1_charFun_zero.2,
    partialW_erratum1Birth, erratum1_volterra_eq]; norm_num

private theorem memLp_linExp (α β : ℝ) :
    MemLp (fun a : ℝ ↦ (α + β * a) * Real.exp (-a)) 1 halfLineMeasure := by
  rw [memLp_one_iff_integrable, show (fun a : ℝ ↦ (α + β * a) * Real.exp (-a)) =
    fun a ↦ α * Real.exp (-a) + β * (a * Real.exp (-a)) from funext fun _ ↦ by ring]
  exact ((integrableOn_exp_neg_Ioi 0).const_mul α).add (integrableOn_id_mul_exp_neg.const_mul β)

/-- Candidate Sobolev profile `a ↦ (c + a) e^{-a}` in `W^{1,1}((0, ∞), ℝ)` solving
`φ' + φ = e^{-a}` with `φ(0) = c`. -/
noncomputable def erratum1Candidate (c : ℝ) : AgeSobolev :=
  ageSobolevOfFTC (by fun_prop : ContinuousOn (fun a : ℝ ↦ (c + a) * Real.exp (-a)) (Ici 0))
    (by simpa only [one_mul] using memLp_linExp c 1)
    (by simpa [sub_eq_add_neg, neg_one_mul] using memLp_linExp (1 - c) (-1))
    fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (((hasDerivAt_id' t).const_add c).mul
        (by simpa using (hasDerivAt_neg t).exp)).congr_deriv (by ring))
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - c - t) * Real.exp (-t)).intervalIntegrable
        a b)).symm

private theorem erratum1Candidate_operator_eq (c : ℝ) :
    let x := ageSobolevEquivDomain (erratum1Candidate c)
    (0 : ℝ) • (x : StateSpace) - linearizedOperator 1 expUnitFertility memLp_expUnitFertility
        erratum1Birth (fun _ ↦ 0) 0 x =
      WithLp.toLp 1 ((c - 1) / 2, memLp_erratum1RhsDensity.toLp erratum1RhsDensity) := by
  intro x
  rw [zero_smul, zero_sub, linearizedOperator_apply, ageOperator_apply_equiv,
    coe_ageSobolevEquivDomain, linearizedBirthCLM_apply]
  have heval0 : ageEval (erratum1Candidate c) 0 = c := by
    rw [erratum1Candidate, ageEval_ageSobolevOfFTC _ _ _ _ le_rfl]; simp
  have hval_ae : (TauCeti.W1p.value (erratum1Candidate c) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ (c + a) * Real.exp (-a) := value_ageSobolevOfFTC_ae _ _ _ _
  have hgrad_ae : (TauCeti.W1p.gradient (erratum1Candidate c) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun a ↦ (1 - c - a) * Real.exp (-a) := gradient_ageSobolevOfFTC_ae _ _ _ _
  have hbirth : birthIntegral expUnitFertility
      (WithLp.toLp 1 ((0 : ℝ), TauCeti.W1p.value (erratum1Candidate c))).snd = c + 1 := by
    have hcongr : (fun a ↦ expUnitFertility a * (TauCeti.W1p.value (erratum1Candidate c) : ℝ → ℝ) a)
        =ᵐ[halfLineMeasure] fun a ↦ c * Real.exp (-a) + a * Real.exp (-a) :=
      hval_ae.mono fun a ha ↦ by simp only [expUnitFertility, one_mul, ha]; ring
    rw [birthIntegral_def, WithLp.toLp_snd, integral_congr_ae hcongr, halfLineMeasure_eq,
      integral_add ((integrableOn_exp_neg_Ioi 0).const_mul c) integrableOn_id_mul_exp_neg,
      integral_const_mul, integral_exp_neg_Ioi_zero, integral_Ioi_id_mul_exp_neg]; ring
  rw [heval0, hbirth, partialW_erratum1Birth]
  apply (WithLp.equiv 1 _).injective; refine Prod.ext (by simp; ring) (Lp.ext ?_)
  let g := TauCeti.W1p.gradient (erratum1Candidate c)
  let v := TauCeti.W1p.value (erratum1Candidate c)
  have hlp : (-(-g - (1 : ℝ) • v + 0) : Lp ℝ 1 halfLineMeasure) = g + v := by
    rw [add_zero, neg_sub, sub_neg_eq_add, one_smul]; exact add_comm _ _
  change ((-(-g - (1 : ℝ) • v + 0) : Lp ℝ 1 halfLineMeasure) : ℝ → ℝ) =ᵐ[halfLineMeasure]
    (memLp_erratum1RhsDensity.toLp erratum1RhsDensity : ℝ → ℝ)
  rw [hlp]; filter_upwards [Lp.coeFn_add g v, memLp_erratum1RhsDensity.coeFn_toLp, hgrad_ae,
    hval_ae] with a ha h5 hg hv; rw [ha, Pi.add_apply, hg, hv, h5, erratum1RhsDensity]; ring

/-- Counterexample for `main.tex:419`: the candidate profile built from the printed `-` sign in
`α₁` (`erratum1AlphaPrinted = -1`) fails `(0 • I - B₀)(0, φ) = (0, ψ)`. -/
theorem erratum1_printed_alpha_fails :
    let x := ageSobolevEquivDomain (erratum1Candidate erratum1AlphaPrinted.re)
    (0 : ℝ) • (x : StateSpace) - linearizedOperator 1 expUnitFertility memLp_expUnitFertility
        erratum1Birth (fun _ ↦ 0) 0 x ≠ erratum1RhsState := by
  intro x h; rw [erratum1Candidate_operator_eq, erratum1_alpha_values.1] at h
  have hfst := congrArg (fun q : StateSpace ↦ q.fst) h
  simp [erratum1RhsState] at hfst; norm_num at hfst

/-- Positive counterpart for `main.tex:419`: the candidate profile built from the repaired `+`
sign (`erratum1AlphaRepaired = 1`) solves `(0 • I - B₀)(0, φ) = (0, ψ)`. -/
theorem erratum1_repaired_alpha_solves :
    let x := ageSobolevEquivDomain (erratum1Candidate erratum1AlphaRepaired.re)
    (0 : ℝ) • (x : StateSpace) - linearizedOperator 1 expUnitFertility memLp_expUnitFertility
        erratum1Birth (fun _ ↦ 0) 0 x = erratum1RhsState := by
  intro x; rw [erratum1Candidate_operator_eq, erratum1_alpha_values.2]; simp [erratum1RhsState]

/-! ### 3. Erratum 2 Counterexamples (`main.tex:580-589, 624`, Lemma 4.2) -/

/-- Periodic continuous function `t ↦ |sin t|` in `C_{2π}(ℝ)`. -/
noncomputable def absSinPeriodic : PeriodicCont :=
  ofPeriodicFun (fun t ↦ |Real.sin t|) Real.continuous_sin.abs
    (fun t ↦ by dsimp only; rw [Real.sin_add_two_pi])

@[simp] theorem absSinPeriodic_coe (t : ℝ) :
    absSinPeriodic (t : AddCircle (2 * Real.pi)) = |Real.sin t| :=
  ofPeriodicFun_coe _ _ _ t

private lemma delayAvgMap_expUnit_apply_zero (f : PeriodicCont) (ω : ℝ) :
    delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel (ω, f) 0 =
      ∫ l in Ioi0, Real.exp (-l) * f ((-(ω * l) : ℝ) : AddCircle (2 * Real.pi)) := by
  change delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
    (ω, f) ((0 : ℝ) : AddCircle (2 * Real.pi)) = _
  rw [delayAvgMap_def, delayAvgCLM_coe]
  refine setIntegral_congr_fun measurableSet_Ioi fun l _ ↦ by
    dsimp only; rw [zero_sub, fertilityKernel_apply, expUnitFertility, one_mul, neg_one_mul]

/-- Counterexample for `main.tex:580-589` (Lemma 4.2 at `ω = 0`): the map
`ω ↦ G(ω, |sin|)` is not differentiable at `ω = 0` for `m = 1, b ≡ 1`. -/
theorem not_differentiableAt_delayAvgMap_zero_absSin :
    ¬ DifferentiableAt ℝ (fun ω : ℝ ↦
      delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
        (ω, absSinPeriodic)) 0 := by
  intro hd
  let ev : PeriodicCont →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : AddCircle (2 * Real.pi))
  let g : ℝ → ℝ := fun ω ↦ ev (delayAvgMap 1 expUnitFertility
    isFertilityRegular_expUnit.integrable_kernel (ω, absSinPeriodic))
  have hd0 : DifferentiableAt ℝ g 0 :=
    (ev.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).differentiableAt
  have hg_eq (ω : ℝ) : g ω = ∫ l in Ioi0, Real.exp (-l) * |Real.sin (ω * l)| := by
    change delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
      (ω, absSinPeriodic) 0 = _
    rw [delayAvgMap_expUnit_apply_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun l _ ↦ by
      rw [absSinPeriodic_coe, Real.sin_neg, abs_neg]
  have hg_deriv0 : deriv g 0 = 0 := by
    have hcomp : HasDerivAt (g ∘ Neg.neg) (-deriv g 0) 0 := by
      simpa using hd0.hasDerivAt.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
    have heven : g ∘ Neg.neg = g := funext fun ω ↦ by
      change g (-ω) = g ω; rw [hg_eq (-ω), hg_eq ω]
      exact setIntegral_congr_fun measurableSet_Ioi fun l _ ↦ by simp [neg_mul]
    rw [heven] at hcomp; linarith [hcomp.deriv]
  have htend_zero : Tendsto (fun ω : ℝ ↦ g ω / ω) (𝓝[>] 0) (𝓝 0) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp (hg_deriv0 ▸ hd0.hasDerivAt)).mono_left
      (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 fun _ h ↦ h.ne')).congr
      fun ω ↦ by simp [show g 0 = 0 by rw [hg_eq 0]; simp, div_eq_inv_mul]
  let c₀ : ℝ := (2 / Real.pi) * ∫ l in Ioc (0 : ℝ) (Real.pi / 2), l * Real.exp (-l)
  have hc₀_pos : 0 < c₀ := by
    have hf : IntegrableOn (fun l : ℝ ↦ l * Real.exp (-l)) (Ioc 0 (Real.pi / 2)) volume :=
      (by fun_prop : Continuous fun l : ℝ ↦ l * Real.exp (-l)).integrableOn_Ioc
    have hpos : 0 < ∫ l in Ioc (0 : ℝ) (Real.pi / 2), l * Real.exp (-l) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioc).2 <| Eventually.of_forall fun l hl ↦
          mul_nonneg hl.1.le (Real.exp_pos _).le) hf,
        inter_eq_self_of_subset_right (show Ioc (0 : ℝ) (Real.pi / 2) ⊆
          Function.support fun l : ℝ ↦ l * Real.exp (-l) from
          fun l hl ↦ mul_ne_zero hl.1.ne' (Real.exp_pos _).ne')]
      simp [Real.pi_pos]
    exact mul_pos (by positivity) hpos
  have hlower : ∀ ω ∈ Ioo (0 : ℝ) 1, c₀ ≤ g ω / ω := fun ω hω ↦ by
    have hint_all : IntegrableOn (fun l : ℝ ↦ Real.exp (-l) * |Real.sin (ω * l)|) Ioi0 volume :=
      (integrableOn_exp_neg_Ioi 0).mono' ((by fun_prop : Continuous fun l : ℝ ↦
        Real.exp (-l) * |Real.sin (ω * l)|).aestronglyMeasurable) (Eventually.of_forall fun l ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
    have hlow : ω * c₀ ≤ ∫ l in Ioc (0 : ℝ) (Real.pi / 2),
        Real.exp (-l) * |Real.sin (ω * l)| := by
      rw [show ω * c₀ = ∫ l in Ioc (0 : ℝ) (Real.pi / 2),
          Real.exp (-l) * ((2 / Real.pi) * (ω * l)) by
        rw [show (fun l : ℝ ↦ Real.exp (-l) * ((2 / Real.pi) * (ω * l))) =
          fun l ↦ (ω * (2 / Real.pi)) * (l * Real.exp (-l)) from funext fun _ ↦ by ring,
          integral_const_mul]; dsimp only [c₀]; ring]
      refine setIntegral_mono_on ((by fun_prop : Continuous fun l : ℝ ↦
          Real.exp (-l) * ((2 / Real.pi) * (ω * l))).integrableOn_Ioc)
        (hint_all.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun l hl ↦ ?_
      have hjor := Real.mul_le_sin (mul_nonneg hω.1.le hl.1.le)
        ((mul_le_of_le_one_left hl.1.le hω.2.le).trans hl.2)
      rw [abs_of_nonneg ((mul_nonneg (by positivity) (mul_nonneg hω.1.le hl.1.le)).trans hjor)]
      exact mul_le_mul_of_nonneg_left hjor (Real.exp_pos _).le
    refine (le_div_iff₀ hω.1).mpr ?_; rw [mul_comm, hg_eq ω]
    exact hlow.trans (setIntegral_mono_set hint_all (Eventually.of_forall fun l ↦
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) Ioc_subset_Ioi_self.eventuallySubset)
  have hge : c₀ ≤ 0 :=
    ge_of_tendsto htend_zero (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hlower)
  linarith

/-- Closed form `G(σ, cos)(0) = 1 / (1 + σ²)` for `m = 1, b ≡ 1`. -/
theorem delayAvgMap_expUnit_cosMode_zero (σ : ℝ) :
    delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
      (σ, cosMode) 0 = 1 / (1 + σ ^ 2) := by
  have hden : 0 < 1 + σ ^ 2 := by positivity
  let g : ℝ → ℝ := fun l ↦ Real.exp (-l) * Real.cos (σ * l)
  let F : ℝ → ℝ := fun l ↦ (-Real.cos (σ * l) + σ * Real.sin (σ * l)) / (1 + σ ^ 2) * Real.exp (-l)
  have hderiv (l : ℝ) : HasDerivAt F (g l) l := by
    have hl := (hasDerivAt_id' l).const_mul σ
    have hc : HasDerivAt (fun x : ℝ ↦ -Real.cos (σ * x)) (σ * Real.sin (σ * l)) l :=
      ((Real.hasDerivAt_cos (σ * l)).comp l hl).neg.congr_deriv (by simp [mul_comm])
    have hs : HasDerivAt (fun x : ℝ ↦ σ * Real.sin (σ * x)) (σ ^ 2 * Real.cos (σ * l)) l :=
      (((Real.hasDerivAt_sin (σ * l)).comp l hl).const_mul σ).congr_deriv (by simp [sq]; ring)
    refine (((hc.fun_add hs).div_const (1 + σ ^ 2)).mul
      (by simpa using (hasDerivAt_neg l).exp)).congr_deriv ?_
    dsimp only [g]; field_simp [hden.ne']; ring
  have hint : IntegrableOn g Ioi0 volume :=
    (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop : Continuous g).aestronglyMeasurable
      (Eventually.of_forall fun l ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    let C : ℝ := (1 + |σ|) / (1 + σ ^ 2)
    refine squeeze_zero_norm' (Eventually.of_forall fun R ↦ ?_)
      (by simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul C)
    dsimp only [F, C]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hden.le) (Real.exp_pos _).le
    have htri := abs_add_le (-Real.cos (σ * R)) (σ * Real.sin (σ * R))
    rw [abs_neg, abs_mul] at htri
    linarith [Real.abs_cos_le_one (σ * R),
      mul_le_of_le_one_right (abs_nonneg σ) (Real.abs_sin_le_one (σ * R))]
  rw [delayAvgMap_expUnit_apply_zero,
    show (fun l : ℝ ↦ Real.exp (-l) * cosMode ((-(σ * l) : ℝ) : AddCircle (2 * Real.pi))) = g
      from funext fun l ↦ by rw [cosMode_coe, Real.cos_neg],
    integral_Ioi_eq_neg_zero (by fun_prop : Continuous g) hint hderiv hF_lim]
  simp [F]; ring

/-- Exact derivative `∂_σ G(σ, cos)(0)|_{σ = 2} = -4 / 25` for `m = 1, b ≡ 1`. -/
theorem deriv_delayAvgMap_expUnit_cosMode_at_two :
    deriv (fun σ : ℝ ↦ delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
      (σ, cosMode) 0) 2 = -4 / 25 := by
  simp_rw [delayAvgMap_expUnit_cosMode_zero]
  have hden : HasDerivAt (fun σ : ℝ ↦ 1 + σ ^ 2) (2 * 2) (2 : ℝ) := by
    simpa using (((hasDerivAt_id' (2 : ℝ)).fun_pow 2).const_add 1)
  have hdiv : HasDerivAt (fun σ : ℝ ↦ 1 / (1 + σ ^ 2)) (-(2 * 2) / (1 + 2 ^ 2) ^ 2) 2 := by
    simpa [one_div] using hden.fun_inv (by norm_num : (1 + (2 : ℝ) ^ 2) ≠ 0)
  rw [hdiv.deriv]; norm_num

/-- Exact Stieltjes delay value `L₂(cos)(0) = 8 / 25` for `m = 1, b ≡ 1`. -/
theorem stieltjesDelayCLM_expUnit_cosMode_at_two :
    stieltjesDelayCLM 1 expUnitFertility 2 cosMode 0 = 8 / 25 := by
  let ev : PeriodicCont →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : AddCircle (2 * Real.pi))
  have hd := (ev.hasFDerivAt.comp_hasDerivAt (2 : ℝ) (hasDerivAt_delayAvgMap_fst
    isFertilityRegular_expUnit (by norm_num : (2 : ℝ) ≠ 0) cosMode)).deriv
  simp only [ev, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at hd
  change deriv (fun σ : ℝ ↦ delayAvgMap 1 expUnitFertility
    isFertilityRegular_expUnit.integrable_kernel (σ, cosMode) 0) 2 = _ at hd
  rw [deriv_delayAvgMap_expUnit_cosMode_at_two] at hd; linarith

/-- Counterexample for Lemma 4.2 (`main.tex:624`): `∂_ω G(2, cos)(0) = -4/25 ≠ 8/25 =
L₂(cos)(0)`, confirming both the `-` sign and the `ω⁻¹` chain-rule factor are strictly necessary. -/
theorem erratum2_delayAvg_deriv_ne_stieltjesDelay :
    deriv (fun σ : ℝ ↦ delayAvgMap 1 expUnitFertility isFertilityRegular_expUnit.integrable_kernel
        (σ, cosMode) 0) 2 ≠
      stieltjesDelayCLM 1 expUnitFertility 2 cosMode 0 := by
  rw [deriv_delayAvgMap_expUnit_cosMode_at_two, stieltjesDelayCLM_expUnit_cosMode_at_two]; norm_num

end Papers.arxiv_2105_07478
