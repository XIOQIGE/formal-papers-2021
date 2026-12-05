module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jovanović, Milanka Treml, "An
   application of a moment problem to completely monotonic functions", arXiv:2112.09966,
   https://arxiv.org/abs/2112.09966. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Moment Problem and Completely Monotone Laplace Integrals (`arXiv:2112.09966`, Section 2)

Formalization of Section 2 of Vladimir Jovanović and Milanka Treml,
*An application of a moment problem to completely monotonic functions* (`arXiv:2112.09966`,
`2021-12-18`, `main.tex`).

## Main declarations

- `Papers.arxiv_2112_09966.changeOfVariables_map`: pushforward change-of-variables formula for
  positive measures on measurable spaces, proving both equivalence of `IntegrableOn` ("either side
  is defined") and equality of set integrals.
- `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_integrableOn`,
  `Papers.arxiv_2112_09966.complexMeasure_changeOfVariables_map_of_measurableEmbedding`: repaired
  complex-measure change-of-variables formulas under pullback integrability and for measurable
  embeddings.
- `Papers.arxiv_2112_09966.exists_counterexample_complexMeasure_changeOfVariables_map`: compiling
  counterexample on `ComplexMeasure ℝ` showing that the full "either side is defined" extension to
  complex Borel measures fails for non-injective measurable maps and unbounded integrands.
- `Papers.arxiv_2112_09966.complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq`:
  uniqueness theorem for complex Borel measures on `[0, ∞)` with matching Laplace transforms at
  `n : ℕ`.
- `Papers.arxiv_2112_09966.exists_counterexample_moment_typo`: compiling counterexample to the
  printed `dμ = dμ` typo in the hypothesis of the moment uniqueness theorem.
- `Papers.arxiv_2112_09966.nonneg_of_isCompletelyMonotoneOnIoi_laplaceIntegral`: if `φ` is
  continuous on `[0, ∞)` and integrable on `(0, ∞)` and `x ↦ ∫ t in Ioi 0, φ t * exp (-x * t)` is
  completely monotone on `(0, ∞)`, then `φ ≥ 0` on `[0, ∞)`.

## Source correspondence

- `main.tex`:
  - Proposition  (lines 94–101): `changeOfVariables_map`.
  - Remark  (lines 105–107):
    `complexMeasure_changeOfVariables_map_of_integrableOn`,
    `complexMeasure_changeOfVariables_map_of_measurableEmbedding`, and
    `exists_counterexample_complexMeasure_changeOfVariables_map`.
  - Theorem  (lines 84–90, 109–164):
    `complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq` and
    `exists_counterexample_moment_typo`.
  - Proposition  (lines 165–195):
    `nonneg_of_isCompletelyMonotoneOnIoi_laplaceIntegral`.

## Formalization Notes

1. Theorem  (line 87) prints `d\mu(t)` on both sides (`d\nu(t)` intended on the
   RHS); disproved by `exists_counterexample_moment_typo` and repaired in
   `complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq`.
2. Remark  (lines 105–107) states without restriction that Proposition
    also holds for complex Borel measures; disproved by
   `exists_counterexample_complexMeasure_changeOfVariables_map` and repaired in
   `complexMeasure_changeOfVariables_map_of_integrableOn` and
   `complexMeasure_changeOfVariables_map_of_measurableEmbedding`.
-/

namespace Papers.arxiv_2112_09966

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Polynomial

/-- **Pushforward change-of-variables formula for positive measures**: for a measurable map
`F : X → Y`, measurable `f : Y → ℂ`, and measurable set `E ⊆ Y`, `f` is integrable on `E` against
`μ.map F` if and only if `f ∘ F` is integrable on `F ⁻¹' E` against `μ`, and their set integrals
coincide. -/
theorem changeOfVariables_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {F : X → Y} (hF : Measurable F) {f : Y → ℂ} (hf : Measurable f)
    {E : Set Y} (hE : MeasurableSet E) :
    (IntegrableOn f E (μ.map F) ↔ IntegrableOn (f ∘ F) (F ⁻¹' E) μ) ∧
      ∫ y in E, f y ∂(μ.map F) = ∫ x in F ⁻¹' E, f (F x) ∂μ := by
  have hres : (μ.map F).restrict E = (μ.restrict (F ⁻¹' E)).map F := Measure.restrict_map hF hE
  have hfm : AEStronglyMeasurable f ((μ.restrict (F ⁻¹' E)).map F) :=
    hf.stronglyMeasurable.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, IntegrableOn, hres, integrable_map_measure hfm hF.aemeasurable]
  · rw [hres, integral_map hF.aemeasurable hfm]

/-- **Complex-measure change of variables (pullback-integrability form)**: when `f ∘ F` is
`μ`-integrable on `F ⁻¹' E`, `f` is `(μ.map F)`-integrable on `E` and the set integrals against
`μ.map F` and `μ` agree. -/
theorem complexMeasure_changeOfVariables_map_of_integrableOn {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : ComplexMeasure X) {F : X → Y}
    (hF : Measurable F) {f : Y → ℂ} (hf : Measurable f) {E : Set Y}
    (hE : MeasurableSet E) (hfi : μ.IntegrableOn (f ∘ F) (F ⁻¹' E)) :
    (μ.map F).IntegrableOn f E ∧
      ∫ᵛ y in E, f y ∂[mul ℝ ℂ; μ.map F] =
        ∫ᵛ x in F ⁻¹' E, f (F x) ∂[mul ℝ ℂ; μ] := by
  have hres : (μ.map F).restrict E = (μ.restrict (F ⁻¹' E)).map F :=
    VectorMeasure.restrict_map μ hF hE
  have hfm : AEStronglyMeasurable f ((μ.restrict (F ⁻¹' E)).variation.map F) :=
    hf.stronglyMeasurable.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [VectorMeasure.IntegrableOn, hres]
    exact VectorMeasure.Integrable.map hfm hfi
  · rw [hres]
    exact VectorMeasure.integral_map hF hfm hfi

/-- **Complex-measure change of variables (measurable-embedding form)**: when `F` is a
`MeasurableEmbedding` (such as `t ↦ exp (-t)` on `[0, ∞)`), `(μ.map F)`-integrability on `E` is
equivalent to `μ`-integrability of `f ∘ F` on `F ⁻¹' E`, and the set integrals coincide. -/
theorem complexMeasure_changeOfVariables_map_of_measurableEmbedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : ComplexMeasure X) {F : X → Y}
    (hF : MeasurableEmbedding F) (f : Y → ℂ) {E : Set Y} (hE : MeasurableSet E) :
    ((μ.map F).IntegrableOn f E ↔ μ.IntegrableOn (f ∘ F) (F ⁻¹' E)) ∧
      ∫ᵛ y in E, f y ∂[mul ℝ ℂ; μ.map F] =
        ∫ᵛ x in F ⁻¹' E, f (F x) ∂[mul ℝ ℂ; μ] := by
  refine ⟨?_, hF.setIntegral_map_vectorMeasure hE⟩
  rw [VectorMeasure.IntegrableOn, VectorMeasure.IntegrableOn,
    VectorMeasure.restrict_map μ hF.measurable hE, hF.integrable_map_vectorMeasure]

/-- **Counterexample to unrestricted pushforward change of variables for complex measures**: on `ℝ`
with `F = abs`, `f(y) = exp y`, and `E = univ`, taking `μ = δ₀ + g · volume` with
`g(x) = sgn(x) e^{-|x|}` causes cancellation in `F_* μ = δ₀`, so `f` is `(F_* μ)`-integrable on
`E` with integral `1`, whereas `f ∘ F` fails `|μ|`-integrability on `F ⁻¹' E = univ` (and the
totalized RHS integral is `0 ≠ 1`). -/
theorem exists_counterexample_complexMeasure_changeOfVariables_map :
    ∃ (μ : ComplexMeasure ℝ) (F : ℝ → ℝ) (f : ℝ → ℂ) (E : Set ℝ),
      Measurable F ∧ Measurable f ∧ MeasurableSet E ∧
        (μ.map F).IntegrableOn f E ∧ ¬ μ.IntegrableOn (f ∘ F) (F ⁻¹' E) ∧
        ∫ᵛ y in E, f y ∂[mul ℝ ℂ; μ.map F] ≠
          ∫ᵛ x in F ⁻¹' E, f (F x) ∂[mul ℝ ℂ; μ] := by
  let g : ℝ → ℂ := fun x ↦
    if 0 < x then (Real.exp (-x) : ℂ) else if x < 0 then -(Real.exp x : ℂ) else 0
  let ν : ComplexMeasure ℝ := volume.withDensityᵥ g
  let μ : ComplexMeasure ℝ := VectorMeasure.dirac (0 : ℝ) (1 : ℂ) + ν
  let f : ℝ → ℂ := fun y ↦ (Real.exp y : ℂ)
  have hg_pos : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).ofReal.congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi
  have hg_neg : IntegrableOn (fun x : ℝ ↦ -(Real.exp x : ℂ)) (Iio 0) := by
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x
      simp
    have h1 : IntegrableOn (fun x : ℝ ↦ -(Real.exp (-x) : ℂ)) (Ioi 0) := hg_pos.neg
    have h2 : IntegrableOn ((fun x : ℝ ↦ -(Real.exp (-x) : ℂ)) ∘ Neg.neg) (Iio 0) := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
    refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp
  have hg_int : Integrable g volume := by
    have hg_meas : AEStronglyMeasurable g volume := by
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite measurableSet_Ioi (by fun_prop) ?_
      exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    have hg_iic : IntegrableOn g (Iic 0) := by
      have hsub : Iic (0 : ℝ) =ᵐ[volume] Iio (0 : ℝ) := Iio_ae_eq_Iic.symm
      refine (hg_neg.congr_fun (fun x (hx : x < 0) ↦ ?_) measurableSet_Iio).congr_set_ae hsub
      simp [g, hx, hx.not_gt]
    have hg_ioi : IntegrableOn g (Ioi 0) :=
      hg_pos.congr_fun (fun x (hx : 0 < x) ↦ by simp [g, hx]) measurableSet_Ioi
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_iic.union hg_ioi
  have hg_odd (x : ℝ) : g (-x) = -g x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnx : 0 < -x := neg_pos.mpr hx
      simp [g, hx, hx.not_gt, hnx]
    · simp [g]
    · have hnx : -x < 0 := neg_lt_zero.mpr hx
      simp [g, hx, hnx, not_lt.mpr hx.le]
  have hν_map : ν.map abs = 0 := by
    ext s hs
    rw [VectorMeasure.map_apply ν continuous_abs.measurable hs,
      withDensityᵥ_apply hg_int (continuous_abs.measurable hs), zero_apply]
    have h_eq : ∫ x in abs ⁻¹' s, g x = - ∫ x in abs ⁻¹' s, g x := by
      calc
        ∫ x in abs ⁻¹' s, g x = ∫ x, (abs ⁻¹' s).indicator g x := by
          rw [integral_indicator (continuous_abs.measurable hs)]
        _ = ∫ x, (abs ⁻¹' s).indicator g (-x) := (integral_neg_eq_self _ _).symm
        _ = ∫ x, -((abs ⁻¹' s).indicator g x) := by
          congr 1
          ext x
          by_cases hx : abs x ∈ s
          · simp [Set.indicator_of_mem, hx, hg_odd]
          · simp [Set.indicator_of_notMem, hx]
        _ = - ∫ x in abs ⁻¹' s, g x := by
          rw [integral_neg, integral_indicator (continuous_abs.measurable hs)]
    have h2 : (2 : ℂ) * ∫ x in abs ⁻¹' s, g x = 0 := by linear_combination h_eq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdirac_map : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).map abs =
      VectorMeasure.dirac (0 : ℝ) (1 : ℂ) := by
    ext s hs
    rw [VectorMeasure.map_apply _ continuous_abs.measurable hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · rw [VectorMeasure.dirac_apply_of_mem (continuous_abs.measurable hs) (by simpa using h0),
        VectorMeasure.dirac_apply_of_mem hs h0]
    · rw [VectorMeasure.dirac_apply_of_notMem (by simpa using h0),
        VectorMeasure.dirac_apply_of_notMem h0]
  have hμ_map : μ.map abs = VectorMeasure.dirac (0 : ℝ) (1 : ℂ) := by
    dsimp only [μ]
    rw [VectorMeasure.map_add, hdirac_map, hν_map, add_zero]
  have hLHS_int : (μ.map abs).IntegrableOn f univ := by
    rw [hμ_map, VectorMeasure.integrableOn_univ, VectorMeasure.Integrable,
      VectorMeasure.variation_dirac, eNorm_one, one_smul]
    exact integrable_dirac (by simp)
  have hLHS_val : ∫ᵛ y in univ, f y ∂[mul ℝ ℂ; μ.map abs] = 1 := by
    rw [hμ_map, VectorMeasure.setIntegral_univ, VectorMeasure.integral_dirac, mul_apply']
    simp [f]
  have hRHS_not_int : ¬ μ.IntegrableOn (f ∘ abs) (abs ⁻¹' univ) := by
    intro hInt
    rw [preimage_univ, VectorMeasure.integrableOn_univ] at hInt
    have hIoi : (μ.restrict (Ioi (0 : ℝ))).Integrable (f ∘ abs) := hInt.restrict
    have hμ_res : μ.restrict (Ioi (0 : ℝ)) = ν.restrict (Ioi 0) := by
      have hnot : (0 : ℝ) ∉ Ioi (0 : ℝ) := lt_irrefl 0
      simp only [μ, VectorMeasure.restrict_add,
        VectorMeasure.restrict_dirac_of_notMem hnot, zero_add]
    rw [hμ_res, VectorMeasure.Integrable, VectorMeasure.variation_restrict measurableSet_Ioi,
      Measure.variation_withDensityᵥ hg_int] at hIoi
    have hfin := hIoi.2
    rw [hasFiniteIntegral_iff_norm, restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        hg_int.aestronglyMeasurable.eNorm.restrict (ae_of_all _ fun _ ↦ eNorm_lt_top)] at hfin
    have htop : ∫⁻ x in Ioi (0 : ℝ), ‖(f ∘ abs) x‖ₑ * ‖g x‖ₑ = ⊤ := by
      have h_one : ∀ x ∈ Ioi (0 : ℝ), ‖(f ∘ abs) x‖ₑ * ‖g x‖ₑ = 1 := by
        intro x (hx : 0 < x)
        have hfx : ‖(f ∘ abs) x‖ₑ = ENNReal.ofReal (Real.exp x) := by
          dsimp only [Function.comp_apply, f]
          rw [← ofReal_norm, abs_of_pos hx, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        have hgx : ‖g x‖ₑ = ENNReal.ofReal (Real.exp (-x)) := by
          have hg_eq : g x = (Real.exp (-x) : ℂ) := by simp [g, hx]
          rw [hg_eq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hfx, hgx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioi h_one]
      simp [Real.volume_Ioi]
    have heq : (∫⁻ a in Ioi (0 : ℝ), ‖(f ∘ abs) a‖ₑ * ‖g a‖ₑ) =
        ∫⁻ a, ((fun x ↦ ‖g x‖ₑ) * fun x ↦ ENNReal.ofReal ‖(f ∘ abs) x‖) a
          ∂(volume.restrict (Ioi (0 : ℝ))) := by
      refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Pi.mul_apply, mul_comm]
    rw [← heq, htop] at hfin
    exact hfin.false
  have hRHS_val : ∫ᵛ x in abs ⁻¹' univ, f (abs x) ∂[mul ℝ ℂ; μ] = 0 :=
    VectorMeasure.integral_undef hRHS_not_int
  refine ⟨μ, abs, f, univ, continuous_abs.measurable, by fun_prop, MeasurableSet.univ,
    hLHS_int, hRHS_not_int, ?_⟩
  rw [hLHS_val, hRHS_val]
  exact one_ne_zero

/-- The exponential change of variables `t ↦ exp (-t)` mapping `[0, ∞)` into `[0, 1]`. -/
private def expNegUnit (t : ℝ≥0) : unitInterval :=
  ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)⟩

private theorem continuous_expNegUnit : Continuous expNegUnit :=
  (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _

private theorem injective_expNegUnit : Function.Injective expNegUnit := by
  intro t₁ t₂ ht
  have hcoe := congrArg Subtype.val ht
  exact NNReal.coe_injective (neg_injective (Real.exp_injective hcoe))

private theorem measurableEmbedding_expNegUnit : MeasurableEmbedding expNegUnit :=
  continuous_expNegUnit.measurable.measurableEmbedding injective_expNegUnit

/-- **Exponential-moment uniqueness for complex Borel measures on `[0, ∞)`**: two complex Borel
measures on `ℝ≥0` whose Laplace integrals `∫ᵛ t, exp (-n * t) dμ` and `∫ᵛ t, exp (-n * t) dν`
agree for all `n : ℕ` are equal. -/
theorem complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq {μ ν : ComplexMeasure ℝ≥0}
    (h : ∀ n : ℕ,
      ∫ᵛ t, (Real.exp (-(n : ℝ) * (t : ℝ)) : ℂ) ∂[mul ℝ ℂ; μ] =
        ∫ᵛ t, (Real.exp (-(n : ℝ) * (t : ℝ)) : ℂ) ∂[mul ℝ ℂ; ν]) :
    μ = ν := by
  let μ' : ComplexMeasure unitInterval := μ.map expNegUnit
  let ν' : ComplexMeasure unitInterval := ν.map expNegUnit
  have hmono (n : ℕ) :
      ∫ᵛ s, ((s : ℝ) ^ n : ℂ) ∂[mul ℝ ℂ; μ'] =
        ∫ᵛ s, ((s : ℝ) ^ n : ℂ) ∂[mul ℝ ℂ; ν'] := by
    rw [measurableEmbedding_expNegUnit.integral_map_vectorMeasure,
      measurableEmbedding_expNegUnit.integral_map_vectorMeasure]
    have hpow (t : ℝ≥0) : (((expNegUnit t : unitInterval) : ℝ) ^ n : ℂ) =
        (Real.exp (-(n : ℝ) * (t : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_pow]
      simp only [expNegUnit, ← Real.exp_nat_mul]
      congr 2
      ring
    simp_rw [hpow]
    exact h n
  have hpoly (P : ℝ[X]) :
      ∫ᵛ s, ((P.eval (s : ℝ) : ℝ) : ℂ) ∂[mul ℝ ℂ; μ'] =
        ∫ᵛ s, ((P.eval (s : ℝ) : ℝ) : ℂ) ∂[mul ℝ ℂ; ν'] := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
        have h_int (ρ : ComplexMeasure unitInterval) (r : ℝ[X]) :
            ρ.Integrable fun s : unitInterval ↦ ((r.eval (s : ℝ) : ℝ) : ℂ) :=
          Continuous.integrable_of_hasCompactSupport
            (Complex.continuous_ofReal.comp (r.continuous.comp continuous_subtype_val))
            (HasCompactSupport.of_compactSpace _)
        simp only [Polynomial.eval_add, Complex.ofReal_add]
        rw [VectorMeasure.integral_fun_add (h_int μ' p) (h_int μ' q),
          VectorMeasure.integral_fun_add (h_int ν' p) (h_int ν' q), hp, hq]
    | monomial n a =>
        simp only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [VectorMeasure.integral_const_mul, VectorMeasure.integral_const_mul, hmono n]
  have hpush : μ' = ν' := by
    refine VectorMeasure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let M : ℝ := 1 + μ'.variation.real univ + ν'.variation.real univ
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := ε / M
    have hδ_pos : 0 < δ := div_pos hε hM_pos
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 g.toContinuousMap δ hδ_pos
    have hbound_diff (ρ : ComplexMeasure unitInterval) :
        ‖(∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; ρ]) -
            ∫ᵛ s, ((P.eval (s : ℝ) : ℝ) : ℂ) ∂[mul ℝ ℂ; ρ]‖ ≤
          δ * ρ.variation.real univ := by
      have hg_int : ρ.Integrable fun s : unitInterval ↦ (g s : ℂ) := g.integrable.ofReal
      have hP_int : ρ.Integrable fun s : unitInterval ↦ ((P.eval (s : ℝ) : ℝ) : ℂ) :=
        Continuous.integrable_of_hasCompactSupport
          (Complex.continuous_ofReal.comp (P.continuous.comp continuous_subtype_val))
          (HasCompactSupport.of_compactSpace _)
      rw [← VectorMeasure.integral_fun_sub hg_int hP_int]
      have hle : ‖∫ᵛ s, ((g s : ℂ) - ((P.eval (s : ℝ) : ℝ) : ℂ)) ∂[mul ℝ ℂ; ρ]‖ ≤
          δ * ‖mul ℝ ℂ‖ * ρ.variation.real univ := by
        refine VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ fun s ↦ ?_)
        have hs : |P.eval (s : ℝ) - g s| < δ := by
          simpa [ContinuousMap.norm_lt_iff _ hδ_pos, abs_sub_comm] using
            (ContinuousMap.norm_lt_iff _ hδ_pos).mp hP s
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact hs.le
      refine hle.trans ?_
      rw [opNorm_mul, mul_one]
    have h1 := hbound_diff μ'
    have h2 := hbound_diff ν'
    have h_dist : dist (∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; μ'])
        (∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; ν']) ≤
        δ * (μ'.variation.real univ + ν'.variation.real univ) := by
      rw [dist_eq_norm]
      have hsplit :
          (∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; μ']) - (∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; ν']) =
            ((∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; μ']) -
                (∫ᵛ s, ((P.eval (s : ℝ) : ℝ) : ℂ) ∂[mul ℝ ℂ; μ'])) -
              ((∫ᵛ s, (g s : ℂ) ∂[mul ℝ ℂ; ν']) -
                (∫ᵛ s, ((P.eval (s : ℝ) : ℝ) : ℂ) ∂[mul ℝ ℂ; ν'])) := by
        rw [hpoly P]
        ring
      rw [hsplit]
      exact (norm_sub_le _ _).trans (by linarith)
    refine h_dist.trans ?_
    have hle_M : μ'.variation.real univ + ν'.variation.real univ ≤ M := by
      dsimp only [M]
      linarith
    calc
      δ * (μ'.variation.real univ + ν'.variation.real univ) ≤ δ * M :=
        mul_le_mul_of_nonneg_left hle_M hδ_pos.le
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  ext A hA
  have hImg : MeasurableSet (expNegUnit '' A) :=
    measurableEmbedding_expNegUnit.measurableSet_image.mpr hA
  have hPre : expNegUnit ⁻¹' (expNegUnit '' A) = A :=
    injective_expNegUnit.preimage_image A
  calc
    μ A = μ (expNegUnit ⁻¹' (expNegUnit '' A)) := by rw [hPre]
    _ = μ' (expNegUnit '' A) :=
      (VectorMeasure.map_apply μ measurableEmbedding_expNegUnit.measurable hImg).symm
    _ = ν' (expNegUnit '' A) := by rw [hpush]
    _ = ν (expNegUnit ⁻¹' (expNegUnit '' A)) :=
      VectorMeasure.map_apply ν measurableEmbedding_expNegUnit.measurable hImg
    _ = ν A := by rw [hPre]

/-- **Counterexample to an identical-measure exponential-moment hypothesis**: `μ = 0` and
`ν = δ₀` satisfy the same-measure identity `∫ᵛ t, exp (-n * t) dμ = ∫ᵛ t, exp (-n * t) dμ`
for all `n : ℕ` while `μ ≠ ν`. -/
theorem exists_counterexample_moment_typo :
    ∃ μ ν : ComplexMeasure ℝ≥0,
      (∀ n : ℕ,
        ∫ᵛ t, (Real.exp (-(n : ℝ) * (t : ℝ)) : ℂ) ∂[mul ℝ ℂ; μ] =
          ∫ᵛ t, (Real.exp (-(n : ℝ) * (t : ℝ)) : ℂ) ∂[mul ℝ ℂ; μ]) ∧
        μ ≠ ν := by
  refine ⟨0, VectorMeasure.dirac (0 : ℝ≥0) (1 : ℂ), fun _ ↦ rfl, fun h ↦ ?_⟩
  have heq := DFunLike.congr_fun h univ
  simp at heq

/-- **Nonnegativity of continuous `L¹` densities with completely monotone Laplace transforms**:
if `φ : ℝ → ℝ` is continuous on `[0, ∞)` and integrable on `(0, ∞)`, and
`f(x) = ∫ t in Ioi 0, φ t * exp (-x * t)` is completely monotone on `(0, ∞)`, then `0 ≤ φ t` for
all `t ≥ 0`. -/
theorem nonneg_of_isCompletelyMonotoneOnIoi_laplaceIntegral {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (hφ_int : IntegrableOn φ (Ioi 0))
    (hf_cm : TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ ∫ t in Ioi (0 : ℝ), φ t * Real.exp (-x * t))) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := by
  let f : ℝ → ℝ := fun x ↦ ∫ t in Ioi (0 : ℝ), φ t * Real.exp (-x * t)
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
      (bound := fun t ↦ ‖φ t‖) ?_ ?_ hφ_int.norm ?_
    · intro x _
      exact (hφ_cont.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self
        |>.mul (by fun_prop)
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hexp : Real.exp (-x * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hx, mem_Ioi.mp ht])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hexp
    · exact ae_of_all _ fun t ↦ (by fun_prop : Continuous fun x : ℝ ↦ φ t * Real.exp (-x * t))
        |>.continuousOn
  obtain ⟨μ, hμ⟩ :=
    (TauCeti.hausdorff_bernstein_widder f).mp
      (TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr ⟨hf_cont, hf_cm⟩)
  have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let μℂ : ComplexMeasure ℝ≥0 := μ.withDensityᵥ (fun _ ↦ (1 : ℂ))
  have hφ_intℂ : Integrable (fun t ↦ (φ t : ℂ)) (volume.restrict (Ioi (0 : ℝ))) := hφ_int.ofReal
  let σ : ComplexMeasure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensityᵥ (fun t ↦ (φ t : ℂ))
  let νℂ : ComplexMeasure ℝ≥0 := σ.map Real.toNNReal
  have hmom (n : ℕ) :
      ∫ᵛ p, (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ) ∂[mul ℝ ℂ; μℂ] =
        ∫ᵛ p, (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ) ∂[mul ℝ ℂ; νℂ] := by
    have hLHS : ∫ᵛ p, (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ) ∂[mul ℝ ℂ; μℂ] = (f n : ℂ) := by
      rw [VectorMeasure.integral_mul_withDensityᵥ_one, integral_complex_ofReal,
        hμ.eq_laplaceTransform (Nat.cast_nonneg n)]
      simp [TauCeti.laplaceTransform_apply, neg_mul]
    have hRHS : ∫ᵛ p, (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ) ∂[mul ℝ ℂ; νℂ] = (f n : ℂ) := by
      have hfm : AEStronglyMeasurable (fun p : ℝ≥0 ↦ (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ))
          (σ.variation.map Real.toNNReal) :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_subtype_val))).aestronglyMeasurable
      have hfi : σ.Integrable
          ((fun p : ℝ≥0 ↦ (Real.exp (-(n : ℝ) * (p : ℝ)) : ℂ)) ∘ Real.toNNReal) := by
        refine VectorMeasure.integrable_withDensityᵥ_of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
        · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_subtype_val.comp continuous_real_toNNReal))))
            |>.aestronglyMeasurable
        · simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
            t.toNNReal.coe_nonneg
      rw [VectorMeasure.integral_map continuous_real_toNNReal.measurable hfm hfi,
        VectorMeasure.integral_mul_withDensityᵥ hφ_intℂ]
      have hcongr : ∫ t in Ioi (0 : ℝ),
            (Real.exp (-(n : ℝ) * (t.toNNReal : ℝ)) : ℂ) * (φ t : ℂ) =
          ∫ t in Ioi (0 : ℝ), ((φ t * Real.exp (-(n : ℝ) * t) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [Real.coe_toNNReal t ht.le, mul_comm, Complex.ofReal_mul]
      rw [hcongr, integral_complex_ofReal]
    rw [hLHS, hRHS]
  have hμν : μℂ = νℂ := complexMeasure_ext_of_forall_integral_exp_neg_natCast_mul_eq hmom
  by_contra hneg
  push Not at hneg
  obtain ⟨t₀, ht₀, hφ_neg⟩ := hneg
  have h_eps : 0 < -φ t₀ / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hφ_cont.continuousWithinAt ht₀) (-φ t₀ / 2) h_eps
  let b : ℝ := t₀ + δ / 2
  have ht₀b : t₀ < b := by dsimp only [b]; linarith
  let S : Set ℝ≥0 := {p : ℝ≥0 | (p : ℝ) ∈ Ioc t₀ b}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_subtype_coe
  have h_eq : (μℂ S).re = (νℂ S).re := by rw [hμν]
  have hμ_re : (μℂ S).re = μ.real S := by
    simp [μℂ, withDensityᵥ_one_apply hS]
  have hν_re : (νℂ S).re = ∫ t in Ioc t₀ b, φ t := by
    have hpre : Ioi (0 : ℝ) ∩ Real.toNNReal ⁻¹' S = Ioc t₀ b := by
      ext t
      constructor
      · rintro ⟨(ht_pos : 0 < t), htS⟩
        have hmem : (t.toNNReal : ℝ) ∈ Ioc t₀ b := htS
        rwa [Real.coe_toNNReal t ht_pos.le] at hmem
      · intro ht
        have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht.1
        refine ⟨ht_pos, ?_⟩
        change (t.toNNReal : ℝ) ∈ Ioc t₀ b
        rwa [Real.coe_toNNReal t ht_pos.le]
    rw [VectorMeasure.map_apply σ continuous_real_toNNReal.measurable hS,
      withDensityᵥ_apply hφ_intℂ (continuous_real_toNNReal.measurable hS),
      Measure.restrict_restrict (continuous_real_toNNReal.measurable hS),
      inter_comm, hpre, integral_complex_ofReal, Complex.ofReal_re]
  have h_nonneg : 0 ≤ ∫ t in Ioc t₀ b, φ t := by
    rw [← hν_re, ← h_eq, hμ_re]
    exact measureReal_nonneg
  have h_sub : Ioc t₀ b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_le_of_lt ht₀ ht.1
  have h_int_Ioc : IntegrableOn φ (Ioc t₀ b) := hφ_int.mono_set h_sub
  have h_le : ∀ t ∈ Ioc t₀ b, φ t ≤ φ t₀ / 2 := by
    intro t ht
    have ht_ici : t ∈ Ici (0 : ℝ) := mem_Ici.mpr (ht₀.trans ht.1.le)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have htb : t ≤ b := ht.2
      dsimp only [b] at htb
      linarith
    have hfd := hδ ht_ici hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hfd
    linarith [hfd.1]
  have h_neg_int : ∫ t in Ioc t₀ b, φ t < 0 := by
    have hmono : ∫ t in Ioc t₀ b, φ t ≤ ∫ _ in Ioc t₀ b, φ t₀ / 2 := by
      refine setIntegral_mono_on h_int_Ioc (integrableOn_const (by simp [Real.volume_Ioc]))
        measurableSet_Ioc h_le
    have hconst : ∫ _ in Ioc t₀ b, φ t₀ / 2 = (b - t₀) * (φ t₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₀b.le]
    have hlt : (b - t₀) * (φ t₀ / 2) < 0 := by
      refine mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  exact h_neg_int.not_ge h_nonneg

end

end

end Papers.arxiv_2112_09966
