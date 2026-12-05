module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.Defs
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Leave-One-Out Efron–Stein Concentration and Conditional Bilinear Forms for `arXiv:2103.03204v1`

This module develops the complex leave-one-out Efron–Stein variance inequality, joint coordinate
pairing and leave-one-out independence helpers, self-averaging variance bounds for weighted
rank-one and symmetric rank-two resolvent traces, and conditional bilinear expectation and variance
decomposition identities against independent random complex matrices.

## Main declarations

* `ProbabilityTheory.iIndepFun_integral_norm_sub_mean_sq_le_sum_leaveOneOut`: complex leave-one-out
  Efron–Stein variance bound for square-integrable functions of independent coordinates.
* `ProbabilityTheory.iIndepFun_pair_of_indepFun`, `ProbabilityTheory.iIndepFun_indepFun_erase`:
  coordinatewise pairing of mutually independent families and leave-one-out independence.
* `ProbabilityTheory.norm_mul_inv_weightedRankOneSumErase_le`,
  `ProbabilityTheory.aemeasurable_mul_inv_weightedRankOneSumErase`,
  `ProbabilityTheory.indepFun_mul_inv_weightedRankOneSumErase`,
  `ProbabilityTheory.norm_mul_inv_symmetricRankTwoSumErase_le`,
  `ProbabilityTheory.aemeasurable_mul_inv_symmetricRankTwoSumErase`,
  `ProbabilityTheory.indepFun_mul_inv_symmetricRankTwoSumErase`: measurability, operator-norm, and
  independence APIs for leave-one-out resolvents.
* `ProbabilityTheory.memLp_trace_mul_inv_weightedRankOneSum`,
  `ProbabilityTheory.integral_norm_trace_weightedRankOneSum_sub_mean_sq_le`,
  `ProbabilityTheory.integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_moments`,
  `ProbabilityTheory.memLp_trace_mul_inv_symmetricRankTwoSum`,
  `ProbabilityTheory.integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le`,
  `ProbabilityTheory.integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le_bdd`: rank-one and
  symmetric rank-two resolvent trace self-averaging bounds.
* `ProbabilityTheory.indepFun_integral_dotProduct_mulVec_eq`,
  `ProbabilityTheory.indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le`: conditional
  expectation and variance decomposition for complex bilinear forms against an independent bounded
  random matrix.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `Lemma 2.2`, `Eq. (2.4)`, `Eq. (2.5)`, `Eq. (2.6)`, `Eq. (2.9)`, `Lemma 3.1`,
  `Eq. (4.11)`, `Eq. (4.12)`, `Lemma 4.3`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204


/-! ### 1. Complex leave-one-out Efron–Stein inequality -/

section LeaveOneOutEfronStein

private lemma evariance_le_lintegral_sq_sub_const {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} [IsProbabilityMeasure ν] {u : γ → ℝ} (hu : MemLp u 2 ν) (c : ℝ) :
    evariance u ν ≤ ∫⁻ y, ENNReal.ofReal ((u y - c) ^ 2) ∂ν := by
  have hv : MemLp (fun y ↦ u y - c) 2 ν := hu.sub (memLp_const c)
  have hsq : Integrable (fun y ↦ (u y - c) ^ 2) ν :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hvar_eq : Var[u; ν] = Var[fun y ↦ u y - c; ν] := by
    rw [variance_eq_integral hu.aestronglyMeasurable.aemeasurable,
      variance_eq_integral hv.aestronglyMeasurable.aemeasurable]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [integral_sub (hu.integrable one_le_two) (integrable_const c), integral_const]
    simp only [probReal_univ, one_smul]; ring
  rw [← ofReal_variance hu,
    ← ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hvar_eq, variance_eq_sub hv]
  simpa only [Pi.pow_apply] using sub_le_self _ (sq_nonneg (∫ y, (u y - c) ∂ν))

private lemma variance_le_sum_leaveOneOut_pi {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, MeasurableSpace (β a)] (μ : ∀ a, Measure (β a))
    [∀ a, IsProbabilityMeasure (μ a)] {g : (∀ a, β a) → ℝ} (hg_meas : Measurable g)
    (hg_lp : MemLp g 2 (Measure.pi μ)) {g_erase : α → (∀ b, β b) → ℝ}
    (hge_meas : ∀ a, Measurable (g_erase a)) (hge_lp : ∀ a, MemLp (g_erase a) 2 (Measure.pi μ))
    (hge_ind : ∀ a x y, g_erase a (Function.update x a y) = g_erase a x) :
    Var[g; Measure.pi μ] ≤ ∑ a : α, ∫ x, (g x - g_erase a x) ^ 2 ∂Measure.pi μ := by
  have hterm (a : α) :
      ∫⁻ x, evariance (fun y ↦ g (Function.update x a y)) (μ a) ∂Measure.pi μ ≤
        ENNReal.ofReal (∫ x, (g x - g_erase a x) ^ 2 ∂Measure.pi μ) := by
    let H : (∀ b, β b) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((g z - g_erase a z) ^ 2)
    have hH_meas : Measurable H :=
      ENNReal.measurable_ofReal.comp ((hg_meas.sub (hge_meas a)).pow_const 2)
    have hsub_lp : MemLp (fun x ↦ g x - g_erase a x) 2 (Measure.pi μ) := hg_lp.sub (hge_lp a)
    have hsq_int : Integrable (fun x ↦ (g x - g_erase a x) ^ 2) (Measure.pi μ) :=
      (memLp_two_iff_integrable_sq hsub_lp.aestronglyMeasurable).mp hsub_lp
    have hae : ∀ᵐ x ∂Measure.pi μ,
        evariance (fun y ↦ g (Function.update x a y)) (μ a) ≤
          ∫⁻ y, H (Function.update x a y) ∂μ a := by
      filter_upwards [TauCeti.ae_memLp_pi_update μ a hg_lp] with x hx
      refine (evariance_le_lintegral_sq_sub_const hx (g_erase a x)).trans_eq
        (lintegral_congr fun y ↦ ?_)
      dsimp only [H]; rw [hge_ind a x y]
    exact (lintegral_mono_ae hae).trans_eq <| (TauCeti.lintegral_pi_update μ hH_meas a).trans
      (ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hev : evariance g (Measure.pi μ) ≤
      ENNReal.ofReal (∑ a : α, ∫ x, (g x - g_erase a x) ^ 2 ∂Measure.pi μ) :=
    (TauCeti.Probability.efronStein μ hg_meas hg_lp).trans <|
      (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).symm
  exact ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hev

private lemma integral_norm_sub_mean_sq_eq_var_re_add_var_im {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P =
      Var[fun ω ↦ (f ω).re; P] + Var[fun ω ↦ (f ω).im; P] := by
  have hint : Integrable f P := hf.integrable one_le_two
  have hre_int : (∫ ω', f ω' ∂P).re = ∫ ω', (f ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  have him_int : (∫ ω', f ω' ∂P).im = ∫ ω', (f ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have hre_mem : MemLp (fun ω ↦ (f ω).re) 2 P := Complex.reCLM.comp_memLp' hf
  have him_mem : MemLp (fun ω ↦ (f ω).im) 2 P := Complex.imCLM.comp_memLp' hf
  have hre_sq : Integrable (fun ω ↦ ((f ω).re - ∫ ω', (f ω').re ∂P) ^ 2) P := by
    have hsub := hre_mem.sub (memLp_const (∫ ω', (f ω').re ∂P))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have him_sq : Integrable (fun ω ↦ ((f ω).im - ∫ ω', (f ω').im ∂P) ^ 2) P := by
    have hsub := him_mem.sub (memLp_const (∫ ω', (f ω').im ∂P))
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  rw [variance_eq_integral hre_mem.aestronglyMeasurable.aemeasurable,
    variance_eq_integral him_mem.aestronglyMeasurable.aemeasurable, ← integral_add hre_sq him_sq]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    hre_int, him_int, sq, sq]

/-- **Complex leave-one-out Efron–Stein inequality**: for mutually independent almost-everywhere
measurable coordinates `(Z a)_{a : α}`, a measurable square-integrable function
`F : (∀ a, β a) → ℂ`, and measurable square-integrable leave-one-out approximations `F_erase a`
that do not depend on coordinate `a`, the mean squared fluctuation of `F (Z)` around its mean is at
most `∑ a, ∫ ω, ‖F (Z ω) - F_erase a (Z ω)‖ ^ 2 ∂P`. -/
theorem iIndepFun_integral_norm_sub_mean_sq_le_sum_leaveOneOut
    {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, MeasurableSpace (β a)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ a, Ω → β a} (hZ : ∀ a, AEMeasurable (Z a) P) (hind : iIndepFun Z P)
    {F : (∀ a, β a) → ℂ} (hF_meas : Measurable F)
    (hF_lp : MemLp (fun ω ↦ F (fun a ↦ Z a ω)) 2 P)
    {F_erase : α → (∀ b, β b) → ℂ} (hFe_meas : ∀ a, Measurable (F_erase a))
    (hFe_lp : ∀ a, MemLp (fun ω ↦ F_erase a (fun b ↦ Z b ω)) 2 P)
    (hFe_ind : ∀ a x y, F_erase a (Function.update x a y) = F_erase a x) :
    ∫ ω, ‖F (fun b ↦ Z b ω) - ∫ ω', F (fun b ↦ Z b ω') ∂P‖ ^ 2 ∂P ≤
      ∑ a : α, ∫ ω, ‖F (fun b ↦ Z b ω) - F_erase a (fun b ↦ Z b ω)‖ ^ 2 ∂P := by
  let μ : ∀ a, Measure (β a) := fun a ↦ P.map (Z a)
  have hT_meas : AEMeasurable (fun ω b ↦ Z b ω) P := aemeasurable_pi_iff.2 hZ
  have hmap : P.map (fun ω b ↦ Z b ω) = Measure.pi μ := hind.map_fun_eq_pi_map hZ
  have hF_pi : MemLp F 2 (Measure.pi μ) := by
    rw [← hmap]; exact (memLp_map_measure_iff hF_meas.aestronglyMeasurable hT_meas).2 hF_lp
  have hFe_pi (a : α) : MemLp (F_erase a) 2 (Measure.pi μ) := by
    rw [← hmap]
    exact (memLp_map_measure_iff (hFe_meas a).aestronglyMeasurable hT_meas).2 (hFe_lp a)
  have hre := variance_le_sum_leaveOneOut_pi μ
    (Complex.continuous_re.measurable.comp hF_meas) (Complex.reCLM.comp_memLp' hF_pi)
    (fun a ↦ Complex.continuous_re.measurable.comp (hFe_meas a))
    (fun a ↦ Complex.reCLM.comp_memLp' (hFe_pi a))
    (fun a x y ↦ congrArg Complex.re (hFe_ind a x y))
  have him := variance_le_sum_leaveOneOut_pi μ
    (Complex.continuous_im.measurable.comp hF_meas) (Complex.imCLM.comp_memLp' hF_pi)
    (fun a ↦ Complex.continuous_im.measurable.comp (hFe_meas a))
    (fun a ↦ Complex.imCLM.comp_memLp' (hFe_pi a))
    (fun a x y ↦ congrArg Complex.im (hFe_ind a x y))
  have hpi_lhs : ∫ ω, ‖F (fun b ↦ Z b ω) - ∫ ω', F (fun b ↦ Z b ω') ∂P‖ ^ 2 ∂P =
      Var[fun x ↦ (F x).re; Measure.pi μ] + Var[fun x ↦ (F x).im; Measure.pi μ] := by
    have hmean : ∫ ω', F (fun b ↦ Z b ω') ∂P = ∫ x, F x ∂Measure.pi μ := by
      rw [← hmap]; exact (integral_map hT_meas hF_meas.aestronglyMeasurable).symm
    let g_lhs : (∀ b, β b) → ℝ := fun x ↦ ‖F x - ∫ x', F x' ∂Measure.pi μ‖ ^ 2
    have hg_lhs : Measurable g_lhs := (hF_meas.sub measurable_const).norm.pow_const 2
    have hlhs_eq : ∫ ω, ‖F (fun b ↦ Z b ω) - ∫ ω', F (fun b ↦ Z b ω') ∂P‖ ^ 2 ∂P =
        ∫ x, g_lhs x ∂Measure.pi μ := by
      rw [hmean]
      change ∫ ω, g_lhs (fun b ↦ Z b ω) ∂P = ∫ x, g_lhs x ∂Measure.pi μ
      rw [← hmap]; exact (integral_map hT_meas hg_lhs.aestronglyMeasurable).symm
    rw [hlhs_eq, integral_norm_sub_mean_sq_eq_var_re_add_var_im hF_pi]
  have hpi_rhs (a : α) :
      ∫ x, ((F x).re - (F_erase a x).re) ^ 2 ∂Measure.pi μ +
          ∫ x, ((F x).im - (F_erase a x).im) ^ 2 ∂Measure.pi μ =
        ∫ ω, ‖F (fun b ↦ Z b ω) - F_erase a (fun b ↦ Z b ω)‖ ^ 2 ∂P := by
    have hdiff_lp : MemLp (fun x ↦ F x - F_erase a x) 2 (Measure.pi μ) := hF_pi.sub (hFe_pi a)
    have hre_sq : Integrable (fun x ↦ ((F x).re - (F_erase a x).re) ^ 2) (Measure.pi μ) :=
      (memLp_two_iff_integrable_sq (Complex.reCLM.comp_memLp' hdiff_lp).aestronglyMeasurable).mp
        (Complex.reCLM.comp_memLp' hdiff_lp)
    have him_sq : Integrable (fun x ↦ ((F x).im - (F_erase a x).im) ^ 2) (Measure.pi μ) :=
      (memLp_two_iff_integrable_sq (Complex.imCLM.comp_memLp' hdiff_lp).aestronglyMeasurable).mp
        (Complex.imCLM.comp_memLp' hdiff_lp)
    let g_rhs : (∀ b, β b) → ℝ := fun x ↦ ‖F x - F_erase a x‖ ^ 2
    have hg_rhs : Measurable g_rhs := (hF_meas.sub (hFe_meas a)).norm.pow_const 2
    have hpt : (fun x ↦ ((F x).re - (F_erase a x).re) ^ 2 + ((F x).im - (F_erase a x).im) ^ 2) =
        g_rhs := funext fun x ↦ by
      dsimp only [g_rhs]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq, sq]
    rw [← integral_add hre_sq him_sq, hpt, ← hmap]
    exact integral_map hT_meas hg_rhs.aestronglyMeasurable
  rw [hpi_lhs]
  refine (add_le_add hre him).trans ?_
  rw [← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun a _ ↦ hpi_rhs a)

end LeaveOneOutEfronStein

/-! ### 2. Joint pairing and leave-one-out independence helpers -/

section IndependenceHelpers

/-- If `(X a)_{a : α}` and `(Y a)_{a : α}` are each mutually independent families of
almost-everywhere measurable random variables, and the joint tuples `ω ↦ (X a ω)_a` and
`ω ↦ (Y a ω)_a` are independent of each other, then the paired coordinates
`a ↦ (ω ↦ (X a ω, Y a ω))` are mutually independent and `X a` is independent of `Y a` for every
`a`. -/
theorem iIndepFun_pair_of_indepFun {Ω α : Type*} [MeasurableSpace Ω]
    {γ δ : α → Type*} [∀ a, MeasurableSpace (γ a)] [∀ a, MeasurableSpace (δ a)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ a, Ω → γ a} (hX : ∀ a, AEMeasurable (X a) P) (hiX : iIndepFun X P)
    {Y : ∀ a, Ω → δ a} (hY : ∀ a, AEMeasurable (Y a) P) (hiY : iIndepFun Y P)
    (hXY : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) P) :
    iIndepFun (fun a ω ↦ (X a ω, Y a ω)) P ∧ ∀ a, IndepFun (X a) (Y a) P := by
  classical
  have hcoord (a : α) : IndepFun (X a) (Y a) P :=
    hXY.comp (measurable_pi_apply a) (measurable_pi_apply a)
  refine ⟨?_, hcoord⟩
  let X' : ∀ a, Ω → γ a := fun a ↦ (hX a).mk (X a)
  let Y' : ∀ a, Ω → δ a := fun a ↦ (hY a).mk (Y a)
  let Z' : ∀ a, Ω → γ a × δ a := fun a ω ↦ (X' a ω, Y' a ω)
  have hZ'_meas (a : α) : Measurable (Z' a) := (hX a).measurable_mk.prodMk (hY a).measurable_mk
  have hiX' : iIndepFun X' P := hiX.congr fun a ↦ (hX a).ae_eq_mk
  have hiY' : iIndepFun Y' P := hiY.congr fun a ↦ (hY a).ae_eq_mk
  have hcoord' (a : α) : IndepFun (X' a) (Y' a) P :=
    (hcoord a).congr (hX a).ae_eq_mk (hY a).ae_eq_mk
  have hrect (U : Finset α) (R : ∀ a, Set (γ a)) (hR : ∀ a ∈ U, MeasurableSet (R a))
      (Q : ∀ a, Set (δ a)) (hQ : ∀ a ∈ U, MeasurableSet (Q a)) :
      P (⋂ a ∈ U, Z' a ⁻¹' (R a ×ˢ Q a)) = ∏ a ∈ U, P (Z' a ⁻¹' (R a ×ˢ Q a)) := by
    have hXY_U : IndepFun (fun ω (a : U) ↦ X' a.1 ω) (fun ω (a : U) ↦ Y' a.1 ω) P := by
      have h1 : IndepFun (fun ω (a : U) ↦ X a.1 ω) (fun ω (a : U) ↦ Y a.1 ω) P :=
        hXY.comp (measurable_pi_iff.2 fun a : U ↦ measurable_pi_apply a.1)
          (measurable_pi_iff.2 fun a : U ↦ measurable_pi_apply a.1)
      exact h1.congr
        ((Filter.eventually_all.2 fun a : U ↦ (hX a.1).ae_eq_mk).mono fun _ hω ↦ funext hω)
        ((Filter.eventually_all.2 fun a : U ↦ (hY a.1).ae_eq_mk).mono fun _ hω ↦ funext hω)
    let EU : Set (∀ a : U, γ a.1) := Set.univ.pi fun a ↦ R a.1
    let FU : Set (∀ a : U, δ a.1) := Set.univ.pi fun a ↦ Q a.1
    have hpreX : (fun ω (a : U) ↦ X' a.1 ω) ⁻¹' EU = ⋂ a ∈ U, X' a ⁻¹' R a := by ext ω; simp [EU]
    have hpreY : (fun ω (a : U) ↦ Y' a.1 ω) ⁻¹' FU = ⋂ a ∈ U, Y' a ⁻¹' Q a := by ext ω; simp [FU]
    have hinter : (⋂ a ∈ U, Z' a ⁻¹' (R a ×ˢ Q a)) =
        (⋂ a ∈ U, X' a ⁻¹' R a) ∩ (⋂ a ∈ U, Y' a ⁻¹' Q a) := by ext ω; simp [Z', forall_and]
    rw [hinter, ← hpreX, ← hpreY,
      hXY_U.measure_inter_preimage_eq_mul EU FU (.univ_pi fun a ↦ hR a.1 a.2)
        (.univ_pi fun a ↦ hQ a.1 a.2),
      hpreX, hpreY, hiX'.measure_inter_preimage_eq_mul U hR,
      hiY'.measure_inter_preimage_eq_mul U hQ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a ha ↦
      ((hcoord' a).measure_inter_preimage_eq_mul (R a) (Q a) (hR a ha) (hQ a ha)).symm
  have hmix (T : Finset α) : ∀ (U : Finset α), Disjoint T U →
      ∀ (sets : ∀ a, Set (γ a × δ a)), (∀ a ∈ T, MeasurableSet (sets a)) →
      ∀ (R : ∀ a, Set (γ a)), (∀ a ∈ U, MeasurableSet (R a)) →
      ∀ (Q : ∀ a, Set (δ a)), (∀ a ∈ U, MeasurableSet (Q a)) →
      P ((⋂ a ∈ T, Z' a ⁻¹' sets a) ∩ (⋂ a ∈ U, Z' a ⁻¹' (R a ×ˢ Q a))) =
        (∏ a ∈ T, P (Z' a ⁻¹' sets a)) * (∏ a ∈ U, P (Z' a ⁻¹' (R a ×ˢ Q a))) := by
    induction T using Finset.induction with
    | empty => intro U _ _ _ R hR Q hQ; simpa using hrect U R hR Q hQ
    | insert a₀ T ha₀ ih =>
      intro U hdisj sets hsets R hR Q hQ
      have ha₀U : a₀ ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a₀ T)
      have hdisj' : Disjoint T (insert a₀ U) := Finset.disjoint_insert_right.mpr
        ⟨ha₀, Finset.disjoint_of_subset_left (Finset.subset_insert a₀ T) hdisj⟩
      let Rest : Set Ω := (⋂ a ∈ T, Z' a ⁻¹' sets a) ∩ (⋂ a ∈ U, Z' a ⁻¹' (R a ×ˢ Q a))
      let c : ℝ≥0∞ := (∏ a ∈ T, P (Z' a ⁻¹' sets a)) * (∏ a ∈ U, P (Z' a ⁻¹' (R a ×ˢ Q a)))
      have hν_eq : (P.restrict Rest).map (Z' a₀) = c • P.map (Z' a₀) := by
        refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
        rw [Measure.map_apply (hZ'_meas a₀) (hA.prod hB),
          Measure.restrict_apply ((hZ'_meas a₀) (hA.prod hB)), smul_apply, smul_eq_mul,
          Measure.map_apply (hZ'_meas a₀) (hA.prod hB)]
        let R' := Function.update R a₀ A
        let Q' := Function.update Q a₀ B
        have hR' : ∀ a ∈ insert a₀ U, MeasurableSet (R' a) := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | haU
          · simpa [R'] using hA
          · simpa [R', show a ≠ a₀ from fun h ↦ ha₀U (h ▸ haU)] using hR a haU
        have hQ' : ∀ a ∈ insert a₀ U, MeasurableSet (Q' a) := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | haU
          · simpa [Q'] using hB
          · simpa [Q', show a ≠ a₀ from fun h ↦ ha₀U (h ▸ haU)] using hQ a haU
        have hset_eq : Z' a₀ ⁻¹' (A ×ˢ B) ∩ Rest =
            (⋂ a ∈ T, Z' a ⁻¹' sets a) ∩ (⋂ a ∈ insert a₀ U, Z' a ⁻¹' (R' a ×ˢ Q' a)) := by
          have hU_eq : (⋂ a ∈ U, Z' a ⁻¹' (R' a ×ˢ Q' a)) = ⋂ a ∈ U, Z' a ⁻¹' (R a ×ˢ Q a) := by
            ext ω; simp only [Set.mem_iInter]
            exact forall₂_congr fun a haU ↦ by
              simp [R', Q', show a ≠ a₀ from fun h ↦ ha₀U (h ▸ haU)]
          rw [Finset.set_biInter_insert, hU_eq]
          simp only [Rest, R', Q', Function.update_self]; ext ω; simp [and_left_comm, and_assoc]
        have hprod_U : (∏ a ∈ insert a₀ U, P (Z' a ⁻¹' (R' a ×ˢ Q' a))) =
            P (Z' a₀ ⁻¹' (A ×ˢ B)) * (∏ a ∈ U, P (Z' a ⁻¹' (R a ×ˢ Q a))) := by
          rw [Finset.prod_insert ha₀U]
          dsimp only [R', Q']
          rw [Function.update_self, Function.update_self]
          exact congrArg _ (Finset.prod_congr rfl fun a haU ↦ by
            simp [Function.update_of_ne (show a ≠ a₀ from fun h ↦ ha₀U (h ▸ haU))])
        rw [hset_eq, ih (insert a₀ U) hdisj' sets
          (fun a ha ↦ hsets a (Finset.mem_insert_of_mem ha)) R' hR' Q' hQ', hprod_U]
        dsimp only [c]; ring
      have heval := congrArg (fun ν : Measure (γ a₀ × δ a₀) ↦ ν (sets a₀)) hν_eq
      have hm₀ := hsets a₀ (Finset.mem_insert_self a₀ T)
      simp only [Measure.map_apply (hZ'_meas a₀) hm₀, Measure.restrict_apply ((hZ'_meas a₀) hm₀),
        smul_apply, smul_eq_mul] at heval
      rw [Finset.set_biInter_insert, Set.inter_assoc, heval, Finset.prod_insert ha₀]
      dsimp only [c]; ring
  have hiZ' : iIndepFun Z' P := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S {sets} hs ↦ by
    simpa using hmix S ∅ (Finset.disjoint_empty_right S) sets hs
      (fun _ ↦ Set.univ) (fun _ _ ↦ .univ) (fun _ ↦ Set.univ) (fun _ _ ↦ .univ)
  exact hiZ'.congr fun a ↦ ((hX a).ae_eq_mk.and (hY a).ae_eq_mk).mono fun _ ⟨hx, hy⟩ ↦ by
    dsimp only [Z']; rw [hx, hy]

/-- For a mutually independent family `(Z b)_{b : α}` of almost-everywhere measurable coordinates on
a finite index type `α`, any measurable function of the coordinates `(Z b)_{b ≠ a}` is independent
of `Z a`. -/
theorem iIndepFun_indepFun_erase {Ω α E : Type*} [MeasurableSpace Ω] [Finite α]
    {β : α → Type*} [∀ a, MeasurableSpace (β a)] [MeasurableSpace E] {P : Measure Ω}
    {Z : ∀ a, Ω → β a} (hZ : ∀ a, AEMeasurable (Z a) P) (hind : iIndepFun Z P)
    (a : α) {g : (∀ b : {b : α // b ≠ a}, β b.1) → E} (hg : Measurable g) :
    IndepFun (fun ω ↦ g (fun b ↦ Z b.1 ω)) (Z a) P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hpair := hind.indepFun_finset₀ (Finset.univ.erase a) {a}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a _)) hZ
  let Ψ₁ : (∀ b : Finset.univ.erase a, β b.1) → E :=
    fun u ↦ g (fun b ↦ u ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩)
  let Ψ₂ : (∀ b : ({a} : Finset α), β b.1) → β a := fun v ↦ v ⟨a, Finset.mem_singleton_self a⟩
  simpa only [Function.comp_def, Ψ₁, Ψ₂] using hpair.comp
    (hg.comp (measurable_pi_iff.2 fun b ↦
      measurable_pi_apply (⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩ :
        Finset.univ.erase a)))
    (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset α)))

end IndependenceHelpers

/-! ### 3. Measurability, operator-norm, and independence helpers for leave-one-out resolvents -/

section ResolventEraseHelpers

/-- A random coordinate vector `u : Ω → ι → ℝ` whose Euclidean `ℓ²` lift lies in `Lᵖ(P)` is
almost-everywhere measurable. -/
theorem aemeasurable_of_memLp_toLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {u : Ω → ι → ℝ} {p : ℝ≥0∞} (hu : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) p P) :
    AEMeasurable u P :=
  (WithLp.measurable_ofLp 2 (ι → ℝ)).comp_aemeasurable hu.aestronglyMeasurable.aemeasurable

private def extendErase {α γ : Type*} [DecidableEq α] (d : γ) (a : α)
    (u : {b : α // b ≠ a} → γ) (b : α) : γ :=
  if h : b ≠ a then u ⟨b, h⟩ else d

private lemma measurable_extendErase {α γ : Type*} [DecidableEq α] [MeasurableSpace γ]
    (d : γ) (a : α) : Measurable (extendErase d a) := by
  refine measurable_pi_iff.2 fun b ↦ ?_
  by_cases h : b ≠ a
  · rw [show (fun u : {b : α // b ≠ a} → γ ↦ extendErase d a u b) = fun u ↦ u ⟨b, h⟩ from
      funext fun _ ↦ dite_eq_left h]
    exact measurable_pi_apply (⟨b, h⟩ : {b : α // b ≠ a})
  · rw [show (fun u : {b : α // b ≠ a} → γ ↦ extendErase d a u b) = fun _ ↦ d from
      funext fun _ ↦ dite_eq_right h]
    exact measurable_const

private lemma extendErase_of_ne {α γ : Type*} [DecidableEq α] (d : γ) {a b : α}
    (u : {b : α // b ≠ a} → γ) (hb : b ≠ a) :
    extendErase d a u b = u ⟨b, hb⟩ := dite_eq_left hb

private lemma measurable_mul_inv_map_ofReal_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (z : ℂ) :
    Measurable (fun S : Matrix ι ι ℝ ↦ K * (S.map Complex.ofReal - z • 1)⁻¹) := by
  have hshift : Measurable (fun S : Matrix ι ι ℝ ↦ S.map Complex.ofReal - z • 1) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp only [Matrix.sub_apply, Matrix.map_apply]
      exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub measurable_const
  have hmul : Measurable (fun G : Matrix ι ι ℂ ↦ K * G) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply
  exact hmul.comp (TauCeti.measurable_matrix_inv.comp hshift)

private lemma aemeasurable_mul_inv_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {S : Ω → Matrix ι ι ℝ}
    (hS : AEMeasurable S P) (K : Matrix ι ι ℂ) (z : ℂ) :
    AEMeasurable (fun ω ↦ K * ((S ω).map Complex.ofReal - z • 1)⁻¹) P :=
  (measurable_mul_inv_map_ofReal_sub_smul_one K z).comp_aemeasurable hS

private lemma indepFun_mul_inv_of_indepFun {Ω ι γ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace γ] {P : Measure Ω}
    {S : Ω → Matrix ι ι ℝ} {W : Ω → γ} (h : IndepFun S W P) (K : Matrix ι ι ℂ) (z : ℂ) :
    IndepFun (fun ω ↦ K * ((S ω).map Complex.ofReal - z • 1)⁻¹) W P :=
  h.comp (measurable_mul_inv_map_ofReal_sub_smul_one K z) measurable_id

private lemma measurable_matrix_trace {ι : Type*} [Fintype ι] :
    Measurable (fun M : Matrix ι ι ℂ ↦ M.trace) :=
  Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply

private lemma measurable_weightedRankOneSum_tuple {α ι : Type*} [Fintype α] :
    Measurable (fun w : α → ℝ × (ι → ℝ) ↦
      weightedRankOneSum (fun b ↦ (w b).1) (fun b ↦ (w b).2)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [weightedRankOneSum_apply]
  exact Finset.measurable_sum _ fun b _ ↦ by fun_prop

private lemma measurable_weightedRankOneSumErase_tuple {α ι : Type*} [Fintype α] [DecidableEq α]
    (a : α) :
    Measurable (fun w : α → ℝ × (ι → ℝ) ↦
      weightedRankOneSumErase (fun b ↦ (w b).1) (fun b ↦ (w b).2) a) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [weightedRankOneSumErase_apply]
  exact Finset.measurable_sum _ fun b _ ↦ by fun_prop

private lemma measurable_symmetricRankTwoSum_tuple {α ι : Type*} [Fintype α] :
    Measurable (fun w : α → ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      symmetricRankTwoSum (fun b ↦ (w b).1) (fun b ↦ (w b).2.1) (fun b ↦ (w b).2.2)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [symmetricRankTwoSum_apply]
  exact Finset.measurable_sum _ fun b _ ↦ by fun_prop

private lemma measurable_symmetricRankTwoSumErase_tuple {α ι : Type*} [Fintype α] [DecidableEq α]
    (a : α) :
    Measurable (fun w : α → ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      symmetricRankTwoSumErase
        (fun b ↦ (w b).1) (fun b ↦ (w b).2.1) (fun b ↦ (w b).2.2) a) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp_rw [symmetricRankTwoSumErase_apply]
  exact Finset.measurable_sum _ fun b _ ↦ by fun_prop

private lemma norm_mul_inv_map_ofReal_sub_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖K * (S.map Complex.ofReal - z • 1)⁻¹‖ ≤ ‖K‖ / |z.im| := by
  rw [div_eq_mul_inv]
  exact (norm_mul_le K _).trans
    (mul_le_mul_of_nonneg_left (hS.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz) (norm_nonneg K))

private lemma indepFun_erase_matrix {Ω α γ ι : Type*} [MeasurableSpace Ω]
    [Finite α] [DecidableEq α] [MeasurableSpace γ] {P : Measure Ω}
    {Z : α → Ω → γ} (hZ_meas : ∀ b, AEMeasurable (Z b) P) (hZ_ind : iIndepFun Z P)
    (d₀ : γ) (a : α) (A_erase : (α → γ) → Matrix ι ι ℝ) (hAe_meas : Measurable A_erase)
    {S : Ω → Matrix ι ι ℝ}
    (hS_eq : ∀ ω, A_erase (extendErase d₀ a (fun c : {b : α // b ≠ a} ↦ Z c.1 ω)) = S ω) :
    IndepFun S (Z a) P := by
  have hind := iIndepFun_indepFun_erase hZ_meas hZ_ind a
    (hAe_meas.comp (measurable_extendErase d₀ a))
  simpa only [Function.comp_def, funext hS_eq] using hind

/-- Operator-norm bound `‖K * G_erase‖ ≤ ‖K‖ / |z.im|` for the leave-one-out weighted rank-one
resolvent at any `z : ℂ` with `z.im ≠ 0`. -/
theorem norm_mul_inv_weightedRankOneSumErase_le
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (ξ : α → ℝ) (y : α → ι → ℝ) (K : Matrix ι ι ℂ) (a : α) {z : ℂ} (hz : z.im ≠ 0) :
    ‖K * ((weightedRankOneSumErase ξ y a).map Complex.ofReal - z • 1)⁻¹‖ ≤
      ‖K‖ / |z.im| :=
  norm_mul_inv_map_ofReal_sub_smul_one_le (isHermitian_weightedRankOneSumErase ξ y a) K hz

/-- Almost-everywhere measurability of `ω ↦ K * ((weightedRankOneSumErase ξ y a)_ℂ - z • 1)⁻¹`. -/
theorem aemeasurable_mul_inv_weightedRankOneSumErase
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ξ : α → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P)
    {y : α → Ω → ι → ℝ} (hy : ∀ b, AEMeasurable (y b) P)
    (K : Matrix ι ι ℂ) (z : ℂ) (a : α) :
    AEMeasurable (fun ω ↦
      K * ((weightedRankOneSumErase
        (fun b ↦ ξ b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹) P :=
  aemeasurable_mul_inv_of_aemeasurable
    ((measurable_weightedRankOneSumErase_tuple a).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun b ↦ (hξ b).prodMk (hy b))) K z

/-- Independence of `ω ↦ K * ((weightedRankOneSumErase ξ y a)_ℂ - z • 1)⁻¹` from `(ξ a, y a)`. -/
theorem indepFun_mul_inv_weightedRankOneSumErase
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    {y : α → Ω → ι → ℝ} (hy : ∀ b, AEMeasurable (y b) P) (hiy : iIndepFun y P)
    (hξy : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ y b ω) P)
    (K : Matrix ι ι ℂ) (z : ℂ) (a : α) :
    IndepFun
      (fun ω ↦ K * ((weightedRankOneSumErase
        (fun b ↦ ξ b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)
      (fun ω ↦ (ξ a ω, y a ω)) P :=
  indepFun_mul_inv_of_indepFun
    (indepFun_erase_matrix (fun b ↦ (hξ b).prodMk (hy b))
      (iIndepFun_pair_of_indepFun hξ hiξ hy hiy hξy).1 (0, 0) a
      (fun w ↦ weightedRankOneSumErase (fun b ↦ (w b).1) (fun b ↦ (w b).2) a)
      (measurable_weightedRankOneSumErase_tuple a) fun ω ↦ by
        rw [weightedRankOneSumErase_def, weightedRankOneSumErase_def]
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [extendErase_of_ne _ _ (Finset.ne_of_mem_erase hb)]) K z

/-- Operator-norm bound `‖K * G_erase‖ ≤ ‖K‖ / |z.im|` for the leave-one-out symmetric rank-two
resolvent at any `z : ℂ` with `z.im ≠ 0`. -/
theorem norm_mul_inv_symmetricRankTwoSumErase_le
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (ξ : α → ℝ) (x y : α → ι → ℝ) (K : Matrix ι ι ℂ) (a : α) {z : ℂ} (hz : z.im ≠ 0) :
    ‖K * ((symmetricRankTwoSumErase ξ x y a).map Complex.ofReal - z • 1)⁻¹‖ ≤
      ‖K‖ / |z.im| :=
  norm_mul_inv_map_ofReal_sub_smul_one_le
    (isHermitian_symmetricRankTwoSumErase ξ x y a) K hz

/-- Almost-everywhere measurability of
`ω ↦ K * ((symmetricRankTwoSumErase ξ x y a)_ℂ - z • 1)⁻¹`. -/
theorem aemeasurable_mul_inv_symmetricRankTwoSumErase
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ξ : α → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P)
    {x y : α → Ω → ι → ℝ} (hx : ∀ b, AEMeasurable (x b) P) (hy : ∀ b, AEMeasurable (y b) P)
    (K : Matrix ι ι ℂ) (z : ℂ) (a : α) :
    AEMeasurable (fun ω ↦
      K * ((symmetricRankTwoSumErase
        (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹) P :=
  aemeasurable_mul_inv_of_aemeasurable
    ((measurable_symmetricRankTwoSumErase_tuple a).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun b ↦ (hξ b).prodMk ((hx b).prodMk (hy b)))) K z

/-- Independence of `ω ↦ K * ((symmetricRankTwoSumErase ξ x y a)_ℂ - z • 1)⁻¹` from
`(ξ a, (x a, y a))`. -/
theorem indepFun_mul_inv_symmetricRankTwoSumErase
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    {x y : α → Ω → ι → ℝ} (hx : ∀ b, AEMeasurable (x b) P) (hy : ∀ b, AEMeasurable (y b) P)
    (hixy : iIndepFun (fun b ω ↦ (x b ω, y b ω)) P)
    (hξxy : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ (x b ω, y b ω)) P)
    (K : Matrix ι ι ℂ) (z : ℂ) (a : α) :
    IndepFun
      (fun ω ↦ K * ((symmetricRankTwoSumErase
        (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)
      (fun ω ↦ (ξ a ω, (x a ω, y a ω))) P :=
  indepFun_mul_inv_of_indepFun
    (indepFun_erase_matrix (fun b ↦ (hξ b).prodMk ((hx b).prodMk (hy b)))
      (iIndepFun_pair_of_indepFun hξ hiξ (fun b ↦ (hx b).prodMk (hy b)) hixy hξxy).1
      (0, (0, 0)) a
      (fun w ↦ symmetricRankTwoSumErase
        (fun b ↦ (w b).1) (fun b ↦ (w b).2.1) (fun b ↦ (w b).2.2) a)
      (measurable_symmetricRankTwoSumErase_tuple a) fun ω ↦ by
        rw [symmetricRankTwoSumErase_def, symmetricRankTwoSumErase_def]
        exact Finset.sum_congr rfl fun b hb ↦ by
          rw [extendErase_of_ne _ _ (Finset.ne_of_mem_erase hb)]) K z

end ResolventEraseHelpers

/-! ### 4. Self-averaging variance bounds for rank-one and rank-two resolvent traces -/

section TraceVarianceBounds

private lemma norm_trace_mul_inv_map_ofReal_sub_smul_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(K * (S.map Complex.ofReal - z • 1)⁻¹).trace‖ ≤
      (Fintype.card ι : ℝ) * (‖K‖ / |z.im|) :=
  (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_inv_map_ofReal_sub_smul_one_le hS K hz)
      (Nat.cast_nonneg _))

private lemma memLp_trace_mul_inv_of_hermitian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Matrix ι ι ℝ}
    (hS_meas : AEMeasurable S P) (hS_herm : ∀ ω, (S ω).IsHermitian)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun ω ↦ (K * ((S ω).map Complex.ofReal - z • 1)⁻¹).trace) 2 P :=
  MemLp.of_bound
    (measurable_matrix_trace.comp_aemeasurable
      (aemeasurable_mul_inv_of_aemeasurable hS_meas K z)).aestronglyMeasurable
    ((Fintype.card ι : ℝ) * (‖K‖ / |z.im|))
    (.of_forall fun ω ↦ norm_trace_mul_inv_map_ofReal_sub_smul_one_le (hS_herm ω) K hz)

private lemma integrable_norm_trace_mul_inv_sub_sq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {S₁ S₂ : Ω → Matrix ι ι ℝ}
    (hS₁_meas : AEMeasurable S₁ P) (hS₁_herm : ∀ ω, (S₁ ω).IsHermitian)
    (hS₂_meas : AEMeasurable S₂ P) (hS₂_herm : ∀ ω, (S₂ ω).IsHermitian)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ ‖(K * (((S₁ ω).map Complex.ofReal - z • 1)⁻¹ -
      ((S₂ ω).map Complex.ofReal - z • 1)⁻¹)).trace‖ ^ 2) P := by
  have hdiff : MemLp (fun ω ↦ (K * (((S₁ ω).map Complex.ofReal - z • 1)⁻¹ -
      ((S₂ ω).map Complex.ofReal - z • 1)⁻¹)).trace) 2 P :=
    ((memLp_trace_mul_inv_of_hermitian hS₁_meas hS₁_herm K hz).sub
      (memLp_trace_mul_inv_of_hermitian hS₂_meas hS₂_herm K hz)).ae_eq
      (.of_forall fun _ ↦ by simp [Matrix.mul_sub, Matrix.trace_sub])
  exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff

private lemma integral_norm_trace_resolvent_sub_mean_sq_le
    {Ω α γ ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [MeasurableSpace γ]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : α → Ω → γ} (hZ_meas : ∀ a, AEMeasurable (Z a) P) (hZ_ind : iIndepFun Z P)
    (A : (α → γ) → Matrix ι ι ℝ) (hA_meas : Measurable A) (hA_herm : ∀ w, (A w).IsHermitian)
    (A_erase : α → (α → γ) → Matrix ι ι ℝ) (hAe_meas : ∀ a, Measurable (A_erase a))
    (hAe_herm : ∀ a w, (A_erase a w).IsHermitian)
    (hAe_ind : ∀ a w v, A_erase a (Function.update w a v) = A_erase a w)
    {S : Ω → Matrix ι ι ℝ} (hS_eq : ∀ ω, S ω = A (fun a ↦ Z a ω))
    {S_erase : α → Ω → Matrix ι ι ℝ} (hSe_eq : ∀ a ω, S_erase a ω = A_erase a (fun b ↦ Z b ω))
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Ω → Matrix ι ι ℂ := fun ω ↦ ((S ω).map Complex.ofReal - z • 1)⁻¹
    let G_erase : α → Ω → Matrix ι ι ℂ := fun a ω ↦ ((S_erase a ω).map Complex.ofReal - z • 1)⁻¹
    ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂P‖ ^ 2 ∂P ≤
      ∑ a : α, ∫ ω, ‖(K * (G ω - G_erase a ω)).trace‖ ^ 2 ∂P := by
  intro G G_erase
  let F : (α → γ) → ℂ := fun w ↦ (K * ((A w).map Complex.ofReal - z • 1)⁻¹).trace
  let F_erase : α → (α → γ) → ℂ := fun a w ↦
    (K * ((A_erase a w).map Complex.ofReal - z • 1)⁻¹).trace
  have hZ_tup : AEMeasurable (fun ω a ↦ Z a ω) P := aemeasurable_pi_iff.2 hZ_meas
  have hF_meas : Measurable F :=
    (measurable_matrix_trace.comp (measurable_mul_inv_map_ofReal_sub_smul_one K z)).comp hA_meas
  have hFe_meas (a : α) : Measurable (F_erase a) :=
    (measurable_matrix_trace.comp (measurable_mul_inv_map_ofReal_sub_smul_one K z)).comp
      (hAe_meas a)
  have hF_lp : MemLp (fun ω ↦ F (fun a ↦ Z a ω)) 2 P :=
    memLp_trace_mul_inv_of_hermitian (hA_meas.comp_aemeasurable hZ_tup) (fun _ ↦ hA_herm _) K hz
  have hFe_lp (a : α) : MemLp (fun ω ↦ F_erase a (fun b ↦ Z b ω)) 2 P :=
    memLp_trace_mul_inv_of_hermitian ((hAe_meas a).comp_aemeasurable hZ_tup)
      (fun _ ↦ hAe_herm a _) K hz
  have hFe_upd (a : α) (w : α → γ) (v : γ) :
      F_erase a (Function.update w a v) = F_erase a w := by
    dsimp only [F_erase]; rw [hAe_ind a w v]
  have hG_eq (ω : Ω) : (K * G ω).trace = F (fun a ↦ Z a ω) := by
    dsimp only [G, F]; rw [hS_eq ω]
  have hGe_eq (a : α) (ω : Ω) : (K * G_erase a ω).trace = F_erase a (fun b ↦ Z b ω) := by
    dsimp only [G_erase, F_erase]; rw [hSe_eq a ω]
  simp_rw [hG_eq]
  refine (iIndepFun_integral_norm_sub_mean_sq_le_sum_leaveOneOut
    hZ_meas hZ_ind hF_meas hF_lp hFe_meas hFe_lp hFe_upd).trans_eq
    (Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_))
  dsimp only
  rw [← hG_eq ω, ← hGe_eq a ω, ← Matrix.trace_sub, ← Matrix.mul_sub]

/-- Square-integrability of the weighted resolvent trace `ω ↦ (K * G ω).trace` for
`weightedRankOneSum` at any `z : ℂ` with `z.im ≠ 0` on a finite measure space. -/
theorem memLp_trace_mul_inv_weightedRankOneSum
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P)
    {y : α → Ω → ι → ℝ} (hy : ∀ a, AEMeasurable (y a) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun ω ↦
      (K * ((weightedRankOneSum
        (fun a ↦ ξ a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹).trace) 2 P :=
  memLp_trace_mul_inv_of_hermitian
    (measurable_weightedRankOneSum_tuple.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun a ↦ (hξ a).prodMk (hy a)))
    (fun _ ↦ isHermitian_weightedRankOneSum _ _) K hz

/-- Leave-one-out Efron–Stein variance bound for the weighted resolvent trace of
`weightedRankOneSum` when `(ξ a)_a` and `(y a)_a` are mutually independent families that are
jointly independent of each other. -/
theorem integral_norm_trace_weightedRankOneSum_sub_mean_sq_le
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P) (hiξ : iIndepFun ξ P)
    {y : α → Ω → ι → ℝ} (hy : ∀ a, AEMeasurable (y a) P) (hiy : iIndepFun y P)
    (hξy : IndepFun (fun ω a ↦ ξ a ω) (fun ω a ↦ y a ω) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Ω → Matrix ι ι ℂ := fun ω ↦
      ((weightedRankOneSum
        (fun a ↦ ξ a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹
    let G_erase : α → Ω → Matrix ι ι ℂ := fun a ω ↦
      ((weightedRankOneSumErase
        (fun b ↦ ξ b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹
    ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂P‖ ^ 2 ∂P ≤
      ∑ a : α, ∫ ω, ‖(K * (G ω - G_erase a ω)).trace‖ ^ 2 ∂P :=
  integral_norm_trace_resolvent_sub_mean_sq_le
    (fun a ↦ (hξ a).prodMk (hy a)) (iIndepFun_pair_of_indepFun hξ hiξ hy hiy hξy).1
    (fun w ↦ weightedRankOneSum (fun b ↦ (w b).1) (fun b ↦ (w b).2))
    measurable_weightedRankOneSum_tuple (fun _ ↦ isHermitian_weightedRankOneSum _ _)
    (fun a w ↦ weightedRankOneSumErase (fun b ↦ (w b).1) (fun b ↦ (w b).2) a)
    measurable_weightedRankOneSumErase_tuple
    (fun a _ ↦ isHermitian_weightedRankOneSumErase _ _ a)
    (fun a _ _ ↦ by
      rw [weightedRankOneSumErase_def, weightedRankOneSumErase_def]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) K hz

/-- Moment bound for the variance of the weighted resolvent trace of `weightedRankOneSum`:
under second-moment bounds on `ξ a` and fourth-moment bounds on `WithLp.toLp 2 (y a ·)`,
`∫ ‖(K * G).trace - E[(K * G).trace]‖² ≤ (‖K‖² / z.im⁴) * ∑ a, E[ξ_a²] * E[‖y_a‖₂⁴]`. -/
theorem integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_moments
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hiξ : iIndepFun ξ P) (hξ2 : ∀ a, MemLp (ξ a) 2 P)
    {y : α → Ω → ι → ℝ} (hiy : iIndepFun y P)
    (hy4 : ∀ a, MemLp (fun ω ↦ WithLp.toLp 2 (y a ω)) 4 P)
    (hξy : IndepFun (fun ω a ↦ ξ a ω) (fun ω a ↦ y a ω) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Ω → Matrix ι ι ℂ := fun ω ↦
      ((weightedRankOneSum
        (fun a ↦ ξ a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹
    ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂P‖ ^ 2 ∂P ≤
      (‖K‖ ^ 2 / z.im ^ 4) *
        ∑ a : α, (∫ ω, ξ a ω ^ 2 ∂P) * (∫ ω, ‖WithLp.toLp 2 (y a ω)‖ ^ 4 ∂P) := by
  classical
  intro G
  have hξ_meas : ∀ a, AEMeasurable (ξ a) P := fun a ↦ (hξ2 a).aemeasurable
  have hy_meas : ∀ a, AEMeasurable (y a) P := fun a ↦ aemeasurable_of_memLp_toLp (hy4 a)
  have hpair_ind := (iIndepFun_pair_of_indepFun hξ_meas hiξ hy_meas hiy hξy).2
  have hZ_tup : AEMeasurable (fun ω b ↦ (ξ b ω, y b ω)) P :=
    aemeasurable_pi_iff.2 fun b ↦ (hξ_meas b).prodMk (hy_meas b)
  refine (integral_norm_trace_weightedRankOneSum_sub_mean_sq_le
    hξ_meas hiξ hy_meas hiy hξy K hz).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hlhs_int := integrable_norm_trace_mul_inv_sub_sq
    (measurable_weightedRankOneSum_tuple.comp_aemeasurable hZ_tup)
    (fun _ ↦ isHermitian_weightedRankOneSum _ _)
    ((measurable_weightedRankOneSumErase_tuple a).comp_aemeasurable hZ_tup)
    (fun _ ↦ isHermitian_weightedRankOneSumErase _ _ a) K hz
  have hξ_int : Integrable (fun ω ↦ ξ a ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hξ2 a).aestronglyMeasurable).mp (hξ2 a)
  have hy_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (y a ω)‖ ^ 4) P := by
    have hy4' : MemLp (fun ω ↦ WithLp.toLp 2 (y a ω)) ((4 : ℕ) : ℝ≥0∞) P := by simpa using hy4 a
    exact hy4'.integrable_norm_pow'
  have hm_norm4 : Measurable (fun u : ι → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 4) := by
    rw [show (fun u : ι → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 4) = fun u ↦ (∑ i : ι, u i ^ 2) ^ 2 from
      funext fun u ↦ by rw [← norm_toLp_two_sq]; ring]
    exact (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).pow_const 2
  have hind_sq : IndepFun (fun ω ↦ ξ a ω ^ 2) (fun ω ↦ ‖WithLp.toLp 2 (y a ω)‖ ^ 4) P :=
    (hpair_ind a).comp (measurable_id.pow_const 2) hm_norm4
  have hpt (ω : Ω) :
      ‖(K * (G ω - ((weightedRankOneSumErase
          (fun b ↦ ξ b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)).trace‖ ^ 2 ≤
        (‖K‖ ^ 2 / z.im ^ 4) * (ξ a ω ^ 2 * ‖WithLp.toLp 2 (y a ω)‖ ^ 4) := by
    have hpert : ‖(K * (G ω - ((weightedRankOneSumErase
        (fun b ↦ ξ b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
        |ξ a ω| * ‖K‖ * ‖WithLp.toLp 2 (y a ω)‖ ^ 2 / z.im ^ 2 := by
      dsimp only [G]
      rw [weightedRankOneSum_eq_erase_add (fun b ↦ ξ b ω) (fun b ↦ y b ω) a]
      exact IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
        (isHermitian_weightedRankOneSumErase _ _ a) K (ξ a ω) (y a ω) hz
    refine (pow_le_pow_left₀ (norm_nonneg _) hpert 2).trans_eq ?_
    rw [show (|ξ a ω| * ‖K‖ * ‖WithLp.toLp 2 (y a ω)‖ ^ 2 / z.im ^ 2) ^ 2 =
      (‖K‖ ^ 2 / z.im ^ 4) * (|ξ a ω| ^ 2 * ‖WithLp.toLp 2 (y a ω)‖ ^ 4) by ring, sq_abs]
  exact (integral_mono hlhs_int ((hind_sq.integrable_mul hξ_int hy_int).const_mul _) hpt).trans_eq
    (by rw [integral_const_mul, hind_sq.integral_mul_eq_mul_integral
      hξ_int.aestronglyMeasurable hy_int.aestronglyMeasurable])

/-- Square-integrability of the weighted resolvent trace `ω ↦ (K * G ω).trace` for
`symmetricRankTwoSum` at any `z : ℂ` with `z.im ≠ 0` on a finite measure space. -/
theorem memLp_trace_mul_inv_symmetricRankTwoSum
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P)
    {x y : α → Ω → ι → ℝ} (hx : ∀ a, AEMeasurable (x a) P) (hy : ∀ a, AEMeasurable (y a) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun ω ↦
      (K * ((symmetricRankTwoSum
        (fun a ↦ ξ a ω) (fun a ↦ x a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹).trace)
      2 P :=
  memLp_trace_mul_inv_of_hermitian
    (measurable_symmetricRankTwoSum_tuple.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun a ↦ (hξ a).prodMk ((hx a).prodMk (hy a))))
    (fun _ ↦ isHermitian_symmetricRankTwoSum _ _ _) K hz

/-- Leave-one-out Efron–Stein variance bound for the weighted resolvent trace of
`symmetricRankTwoSum` when `(ξ a)_a` and `(x a, y a)_a` are mutually independent families
that are jointly independent of each other. -/
theorem integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hξ : ∀ a, AEMeasurable (ξ a) P) (hiξ : iIndepFun ξ P)
    {x y : α → Ω → ι → ℝ} (hx_meas : ∀ a, AEMeasurable (x a) P)
    (hy_meas : ∀ a, AEMeasurable (y a) P)
    (hixy : iIndepFun (fun a ω ↦ (x a ω, y a ω)) P)
    (hξxy : IndepFun (fun ω a ↦ ξ a ω) (fun ω a ↦ (x a ω, y a ω)) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Ω → Matrix ι ι ℂ := fun ω ↦
      ((symmetricRankTwoSum
        (fun a ↦ ξ a ω) (fun a ↦ x a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹
    let G_erase : α → Ω → Matrix ι ι ℂ := fun a ω ↦
      ((symmetricRankTwoSumErase
        (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹
    ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂P‖ ^ 2 ∂P ≤
      ∑ a : α, ∫ ω, ‖(K * (G ω - G_erase a ω)).trace‖ ^ 2 ∂P :=
  integral_norm_trace_resolvent_sub_mean_sq_le
    (fun a ↦ (hξ a).prodMk ((hx_meas a).prodMk (hy_meas a)))
    (iIndepFun_pair_of_indepFun hξ hiξ (fun a ↦ (hx_meas a).prodMk (hy_meas a)) hixy hξxy).1
    (fun w ↦ symmetricRankTwoSum
      (fun b ↦ (w b).1) (fun b ↦ (w b).2.1) (fun b ↦ (w b).2.2))
    measurable_symmetricRankTwoSum_tuple (fun _ ↦ isHermitian_symmetricRankTwoSum _ _ _)
    (fun a w ↦ symmetricRankTwoSumErase
      (fun b ↦ (w b).1) (fun b ↦ (w b).2.1) (fun b ↦ (w b).2.2) a)
    measurable_symmetricRankTwoSumErase_tuple
    (fun a _ ↦ isHermitian_symmetricRankTwoSumErase _ _ _ a)
    (fun a _ _ ↦ by
      rw [symmetricRankTwoSumErase_def, symmetricRankTwoSumErase_def]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) K hz

/-- Variance bound for the weighted resolvent trace of `symmetricRankTwoSum` under
almost-sure Euclidean norm bounds `‖x a ω‖₂² ≤ C₀` and `‖y a ω‖₂² ≤ C₀`:
`∫ ‖(K * G).trace - E[(K * G).trace]‖² ≤ (4 * C₀² * ‖K‖² / z.im⁴) * ∑ a, E[ξ_a²]`. -/
theorem integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le_bdd
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : α → Ω → ℝ} (hiξ : iIndepFun ξ P) (hξ2 : ∀ a, MemLp (ξ a) 2 P)
    {x y : α → Ω → ι → ℝ} (hx_meas : ∀ a, AEMeasurable (x a) P)
    (hy_meas : ∀ a, AEMeasurable (y a) P)
    (hixy : iIndepFun (fun a ω ↦ (x a ω, y a ω)) P)
    (hξxy : IndepFun (fun ω a ↦ ξ a ω) (fun ω a ↦ (x a ω, y a ω)) P)
    (K : Matrix ι ι ℂ) {z : ℂ} (hz : z.im ≠ 0) {C₀ : ℝ}
    (hbdd : ∀ a, ∀ᵐ ω ∂P,
      ‖WithLp.toLp 2 (x a ω)‖ ^ 2 ≤ C₀ ∧ ‖WithLp.toLp 2 (y a ω)‖ ^ 2 ≤ C₀) :
    let G : Ω → Matrix ι ι ℂ := fun ω ↦
      ((symmetricRankTwoSum
        (fun a ↦ ξ a ω) (fun a ↦ x a ω) (fun a ↦ y a ω)).map Complex.ofReal - z • 1)⁻¹
    ∫ ω, ‖(K * G ω).trace - ∫ ω', (K * G ω').trace ∂P‖ ^ 2 ∂P ≤
      (4 * C₀ ^ 2 * ‖K‖ ^ 2 / z.im ^ 4) * ∑ a : α, ∫ ω, ξ a ω ^ 2 ∂P := by
  classical
  intro G
  have hξ_meas : ∀ a, AEMeasurable (ξ a) P := fun a ↦ (hξ2 a).aemeasurable
  have hZ_tup : AEMeasurable (fun ω b ↦ (ξ b ω, (x b ω, y b ω))) P :=
    aemeasurable_pi_iff.2 fun b ↦ (hξ_meas b).prodMk ((hx_meas b).prodMk (hy_meas b))
  refine (integral_norm_trace_symmetricRankTwoSum_sub_mean_sq_le
    hξ_meas hiξ hx_meas hy_meas hixy hξxy K hz).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hlhs_int := integrable_norm_trace_mul_inv_sub_sq
    (measurable_symmetricRankTwoSum_tuple.comp_aemeasurable hZ_tup)
    (fun _ ↦ isHermitian_symmetricRankTwoSum _ _ _)
    ((measurable_symmetricRankTwoSumErase_tuple a).comp_aemeasurable hZ_tup)
    (fun _ ↦ isHermitian_symmetricRankTwoSumErase _ _ _ a) K hz
  have hξ_int : Integrable (fun ω ↦ ξ a ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hξ2 a).aestronglyMeasurable).mp (hξ2 a)
  have hae : ∀ᵐ ω ∂P,
      ‖(K * (G ω - ((symmetricRankTwoSumErase
          (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)).trace‖
        ^ 2 ≤ (4 * C₀ ^ 2 * ‖K‖ ^ 2 / z.im ^ 4) * ξ a ω ^ 2 := by
    filter_upwards [hbdd a] with ω ⟨hxω, hyω⟩
    have hxy_prod : ‖WithLp.toLp 2 (x a ω)‖ * ‖WithLp.toLp 2 (y a ω)‖ ≤ C₀ := by
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (x a ω)‖ - ‖WithLp.toLp 2 (y a ω)‖)]
    have hpert : ‖(K * (G ω - ((symmetricRankTwoSumErase
        (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
        2 * |ξ a ω| * ‖K‖ * C₀ / z.im ^ 2 := by
      have h1 : ‖(K * (G ω - ((symmetricRankTwoSumErase
          (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a).map
            Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
          2 * |ξ a ω| * ‖K‖ * ‖WithLp.toLp 2 (x a ω)‖ * ‖WithLp.toLp 2 (y a ω)‖ / z.im ^ 2 := by
        dsimp only [G]
        rw [symmetricRankTwoSum_eq_erase_add
          (fun b ↦ ξ b ω) (fun b ↦ x b ω) (fun b ↦ y b ω) a]
        exact IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le
          (isHermitian_symmetricRankTwoSumErase _ _ _ a)
          K (ξ a ω) (x a ω) (y a ω) hz
      refine h1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg z.im))
      rw [mul_assoc (2 * |ξ a ω| * ‖K‖)]
      exact mul_le_mul_of_nonneg_left hxy_prod (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) hpert 2).trans_eq ?_
    rw [show (2 * |ξ a ω| * ‖K‖ * C₀ / z.im ^ 2) ^ 2 =
      (4 * C₀ ^ 2 * ‖K‖ ^ 2 / z.im ^ 4) * |ξ a ω| ^ 2 by ring, sq_abs]
  exact (integral_mono_ae hlhs_int (hξ_int.const_mul _) hae).trans_eq (integral_const_mul _ _)

end TraceVarianceBounds

/-! ### 5. Conditional bilinear expectation and variance decomposition -/

section ConditionalBilinear

private lemma memLp_two_dotProduct_mulVec_real {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {u v : Ω → ι → ℝ}
    (hu : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 4 P)
    (hv : MemLp (fun ω ↦ WithLp.toLp 2 (v ω)) 4 P) (D : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hterm (i j : ι) : MemLp (fun ω ↦ u ω i * (D i j * v ω j)) 2 P := by
    have hui := hu.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
    have hvj := hv.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
    simpa [mul_left_comm] using (hui.fun_mul hvj).const_mul (D i j)
  rw [show (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) =
      ∑ i : ι, ∑ j : ι, fun ω ↦ u ω i * (D i j * v ω j) from
    funext fun ω ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]]
  exact memLp_finsetSum' _ fun i _ ↦ memLp_finsetSum' _ fun j _ ↦ hterm i j

private lemma opNorm_map_linear_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ z : ℂ, |f z| ≤ ‖z‖) :
    ‖M.map f‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have hxC : ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ = ‖x‖ := by simp
  have hle : ‖WithLp.toLp 2 (M.map f *ᵥ x.ofLp)‖ ≤
      ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toLp_two_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hval : (M.map f *ᵥ x.ofLp) i = f ((M *ᵥ vecOfReal x.ofLp) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vecOfReal_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show M i j * (x.ofLp j : ℂ) = x.ofLp j • M i j by rw [Complex.real_smul, mul_comm],
        f.map_smul, smul_eq_mul, mul_comm]
    rw [hval, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hf _)
  calc
    ‖(M.map f).toEuclideanLin x‖ = ‖WithLp.toLp 2 (M.map f *ᵥ x.ofLp)‖ := rfl
    _ ≤ ‖WithLp.toLp 2 (M *ᵥ vecOfReal x.ofLp)‖ := hle
    _ ≤ ‖M‖ * ‖WithLp.toLp 2 (vecOfReal x.ofLp)‖ := M.l2_opNorm_mulVec _
    _ = ‖M‖ * ‖x‖ := by rw [hxC]

private lemma variance_re_im_dotProduct_mulVec_vecOfReal_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {u v : Ω → ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ D : Matrix ι ι ℝ, ‖D‖ = 1 → variance (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) P ≤ ε)
    (M : Matrix ι ι ℂ) :
    Var[fun ω ↦ (vecOfReal (u ω) ⬝ᵥ (M *ᵥ vecOfReal (v ω))).re; P] ≤ ε * ‖M‖ ^ 2 ∧
      Var[fun ω ↦ (vecOfReal (u ω) ⬝ᵥ (M *ᵥ vecOfReal (v ω))).im; P] ≤
        ε * ‖M‖ ^ 2 := by
  have hscale (D : Matrix ι ι ℝ) : variance (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) P ≤ ε * ‖D‖ ^ 2 := by
    by_cases hD : ‖D‖ = 0
    · rw [norm_eq_zero.mp hD, show (fun ω ↦ u ω ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ v ω)) = 0 from
        funext fun _ ↦ by simp, variance_zero]
      positivity
    · have hpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD)
      have hunit : ‖‖D‖⁻¹ • D‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hD]
      have hfun : (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) =
          fun ω ↦ ‖D‖ * (u ω ⬝ᵥ ((‖D‖⁻¹ • D) *ᵥ v ω)) := funext fun ω ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hD, one_mul]
      rw [hfun, variance_const_mul]
      exact (mul_le_mul_of_nonneg_left (hvar _ hunit) (sq_nonneg ‖D‖)).trans_eq (mul_comm _ _)
  have hre_op := opNorm_map_linear_le M Complex.reLm Complex.abs_re_le_norm
  have him_op := opNorm_map_linear_le M Complex.imLm Complex.abs_im_le_norm
  have hre_eq : (fun ω ↦ (vecOfReal (u ω) ⬝ᵥ (M *ᵥ vecOfReal (v ω))).re) =
      fun ω ↦ u ω ⬝ᵥ (M.map Complex.reLm *ᵥ v ω) := by
    ext ω; simp [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  have him_eq : (fun ω ↦ (vecOfReal (u ω) ⬝ᵥ (M *ᵥ vecOfReal (v ω))).im) =
      fun ω ↦ u ω ⬝ᵥ (M.map Complex.imLm *ᵥ v ω) := by
    ext ω; simp [dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum]
  rw [hre_eq, him_eq]
  exact ⟨(hscale _).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg M)).mpr hre_op) hε),
    (hscale _).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg M)).mpr him_op) hε)⟩

/-- Expectation of a complex bilinear form `vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω))` against
an almost-surely bounded random complex matrix `M₀` independent of `(u, v)` equals
`∫ ω, (M₀ ω * (crossMomentMatrix P v u).map Complex.ofReal).trace ∂P`. -/
theorem indepFun_integral_dotProduct_mulVec_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ : Ω → Matrix ι ι ℂ} (hM₀_meas : AEMeasurable M₀ P) {B : ℝ} (hM₀_bdd : ∀ᵐ ω ∂P, ‖M₀ ω‖ ≤ B)
    {u v : Ω → ι → ℝ} (hu : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 4 P)
    (hv : MemLp (fun ω ↦ WithLp.toLp 2 (v ω)) 4 P)
    (hind : IndepFun M₀ (fun ω ↦ (u ω, v ω)) P) :
    ∫ ω, vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω)) ∂P =
      ∫ ω, (M₀ ω * (crossMomentMatrix P v u).map Complex.ofReal).trace ∂P := by
  have hu2 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := hu.mono_exponent (by norm_num)
  have hv2 : MemLp (fun ω ↦ WithLp.toLp 2 (v ω)) 2 P := hv.mono_exponent (by norm_num)
  have hM_entry_int (i j : ι) : Integrable (fun ω ↦ M₀ ω i j) P :=
    Integrable.of_bound
      ((Matrix.measurable_apply.comp_aemeasurable hM₀_meas).aestronglyMeasurable) B
      (hM₀_bdd.mono fun ω hω ↦ (Matrix.norm_apply_le_l2_opNorm (M₀ ω) i j).trans hω)
  have huv_entry_int (i j : ι) : Integrable (fun ω ↦ ((u ω i * v ω j : ℝ) : ℂ)) P :=
    ((hu2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)).integrable_mul
      (hv2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j))).ofReal
  have hind_ij (i j : ι) :
      IndepFun (fun ω ↦ M₀ ω i j) (fun ω ↦ ((u ω i * v ω j : ℝ) : ℂ)) P := by
    let φ : (ι → ℝ) × (ι → ℝ) → ℂ := fun pq ↦ ((pq.1 i * pq.2 j : ℝ) : ℂ)
    have hφ : Measurable φ := by fun_prop
    exact hind.comp (Matrix.measurable_apply (i := i) (j := j)) hφ
  have hprod_int (i j : ι) :
      Integrable (fun ω ↦ M₀ ω i j * ((u ω i * v ω j : ℝ) : ℂ)) P :=
    (hind_ij i j).integrable_mul (hM_entry_int i j) (huv_entry_int i j)
  have hlhs_pt (ω : Ω) :
      vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω)) =
        ∑ i : ι, ∑ j : ι, M₀ ω i j * ((u ω i * v ω j : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hrhs_pt (ω : Ω) :
      (M₀ ω * (crossMomentMatrix P v u).map Complex.ofReal).trace =
        ∑ i : ι, ∑ j : ι, M₀ ω i j * ((crossMomentMatrix P v u j i : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply]
  simp_rw [hlhs_pt, hrhs_pt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hM_entry_int i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hprod_int i j,
    integral_finsetSum _ fun j _ ↦ (hM_entry_int i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
    (hM_entry_int i j).aestronglyMeasurable (huv_entry_int i j).aestronglyMeasurable,
    integral_mul_const, integral_complex_ofReal, crossMomentMatrix_apply]
  congr 2
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

private lemma exists_measurable_ae_eq_norm_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {M₀ : Ω → Matrix ι ι ℂ} (hM₀_meas : AEMeasurable M₀ P)
    {B : ℝ} (hB : 0 ≤ B) (hM₀_bdd : ∀ᵐ ω ∂P, ‖M₀ ω‖ ≤ B) :
    ∃ M₂ : Ω → Matrix ι ι ℂ, Measurable M₂ ∧ (M₂ =ᵐ[P] M₀) ∧ ∀ ω, ‖M₂ ω‖ ≤ B := by
  classical
  let M₁ : Ω → Matrix ι ι ℂ := hM₀_meas.mk M₀
  have hM₁_bdd : ∀ᵐ ω ∂P, ‖M₁ ω‖ ≤ B :=
    (hM₀_bdd.and hM₀_meas.ae_eq_mk).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only [M₁]; rw [← h2]; exact h1
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hM₁_bdd)
  refine ⟨fun ω ↦ if ω ∈ N then 0 else M₁ ω,
    Measurable.ite hN_meas measurable_const hM₀_meas.measurable_mk, ?_, fun ω ↦ ?_⟩
  · have hnotN : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hN_null)
    exact (hnotN.and hM₀_meas.ae_eq_mk.symm).mono fun ω ⟨h1, h2⟩ ↦ by
      dsimp only [M₁]; rw [ite_eq_right h1, h2]
  · dsimp only
    by_cases hω : ω ∈ N
    · rw [ite_eq_left hω]; simpa using hB
    · rw [ite_eq_right hω]; exact not_not.mp fun hc ↦ hω (hN_sub hc)

private lemma variance_comp_indep_le {Ω α₁ α₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁]
    [MeasurableSpace α₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {M_sub : Ω → α₁} (hM_meas : Measurable M_sub) {Z₂ : Ω → α₂} (hZ_meas : AEMeasurable Z₂ P)
    (hind : IndepFun M_sub Z₂ P) {Φ : α₁ × α₂ → ℂ} (hΦ_meas : Measurable Φ)
    (hQ_lp2 : MemLp (fun ω ↦ Φ (M_sub ω, Z₂ ω)) 2 P)
    (hslice_lp : ∀ m : α₁, MemLp (fun ω ↦ Φ (m, Z₂ ω)) 2 P)
    {Ψ : α₁ → ℂ} (hΨ_meas : Measurable Ψ) (hΨ_lp2 : MemLp Ψ 2 (P.map M_sub))
    (hslice_mean : ∀ m : α₁, ∫ ω, Φ (m, Z₂ ω) ∂P = Ψ m)
    (L : ℂ →L[ℝ] ℝ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hL_var : ∀ m : α₁, Var[fun ω ↦ L (Φ (m, Z₂ ω)); P] ≤ K₀) :
    Var[fun ω ↦ L (Φ (M_sub ω, Z₂ ω)); P] ≤ K₀ + Var[fun ω ↦ L (Ψ (M_sub ω)); P] := by
  let μ₁ : Measure α₁ := P.map M_sub
  let μ₂ : Measure α₂ := P.map Z₂
  have hmap_prod : P.map (fun ω ↦ (M_sub ω, Z₂ ω)) = μ₁.prod μ₂ :=
    hind.map_prod_eq_prod_map_map hM_meas.aemeasurable hZ_meas
  have hΦ_lp2 : MemLp Φ 2 (μ₁.prod μ₂) := by
    rw [← hmap_prod]
    exact (memLp_map_measure_iff hΦ_meas.aestronglyMeasurable
      (hM_meas.aemeasurable.prodMk hZ_meas)).2 hQ_lp2
  let F : α₁ × α₂ → ℝ := fun p ↦ L (Φ p)
  have hF_meas : Measurable F := L.continuous.measurable.comp hΦ_meas
  have hF_lp : MemLp F 2 (μ₁.prod μ₂) := L.comp_memLp' hΦ_lp2
  have hev := TauCeti.Probability.evariance_prod_eq hF_lp
  have hmean_eq (m : α₁) : ∫ w, F (m, w) ∂μ₂ = L (Ψ m) := by
    have hw_meas : Measurable (fun w ↦ Φ (m, w)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    have hw_int : Integrable (fun w ↦ Φ (m, w)) μ₂ :=
      (integrable_map_measure hw_meas.aestronglyMeasurable hZ_meas).2
        ((hslice_lp m).integrable one_le_two)
    dsimp only [F]
    rw [L.integral_comp_comm hw_int, integral_map hZ_meas hw_meas.aestronglyMeasurable,
      hslice_mean m]
  have hsl_ev (m : α₁) : evariance (fun w ↦ F (m, w)) μ₂ ≤ ENNReal.ofReal K₀ := by
    have hw_meas : Measurable (fun w ↦ F (m, w)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hw_lp : MemLp (fun w ↦ F (m, w)) 2 μ₂ :=
      (memLp_map_measure_iff hw_meas.aestronglyMeasurable hZ_meas).2
        (L.comp_memLp' (hslice_lp m))
    rw [← ofReal_variance hw_lp, variance_map hw_meas.aemeasurable hZ_meas]
    exact ENNReal.ofReal_le_ofReal (hL_var m)
  have hlint : ∫⁻ m, evariance (fun w ↦ F (m, w)) μ₂ ∂μ₁ ≤ ENNReal.ofReal K₀ :=
    (lintegral_mono hsl_ev).trans_eq (by simp [μ₁])
  have hev_lhs : evariance F (μ₁.prod μ₂) =
      ENNReal.ofReal (Var[fun ω ↦ L (Φ (M_sub ω, Z₂ ω)); P]) := by
    rw [← ofReal_variance hF_lp, ← hmap_prod,
      variance_map hF_meas.aemeasurable (hM_meas.aemeasurable.prodMk hZ_meas)]
    rfl
  have hev_rhs : evariance (fun m ↦ ∫ w, F (m, w) ∂μ₂) μ₁ =
      ENNReal.ofReal (Var[fun ω ↦ L (Ψ (M_sub ω)); P]) := by
    simp_rw [hmean_eq]
    have hLΨ : MemLp (fun m ↦ L (Ψ m)) 2 μ₁ := L.comp_memLp' hΨ_lp2
    have hvm : Var[fun m ↦ L (Ψ m); μ₁] = Var[fun ω ↦ L (Ψ (M_sub ω)); P] :=
      variance_map (L.continuous.measurable.comp hΨ_meas).aemeasurable hM_meas.aemeasurable
    rw [← ofReal_variance hLΨ, hvm]
  rw [hev_lhs, hev_rhs] at hev
  have hLQ_lp : MemLp (fun ω ↦ L (Φ (M_sub ω, Z₂ ω))) 2 P := L.comp_memLp' hQ_lp2
  have hle : ENNReal.ofReal (Var[fun ω ↦ L (Φ (M_sub ω, Z₂ ω)); P]) ≤
      ENNReal.ofReal (K₀ + Var[fun ω ↦ L (Ψ (M_sub ω)); P]) := by
    rw [hev, ENNReal.ofReal_add hK₀ (variance_nonneg _ _)]
    gcongr
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hK₀ (variance_nonneg _ _))
    (by rwa [ofReal_variance hLQ_lp] at hle)

/-- Conditional variance decomposition for a complex bilinear form
`vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω))` against an almost-surely bounded random complex
matrix `M₀` (`‖M₀ ω‖ ≤ B` a.e.) independent of `(u, v)`: if every deterministic unit-norm real
matrix `D` satisfies `Var[u ⬝ᵥ (D *ᵥ v)] ≤ ε`, then the mean squared fluctuation of the bilinear
form is bounded by `2 * ε * B ^ 2` plus the mean squared fluctuation of
`(M₀ ω * (crossMomentMatrix P v u).map Complex.ofReal).trace`. -/
theorem indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M₀ : Ω → Matrix ι ι ℂ} (hM₀_meas : AEMeasurable M₀ P) {B : ℝ} (hM₀_bdd : ∀ᵐ ω ∂P, ‖M₀ ω‖ ≤ B)
    {u v : Ω → ι → ℝ} (hu : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 4 P)
    (hv : MemLp (fun ω ↦ WithLp.toLp 2 (v ω)) 4 P)
    (hind : IndepFun M₀ (fun ω ↦ (u ω, v ω)) P) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : ∀ D : Matrix ι ι ℝ, ‖D‖ = 1 → variance (fun ω ↦ u ω ⬝ᵥ (D *ᵥ v ω)) P ≤ ε) :
    ∫ ω, ‖vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω)) -
        ∫ ω', vecOfReal (u ω') ⬝ᵥ (M₀ ω' *ᵥ vecOfReal (v ω')) ∂P‖ ^ 2 ∂P ≤
      2 * ε * B ^ 2 +
        ∫ ω, ‖(M₀ ω * (crossMomentMatrix P v u).map Complex.ofReal).trace -
          ∫ ω', (M₀ ω' * (crossMomentMatrix P v u).map Complex.ofReal).trace ∂P‖ ^ 2 ∂P := by
  have hB : 0 ≤ B := let ⟨_, hω⟩ := hM₀_bdd.exists; (norm_nonneg _).trans hω
  have hu2 : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P := hu.mono_exponent (by norm_num)
  have hv2 : MemLp (fun ω ↦ WithLp.toLp 2 (v ω)) 2 P := hv.mono_exponent (by norm_num)
  obtain ⟨M₂, hM₂_meas, hM₂_ae, hM₂_le⟩ := exists_measurable_ae_eq_norm_le hM₀_meas hB hM₀_bdd
  let M_sub : Ω → {M : Matrix ι ι ℂ // ‖M‖ ≤ B} := fun ω ↦ ⟨M₂ ω, hM₂_le ω⟩
  have hMsub_meas : Measurable M_sub := hM₂_meas.subtype_mk
  let Z₂ : Ω → (ι → ℝ) × (ι → ℝ) := fun ω ↦ (u ω, v ω)
  have hZ₂_meas : AEMeasurable Z₂ P :=
    (aemeasurable_of_memLp_toLp hu).prodMk (aemeasurable_of_memLp_toLp hv)
  have hind_sub : IndepFun M_sub Z₂ P := by
    have hind₂ : IndepFun M₂ Z₂ P := hind.congr hM₂_ae.symm EventuallyEq.rfl
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    rintro s t ⟨S, hS, rfl⟩ ht
    exact hind₂.measure_inter_preimage_eq_mul S t hS ht
  let Φ : {M : Matrix ι ι ℂ // ‖M‖ ≤ B} × ((ι → ℝ) × (ι → ℝ)) → ℂ :=
    fun p ↦ vecOfReal p.2.1 ⬝ᵥ (p.1.1 *ᵥ vecOfReal p.2.2)
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun p ↦ ∑ i : ι, ∑ j : ι, p.1.1 i j * ((p.2.1 i : ℂ) * (p.2.2 j : ℂ)) from
      funext fun p ↦ by
        simp only [Φ, dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp
        (measurable_subtype_coe.comp measurable_fst)).mul
      ((Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
  let Qℂ : Matrix ι ι ℂ := (crossMomentMatrix P v u).map Complex.ofReal
  let Ψ : {M : Matrix ι ι ℂ // ‖M‖ ≤ B} → ℂ := fun m ↦ (m.1 * Qℂ).trace
  have hΨ_meas : Measurable Ψ := by
    rw [show Ψ = fun m ↦ ∑ i : ι, ∑ j : ι, m.1 i j * Qℂ j i from
      funext fun m ↦ by simp [Ψ, Matrix.trace, Matrix.mul_apply]]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_subtype_coe).mul
        measurable_const
  have hQ_lp2 : MemLp (fun ω ↦ Φ (M_sub ω, Z₂ ω)) 2 P := by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    refine ((hu.norm.fun_mul hv.norm).const_mul B).mono'
      (hΦ_meas.comp_aemeasurable (hMsub_meas.aemeasurable.prodMk hZ₂_meas)).aestronglyMeasurable
      (.of_forall fun ω ↦ (norm_dotProduct_mulVec_vecOfReal_le (M₂ ω) (u ω) (v ω)).trans <|
        by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hM₂_le ω) (by positivity))
  have hΨ_lp2 : MemLp Ψ 2 (P.map M_sub) :=
    MemLp.of_bound hΨ_meas.aestronglyMeasurable ((Fintype.card ι : ℝ) * (B * ‖Qℂ‖))
      (.of_forall fun m ↦ (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left
          ((norm_mul_le m.1 Qℂ).trans (mul_le_mul_of_nonneg_right m.2 (norm_nonneg Qℂ)))
          (Nat.cast_nonneg _)))
  have hslice_lp (m : {M : Matrix ι ι ℂ // ‖M‖ ≤ B}) : MemLp (fun ω ↦ Φ (m, Z₂ ω)) 2 P := by
    have hre := memLp_two_dotProduct_mulVec_real hu hv (m.1.map Complex.re)
    have him := memLp_two_dotProduct_mulVec_real hu hv (m.1.map Complex.im)
    rw [show (fun ω ↦ Φ (m, Z₂ ω)) = fun ω ↦
        ((u ω ⬝ᵥ (m.1.map Complex.re *ᵥ v ω) : ℝ) : ℂ) +
          Complex.I * ((u ω ⬝ᵥ (m.1.map Complex.im *ᵥ v ω) : ℝ) : ℂ) from
      funext fun _ ↦ Complex.ext
        (by simp [Φ, Z₂, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum])
        (by simp [Φ, Z₂, dotProduct, Matrix.mulVec, Complex.im_sum, Finset.mul_sum])]
    exact (Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)
  have hslice_mean (m : {M : Matrix ι ι ℂ // ‖M‖ ≤ B}) : ∫ ω, Φ (m, Z₂ ω) ∂P = Ψ m :=
    integral_dotProduct_mulVec_vecOfReal_eq_trace hu2 hv2 m.1
  have hre_part := variance_comp_indep_le hMsub_meas hZ₂_meas hind_sub hΦ_meas hQ_lp2 hslice_lp
    hΨ_meas hΨ_lp2 hslice_mean Complex.reCLM (by positivity) fun m ↦
      (variance_re_im_dotProduct_mulVec_vecOfReal_le hε hvar m.1).1.trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hB).mpr m.2) hε)
  have him_part := variance_comp_indep_le hMsub_meas hZ₂_meas hind_sub hΦ_meas hQ_lp2 hslice_lp
    hΨ_meas hΨ_lp2 hslice_mean Complex.imCLM (by positivity) fun m ↦
      (variance_re_im_dotProduct_mulVec_vecOfReal_le hε hvar m.1).2.trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hB).mpr m.2) hε)
  have hQ_ae : (fun ω ↦ vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω))) =ᵐ[P]
      fun ω ↦ Φ (M_sub ω, Z₂ ω) := hM₂_ae.symm.mono fun _ hω ↦ by simp [Φ, M_sub, Z₂, hω]
  have hT_ae : (fun ω ↦ (M₀ ω * Qℂ).trace) =ᵐ[P] fun ω ↦ Ψ (M_sub ω) :=
    hM₂_ae.symm.mono fun _ hω ↦ by simp [Ψ, M_sub, hω]
  have hT_lp2 : MemLp (fun ω ↦ Ψ (M_sub ω)) 2 P :=
    (memLp_map_measure_iff hΨ_meas.aestronglyMeasurable hMsub_meas.aemeasurable).1 hΨ_lp2
  have hlhs_eq :
      ∫ ω, ‖vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω)) -
          ∫ ω', vecOfReal (u ω') ⬝ᵥ (M₀ ω' *ᵥ vecOfReal (v ω')) ∂P‖ ^ 2 ∂P =
        Var[fun ω ↦ Complex.reCLM (Φ (M_sub ω, Z₂ ω)); P] +
          Var[fun ω ↦ Complex.imCLM (Φ (M_sub ω, Z₂ ω)); P] := by
    have hmean_Q := integral_congr_ae hQ_ae
    have hsq_Q : (fun ω ↦ ‖vecOfReal (u ω) ⬝ᵥ (M₀ ω *ᵥ vecOfReal (v ω)) -
          ∫ ω', Φ (M_sub ω', Z₂ ω') ∂P‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖Φ (M_sub ω, Z₂ ω) - ∫ ω', Φ (M_sub ω', Z₂ ω') ∂P‖ ^ 2 :=
      hQ_ae.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [hmean_Q, integral_congr_ae hsq_Q, integral_norm_sub_mean_sq_eq_var_re_add_var_im hQ_lp2]
    rfl
  have hrhs_eq :
      ∫ ω, ‖(M₀ ω * Qℂ).trace - ∫ ω', (M₀ ω' * Qℂ).trace ∂P‖ ^ 2 ∂P =
        Var[fun ω ↦ Complex.reCLM (Ψ (M_sub ω)); P] +
          Var[fun ω ↦ Complex.imCLM (Ψ (M_sub ω)); P] := by
    have hmean_T := integral_congr_ae hT_ae
    have hsq_T : (fun ω ↦ ‖(M₀ ω * Qℂ).trace - ∫ ω', Ψ (M_sub ω') ∂P‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖Ψ (M_sub ω) - ∫ ω', Ψ (M_sub ω') ∂P‖ ^ 2 :=
      hT_ae.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [hmean_T, integral_congr_ae hsq_T, integral_norm_sub_mean_sq_eq_var_re_add_var_im hT_lp2]
    rfl
  rw [hlhs_eq, hrhs_eq]
  linarith

end ConditionalBilinear


end Papers.arxiv_2103_03204
