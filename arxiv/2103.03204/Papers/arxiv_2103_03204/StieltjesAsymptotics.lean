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

public import Papers.arxiv_2103_03204.ResolventConcentration
public import Papers.arxiv_2103_03204.SpectralConvergence

import Mathlib.Probability.Independence.Integration

/-!
# Leave-One-Out Conditional Expectations and Tilted Signed-Measure Integrals

This module provides shared probabilistic Fubini and algebraic perturbation helpers used across
the main spectral limit theorems in `arXiv:2103.03204v1`:

1. `indepFun_fst_snd_erase`: independence of `X a` from the joint pair `(Y a, (X b, Y b)_{b ≠ a})`.
2. `div_one_add_sub_div_one_add`: algebraic resolvent-quotient difference identity.
3. `complexIntegral_tiltedWeightSignedMeasure_eq_integral`: Fubini evaluation of
   `ratio * E[ξ₀ * Φ(ξ₀, W)]` against `tiltedWeightSignedMeasure ratio P ξ₀`.
4. `tendsto_complexIntegral_tiltedWeightSignedMeasure`: weak convergence of complex bounded
   continuous test integrals against `tiltedWeightSignedMeasure`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `\eqref{fn1}`, `\eqref{fn2}`,
  `\eqref{fn3}`, `\eqref{fn_1}`, `\eqref{fn4}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2103_03204

/-- For mutually independent families `(X a)_a` and `(Y a)_a` that are jointly independent of each
other, each coordinate `X a` is independent of the combined pair `(Y a, (X b, Y b)_{b ≠ a})`. -/
theorem indepFun_fst_snd_erase {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    {γ δ : α → Type*} [∀ a, MeasurableSpace (γ a)] [∀ a, MeasurableSpace (δ a)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ a, Ω → γ a} (hX : ∀ a, AEMeasurable (X a) P) (hiX : iIndepFun X P)
    {Y : ∀ a, Ω → δ a} (hY : ∀ a, AEMeasurable (Y a) P) (hiY : iIndepFun Y P)
    (hXY : IndepFun (fun ω a ↦ X a ω) (fun ω a ↦ Y a ω) P) (a : α) :
    IndepFun (X a) (fun ω ↦ (Y a ω, fun b : {b : α // b ≠ a} ↦ (X b.1 ω, Y b.1 ω))) P := by
  let X' : ∀ b, Ω → γ b := fun b ↦ (hX b).mk (X b)
  let Y' : ∀ b, Ω → δ b := fun b ↦ (hY b).mk (Y b)
  let Z' : ∀ b, Ω → γ b × δ b := fun b ω ↦ (X' b ω, Y' b ω)
  have hX'_meas (b : α) : Measurable (X' b) := (hX b).measurable_mk
  have hY'_meas (b : α) : Measurable (Y' b) := (hY b).measurable_mk
  have hZ'_meas (b : α) : Measurable (Z' b) := (hX'_meas b).prodMk (hY'_meas b)
  have hiX' : iIndepFun X' P := hiX.congr fun b ↦ (hX b).ae_eq_mk
  have hiY' : iIndepFun Y' P := hiY.congr fun b ↦ (hY b).ae_eq_mk
  have hXY' : IndepFun (fun ω b ↦ X' b ω) (fun ω b ↦ Y' b ω) P :=
    hXY.congr ((ae_all_iff.2 fun b ↦ (hX b).ae_eq_mk).mono fun _ hω ↦ funext hω)
      ((ae_all_iff.2 fun b ↦ (hY b).ae_eq_mk).mono fun _ hω ↦ funext hω)
  have hpair := iIndepFun_pair_of_indepFun (fun b ↦ (hX'_meas b).aemeasurable) hiX'
    (fun b ↦ (hY'_meas b).aemeasurable) hiY' hXY'
  have hZ'_ind : iIndepFun Z' P := hpair.1
  have hcoord' : IndepFun (X' a) (Y' a) P := hpair.2 a
  let Z'_er : Ω → ∀ b : {b : α // b ≠ a}, γ b.1 × δ b.1 := fun ω b ↦ Z' b.1 ω
  have hZ'_er_meas : Measurable Z'_er := measurable_pi_iff.2 fun b ↦ hZ'_meas b.1
  have hpair_meas : Measurable (fun ω ↦ (Y' a ω, Z'_er ω)) := (hY'_meas a).prodMk hZ'_er_meas
  have hZa_er : IndepFun (Z' a) Z'_er P :=
    (iIndepFun_indepFun_erase (fun b ↦ (hZ'_meas b).aemeasurable) hZ'_ind a measurable_id).symm
  have hYa_er : IndepFun (Y' a) Z'_er P := hZa_er.comp measurable_snd measurable_id
  have hind' : IndepFun (X' a) (fun ω ↦ (Y' a ω, Z'_er ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s U hs hU
    have hmeas_eq :
        (P.restrict (X' a ⁻¹' s)).map (fun ω ↦ (Y' a ω, Z'_er ω)) =
          P (X' a ⁻¹' s) • P.map (fun ω ↦ (Y' a ω, Z'_er ω)) := by
      refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
      rw [Measure.map_apply hpair_meas (hA.prod hB),
        Measure.restrict_apply (hpair_meas (hA.prod hB)), smul_apply, smul_eq_mul,
        Measure.map_apply hpair_meas (hA.prod hB)]
      have hpre0 : Z' a ⁻¹' (s ×ˢ A) = X' a ⁻¹' s ∩ Y' a ⁻¹' A := by ext ω; simp [Z']
      have hpre1 : (fun ω ↦ (Y' a ω, Z'_er ω)) ⁻¹' (A ×ˢ B) ∩ X' a ⁻¹' s =
          Z' a ⁻¹' (s ×ˢ A) ∩ Z'_er ⁻¹' B := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Z']; tauto
      have hpre2 : (fun ω ↦ (Y' a ω, Z'_er ω)) ⁻¹' (A ×ˢ B) = Y' a ⁻¹' A ∩ Z'_er ⁻¹' B := by
        ext ω; simp
      rw [hpre1, hpre2, hZa_er.measure_inter_preimage_eq_mul (s ×ˢ A) B (hs.prod hA) hB,
        hpre0, hcoord'.measure_inter_preimage_eq_mul s A hs hA,
        hYa_er.measure_inter_preimage_eq_mul A B hA hB]
      ring
    have heval := congrArg (fun ν : Measure (δ a × ∀ b : {b : α // b ≠ a}, γ b.1 × δ b.1) ↦ ν U)
      hmeas_eq
    simp only [Measure.map_apply hpair_meas hU,
      Measure.restrict_apply (hpair_meas hU), smul_apply, smul_eq_mul] at heval
    rwa [Set.inter_comm] at heval
  have hae_pair :
      (fun ω ↦ (Y' a ω, Z'_er ω)) =ᵐ[P]
        fun ω ↦ (Y a ω, fun b : {b : α // b ≠ a} ↦ (X b.1 ω, Y b.1 ω)) := by
    filter_upwards [(hY a).ae_eq_mk.symm,
      ae_all_iff.2 fun b : {b : α // b ≠ a} ↦
        (hX b.1).ae_eq_mk.symm.and (hY b.1).ae_eq_mk.symm] with ω hYa hb
    exact Prod.ext hYa (funext fun b ↦ Prod.ext (hb b).1 (hb b).2)
  exact hind'.congr (hX a).ae_eq_mk.symm hae_pair

/-- Algebraic resolvent-quotient difference identity:
`u / (1 + x u) - w / (1 + x w) = (u - w) * ((1 + x u)⁻¹ * (1 + x w)⁻¹)`. -/
theorem div_one_add_sub_div_one_add {u w : ℂ} {x : ℝ}
    (hu : 1 + (x : ℂ) * u ≠ 0) (hw : 1 + (x : ℂ) * w ≠ 0) :
    u / (1 + (x : ℂ) * u) - w / (1 + (x : ℂ) * w) =
      (u - w) * ((1 + (x : ℂ) * u)⁻¹ * (1 + (x : ℂ) * w)⁻¹) := by
  apply mul_right_cancel₀ (mul_ne_zero hu hw)
  rw [sub_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc u,
    ← mul_assoc (1 + (x : ℂ) * u)⁻¹, inv_mul_cancel₀ hu, one_mul,
    mul_assoc w, mul_comm (1 + (x : ℂ) * u) (1 + (x : ℂ) * w),
    ← mul_assoc (1 + (x : ℂ) * w)⁻¹, inv_mul_cancel₀ hw, one_mul,
    mul_assoc (u - w), ← mul_assoc ((1 + (x : ℂ) * u)⁻¹ * (1 + (x : ℂ) * w)⁻¹),
    mul_assoc (1 + (x : ℂ) * u)⁻¹, inv_mul_cancel₀ hw, mul_one,
    inv_mul_cancel₀ hu, mul_one]
  ring

/-- Fubini evaluation of `ratio * E[ξ₀ * Φ(ξ₀, W)]` against `tiltedWeightSignedMeasure ratio P ξ₀`
when `ξ₀` is independent of `W` and `x ↦ E[Φ(x, W)]` is bounded and continuous. -/
theorem complexIntegral_tiltedWeightSignedMeasure_eq_integral
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {ratio : ℝ} (hr : 0 ≤ ratio)
    {ξ₀ : Ω → ℝ} (hξ₀ : MemLp ξ₀ 2 P) {W : Ω → β} (hW : AEMeasurable W P)
    (hind : IndepFun ξ₀ W P) {Φ : ℝ → β → ℂ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {B : β → ℝ} (hB_meas : Measurable B) (hB_int : Integrable (fun ω ↦ B (W ω)) P)
    (hΦ_bdd : ∀ x w, ‖Φ x w‖ ≤ B w)
    (Ψ_re Ψ_im : BoundedContinuousFunction ℝ ℝ)
    (hΨ_re : ∀ x, Ψ_re x = (∫ ω, Φ x (W ω) ∂P).re)
    (hΨ_im : ∀ x, Ψ_im x = (∫ ω, Φ x (W ω) ∂P).im) :
    ((ratio : ℝ) : ℂ) * ∫ ω, (ξ₀ ω : ℂ) * Φ (ξ₀ ω) (W ω) ∂P =
      SignedMeasure.complexIntegral (tiltedWeightSignedMeasure ratio P ξ₀)
        (fun x ↦ (Ψ_re x : ℂ) + Complex.I * (Ψ_im x : ℂ)) := by
  have hξ_meas : AEMeasurable ξ₀ P := hξ₀.aemeasurable
  have hmap_prod : P.map (fun ω ↦ (ξ₀ ω, W ω)) = (P.map ξ₀).prod (P.map W) :=
    hind.map_prod_eq_prod_map_map hξ_meas hW
  have hprod_int : Integrable (fun p : ℝ × β ↦ (p.1 : ℂ) * Φ p.1 p.2)
      ((P.map ξ₀).prod (P.map W)) := by
    rw [← hmap_prod]
    refine (integrable_map_measure (g := fun p : ℝ × β ↦ (p.1 : ℂ) * Φ p.1 p.2)
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
        hΦ_meas).aestronglyMeasurable (hξ_meas.prodMk hW)).2 ?_
    have hcomp_meas : AEMeasurable (fun ω ↦ (ξ₀ ω : ℂ) * Φ (ξ₀ ω) (W ω)) P :=
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hξ_meas).mul
        (hΦ_meas.comp_aemeasurable (hξ_meas.prodMk hW))
    have hdom : Integrable (fun ω ↦ |ξ₀ ω| * B (W ω)) P := by
      have hind_abs : IndepFun (fun ω ↦ |ξ₀ ω|) (fun ω ↦ B (W ω)) P :=
        hind.comp measurable_norm hB_meas
      have hξ_abs : Integrable (fun ω ↦ |ξ₀ ω|) P := (hξ₀.integrable one_le_two).norm
      exact hind_abs.integrable_mul hξ_abs hB_int
    refine hdom.mono' hcomp_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hΦ_bdd (ξ₀ ω) (W ω)) (abs_nonneg _)
  have hfub : ∫ ω, (ξ₀ ω : ℂ) * Φ (ξ₀ ω) (W ω) ∂P =
      ∫ x : ℝ, (x : ℂ) * (∫ ω, Φ x (W ω) ∂P) ∂(P.map ξ₀) := by
    have h1 : ∫ ω, (ξ₀ ω : ℂ) * Φ (ξ₀ ω) (W ω) ∂P =
        ∫ p : ℝ × β, (p.1 : ℂ) * Φ p.1 p.2 ∂((P.map ξ₀).prod (P.map W)) := by
      rw [← hmap_prod]
      exact (integral_map (hξ_meas.prodMk hW)
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
          hΦ_meas).aestronglyMeasurable).symm
    rw [h1, MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1
    have hΦx_meas : Measurable (fun w : β ↦ Φ x w) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    exact integral_map hW hΦx_meas.aestronglyMeasurable
  have hΨ_eq (x : ℝ) : (Ψ_re x : ℂ) + Complex.I * (Ψ_im x : ℂ) = ∫ ω, Φ x (W ω) ∂P := by
    rw [hΨ_re x, hΨ_im x, mul_comm Complex.I, Complex.re_add_im]
  have hrhs_split :
      SignedMeasure.complexIntegral (tiltedWeightSignedMeasure ratio P ξ₀)
          (fun x ↦ (Ψ_re x : ℂ) + Complex.I * (Ψ_im x : ℂ)) =
        ((SignedMeasure.realIntegral (tiltedWeightSignedMeasure ratio P ξ₀) Ψ_re : ℝ) : ℂ) +
          Complex.I *
            ((SignedMeasure.realIntegral (tiltedWeightSignedMeasure ratio P ξ₀) Ψ_im : ℝ) : ℂ) := by
    rw [SignedMeasure.complexIntegral_def, SignedMeasure.realIntegral_def,
      SignedMeasure.realIntegral_def]
    set μP := (tiltedWeightSignedMeasure ratio P ξ₀).toJordanDecomposition.posPart
    set μN := (tiltedWeightSignedMeasure ratio P ξ₀).toJordanDecomposition.negPart
    have hreP : Integrable (fun x : ℝ ↦ (Ψ_re x : ℂ)) μP := (Ψ_re.integrable μP).ofReal
    have himP : Integrable (fun x : ℝ ↦ Complex.I * (Ψ_im x : ℂ)) μP :=
      ((Ψ_im.integrable μP).ofReal).const_mul Complex.I
    have hreN : Integrable (fun x : ℝ ↦ (Ψ_re x : ℂ)) μN := (Ψ_re.integrable μN).ofReal
    have himN : Integrable (fun x : ℝ ↦ Complex.I * (Ψ_im x : ℂ)) μN :=
      ((Ψ_im.integrable μN).ofReal).const_mul Complex.I
    rw [integral_add hreP himP, integral_add hreN himN, integral_complex_ofReal,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, integral_complex_ofReal]
    push_cast; ring
  have hre_int := realIntegral_tiltedWeightSignedMeasure hr hξ₀ Ψ_re
  have him_int := realIntegral_tiltedWeightSignedMeasure hr hξ₀ Ψ_im
  have hmap_re : ∫ ω, Ψ_re (ξ₀ ω) * ξ₀ ω ∂P = ∫ x : ℝ, Ψ_re x * x ∂(P.map ξ₀) :=
    (integral_map hξ_meas (Ψ_re.continuous.mul continuous_id).aestronglyMeasurable).symm
  have hmap_im : ∫ ω, Ψ_im (ξ₀ ω) * ξ₀ ω ∂P = ∫ x : ℝ, Ψ_im x * x ∂(P.map ξ₀) :=
    (integral_map hξ_meas (Ψ_im.continuous.mul continuous_id).aestronglyMeasurable).symm
  rw [hfub, hrhs_split, hre_int, him_int, hmap_re, hmap_im]
  have hint_id : Integrable (fun x : ℝ ↦ x) (P.map ξ₀) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hξ_meas).mpr hξ₀).integrable one_le_two
  have h1 : Integrable (fun x : ℝ ↦ ((Ψ_re x * x : ℝ) : ℂ)) (P.map ξ₀) :=
    (hint_id.bdd_mul Ψ_re.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ Ψ_re.norm_coe_le_norm x)).ofReal
  have h2 : Integrable (fun x : ℝ ↦ Complex.I * ((Ψ_im x * x : ℝ) : ℂ)) (P.map ξ₀) :=
    ((hint_id.bdd_mul Ψ_im.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ Ψ_im.norm_coe_le_norm x)).ofReal).const_mul Complex.I
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_const_mul,
    ← mul_assoc Complex.I, mul_comm Complex.I (ratio : ℂ), mul_assoc (ratio : ℂ),
    ← integral_const_mul Complex.I, ← integral_const_mul (ratio : ℂ),
    ← integral_const_mul (ratio : ℂ), ← integral_add (h1.const_mul _) (h2.const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← hΨ_eq x]
  push_cast; ring

/-- Weak convergence of complex integrals against `tiltedWeightSignedMeasure` tested on a function
whose real and imaginary parts are bounded continuous functions. -/
theorem tendsto_complexIntegral_tiltedWeightSignedMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (r : ℕ → ℝ) (ξ₀ : ∀ n, Ω n → ℝ) (ws : SignedMeasure ℝ)
    (hw : TendstoSignedMeasureWeakly (fun n ↦ tiltedWeightSignedMeasure (r n) (P n) (ξ₀ n)) ws)
    (g_re g_im : BoundedContinuousFunction ℝ ℝ) :
    Tendsto
      (fun n ↦ SignedMeasure.complexIntegral (tiltedWeightSignedMeasure (r n) (P n) (ξ₀ n))
        (fun x ↦ (g_re x : ℂ) + Complex.I * (g_im x : ℂ)))
      atTop
      (𝓝 (SignedMeasure.complexIntegral ws
        (fun x ↦ (g_re x : ℂ) + Complex.I * (g_im x : ℂ)))) := by
  have hsplit (s : SignedMeasure ℝ) :
      SignedMeasure.complexIntegral s (fun x ↦ (g_re x : ℂ) + Complex.I * (g_im x : ℂ)) =
        ((SignedMeasure.realIntegral s g_re : ℝ) : ℂ) +
          Complex.I * ((SignedMeasure.realIntegral s g_im : ℝ) : ℂ) := by
    rw [SignedMeasure.complexIntegral_def, SignedMeasure.realIntegral_def,
      SignedMeasure.realIntegral_def]
    set μP := s.toJordanDecomposition.posPart
    set μN := s.toJordanDecomposition.negPart
    have hreP : Integrable (fun x : ℝ ↦ (g_re x : ℂ)) μP := (g_re.integrable μP).ofReal
    have himP : Integrable (fun x : ℝ ↦ Complex.I * (g_im x : ℂ)) μP :=
      ((g_im.integrable μP).ofReal).const_mul Complex.I
    have hreN : Integrable (fun x : ℝ ↦ (g_re x : ℂ)) μN := (g_re.integrable μN).ofReal
    have himN : Integrable (fun x : ℝ ↦ Complex.I * (g_im x : ℂ)) μN :=
      ((g_im.integrable μN).ofReal).const_mul Complex.I
    rw [integral_add hreP himP, integral_add hreN himN, integral_complex_ofReal,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, integral_complex_ofReal]
    push_cast; ring
  simp_rw [hsplit]
  have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendstoSignedMeasureWeakly_def _ ws).mp hw g_re)
  have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendstoSignedMeasureWeakly_def _ ws).mp hw g_im)).const_mul Complex.I
  exact h1.add h2

end Papers.arxiv_2103_03204
