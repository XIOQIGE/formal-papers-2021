module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WholeSpaceSchrodinger.RellichPotential
public import Papers.arxiv_2106_13307.DysonSemigroup
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Dyson–Volterra `L²` Semigroup, Laplace–Resolvent Bridge, and Eigenfunction Action

This module constructs the self-adjoint `L²(ℝᵈ)` operator family `dysonOp` and strongly continuous
semigroup `dysonSemigroup` associated with the Dyson–Volterra fundamental solution `dysonKernel v`
from Section 2 (`\label{duh}`, `\label{mpeq}`) of Koralov and Vainberg, *Global Limit Theorem for
Parabolic Equations with a Potential* (`arXiv:2106.13307v2`), establishes its `(M, 1)` growth
bound, identifies its Laplace transform `∫₀^∞ e^{-Λ t} P_t f dt` (`Λ > M`) with the shifted
Schrödinger resolvent `(-Δ + 2Λ - 2V)⁻¹ (2 f)` on `TauCeti.LaplacianH2Space ℝᵈ` (via the canonical
measure restriction transport `volume_restrict_top_eq`), and deduces the semigroup eigenfunction
action `P_t φ = e^{λ t} φ` for `H²` eigenfunctions of `(1/2) Δ + V`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Convolution Distributions ENNReal NNReal SchwartzMap ZeroAtInfty

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section L2SemigroupAndResolventBridge

variable {d : ℕ}

/-- Identification of `volume.restrict (⊤ : Opens ℝᵈ)` with `volume` on `ℝᵈ`. -/
theorem volume_restrict_top_eq :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem p0_neg (t : ℝ) (x : Space d) : p0 t (-x) = p0 t x := by rw [p0_eq, p0_eq, norm_neg]

private theorem p0_sub_comm (t : ℝ) (x y : Space d) : p0 t (x - y) = p0 t (y - x) := by
  rw [← neg_sub, p0_neg]

private theorem p0_le_rpow {t : ℝ} (ht : 0 < t) (x : Space d) :
    p0 t x ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  rw [p0_eq]; exact mul_le_of_le_one_right (rpow_nonneg (by positivity) _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private theorem measurable_p0_pair : Measurable fun q : ℝ × Space d ↦ p0 q.1 q.2 := by
  rw [show (fun q : ℝ × Space d ↦ p0 q.1 q.2) =
      fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) by
    ext q; exact p0_eq q.1 q.2]; fun_prop

private theorem aestronglyMeasurable_dysonKernel_uncurry {v : Space d → ℝ} (hv : Measurable v)
    {t : ℝ} (ht : 0 < t) : AEStronglyMeasurable (Function.uncurry (dysonKernel v t))
      ((volume : Measure (Space d)).prod volume) :=
  aestronglyMeasurable_dysonKernel_of_pos hv (μ := (volume : Measure (Space d)).prod volume)
    (f := fun xy : Space d × Space d ↦ (t, xy.1, xy.2)) (by fun_prop) (ae_of_all _ fun _ ↦ ht)

private theorem integral_p0_mul_p0_self {t : ℝ} (ht : 0 < t) (x : Space d) :
    (∫ y, p0 t (x - y) ^ 2) = p0 (2 * t) (0 : Space d) := by
  rw [show (fun y : Space d ↦ p0 t (x - y) ^ 2) = fun y ↦ p0 t (x - y) * p0 t (y - x) by
      ext y; rw [sq, p0_sub_comm t x y], integral_p0_mul_p0_add ht ht x x, sub_self, two_mul]

private theorem norm_sq_Lp_eq_integral_sq (g : Lp ℝ 2 (volume : Measure (Space d))) :
    ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private theorem norm_toLp_le_of_integral_sq_le {F : Space d → ℝ}
    (hm : MemLp F 2 (volume : Measure (Space d))) {C : ℝ} (hC : 0 ≤ C)
    (hle : (∫ x, F x ^ 2) ≤ C ^ 2) : ‖hm.toLp F‖ ≤ C := by
  have hsq : ‖hm.toLp F‖ ^ 2 ≤ C ^ 2 := by
    rwa [norm_sq_Lp_eq_integral_sq, integral_congr_ae (hm.coeFn_toLp.mono fun _ hx ↦ by rw [hx])]
  by_contra! hlt
  linarith [hsq, mul_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg (hm.toLp F)] :
    0 < ‖hm.toLp F‖ + C),
    show (‖hm.toLp F‖ - C) * (‖hm.toLp F‖ + C) = ‖hm.toLp F‖ ^ 2 - C ^ 2 by ring]

/-- For `t > 0`, `y ↦ p(t, x, y)` lies in `L²(ℝᵈ)` uniformly in `x`. -/
theorem memLp_dysonKernel_right {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y ↦ dysonKernel v t x y) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have haesm := aestronglyMeasurable_dysonKernel_of_pos hv (μ := volume)
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (t, x, y)) (by fun_prop) (ae_of_all _ fun _ ↦ ht)
  have hp0_sq : Integrable (fun y ↦ p0 t (x - y) ^ 2) volume := Integrable.of_integral_ne_zero (by
    rw [integral_p0_mul_p0_self ht x]; exact (p0_pos (by positivity) (0 : Space d)).ne')
  have hp0_mem : MemLp (fun y ↦ p0 t (x - y)) 2 volume :=
    (memLp_two_iff_integrable_sq (measurable_p0_pair.comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).aestronglyMeasurable).mpr hp0_sq
  exact (hp0_mem.const_mul (Real.exp (M * t))).mono' haesm (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht x y)

/-- Uniform `L²` norm bound `‖y ↦ p(t, x, y)‖₂ ≤ exp(M t) √(p₀(2t, 0))` for `t > 0`. -/
theorem norm_toLp_dysonKernel_right_le {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(memLp_dysonKernel_right hv hM hvM ht x).toLp (fun y ↦ dysonKernel v t x y)‖ ≤
      Real.exp (M * t) * Real.sqrt (p0 (2 * t) (0 : EuclideanSpace ℝ (Fin d))) := by
  have hmem := memLp_dysonKernel_right hv hM hvM ht x
  refine norm_toLp_le_of_integral_sq_le hmem (by positivity) ?_
  have hint_sq := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hp0_sq : Integrable (fun y ↦ (Real.exp (M * t) * p0 t (x - y)) ^ 2) volume := by
    have h1 : Integrable (fun y ↦ p0 t (x - y) ^ 2) volume := Integrable.of_integral_ne_zero (by
      rw [integral_p0_mul_p0_self ht x]; exact (p0_pos (by positivity) (0 : Space d)).ne')
    simpa [mul_pow] using h1.const_mul (Real.exp (M * t) ^ 2)
  calc ∫ y, dysonKernel v t x y ^ 2
      ≤ ∫ y, (Real.exp (M * t) * p0 t (x - y)) ^ 2 := integral_mono hint_sq hp0_sq fun y ↦ by
        rw [← sq_abs (dysonKernel v t x y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht x y) 2
    _ = Real.exp (M * t) ^ 2 * p0 (2 * t) (0 : Space d) := by
        simp_rw [mul_pow]; rw [integral_const_mul, integral_p0_mul_p0_self ht x]
    _ = (Real.exp (M * t) * Real.sqrt (p0 (2 * t) (0 : Space d))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (p0_pos (by positivity) (0 : Space d)).le]

private theorem integral_p0_mul_sq_le {t : ℝ} (ht : 0 < t) {g : Space d → ℝ}
    (hg : MemLp g 2 (volume : Measure (Space d))) (x : Space d) :
    Integrable (fun y ↦ p0 t (x - y) * g y ^ 2) volume ∧
    Integrable (fun y ↦ p0 t (x - y) * g y) volume ∧
    (∫ y, p0 t (x - y) * g y) ^ 2 ≤ ∫ y, p0 t (x - y) * g y ^ 2 := by
  have hp_int : Integrable (fun y ↦ p0 t (x - y)) volume :=
    (TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_left x
  have hp_one : (∫ y, p0 t (x - y)) = 1 := by
    rw [integral_sub_left_eq_self (μ := volume) (p0 t) x, integral_p0 ht]
  have hp_aesm : AEStronglyMeasurable (fun y ↦ p0 t (x - y)) volume :=
    (measurable_p0_pair.comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hpg2 : Integrable (fun y ↦ p0 t (x - y) * g y ^ 2) volume :=
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg).bdd_mul hp_aesm
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (p0_pos ht _).le]; exact p0_le_rpow ht _)
  have hpg : Integrable (fun y ↦ p0 t (x - y) * g y) volume :=
    (hp_int.add hpg2).mono' (hp_aesm.mul hg.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos ht _)]
      nlinarith [(p0_pos ht (x - y)).le, sq_nonneg (|g y| - 1), sq_abs (g y)])
  refine ⟨hpg2, hpg, ?_⟩
  set c : ℝ := ∫ y, p0 t (x - y) * g y
  have hquad : 0 ≤ ∫ y, p0 t (x - y) * (g y - c) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (p0_pos ht _).le (sq_nonneg _)
  have hexp : ∀ y : Space d, p0 t (x - y) * (g y - c) ^ 2 =
      (p0 t (x - y) * g y ^ 2 - (2 * c) * (p0 t (x - y) * g y)) + c ^ 2 * p0 t (x - y) :=
    fun _ ↦ by ring
  have hsub_int : Integrable (fun y ↦ p0 t (x - y) * g y ^ 2 - (2 * c) * (p0 t (x - y) * g y))
      volume := hpg2.sub (hpg.const_mul (2 * c))
  simp_rw [hexp] at hquad
  rw [integral_add hsub_int (hp_int.const_mul (c ^ 2)), integral_sub hpg2 (hpg.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hp_one] at hquad
  dsimp only [c] at hquad; linarith

private theorem integrable_p0_mul_sq_prod {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    Integrable (fun xy : Space d × Space d ↦ p0 t (xy.1 - xy.2) * f xy.2 ^ 2)
      ((volume : Measure (Space d)).prod volume) := by
  have hf2 := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hm : AEStronglyMeasurable (fun xy : Space d × Space d ↦ p0 t (xy.1 - xy.2) * f xy.2 ^ 2)
      ((volume : Measure (Space d)).prod volume) :=
    ((measurable_p0_pair.comp (measurable_const.prodMk
      (measurable_fst.sub measurable_snd))).aestronglyMeasurable).mul
      hf2.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun y ↦ ?_, hf2.congr (ae_of_all _ fun y ↦ ?_)⟩
  · rw [show (fun x ↦ p0 t (x - y) * f y ^ 2) = fun x ↦ f y ^ 2 * p0 t (x - y) by ext x; ring]
    exact ((TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_right y).const_mul _
  · dsimp only
    rw [show (fun x : Space d ↦ ‖p0 t (x - y) * f y ^ 2‖) = fun x ↦ f y ^ 2 * p0 t (x - y) by
      ext x; rw [Real.norm_of_nonneg (mul_nonneg (p0_pos ht (x - y)).le (sq_nonneg _)), mul_comm],
      integral_const_mul, integral_sub_right_eq_self (μ := volume) (p0 t) y, integral_p0 ht,
      mul_one]

private theorem integrable_p0_mul_sq_add_sq {t : ℝ} (ht : 0 < t) (C : ℝ)
    (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    Integrable (fun xy : Space d × Space d ↦ C * (p0 t (xy.1 - xy.2) * (g xy.2 ^ 2 + f xy.1 ^ 2)))
      ((volume : Measure (Space d)).prod volume) := by
  have hf_int : Integrable (fun xy : Space d × Space d ↦ p0 t (xy.1 - xy.2) * f xy.1 ^ 2)
      ((volume : Measure (Space d)).prod volume) :=
    (integrable_p0_mul_sq_prod ht f).swap.congr (ae_of_all _ fun _ ↦ by
      dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; rw [p0_sub_comm])
  exact (((integrable_p0_mul_sq_prod ht g).add hf_int).const_mul C).congr
    (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)

private theorem schurHeatOp_memLp_and_norm {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t)
    (K : Space d → Space d → ℝ)
    (hK_aesm : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure (Space d)).prod volume))
    (hK_bound : ∀ x y, |K x y| ≤ B * p0 t (x - y))
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    ∃ hm : MemLp (fun x ↦ ∫ y, K x y * f y) 2 (volume : Measure (Space d)),
      ‖hm.toLp (fun x ↦ ∫ y, K x y * f y)‖ ≤ B * ‖f‖ := by
  have hprod_p := integrable_p0_mul_sq_prod ht f
  have hbound_x : ∀ x : Space d,
      (∫ y, K x y * f y) ^ 2 ≤ B ^ 2 * ∫ y, p0 t (x - y) * f y ^ 2 := fun x ↦ by
    obtain ⟨_, hpg, _⟩ := integral_p0_mul_sq_le ht (Lp.memLp f) x
    have h1 : ‖∫ y, K x y * f y‖ ≤ B * ∫ y, p0 t (x - y) * ‖f y‖ :=
      (norm_integral_le_of_norm_le ((hpg.norm.congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (p0_pos ht _).le])).const_mul B)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          linarith [mul_le_mul_of_nonneg_right (hK_bound x y) (abs_nonneg (f y))])).trans_eq
        (integral_const_mul _ _)
    obtain ⟨_, _, hcs_norm⟩ := integral_p0_mul_sq_le ht (Lp.memLp f).norm x
    have hsq1 : (∫ y, K x y * f y) ^ 2 ≤ (B * ∫ y, p0 t (x - y) * ‖f y‖) ^ 2 := by
      rw [← sq_abs (∫ y, K x y * f y), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : (∫ y, p0 t (x - y) * ‖f y‖) ^ 2 ≤ ∫ y, p0 t (x - y) * f y ^ 2 :=
      hcs_norm.trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs]))
    linarith [hsq1, mul_le_mul_of_nonneg_left hsq2 (sq_nonneg B),
      show (B * ∫ y, p0 t (x - y) * ‖f y‖) ^ 2 = B ^ 2 * (∫ y, p0 t (x - y) * ‖f y‖) ^ 2 by ring]
  have hKf_aesm : AEStronglyMeasurable (fun x ↦ ∫ y, K x y * f y) volume :=
    (hK_aesm.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  have hsq_int : Integrable (fun x ↦ (∫ y, K x y * f y) ^ 2) volume :=
    (hprod_p.integral_prod_left.const_mul (B ^ 2)).mono' (hKf_aesm.pow 2)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound_x x)
  have hm_Lp : MemLp (fun x ↦ ∫ y, K x y * f y) 2 volume :=
    (memLp_two_iff_integrable_sq hKf_aesm).mpr hsq_int
  refine ⟨hm_Lp, norm_toLp_le_of_integral_sq_le hm_Lp (mul_nonneg hB (norm_nonneg f)) ?_⟩
  calc ∫ x, (∫ y, K x y * f y) ^ 2
      ≤ ∫ x, B ^ 2 * ∫ y, p0 t (x - y) * f y ^ 2 :=
        integral_mono hsq_int (hprod_p.integral_prod_left.const_mul _) hbound_x
    _ = B ^ 2 * ∫ y, f y ^ 2 := by
        rw [integral_const_mul, ← integral_prod _ hprod_p, integral_prod_symm _ hprod_p]
        congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
        rw [show (fun x ↦ p0 t (x - y) * f y ^ 2) = fun x ↦ f y ^ 2 * p0 t (x - y) by ext x; ring,
          integral_const_mul, integral_sub_right_eq_self (μ := volume) (p0 t) y,
          integral_p0 ht, mul_one]
    _ = (B * ‖f‖) ^ 2 := by rw [mul_pow, norm_sq_Lp_eq_integral_sq f]

private def schurHeatOp {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t)
    (K : Space d → Space d → ℝ)
    (hK_aesm : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure (Space d)).prod volume))
    (hK_bound : ∀ x y, |K x y| ≤ B * p0 t (x - y)) :
    Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.toLp
          (fun x ↦ ∫ y, K x y * f y)
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [
          (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound (f + g)).choose.coeFn_toLp,
          Lp.coeFn_add ((schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.toLp _)
            ((schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound g).choose.toLp _),
          (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.coeFn_toLp,
          (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound g).choose.coeFn_toLp,
          hK_aesm.prodMk_left] with x h1 h2 h3 h4 hKx_aesm
        rw [h1, h2, Pi.add_apply, h3, h4]
        have hint : ∀ u : Lp ℝ 2 (volume : Measure (Space d)),
            Integrable (fun y ↦ K x y * u y) volume := fun u ↦ by
          obtain ⟨_, hpg, _⟩ := integral_p0_mul_sq_le ht (Lp.memLp u) x
          have hmaj : Integrable (fun y ↦ B * (p0 t (x - y) * ‖u y‖)) volume :=
            (hpg.norm.congr (ae_of_all _ fun y ↦ by
              dsimp only; rw [norm_mul, Real.norm_of_nonneg (p0_pos ht _).le])).const_mul B
          exact hmaj.mono' (hKx_aesm.mul (Lp.aestronglyMeasurable u)) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            linarith [mul_le_mul_of_nonneg_right (hK_bound x y) (abs_nonneg (u y))])
        rw [← integral_add (hint f) (hint g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy; rw [hy, Pi.add_apply, mul_add])
      map_smul' := fun c f ↦ Lp.ext (by
        dsimp only [RingHom.id_apply]
        filter_upwards [
          (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound (c • f)).choose.coeFn_toLp,
          Lp.coeFn_smul c ((schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.toLp _),
          (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.coeFn_toLp]
          with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring) }
    B fun f ↦ (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose_spec

private theorem schurHeatOp_ae_eq {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t)
    (K : Space d → Space d → ℝ)
    (hK_aesm : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure (Space d)).prod volume))
    (hK_bound : ∀ x y, |K x y| ≤ B * p0 t (x - y))
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    (schurHeatOp hB ht K hK_aesm hK_bound f : Space d → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y, K x y * f y :=
  (schurHeatOp_memLp_and_norm hB ht K hK_aesm hK_bound f).choose.coeFn_toLp

private theorem norm_schurHeatOp_le {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 < t)
    (K : Space d → Space d → ℝ)
    (hK_aesm : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure (Space d)).prod volume))
    (hK_bound : ∀ x y, |K x y| ≤ B * p0 t (x - y)) :
    ‖schurHeatOp hB ht K hK_aesm hK_bound‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

/-- The Dyson–Volterra propagator `P_t : L²(ℝᵈ) →L[ℝ] L²(ℝᵈ)` for `t > 0`, acting by
`(P_t f)(x) = ∫_{ℝᵈ} p(t, x, y) f(y) dy`. -/
def dysonOp {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (t : ℝ) (ht : 0 < t) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  schurHeatOp (Real.exp_nonneg _) ht (dysonKernel v t)
    (aestronglyMeasurable_dysonKernel_uncurry hv ht) (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht)

/-- Almost-everywhere integral kernel representation of `dysonOp`. -/
theorem dysonOp_ae_eq {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (dysonOp hv hM hvM t ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y, dysonKernel v t x y * f y :=
  schurHeatOp_ae_eq _ ht _ _ _ f

/-- Operator norm bound `‖P_t‖ ≤ exp(M t)` on `L²(ℝᵈ)` for `t > 0`. -/
theorem norm_dysonOp_le {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖dysonOp hv hM hvM t ht‖ ≤ Real.exp (M * t) :=
  norm_schurHeatOp_le (Real.exp_nonneg _) ht _ _ _

private theorem integrable_dysonKernel_mul_pair {v : Space d → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    Integrable (fun xy : Space d × Space d ↦ dysonKernel v t xy.1 xy.2 * g xy.2 * f xy.1)
      ((volume : Measure (Space d)).prod volume) := by
  have hm : AEStronglyMeasurable (fun xy : Space d × Space d ↦
      dysonKernel v t xy.1 xy.2 * g xy.2 * f xy.1) ((volume : Measure (Space d)).prod volume) :=
    ((aestronglyMeasurable_dysonKernel_uncurry hv ht).mul
      (Lp.aestronglyMeasurable g).comp_snd).mul (Lp.aestronglyMeasurable f).comp_fst
  refine (integrable_p0_mul_sq_add_sq ht (Real.exp (M * t) / 2) f g).mono' hm
    (ae_of_all _ fun xy ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_right (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht xy.1 xy.2)
    (mul_nonneg (abs_nonneg (g xy.2)) (abs_nonneg (f xy.1)))
  have ham : |g xy.2| * |f xy.1| ≤ (g xy.2 ^ 2 + f xy.1 ^ 2) / 2 := by
    nlinarith [sq_nonneg (|g xy.2| - |f xy.1|), sq_abs (g xy.2), sq_abs (f xy.1)]
  have h2 := mul_le_mul_of_nonneg_left ham
    (mul_nonneg (Real.exp_nonneg (M * t)) (p0_pos ht (xy.1 - xy.2)).le)
  linarith [h1, h2, show Real.exp (M * t) * p0 t (xy.1 - xy.2) * ((g xy.2 ^ 2 + f xy.1 ^ 2) / 2) =
    Real.exp (M * t) / 2 * (p0 t (xy.1 - xy.2) * (g xy.2 ^ 2 + f xy.1 ^ 2)) by ring]

/-- Self-adjointness (symmetry) `⟪f, P_t g⟫_ℝ = ⟪P_t f, g⟫_ℝ` of `dysonOp` on `L²(ℝᵈ)`. -/
theorem inner_dysonOp {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (f g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪f, dysonOp hv hM hvM t ht g⟫_ℝ = ⟪dysonOp hv hM hvM t ht f, g⟫_ℝ := by
  have hprod := integrable_dysonKernel_mul_pair hv hM hvM ht f g
  rw [L2.inner_def, L2.inner_def]
  have hlhs : (∫ x, inner ℝ (f x) (dysonOp hv hM hvM t ht g x)) =
      ∫ xy : Space d × Space d, dysonKernel v t xy.1 xy.2 * g xy.2 * f xy.1
        ∂((volume : Measure (Space d)).prod volume) := by
    rw [integral_prod _ hprod]; refine integral_congr_ae ?_
    filter_upwards [dysonOp_ae_eq hv hM hvM ht g] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
  have hrhs : (∫ y, inner ℝ (dysonOp hv hM hvM t ht f y) (g y)) =
      ∫ xy : Space d × Space d, dysonKernel v t xy.1 xy.2 * g xy.2 * f xy.1
        ∂((volume : Measure (Space d)).prod volume) := by
    rw [integral_prod_symm _ hprod]; refine integral_congr_ae ?_
    filter_upwards [dysonOp_ae_eq hv hM hvM ht f] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [dysonKernel_symm hv hM hvM ht y x]; ring
  exact hlhs.trans hrhs.symm

/-- Semigroup law `P_{t+s} = P_t ∘ P_s` on `L²(ℝᵈ)` for `t, s > 0`. -/
theorem dysonOp_add {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    dysonOp hv hM hvM (t + s) (add_pos ht hs) =
      (dysonOp hv hM hvM t ht).comp (dysonOp hv hM hvM s hs) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [dysonOp_ae_eq hv hM hvM (add_pos ht hs) f,
    dysonOp_ae_eq hv hM hvM ht (dysonOp hv hM hvM s hs f)] with x hx1 hx2
  rw [ContinuousLinearMap.comp_apply, hx1, hx2]
  have heq1 : (∫ z, dysonKernel v t x z * dysonOp hv hM hvM s hs f z) =
      ∫ z, ∫ y, dysonKernel v t x z * (dysonKernel v s z y * f y) := by
    refine integral_congr_ae ?_
    filter_upwards [dysonOp_ae_eq hv hM hvM hs f] with z hz; rw [hz, ← integral_const_mul]
  let Bnd : Space d × Space d → ℝ := fun zy ↦
    (Real.exp (M * t) * Real.exp (M * s)) * (p0 t (x - zy.1) * p0 s (zy.1 - zy.2) * ‖f zy.2‖)
  have hF_aesm : AEStronglyMeasurable (fun zy : Space d × Space d ↦
      dysonKernel v t x zy.1 * (dysonKernel v s zy.1 zy.2 * f zy.2))
      ((volume : Measure (Space d)).prod volume) :=
    (aestronglyMeasurable_dysonKernel_of_pos hv
      (f := fun zy : Space d × Space d ↦ (t, x, zy.1)) (by fun_prop)
      (ae_of_all _ fun _ ↦ ht)).mul
      ((aestronglyMeasurable_dysonKernel_uncurry hv hs).mul
        (Lp.aestronglyMeasurable f).comp_snd)
  have hBnd_int : Integrable Bnd ((volume : Measure (Space d)).prod volume) := by
    have hm : AEStronglyMeasurable Bnd ((volume : Measure (Space d)).prod volume) :=
      ((((measurable_p0_pair.comp (measurable_const.prodMk
        (measurable_const.sub measurable_fst))).aestronglyMeasurable).mul
        ((measurable_p0_pair.comp (measurable_const.prodMk
          (measurable_fst.sub measurable_snd))).aestronglyMeasurable)).mul
        (Lp.aestronglyMeasurable f).norm.comp_snd).const_mul _
    rw [integrable_prod_iff' hm]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · rw [show (fun z ↦ Bnd (z, y)) = fun z ↦
          (Real.exp (M * t) * Real.exp (M * s) * ‖f y‖) * (p0 t (x - z) * p0 s (z - y)) by
        ext z; dsimp only [Bnd]; ring]
      exact (integrable_p0_mul_p0_add ht hs x y).const_mul _
    · obtain ⟨_, hpg, _⟩ := integral_p0_mul_sq_le (add_pos ht hs) (Lp.memLp f).norm x
      refine (hpg.const_mul (Real.exp (M * t) * Real.exp (M * s))).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hn : (fun z : Space d ↦ ‖Bnd (z, y)‖) = fun z ↦
          (Real.exp (M * t) * Real.exp (M * s) * ‖f y‖) * (p0 t (x - z) * p0 s (z - y)) := by
        ext z
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (p0_pos ht _).le (p0_pos hs _).le) (norm_nonneg _)))]
        dsimp only [Bnd]; ring
      rw [hn, integral_const_mul, integral_p0_mul_p0_add ht hs]; ring
  have hF_int : Integrable (fun zy : Space d × Space d ↦
      dysonKernel v t x zy.1 * (dysonKernel v s zy.1 zy.2 * f zy.2))
      ((volume : Measure (Space d)).prod volume) :=
    hBnd_int.mono' hF_aesm (ae_of_all _ fun zy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (f zy.2)]
      have h12 := mul_le_mul (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht x zy.1)
        (mul_le_mul_of_nonneg_right (abs_dysonKernel_le_exp_mul_p0 hv hM hvM hs zy.1 zy.2)
          (norm_nonneg (f zy.2)))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) (p0_pos ht (x - zy.1)).le)
      dsimp only [Bnd]; linarith [h12, show Real.exp (M * t) * p0 t (x - zy.1) *
        (Real.exp (M * s) * p0 s (zy.1 - zy.2) * ‖f zy.2‖) =
        Real.exp (M * t) * Real.exp (M * s) * (p0 t (x - zy.1) * p0 s (zy.1 - zy.2) * ‖f zy.2‖) by
        ring])
  rw [heq1, integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [show (fun z ↦ dysonKernel v t x z * (dysonKernel v s z y * f y)) =
      fun z ↦ (dysonKernel v t x z * dysonKernel v s z y) * f y by ext z; ring,
    integral_mul_const, dysonKernel_chapman_kolmogorov hv hM hvM ht hs x y]

private def freeHeatSemigroup (d : ℕ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (volume : Measure (Space d))) :=
  (TauCeti.heatSemigroup (E := Space d) (F := ℝ) (p := 2)
    ENNReal.ofNat_ne_top).toStronglyContinuousSemigroup

private theorem hasGrowthBound_freeHeatSemigroup :
    (freeHeatSemigroup d).HasGrowthBound 0 1 :=
  TauCeti.Semigroups.ContractionSemigroup.hasGrowthBound _

private theorem heatSemigroup_realOperator_eq_dysonOp_zero {u : ℝ} (hu : 0 < u)
    (z : Lp ℝ 2 (volume : Measure (Space d))) :
    (freeHeatSemigroup d).realOperator u z =
      dysonOp (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp) (2 * u)
        (by positivity) z := by
  have hs' : u.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu).ne'
  refine Lp.ext ?_
  filter_upwards [TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top hs' z,
    dysonOp_ae_eq (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp)
      (t := 2 * u) (by positivity) z] with x hx1 hx2
  rw [Real.coe_toNNReal u hu.le] at hx1
  dsimp only [freeHeatSemigroup]
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    hx1, hx2, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hrhs : (∫ y, dysonKernel (fun _ ↦ (0 : ℝ)) (2 * u) x y * z y) =
      ∫ y, TauCeti.heatKernel u (x - y) * z y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [dysonKernel_const (0 : ℝ) (by positivity : 0 < 2 * u), zero_mul, Real.exp_zero, one_mul,
      p0_def, show 2 * u / 2 = u by ring]
  rw [hrhs, ← integral_sub_left_eq_self (μ := volume)
    (fun t ↦ TauCeti.heatKernel u t * z (x - t)) x]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [sub_sub_cancel])

private theorem freeHeatSemigroup_half_ae_eq {u : ℝ} (hu : 0 < u)
    (g : Lp ℝ 2 (volume : Measure (Space d))) :
    ((freeHeatSemigroup d).realOperator (u / 2) g : Space d → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y, p0 u (x - y) * g y := by
  have h2u : 0 < 2 * (u / 2) := by positivity
  filter_upwards [heatSemigroup_realOperator_eq_dysonOp_zero (half_pos hu) g ▸
    dysonOp_ae_eq (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp) h2u g]
    with x hx
  rw [hx, show 2 * (u / 2) = u by ring]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [dysonKernel_const (0 : ℝ) hu, zero_mul, Real.exp_zero, one_mul])

private theorem inner_heatSemigroup_realOperator {t : ℝ} (ht : 0 ≤ t)
    (a b : Lp ℝ 2 (volume : Measure (Space d))) :
    ⟪(freeHeatSemigroup d).realOperator t a, b⟫_ℝ =
      ⟪a, (freeHeatSemigroup d).realOperator t b⟫_ℝ := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · rw [heatSemigroup_realOperator_eq_dysonOp_zero ht0 a,
      heatSemigroup_realOperator_eq_dysonOp_zero ht0 b]
    exact (inner_dysonOp (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp)
      (by positivity) a b).symm

/-- The strongly continuous Dyson–Volterra semigroup `(P_t)_{t ≥ 0}` on `L²(ℝᵈ)`. -/
def dysonSemigroup {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  toFun t := if ht : 0 < (t : ℝ) then dysonOp hv hM hvM (t : ℝ) ht else ContinuousLinearMap.id ℝ _
  map_zero' := by simp
  map_add' s t := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hcoe : ((s + t : ℝ≥0) : ℝ) = (s : ℝ) + (t : ℝ) := NNReal.coe_add s t
    have hst' : 0 < ((s + t : ℝ≥0) : ℝ) := hcoe ▸ add_pos hs' ht'
    rw [dite_eq_left_of_eq_true (eq_true hst'), dite_eq_left_of_eq_true (eq_true hs'),
      dite_eq_left_of_eq_true (eq_true ht'), ← dysonOp_add hv hM hvM hs' ht']
    revert hst'; rw [hcoe]; intro _; rfl
  continuousAt_zero' f := by
    have h0 : (if ht : 0 < ((0 : ℝ≥0) : ℝ) then dysonOp hv hM hvM ((0 : ℝ≥0) : ℝ) ht
        else ContinuousLinearMap.id ℝ _) f = f := by simp
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ≥0 ↦
      Real.exp M * M * (t : ℝ) * ‖f‖ +
        ‖(freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f - f‖) ?_ ?_
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ≥0) < 1 by norm_num)] with t (ht1 : t < 1)
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      rw [dite_eq_left_of_eq_true (eq_true ht), Real.norm_of_nonneg (norm_nonneg _)]
      let diffOp := schurHeatOp (by positivity : 0 ≤ Real.exp M * M * (t : ℝ)) ht
        (fun x y ↦ dysonKernel v (t : ℝ) x y - p0 (t : ℝ) (x - y))
        ((aestronglyMeasurable_dysonKernel_uncurry hv ht).sub (measurable_p0_pair.comp
          (measurable_const.prodMk (measurable_fst.sub measurable_snd))).aestronglyMeasurable)
        (fun x y ↦ abs_dysonKernel_sub_p0_le_shortTime hv hM hvM ht (by exact_mod_cast ht1.le) x y)
      have hdiff_ae : (diffOp f : Space d → ℝ) =ᵐ[volume]
          fun x ↦ ∫ y, (dysonKernel v (t : ℝ) x y - p0 (t : ℝ) (x - y)) * f y :=
        schurHeatOp_ae_eq _ ht _ _ _ f
      have heq_sub : dysonOp hv hM hvM (t : ℝ) ht f -
          (freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f = diffOp f := by
        refine Lp.ext ?_
        filter_upwards [dysonOp_ae_eq hv hM hvM ht f, freeHeatSemigroup_half_ae_eq ht f, hdiff_ae,
          Lp.coeFn_sub (dysonOp hv hM hvM (t : ℝ) ht f)
            ((freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f)] with x hx1 hx2 hx3 hsub
        rw [hsub, Pi.sub_apply, hx1, hx2, hx3]
        obtain ⟨_, hpg, _⟩ := integral_p0_mul_sq_le ht (Lp.memLp f) x
        have hmaj : Integrable
            (fun y ↦ Real.exp (M * (t : ℝ)) * (p0 (t : ℝ) (x - y) * ‖f y‖)) volume :=
          (hpg.norm.congr (ae_of_all _ fun y ↦ by
            dsimp only; rw [norm_mul, Real.norm_of_nonneg (p0_pos ht _).le])).const_mul _
        have hd_int : Integrable (fun y ↦ dysonKernel v (t : ℝ) x y * f y) volume :=
          hmaj.mono' ((aestronglyMeasurable_dysonKernel_of_pos hv
            (f := fun y : Space d ↦ ((t : ℝ), x, y)) (by fun_prop)
            (ae_of_all _ fun _ ↦ ht)).mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            linarith [mul_le_mul_of_nonneg_right
              (abs_dysonKernel_le_exp_mul_p0 hv hM hvM ht x y) (abs_nonneg (f y))])
        rw [← integral_sub hd_int hpg]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
      calc ‖dysonOp hv hM hvM (t : ℝ) ht f - f‖
          ≤ ‖diffOp f‖ + ‖(freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f - f‖ := by
            rw [← heq_sub, ← sub_add_sub_cancel (dysonOp hv hM hvM (t : ℝ) ht f)
              ((freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f) f]
            exact norm_add_le _ _
        _ ≤ Real.exp M * M * (t : ℝ) * ‖f‖ +
            ‖(freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f - f‖ := by
            gcongr
            exact (diffOp.le_opNorm f).trans
              (mul_le_mul_of_nonneg_right (norm_schurHeatOp_le _ ht _ _ _) (norm_nonneg f))
    · have hc : Continuous fun t : ℝ≥0 ↦ Real.exp M * M * (t : ℝ) * ‖f‖ +
          ‖(freeHeatSemigroup d).realOperator ((t : ℝ) / 2) f - f‖ :=
        ((continuous_const.mul NNReal.continuous_coe).mul continuous_const).add
          (continuous_norm.comp ((((freeHeatSemigroup d).continuous_realOperator_apply f).comp
            (NNReal.continuous_coe.div_const 2)).sub continuous_const))
      simpa using hc.tendsto 0

/-- Evaluation of `dysonSemigroup` at `0`. -/
theorem dysonSemigroup_apply_zero {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    dysonSemigroup hv hM hvM 0 = ContinuousLinearMap.id ℝ _ :=
  (dysonSemigroup hv hM hvM).map_zero

/-- Evaluation of `dysonSemigroup` at positive `t : ℝ≥0`. -/
theorem dysonSemigroup_apply_of_pos {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    dysonSemigroup hv hM hvM t = dysonOp hv hM hvM (t : ℝ) ht :=
  dite_eq_left_of_eq_true (eq_true ht)

/-- Evaluation of `(dysonSemigroup ...).realOperator t` for `t > 0`. -/
theorem dysonSemigroup_realOperator_of_pos {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t) :
    (dysonSemigroup hv hM hvM).realOperator t = dysonOp hv hM hvM t ht := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have ht_nn : 0 < ((t.toNNReal : ℝ≥0) : ℝ) := by rw [hcoe]; exact ht
  rw [dysonSemigroup_apply_of_pos hv hM hvM ht_nn]
  revert ht_nn; rw [hcoe]; intro _; rfl

/-- Growth bound `(M, 1)` for `dysonSemigroup` on `L²(ℝᵈ)`. -/
theorem hasGrowthBound_dysonSemigroup {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    (dysonSemigroup hv hM hvM).HasGrowthBound M 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [ContinuousLinearMap.norm_id_le]
  · rw [dysonSemigroup_realOperator_of_pos hv hM hvM ht0, one_mul]
    exact norm_dysonOp_le hv hM hvM ht0

private abbrev castTopL2 (d : ℕ) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict ((⊤ : Opens (Space d)) : Set (Space d))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Space d)) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))

private theorem coeFn_castTopL2_symm (g : Lp ℝ 2 (volume : Measure (Space d))) (x : Space d) :
    ((castTopL2 d).symm g) x = g x := by
  conv_rhs => rw [← (castTopL2 d).apply_symm_apply g, TauCeti.coeFn_castLpₗᵢ]

private theorem norm_toBCF_le (V : C₀(Space d, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ z, |V z| ≤ M) :
    ‖V.toBCF‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ by simpa [Real.norm_eq_abs] using hvM z

private def mulC0L2CLM (V : C₀(Space d, ℝ)) :
    Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (castTopL2 d).toLinearIsometry.toContinuousLinearMap.comp
    ((TauCeti.mulBoundedContLpCLM V.toBCF).comp
      (castTopL2 d).symm.toLinearIsometry.toContinuousLinearMap)

private theorem mulC0L2CLM_ae (V : C₀(Space d, ℝ))
    (w : Lp ℝ 2 (volume : Measure (Space d))) :
    (mulC0L2CLM V w : Space d → ℝ) =ᵐ[volume] fun z ↦ V z * w z := by
  filter_upwards [TauCeti.mulBoundedContLpCLM_ae V.toBCF ((castTopL2 d).symm w)] with z hz
  dsimp only [mulC0L2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.coeFn_castLpₗᵢ, hz, coeFn_castTopL2_symm]; rfl

private theorem norm_mulC0L2CLM_le (V : C₀(Space d, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ z, |V z| ≤ M) (w : Lp ℝ 2 (volume : Measure (Space d))) :
    ‖mulC0L2CLM V w‖ ≤ M * ‖w‖ := by
  dsimp only [mulC0L2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [LinearIsometryEquiv.norm_map]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((TauCeti.opNorm_mulBoundedContLpCLM_le V.toBCF).trans (norm_toBCF_le V hM hvM))
    (norm_nonneg _))).trans_eq (by rw [LinearIsometryEquiv.norm_map])

private theorem eq_of_schwartz_inner_eq {δ : ℝ} (hδ : 0 < δ)
    {a b : Lp ℝ 2 (volume : Measure (Space d))}
    (hpair : ∀ ψ : 𝓢(Space d, ℝ), HasCompactSupport (ψ : Space d → ℝ) →
      ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ), a⟫_ℝ =
        ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ), b⟫_ℝ) :
    a = b := by
  let w : Lp ℝ 2 (volume : Measure (Space d)) := a - b
  suffices hw : w = 0 from sub_eq_zero.mp hw
  let W : 𝓢'(Space d, ℂ) := Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w)
  have hW_eq : -Δ W + δ • W = 0 := by
    refine TemperedDistribution.ext_real fun ψ hψc ↦ ?_
    have h1 : (-Δ W + δ • W) (ψ.postcompCLM Complex.ofRealCLM) =
        W ((-Δ ψ + δ • ψ).postcompCLM Complex.ofRealCLM) := by
      simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
        TemperedDistribution.laplacian_apply_apply, TauCeti.laplacian_postcompCLM,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [h1, zero_apply]; dsimp only [W]
    rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
    have hint_eq : (∫ x, (-Δ ψ + δ • ψ) x * w x) =
        ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ), w⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(-Δ ψ + δ • ψ).coeFn_toLp 2 volume] with x hx
      rw [SchwartzMap.toLpCLM_apply, hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hint_eq]; dsimp only [w]
    rw [inner_sub_right, hpair ψ hψc, sub_self, Complex.ofReal_zero]
  have hW0 : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w) =
      Lp.toTemperedDistribution (0 : Lp ℂ 2 volume) :=
    (TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero hδ hW_eq).trans
      Lp.toTemperedDistribution_zero.symm
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hW0
  have hLp : Complex.ofRealCLM.compLp w = 0 := (LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))) hW0
  refine Lp.ext ?_
  have hae : (Complex.ofRealCLM.compLp w : Space d → ℂ) =ᵐ[volume] (0 : Lp ℂ 2 volume) := by
    rw [hLp]
  filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp w, Lp.coeFn_zero ℂ 2 volume,
    Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hzC hzR
  rw [hx2, hzC, Pi.zero_apply, Complex.ofRealCLM_apply] at hx1
  rw [hzR, Pi.zero_apply]; exact Complex.ofReal_eq_zero.mp hx1

private theorem inner_schwartz_laplacianH2_eq (δ : ℝ) (u : TauCeti.LaplacianH2Space (Space d))
    (h : Lp ℝ 2 (volume : Measure (Space d)))
    (hu_eq : -(castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)) +
      δ • castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u) = h)
    (ψ : 𝓢(Space d, ℝ)) :
    ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ),
      castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u)⟫_ℝ =
      ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ, h⟫_ℝ := by
  have h1 := TauCeti.LaplacianH2Space.integral_schwartz_laplacian_mul_eq u ψ
  rw [L2.inner_def, L2.inner_def]
  have hint_u : ∀ ξ : 𝓢(Space d, ℝ), Integrable (fun x ↦
      ξ x * (TauCeti.LaplacianH2Space.toL2CLM u) x) volume := fun ξ ↦
    ((ξ.memLp 2 volume).integrable_mul
      (Lp.memLp (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.mul_apply]; rw [TauCeti.coeFn_castLpₗᵢ])
  have h2 : (∫ x, inner ℝ (SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ) x)
      (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u) x)) =
      -(∫ x, Δ (ψ : Space d → ℝ) x * (TauCeti.LaplacianH2Space.toL2CLM u) x) +
        δ * ∫ x, ψ x * (TauCeti.LaplacianH2Space.toL2CLM u) x := by
    have hint1 : Integrable (fun x ↦ Δ (ψ : Space d → ℝ) x *
        (TauCeti.LaplacianH2Space.toL2CLM u) x) volume :=
      (hint_u (Δ ψ)).congr (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.laplacian_apply])
    have hint1_neg : Integrable (fun x ↦ -(Δ (ψ : Space d → ℝ) x *
        (TauCeti.LaplacianH2Space.toL2CLM u) x)) volume := hint1.neg
    rw [← integral_neg, ← integral_const_mul, ← integral_add hint1_neg ((hint_u ψ).const_mul δ)]
    refine integral_congr_ae ?_
    filter_upwards [(-Δ ψ + δ • ψ).coeFn_toLp 2 volume] with x hx
    rw [SchwartzMap.toLpCLM_apply, hx, add_apply, neg_apply, smul_apply,
      SchwartzMap.laplacian_apply, TauCeti.coeFn_castLpₗᵢ, RCLike.inner_apply, conj_trivial,
      smul_eq_mul]; ring
  have hint_lap : Integrable (fun x ↦ -(ψ x * (TauCeti.LaplacianH2Space.laplacianCLM u) x))
      volume :=
    (((ψ.memLp 2 volume).integrable_mul
      (Lp.memLp (castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)))).neg).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply, Pi.mul_apply]; rw [TauCeti.coeFn_castLpₗᵢ])
  rw [h2, h1, ← integral_neg, ← integral_const_mul,
    ← integral_add hint_lap ((hint_u ψ).const_mul δ)]
  refine integral_congr_ae ?_
  filter_upwards [ψ.coeFn_toLp 2 volume,
    Lp.coeFn_add (-(castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)))
      (δ • castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u)),
    Lp.coeFn_neg (castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)),
    Lp.coeFn_smul δ (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u))]
    with x hx1 hadd hneg hsmul
  have heq_x : (-(castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)) +
      δ • castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u)) x = h x := by rw [hu_eq]
  have hc1 : (castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)) x =
      (TauCeti.LaplacianH2Space.laplacianCLM u) x := by rw [TauCeti.coeFn_castLpₗᵢ]
  have hc2 : (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u)) x =
      (TauCeti.LaplacianH2Space.toL2CLM u) x := by rw [TauCeti.coeFn_castLpₗᵢ]
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul, hc1, hc2] at heq_x
  have heq_ψ := congrArg (ψ x * ·) heq_x
  rw [SchwartzMap.toLpCLM_apply, hx1, RCLike.inner_apply, conj_trivial]
  linarith [heq_ψ, show ψ x * (-((TauCeti.LaplacianH2Space.laplacianCLM u) x) +
    δ * (TauCeti.LaplacianH2Space.toL2CLM u) x) =
    -(ψ x * (TauCeti.LaplacianH2Space.laplacianCLM u) x) +
      δ * (ψ x * (TauCeti.LaplacianH2Space.toL2CLM u) x) by ring, mul_comm (h x) (ψ x)]

private theorem toL2CLM_negLaplacianAddConstCLE_symm {δ : ℝ} (hδ : 0 < δ)
    (h : Lp ℝ 2 (volume : Measure (Space d))) :
    TauCeti.LaplacianH2Space.toL2CLM
      ((TauCeti.LaplacianH2Space.negLaplacianAddConstCLE hδ).symm ((castTopL2 d).symm h)) =
      (castTopL2 d).symm
        ((freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup δ hδ h) := by
  let R0 := (freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup δ hδ
  let u := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE hδ).symm ((castTopL2 d).symm h)
  have hu_eq : -(castTopL2 d (TauCeti.LaplacianH2Space.laplacianCLM u)) +
      δ • castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u) = h := by
    have happly := congrArg (castTopL2 d)
      (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply hδ ((castTopL2 d).symm h))
    rwa [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, map_add, map_neg, map_smul,
      LinearIsometryEquiv.apply_symm_apply] at happly
  have hsymm_R0 : ∀ a b : Lp ℝ 2 (volume : Measure (Space d)), ⟪R0 a, b⟫_ℝ = ⟪a, R0 b⟫_ℝ := by
    intro a b
    rw [(freeHeatSemigroup d).resolvent_apply hasGrowthBound_freeHeatSemigroup δ hδ a,
      (freeHeatSemigroup d).resolvent_apply hasGrowthBound_freeHeatSemigroup δ hδ b,
      real_inner_comm, ← innerSL_apply_apply ℝ b,
      ← (innerSL ℝ b).integral_comp_comm ((freeHeatSemigroup d).integrableOn_resolvent_integrand
        hasGrowthBound_freeHeatSemigroup δ hδ a),
      ← innerSL_apply_apply ℝ a,
      ← (innerSL ℝ a).integral_comp_comm ((freeHeatSemigroup d).integrableOn_resolvent_integrand
        hasGrowthBound_freeHeatSemigroup δ hδ b)]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [real_inner_comm, inner_heatSemigroup_realOperator ht.le a b]
  refine (castTopL2 d).injective ((eq_of_schwartz_inner_eq hδ fun ψ hψc ↦ ?_).trans
    ((castTopL2 d).apply_symm_apply _).symm)
  refine (inner_schwartz_laplacianH2_eq δ u h hu_eq ψ).trans ?_
  have hdom : SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ ∈ (freeHeatSemigroup d).domain :=
    TauCeti.mem_domain_heatSemigroup ENNReal.ofNat_ne_top (ψ.smooth 2) hψc
      (by filter_upwards [ψ.coeFn_toLp 2 volume] with x hx; rw [SchwartzMap.toLpCLM_apply, hx])
  have hgen : (freeHeatSemigroup d).generator ⟨SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ,
      by rw [(freeHeatSemigroup d).generator_domain]; exact hdom⟩ =
      SchwartzMap.toLpCLM ℝ ℝ 2 volume (Δ ψ) :=
    TauCeti.generator_heatSemigroup ENNReal.ofNat_ne_top (ψ.smooth 2) hψc
      (by filter_upwards [ψ.coeFn_toLp 2 volume] with x hx; rw [SchwartzMap.toLpCLM_apply, hx])
      (by filter_upwards [(Δ ψ).coeFn_toLp 2 volume] with x hx
          rw [SchwartzMap.toLpCLM_apply, hx, SchwartzMap.laplacian_apply])
  have hleft := (freeHeatSemigroup d).resolventLeftInv hasGrowthBound_freeHeatSemigroup δ hδ
    ⟨SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ, hdom⟩
  rw [hgen] at hleft
  have hlin : SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + δ • ψ) =
      δ • SchwartzMap.toLpCLM ℝ ℝ 2 volume ψ - SchwartzMap.toLpCLM ℝ ℝ 2 volume (Δ ψ) := by
    rw [map_add, map_neg, map_smul]; abel
  rw [hlin, ← hsymm_R0, hleft]

/-- For `V ∈ C₀(ℝᵈ, ℝ)` bounded by `M ≥ 0` and `Λ > M`, the shifted Schrödinger operator
`-Δ + 2Λ - 2V : LaplacianH2Space ℝᵈ →L[ℝ] L²(ℝᵈ)` is injective. -/
theorem injective_realSchrodingerOp_two_mul_of_lt
    (V : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M Λ : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ z, |V z| ≤ M) (hMΛ : M < Λ) :
    Function.Injective (TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) (-(2 : ℝ) • V)) := by
  have hΛ : 0 < Λ := hM.trans_lt hMΛ
  have h2Λ : 0 < 2 * Λ := by linarith
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hneg2 : (-(2 : ℝ) • V : C₀(Space d, ℝ)) = (-2 : ℝ) • V := by ext z; simp
  rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply, hneg2,
    TauCeti.LaplacianH2Space.mulC0CLM_smul, FunLike.coe_smul, Pi.smul_apply, neg_smul,
    add_neg_eq_zero] at hu
  let h : Lp ℝ 2 (volume : Measure (Space d)) :=
    castTopL2 d ((2 : ℝ) • TauCeti.LaplacianH2Space.mulC0CLM V u)
  have hu_symm : u =
      (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE h2Λ).symm ((castTopL2 d).symm h) := by
    have h1 := congrArg (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE h2Λ).symm hu
    rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_symm_apply_apply] at h1
    exact h1.trans (congrArg _ ((castTopL2 d).symm_apply_apply _).symm)
  have hL2 : TauCeti.LaplacianH2Space.toL2CLM u =
      (castTopL2 d).symm ((freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup
        (2 * Λ) h2Λ h) := by
    rw [hu_symm, toL2CLM_negLaplacianAddConstCLE_symm h2Λ h]
  have hh_norm : ‖h‖ ≤ 2 * (M * ‖TauCeti.LaplacianH2Space.toL2CLM u‖) := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      TauCeti.LaplacianH2Space.mulC0CLM_apply]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((TauCeti.opNorm_mulBoundedContLpCLM_le V.toBCF).trans (norm_toBCF_le V hM hvM))
        (norm_nonneg _))) (by norm_num)
  have hres_norm : ‖TauCeti.LaplacianH2Space.toL2CLM u‖ ≤
      (M / Λ) * ‖TauCeti.LaplacianH2Space.toL2CLM u‖ := by
    conv_lhs => rw [hL2, LinearIsometryEquiv.norm_map]
    have hR0 := (freeHeatSemigroup d).resolvent_norm_le hasGrowthBound_freeHeatSemigroup
      (2 * Λ) h2Λ
    rw [sub_zero] at hR0
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hR0 hh_norm (norm_nonneg _) (by positivity))).trans_eq (by field_simp)
  have hmul : Λ * ‖TauCeti.LaplacianH2Space.toL2CLM u‖ ≤
      M * ‖TauCeti.LaplacianH2Space.toL2CLM u‖ := by
    have hΛ_mul := mul_le_mul_of_nonneg_left hres_norm hΛ.le
    rwa [show Λ * (M / Λ * ‖TauCeti.LaplacianH2Space.toL2CLM u‖) =
      M * ‖TauCeti.LaplacianH2Space.toL2CLM u‖ by field_simp] at hΛ_mul
  have hu0 : TauCeti.LaplacianH2Space.toL2CLM u = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (TauCeti.LaplacianH2Space.toL2CLM u)])
  exact TauCeti.LaplacianH2Space.toL2CLM_injective (hu0.trans (map_zero _).symm)

private theorem integrable_Ioo_p0_mul_p0 {t K : ℝ} (hK : 0 ≤ K) (x y : Space d) :
    Integrable (fun sz : ℝ × Space d ↦ K * (p0 (t - sz.1) (x - sz.2) * p0 sz.1 (sz.2 - y)))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod volume) ∧
    (∫ sz, ‖K * (p0 (t - sz.1) (x - sz.2) * p0 sz.1 (sz.2 - y))‖
      ∂((volume.restrict (Ioo (0 : ℝ) t)).prod volume)) =
      (volume (Ioo (0 : ℝ) t)).toReal * (K * p0 t (x - y)) := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  have _ : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : Measurable fun sz : ℝ × Space d ↦
      K * (p0 (t - sz.1) (x - sz.2) * p0 sz.1 (sz.2 - y)) :=
    measurable_const.mul ((measurable_p0_pair.comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul
      (measurable_p0_pair.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))))
  have hz_ev : ∀ s ∈ Ioo (0 : ℝ) t,
      Integrable (fun z ↦ K * (p0 (t - s) (x - z) * p0 s (z - y))) volume ∧
      (∫ z, ‖K * (p0 (t - s) (x - z) * p0 s (z - y))‖) = K * p0 t (x - y) := fun s hs ↦ by
    refine ⟨(integrable_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1 x y).const_mul K, ?_⟩
    have hn : (fun z : Space d ↦ ‖K * (p0 (t - s) (x - z) * p0 s (z - y))‖) =
        fun z ↦ K * (p0 (t - s) (x - z) * p0 s (z - y)) := by
      ext z; exact Real.norm_of_nonneg (mul_nonneg hK
        (mul_nonneg (p0_pos (sub_pos.mpr hs.2) _).le (p0_pos hs.1 _).le))
    rw [hn, integral_const_mul, integral_p0_mul_p0_add (sub_pos.mpr hs.2) hs.1, sub_add_cancel]
  have hint : Integrable (fun sz : ℝ × Space d ↦
      K * (p0 (t - sz.1) (x - sz.2) * p0 sz.1 (sz.2 - y))) (μt.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hz_ev s hs).1, ?_⟩
    refine (integrable_const (K * p0 t (x - y))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ((hz_ev s hs).2).symm
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint.norm,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hz_ev s hs).2,
    integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]

private theorem duhamel_inner_dysonSemigroup
    (V : C₀(Space d, ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V z| ≤ M)
    (f g : Lp ℝ 2 (volume : Measure (Space d))) {t : ℝ} (ht : 0 < t) :
    ⟪g, (dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM).realOperator t f⟫_ℝ =
      ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ +
        ∫ s in Ioo (0 : ℝ) t, ⟪g, (freeHeatSemigroup d).realOperator ((t - s) / 2)
          (mulC0L2CLM V ((dysonSemigroup (v := fun z ↦ V z)
            V.continuous.measurable hM hvM).realOperator s f))⟫_ℝ := by
  let v : Space d → ℝ := fun z ↦ V z
  have hv : Measurable v := V.continuous.measurable
  let S := dysonSemigroup (v := v) hv hM hvM
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) t)
  let G : (ℝ × Space d) → (Space d × Space d) → ℝ := fun sz xy ↦
    (p0 (t - sz.1) (xy.1 - sz.2) * g xy.1) * (v sz.2 * (dysonKernel v sz.1 sz.2 xy.2 * f xy.2))
  have hae_s1 : ∀ᵐ sz : ℝ × Space d ∂(μt.prod (volume : Measure (Space d))),
      sz.1 ∈ Ioo (0 : ℝ) t := by
    rw [ae_iff, show {sz : ℝ × Space d | sz.1 ∉ Ioo (0 : ℝ) t} =
      (Ioo (0 : ℝ) t)ᶜ ×ˢ (univ : Set (Space d)) by ext sz; simp, Measure.prod_prod]
    simp [μt]
  have hae_s : ∀ᵐ q ∂((μt.prod (volume : Measure (Space d))).prod
      ((volume : Measure (Space d)).prod (volume : Measure (Space d)))),
      q.1.1 ∈ Ioo (0 : ℝ) t := by
    rw [ae_iff, show {q : (ℝ × Space d) × (Space d × Space d) | q.1.1 ∉ Ioo (0 : ℝ) t} =
      ((Ioo (0 : ℝ) t)ᶜ ×ˢ (univ : Set (Space d))) ×ˢ (univ : Set (Space d × Space d)) by
      ext q; simp, Measure.prod_prod, Measure.prod_prod]
    simp [μt]
  have hg_q : AEStronglyMeasurable (fun q : (ℝ × Space d) × (Space d × Space d) ↦ g q.2.1)
      ((μt.prod (volume : Measure (Space d))).prod ((volume : Measure (Space d)).prod volume)) := by
    have h1 : AEStronglyMeasurable (fun xy : Space d × Space d ↦ g xy.1)
        ((volume : Measure (Space d)).prod volume) := (Lp.aestronglyMeasurable g).comp_fst
    exact h1.comp_snd
  have hf_q : AEStronglyMeasurable (fun q : (ℝ × Space d) × (Space d × Space d) ↦ f q.2.2)
      ((μt.prod (volume : Measure (Space d))).prod ((volume : Measure (Space d)).prod volume)) := by
    have h1 : AEStronglyMeasurable (fun xy : Space d × Space d ↦ f xy.2)
        ((volume : Measure (Space d)).prod volume) := (Lp.aestronglyMeasurable f).comp_snd
    exact h1.comp_snd
  have hG_aesm : AEStronglyMeasurable (Function.uncurry G)
      ((μt.prod (volume : Measure (Space d))).prod ((volume : Measure (Space d)).prod volume)) :=
    (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
      (measurable_snd.fst.sub measurable_fst.snd))).aestronglyMeasurable).mul hg_q).mul
      ((hv.comp measurable_fst.snd).aestronglyMeasurable.mul
        ((aestronglyMeasurable_dysonKernel_of_pos hv
          (f := fun q : (ℝ × Space d) × (Space d × Space d) ↦ (q.1.1, q.1.2, q.2.2))
          (by fun_prop) (hae_s.mono fun _ h ↦ h.1)).mul hf_q))
  let C : ℝ := M * Real.exp (M * t) / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let B : (ℝ × Space d) × (Space d × Space d) → ℝ := fun q ↦
    (C * (g q.2.1 ^ 2 + f q.2.2 ^ 2)) * (p0 (t - q.1.1) (q.2.1 - q.1.2) * p0 q.1.1 (q.1.2 - q.2.2))
  have hB_int : Integrable B
      ((μt.prod (volume : Measure (Space d))).prod ((volume : Measure (Space d)).prod volume)) := by
    have hB_aesm : AEStronglyMeasurable B ((μt.prod (volume : Measure (Space d))).prod
        ((volume : Measure (Space d)).prod volume)) :=
      (((hg_q.pow 2).add (hf_q.pow 2)).const_mul C).mul
        ((measurable_p0_pair.comp ((measurable_const.sub measurable_fst.fst).prodMk
          (measurable_snd.fst.sub measurable_fst.snd))).mul
          (measurable_p0_pair.comp (measurable_fst.fst.prodMk
            (measurable_fst.snd.sub measurable_snd.snd)))).aestronglyMeasurable
    rw [integrable_prod_iff' hB_aesm]
    refine ⟨ae_of_all _ fun xy ↦
      (integrable_Ioo_p0_mul_p0
        (mul_nonneg hC (add_nonneg (sq_nonneg (g xy.1)) (sq_nonneg (f xy.2)))) xy.1 xy.2).1, ?_⟩
    refine ((integrable_p0_mul_sq_add_sq ht C g f).const_mul
      (volume (Ioo (0 : ℝ) t)).toReal).congr (ae_of_all _ fun xy ↦ ?_)
    dsimp only [B]
    rw [(integrable_Ioo_p0_mul_p0
      (mul_nonneg hC (add_nonneg (sq_nonneg (g xy.1)) (sq_nonneg (f xy.2)))) xy.1 xy.2).2]; ring
  have hG_int : Integrable (Function.uncurry G)
      ((μt.prod (volume : Measure (Space d))).prod ((volume : Measure (Space d)).prod volume)) := by
    refine hB_int.mono' hG_aesm ?_
    filter_upwards [hae_s] with q hq
    dsimp only [Function.uncurry, G, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (p0_pos (sub_pos.mpr hq.2) _)]
    have hker : |dysonKernel v q.1.1 q.1.2 q.2.2| ≤ Real.exp (M * t) * p0 q.1.1 (q.1.2 - q.2.2) :=
      (abs_dysonKernel_le_exp_mul_p0 hv hM hvM hq.1 q.1.2 q.2.2).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.2.le hM)) (p0_pos hq.1 _).le)
    have ham : |g q.2.1| * |f q.2.2| ≤ (g q.2.1 ^ 2 + f q.2.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|g q.2.1| - |f q.2.2|), sq_abs (g q.2.1), sq_abs (f q.2.2)]
    have hVker : |v q.1.2| * |dysonKernel v q.1.1 q.1.2 q.2.2| ≤
        M * Real.exp (M * t) * p0 q.1.1 (q.1.2 - q.2.2) := by
      linarith [mul_le_mul (hvM q.1.2) hker (abs_nonneg _) hM,
        show M * (Real.exp (M * t) * p0 q.1.1 (q.1.2 - q.2.2)) =
          M * Real.exp (M * t) * p0 q.1.1 (q.1.2 - q.2.2) by ring]
    have hall := mul_le_mul
      (mul_le_mul_of_nonneg_left ham (p0_pos (sub_pos.mpr hq.2) (q.2.1 - q.1.2)).le)
      hVker (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (p0_pos (sub_pos.mpr hq.2) (q.2.1 - q.1.2)).le
        (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)))
    dsimp only [C]
    linarith [hall, show p0 (t - q.1.1) (q.2.1 - q.1.2) * |g q.2.1| *
        (|v q.1.2| * (|dysonKernel v q.1.1 q.1.2 q.2.2| * |f q.2.2|)) =
        (p0 (t - q.1.1) (q.2.1 - q.1.2) * (|g q.2.1| * |f q.2.2|)) *
          (|v q.1.2| * |dysonKernel v q.1.1 q.1.2 q.2.2|) by ring,
      show p0 (t - q.1.1) (q.2.1 - q.1.2) * ((g q.2.1 ^ 2 + f q.2.2 ^ 2) / 2) *
        (M * Real.exp (M * t) * p0 q.1.1 (q.1.2 - q.2.2)) =
        (M * Real.exp (M * t) / 2 * (g q.2.1 ^ 2 + f q.2.2 ^ 2)) *
          (p0 (t - q.1.1) (q.2.1 - q.1.2) * p0 q.1.1 (q.1.2 - q.2.2)) by ring]
  have hlhs_int : (∫ xy, ∫ sz, G sz xy ∂(μt.prod (volume : Measure (Space d)))
        ∂((volume : Measure (Space d)).prod volume)) =
      ⟪g, S.realOperator t f⟫_ℝ - ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ := by
    have hsz_xy : ∀ xy : Space d × Space d,
        (∫ sz, G sz xy ∂(μt.prod (volume : Measure (Space d)))) =
          g xy.1 * ((dysonKernel v t xy.1 xy.2 - p0 t (xy.1 - xy.2)) * f xy.2) := fun xy ↦ by
      have hcore_aesm : AEStronglyMeasurable (fun sz : ℝ × Space d ↦
          p0 (t - sz.1) (xy.1 - sz.2) * v sz.2 * dysonKernel v sz.1 sz.2 xy.2)
          (μt.prod (volume : Measure (Space d))) :=
        (((measurable_p0_pair.comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).mul
          (hv.comp measurable_snd)).aestronglyMeasurable).mul
          (aestronglyMeasurable_dysonKernel_of_pos hv
            (f := fun sz : ℝ × Space d ↦ (sz.1, sz.2, xy.2)) (by fun_prop)
            (hae_s1.mono fun _ h ↦ h.1))
      have hcore_int : Integrable (fun sz : ℝ × Space d ↦
          p0 (t - sz.1) (xy.1 - sz.2) * v sz.2 * dysonKernel v sz.1 sz.2 xy.2)
          (μt.prod (volume : Measure (Space d))) := by
        refine (integrable_Ioo_p0_mul_p0 (mul_nonneg hM (Real.exp_nonneg (M * t)))
          xy.1 xy.2).1.mono' hcore_aesm ?_
        filter_upwards [hae_s1] with sz hsz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (p0_pos (sub_pos.mpr hsz.2) _)]
        have hk := (abs_dysonKernel_le_exp_mul_p0 hv hM hvM hsz.1 sz.2 xy.2).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsz.2.le hM)) (p0_pos hsz.1 _).le)
        have h12 := mul_le_mul
          (mul_le_mul_of_nonneg_left (hvM sz.2) (p0_pos (sub_pos.mpr hsz.2) (xy.1 - sz.2)).le)
          hk (abs_nonneg _) (mul_nonneg (p0_pos (sub_pos.mpr hsz.2) (xy.1 - sz.2)).le hM)
        linarith [h12, show p0 (t - sz.1) (xy.1 - sz.2) * M *
          (Real.exp (M * t) * p0 sz.1 (sz.2 - xy.2)) =
          (M * Real.exp (M * t)) * (p0 (t - sz.1) (xy.1 - sz.2) * p0 sz.1 (sz.2 - xy.2)) by ring]
      rw [show (fun sz ↦ G sz xy) = fun sz ↦ (g xy.1 * f xy.2) *
          (p0 (t - sz.1) (xy.1 - sz.2) * v sz.2 * dysonKernel v sz.1 sz.2 xy.2) by
        ext sz; dsimp only [G]; ring, integral_const_mul, integral_prod _ hcore_int]
      have hduh := dysonKernel_eq_p0_add_duhamel hv hM hvM ht xy.1 xy.2
      rw [intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hduh
      have hduh' : (∫ s in Ioo (0 : ℝ) t, ∫ z,
          p0 (t - s) (xy.1 - z) * v z * dysonKernel v s z xy.2) =
          dysonKernel v t xy.1 xy.2 - p0 t (xy.1 - xy.2) := by linarith
      dsimp only [μt]; rw [hduh']; ring
    simp_rw [hsz_xy]
    have hpV := integrable_dysonKernel_mul_pair hv hM hvM ht g f
    have hp0 := integrable_dysonKernel_mul_pair (v := fun _ ↦ (0 : ℝ)) measurable_const
      le_rfl (fun _ ↦ by simp) ht g f
    have hsplit : (fun xy : Space d × Space d ↦
        g xy.1 * ((dysonKernel v t xy.1 xy.2 - p0 t (xy.1 - xy.2)) * f xy.2)) =
        fun xy ↦ dysonKernel v t xy.1 xy.2 * f xy.2 * g xy.1 -
          dysonKernel (fun _ ↦ (0 : ℝ)) t xy.1 xy.2 * f xy.2 * g xy.1 := by
      ext xy; rw [dysonKernel_const (0 : ℝ) ht, zero_mul, Real.exp_zero, one_mul]; ring
    have hd0 : ∀ (u : ℝ) (hu : 0 < u), u = t →
        dysonOp (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp) u hu f =
          dysonOp (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl (fun _ ↦ by simp) t ht f := by
      rintro u hu rfl; rfl
    rw [hsplit, integral_sub hpV hp0, integral_prod _ hpV, integral_prod _ hp0,
      show S = dysonSemigroup hv hM hvM by rfl, dysonSemigroup_realOperator_of_pos hv hM hvM ht,
      heatSemigroup_realOperator_eq_dysonOp_zero (half_pos ht) f, hd0 _ _ (by ring),
      L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [dysonOp_ae_eq hv hM hvM ht f] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
    · refine integral_congr_ae ?_
      filter_upwards [dysonOp_ae_eq (v := fun _ ↦ (0 : ℝ)) measurable_const le_rfl
        (fun _ ↦ by simp) ht f] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
  have hrhs_int : (∫ sz, ∫ xy, G sz xy ∂((volume : Measure (Space d)).prod volume)
        ∂(μt.prod (volume : Measure (Space d)))) =
      ∫ s in Ioo (0 : ℝ) t, ⟪g, (freeHeatSemigroup d).realOperator ((t - s) / 2)
        (mulC0L2CLM V (S.realOperator s f))⟫_ℝ := by
    have hxy_prod : ∀ sz : ℝ × Space d, (∫ xy, G sz xy
        ∂((volume : Measure (Space d)).prod volume)) =
        (∫ x, p0 (t - sz.1) (x - sz.2) * g x) *
          (v sz.2 * ∫ y, dysonKernel v sz.1 sz.2 y * f y) := fun sz ↦ by
      rw [integral_prod_mul (μ := (volume : Measure (Space d))) (ν := volume)
        (fun x ↦ p0 (t - sz.1) (x - sz.2) * g x)
        (fun y ↦ v sz.2 * (dysonKernel v sz.1 sz.2 y * f y)), integral_const_mul]
    rw [integral_prod (fun sz ↦ ∫ xy, G sz xy ∂((volume : Measure (Space d)).prod volume))
      hG_int.integral_prod_left]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp_rw [hxy_prod]
    have hae_g : ((freeHeatSemigroup d).realOperator ((t - s) / 2) g : Space d → ℝ) =ᵐ[volume]
        fun z ↦ ∫ x, p0 (t - s) (x - z) * g x := by
      filter_upwards [freeHeatSemigroup_half_ae_eq (sub_pos.mpr hs.2) g] with z hz
      rw [hz]; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [p0_sub_comm])
    have hae_mulV : (mulC0L2CLM V (S.realOperator s f) : Space d → ℝ) =ᵐ[volume]
        fun z ↦ v z * ∫ y, dysonKernel v s z y * f y := by
      have hS_ae : (S.realOperator s f : Space d → ℝ) =ᵐ[volume]
          fun z ↦ ∫ y, dysonKernel v s z y * f y := by
        rw [show S = dysonSemigroup hv hM hvM by rfl,
          dysonSemigroup_realOperator_of_pos hv hM hvM hs.1]
        exact dysonOp_ae_eq hv hM hvM hs.1 f
      filter_upwards [mulC0L2CLM_ae V (S.realOperator s f), hS_ae] with z hz1 hz2
      rw [hz1, hz2]
    rw [← inner_heatSemigroup_realOperator (half_pos (sub_pos.mpr hs.2)).le g
        (mulC0L2CLM V (S.realOperator s f)), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_g, hae_mulV] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, conj_trivial, mul_comm]
  linarith [integral_integral_swap hG_int, hlhs_int, hrhs_int]

private theorem laplace_triangle_fubini {M Λ A : ℝ} (hM : 0 ≤ M) (hMΛ : M < Λ)
    {ψ : ℝ → ℝ → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_le : ∀ {u s : ℝ}, 0 ≤ u → 0 ≤ s → |ψ u s| ≤ A * Real.exp (M * s)) :
    IntegrableOn
      (fun t ↦ Real.exp (-(Λ * t)) * ∫ s in Ioo (0 : ℝ) t, ψ ((t - s) / 2) s) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-(Λ * t)) * ∫ s in Ioo (0 : ℝ) t, ψ ((t - s) / 2) s) =
      ∫ u in Ioi (0 : ℝ), 2 * (Real.exp (-(2 * Λ * u)) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(Λ * s)) * ψ u s) := by
  have hΛ : 0 < Λ := hM.trans_lt hMΛ
  let T : Set (ℝ × ℝ) := {ts | 0 < ts.2 ∧ ts.2 < ts.1}
  have hT_meas : MeasurableSet T :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst)).measurableSet
  let Φ : ℝ × ℝ → ℝ := T.indicator
    (fun ts ↦ Real.exp (-(Λ * ts.1)) * ψ ((ts.1 - ts.2) / 2) ts.2)
  have hΦ_meas : Measurable Φ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable.mul
      (hψ_cont.comp (by fun_prop : Continuous fun ts : ℝ × ℝ ↦ ((ts.1 - ts.2) / 2, ts.2)
        )).measurable).indicator hT_meas
  have hΦ_int : Integrable Φ ((volume : Measure ℝ).prod volume) := by
    rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
    set K : ℝ := ∫ r in Ioi (0 : ℝ), Real.exp (-Λ * r)
    have ht_for_s : ∀ s : ℝ, Integrable (fun t ↦ Φ (t, s)) volume ∧
        (∫ t, ‖Φ (t, s)‖) ≤
          (Ioi (0 : ℝ)).indicator (fun s ↦ K * A * Real.exp (-(Λ - M) * s)) s := fun s ↦ by
      by_cases hs : 0 < s
      · have hmaj : Integrable (fun t ↦ (Ioi s).indicator
            (fun t ↦ (A * Real.exp (M * s)) * Real.exp (-Λ * t)) t) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr
            ((TauCeti.integrableOn_exp_mul_Ioi_iff.mpr (neg_lt_zero.mpr hΛ)).const_mul _)
        have hpt : ∀ t, ‖Φ (t, s)‖ ≤ (Ioi s).indicator
            (fun t ↦ (A * Real.exp (M * s)) * Real.exp (-Λ * t)) t := fun t ↦ by
          by_cases hst : s < t
          · rw [show Φ (t, s) = _ from indicator_of_mem (⟨hs, hst⟩ : (t, s) ∈ T) _,
              indicator_of_mem (mem_Ioi.mpr hst), Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _), show -(Λ * t) = -Λ * t by ring]
            linarith [mul_le_mul_of_nonneg_left
              (hψ_le (half_pos (sub_pos.mpr hst)).le hs.le) (Real.exp_nonneg (-Λ * t))]
          · rw [show Φ (t, s) = 0 from indicator_of_notMem (fun (h : (t, s) ∈ T) ↦ hst h.2) _,
              indicator_of_notMem (show t ∉ Ioi s from hst), norm_zero]
        have hΦs_int := hmaj.mono'
          (hΦ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ hpt)
        refine ⟨hΦs_int, ?_⟩
        rw [indicator_of_mem (mem_Ioi.mpr hs)]
        refine (integral_mono hΦs_int.norm hmaj hpt).trans_eq ?_
        rw [← integral_add_right_eq_self (fun t ↦ (Ioi s).indicator
            (fun t ↦ (A * Real.exp (M * s)) * Real.exp (-Λ * t)) t) s,
          show (fun r ↦ (Ioi s).indicator
              (fun t ↦ (A * Real.exp (M * s)) * Real.exp (-Λ * t)) (r + s)) =
            fun r ↦ (A * Real.exp (-(Λ - M) * s)) *
              (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-Λ * r)) r by
            ext r; by_cases hr : 0 < r
            · rw [indicator_of_mem (mem_Ioi.mpr (by linarith) : r + s ∈ Ioi s),
                indicator_of_mem (mem_Ioi.mpr hr),
                show -Λ * (r + s) = -Λ * r + -Λ * s by ring, Real.exp_add,
                show -(Λ - M) * s = M * s + -Λ * s by ring, Real.exp_add]; ring
            · rw [indicator_of_notMem (fun h ↦ hr (by linarith [mem_Ioi.mp h]) : r + s ∉ Ioi s),
                indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), mul_zero],
          integral_const_mul, integral_indicator measurableSet_Ioi]
        dsimp only [K]; ring
      · have hpt0 : ∀ t, Φ (t, s) = 0 := fun t ↦
          indicator_of_notMem (fun (h : (t, s) ∈ T) ↦ hs h.1) _
        simp only [hpt0, norm_zero, integral_zero,
          indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
        exact ⟨integrable_zero _ _ _, le_rfl⟩
    refine ⟨ae_of_all _ fun s ↦ (ht_for_s s).1, ?_⟩
    have hs_maj : Integrable (fun s ↦ (Ioi (0 : ℝ)).indicator
        (fun s ↦ K * A * Real.exp (-(Λ - M) * s)) s) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr ((TauCeti.integrableOn_exp_mul_Ioi_iff.mpr
        (neg_lt_zero.mpr (sub_pos.mpr hMΛ))).const_mul _)
    exact hs_maj.mono' hΦ_meas.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (ht_for_s s).2)
  have hsec_t : (fun t ↦ ∫ s, Φ (t, s)) = (Ioi (0 : ℝ)).indicator
      (fun t ↦ Real.exp (-(Λ * t)) * ∫ s in Ioo (0 : ℝ) t, ψ ((t - s) / 2) s) := by
    ext t; by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht), show (fun s ↦ Φ (t, s)) =
          (Ioo (0 : ℝ) t).indicator (fun s ↦ Real.exp (-(Λ * t)) * ψ ((t - s) / 2) s) by
        ext s; by_cases hs : s ∈ Ioo (0 : ℝ) t
        · rw [show Φ (t, s) = _ from indicator_of_mem (⟨hs.1, hs.2⟩ : (t, s) ∈ T) _,
            indicator_of_mem hs]
        · rw [show Φ (t, s) = 0 from indicator_of_notMem (fun (h : (t, s) ∈ T) ↦ hs ⟨h.1, h.2⟩) _,
            indicator_of_notMem hs],
        integral_indicator measurableSet_Ioo, integral_const_mul]
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        show (fun s ↦ Φ (t, s)) = fun _ ↦ 0 by
          ext s; exact indicator_of_notMem (fun (h : (t, s) ∈ T) ↦ ht (h.1.trans h.2)) _,
        integral_zero]
  have hint_t : Integrable (fun t ↦ ∫ s, Φ (t, s)) volume := hΦ_int.integral_prod_left
  rw [hsec_t] at hint_t
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hint_t, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, ← hsec_t, ← integral_prod _ hΦ_int,
    integral_prod_symm _ hΦ_int]
  have hsec_s : (fun s ↦ ∫ t, Φ (t, s)) = (Ioi (0 : ℝ)).indicator
      (fun s ↦ 2 * ∫ u in Ioi (0 : ℝ),
        Real.exp (-(2 * Λ * u)) * Real.exp (-(Λ * s)) * ψ u s) := by
    ext s; by_cases hs : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr hs),
        ← integral_add_right_eq_self (fun t ↦ Φ (t, s)) s]
      have hsc := Measure.integral_comp_mul_left (fun r ↦ Φ (r + s, s)) (2 : ℝ)
      simp only [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] at hsc
      rw [show (∫ r, Φ (r + s, s)) = 2 * ∫ u, Φ (2 * u + s, s) by linarith]; congr 1
      rw [show (fun u ↦ Φ (2 * u + s, s)) = (Ioi (0 : ℝ)).indicator
          (fun u ↦ Real.exp (-(2 * Λ * u)) * Real.exp (-(Λ * s)) * ψ u s) by
        ext u; by_cases hu : 0 < u
        · rw [show Φ (2 * u + s, s) = _ from
              indicator_of_mem (⟨hs, by linarith⟩ : (2 * u + s, s) ∈ T) _,
            indicator_of_mem (mem_Ioi.mpr hu), show (2 * u + s - s) / 2 = u by ring,
            show -(Λ * (2 * u + s)) = -(2 * Λ * u) + -(Λ * s) by ring, Real.exp_add]
        · rw [show Φ (2 * u + s, s) = 0 from
              indicator_of_notMem (fun (h : (2 * u + s, s) ∈ T) ↦ hu (by linarith [h.2])) _,
            indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)],
        integral_indicator measurableSet_Ioi]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
        show (fun t ↦ Φ (t, s)) = fun _ ↦ 0 by
          ext t; exact indicator_of_notMem (fun (h : (t, s) ∈ T) ↦ hs h.1) _,
        integral_zero]
  rw [hsec_s, integral_indicator measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (integral_const_mul _ _).symm]
  let μpos := (volume : Measure ℝ).restrict (Ioi 0)
  have hsu_int : Integrable (fun su : ℝ × ℝ ↦
      2 * (Real.exp (-(2 * Λ * su.2)) * Real.exp (-(Λ * su.1)) * ψ su.2 su.1))
      (μpos.prod μpos) := by
    have hm_su : Continuous fun su : ℝ × ℝ ↦
        2 * (Real.exp (-(2 * Λ * su.2)) * Real.exp (-(Λ * su.1)) * ψ su.2 su.1) :=
      continuous_const.mul (((Real.continuous_exp.comp
        (continuous_const.mul continuous_snd).neg).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg)).mul
        (hψ_cont.comp continuous_swap))
    have h1 : Integrable (fun s : ℝ ↦ Real.exp (-(Λ - M) * s)) μpos :=
      TauCeti.integrableOn_exp_mul_Ioi_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr hMΛ))
    have h2 : Integrable (fun u : ℝ ↦ (2 * A) * Real.exp (-2 * Λ * u)) μpos :=
      (TauCeti.integrableOn_exp_mul_Ioi_iff.mpr (by linarith)).const_mul _
    refine (h1.mul_prod h2).mono' hm_su.aestronglyMeasurable ?_
    have hnull : μpos (Ioi (0 : ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
    have hu_null : (μpos.prod μpos)
        (((Ioi (0 : ℝ))ᶜ ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ (Ioi (0 : ℝ))ᶜ)) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, hnull, zero_mul])
        (by rw [Measure.prod_prod, hnull, mul_zero])
    have hae_su : ∀ᵐ su : ℝ × ℝ ∂(μpos.prod μpos), 0 < su.1 ∧ 0 < su.2 := by
      rw [ae_iff]; refine measure_mono_null (fun su hsu ↦ ?_) hu_null
      change ¬(0 < su.1 ∧ 0 < su.2) at hsu
      simp only [mem_union, mem_prod, mem_compl_iff, mem_Ioi, mem_univ, and_true, true_and]; tauto
    filter_upwards [hae_su] with su hsu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hbd := mul_le_mul_of_nonneg_left (hψ_le hsu.2.le hsu.1.le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (mul_nonneg (Real.exp_nonneg (-(2 * Λ * su.2))) (Real.exp_nonneg (-(Λ * su.1)))))
    have hexp_eq : 2 * (Real.exp (-(2 * Λ * su.2)) * Real.exp (-(Λ * su.1))) *
        (A * Real.exp (M * su.1)) =
        Real.exp (-(Λ - M) * su.1) * ((2 * A) * Real.exp (-2 * Λ * su.2)) := by
      rw [show -(Λ - M) * su.1 = -(Λ * su.1) + M * su.1 by ring, Real.exp_add,
        show -2 * Λ * su.2 = -(2 * Λ * su.2) by ring]; ring
    linarith [hbd, hexp_eq]
  rw [integral_integral_swap hsu_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show (fun s : ℝ ↦ 2 * (Real.exp (-(2 * Λ * u)) * Real.exp (-(Λ * s)) * ψ u s)) =
      fun s ↦ (2 * Real.exp (-(2 * Λ * u))) * (Real.exp (-(Λ * s)) * ψ u s) by ext s; ring,
    integral_const_mul, mul_assoc]

private theorem resolvent_dysonSemigroup_eq (V : C₀(Space d, ℝ)) {M Λ : ℝ} (hM : 0 ≤ M)
    (hvM : ∀ z, |V z| ≤ M) (hMΛ : M < Λ) (f : Lp ℝ 2 (volume : Measure (Space d))) :
    (dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM).resolvent
      (hasGrowthBound_dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM) Λ hMΛ f =
      (2 : ℝ) • (freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup (2 * Λ)
        (by linarith) (f + mulC0L2CLM V ((dysonSemigroup (v := fun z ↦ V z)
          V.continuous.measurable hM hvM).resolvent (hasGrowthBound_dysonSemigroup
          (v := fun z ↦ V z) V.continuous.measurable hM hvM) Λ hMΛ f)) := by
  let S := dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM
  let hb := hasGrowthBound_dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM
  let Rf := S.resolvent hb Λ hMΛ f
  have h2Λ : 0 < 2 * Λ := by linarith [hM.trans_lt hMΛ]
  let R0 := (freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ
  refine ext_inner_left ℝ fun g ↦ ?_
  let ψ : ℝ → ℝ → ℝ := fun u s ↦
    ⟪g, (freeHeatSemigroup d).realOperator u (mulC0L2CLM V (S.realOperator s f))⟫_ℝ
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have hv_cont : Continuous fun p : ℝ × ℝ ↦ mulC0L2CLM V (S.realOperator p.2 f) :=
      (mulC0L2CLM V).continuous.comp ((S.continuous_realOperator_apply f).comp continuous_snd)
    exact (innerSL ℝ g).continuous.comp (continuousOn_univ.mp
      ((freeHeatSemigroup d).continuousOn_realOperator_apply
        continuous_fst.continuousOn hv_cont.continuousOn))
  have hψ_le : ∀ {u s : ℝ}, 0 ≤ u → 0 ≤ s → |ψ u s| ≤ (‖g‖ * M * ‖f‖) * Real.exp (M * s) := by
    intro u s hu hs; dsimp only [ψ]
    have h1 := (((freeHeatSemigroup d).realOperator u).le_opNorm
      (mulC0L2CLM V (S.realOperator s f))).trans (mul_le_mul_of_nonneg_right
        ((hasGrowthBound_freeHeatSemigroup (d := d)).bound u hu) (norm_nonneg _))
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul] at h1
    have h2 := (norm_mulC0L2CLM_le V hM hvM (S.realOperator s f)).trans (mul_le_mul_of_nonneg_left
      ((S.realOperator s).le_opNorm f |>.trans
        (mul_le_mul_of_nonneg_right (hb.bound s hs) (norm_nonneg _))) hM)
    have hH0_le : ‖(freeHeatSemigroup d).realOperator u (mulC0L2CLM V (S.realOperator s f))‖ ≤
        M * ‖f‖ * Real.exp (M * s) := by
      linarith [h1, h2, show M * (1 * Real.exp (M * s) * ‖f‖) = M * ‖f‖ * Real.exp (M * s) by ring]
    exact (abs_real_inner_le_norm g _).trans (by
      linarith [mul_le_mul_of_nonneg_left hH0_le (norm_nonneg g),
        show ‖g‖ * (M * ‖f‖ * Real.exp (M * s)) = (‖g‖ * M * ‖f‖) * Real.exp (M * s) by ring])
  have hI1 : IntegrableOn
        (fun t ↦ Real.exp (-(Λ * t)) * ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ)
        (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ),
        Real.exp (-(Λ * t)) * ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ) =
        2 * ⟪g, R0 f⟫_ℝ := by
    let φ₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator
      (fun t ↦ Real.exp (-(Λ * t)) * ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ)
    have hφ₁_2u : (fun u ↦ φ₁ (2 * u)) = (Ioi (0 : ℝ)).indicator (fun u ↦ (innerSL ℝ g)
        (Real.exp (-(2 * Λ * u)) • (freeHeatSemigroup d).realOperator u f)) := by
      ext u; by_cases hu : 0 < u
      · rw [show φ₁ (2 * u) = _ from indicator_of_mem (mem_Ioi.mpr (by linarith) : 2 * u ∈ Ioi 0) _,
          indicator_of_mem (mem_Ioi.mpr hu), innerSL_apply_apply, inner_smul_right,
          show 2 * u / 2 = u by ring, show Λ * (2 * u) = 2 * Λ * u by ring]
      · rw [show φ₁ (2 * u) = 0 from indicator_of_notMem
            (fun h ↦ hu (by linarith [mem_Ioi.mp h]) : 2 * u ∉ Ioi (0 : ℝ)) _,
          indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
    have h2u_int : Integrable (fun u ↦ φ₁ (2 * u)) volume := hφ₁_2u ▸
      (integrable_indicator_iff measurableSet_Ioi).mpr ((innerSL ℝ g).integrable_comp
        ((freeHeatSemigroup d).integrableOn_resolvent_integrand
          hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ f))
    have hφ₁_int : Integrable φ₁ volume := by
      simpa [φ₁, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] using
        h2u_int.comp_mul_left' (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hφ₁_int, ?_⟩
    rw [← integral_indicator measurableSet_Ioi]
    have hscale := Measure.integral_comp_mul_left φ₁ (2 : ℝ)
    simp only [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] at hscale
    rw [show (∫ t, φ₁ t) = 2 * ∫ u, φ₁ (2 * u) by linarith]; congr 1
    rw [hφ₁_2u, integral_indicator measurableSet_Ioi]
    exact ((innerSL ℝ g).integral_comp_comm ((freeHeatSemigroup d).integrableOn_resolvent_integrand
      hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ f)).trans (by
      rw [← (freeHeatSemigroup d).resolvent_apply hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ f,
        innerSL_apply_apply])
  obtain ⟨hI2_int, hI2_eq⟩ := laplace_triangle_fubini hM hMΛ hψ_cont hψ_le
  have hI2_rhs : (∫ u in Ioi (0 : ℝ), 2 * (Real.exp (-(2 * Λ * u)) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(Λ * s)) * ψ u s)) =
      2 * ⟪g, R0 (mulC0L2CLM V Rf)⟫_ℝ := by
    have hu_ev : ∀ u ∈ Ioi (0 : ℝ),
        2 * (Real.exp (-(2 * Λ * u)) * ∫ s in Ioi (0 : ℝ), Real.exp (-(Λ * s)) * ψ u s) =
          2 * (innerSL ℝ g)
            (Real.exp (-(2 * Λ * u)) • (freeHeatSemigroup d).realOperator u (mulC0L2CLM V Rf)) := by
      intro u _
      let L_u := (innerSL ℝ g).comp (((freeHeatSemigroup d).realOperator u).comp (mulC0L2CLM V))
      have hs_eq : (∫ s in Ioi (0 : ℝ), Real.exp (-(Λ * s)) * ψ u s) = L_u Rf := by
        rw [show (fun s : ℝ ↦ Real.exp (-(Λ * s)) * ψ u s) =
            fun s ↦ L_u (Real.exp (-(Λ * s)) • S.realOperator s f) by
          ext s; simp only [L_u, ψ, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
            smul_eq_mul]]
        exact (L_u.integral_comp_comm (S.integrableOn_resolvent_integrand hb Λ hMΛ f)).trans
          (congrArg L_u (S.resolvent_apply hb Λ hMΛ f).symm)
      rw [hs_eq]
      simp only [L_u, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_smul_right]
    rw [setIntegral_congr_fun measurableSet_Ioi hu_ev, integral_const_mul]; congr 1
    exact ((innerSL ℝ g).integral_comp_comm ((freeHeatSemigroup d).integrableOn_resolvent_integrand
      hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ (mulC0L2CLM V Rf))).trans (by
      rw [← (freeHeatSemigroup d).resolvent_apply hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ
        (mulC0L2CLM V Rf), innerSL_apply_apply])
  have hRf_lhs : ⟪g, Rf⟫_ℝ = ∫ t in Ioi (0 : ℝ),
      (Real.exp (-(Λ * t)) * ⟪g, (freeHeatSemigroup d).realOperator (t / 2) f⟫_ℝ +
        Real.exp (-(Λ * t)) * ∫ s in Ioo (0 : ℝ) t, ψ ((t - s) / 2) s) := by
    rw [show ⟪g, Rf⟫_ℝ = (innerSL ℝ g) (S.resolvent hb Λ hMΛ f) by rfl,
      S.resolvent_apply hb Λ hMΛ f,
      ← (innerSL ℝ g).integral_comp_comm (S.integrableOn_resolvent_integrand hb Λ hMΛ f)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [duhamel_inner_dysonSemigroup V hM hvM f g ht, mul_add]
  rw [hRf_lhs, integral_add hI1.1 hI2_int, hI1.2, hI2_eq, hI2_rhs, map_add, inner_smul_right,
    inner_add_right]; ring

/-- **Laplace–resolvent bridge** (`\label{mpeq}`): for `V ∈ C₀(ℝᵈ, ℝ)` with `|V| ≤ M`, `Λ > M`, and
`f ∈ L²(ℝᵈ)`, the Laplace transform `∫₀^∞ e^{-Λ t} P_t f dt` of `dysonSemigroup` agrees with
`(-Δ + 2Λ - 2V)⁻¹ (2 f)` on `TauCeti.LaplacianH2Space ℝᵈ`. -/
theorem laplace_dysonSemigroup_eq_realSchrodingerCLE_symm
    (V : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M Λ : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V z| ≤ M)
    (hMΛ : M < Λ) (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    castTop.symm ((dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM).resolvent
      (hasGrowthBound_dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM) Λ hMΛ f) =
      TauCeti.LaplacianH2Space.toL2CLM
        ((TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective (by linarith) (-(2 : ℝ) • V)
          (injective_realSchrodingerOp_two_mul_of_lt V hM hvM hMΛ)).symm
          ((2 : ℝ) • castTop.symm f)) := by
  intro castTop
  have h2Λ : 0 < 2 * Λ := by linarith
  let Rf := (dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM).resolvent
    (hasGrowthBound_dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM) Λ hMΛ f
  have hres : Rf = (freeHeatSemigroup d).resolvent hasGrowthBound_freeHeatSemigroup (2 * Λ) h2Λ
      ((2 : ℝ) • (f + mulC0L2CLM V Rf)) := by
    rw [map_smul]; exact resolvent_dysonSemigroup_eq V hM hvM hMΛ f
  let u := (TauCeti.LaplacianH2Space.negLaplacianAddConstCLE h2Λ).symm
    ((castTopL2 d).symm ((2 : ℝ) • (f + mulC0L2CLM V Rf)))
  have hu_L2 : TauCeti.LaplacianH2Space.toL2CLM u = (castTopL2 d).symm Rf := by
    dsimp only [u]
    rw [toL2CLM_negLaplacianAddConstCLE_symm h2Λ ((2 : ℝ) • (f + mulC0L2CLM V Rf)), ← hres]
  have hu_mulV : TauCeti.LaplacianH2Space.mulC0CLM V u =
      (castTopL2 d).symm (mulC0L2CLM V Rf) := by
    rw [TauCeti.LaplacianH2Space.mulC0CLM_apply, hu_L2]
    dsimp only [mulC0L2CLM, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hu_op : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) (-(2 : ℝ) • V) u =
      (2 : ℝ) • (castTopL2 d).symm f := by
    have hneg2 : (-(2 : ℝ) • V : C₀(Space d, ℝ)) = (-2 : ℝ) • V := by ext z; simp
    rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply, hneg2,
      TauCeti.LaplacianH2Space.mulC0CLM_smul, FunLike.coe_smul, Pi.smul_apply, hu_mulV]
    have happly := TauCeti.LaplacianH2Space.negLaplacianAddConstCLE_apply_symm_apply h2Λ
      ((castTopL2 d).symm ((2 : ℝ) • (f + mulC0L2CLM V Rf)))
    dsimp only [u]; rw [happly, map_smul, map_add, neg_smul]; module
  have hu_eq : u = (TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective h2Λ (-(2 : ℝ) • V)
      (injective_realSchrodingerOp_two_mul_of_lt V hM hvM hMΛ)).symm
      ((2 : ℝ) • (castTopL2 d).symm f) := by
    rw [← hu_op, TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_symm_apply_apply]
  change (castTopL2 d).symm Rf = TauCeti.LaplacianH2Space.toL2CLM _
  rw [← hu_eq, hu_L2]

/-- **Eigenfunction semigroup action**: if `u ∈ LaplacianH2Space ℝᵈ` satisfies
`(-Δ - 2V) u = -(2 λ) u` (i.e. `((1/2) Δ + V) u = λ u`), then for `φ := castTop (toL2CLM u)` and
all `t ≥ 0`, `(dysonSemigroup ...).realOperator t φ = e^{λ t} φ`. -/
theorem dysonSemigroup_apply_eigenfunction
    (V : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V z| ≤ M)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (hu : TauCeti.LaplacianH2Space.realSchrodingerOp 0 (-(2 : ℝ) • V) u =
      -(2 * lam) • TauCeti.LaplacianH2Space.toL2CLM u)
    {t : ℝ} (ht : 0 ≤ t) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    let φ := castTop (TauCeti.LaplacianH2Space.toL2CLM u)
    (dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM).realOperator t φ =
      Real.exp (lam * t) • φ := by
  intro castTop φ
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  let S := dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM
  let hb := hasGrowthBound_dysonSemigroup (v := fun z ↦ V z) V.continuous.measurable hM hvM
  let Λ : ℝ := max M |lam| + 1
  have hMΛ : M < Λ := by dsimp only [Λ]; linarith [le_max_left M |lam|]
  have h2Λ : 0 < 2 * Λ := by linarith
  have hu_shift : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) (-(2 : ℝ) • V) u =
      (2 : ℝ) • castTop.symm ((Λ - lam) • φ) := by
    have hshift : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) (-(2 : ℝ) • V) u =
        TauCeti.LaplacianH2Space.realSchrodingerOp 0 (-(2 : ℝ) • V) u +
          (2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u := by
      rw [TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
        TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
        TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
        TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply, zero_smul, add_zero]; abel
    rw [hshift, hu, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; module
  have hres_φ : S.resolvent hb Λ hMΛ ((Λ - lam) • φ) = φ := by
    have hlap := laplace_dysonSemigroup_eq_realSchrodingerCLE_symm V hM hvM hMΛ ((Λ - lam) • φ)
    dsimp only at hlap
    have hu_inv : (TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective h2Λ (-(2 : ℝ) • V)
        (injective_realSchrodingerOp_two_mul_of_lt V hM hvM hMΛ)).symm
        ((2 : ℝ) • castTop.symm ((Λ - lam) • φ)) = u := by
      rw [← hu_shift, TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_symm_apply_apply]
    rw [hu_inv] at hlap
    exact castTop.symm.injective (hlap.trans (castTop.symm_apply_apply _).symm)
  have hφ_dom : φ ∈ S.domain := hres_φ ▸ S.resolvent_mem_domain hb Λ hMΛ ((Λ - lam) • φ)
  have hφ_gen : S.generator ⟨φ, by rw [S.generator_domain]; exact hφ_dom⟩ = lam • φ := by
    have hright := S.resolventRightInv hb Λ hMΛ ((Λ - lam) • φ)
    have hsub_eq : (⟨S.resolvent hb Λ hMΛ ((Λ - lam) • φ), by
        rw [S.generator_domain]; exact S.resolvent_mem_domain hb Λ hMΛ ((Λ - lam) • φ)⟩ :
        S.generator.domain) = ⟨φ, by rw [S.generator_domain]; exact hφ_dom⟩ := Subtype.ext hres_φ
    rw [hsub_eq, hres_φ] at hright
    calc S.generator ⟨φ, by rw [S.generator_domain]; exact hφ_dom⟩
        = Λ • φ - (Λ • φ - S.generator ⟨φ, by rw [S.generator_domain]; exact hφ_dom⟩) := by abel
      _ = Λ • φ - (Λ - lam) • φ := by rw [hright]
      _ = lam • φ := by rw [sub_smul]; abel
  let g_orb : ℝ → Lp ℝ 2 (volume : Measure (Space d)) := fun r ↦
    Real.exp (-(lam * r)) • S.realOperator r φ
  have hg_cont : ContinuousOn g_orb (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply φ)).continuousOn
  have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt g_orb 0 r := fun r hr ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(lam * s))) (-lam * Real.exp (-(lam * r))) r := by
      have h := (Real.hasDerivAt_exp (r * -lam)).comp r (hasDerivAt_mul_const (-lam))
      have heq : (fun s ↦ Real.exp (s * -lam)) = fun s ↦ Real.exp (-(lam * s)) := by
        ext s; congr 1; ring
      rw [show r * -lam = -(lam * r) by ring] at h; rw [← heq]; exact h.congr_deriv (by ring)
    have horb : HasDerivAt (fun s ↦ S.realOperator s φ) (S.realOperator r (lam • φ)) r := by
      have hd1 := (S.realOperator_hasDerivWithinAt_Ici ⟨φ, hφ_dom⟩ hr.1.le).hasDerivAt
        (Ici_mem_nhds hr.1)
      rwa [S.realOperator_generator_map ⟨φ, hφ_dom⟩, hφ_gen] at hd1
    refine (hexp.smul horb).congr_deriv (by rw [map_smul]; module)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le hg_cont hg_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g_orb, mul_zero, neg_zero, Real.exp_zero, one_smul,
    S.realOperator_zero_apply] at hftc
  have heq0 : Real.exp (-(lam * t)) • S.realOperator t φ = φ := sub_eq_zero.mp hftc.symm
  calc S.realOperator t φ
      = Real.exp (lam * t) • (Real.exp (-(lam * t)) • S.realOperator t φ) := by
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (lam * t) • φ := by rw [heq0]

/-- Specialization of `dysonSemigroup_apply_eigenfunction` to `dysonOp` for `t > 0`. -/
theorem dysonOp_apply_eigenfunction
    (V : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V z| ≤ M)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (hu : TauCeti.LaplacianH2Space.realSchrodingerOp 0 (-(2 : ℝ) • V) u =
      -(2 * lam) • TauCeti.LaplacianH2Space.toL2CLM u)
    {t : ℝ} (ht : 0 < t) :
    let castTop := TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    let φ := castTop (TauCeti.LaplacianH2Space.toL2CLM u)
    dysonOp (v := fun z ↦ V z) V.continuous.measurable hM hvM t ht φ =
      Real.exp (lam * t) • φ := by
  intro castTop φ
  rw [← dysonSemigroup_realOperator_of_pos V.continuous.measurable hM hvM ht]
  exact dysonSemigroup_apply_eigenfunction V hM hvM u lam hu ht.le

end L2SemigroupAndResolventBridge

end Papers.arxiv_2106_13307
