module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.DirichletScale
public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.FractionalSobolev.Embedding

import PaperLib.Analysis.PDE.DirichletSemigroup.Domination
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Fractional Sobolev Embeddings for $D^\nu(\Omega)$ and $D^{-\nu}(\Omega)$

Formalizes the fractional Sobolev embeddings of Appendix Lemma 5.3 in Nguyen–Tuan–Yang
(`arXiv:2108.07681v1`) for the Dirichlet Laplacian Hilbert scale spaces $D^\nu(\Omega)$ and
$D^{-\nu}(\Omega)$ on any bounded open subset $\Omega \subset \mathbb{R}^d$, together with the
sharp counterexample refuting the unproved auxiliary inclusion $L^1(B(0,1)) \hookrightarrow$
$D^{-1}(B(0,1))$ claimed at line 607 of the source paper in dimension $d = 2$. All results use
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07681.dScaleToLpQCLM`, `Papers.arxiv_2108_07681.dScaleToLpQCLM_ae`,
  `Papers.arxiv_2108_07681.dScaleToLpQCLM_injective`,
  `Papers.arxiv_2108_07681.lemma6_2_pos`:
  continuous embeddings $D^\nu(\Omega) \hookrightarrow L^p(\Omega)$ for $\nu \ge 0$ and
  $1 \le p \le \frac{2d}{d - 2\nu}$ (when $2\nu < d$) or $1 \le p < \infty$ (when $d \le 2\nu$).
* `Papers.arxiv_2108_07681.lpToDNegScale`,
  `Papers.arxiv_2108_07681.lpToDNegScale_apply_eq_setIntegral`,
  `Papers.arxiv_2108_07681.norm_lpToDNegScale_le`,
  `Papers.arxiv_2108_07681.lpToDNegScale_eq_lpTwoToDNegScale`,
  `Papers.arxiv_2108_07681.lemma6_2_neg`:
  dual continuous embeddings $L^p(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ for $\mu \ge 0$ and
  $p \ge \frac{2d}{d + 2\mu}$ (when $2\mu < d$) or $p > 1$ (when $d \le 2\mu$).
* `Papers.arxiv_2108_07681.disproof_main607_l1_not_embed_dNegOne_2d`:
  disproof of the bounded pairing $L^1(B(0,1)) \hookrightarrow D^{-1}(B(0,1))$ in $\mathbb{R}^2$.
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib TauCeti TauCeti.PDE
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace NNReal Real

/-! ### Section 1: Bessel-Potential Domination for $D^\nu(\Omega)$ ($\nu > 0$) -/

section BesselDomination

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma measurable_besselIntegrand_local (ν : ℝ) :
    Measurable (Function.uncurry fun (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) ↦
      s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z) := by
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 ^ (ν / 2 - 1) * Real.exp (-p.1)) :=
    (measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)
  have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatKernel (p.1 / (2 * π) ^ 2) p.2) := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatKernel (p.1 / (2 * π) ^ 2) p.2) =
        fun p ↦ (4 * π * (p.1 / (2 * π) ^ 2)) ^
          (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
          Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2))) from
      funext fun p ↦ heatKernel_apply _ _]
    have ht : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 / (2 * π) ^ 2) :=
      measurable_fst.div_const _
    exact ((measurable_const.mul ht).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
          (measurable_const.mul ht)))
  exact h1.mul h2

private lemma integrable_besselIntegrand_prod_local {ν : ℝ} (hν : 0 < ν) :
    Integrable (Function.uncurry fun (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) ↦
      s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas := measurable_besselIntegrand_local (d := d) ν
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ‖s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z‖ₑ =
        ENNReal.ofReal (s ^ (ν / 2 - 1) * Real.exp (-s)) := fun s hs ↦ by
    have hs' : 0 < s := hs
    have ht : 0 < s / (2 * π) ^ 2 := by positivity
    have hc : 0 ≤ s ^ (ν / 2 - 1) * Real.exp (-s) := by positivity
    have hcongr : (∫⁻ z : EuclideanSpace ℝ (Fin d),
        ‖s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z‖ₑ) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ENNReal.ofReal (heatKernel (s / (2 * π) ^ 2) z) := lintegral_congr fun z ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg hc (heatKernel_pos ht z).le), ENNReal.ofReal_mul hc]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel ht)
        (.of_forall fun z ↦ (heatKernel_pos ht z).le),
      integral_heatKernel ht, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hγ_int : IntegrableOn (fun s : ℝ ↦ s ^ (ν / 2 - 1) * Real.exp (-s)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (half_pos hν)).congr_fun (fun _ _ ↦ mul_comm _ _)
      measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by have hs' : 0 < s := hs; positivity)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_besselIntegrand_ae {ν : ℝ} (hν : 0 < ν) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
      ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z) =
        ENNReal.ofReal (Real.Gamma (ν / 2) * besselKernel ν z) := by
  have hγ : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  refine (integrable_besselIntegrand_prod_local (d := d) hν).prod_left_ae.mono fun z hz ↦ ?_
  have hz' : Integrable
      (fun s : ℝ ↦ s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z)
      (volume.restrict (Ioi (0 : ℝ))) := hz
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
      have hs' : 0 < s := hs
      have hK := (heatKernel_pos (E := EuclideanSpace ℝ (Fin d))
        (by positivity : 0 < s / (2 * π) ^ 2) z).le
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hz' hnn]
  congr 1; rw [besselKernel_def, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]

private lemma besselPreimage_summable (S : DirichletSpectrum Ω) {ν : ℝ} (u : DScale S ν) :
    Summable fun k ↦ S.kappa k ^ ν * (S.basis.repr u.val k) ^ 2 := by
  have hm := u.mem
  rw [HilbertBasis.memHilbertScale_def] at hm
  exact hm.congr fun k ↦ by rw [show 2 * (ν / 2) = ν by ring]

private lemma besselPreimage_term_sq_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) (k : ℕ) :
    ((1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k) ^ 2 ≤
      ((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ ν * (S.kappa k ^ ν * (S.basis.repr u.val k) ^ 2) := by
  set K₀ : ℝ := (S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹
  have hK₀_pos : 0 < K₀ := by positivity [S.kappa_pos]
  have hk_pos : 0 < S.kappa k := S.kappa_all_pos k
  have hbase_nn : 0 ≤ 1 + S.kappa k / (2 * π) ^ 2 := by positivity
  have hbase_le : 1 + S.kappa k / (2 * π) ^ 2 ≤ K₀ * S.kappa k := by
    have h0le : (S.kappa k)⁻¹ ≤ (S.kappa 0)⁻¹ :=
      (inv_le_inv₀ hk_pos S.kappa_pos).mpr (S.kappa_zero_le k)
    calc 1 + S.kappa k / (2 * π) ^ 2
        = (S.kappa k)⁻¹ * S.kappa k + ((2 * π) ^ 2)⁻¹ * S.kappa k := by
          rw [inv_mul_cancel₀ hk_pos.ne', div_eq_inv_mul]
      _ ≤ (S.kappa 0)⁻¹ * S.kappa k + ((2 * π) ^ 2)⁻¹ * S.kappa k := by gcongr
      _ = K₀ * S.kappa k := by ring
  have hrpow_sq : ((1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2)) ^ 2 =
      (1 + S.kappa k / (2 * π) ^ 2) ^ ν := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]; congr 1; push_cast; ring
  rw [mul_pow, hrpow_sq]
  calc (1 + S.kappa k / (2 * π) ^ 2) ^ ν * (S.basis.repr u.val k) ^ 2
      ≤ (K₀ * S.kappa k) ^ ν * (S.basis.repr u.val k) ^ 2 := by gcongr
    _ = K₀ ^ ν * (S.kappa k ^ ν * (S.basis.repr u.val k) ^ 2) := by
        rw [Real.mul_rpow hK₀_pos.le hk_pos.le, mul_assoc]

private lemma besselPreimage_memLp (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) :
    Memℓp (fun k ↦ (1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k) 2 := by
  have hc_summ : Summable fun k ↦
      ((1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (besselPreimage_term_sq_le S hν u) ((besselPreimage_summable S u).mul_left _)
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hc_summ

private noncomputable def besselPreimage (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  S.basis.repr.symm ⟨_, besselPreimage_memLp S hν u⟩

private lemma besselPreimage_repr (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) (k : ℕ) :
    S.basis.repr (besselPreimage S hν u) k =
      (1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k := by
  dsimp only [besselPreimage]; rw [LinearIsometryEquiv.apply_symm_apply]

private lemma norm_besselPreimage_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) :
    ‖besselPreimage S hν u‖ ≤ ((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ (ν / 2) * ‖u‖ := by
  set K₀ : ℝ := (S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹
  have hK₀_pos : 0 < K₀ := by positivity [S.kappa_pos]
  have hg_sq : ‖besselPreimage S hν u‖ ^ 2 =
      ∑' k, (S.basis.repr (besselPreimage S hν u) k) ^ 2 := by
    rw [← S.basis.tsum_norm_sq_inner (besselPreimage S hν u)]
    exact tsum_congr fun k ↦ by rw [S.basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hc_bound : ∀ k : ℕ, (S.basis.repr (besselPreimage S hν u) k) ^ 2 ≤
      K₀ ^ ν * (S.kappa k ^ ν * (S.basis.repr u.val k) ^ 2) := fun k ↦ by
    rw [besselPreimage_repr S hν u k]; exact besselPreimage_term_sq_le S hν u k
  have hc_summ : Summable fun k ↦ (S.basis.repr (besselPreimage S hν u) k) ^ 2 := by
    simpa only [S.basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      S.basis.summable_norm_sq_inner (besselPreimage S hν u)
  have hu_sq : ‖u‖ ^ 2 = ∑' k, S.kappa k ^ ν * (S.basis.repr u.val k) ^ 2 := by
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, HilbertBasis.hilbertScaleNorm_def,
      Real.sq_sqrt (tsum_nonneg fun k ↦
        mul_nonneg (Real.rpow_nonneg (S.kappa_all_pos k).le _) (sq_nonneg _))]
    exact tsum_congr fun k ↦ by rw [show 2 * (ν / 2) = ν by ring]
  have hK_sq : (K₀ ^ (ν / 2)) ^ 2 = K₀ ^ ν := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK₀_pos.le]; congr 1; push_cast; ring
  have hsq : ‖besselPreimage S hν u‖ ^ 2 ≤ (K₀ ^ (ν / 2) * ‖u‖) ^ 2 := by
    rw [hg_sq, mul_pow, hK_sq, hu_sq, ← tsum_mul_left]
    exact hc_summ.tsum_le_tsum hc_bound ((besselPreimage_summable S u).mul_left _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma integrable_dirichletSemigroup_gamma (ν : ℝ) (hν : 0 < ν)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) •
      (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator (s / (2 * π) ^ 2) g)
      (Ioi (0 : ℝ)) volume := by
  set T := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) •
      T.realOperator (s / (2 * π) ^ 2) g) (Ioi 0) :=
    ((ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).smul
      ((T.continuous_realOperator_apply g).comp (continuous_id.div_const _)).continuousOn
  have hγ_int : IntegrableOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) * ‖g‖)
      (Ioi 0) volume :=
    ((Real.GammaIntegral_convergent (half_pos hν)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mul_const ‖g‖
  refine hγ_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
  have hs' : 0 < s := hs
  have hsc : 0 ≤ s ^ (ν / 2 - 1) * Real.exp (-s) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hsc]
  exact mul_le_mul_of_nonneg_left (((T.realOperator (s / (2 * π) ^ 2)).le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g)
      ((dirichletSemigroupL2 Ω).contracting_real (s / (2 * π) ^ 2)))) hsc

private lemma dScale_eq_integral_dirichletSemigroup (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) :
    u.val = (Real.Gamma (ν / 2))⁻¹ • ∫ s in Ioi (0 : ℝ),
      (s ^ (ν / 2 - 1) * Real.exp (-s)) •
        (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
          (s / (2 * π) ^ 2) (besselPreimage S hν u) := by
  set T := (dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup
  set g := besselPreimage S hν u
  set integ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun s ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) • T.realOperator (s / (2 * π) ^ 2) g
  have hinteg_int := integrable_dirichletSemigroup_gamma (Ω := Ω) ν hν g
  have hγ_pos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  apply S.basis.repr.injective
  ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, S.basis.repr_apply_apply,
    S.basis.repr_apply_apply,
    ← innerSL_apply_apply (𝕜 := ℝ) (S.basis k) (∫ s in Ioi (0 : ℝ), integ s),
    ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (S.basis k)) hinteg_int]
  have hinner : ∀ s ∈ Ioi (0 : ℝ), (innerSL ℝ (S.basis k)) (integ s) =
      (s ^ (ν / 2 - 1) * Real.exp (-((1 + S.kappa k / (2 * π) ^ 2) * s))) *
        (1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k := fun s hs ↦ by
    have hs' : 0 < s := hs
    set t : ℝ≥0 := (s / (2 * π) ^ 2).toNNReal
    have ht_coe : (t : ℝ) = s / (2 * π) ^ 2 := Real.coe_toNNReal _ (by positivity)
    dsimp only [integ]
    rw [innerSL_apply_apply, real_inner_smul_right,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← dirichletSemigroupL2_symm Ω t (S.basis k) g,
      dirichletSemigroupL2_basis Ω t (κ := S.kappa) S.value_eigenfunc (fun m v ↦ by
        have h := S.dirichletForm_eigenfunc m v
        rw [← DirichletSpectrum.energyFormH1_eq_dirichletForm,
          energyFormH1_one_zero_zero_eq_inner] at h
        rwa [S.value_eigenfunc m]) k,
      real_inner_smul_left, ← S.basis.repr_apply_apply, besselPreimage_repr S hν u k, ht_coe]
    have hexp : Real.exp (-s) * Real.exp (-(s / (2 * π) ^ 2) * S.kappa k) =
        Real.exp (-((1 + S.kappa k / (2 * π) ^ 2) * s)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const, integral_mul_const]
  have ha : 0 < 1 + S.kappa k / (2 * π) ^ 2 := by positivity [S.kappa_all_pos k]
  have hsub : ∀ s ∈ Ioi (0 : ℝ), s ^ (ν / 2 - 1) * Real.exp (-((1 + S.kappa k / (2 * π) ^ 2) * s)) =
      (1 + S.kappa k / (2 * π) ^ 2) ^ (-(ν / 2 - 1)) *
        (((1 + S.kappa k / (2 * π) ^ 2) * s) ^ (ν / 2 - 1) *
          Real.exp (-((1 + S.kappa k / (2 * π) ^ 2) * s))) := fun s hs ↦ by
    have hs' : 0 < s := hs
    rw [Real.mul_rpow ha.le hs'.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hgamma_val : ∫ s in Ioi (0 : ℝ),
      s ^ (ν / 2 - 1) * Real.exp (-((1 + S.kappa k / (2 * π) ^ 2) * s)) =
      (1 + S.kappa k / (2 * π) ^ 2) ^ (-(ν / 2)) * Real.Gamma (ν / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦ y ^ (ν / 2 - 1) * Real.exp (-y)) 0 ha,
      mul_zero, smul_eq_mul, ← mul_assoc,
      show ∫ y in Ioi (0 : ℝ), y ^ (ν / 2 - 1) * Real.exp (-y) = Real.Gamma (ν / 2) by
        rw [Real.Gamma_eq_integral (half_pos hν)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _,
      ← Real.rpow_neg_one, ← Real.rpow_add ha]
    congr 2; ring
  rw [hgamma_val, ← S.basis.repr_apply_apply]
  calc S.basis.repr u.val k
      = ((Real.Gamma (ν / 2))⁻¹ * Real.Gamma (ν / 2)) *
          ((1 + S.kappa k / (2 * π) ^ 2) ^ (-(ν / 2)) *
            (1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2)) * S.basis.repr u.val k := by
        rw [inv_mul_cancel₀ hγ_pos.ne', ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero,
          one_mul, one_mul]
    _ = (Real.Gamma (ν / 2))⁻¹ * ((1 + S.kappa k / (2 * π) ^ 2) ^ (-(ν / 2)) * Real.Gamma (ν / 2) *
          (1 + S.kappa k / (2 * π) ^ 2) ^ (ν / 2) * S.basis.repr u.val k) := by ring

private lemma heatSemigroup_nonneg_of_nonneg
    {F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : 0 ≤ F)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    0 ≤ TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top t F := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht
  rw [← Lp.coeFn_nonneg]
  have hconv := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := EuclideanSpace ℝ (Fin d))
    (F := ℝ) (p := 2) ENNReal.ofNat_ne_top ht0 F
  have hF_nn : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ F z := by
    filter_upwards [(Lp.coeFn_nonneg F).2 hF] with z hz
    simpa only [Pi.zero_apply] using hz
  filter_upwards [hconv] with x hx
  simp only [Pi.zero_apply, hx, convolution_lsmul, smul_eq_mul]
  refine integral_nonneg_of_ae ?_
  have hsub := (Measure.measurePreserving_sub_left
    (volume : Measure (EuclideanSpace ℝ (Fin d))) x).quasiMeasurePreserving.ae hF_nn
  exact hsub.mono fun y hy ↦ mul_nonneg (heatKernel_pos ht y).le hy

private lemma integrable_gamma_heatSemigroup_inner {ν : ℝ} (hν : 0 < ν)
    (F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IntegrableOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
        ⟪restrictLp Ω 2 (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d))
          (F := ℝ) (p := 2) ENNReal.ofNat_ne_top (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ)
      (Ioi (0 : ℝ)) volume := by
  set H := TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2)
    ENNReal.ofNat_ne_top
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
      ⟪restrictLp Ω 2 (H (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ s ^ (ν / 2 - 1) * Real.exp (-s)) (Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    have h2 : Continuous (fun s : ℝ ↦
        ⟪restrictLp Ω 2 (H.toStronglyContinuousSemigroup.realOperator (s / (2 * π) ^ 2) F),
          φ⟫_ℝ) :=
      ((continuous_id.inner continuous_const).comp (restrictLp Ω 2).continuous).comp
        ((H.toStronglyContinuousSemigroup.continuous_realOperator_apply F).comp
          (continuous_id.div_const _))
    have heq_on : EqOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ⟪restrictLp Ω 2 (H (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ)
        (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ⟪restrictLp Ω 2 (H.toStronglyContinuousSemigroup.realOperator (s / (2 * π) ^ 2) F),
            φ⟫_ℝ) (Ioi 0) := fun s _ ↦ by
      dsimp only
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact (h1.mul h2.continuousOn).aestronglyMeasurable measurableSet_Ioi |>.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (heq_on hs).symm)
  have hdom_s : IntegrableOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) * (‖F‖ * ‖φ‖))
      (Ioi 0) volume :=
    ((Real.GammaIntegral_convergent (half_pos hν)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mul_const (‖F‖ * ‖φ‖)
  refine hdom_s.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
  have hs' : 0 < s := hs
  have hsc : 0 ≤ s ^ (ν / 2 - 1) * Real.exp (-s) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsc]
  refine mul_le_mul_of_nonneg_left ?_ hsc
  have hH_le : ‖H (s / (2 * π) ^ 2).toNNReal F‖ ≤ ‖F‖ :=
    ((H _).le_opNorm F).trans (mul_le_of_le_one_left (norm_nonneg F) (H.contracting _))
  have hr1 : ‖restrictLp (E := EuclideanSpace ℝ (Fin d)) Ω 2‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) ?_
    rw [eLpNorm_congr_ae (coeFn_restrictLp Ω 2 v)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hres_le : ‖restrictLp Ω 2 (H (s / (2 * π) ^ 2).toNNReal F)‖ ≤ ‖F‖ :=
    ((restrictLp Ω 2).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr1).trans hH_le)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hres_le (norm_nonneg φ))

private noncomputable def nonnegMk {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y ↦ max ((Lp.aestronglyMeasurable f).mk f y) 0

private lemma measurable_nonnegMk {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 μ) : Measurable (nonnegMk (d := d) f) :=
  ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable).max measurable_const

private lemma nonnegMk_nonneg {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 μ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ nonnegMk (d := d) f y :=
  le_max_right _ _

private lemma coeFn_ae_eq_nonnegMk {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] nonnegMk (d := d) f := by
  filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, (Lp.coeFn_nonneg f).2 hf]
    with y hy hnn
  have hnn' : 0 ≤ (Lp.aestronglyMeasurable f).mk f y := by rw [← hy]; exact hnn
  rw [hy]
  exact (max_eq_left hnn').symm

private lemma conv_lintegral_eq_aux
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_nn : ∀ z, 0 ≤ K z) {c : ℝ} (hc : 0 ≤ c)
    {F wLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hwLp_nn : 0 ≤ wLp)
    {φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hφ : 0 ≤ φ)
    (hconv_ae : (wLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] nonnegMk (d := d) F)
    (hconv_int_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ K (x - y) * nonnegMk (d := d) F y) volume) :
    ENNReal.ofReal (c * ⟪restrictLp Ω 2 wLp, φ⟫_ℝ) =
    ∫⁻ x, (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (c * K (x - y)) *
      ENNReal.ofReal (nonnegMk (d := d) F y * nonnegMk (d := d) φ x))
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hlhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      c * ⟪restrictLp Ω 2 wLp x, φ x⟫_ℝ) (volume.restrict ↑Ω) :=
    (L2.integrable_inner _ φ).const_mul c
  rw [L2.inner_def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hlhs_int (by
    have hres_nn : 0 ≤ restrictLp Ω 2 wLp := by
      simpa only [map_zero] using restrictLp_mono Ω 2 hwLp_nn
    filter_upwards [(Lp.coeFn_nonneg _).2 hres_nn, (Lp.coeFn_nonneg _).2 hφ] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply] at hx1 hx2 ⊢
    exact mul_nonneg hc (mul_nonneg hx2 hx1))]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_restrictLp Ω 2 wLp,
    hconv_ae.filter_mono (ae_mono Measure.restrict_le_self),
    coeFn_ae_eq_nonnegMk (d := d) hφ, hconv_int_ae] with x hres hconv hφx hxint
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hres, hconv, hφx]
  have hconv_eq : (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] nonnegMk (d := d) F) x =
      ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) * nonnegMk (d := d) F y := by
    rw [convolution_lsmul, ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, smul_eq_mul]
  rw [hconv_eq, mul_comm (nonnegMk (d := d) φ x), ← mul_assoc,
    ← integral_const_mul, ← integral_mul_const]
  have hint_xy : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      c * (K (x - y) * nonnegMk (d := d) F y) * nonnegMk (d := d) φ x) volume :=
    (hxint.const_mul c).mul_const (nonnegMk (d := d) φ x)
  rw [ofReal_integral_eq_lintegral_ofReal hint_xy (.of_forall fun y ↦
    mul_nonneg (mul_nonneg hc (mul_nonneg (hK_nn _) (nonnegMk_nonneg (d := d) F y)))
      (nonnegMk_nonneg (d := d) φ x))]
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (hK_nn _))]
  congr 1; ring

private lemma bessel_conv_lintegral_eq {ν : ℝ} (hν : 0 < ν)
    {F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : 0 ≤ F)
    {φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hφ : 0 ≤ φ) :
    ENNReal.ofReal (Real.Gamma (ν / 2) *
      ⟪restrictLp Ω 2 (convolutionLp ENNReal.ofNat_ne_top (besselKernel ν) volume F), φ⟫_ℝ) =
    ∫⁻ x, (∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.Gamma (ν / 2) * besselKernel ν (x - y)) *
        ENNReal.ofReal (nonnegMk (d := d) F y * nonnegMk (d := d) φ x))
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hF₀_ae := coeFn_ae_eq_nonnegMk (d := d) hF
  have hF₀_mem : MemLp (nonnegMk (d := d) F) 2 volume := (Lp.memLp F).ae_eq hF₀_ae
  have hconv_int_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        besselKernel ν (x - y) * nonnegMk (d := d) F y) volume := by
    have hball : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) →
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          besselKernel ν y * nonnegMk (d := d) F (x - y)) volume := fun n ↦ by
      have hint := integrable_convolution_integrand_restrict
        (integrable_besselKernel (E := EuclideanSpace ℝ (Fin d)) hν) hF₀_mem
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (n : ℝ)))
      exact (ae_restrict_iff' measurableSet_ball).1 (hint.prod_right_ae.mono fun x hx ↦ by
        simpa only [Function.uncurry_apply_pair, smul_eq_mul] using hx)
    have huniv : ∀ᵐ x ∂volume, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        besselKernel ν y * nonnegMk (d := d) F (x - y)) volume := by
      filter_upwards [ae_all_iff.2 hball] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact hx n (mem_ball_zero_iff.2 hn)
    refine (huniv.filter_mono (ae_mono Measure.restrict_le_self)).mono fun x hx ↦ ?_
    have hx' : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        besselKernel ν y * nonnegMk (d := d) F (x - y)) volume := hx
    exact ((Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin d))) x).integrable_comp_of_integrable hx').congr
      (.of_forall fun y ↦ by dsimp only [Function.comp_apply]; rw [sub_sub_cancel])
  have hconv_ae := convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top
    (integrable_besselKernel (E := EuclideanSpace ℝ (Fin d)) hν) hF₀_mem
  rw [show hF₀_mem.toLp (nonnegMk (d := d) F) = F from
    Lp.ext (hF₀_mem.coeFn_toLp.trans hF₀_ae.symm)] at hconv_ae
  exact conv_lintegral_eq_aux (besselKernel_nonneg hν)
    (Real.Gamma_pos_of_pos (half_pos hν)).le
    (convolutionLp_besselKernel_nonneg hν ENNReal.ofNat_ne_top hF) hφ hconv_ae hconv_int_ae

private lemma heatSemigroup_lintegral_eq {ν : ℝ}
    {F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : 0 ≤ F)
    {φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hφ : 0 ≤ φ)
    {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) :
    ENNReal.ofReal ((s ^ (ν / 2 - 1) * Real.exp (-s)) *
      ⟪restrictLp Ω 2 (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2)
        ENNReal.ofNat_ne_top (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ) =
    ∫⁻ x, (∫⁻ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (s ^ (ν / 2 - 1) * Real.exp (-s) *
        heatKernel (s / (2 * π) ^ 2) (x - y)) *
      ENNReal.ofReal (nonnegMk (d := d) F y * nonnegMk (d := d) φ x))
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hs' : 0 < s := hs
  let t : ℝ≥0 := (s / (2 * π) ^ 2).toNNReal
  have ht_coe : (t : ℝ) = s / (2 * π) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have ht_pos : 0 < (t : ℝ) := by rw [ht_coe]; positivity
  have ht0 : t ≠ 0 := by
    intro h0; have h1 := congrArg NNReal.toReal h0; rw [NNReal.coe_zero, ht_coe] at h1
    have hpos : 0 < s / (2 * π) ^ 2 := by positivity
    linarith
  have hF₀_ae := coeFn_ae_eq_nonnegMk (d := d) hF
  have hconv_ae : (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top t F : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      heatKernel (s / (2 * π) ^ 2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        nonnegMk (d := d) F := by
    filter_upwards [TauCeti.heatSemigroup_ae_eq_convolution_coeFn
      (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top ht0 F] with x hx
    rw [hx, ht_coe, convolution_lsmul, convolution_lsmul]
    exact integral_congr_ae (((Measure.measurePreserving_sub_left
      volume x).quasiMeasurePreserving.ae hF₀_ae).mono fun y hy ↦ by
        simp only [smul_eq_mul, hy])
  have hconv_int_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        heatKernel (s / (2 * π) ^ 2) (x - y) * nonnegMk (d := d) F y) volume :=
    ae_of_all _ fun x ↦ ((memLp_heatKernel (E := EuclideanSpace ℝ (Fin d)) (q := 2)
      (by positivity : 0 < s / (2 * π) ^ 2)).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).integrable_mul ((Lp.memLp F).ae_eq hF₀_ae)
  exact conv_lintegral_eq_aux (fun z ↦ (heatKernel_pos (by positivity) z).le) (by positivity)
    (heatSemigroup_nonneg_of_nonneg hF ht_pos) hφ hconv_ae hconv_int_ae

private lemma tonelli_kernel_swap {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    (k : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (K : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (hw : Measurable (Function.uncurry w))
    (hker : ∀ᵐ z ∂volume, (∫⁻ s in Ioi (0 : ℝ), k s z) = K z)
    (hw_ne_top : ∀ x y, w x y ≠ ⊤) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, (∫⁻ y : EuclideanSpace ℝ (Fin d), k s (x - y) * w x y) ∂μ) =
      ∫⁻ x, (∫⁻ y : EuclideanSpace ℝ (Fin d), K (x - y) * w x y) ∂μ := by
  have hK_meas : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ k q.1.1 (q.1.2 - q.2) * w q.1.2 q.2) :=
    (hk.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))).mul
      (hw.comp (measurable_fst.snd.prodMk measurable_snd))
  have hmeas_sx : Measurable (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ y : EuclideanSpace ℝ (Fin d), k s (x - y) * w x y) := hK_meas.lintegral_prod_right'
  rw [lintegral_lintegral_swap hmeas_sx.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hK_x : Measurable (Function.uncurry fun s (y : EuclideanSpace ℝ (Fin d)) ↦
      k s (x - y) * w x y) :=
    hK_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hK_x.aemeasurable]
  refine lintegral_congr_ae ?_
  have hae := (Measure.measurePreserving_sub_left
    (volume : Measure (EuclideanSpace ℝ (Fin d))) x).quasiMeasurePreserving.ae hker
  exact hae.mono fun y hy ↦ by dsimp only; rw [lintegral_mul_const' _ _ (hw_ne_top x y), hy]

private lemma inner_nonneg_of_nonneg
    {v φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hv : 0 ≤ v) (hφ : 0 ≤ φ) : 0 ≤ ⟪v, φ⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg _).2 hv, (Lp.coeFn_nonneg _).2 hφ] with x hx1 hx2
  simpa only [RCLike.inner_apply, conj_trivial, Pi.zero_apply] using mul_nonneg hx2 hx1

private lemma integral_heatSemigroup_inner_eq_bessel {ν : ℝ} (hν : 0 < ν)
    {F : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hF : 0 ≤ F)
    {φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hφ : 0 ≤ φ) :
    ∫ s in Ioi (0 : ℝ), (s ^ (ν / 2 - 1) * Real.exp (-s)) *
        ⟪restrictLp Ω 2 (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d))
          (F := ℝ) (p := 2) ENNReal.ofNat_ne_top (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ =
      Real.Gamma (ν / 2) *
        ⟪restrictLp Ω 2 (convolutionLp ENNReal.ofNat_ne_top (besselKernel ν) volume F),
          φ⟫_ℝ := by
  let wLp := convolutionLp ENNReal.ofNat_ne_top (besselKernel ν) volume F
  have hwLp_nn : 0 ≤ wLp := convolutionLp_besselKernel_nonneg hν ENNReal.ofNat_ne_top hF
  have hγ_pos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  have hwφ_nn : 0 ≤ ⟪restrictLp Ω 2 wLp, φ⟫_ℝ :=
    inner_nonneg_of_nonneg (by simpa only [map_zero] using restrictLp_mono Ω 2 hwLp_nn) hφ
  let rhs_fn : ℝ → ℝ := fun s ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
    ⟪restrictLp Ω 2 (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (p := 2)
      ENNReal.ofNat_ne_top (s / (2 * π) ^ 2).toNNReal F), φ⟫_ℝ
  have hrhs_int : IntegrableOn rhs_fn (Ioi (0 : ℝ)) volume :=
    integrable_gamma_heatSemigroup_inner hν F φ
  have hrhs_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ rhs_fn s := fun s hs ↦ by
    have hs' : 0 < s := hs
    have ht_pos : 0 < ((s / (2 * π) ^ 2).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]; positivity
    have hH_nn := heatSemigroup_nonneg_of_nonneg hF ht_pos
    exact mul_nonneg (by positivity)
      (inner_nonneg_of_nonneg (by simpa only [map_zero] using restrictLp_mono Ω 2 hH_nn) hφ)
  have hrhs_nn : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ rhs_fn s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hrhs_nonneg s hs
  refine (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hrhs_nonneg)
    (mul_nonneg hγ_pos.le hwφ_nn)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn, bessel_conv_lintegral_eq hν hF hφ,
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ heatSemigroup_lintegral_eq hF hφ hs]
  have hk : Measurable (Function.uncurry fun s (z : EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (s ^ (ν / 2 - 1) * Real.exp (-s) * heatKernel (s / (2 * π) ^ 2) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_besselIntegrand_local (d := d) ν)
  have hw : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (nonnegMk (d := d) F y * nonnegMk (d := d) φ x)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_nonnegMk F).comp measurable_snd).mul
        ((measurable_nonnegMk φ).comp measurable_fst))
  exact tonelli_kernel_swap _ _ _ hk hw (lintegral_besselIntegrand_ae hν)
    fun _ _ ↦ ENNReal.ofReal_ne_top

private lemma ae_le_of_inner_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {v w : Lp ℝ 2 μ} (h : ∀ φ : Lp ℝ 2 μ, 0 ≤ φ → ⟪v, φ⟫_ℝ ≤ ⟪w, φ⟫_ℝ) :
    ∀ᵐ x ∂μ, v x ≤ w x := by
  set φ : Lp ℝ 2 μ := (v - w) ⊔ 0
  have hle0 : ⟪v - w, φ⟫_ℝ ≤ 0 := by rw [inner_sub_left, sub_nonpos]; exact h φ le_sup_right
  have hsq : ⟪v - w, φ⟫_ℝ = ‖φ‖ ^ 2 := by
    rw [L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sup (v - w) 0, Lp.coeFn_zero ℝ 2 μ] with x hsup hz
    have hφx : φ x = max ((v - w) x) 0 := by
      change ((v - w) ⊔ 0) x = max ((v - w) x) 0; rw [hsup, Pi.sup_apply, hz, Pi.zero_apply]
    simp only [RCLike.inner_apply, conj_trivial, hφx]
    rcases le_total ((v - w) x) 0 with hneg | hpos
    · rw [max_eq_right hneg]; ring
    · rw [max_eq_left hpos]
  have hφ0 : φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hsq ▸ hle0) (sq_nonneg _)))
  exact (Lp.coeFn_le v w).2 (sub_nonpos.mp (hφ0 ▸ le_sup_left))

private lemma bessel_domination_inner_le {ν : ℝ} (hν : 0 < ν)
    {G v₀ φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hG_nn : 0 ≤ G) (hv₀ : v₀ ≤ G) (hφ : 0 ≤ φ) :
    ((Real.Gamma (ν / 2))⁻¹ * ∫ s in Ioi (0 : ℝ),
      (s ^ (ν / 2 - 1) * Real.exp (-s)) *
        ⟪(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
          (s / (2 * π) ^ 2) v₀, φ⟫_ℝ) ≤
      ⟪restrictLp Ω 2 (convolutionLp ENNReal.ofNat_ne_top (besselKernel ν) volume
        (extendZeroLp Ω 2 G)), φ⟫_ℝ := by
  have hγ_pos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (half_pos hν)
  have hF_nn : 0 ≤ extendZeroLp Ω 2 G := by
    simpa only [map_zero] using extendZeroLp_mono Ω 2 hG_nn
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      (s ^ (ν / 2 - 1) * Real.exp (-s)) *
        ⟪(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
          (s / (2 * π) ^ 2) v₀, φ⟫_ℝ ≤
        (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ⟪restrictLp Ω 2 (TauCeti.heatSemigroup (E := EuclideanSpace ℝ (Fin d))
            (F := ℝ) (p := 2) ENNReal.ofNat_ne_top (s / (2 * π) ^ 2).toNNReal
              (extendZeroLp Ω 2 G)), φ⟫_ℝ := by
    intro s hs
    have hs' : 0 < s := hs
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    have hdom := (dirichletSemigroupL2_mono Ω (s / (2 * π) ^ 2).toNNReal hv₀).trans
      (dirichletSemigroupL2_le_heatSemigroup Ω (s / (2 * π) ^ 2).toNNReal hG_nn)
    rw [← sub_nonneg, ← inner_sub_left]
    exact inner_nonneg_of_nonneg (sub_nonneg.mpr hdom) hφ
  have hint1 : IntegrableOn (fun s : ℝ ↦ (s ^ (ν / 2 - 1) * Real.exp (-s)) *
      ⟪(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
        (s / (2 * π) ^ 2) v₀, φ⟫_ℝ) (Ioi 0) volume := by
    refine (((innerSL ℝ).flip φ).integrable_comp
      (integrable_dirichletSemigroup_gamma (Ω := Ω) ν hν v₀)).congr (.of_forall fun s ↦ ?_)
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_smul_left]
  have hint_le := setIntegral_mono_on hint1
    (integrable_gamma_heatSemigroup_inner hν (extendZeroLp Ω 2 G) φ) measurableSet_Ioi hpt
  rw [integral_heatSemigroup_inner_eq_bessel hν hF_nn hφ] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hγ_pos.le)
  rwa [inv_mul_cancel_left₀ hγ_pos.ne'] at hmul

private lemma bessel_domination_aux (S : DirichletSpectrum Ω) {ν : ℝ} (hν : 0 < ν)
    (u : DScale S ν) :
    ∃ w : RealFracSobolev (EuclideanSpace ℝ (Fin d)) ν,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |u.val x| ≤ w.toLp x) ∧
      ‖w‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * ν)) *
        ((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ (ν / 2) * ‖u‖ := by
  let g := besselPreimage S hν u
  have hG_mem : MemLp (fun x ↦ |g x|) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := (Lp.memLp g).abs
  let G := hG_mem.toLp _
  have hG_nn : 0 ≤ G := (Lp.coeFn_nonneg G).1
    (hG_mem.coeFn_toLp.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact abs_nonneg _)
  have hg_le_G : g ≤ G :=
    (Lp.coeFn_le _ _).1 (hG_mem.coeFn_toLp.mono fun _ hx ↦ hx ▸ le_abs_self _)
  have hng_le_G : -g ≤ G := (Lp.coeFn_le _ _).1 <| by
    filter_upwards [Lp.coeFn_neg g, hG_mem.coeFn_toLp] with x hn hx
    rw [hn, Pi.neg_apply, hx]; exact neg_le_abs _
  have hG_norm : ‖G‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable G)
      (Lp.aestronglyMeasurable g) (hG_mem.coeFn_toLp.mono fun x hx ↦ by
        rw [hx, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs])]
  let F := extendZeroLp Ω 2 G
  let wLp := convolutionLp ENNReal.ofNat_ne_top (besselKernel ν) volume F
  have hu_boch := dScale_eq_integral_dirichletSemigroup S hν u
  have h_eq_int : ∀ φ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ⟪u.val, φ⟫_ℝ = (Real.Gamma (ν / 2))⁻¹ * ∫ s in Ioi (0 : ℝ),
        (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ⟪(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
            (s / (2 * π) ^ 2) g, φ⟫_ℝ := fun φ ↦ by
    conv_lhs => rw [hu_boch, real_inner_smul_left]
    congr 1
    have hcomm := ContinuousLinearMap.integral_comp_comm ((innerSL ℝ).flip φ)
      (integrable_dirichletSemigroup_gamma (Ω := Ω) ν hν g)
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] at hcomm
    rw [← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp only [real_inner_smul_left]
  have hle_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      u.val x ≤ (restrictLp Ω 2 wLp) x := ae_le_of_inner_le fun φ hφ ↦ by
    rw [h_eq_int φ]; exact bessel_domination_inner_le hν hG_nn hg_le_G hφ
  have hle_neg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (-u.val) x ≤ (restrictLp Ω 2 wLp) x := ae_le_of_inner_le fun φ hφ ↦ by
    have heq : ⟪-u.val, φ⟫_ℝ = (Real.Gamma (ν / 2))⁻¹ * ∫ s in Ioi (0 : ℝ),
        (s ^ (ν / 2 - 1) * Real.exp (-s)) *
          ⟪(dirichletSemigroupL2 Ω).toStronglyContinuousSemigroup.realOperator
            (s / (2 * π) ^ 2) (-g), φ⟫_ℝ := by
      rw [inner_neg_left, h_eq_int φ, ← mul_neg, ← integral_neg]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [map_neg, inner_neg_left, mul_neg]
    rw [heq]; exact bessel_domination_inner_le hν hG_nn hng_le_G hφ
  have habs_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |u.val x| ≤ wLp x := by
    filter_upwards [hle_pos, hle_neg, Lp.coeFn_neg u.val, coeFn_restrictLp Ω 2 wLp]
      with x h1 h2 hneg hres
    rw [hneg, Pi.neg_apply] at h2; rw [abs_le, ← hres]; exact ⟨neg_le.mp h2, h1⟩
  let w : RealFracSobolev (EuclideanSpace ℝ (Fin d)) ν :=
    ⟨wLp, memSobolev_convolutionLp_besselKernel hν ENNReal.ofNat_ne_top F⟩
  refine ⟨w, habs_ae, ?_⟩
  have htoBessel : w.toBessel.toLp = Complex.ofRealCLM.compLp F := by
    apply LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot)
    change Lp.toTemperedDistribution w.toBessel.toLp =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp F)
    have h1 := w.toBessel.bessel_toDistr_eq_toLp
    have h2 : (w.toBessel.toDistr : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp wLp) :=
      RealFracSobolev.toDistr_toBessel w
    rw [← h1, h2]
    exact besselPotential_toTemperedDistribution_ofReal_convolutionLp hν ENNReal.ofNat_ne_top F
  have hofReal_norm : ‖Complex.ofRealCLM.compLp F‖ = ‖F‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable F) ((Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := volume)
        F).mono fun x hx ↦ by rw [hx, Complex.ofRealCLM_apply, Complex.norm_real])]
  calc ‖w‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * ν)) * ‖w.toBessel‖ :=
        RealFracSobolev.norm_le_norm_toBessel hν.le w
    _ = Real.sqrt (1 + (2 * π) ^ (2 * ν)) * ‖g‖ := by
        rw [← BesselPotentialSpace.norm_toLp_eq, htoBessel, hofReal_norm, norm_extendZeroLp,
          hG_norm]
    _ ≤ Real.sqrt (1 + (2 * π) ^ (2 * ν)) *
          (((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ (ν / 2) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_besselPreimage_le S hν u) (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + (2 * π) ^ (2 * ν)) *
          ((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ (ν / 2) * ‖u‖ := by ring

end BesselDomination

/-! ### Section 2: Appendix Lemma 5.3(i) — $D^\nu(\Omega) \hookrightarrow L^p(\Omega)$ -/

section PosEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩

private lemma exists_eLpNorm_dScale_le_two (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp_pos : 0 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  let m := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
  let C : ℝ := (S.kappa 0) ^ (-ν / 2) * m ^ (1 / p - 1 / 2) + 1
  have hC_pos : 0 < C := by positivity [S.kappa_pos]
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hpq : ENNReal.ofReal p ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable u.val)
  have h2 : eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict ↑Ω) ≤
      ENNReal.ofReal ((S.kappa 0) ^ (-ν / 2) * ‖u‖) := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.val), ← Lp.norm_def,
      ← dScaleToLp_apply S hν0 u]
    exact ENNReal.ofReal_le_ofReal (norm_dScaleToLp_apply_le S hν0 u)
  have hmeas_eq : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Set.univ =
      ENNReal.ofReal m := by
    rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hΩ_bdd.measure_lt_top.ne]
  have hexp_nn : 0 ≤ 1 / p - 1 / 2 := sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hp2)
  rw [hmeas_eq, ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofNat] at h1
  calc eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p) (volume.restrict ↑Ω)
      ≤ ENNReal.ofReal ((S.kappa 0) ^ (-ν / 2) * ‖u‖) * (ENNReal.ofReal m) ^ (1 / p - 1 / 2) :=
        h1.trans (by gcongr)
    _ = ENNReal.ofReal ((S.kappa 0) ^ (-ν / 2) * m ^ (1 / p - 1 / 2) * ‖u‖) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn,
          ← ENNReal.ofReal_mul (by positivity [S.kappa_pos])]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * ‖u‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
          (norm_nonneg u))
    _ = ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := ENNReal.ofReal_mul hC_pos.le

private lemma exists_eLpNorm_dScale_fin0 {Ω : Opens (EuclideanSpace ℝ (Fin 0))}
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 0))))
    {ν p : ℝ} (hν0 : 0 ≤ ν) (hp_pos : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      eLpNorm (u.val : EuclideanSpace ℝ (Fin 0) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hconst : ∀ u : DScale S ν,
      (u.val : EuclideanSpace ℝ (Fin 0) → ℝ) = fun _ ↦ u.val 0 :=
    fun u ↦ funext fun x ↦ congrArg u.val (by ext i; exact Fin.elim0 i)
  have hμ_fin : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0)))) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top.ne
  by_cases hμ0 : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0)))) Set.univ = 0
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    have hinv : 0 < 1 / (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal hp_pos.le]; positivity
    rw [hconst u, eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top, hμ0,
      ENNReal.zero_rpow_of_pos hinv, mul_zero]; exact bot_le
  · set m := ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0)))) Set.univ).toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hμ0 hμ_fin
    have hm_eq : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 0)))) Set.univ =
        ENNReal.ofReal m := (ENNReal.ofReal_toReal hμ_fin).symm
    refine ⟨(S.kappa 0) ^ (-ν / 2) * m ^ (1 / p - 1 / 2), by positivity [S.kappa_pos], fun u ↦ ?_⟩
    have h2r : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 0) ↦ u.val 0) 2 (volume.restrict ↑Ω) ≤
        ENNReal.ofReal ((S.kappa 0) ^ (-ν / 2) * ‖u‖) := by
      rw [← hconst u, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.val), ← Lp.norm_def,
        ← dScaleToLp_apply S hν0 u]
      exact ENNReal.ofReal_le_ofReal (norm_dScaleToLp_apply_le S hν0 u)
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, hm_eq,
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg hm_pos.le (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity [S.kappa_pos])] at h2r
    rw [hconst u, eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
      Real.eNorm_eq_ofReal_abs, hm_eq, ENNReal.ofReal_rpow_of_nonneg hm_pos.le (by positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity [S.kappa_pos])]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |u.val 0| * m ^ (1 / p)
        = |u.val 0| * m ^ (1 / 2 : ℝ) * m ^ (1 / p - 1 / 2) := by
          rw [mul_assoc, ← Real.rpow_add hm_pos]; ring_nf
      _ ≤ (S.kappa 0) ^ (-ν / 2) * ‖u‖ * m ^ (1 / p - 1 / 2) := by gcongr
      _ = (S.kappa 0) ^ (-ν / 2) * m ^ (1 / p - 1 / 2) * ‖u‖ := by ring

private lemma exists_eLpNorm_dScale_of_bessel (S : DirichletSpectrum Ω) {ν p : ℝ} (hν : 0 < ν)
    (hfrac : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w : RealFracSobolev (EuclideanSpace ℝ (Fin d)) ν,
      eLpNorm (w.toLp : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C₁ * ENNReal.ofReal ‖w‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  let C₀ : ℝ := Real.sqrt (1 + (2 * π) ^ (2 * ν)) *
    ((S.kappa 0)⁻¹ + ((2 * π) ^ 2)⁻¹) ^ (ν / 2)
  have hC₀_pos : 0 < C₀ := by positivity [S.kappa_pos, Real.pi_pos]
  obtain ⟨C₁, hC₁_pos, hE₁⟩ := hfrac
  refine ⟨C₁ * C₀, mul_pos hC₁_pos hC₀_pos, fun u ↦ ?_⟩
  obtain ⟨w, hw_ae, hw_norm⟩ := bessel_domination_aux S hν u
  have hmono_ae : eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict ↑Ω) ≤
      eLpNorm (w.toLp : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p) (volume.restrict ↑Ω) :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable u.val) <| hw_ae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hx.trans (le_abs_self _)
  calc eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p) (volume.restrict ↑Ω)
      ≤ eLpNorm (w.toLp : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p) volume :=
        hmono_ae.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ‖w‖ := hE₁ w
    _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (C₀ * ‖u‖) := by gcongr
    _ = ENNReal.ofReal (C₁ * C₀) * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_mul hC₀_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le]

private lemma exists_eLpNorm_dScale_le_subcritical (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hνd : 2 * ν < (d : ℝ)) (hp1 : 1 ≤ p) (hp : p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  by_cases hp2 : p ≤ 2
  · exact exists_eLpNorm_dScale_le_two S hΩ_bdd hν0 (by linarith) hp2
  · push Not at hp2
    have hν_pos : 0 < ν := by
      by_contra hle
      have hν_eq : ν = 0 := le_antisymm (not_lt.mp hle) hν0
      subst hν_eq
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      rw [mul_zero, sub_zero, mul_div_cancel_right₀ _ hd_pos.ne'] at hp; linarith
    have hN : 2 * ν < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa only [finrank_euclideanSpace_fin] using hνd
    have hq : p ≤ RealFracSobolev.critExp (EuclideanSpace ℝ (Fin d)) ν := by
      simpa only [RealFracSobolev.critExp_def, finrank_euclideanSpace_fin] using hp
    exact exists_eLpNorm_dScale_of_bessel S hν_pos
      (RealFracSobolev.exists_eLpNorm_le_mul_norm hν_pos hN hp2.le hq)

private lemma exists_eLpNorm_dScale_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  by_cases hsub : 2 * ν < (d : ℝ)
  · exact exists_eLpNorm_dScale_le_subcritical S hΩ_bdd hν0 hsub hp1 (hcrit hsub)
  · by_cases hp2 : p ≤ 2
    · exact exists_eLpNorm_dScale_le_two S hΩ_bdd hν0 (by linarith) hp2
    · push Not at hp2
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact exists_eLpNorm_dScale_fin0 S hΩ_bdd hν0 (by linarith)
      · have hν_pos : 0 < ν := by
          have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos; linarith
        have hle : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ≤ 2 * ν := by
          rw [finrank_euclideanSpace_fin]; linarith
        have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
          ⟨⟨EuclideanSpace.single ⟨0, hd_pos⟩ 1, 0, fun h ↦ by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd_pos⟩) h⟩⟩
        exact exists_eLpNorm_dScale_of_bessel S hν_pos
          (RealFracSobolev.exists_eLpNorm_le_mul_norm_of_finrank_le hle hp2.le)

private lemma memLp_dScale (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    (u : DScale S ν) :
    MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_dScale_le S hΩ_bdd hν0 hp1 hcrit
  exact lt_of_le_of_lt (hC u) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Continuous fractional Sobolev embedding $D^\nu(\Omega) \hookrightarrow L^p(\Omega)$ for
$\nu \ge 0$ and $1 \le p \le \frac{2d}{d - 2\nu}$ (when $2\nu < d$) or $1 \le p < \infty$ (when
$d \le 2\nu$), generalizing Appendix Lemma 5.3(i) of `arXiv:2108.07681v1`. -/
def dScaleToLpQCLM (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    DScale S ν →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hspec := exists_eLpNorm_dScale_le S hΩ_bdd hν0 hp1 hcrit
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).toLp u.val
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_dScale S hΩ_bdd hν0 hp1 hcrit (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).toLp u.val)
            ((memLp_dScale S hΩ_bdd hν0 hp1 hcrit v).toLp v.val),
          (memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).coeFn_toLp,
          (memLp_dScale S hΩ_bdd hν0 hp1 hcrit v).coeFn_toLp,
          Lp.coeFn_add u.val v.val] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, HilbertBasis.HilbertScale.val_add, h5, Pi.add_apply]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_dScale S hΩ_bdd hν0 hp1 hcrit (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).toLp u.val),
          (memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).coeFn_toLp,
          Lp.coeFn_smul c u.val] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3,
          HilbertBasis.HilbertScale.val_smul, h4, Pi.smul_apply] }
    hspec.choose fun u ↦ by
      change ‖(memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).toLp u.val‖ ≤ hspec.choose * ‖u‖
      rw [Lp.norm_def, eLpNorm_congr_ae (memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).coeFn_toLp]
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hspec.choose_spec.2 u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hspec.choose_spec.1.le,
        ENNReal.toReal_ofReal (norm_nonneg u)] at h

/-- The image of `u : DScale S ν` under `dScaleToLpQCLM` agrees almost everywhere on `Ω` with
`u.val`. -/
@[simp]
theorem dScaleToLpQCLM_ae (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] (u : DScale S ν) :
    (dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u.val :=
  (memLp_dScale S hΩ_bdd hν0 hp1 hcrit u).coeFn_toLp

/-- Exact `eLpNorm` formula for `‖dScaleToLpQCLM ... u‖`. -/
theorem norm_dScaleToLpQCLM_apply_eq_eLpNorm (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] (u : DScale S ν) :
    ‖dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit u‖ =
      (eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (dScaleToLpQCLM_ae S hΩ_bdd hν0 hp1 hcrit u)]

/-- The Sobolev embedding `dScaleToLpQCLM` is injective. -/
theorem dScaleToLpQCLM_injective (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Function.Injective (dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit) := by
  intro u v huv
  apply HilbertBasis.HilbertScale.ext; apply Lp.ext
  have hu := dScaleToLpQCLM_ae S hΩ_bdd hν0 hp1 hcrit u
  rw [huv] at hu
  exact hu.symm.trans (dScaleToLpQCLM_ae S hΩ_bdd hν0 hp1 hcrit v)

/-- Positive constant norm bound for `dScaleToLpQCLM`. -/
theorem norm_dScaleToLpQCLM_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      ‖dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit u‖ ≤ C * ‖u‖ :=
  ⟨‖dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit‖ + 1, by positivity, fun u ↦
    ((dScaleToLpQCLM S hΩ_bdd hν0 hp1 hcrit).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))⟩

/-- Appendix Lemma 5.3(i) (subcritical and critical-exponent range $0 \le \nu < d/2$,
$1 \le p \le \frac{2d}{d - 2\nu}$): $D^\nu(\Omega) \hookrightarrow L^p(\Omega)$ continuously. -/
theorem lemma6_2_pos_subcritical (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hνd : 2 * ν < (d : ℝ)) (hp1 : 1 ≤ p) (hp : p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      ‖dScaleToLpQCLM S hΩ_bdd hν0 hp1 (fun _ ↦ hp) u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_dScale_le_subcritical S hΩ_bdd hν0 hνd hp1 hp
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [norm_dScaleToLpQCLM_apply_eq_eLpNorm]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ENNReal.toReal_ofReal (norm_nonneg u)] at h

/-- Appendix Lemma 5.3(i) (borderline case $\nu = d/2$, $1 \le p < \infty$):
$D^{d/2}(\Omega) \hookrightarrow L^p(\Omega)$ continuously for every finite $p \ge 1$. -/
theorem lemma6_2_pos_critical (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {p : ℝ} (hp1 : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ((d : ℝ) / 2),
      ‖dScaleToLpQCLM S hΩ_bdd (by positivity) hp1 (fun h ↦ absurd h (by linarith)) u‖ ≤
        C * ‖u‖ :=
  norm_dScaleToLpQCLM_le S hΩ_bdd (by positivity) hp1 (fun h ↦ absurd h (by linarith))

/-- Unified statement of Appendix Lemma 5.3(i): for $\nu \ge 0$ and $1 \le p$ satisfying
$p \le \frac{2d}{d - 2\nu}$ whenever $2\nu < d$, every $u \in D^\nu(\Omega)$ belongs to
$L^p(\Omega)$ with $\|u\|_{L^p(\Omega)} \le C \|u\|_{D^\nu(\Omega)}$. -/
theorem lemma6_2_pos (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {ν p : ℝ} (hν0 : 0 ≤ ν)
    (hp1 : 1 ≤ p) (hcrit : 2 * ν < (d : ℝ) → p ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν)) :
    (∀ u : DScale S ν, MemLp (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ u : DScale S ν,
      (eLpNorm (u.val : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  refine ⟨memLp_dScale S hΩ_bdd hν0 hp1 hcrit, ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_dScale_le S hΩ_bdd hν0 hp1 hcrit
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ENNReal.toReal_ofReal (norm_nonneg u)] at h

end PosEmbeddings

/-! ### Section 3: Appendix Lemma 5.3(ii) — $L^p(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ -/

section NegEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma negEmb_one_lt_of_subcrit {μ p : ℝ} (hμ0 : 0 ≤ μ) (hμd : 2 * μ < (d : ℝ))
    (hp : 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p) : 1 < p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have h1lt : 1 < 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) := by
    rw [one_lt_div (by linarith)]; linarith
  exact h1lt.trans_le hp

private lemma negEmb_conj {μ p : ℝ} (hμ0 : 0 ≤ μ) (hp1 : 1 < p)
    (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p) :
    let q : ℝ := p / (p - 1)
    1 < q ∧ p.HolderConjugate q ∧
      (2 * μ < (d : ℝ) → q ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * μ)) := by
  intro q
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  refine ⟨(one_lt_div hp_sub).mpr (by linarith),
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl, fun hμd ↦ ?_⟩
  have hden2 : 0 < (d : ℝ) - 2 * μ := sub_pos.mpr hμd
  have hp_mul : 2 * (d : ℝ) ≤ p * ((d : ℝ) + 2 * μ) := (div_le_iff₀ (by linarith)).mp (hcrit hμd)
  rw [show q = p / (p - 1) from rfl, div_le_div_iff₀ hp_sub hden2]
  nlinarith

private lemma holder_setIntegral_dScale_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict ↑Ω)) (v : DScale S μ),
      Integrable (fun x ↦ w x * v.val x) (volume.restrict ↑Ω) ∧
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x| ≤ C * ‖w‖ * ‖v‖ := by
  set q : ℝ := p / (p - 1)
  obtain ⟨hq1, hpq, hq_crit⟩ := negEmb_conj hμ0 hp1 hcrit
  have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal hq1.le
  set emb := dScaleToLpQCLM S hΩ_bdd hμ0 hq1.le hq_crit
  refine ⟨‖emb‖ + 1, by positivity, fun w v ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hw_ae := Lp.aestronglyMeasurable w
  have hv_ae := Lp.aestronglyMeasurable v.val
  have hw_lp : (∫⁻ x, ‖w x‖ₑ ^ p ∂(volume.restrict ↑Ω)) ^ (1 / p) = ENNReal.ofReal ‖w‖ := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hw_ae
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    rw [← h1, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w), ← Lp.norm_def]
  have hv_lp : (∫⁻ x, ‖v.val x‖ₑ ^ q ∂(volume.restrict ↑Ω)) ^ (1 / q) =
      ENNReal.ofReal ‖emb v‖ := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hv_ae
    rw [ENNReal.toReal_ofReal hq_pos.le] at h1
    rw [← h1, ← eLpNorm_congr_ae (dScaleToLpQCLM_ae S hΩ_bdd hμ0 hq1.le hq_crit v),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (emb v)), ← Lp.norm_def]
  have hlin_le : ∫⁻ x, ‖w x * v.val x‖ₑ ∂(volume.restrict ↑Ω) ≤
      ENNReal.ofReal (‖w‖ * ‖emb v‖) := by
    calc ∫⁻ x, ‖w x * v.val x‖ₑ ∂(volume.restrict ↑Ω)
        = ∫⁻ x, ((fun y ↦ ‖w y‖ₑ) * (fun y ↦ ‖v.val y‖ₑ)) x ∂(volume.restrict ↑Ω) :=
          lintegral_congr fun x ↦ by simp only [Pi.mul_apply, eNorm_mul]
      _ ≤ (∫⁻ x, ‖w x‖ₑ ^ p ∂(volume.restrict ↑Ω)) ^ (1 / p) *
            (∫⁻ x, ‖v.val x‖ₑ ^ q ∂(volume.restrict ↑Ω)) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict ↑Ω) hpq
            (f := fun x ↦ ‖w x‖ₑ) (g := fun x ↦ ‖v.val x‖ₑ) hw_ae.eNorm hv_ae.eNorm
      _ = ENNReal.ofReal (‖w‖ * ‖emb v‖) := by
          rw [hw_lp, hv_lp, ← ENNReal.ofReal_mul (norm_nonneg w)]
  refine ⟨⟨hw_ae.mul hv_ae, lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top⟩, ?_⟩
  have h1 := norm_integral_le_lintegral_norm (μ := volume.restrict ↑Ω) (fun x ↦ w x * v.val x)
  have h2 : ∫⁻ x, ENNReal.ofReal ‖w x * v.val x‖ ∂(volume.restrict ↑Ω) =
      ∫⁻ x, ‖w x * v.val x‖ₑ ∂(volume.restrict ↑Ω) :=
    lintegral_congr fun x ↦ by rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg w) (norm_nonneg (emb v)))] at h3
  have hnorm_le : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x| ≤ ‖w‖ * ‖emb v‖ :=
    (Real.norm_eq_abs _).symm ▸ (h2 ▸ h1).trans h3
  calc |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x|
      ≤ ‖w‖ * ‖emb v‖ := hnorm_le
    _ ≤ ‖w‖ * (‖emb‖ * ‖v‖) := mul_le_mul_of_nonneg_left (emb.le_opNorm v) (norm_nonneg w)
    _ ≤ ‖w‖ * ((‖emb‖ + 1) * ‖v‖) := by gcongr; linarith
    _ = (‖emb‖ + 1) * ‖w‖ * ‖v‖ := by ring

/-- Continuous dual embedding $L^p(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ for $\mu \ge 0$
and $p \ge \frac{2d}{d + 2\mu}$ (when $2\mu < d$) or $p > 1$ (when $d \le 2\mu$), generalizing
Appendix Lemma 5.3(ii) of `arXiv:2108.07681v1` including the critical case $\mu = d / 2$. -/
def lpToDNegScale (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      DNegScale S μ :=
  let hspec := holder_setIntegral_dScale_le S hΩ_bdd hμ0 hp1 hcrit
  let toDNeg (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict ↑Ω)) : DNegScale S μ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x
        map_add' := fun v₁ v₂ ↦ by
          have hc : (fun x ↦ w x * (v₁ + v₂).val x) =ᵐ[volume.restrict ↑Ω]
              fun x ↦ w x * v₁.val x + w x * v₂.val x :=
            (Lp.coeFn_add v₁.val v₂.val).mono fun x hx ↦ by
              dsimp only; rw [HilbertBasis.HilbertScale.val_add, hx, Pi.add_apply, mul_add]
          rw [integral_congr_ae hc,
            integral_add (hspec.choose_spec.2 w v₁).1 (hspec.choose_spec.2 w v₂).1]
        map_smul' := fun c v ↦ by
          have hc : (fun x ↦ w x * (c • v).val x) =ᵐ[volume.restrict ↑Ω]
              fun x ↦ c * (w x * v.val x) :=
            (Lp.coeFn_smul c v.val).mono fun x hx ↦ by
              dsimp only; rw [HilbertBasis.HilbertScale.val_smul, hx, Pi.smul_apply, smul_eq_mul]
              ring
          rw [integral_congr_ae hc, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      (hspec.choose * ‖w‖) fun v ↦ (hspec.choose_spec.2 w v).2
  LinearMap.mkContinuous
    { toFun := toDNeg
      map_add' := fun w₁ w₂ ↦ by
        ext v
        change (∫ x in ↑Ω, (w₁ + w₂) x * v.val x) =
          (∫ x in ↑Ω, w₁ x * v.val x) + ∫ x in ↑Ω, w₂ x * v.val x
        have hc : (fun x ↦ (w₁ + w₂) x * v.val x) =ᵐ[volume.restrict ↑Ω]
            fun x ↦ w₁ x * v.val x + w₂ x * v.val x :=
          (Lp.coeFn_add w₁ w₂).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hc,
          integral_add (hspec.choose_spec.2 w₁ v).1 (hspec.choose_spec.2 w₂ v).1]
      map_smul' := fun c w ↦ by
        ext v
        change (∫ x in ↑Ω, (c • w) x * v.val x) = c * ∫ x in ↑Ω, w x * v.val x
        have hc : (fun x ↦ (c • w) x * v.val x) =ᵐ[volume.restrict ↑Ω]
            fun x ↦ c * (w x * v.val x) :=
          (Lp.coeFn_smul c w).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hc, integral_const_mul] }
    hspec.choose fun w ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hspec.choose_spec.1.le (norm_nonneg w)) fun v ↦ (hspec.choose_spec.2 w v).2

/-- Integral pairing formula for `lpToDNegScale`:
`lpToDNegScale ... w v = ∫ x in Ω, w x * v.val x`. -/
@[simp]
theorem lpToDNegScale_apply_eq_setIntegral (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : DScale S μ) :
    lpToDNegScale S hΩ_bdd hμ0 hp1 hcrit w v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x := by
  rfl

/-- Positive constant norm estimate for `lpToDNegScale`. -/
theorem norm_lpToDNegScale_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧
      ∀ w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ‖lpToDNegScale S hΩ_bdd hμ0 hp1 hcrit w‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC_pos, hC⟩ := holder_setIntegral_dScale_le S hΩ_bdd hμ0 hp1 hcrit
  refine ⟨C, hC_pos, fun w ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC_pos.le (norm_nonneg w)) fun v ↦ ?_⟩
  rw [lpToDNegScale_apply_eq_setIntegral, Real.norm_eq_abs]
  exact (hC w v).2

/-- Compatibility between `lpToDNegScale` and `lpTwoToDNegScale` whenever two representatives
`w ∈ L^p(Ω)` and `w₂ ∈ L^2(Ω)` agree almost everywhere on `Ω`. -/
theorem lpToDNegScale_eq_lpTwoToDNegScale_of_ae (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hae : (w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] w₂) :
    lpToDNegScale S hΩ_bdd hμ0 hp1 hcrit w = lpTwoToDNegScale S hμ0 w₂ := by
  ext v
  rw [lpToDNegScale_apply_eq_setIntegral, lpTwoToDNegScale_apply_eq_setIntegral]
  exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])

/-- When $p \ge 2$, every $w \in L^p(\Omega)$ restricts to an $L^2(\Omega)$ representative `w₂`
with $w = w₂$ almost everywhere and `lpToDNegScale ... w = lpTwoToDNegScale S hμ0 w₂`. -/
theorem lpToDNegScale_eq_lpTwoToDNegScale (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hp1 : 1 < p) (hcrit : 2 * μ < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : 2 ≤ p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ((w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] w₂) ∧
      lpToDNegScale S hΩ_bdd hμ0 hp1 hcrit w = lpTwoToDNegScale S hμ0 w₂ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hpq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2
  have hw2 : MemLp (w : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict ↑Ω) :=
    (Lp.memLp w).mono_exponent hpq
  refine ⟨hw2.toLp (w : EuclideanSpace ℝ (Fin d) → ℝ), hw2.coeFn_toLp.symm, ?_⟩
  exact lpToDNegScale_eq_lpTwoToDNegScale_of_ae S hΩ_bdd hμ0 hp1 hcrit w _ hw2.coeFn_toLp.symm

/-- Appendix Lemma 5.3(ii) (`arXiv:2108.07681v1`): for $0 \le \mu < d/2$ and
$p \ge \frac{2d}{d + 2\mu}$, $L^p(\Omega) \hookrightarrow D^{-\mu}(\Omega)$ continuously. -/
theorem lemma6_2_neg (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {μ p : ℝ} (hμ0 : 0 ≤ μ)
    (hμd : 2 * μ < (d : ℝ)) (hp : 2 * (d : ℝ) / ((d : ℝ) + 2 * μ) ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (T : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
        DNegScale S μ) (C : ℝ),
      0 < C ∧ (∀ w v, T w v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x) ∧
        ∀ w, ‖T w‖ ≤ C * ‖w‖ := by
  have hp1 := negEmb_one_lt_of_subcrit hμ0 hμd hp
  obtain ⟨C, hC_pos, hC⟩ := norm_lpToDNegScale_le S hΩ_bdd hμ0 hp1 (fun _ ↦ hp)
  exact ⟨lpToDNegScale S hΩ_bdd hμ0 hp1 (fun _ ↦ hp), C, hC_pos,
    fun w v ↦ lpToDNegScale_apply_eq_setIntegral S hΩ_bdd hμ0 hp1 (fun _ ↦ hp) w v, hC⟩

end NegEmbeddings
/-! ### Section 4: Explicit Disproof of `main.tex:607` in Dimension $d = 2$ -/
section Disproof607
private noncomputable def disproofBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private noncomputable def disproofScaleFun (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  disproofBump ((4 : ℝ) ^ j • x)

private lemma disproof_scale_mul (j : ℕ) (r : ℝ) : (4 : ℝ) ^ j * (r * (4⁻¹ : ℝ) ^ j) = r := by
  rw [← mul_assoc, mul_comm ((4 : ℝ) ^ j), mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by positivity), one_pow, mul_one]

private lemma disproofScaleFun_support_subset (j : ℕ) :
    Function.support (disproofScaleFun j) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j) := by
  intro x hx; rw [mem_closedBall_zero_iff]; by_contra! hlt
  apply hx; apply disproofBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) = (4 : ℝ) ^ j * ((1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j) := (disproof_scale_mul j _).symm
    _ ≤ (4 : ℝ) ^ j * ‖x‖ := mul_le_mul_of_nonneg_left hlt.le (by positivity)

private noncomputable def disproofTestFun (j : ℕ) :
    TestFunction ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ ℝ ⊤ where
  toFun := disproofScaleFun j
  contDiff' := (disproofBump.contDiff (n := ⊤)).comp (contDiff_const_smul ((4 : ℝ) ^ j))
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (disproofScaleFun_support_subset j)
  tsupport_subset' :=
    (closure_minimal (disproofScaleFun_support_subset j) isClosed_closedBall).trans fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx; rw [Opens.coe_mk, mem_ball_zero_iff]
      have hpow : (4⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith

private lemma gradient_disproofScaleFun_eq_zero_of_out {j : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j)) :
    gradient (disproofScaleFun j) x = 0 :=
  (Filter.EventuallyEq.gradient_eq (Filter.eventually_of_mem
    (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun _ hy ↦
      Classical.not_not.mp fun hne ↦ hy (disproofScaleFun_support_subset j hne))).trans
    (gradient_const x 0)

private lemma gradient_disproofScaleFun_eq_zero_of_in {j : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ j)) :
    gradient (disproofScaleFun j) x = 0 := by
  refine (Filter.EventuallyEq.gradient_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ ?_)).trans (gradient_const x 1)
  apply disproofBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [mem_ball_zero_iff] at hy
  exact (mul_le_mul_of_nonneg_left hy.le (by positivity)).trans_eq (disproof_scale_mul j _)

private lemma inner_gradient_disproofScaleFun_eq_zero {i j : ℕ} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (disproofScaleFun i) x, gradient (disproofScaleFun j) x⟫_ℝ = 0 := by
  wlog hlt : i < j generalizing i j
  · rw [real_inner_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j)
  · have hj : (4⁻¹ : ℝ) ^ j ≤ (4⁻¹ : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    rw [pow_succ'] at hj
    have hrad : (1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j < (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ i := by
      nlinarith [show (0 : ℝ) < (4⁻¹ : ℝ) ^ i by positivity]
    have hx' : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ i) := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
    rw [gradient_disproofScaleFun_eq_zero_of_in hx', inner_zero_left]
  · rw [gradient_disproofScaleFun_eq_zero_of_out hx, inner_zero_right]

private lemma norm_gradient_disproofScaleFun_sq_integral (j : ℕ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖gradient (disproofScaleFun j) x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖gradient (disproofBump : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
  have hcompl : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖gradient (disproofScaleFun j) x‖ ^ 2 = 0 := fun x hx ↦ by
    have hnot : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * (4⁻¹ : ℝ) ^ j) := by
      intro hmem; apply hx; rw [mem_closedBall_zero_iff] at hmem; rw [mem_ball_zero_iff]
      have hpow : (4⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    rw [gradient_disproofScaleFun_eq_zero_of_out hnot, norm_zero, sq, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hnorm_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖gradient (disproofScaleFun j) x‖ ^ 2 = ((4 : ℝ) ^ j) ^ 2 *
        ‖gradient (disproofBump : EuclideanSpace ℝ (Fin 2) → ℝ) ((4 : ℝ) ^ j • x)‖ ^ 2 := fun x ↦ by
    set c : ℝ := (4 : ℝ) ^ j
    have hd1 := ((disproofBump.contDiff (n := 1)).differentiable (by simp)).differentiableAt
      |>.hasFDerivAt (x := c • x)
    have hd2 := (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt (x := x)
    have hfd : fderiv ℝ (disproofScaleFun j) x =
        c • fderiv ℝ (disproofBump : EuclideanSpace ℝ (Fin 2) → ℝ) (c • x) := by
      rw [show disproofScaleFun j = (disproofBump : EuclideanSpace ℝ (Fin 2) → ℝ) ∘
          (fun y ↦ c • y) from rfl, (hd1.comp x hd2).fderiv,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd, norm_smul, Real.norm_of_nonneg (by positivity),
      ← TauCeti.norm_gradient_eq_norm_fderiv, mul_pow]
  simp_rw [hnorm_pt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume
      (fun x ↦ ‖gradient (disproofBump : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) ((4 : ℝ) ^ j)
      (hR := by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Explicit refutation in dimension $d = 2$ of the auxiliary inclusion
$L^1(B(0,1)) \hookrightarrow D^{-1}(B(0,1))$ claimed at line 607 of `arXiv:2108.07681v1`. -/
theorem disproof_main607_l1_not_embed_dNegOne_2d
    (S : DirichletSpectrum ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 1 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
        (u : DScale S 1),
        |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x * u.val x| ≤
          C * ‖f‖ * ‖u‖ := by
  rintro ⟨C, hC0, hbound⟩
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
  let w : ℕ → W1p0 volume Ω₂ 2 := fun j ↦
    ⟨W1p.ofTestFunctionₗ volume Ω₂ 2 (disproofTestFun j),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (disproofTestFun j)⟩
  let u : ℕ → DScale S 1 := fun j ↦ (dOneEquivW1p0 S).symm (w j)
  have hu_inner : ∀ i j : ℕ, ⟪u i, u j⟫_ℝ = ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪gradient (disproofScaleFun i) x, gradient (disproofScaleFun j) x⟫_ℝ := fun i j ↦ by
    have h1 := dirichletForm_dOneEquivW1p0 S (u i) (u j)
    simp only [u, (dOneEquivW1p0 S).apply_symm_apply] at h1
    rw [← h1, W1p0.dirichletForm_apply]
    refine setIntegral_congr_ae measurableSet_ball ?_
    rw [W1p.gradient_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ]
    have haei := (ae_restrict_iff' measurableSet_ball).mp
      (gradientTestFunctionLp_apply_ae (mu := volume) 2 (disproofTestFun i))
    have haej := (ae_restrict_iff' measurableSet_ball).mp
      (gradientTestFunctionLp_apply_ae (mu := volume) 2 (disproofTestFun j))
    filter_upwards [haei, haej] with x hxi hxj hxΩ
    rw [hxi hxΩ, hxj hxΩ]; rfl
  have hu_orth : ∀ i j : ℕ, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [hu_inner i j]; simp_rw [inner_gradient_disproofScaleFun_eq_zero hij]; simp
  have hu_norm_sq : ∀ j : ℕ, ‖u j‖ ^ 2 = ‖u 0‖ ^ 2 := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu_inner j j, hu_inner 0 0]
    simp only [Ω₂, Opens.coe_mk, real_inner_self_eq_norm_sq,
      norm_gradient_disproofScaleFun_sq_integral]
  have hu0_pos : 0 < ‖u 0‖ := by
    rw [norm_pos_iff]; intro hu0
    have hw0 : (w 0 : W1p volume Ω₂ 2) = 0 := by
      have h := congrArg (fun z : DScale S 1 ↦ (dOneEquivW1p0 S z : W1p volume Ω₂ 2)) hu0
      simpa only [u, (dOneEquivW1p0 S).apply_symm_apply, map_zero, ZeroMemClass.coe_zero] using h
    have hae := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω₂) (p := 2)
      (disproofTestFun 0)
    change W1p.value (w 0 : W1p volume Ω₂ 2) =ᵐ[volume.restrict ↑Ω₂] disproofScaleFun 0 at hae
    rw [hw0, ← W1p.valueL_apply, map_zero] at hae
    have hB_pos : 0 < volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
      have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆
          (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
        ball_subset_ball (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub]
      exact Metric.measure_ball_pos _ _ (by norm_num)
    have hz : ⇑(0 : Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))))
        =ᵐ[volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))] 0 := Lp.coeFn_zero _ _ _
    have hB_ae : ∀ᵐ x ∂volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))),
        x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
      filter_upwards [hae, hz] with x hx hz hmem
      have h1 : disproofScaleFun 0 x = 1 := by
        rw [disproofScaleFun, pow_zero, one_smul]
        exact disproofBump.one_of_mem_closedBall (ball_subset_closedBall hmem)
      rw [← hx, hz, Pi.zero_apply] at h1; linarith
    exact hB_pos.ne' (measure_mono_null (fun x hx ↦ not_not.mpr hx) hB_ae)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C * ‖u 0‖) ^ 2)
  let N' : ℕ := N + 1
  let U : DScale S 1 := ∑ j ∈ Finset.range N', u j
  have hU_norm : ‖U‖ = Real.sqrt (N' : ℝ) * ‖u 0‖ := by
    have hU_sq : ‖U‖ ^ 2 = (N' : ℝ) * ‖u 0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [U]; rw [sum_inner]; simp_rw [inner_sum]
      calc ∑ i ∈ Finset.range N', ∑ j ∈ Finset.range N', ⟪u i, u j⟫_ℝ
          = ∑ i ∈ Finset.range N', ⟪u i, u i⟫_ℝ := Finset.sum_congr rfl fun i hi ↦
              Finset.sum_eq_single i (fun j _ hji ↦ hu_orth i j hji.symm) (fun h ↦ absurd hi h)
        _ = (N' : ℝ) * ‖u 0‖ ^ 2 := by
            simp only [real_inner_self_eq_norm_sq, hu_norm_sq, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
    rw [← Real.sqrt_sq (norm_nonneg U), hU_sq,
      Real.sqrt_mul (Nat.cast_nonneg N'), Real.sqrt_sq hu0_pos.le]
  let r : ℝ := (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ N'
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by
    have : (4⁻¹ : ℝ) ^ N' ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    dsimp only [r]; linarith
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 r
  have hm_pos : 0 < (volume B).toReal := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
  have hm_res : (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) B = volume B := by
    dsimp only [B, Ω₂]
    rw [Opens.coe_mk, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hr_le)]
  let m : ℝ := (volume B).toReal
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator fun _ ↦ m⁻¹
  have heLp_g : eLpNorm g 1 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
    rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet one_ne_zero
        ENNReal.one_ne_top, hm_res, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
      Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
  have hg_mem : MemLp g 1 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [MemLp, heLp_g]; exact ENNReal.one_lt_top
  let f : Lp ℝ 1 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) := hg_mem.toLp g
  have hf_norm : ‖f‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg_mem.coeFn_toLp, heLp_g, ENNReal.toReal_one]
  have hU_val : (U.val : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict ↑Ω₂]
      fun x ↦ ∑ j ∈ Finset.range N', disproofScaleFun j x := by
    have hcoe : ((dOneEquivW1p0 S U : W1p0 volume Ω₂ 2) : W1p volume Ω₂ 2) =
        ∑ j ∈ Finset.range N', (w j : W1p volume Ω₂ 2) := by
      simp only [U, u, map_sum, (dOneEquivW1p0 S).apply_symm_apply, Submodule.coe_sum]
    have hae_sum := W1p.value_finsetSum_ae (Finset.range N') fun j ↦ (w j : W1p volume Ω₂ 2)
    have hae_j : ∀ j : ℕ, (W1p.value (w j : W1p volume Ω₂ 2) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict ↑Ω₂] disproofScaleFun j := fun j ↦ W1p.value_ofTestFunctionₗ_ae _
    filter_upwards [hae_sum, ae_all_iff.mpr hae_j] with x hx hxj
    rw [← value_dOneEquivW1p0 S U, hcoe, hx]
    exact Finset.sum_congr rfl fun j _ ↦ hxj j
  have hint_eq : ∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))), f x * U.val x = (N' : ℝ) := by
    have hcongr : (fun x ↦ f x * U.val x) =ᵐ[volume.restrict ↑Ω₂]
        B.indicator fun _ ↦ m⁻¹ * (N' : ℝ) := by
      filter_upwards [hg_mem.coeFn_toLp, hU_val] with x hfx hUx
      rw [hfx, hUx]
      by_cases hx : x ∈ B
      · simp only [g, Set.indicator_of_mem hx]
        have h1 : ∀ j ∈ Finset.range N', disproofScaleFun j x = 1 := fun j hj ↦ by
          apply disproofBump.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hpow : (4⁻¹ : ℝ) ^ N' ≤ (4⁻¹ : ℝ) ^ j :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Finset.mem_range.mp hj).le
          exact (mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.mp hx).le.trans (by
            dsimp only [disproofBump, r]; gcongr)) (by positivity)).trans_eq
            (disproof_scale_mul j _)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · simp only [g, Set.indicator_of_notMem hx, zero_mul]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_ball, setIntegral_const,
      MeasureTheory.measureReal_def, hm_res, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hm_pos.ne', one_mul]
  have hcontra := hbound f U
  change |∫ x in (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))), f x * U.val x| ≤ C * ‖f‖ * ‖U‖ at hcontra
  rw [hint_eq, hf_norm, hU_norm, abs_of_nonneg (Nat.cast_nonneg N'), mul_one] at hcontra
  have hlt : C * ‖u 0‖ < Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_sq (mul_nonneg hC0 (norm_nonneg _))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (hN_gt.trans (by exact_mod_cast Nat.lt_succ_self N))
  nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg N'),
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))]
end Disproof607
end Papers.arxiv_2108_07681
