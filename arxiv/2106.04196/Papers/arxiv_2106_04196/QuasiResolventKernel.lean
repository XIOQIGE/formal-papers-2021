module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Semiclassical Analysis in the Limit Circle Case: Quasiresolvent Integral Kernel

Construction and basic analytical properties of the Hilbert–Schmidt quasiresolvent
$\mathcal{R}(z)$ (`\label{eq:RR11}`), its adjoint relation
$\mathcal{R}(z)^* = \mathcal{R}(\bar{z})$, pointwise differentiability (`\label{eq:RR12}`), and
boundary values at $x = 0$ (`\label{eq:r01}`, `\label{eq:r02}`).

## Main declarations

* `Papers.«arxiv-2106.04196».regPhiL2`, `Papers.«arxiv-2106.04196».regThetaL2`:
  embeddings of $\varphi_z, \theta_z$ into $L^2(\mathbb{R}_+)$.
* `Papers.«arxiv-2106.04196».quasiResolvent`: bounded Hilbert–Schmidt quasiresolvent
  $\mathcal{R}(z) \in \mathcal{B}(L^2(\mathbb{R}_+))$.
* `Papers.«arxiv-2106.04196».quasiResolvent_adjoint`,
  `Papers.«arxiv-2106.04196».hilbertSchmidtEnergy_quasiResolvent_ne_top`,
  `Papers.«arxiv-2106.04196».isCompactOperator_quasiResolvent`:
  Hilbert–Schmidt, compactness, and adjoint properties.
* `Papers.«arxiv-2106.04196».hasDerivWithinAt_quasiResolventFn`,
  `Papers.«arxiv-2106.04196».quasiResolventFn_zero`,
  `Papers.«arxiv-2106.04196».quasiResolventFnDeriv_zero`,
  `Papers.«arxiv-2106.04196».satisfiesBCZero_quasiResolventFn`:
  pointwise differentiability and boundary values at $x = 0$.
-/

namespace Papers.arxiv_2106_04196

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology InnerProductSpace

/-- The regular solution $\varphi_z$ as an element of $L^2(\mathbb{R}_+)$. -/
def regPhiL2 {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) : L2HalfLine :=
  toL2HalfLine (memLp2_of_continuousOn_integrableOn_norm_sq
    (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u (hl2 z).1)

theorem regPhiL2_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    regPhiL2 hcoeff α hl2 z = toL2HalfLine (memLp2_of_continuousOn_integrableOn_norm_sq
      (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u (hl2 z).1) := by
  rw [regPhiL2]

theorem coeFn_regPhiL2_ae {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    (regPhiL2 hcoeff α hl2 z : ℝ → ℂ) =ᵐ[halfLineMeasure] SturmLiouville.regPhi p q α z :=
  coeFn_toL2HalfLine_ae _

/-- The complementary canonical solution $\theta_z$ as an element of $L^2(\mathbb{R}_+)$. -/
def regThetaL2 {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) : L2HalfLine :=
  toL2HalfLine (memLp2_of_continuousOn_integrableOn_norm_sq
    (SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u (hl2 z).2)

theorem regThetaL2_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    regThetaL2 hcoeff α hl2 z = toL2HalfLine (memLp2_of_continuousOn_integrableOn_norm_sq
      (SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u (hl2 z).2) := by
  rw [regThetaL2]

theorem coeFn_regThetaL2_ae {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    (regThetaL2 hcoeff α hl2 z : ℝ → ℂ) =ᵐ[halfLineMeasure] SturmLiouville.regTheta p q α z :=
  coeFn_toL2HalfLine_ae _

private def prodKernelFn (Θ Φ : L2HalfLine) (q : ℝ × ℝ) : ℂ :=
  if q.2 < q.1 then (Θ : ℝ → ℂ) q.1 * (Φ : ℝ → ℂ) q.2 else (Φ : ℝ → ℂ) q.1 * (Θ : ℝ → ℂ) q.2

private lemma memLp_prodKernelFn (Θ Φ : L2HalfLine) :
    MemLp (prodKernelFn Θ Φ) 2 (halfLineMeasure.prod halfLineMeasure) := by
  have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (Θ : ℝ → ℂ) q.1 * (Φ : ℝ → ℂ) q.2)
      (halfLineMeasure.prod halfLineMeasure) :=
    ((Lp.aestronglyMeasurable Θ).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable Φ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (Φ : ℝ → ℂ) q.1 * (Θ : ℝ → ℂ) q.2)
      (halfLineMeasure.prod halfLineMeasure) :=
    ((Lp.aestronglyMeasurable Φ).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable Θ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmeas : AEStronglyMeasurable (prodKernelFn Θ Φ) (halfLineMeasure.prod halfLineMeasure) := by
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    refine ((h1.indicator hS).add (h2.indicator hS.compl)).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Pi.add_apply, Set.indicator, prodKernelFn, S, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hq : q.2 < q.1 <;> simp [hq]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hΘ_sq : Integrable (fun x ↦ ‖(Θ : ℝ → ℂ) x‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Θ)).mp (Lp.memLp Θ)
  have hΦ_sq : Integrable (fun x ↦ ‖(Φ : ℝ → ℂ) x‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
  refine ((hΘ_sq.mul_prod hΦ_sq).add (hΦ_sq.mul_prod hΘ_sq)).mono' (hmeas.norm.pow 2)
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [prodKernelFn, Pi.add_apply]
  split_ifs <;> simp only [norm_mul, mul_pow] <;>
    linarith [mul_nonneg (sq_nonneg ‖(Θ : ℝ → ℂ) q.1‖) (sq_nonneg ‖(Φ : ℝ → ℂ) q.2‖),
      mul_nonneg (sq_nonneg ‖(Φ : ℝ → ℂ) q.1‖) (sq_nonneg ‖(Θ : ℝ → ℂ) q.2‖)]

private def prodKernelLp (Θ Φ : L2HalfLine) : Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  (memLp_prodKernelFn Θ Φ).toLp (prodKernelFn Θ Φ)

private lemma coeFn_prodKernelLp (Θ Φ : L2HalfLine) :
    (prodKernelLp Θ Φ : ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      prodKernelFn Θ Φ :=
  (memLp_prodKernelFn Θ Φ).coeFn_toLp

private lemma norm_prodKernelLp_le (Θ Φ : L2HalfLine) :
    ‖prodKernelLp Θ Φ‖ ≤ 2 * ‖Θ‖ * ‖Φ‖ := by
  have hΘ_sq : Integrable (fun x ↦ ‖(Θ : ℝ → ℂ) x‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Θ)).mp (Lp.memLp Θ)
  have hΦ_sq : Integrable (fun x ↦ ‖(Φ : ℝ → ℂ) x‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Φ)).mp (Lp.memLp Φ)
  have hk_sq : Integrable (fun q : ℝ × ℝ ↦ ‖(prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q‖ ^ 2)
      (halfLineMeasure.prod halfLineMeasure) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hsq : ‖prodKernelLp Θ Φ‖ ^ 2 ≤ 2 * (‖Θ‖ ^ 2 * ‖Φ‖ ^ 2) := by
    have h1 : ‖prodKernelLp Θ Φ‖ ^ 2 =
        ∫ q : ℝ × ℝ, ‖(prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q‖ ^ 2
          ∂(halfLineMeasure.prod halfLineMeasure) := by
      have hre := congrArg Complex.re (L2.inner_def (prodKernelLp Θ Φ) (prodKernelLp Θ Φ))
      rw [inner_self_eq_norm_sq_to_K] at hre
      have hfun : (fun q : ℝ × ℝ ↦
          ⟪(prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q, (prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q⟫_ℂ) =
          fun q ↦ Complex.ofRealCLM (‖(prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q‖ ^ 2) := by
        ext q
        rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofRealCLM_apply, Complex.ofReal_pow]
      rw [hfun, Complex.ofRealCLM.integral_comp_comm hk_sq, Complex.ofRealCLM_apply,
        Complex.ofReal_re] at hre
      exact_mod_cast hre
    rw [h1]
    calc ∫ q : ℝ × ℝ, ‖(prodKernelLp Θ Φ : ℝ × ℝ → ℂ) q‖ ^ 2
            ∂(halfLineMeasure.prod halfLineMeasure)
        ≤ ∫ q : ℝ × ℝ,
            (‖(Θ : ℝ → ℂ) q.1‖ ^ 2 * ‖(Φ : ℝ → ℂ) q.2‖ ^ 2 +
              ‖(Φ : ℝ → ℂ) q.1‖ ^ 2 * ‖(Θ : ℝ → ℂ) q.2‖ ^ 2)
            ∂(halfLineMeasure.prod halfLineMeasure) := by
          refine integral_mono_ae hk_sq ((hΘ_sq.mul_prod hΦ_sq).add (hΦ_sq.mul_prod hΘ_sq)) ?_
          filter_upwards [coeFn_prodKernelLp Θ Φ] with q hq
          rw [hq]; dsimp only [prodKernelFn, Pi.add_apply]
          split_ifs <;> simp only [norm_mul, mul_pow] <;>
            linarith [mul_nonneg (sq_nonneg ‖(Θ : ℝ → ℂ) q.1‖) (sq_nonneg ‖(Φ : ℝ → ℂ) q.2‖),
              mul_nonneg (sq_nonneg ‖(Φ : ℝ → ℂ) q.1‖) (sq_nonneg ‖(Θ : ℝ → ℂ) q.2‖)]
      _ = 2 * (‖Θ‖ ^ 2 * ‖Φ‖ ^ 2) := by
          rw [integral_add (hΘ_sq.mul_prod hΦ_sq) (hΦ_sq.mul_prod hΘ_sq),
            MeasureTheory.integral_prod_mul (f := fun x ↦ ‖(Θ : ℝ → ℂ) x‖ ^ 2)
              (g := fun y ↦ ‖(Φ : ℝ → ℂ) y‖ ^ 2),
            MeasureTheory.integral_prod_mul (f := fun x ↦ ‖(Φ : ℝ → ℂ) x‖ ^ 2)
              (g := fun y ↦ ‖(Θ : ℝ → ℂ) y‖ ^ 2),
            ← norm_sq_L2HalfLine_eq_integral Θ, ← norm_sq_L2HalfLine_eq_integral Φ]; ring
  have hsq2 : ‖prodKernelLp Θ Φ‖ ^ 2 ≤ (2 * ‖Θ‖ * ‖Φ‖) ^ 2 := by
    nlinarith [sq_nonneg (‖Θ‖ * ‖Φ‖)]
  exact (abs_le_of_sq_le_sq' hsq2 (by positivity)).2

private def prodKernelBilin :
    L2HalfLine →L[ℂ] L2HalfLine →L[ℂ] Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  LinearMap.mkContinuous₂
    { toFun := fun Θ ↦
        { toFun := fun Φ ↦ prodKernelLp Θ Φ
          map_add' := fun Φ₁ Φ₂ ↦ by
            ext1
            refine (coeFn_prodKernelLp Θ (Φ₁ + Φ₂)).trans ?_
            filter_upwards [Lp.coeFn_add (prodKernelLp Θ Φ₁) (prodKernelLp Θ Φ₂),
              coeFn_prodKernelLp Θ Φ₁, coeFn_prodKernelLp Θ Φ₂,
              Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add Φ₁ Φ₂),
              Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add Φ₁ Φ₂)]
              with q hadd h1 h2 hfst hsnd
            dsimp only [Function.comp_apply] at hfst hsnd
            rw [hadd, Pi.add_apply, h1, h2]
            dsimp only [prodKernelFn]; rw [hfst, hsnd, Pi.add_apply, Pi.add_apply]
            split_ifs <;> ring
          map_smul' := fun c Φ ↦ by
            ext1
            refine (coeFn_prodKernelLp Θ (c • Φ)).trans ?_
            filter_upwards [Lp.coeFn_smul c (prodKernelLp Θ Φ), coeFn_prodKernelLp Θ Φ,
              Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c Φ),
              Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c Φ)]
              with q hsmul h1 hfst hsnd
            dsimp only [RingHom.id_apply, Function.comp_apply] at hfst hsnd ⊢
            rw [hsmul, Pi.smul_apply, h1, smul_eq_mul]
            dsimp only [prodKernelFn]; rw [hfst, hsnd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
              smul_eq_mul]
            split_ifs <;> ring }
      map_add' := fun Θ₁ Θ₂ ↦ by
        ext Φ
        refine (coeFn_prodKernelLp (Θ₁ + Θ₂) Φ).trans ?_
        filter_upwards [Lp.coeFn_add (prodKernelLp Θ₁ Φ) (prodKernelLp Θ₂ Φ),
          coeFn_prodKernelLp Θ₁ Φ, coeFn_prodKernelLp Θ₂ Φ,
          Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add Θ₁ Θ₂),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add Θ₁ Θ₂)]
          with q hadd h1 h2 hfst hsnd
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Function.comp_apply] at hfst hsnd ⊢
        rw [hadd, Pi.add_apply, h1, h2]
        dsimp only [prodKernelFn]; rw [hfst, hsnd, Pi.add_apply, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c Θ ↦ by
        ext Φ
        refine (coeFn_prodKernelLp (c • Θ) Φ).trans ?_
        filter_upwards [Lp.coeFn_smul c (prodKernelLp Θ Φ), coeFn_prodKernelLp Θ Φ,
          Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c Θ),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c Θ)]
          with q hsmul h1 hfst hsnd
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Function.comp_apply] at hfst hsnd ⊢
        rw [hsmul, Pi.smul_apply, h1, smul_eq_mul]
        dsimp only [prodKernelFn]; rw [hfst, hsnd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        split_ifs <;> ring }
    2 (fun Θ Φ ↦ norm_prodKernelLp_le Θ Φ)

/-- The bounded quasiresolvent operator $\mathcal{R}(z) \in \mathcal{B}(L^2(\mathbb{R}_+))$
defined by formula (`\label{eq:RR11}`). -/
def quasiResolvent {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    L2HalfLine →L[ℂ] L2HalfLine :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    (prodKernelBilin (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z))


theorem coeFn_quasiResolvent_ae {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    (quasiResolvent hcoeff α hl2 z h : ℝ → ℂ) =ᵐ[halfLineMeasure] quasiResolventFn p q α z h := by
  let K := prodKernelBilin (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z)
  have hK_ae : (K : ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) :=
    coeFn_prodKernelLp _ _
  have hslice : ∀ᵐ x ∂halfLineMeasure,
      (fun y ↦ (K : ℝ × ℝ → ℂ) (x, y)) =ᵐ[halfLineMeasure]
        fun y ↦ prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) :=
    Measure.ae_ae_of_ae_prod hK_ae
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K h, hslice,
    coeFn_regThetaL2_ae hcoeff α hl2 z, coeFn_regPhiL2_ae hcoeff α hl2 z,
    ae_restrict_mem measurableSet_Ioi] with x hq hkx hΘx hΦx hx
  have hx0 : 0 < x := hx
  have hq' : (quasiResolvent hcoeff α hl2 z h : ℝ → ℂ) x =
      ∫ y in Set.Ioi (0 : ℝ), (K : ℝ × ℝ → ℂ) (x, y) * (h : ℝ → ℂ) y := hq
  rw [hq']
  have hint_prod : (∫ y in Set.Ioi (0 : ℝ), (K : ℝ × ℝ → ℂ) (x, y) * (h : ℝ → ℂ) y) =
      ∫ y in Set.Ioi (0 : ℝ),
        prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) *
          (h : ℝ → ℂ) y := by
    refine integral_congr_ae ?_
    filter_upwards [hkx] with y hy; rw [hy]
  rw [hint_prod]
  have hΦh : IntegrableOn (fun y ↦ (regPhiL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y)
      (Set.Ioi 0) :=
    (Lp.memLp _).integrable_mul (Lp.memLp h)
  have hΘh : IntegrableOn (fun y ↦ (regThetaL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y)
      (Set.Ioi 0) :=
    (Lp.memLp _).integrable_mul (Lp.memLp h)
  have h_ioo : IntegrableOn
      (fun y ↦ prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) *
        (h : ℝ → ℂ) y) (Set.Ioo (0 : ℝ) x) :=
    Integrable.congr ((hΦh.mono_set Ioo_subset_Ioi_self).const_mul
      ((regThetaL2 hcoeff α hl2 z : ℝ → ℂ) x))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
        dsimp only [prodKernelFn]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd hy.2 h']; ring)
  have h_ici : IntegrableOn
      (fun y ↦ prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) *
        (h : ℝ → ℂ) y) (Set.Ici x) :=
    Integrable.congr ((hΘh.mono_set (Set.Ici_subset_Ioi.mpr hx0)).const_mul
      ((regPhiL2 hcoeff α hl2 z : ℝ → ℂ) x))
      (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦ by
        dsimp only [prodKernelFn]
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd hy (not_le.mpr h')]; ring)
  have hint1 : (∫ y in Set.Ioo (0 : ℝ) x,
      prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) * (h : ℝ → ℂ) y) =
      SturmLiouville.regTheta p q α z x *
        ∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y := by
    have h1 : (∫ y in Set.Ioo (0 : ℝ) x,
        prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) * (h : ℝ → ℂ) y) =
        ∫ y in Set.Ioo (0 : ℝ) x, (regThetaL2 hcoeff α hl2 z : ℝ → ℂ) x *
          ((regPhiL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [prodKernelFn]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd hy.2 h']; ring
    rw [h1, integral_const_mul, hΘx]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
      (coeFn_regPhiL2_ae hcoeff α hl2 z)] with y hy
    rw [hy]
  have hint2 : (∫ y in Set.Ici x,
      prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) * (h : ℝ → ℂ) y) =
      SturmLiouville.regPhi p q α z x *
        ∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y := by
    have h1 : (∫ y in Set.Ici x,
        prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) (x, y) * (h : ℝ → ℂ) y) =
        ∫ y in Set.Ici x, (regPhiL2 hcoeff α hl2 z : ℝ → ℂ) x *
          ((regThetaL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y) := by
      refine setIntegral_congr_fun measurableSet_Ici fun y hy ↦ ?_
      dsimp only [prodKernelFn]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd hy (not_le.mpr h')]; ring
    rw [h1, integral_const_mul, hΦx, integral_Ici_eq_integral_Ioi]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hx0.le)
      (coeFn_regThetaL2_ae hcoeff α hl2 z)] with y hy
    rw [hy]
  have hunion : Set.Ioo (0 : ℝ) x ∪ Set.Ici x = Set.Ioi (0 : ℝ) := by
    ext y; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]; constructor <;> intro h' <;> grind
  rw [← hunion, setIntegral_union (Set.disjoint_left.mpr fun (y : ℝ) (h1 : y ∈ Set.Ioo (0 : ℝ) x)
      (h2 : y ∈ Set.Ici x) ↦ not_lt.mpr h2 h1.2)
    measurableSet_Ici h_ioo h_ici, hint1, hint2]
  simp only [quasiResolventFn_apply]

/-- Adjoint identity $\mathcal{R}(z)^* = \mathcal{R}(\bar{z})$ for the quasiresolvent. -/
theorem quasiResolvent_adjoint {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    (quasiResolvent hcoeff α hl2 z).adjoint =
      quasiResolvent hcoeff α hl2 (starRingEnd ℂ z) := by
  rw [quasiResolvent, MeasureTheory.adjoint_hilbertSchmidtIntegralCLM, quasiResolvent]
  congr 1
  rw [MeasureTheory.adjointKernelL2_eq_iff]
  have hK_ae : (prodKernelBilin (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) :
      ℝ × ℝ → ℂ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      prodKernelFn (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z) :=
    coeFn_prodKernelLp _ _
  have hL_ae : (prodKernelBilin (regThetaL2 hcoeff α hl2 (starRingEnd ℂ z))
      (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z)) : ℝ × ℝ → ℂ)
      =ᵐ[halfLineMeasure.prod halfLineMeasure]
      prodKernelFn (regThetaL2 hcoeff α hl2 (starRingEnd ℂ z))
        (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z)) :=
    coeFn_prodKernelLp _ _
  have hswap_ae :=
    (Measure.measurePreserving_swap (μ := halfLineMeasure)
      (ν := halfLineMeasure)).quasiMeasurePreserving.ae_eq_comp hK_ae
  have hdiag : ∀ᵐ q : ℝ × ℝ ∂(halfLineMeasure.prod halfLineMeasure), q.1 ≠ q.2 := by
    rw [ae_iff, Measure.measure_prod_null]
    · exact Eventually.of_forall fun x ↦
        measure_mono_null (fun y hy ↦ by
          change ¬x ≠ y at hy
          rw [not_not] at hy
          exact hy.symm) (measure_singleton x)
    · convert measurableSet_eq_fun measurable_fst measurable_snd using 1
      · ext q; simp
      · infer_instance
  have hΘ_eq : (regThetaL2 hcoeff α hl2 (starRingEnd ℂ z) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ starRingEnd ℂ ((regThetaL2 hcoeff α hl2 z : ℝ → ℂ) x) := by
    filter_upwards [coeFn_regThetaL2_ae hcoeff α hl2 (starRingEnd ℂ z),
      coeFn_regThetaL2_ae hcoeff α hl2 z, ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
    rw [h1, h2, SturmLiouville.regTheta_conj hcoeff α z (Ioi_subset_Ici_self hx)]
  have hΦ_eq : (regPhiL2 hcoeff α hl2 (starRingEnd ℂ z) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ starRingEnd ℂ ((regPhiL2 hcoeff α hl2 z : ℝ → ℂ) x) := by
    filter_upwards [coeFn_regPhiL2_ae hcoeff α hl2 (starRingEnd ℂ z),
      coeFn_regPhiL2_ae hcoeff α hl2 z, ae_restrict_mem measurableSet_Ioi] with x h1 h2 hx
    rw [h1, h2, SturmLiouville.regPhi_conj hcoeff α z (Ioi_subset_Ici_self hx)]
  filter_upwards [hswap_ae, hL_ae, hdiag,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hΘ_eq,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hΘ_eq,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hΦ_eq,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hΦ_eq] with
    q hK hL hne hΘ1 hΘ2 hΦ1 hΦ2
  dsimp only [Function.comp_apply] at hΘ1 hΘ2 hΦ1 hΦ2
  rw [hL]
  have hKq : starRingEnd ℂ ((prodKernelBilin (regThetaL2 hcoeff α hl2 z)
      (regPhiL2 hcoeff α hl2 z) : ℝ × ℝ → ℂ) q.swap) =
      starRingEnd ℂ (prodKernelFn (regThetaL2 hcoeff α hl2 z)
        (regPhiL2 hcoeff α hl2 z) q.swap) := congrArg (starRingEnd ℂ) hK
  rw [hKq]
  dsimp only [prodKernelFn, Prod.swap]
  rcases lt_trichotomy q.2 q.1 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd hlt (not_lt.mpr h'.le),
      ite_eq_left_iff.mpr fun h' ↦ absurd hlt h', map_mul, hΘ1, hΦ2, mul_comm]
  · exact absurd heq.symm hne
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hgt h',
      ite_eq_right_iff.mpr fun h' ↦ absurd hgt (not_lt.mpr h'.le), map_mul, hΦ1, hΘ2, mul_comm]

/-- The quasiresolvent $\mathcal{R}(z)$ belongs to the Hilbert–Schmidt class. -/
theorem hilbertSchmidtEnergy_quasiResolvent_ne_top {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) {ι : Type*} (b : HilbertBasis ι ℂ L2HalfLine) :
    (quasiResolvent hcoeff α hl2 z).hilbertSchmidtEnergy b ≠ ⊤ :=
  MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b _

/-- The quasiresolvent $\mathcal{R}(z)$ is a compact operator on $L^2(\mathbb{R}_+)$. -/
theorem isCompactOperator_quasiResolvent {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) :
    IsCompactOperator (quasiResolvent hcoeff α hl2 z) :=
  MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

/-- Pointwise derivative (`\label{eq:RR12}`) of the quasiresolvent $(\mathcal{R}(z) h)(x)$:
$$(\mathcal{R}(z) h)'(x) = \theta_z'(x) \int_0^x \varphi_z(y)\,h(y)\,dy
  + \varphi_z'(x) \int_x^\infty \theta_z(y)\,h(y)\,dy.$$ -/
def quasiResolventFnDeriv (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) (x : ℝ) : ℂ :=
  SturmLiouville.regThetaDeriv p q α z x *
      (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
    SturmLiouville.regPhiDeriv p q α z x *
      (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y)

theorem quasiResolventFnDeriv_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) :
    quasiResolventFnDeriv p q α z h = fun x ↦
      SturmLiouville.regThetaDeriv p q α z x *
          (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        SturmLiouville.regPhiDeriv p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) := by
  funext x
  rw [quasiResolventFnDeriv]

@[simp, grind =]
theorem quasiResolventFnDeriv_apply (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) (x : ℝ) :
    quasiResolventFnDeriv p q α z h x =
      SturmLiouville.regThetaDeriv p q α z x *
          (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        SturmLiouville.regPhiDeriv p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) := by
  rw [quasiResolventFnDeriv]

lemma integrableOn_regPhi_mul_Ioi {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    IntegrableOn (fun y ↦ SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun y ↦ (regPhiL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y)
      (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp (regPhiL2 hcoeff α hl2 z)).integrable_mul (Lp.memLp h)
  refine hint.congr_fun_ae ?_
  filter_upwards [coeFn_regPhiL2_ae hcoeff α hl2 z] with y hy
  rw [hy]

lemma integrableOn_regTheta_mul_Ioi {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    IntegrableOn (fun y ↦ SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) (Set.Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun y ↦ (regThetaL2 hcoeff α hl2 z : ℝ → ℂ) y * (h : ℝ → ℂ) y)
      (Set.Ioi (0 : ℝ)) :=
    (Lp.memLp (regThetaL2 hcoeff α hl2 z)).integrable_mul (Lp.memLp h)
  refine hint.congr_fun_ae ?_
  filter_upwards [coeFn_regThetaL2_ae hcoeff α hl2 z] with y hy
  rw [hy]

/-- Pointwise differentiability (`\label{eq:RR12}`) of $(\mathcal{R}(z) h)(x)$ on $[0, \infty)$
with derivative `quasiResolventFnDeriv p q α z h x`. -/
theorem hasDerivWithinAt_quasiResolventFn {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (quasiResolventFn p q α z h) (quasiResolventFnDeriv p q α z h x)
      (Set.Ici (0 : ℝ)) x := by
  have hx0 : 0 ≤ x := hx
  let φ := SturmLiouville.regPhi p q α z
  let θ := SturmLiouville.regTheta p q α z
  let A : ℝ → ℂ := fun t ↦ ∫ y in Set.Ioo (0 : ℝ) t, φ y * (h : ℝ → ℂ) y
  let B : ℝ → ℂ := fun t ↦ ∫ y in Set.Ioi t, θ y * (h : ℝ → ℂ) y
  have hφ_int := integrableOn_regPhi_mul_Ioi hcoeff α hl2 z h
  have hθ_int := integrableOn_regTheta_mul_Ioi hcoeff α hl2 z h
  have hmain : HasDerivWithinAt (fun t ↦ θ t * A x + φ t * B x)
      (quasiResolventFnDeriv p q α z h x) (Set.Ici (0 : ℝ)) x := by
    have hdθ := (SturmLiouville.isSol_regTheta hcoeff α z x hx).1.mul_const (A x)
    have hdφ := (SturmLiouville.isSol_regPhi hcoeff α z x hx).1.mul_const (B x)
    convert hdθ.add hdφ using 1
    simp only [quasiResolventFnDeriv, φ, θ, A, B]
  let E : ℝ → ℂ := fun t ↦ θ t * (A t - A x) + φ t * (B t - B x)
  have hsplit : quasiResolventFn p q α z h = fun t ↦ (θ t * A x + φ t * B x) + E t := by
    ext t; simp only [quasiResolventFn_apply, E, φ, θ, A, B]; ring
  rw [hsplit, ← add_zero (quasiResolventFnDeriv p q α z h x)]
  refine hmain.add ?_
  rw [hasDerivWithinAt_iff_tendsto]
  have hE0 : E x = 0 := by simp [E]
  simp only [hE0, sub_zero, smul_zero]
  let K : Set ℝ := Set.Icc (0 : ℝ) (x + 1)
  have hK_c : IsCompact K := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK_c.exists_bound_of_continuousOn
    ((SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u.mono fun y hy ↦ hy.1)
  obtain ⟨M₂, hM₂⟩ := hK_c.exists_bound_of_continuousOn
    ((SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u.mono fun y hy ↦ hy.1)
  obtain ⟨M₃, hM₃⟩ := hK_c.exists_bound_of_continuousOn
    (((SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos).mono fun y hy ↦ hy.1)
  obtain ⟨M₄, hM₄⟩ := hK_c.exists_bound_of_continuousOn
    (((SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos).mono fun y hy ↦ hy.1)
  let M : ℝ := max (max (max M₁ M₂) (max M₃ M₄)) 0
  have hφ_lip : ∀ y ∈ K, ∀ t ∈ K, ‖φ y - φ t‖ ≤ M * ‖y - t‖ := fun y hy t ht ↦
    (convex_Icc (0 : ℝ) (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (w : ℝ) (hw : w ∈ K) ↦ (SturmLiouville.isSol_regPhi hcoeff α z w hw.1).1.mono
        fun (w' : ℝ) (hw' : w' ∈ K) ↦ hw'.1)
      (fun (w : ℝ) (hw : w ∈ K) ↦ (hM₃ w hw).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_left _ _)))) ht hy
  have hθ_lip : ∀ y ∈ K, ∀ t ∈ K, ‖θ y - θ t‖ ≤ M * ‖y - t‖ := fun y hy t ht ↦
    (convex_Icc (0 : ℝ) (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (w : ℝ) (hw : w ∈ K) ↦ (SturmLiouville.isSol_regTheta hcoeff α z w hw.1).1.mono
        fun (w' : ℝ) (hw' : w' ∈ K) ↦ hw'.1)
      (fun (w : ℝ) (hw : w ∈ K) ↦ (hM₄ w hw).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_left _ _)))) ht hy
  have hh_loc : IntegrableOn (fun y ↦ ‖(h : ℝ → ℂ) y‖) K := by
    have h1 : IntegrableOn (fun y ↦ ‖(h : ℝ → ℂ) y‖) (Set.Ioc (0 : ℝ) (x + 1)) :=
      ((Lp.memLp h).norm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable
        one_le_two
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have hK_mem : K ∈ 𝓝[Set.Ici (0 : ℝ)] x :=
    mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio,
      by simp only [mem_Iio]; linarith,
      fun t ht ↦ ⟨ht.2, by have hlt : t < x + 1 := ht.1; linarith⟩⟩
  have hprim_tendsto : Tendsto (fun t ↦ 2 * M ^ 2 * |∫ y in x..t, ‖(h : ℝ → ℂ) y‖|)
      (𝓝[Set.Ici (0 : ℝ)] x) (𝓝 0) := by
    have hcont : Continuous (fun t ↦ ∫ y in x..t, K.indicator (fun y ↦ ‖(h : ℝ → ℂ) y‖) y) :=
      intervalIntegral.continuous_primitive
        (fun u v ↦ (hh_loc.integrable_indicator measurableSet_Icc).intervalIntegrable) x
    have hlim0 : Tendsto
        (fun t ↦ 2 * M ^ 2 * |∫ y in x..t, K.indicator (fun y ↦ ‖(h : ℝ → ℂ) y‖) y|)
        (𝓝[Set.Ici (0 : ℝ)] x)
        (𝓝 (2 * M ^ 2 * |∫ y in x..x, K.indicator (fun y ↦ ‖(h : ℝ → ℂ) y‖) y|)) :=
      ((continuous_const.mul (continuous_abs.comp hcont)).tendsto x).mono_left nhdsWithin_le_nhds
    simp only [intervalIntegral.integral_same, abs_zero, mul_zero] at hlim0
    refine hlim0.congr' ?_
    filter_upwards [hK_mem] with t ht
    have hcongr : ∫ y in x..t, K.indicator (fun y ↦ ‖(h : ℝ → ℂ) y‖) y =
        ∫ y in x..t, ‖(h : ℝ → ℂ) y‖ :=
      intervalIntegral.integral_congr fun y hy ↦
        Set.indicator_of_mem (uIcc_subset_Icc ⟨hx0, by linarith⟩ ht hy) _
    rw [hcongr]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprim_tendsto
    (Eventually.of_forall fun t ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
  filter_upwards [hK_mem] with t ht
  have ht0 : 0 ≤ t := ht.1
  have hxK : x ∈ K := ⟨hx0, by linarith⟩
  have hker_bnd : ∀ y ∈ K, ‖θ t * φ y - φ t * θ y‖ ≤ 2 * M ^ 2 * ‖y - t‖ := fun y hy ↦ by
    have hsplit_k : θ t * φ y - φ t * θ y = (θ t - θ y) * φ y + θ y * (φ y - φ t) := by ring
    have h1 : ‖θ t - θ y‖ * ‖φ y‖ ≤ (M * ‖t - y‖) * M :=
      mul_le_mul (hθ_lip t ht y hy) ((hM₁ y hy).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _)))) (norm_nonneg _) (by positivity)
    have h2 : ‖θ y‖ * ‖φ y - φ t‖ ≤ M * (M * ‖y - t‖) :=
      mul_le_mul ((hM₂ y hy).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_left _ _)))) (hφ_lip y hy t ht) (norm_nonneg _)
        (by positivity)
    rw [norm_sub_rev t y] at h1
    rw [hsplit_k]
    calc ‖(θ t - θ y) * φ y + θ y * (φ y - φ t)‖
        ≤ ‖θ t - θ y‖ * ‖φ y‖ + ‖θ y‖ * ‖φ y - φ t‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
      _ ≤ 2 * M ^ 2 * ‖y - t‖ := by linarith
  have h_ioc_bnd : ∀ {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hvK : v ≤ x + 1) (c : ℂ)
      (hE_eq : E t = c * ∫ y in Set.Ioc u v, (θ t * φ y - φ t * θ y) * (h : ℝ → ℂ) y)
      (hyt_bnd : ∀ y ∈ Set.Ioc u v, ‖y - t‖ ≤ ‖t - x‖)
      (hint_eq : ∫ y in Set.Ioc u v, ‖(h : ℝ → ℂ) y‖ = |∫ y in x..t, ‖(h : ℝ → ℂ) y‖|),
      ‖c‖ = 1 → ‖E t‖ ≤ (2 * M ^ 2 * ‖t - x‖) * |∫ y in x..t, ‖(h : ℝ → ℂ) y‖| := by
    intro u v hu0 huv hvK c hE_eq hyt_bnd hint_eq hc
    have hsub2 : Set.Ioc u v ⊆ Set.Ioi (0 : ℝ) :=
      (Set.Ioc_subset_Ioc_left hu0).trans Ioc_subset_Ioi_self
    have hdom_int : IntegrableOn (fun y ↦ (2 * M ^ 2 * ‖t - x‖) * ‖(h : ℝ → ℂ) y‖)
        (Set.Ioc u v) :=
      (hh_loc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hu0 hvK))).const_mul _
    have hint_lhs : IntegrableOn (fun y ↦ ‖(θ t * φ y - φ t * θ y) * (h : ℝ → ℂ) y‖)
        (Set.Ioc u v) := by
      have hfun : (fun y ↦ (θ t * φ y - φ t * θ y) * (h : ℝ → ℂ) y) =
          fun y ↦ θ t * (φ y * (h : ℝ → ℂ) y) - φ t * (θ y * (h : ℝ → ℂ) y) := by ext y; ring
      refine hdom_int.mono'
        ((((hφ_int.mono_set hsub2).const_mul (θ t)).sub
          ((hθ_int.mono_set hsub2).const_mul (φ t))).congr
          (Eventually.of_forall fun y ↦ (congrFun hfun y).symm)).norm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
      have hyK : y ∈ K := ⟨hu0.trans hy.1.le, hy.2.trans hvK⟩
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hker_bnd y hyK).trans (mul_le_mul_of_nonneg_left (hyt_bnd y hy) (by positivity)))
        (norm_nonneg _)
    rw [hE_eq, norm_mul, hc, one_mul, ← hint_eq, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_lhs hdom_int measurableSet_Ioc fun y hy ↦ ?_)
    have hyK : y ∈ K := ⟨hu0.trans hy.1.le, hy.2.trans hvK⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hker_bnd y hyK).trans (mul_le_mul_of_nonneg_left (hyt_bnd y hy) (by positivity)))
      (norm_nonneg _)
  have hA_inc : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      A v - A u = ∫ y in Set.Ioc u v, φ y * (h : ℝ → ℂ) y := by
    intro u v hu0 huv
    have hsub2 : Set.Ioc u v ⊆ Set.Ioi (0 : ℝ) :=
      (Set.Ioc_subset_Ioc_left hu0).trans Ioc_subset_Ioi_self
    simp only [A, ← integral_Ioc_eq_integral_Ioo]
    rw [← Set.Ioc_union_Ioc_eq_Ioc hu0 huv, setIntegral_union
      (Set.disjoint_left.mpr fun (y : ℝ) (h1 : y ∈ Set.Ioc (0 : ℝ) u)
        (h2 : y ∈ Set.Ioc u v) ↦ not_lt.mpr h1.2 h2.1)
      measurableSet_Ioc (hφ_int.mono_set Ioc_subset_Ioi_self) (hφ_int.mono_set hsub2),
      add_sub_cancel_left]
  have hB_inc : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      B v - B u = -∫ y in Set.Ioc u v, θ y * (h : ℝ → ℂ) y := by
    intro u v hu0 huv
    have hsub2 : Set.Ioc u v ⊆ Set.Ioi (0 : ℝ) :=
      (Set.Ioc_subset_Ioc_left hu0).trans Ioc_subset_Ioi_self
    simp only [B]
    rw [← Set.Ioc_union_Ioi_eq_Ioi huv, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hθ_int.mono_set hsub2)
      (hθ_int.mono_set (Set.Ioi_subset_Ioi (hu0.trans huv)))]
    simp only [θ]; ring
  have hE_ioc : ∀ {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (c : ℂ),
      A t - A x = c * ∫ y in Set.Ioc u v, φ y * (h : ℝ → ℂ) y →
      B t - B x = -c * ∫ y in Set.Ioc u v, θ y * (h : ℝ → ℂ) y →
      E t = c * ∫ y in Set.Ioc u v, (θ t * φ y - φ t * θ y) * (h : ℝ → ℂ) y := by
    intro u v hu0 huv c hA_sub hB_sub
    have hsub2 : Set.Ioc u v ⊆ Set.Ioi (0 : ℝ) :=
      (Set.Ioc_subset_Ioc_left hu0).trans Ioc_subset_Ioi_self
    simp only [E, hA_sub, hB_sub]
    have hfun : (fun y ↦ (θ t * φ y - φ t * θ y) * (h : ℝ → ℂ) y) =
        fun y ↦ θ t * (φ y * (h : ℝ → ℂ) y) - φ t * (θ y * (h : ℝ → ℂ) y) := by ext y; ring
    rw [hfun, integral_sub ((hφ_int.mono_set hsub2).const_mul (θ t))
      ((hθ_int.mono_set hsub2).const_mul (φ t)), integral_const_mul, integral_const_mul]; ring
  have hEt_le : ‖E t‖ ≤ (2 * M ^ 2 * ‖t - x‖) * |∫ y in x..t, ‖(h : ℝ → ℂ) y‖| := by
    rcases le_total x t with hxt | htx
    · refine h_ioc_bnd hx0 hxt ht.2 1
        (hE_ioc hx0 hxt 1 (by simpa using hA_inc hx0 hxt) (by simpa using hB_inc hx0 hxt))
        (fun y hy ↦ ?_)
        (by rw [intervalIntegral.integral_of_le hxt,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ norm_nonneg _)])
        norm_one
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hy.2),
        abs_of_nonneg (sub_nonneg.mpr hxt)]; linarith [hy.1]
    · refine h_ioc_bnd ht0 htx hxK.2 (-1)
        (hE_ioc ht0 htx (-1) (by have := hA_inc ht0 htx; linear_combination -this)
          (by have := hB_inc ht0 htx; linear_combination -this))
        (fun y hy ↦ ?_)
        (by rw [intervalIntegral.integral_of_ge htx, abs_neg,
          abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun y _ ↦ norm_nonneg _)])
        (by simp)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1.le),
        abs_of_nonpos (sub_nonpos.mpr htx)]; linarith [hy.2]
  by_cases htx_eq : t = x
  · subst htx_eq; simp [hE0]
  · have hpos : 0 < ‖t - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htx_eq)
    calc ‖t - x‖⁻¹ * ‖E t‖
        ≤ ‖t - x‖⁻¹ * ((2 * M ^ 2 * ‖t - x‖) * |∫ y in x..t, ‖(h : ℝ → ℂ) y‖|) :=
          mul_le_mul_of_nonneg_left hEt_le (inv_nonneg.mpr hpos.le)
      _ = 2 * M ^ 2 * |∫ y in x..t, ‖(h : ℝ → ℂ) y‖| := by
          rw [mul_comm (2 * M ^ 2) ‖t - x‖, mul_assoc, ← mul_assoc ‖t - x‖⁻¹ ‖t - x‖,
            inv_mul_cancel₀ hpos.ne', one_mul]

/-- Continuity of $x \mapsto (\mathcal{R}(z) h)(x)$ on $[0, \infty)$. -/
theorem continuousOn_quasiResolventFn {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    ContinuousOn (quasiResolventFn p q α z h) (Set.Ici (0 : ℝ)) :=
  fun _ hx ↦ (hasDerivWithinAt_quasiResolventFn hcoeff α hl2 z h hx).continuousWithinAt

/-- Continuity of $x \mapsto (\mathcal{R}(z) h)'(x)$ on $[0, \infty)$. -/
theorem continuousOn_quasiResolventFnDeriv {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    ContinuousOn (quasiResolventFnDeriv p q α z h) (Set.Ici (0 : ℝ)) := by
  have hφ_int := integrableOn_regPhi_mul_Ioi hcoeff α hl2 z h
  have hθ_int := integrableOn_regTheta_mul_Ioi hcoeff α hl2 z h
  have hA_cont : Continuous (fun x ↦ ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) y) :=
    intervalIntegral.continuous_primitive
      (fun u v ↦ (hφ_int.integrable_indicator measurableSet_Ioi).intervalIntegrable) 0
  have hB_cont : Continuous (fun x ↦ ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) y) :=
    intervalIntegral.continuous_primitive
      (fun u v ↦ (hθ_int.integrable_indicator measurableSet_Ioi).intervalIntegrable) 0
  have h_all : ContinuousOn (fun x ↦
      SturmLiouville.regThetaDeriv p q α z x *
        (∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
          (fun y ↦ SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) y) +
      SturmLiouville.regPhiDeriv p q α z x *
        ((∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) -
          ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
            (fun y ↦ SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) y)) (Set.Ici (0 : ℝ)) :=
    (((SturmLiouville.isSol_regTheta hcoeff α z).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos).mul hA_cont.continuousOn).add
    (((SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos).mul (continuousOn_const.sub hB_cont.continuousOn))
  refine h_all.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  have hA_eq : (∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
      (fun y ↦ SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) y) =
      ∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y := by
    rw [intervalIntegral.integral_of_le hx0, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_left.mpr Ioc_subset_Ioi_self, integral_Ioc_eq_integral_Ioo]
  have hB_eq : (∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) -
      (∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator
        (fun y ↦ SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) y) =
      ∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y := by
    rw [intervalIntegral.integral_of_le hx0, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_left.mpr Ioc_subset_Ioi_self, ← Set.Ioc_union_Ioi_eq_Ioi hx0,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hθ_int.mono_set Ioc_subset_Ioi_self) (hθ_int.mono_set (Set.Ioi_subset_Ioi hx0)),
      add_sub_cancel_left]
  simp only [quasiResolventFnDeriv, hA_eq, hB_eq]

private lemma integral_regTheta_mul_eq_inner {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    (∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) =
      ⟪regThetaL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ := by
  rw [inner_L2HalfLine_eq_integral]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
    (coeFn_regThetaL2_ae hcoeff α hl2 (starRingEnd ℂ z))] with y hy hy0
  rw [hy hy0, ← SturmLiouville.regTheta_conj hcoeff α z (Ioi_subset_Ici_self hy0),
    starRingEnd_self_apply]

/-- Boundary value (`\label{eq:r01}`) of
$(\mathcal{R}(z) h)(0) = \varphi_z(0)\langle h, \theta_{\bar{z}}\rangle$. -/
theorem quasiResolventFn_zero {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    quasiResolventFn p q α z h 0 =
      SturmLiouville.regPhi p q α z 0 *
        ⟪regThetaL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ := by
  simp [quasiResolventFn_apply, integral_regTheta_mul_eq_inner hcoeff α hl2 z h]

/-- Derivative boundary value (`\label{eq:r02}`) of
$(\mathcal{R}(z) h)'(0) = \varphi_z'(0)\langle h, \theta_{\bar{z}}\rangle$. -/
theorem quasiResolventFnDeriv_zero {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    quasiResolventFnDeriv p q α z h 0 =
      SturmLiouville.regPhiDeriv p q α z 0 *
        ⟪regThetaL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ := by
  simp [quasiResolventFnDeriv, integral_regTheta_mul_eq_inner hcoeff α hl2 z h]

/-- The quasiresolvent image $(\mathcal{R}(z) h)$ satisfies boundary condition `α` at $x = 0$. -/
theorem satisfiesBCZero_quasiResolventFn {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    SturmLiouville.satisfiesBCZero α (quasiResolventFn p q α z h 0)
      (quasiResolventFnDeriv p q α z h 0) := by
  rw [quasiResolventFn_zero hcoeff α hl2 z h, quasiResolventFnDeriv_zero hcoeff α hl2 z h,
    mul_comm (SturmLiouville.regPhi p q α z 0), mul_comm (SturmLiouville.regPhiDeriv p q α z 0)]
  exact SturmLiouville.satisfiesBCZero_smul _ (SturmLiouville.satisfiesBCZero_regPhi hcoeff α z)


/-- Entire holomorphic dependence of $\mathcal{R}(z)$ given entire dependence of $\varphi_z$
and $\theta_z$. -/
theorem differentiable_quasiResolvent_of_reg {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α)
    (hφ : Differentiable ℂ (regPhiL2 hcoeff α hl2))
    (hθ : Differentiable ℂ (regThetaL2 hcoeff α hl2)) :
    Differentiable ℂ (fun z ↦ quasiResolvent hcoeff α hl2 z) := by
  have hK_diff : Differentiable ℂ
      (fun z ↦ prodKernelBilin (regThetaL2 hcoeff α hl2 z) (regPhiL2 hcoeff α hl2 z)) :=
    (prodKernelBilin.differentiable.comp hθ).clm_apply hφ
  exact MeasureTheory.hilbertSchmidtIntegralCLM.differentiable.comp hK_diff

end

end

end Papers.arxiv_2106_04196
