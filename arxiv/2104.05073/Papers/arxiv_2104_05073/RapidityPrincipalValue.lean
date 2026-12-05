module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2104_05073.PrincipalValueBridge
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Function.Sign

/-!
# Rapidity Principal-Value Integrals and Cluster Function Identities

This module formalizes rapidity principal-value cutoff domains, the `n`-pole and `(n - 1)`-pole
kinematical matrix elements and their homogeneity, the finite-cutoff sine-integral representation,
the `ε → 0⁺` principal-value evaluation of `stripClusterFun`, and the `(n - 1)`-pole subleading
principal-value derivative identity from Alessio Squarcini, *"Multipoint correlation functions at
phase separation. Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean
axioms.

## Main declarations

* `pvDomain`, `kinematicalPoleProd`, `kinematicalPoleProd_smul`, `pvClusterIntegral`,
  `pvClusterIntegral_eq_integral_sineIntegral`, `tendsto_pvClusterIntegral_nhdsGT_zero`,
  `tendsto_two_pow_mul_pvClusterIntegral_nhdsGT_zero`.
* `pvSubleadingDomain`, `subleadingPoleProd`, `subleadingPoleProd_smul`, `pvSubleadingIntegral`,
  `pvSubleadingIntegral_eq_integral_sineIntegral`, `tendsto_pvSubleadingIntegral_nhdsGT_zero`,
  `hasDerivAt_stripClusterFun_eta`, `tendsto_pvSubleadingIntegral_nhdsGT_zero_eta`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`): Sec. 2.1
  (`(14012021_1631)`, `(05012021_1653)`), Sec. 3.1 (`(07012021_0909)`), Sec. 3.3
  (`(07012021_0929)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix RealInnerProductSpace Topology intervalIntegral

namespace Papers.arxiv_2104_05073

/-! ### 1. Principal-Value Domains and Kinematical Pole Kernels -/

/-- Principal-value rapidity cutoff domain `{θ | ∀ j, ε ≤ |θ_j - θ_{j + 1}|}` in `ℝ^(n + 1)`. -/
def pvDomain (n : ℕ) (ε : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {θ | ∀ j : Fin n, ε ≤ |θ j.castSucc - θ j.succ|}

/-- Definitional unfolding of `pvDomain`. -/
theorem pvDomain_def (n : ℕ) (ε : ℝ) :
    pvDomain n ε = {θ | ∀ j : Fin n, ε ≤ |θ j.castSucc - θ j.succ|} := by rfl

@[simp, grind =]
theorem mem_pvDomain {n : ℕ} {ε : ℝ} {θ : Fin (n + 1) → ℝ} :
    θ ∈ pvDomain n ε ↔ ∀ j : Fin n, ε ≤ |θ j.castSucc - θ j.succ| := by rfl

/-- Connected `n`-pole kinematical matrix element `∏ j, (-I) / (θ_j - θ_{j + 1})`. -/
def kinematicalPoleProd {n : ℕ} (θ : Fin (n + 1) → ℝ) : ℂ :=
  ∏ j : Fin n, (-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ)

/-- Definitional unfolding of `kinematicalPoleProd`. -/
theorem kinematicalPoleProd_def {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    kinematicalPoleProd θ = ∏ j : Fin n, (-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ) := by
  rfl

/-- Homogeneity of degree `-n` of the `n`-pole kinematical matrix element away from its poles. -/
theorem kinematicalPoleProd_smul {n : ℕ} {α : ℝ} (hα : 0 < α)
    {θ : Fin (n + 1) → ℝ} (hθ : ∀ j : Fin n, θ j.castSucc ≠ θ j.succ) :
    kinematicalPoleProd (α • θ) = ((α ^ (-(n : ℤ)) : ℝ) : ℂ) * kinematicalPoleProd θ := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpow : (((α ^ (-(n : ℤ)) : ℝ) : ℂ)) = ∏ _j : Fin n, ((α : ℂ))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_zpow,
      zpow_neg, zpow_natCast, inv_pow]
  rw [kinematicalPoleProd_def, kinematicalPoleProd_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : ((θ j.castSucc - θ j.succ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hθ j))
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, Complex.ofReal_mul]; field_simp [hαc, hj]

private lemma norm_spectralKernel_eq {n : ℕ} (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    ‖spectralKernel η τ θ‖ = ∏ k : Fin (n + 1), Real.exp (-(deltaTau τ k * (θ k) ^ 2 / 2)) := by
  rw [spectralKernel_def, norm_mul, norm_prod, norm_prod]
  have h1 : (∏ k : Fin (n + 1), ‖Complex.exp (-(((deltaTau τ k * (θ k) ^ 2 / 2 : ℝ) : ℂ)))‖) =
      ∏ k : Fin (n + 1), Real.exp (-(deltaTau τ k * (θ k) ^ 2 / 2)) :=
    Finset.prod_congr rfl fun k _ => by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have h2 : (∏ j : Fin n, ‖Complex.exp (Complex.I * (((θ j.castSucc - θ j.succ) * η j : ℝ) : ℂ))‖) =
      1 :=
    Finset.prod_eq_one fun j _ => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2, mul_one]

private lemma integrable_norm_spectralKernel {n : ℕ} (c : StripConfig n) :
    Integrable (fun θ : Fin (n + 1) → ℝ =>
      ∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k * (θ k) ^ 2 / 2))) volume := by
  rw [show (fun θ : Fin (n + 1) → ℝ =>
        ∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k * (θ k) ^ 2 / 2))) =
      fun θ => ∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k / 2) * (θ k) ^ 2) by
    ext θ; exact Finset.prod_congr rfl fun k _ => by congr 1; ring]
  exact Integrable.fintype_prod fun k =>
    integrable_exp_neg_mul_sq (half_pos (deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot k))

private lemma integrableOn_poleProd_subset {n : ℕ} (c : StripConfig n) (s : Finset (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ : Fin (n + 1) → ℝ =>
      (∏ j ∈ s, (-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ)) *
        spectralKernel c.eta c.tau θ)
      {θ | ∀ j ∈ s, ε ≤ |θ j.castSucc - θ j.succ|} volume := by
  let D : Set (Fin (n + 1) → ℝ) := {θ | ∀ j ∈ s, ε ≤ |θ j.castSucc - θ j.succ|}
  have hmD : MeasurableSet D := by
    rw [show D = ⋂ j : {j // j ∈ s},
        {θ : Fin (n + 1) → ℝ | ε ≤ |θ j.1.castSucc - θ j.1.succ|} by ext θ; simp [D]]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j.1.castSucc).sub (measurable_pi_apply j.1.succ)).norm)
  rw [IntegrableOn]
  refine ((integrable_norm_spectralKernel c).const_mul ((ε⁻¹) ^ s.card)).restrict.mono' ?_ ?_
  · rw [funext (spectralKernel_def c.eta c.tau)]
    exact ((Finset.measurable_prod _ fun j _ => measurable_const.div
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ)))).mul
      ((Finset.measurable_prod _ fun _ _ => by fun_prop).mul
        (Finset.measurable_prod _ fun _ _ => by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hmD] with θ hθ
    rw [norm_mul, norm_spectralKernel_eq, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    calc (∏ j ∈ s, ‖(-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ)‖)
        ≤ ∏ _j ∈ s, ε⁻¹ := by
          gcongr with j hj
          rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
          exact inv_anti₀ hε (hθ j hj)
      _ = (ε⁻¹) ^ s.card := by simp

/-- Integrability of `kinematicalPoleProd * spectralKernel c.eta c.tau` on `pvDomain n ε`. -/
theorem integrableOn_kinematicalPoleProd_mul_spectralKernel {n : ℕ} (c : StripConfig n)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ => kinematicalPoleProd θ * spectralKernel c.eta c.tau θ)
      (pvDomain n ε) volume := by
  simpa only [kinematicalPoleProd_def, Finset.mem_univ, forall_true_left, ← pvDomain_def] using
    integrableOn_poleProd_subset c Finset.univ hε

/-- Cutoff rapidity principal-value integral `Lbag kinematicalPoleProd Rbag_ε` at cutoff `ε`. -/
def pvClusterIntegral {n : ℕ} (c : StripConfig n) (ε : ℝ) : ℂ :=
  ((2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) *
    ∫ θ in pvDomain n ε, kinematicalPoleProd θ * spectralKernel c.eta c.tau θ

/-- Definitional unfolding of `pvClusterIntegral`. -/
theorem pvClusterIntegral_def {n : ℕ} (c : StripConfig n) (ε : ℝ) :
    pvClusterIntegral c ε = ((2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) *
      ∫ θ in pvDomain n ε, kinematicalPoleProd θ * spectralKernel c.eta c.tau θ := by rfl

/-! ### 2. Shear Coordinates and Gaussian Fourier Bridge -/

private lemma integral_prod_swap_iter {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {φ : α × β → E} (hφ : Integrable φ (μ.prod ν)) :
    (∫ z, φ z ∂(μ.prod ν)) = ∫ y, ∫ x, φ (x, y) ∂μ ∂ν := by
  rw [← integral_prod_swap]; exact integral_prod (fun z => φ z.swap) hφ.swap

private def shear {n : ℕ} (t : ℝ) (δ : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun k => t + ∑ j : Fin n, if k.val ≤ j.val then δ j else 0

private lemma shear_last {n : ℕ} (t : ℝ) (δ : Fin n → ℝ) : shear t δ (Fin.last n) = t := by
  simp [shear, show ∀ j : Fin n, ¬ (n ≤ j.val) from fun j => not_le.mpr j.isLt]

private lemma shear_diff {n : ℕ} (t : ℝ) (δ : Fin n → ℝ) (j : Fin n) :
    shear t δ j.castSucc - shear t δ j.succ = δ j := by
  dsimp only [shear]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hiff : j.val ≤ i.val ↔ j.val + 1 ≤ i.val := by have := Fin.val_ne_of_ne hij; omega
    simp [Fin.val_castSucc, Fin.val_succ, hiff]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def shearEquiv (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) where
  toFun p := shear p.1 p.2
  invFun θ := (θ (Fin.last n), fun j => θ j.castSucc - θ j.succ)
  left_inv p := by ext <;> simp [shear_last, shear_diff]
  right_inv θ := by
    have haux : ∀ d : ℕ, ∀ k : Fin (n + 1), n - k.val = d →
        shear (θ (Fin.last n)) (fun j => θ j.castSucc - θ j.succ) k = θ k := by
      intro d; induction d with
      | zero =>
        intro k hk
        rw [show k = Fin.last n from Fin.ext (by have := k.isLt; simp; omega)]; exact shear_last _ _
      | succ d ih =>
        intro k hk; let j : Fin n := ⟨k.val, by omega⟩
        have hs := ih j.succ (by simp [j]; omega)
        have hd := shear_diff (θ (Fin.last n)) (fun i => θ i.castSucc - θ i.succ) j
        rw [show k = j.castSucc from Fin.ext rfl]; linarith
    ext k; exact haux (n - k.val) k rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun k => measurable_fst.add (Finset.measurable_sum _ fun j _ => ?_)
    by_cases hkj : k.val ≤ j.val <;> simp only [hkj, ↓reduceIte]
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact measurable_const
  measurable_invFun := (measurable_pi_apply (Fin.last n)).prodMk (measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ))

private lemma measurePreserving_shearEquiv (n : ℕ) :
    MeasurePreserving (shearEquiv n) volume volume := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k m => if k ≤ m then 1 else 0
  have hU_tri : U.IsUpperTriangular := fun i j hij => by
    have hij' : ¬ (i ≤ j) := not_le.mpr hij; simp [U, hij']
  have hdetU : LinearMap.det (Matrix.toLin' U) = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_of_isUpperTriangular hU_tri]; simp [U]
  have hmapU :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Matrix.toLin' U) (by simp [hdetU])
  simp only [hdetU, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmapU
  have hmpU : MeasurePreserving (Matrix.toLin' U) volume volume :=
    ⟨(Matrix.toLin' U).continuous_of_finiteDimensional.measurable, hmapU⟩
  let e₀ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have hmp₀ : MeasurePreserving e₀ volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  have heq : (shearEquiv n : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) = Matrix.toLin' U ∘ e₀ := by
    ext ⟨t, δ⟩ k
    change shear t δ k = ∑ m : Fin (n + 1), (if k ≤ m then (1 : ℝ) else 0) *
      (Fin.last n).insertNth (α := fun _ => ℝ) t δ m
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.le_last, ↓reduceIte, one_mul, Fin.insertNth_apply_same]
    dsimp only [shear]; rw [add_comm]
    refine congrArg (· + t) (Finset.sum_congr rfl fun (j : Fin n) _ => ?_)
    rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
    by_cases hkj : k.val ≤ j.val
    · have hkj' : k ≤ j.castSucc := hkj; simp [hkj, hkj']
    · have hkj' : ¬ (k ≤ j.castSucc) := hkj; simp [hkj, hkj']
  refine ⟨(shearEquiv n).measurable, ?_⟩; rw [heq]; exact (hmpU.comp hmp₀).map_eq

private lemma sum_deltaTau_le {n : ℕ} (τ : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin (n + 1), if k.val ≤ j.val then deltaTau τ k else 0) = 1 - τ j := by
  have haux : ∀ m : Fin (n + 1),
      (∑ k : Fin (n + 1), if k ≤ m then deltaTau τ k else 0) = 1 - tauAug τ m.succ := by
    refine Fin.induction ?_ ?_
    · have h0 : ∀ k : Fin (n + 1),
          (if k ≤ 0 then deltaTau τ k else 0) = if k = 0 then deltaTau τ 0 else 0 := fun k => by
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk, show ¬ (k ≤ 0) from fun h => hk (Fin.le_zero_iff.mp h)]
      simp_rw [h0]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, deltaTau_def]
      rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, tauAug_zero]
    · intro i ih
      have hstep : ∀ k : Fin (n + 1), (if k ≤ i.succ then deltaTau τ k else 0) =
          (if k ≤ i.castSucc then deltaTau τ k else 0) +
            (if k = i.succ then deltaTau τ i.succ else 0) := fun k => by
        by_cases hk : k = i.succ
        · subst hk; simp [not_le.mpr i.castSucc_lt_succ]
        · have hle : k ≤ i.succ ↔ k ≤ i.castSucc := by
            simp only [Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
          simp [hk, hle]
      simp_rw [hstep, Finset.sum_add_distrib, ih]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, deltaTau_def]
      rw [show i.castSucc.succ = i.succ.castSucc from rfl]; ring
  simpa [Fin.le_def, tauAug_castSucc_succ] using haux j.castSucc

private lemma integral_gauss_shear_eq {n : ℕ} (c : StripConfig n) (δ : Fin n → ℝ) :
    (∫ t : ℝ, ∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k * (shear t δ k) ^ 2 / 2))) =
      √Real.pi * Real.exp (-(1 / 4 : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j) := by
  let S : Fin (n + 1) → ℝ := fun k => ∑ j : Fin n, if k.val ≤ j.val then δ j else 0
  have hS1 : (∑ k : Fin (n + 1), deltaTau c.tau k * S k) = ∑ j : Fin n, (1 - c.tau j) * δ j := by
    dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_deltaTau_le c.tau j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by by_cases hkj : k.val ≤ j.val <;> simp [hkj]
  have hS2 : (∑ k : Fin (n + 1), deltaTau c.tau k * (S k) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (1 - c.tau (min i j)) * (δ i * δ j) := by
    have hsq : ∀ k : Fin (n + 1), deltaTau c.tau k * (S k) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        (if k.val ≤ (min i j).val then deltaTau c.tau k else 0) * (δ i * δ j) := fun k => by
      dsimp only [S]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases le_total i j with hij | hji
      · by_cases hi : k.val ≤ i.val
        · simp only [min_eq_left hij, hi, hi.trans (Fin.le_def.mp hij), ↓reduceIte]
        · simp only [min_eq_left hij, hi, ↓reduceIte, zero_mul, mul_zero]
      · by_cases hj : k.val ≤ j.val
        · simp only [min_eq_right hji, hj, hj.trans (Fin.le_def.mp hji), ↓reduceIte]
        · simp only [min_eq_right hji, hj, ↓reduceIte, mul_zero, zero_mul]
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_deltaTau_le c.tau (min i j)]
  have hQ : (1 / 2 : ℝ) * (∑ k : Fin (n + 1), deltaTau c.tau k * (S k) ^ 2) -
        ((1 / 2 : ℝ) * ∑ k : Fin (n + 1), deltaTau c.tau k * S k) ^ 2 =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j := by
    rw [hS1, hS2, mul_pow, sq (∑ j : Fin n, (1 - c.tau j) * δ j), Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [invPrecisionMatrixB_def, Matrix.of_apply]
    rcases le_total i j with hij | hji
    · have hτ := c.tau_strictAnti.antitone hij
      rw [min_eq_left hij, max_eq_left hτ, min_eq_right hτ]; ring
    · have hτ := c.tau_strictAnti.antitone hji
      rw [min_eq_right hji, max_eq_right hτ, min_eq_left hτ]; ring
  let μ : ℝ := (1 / 2 : ℝ) * ∑ k : Fin (n + 1), deltaTau c.tau k * S k
  let Q : ℝ := (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j
  have hident : ∀ t : ℝ,
      (∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k * (shear t δ k) ^ 2 / 2))) =
        Real.exp (-Q) * Real.exp (-1 * (t + μ) ^ 2) := fun t => by
    rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    have hterm : ∀ k : Fin (n + 1), -(deltaTau c.tau k * (shear t δ k) ^ 2 / 2) =
        (-(1 / 2 : ℝ) * t ^ 2) * deltaTau c.tau k + (-t) * (deltaTau c.tau k * S k) +
          (-(1 / 2 : ℝ)) * (deltaTau c.tau k * (S k) ^ 2) := fun k => by dsimp [shear, S]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_deltaTau c.tau]; dsimp only [μ, Q]; linear_combination -hQ
  simp_rw [hident]
  rw [integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-1 * t ^ 2)) μ,
    integral_gaussian 1, div_one, mul_comm]; dsimp only [Q]; rw [neg_mul]

private lemma charFun_passageProb_eq {n : ℕ} (c : StripConfig n) (δ : Fin n → ℝ) :
    (∫ u : Fin n → ℝ, ((passageProb { c with x := u } : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin n, ((δ j * (u j / corrScale c.R c.m) : ℝ) : ℂ))) =
      ((Real.exp (-(1 / 4 : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j) : ℝ) : ℂ) := by
  let a : Fin n → ℝ := fun j => √2 / (corrScale c.R c.m * kappaFactor (c.tau j))
  have ha_pos : ∀ j, 0 < a j := fun j => div_pos (Real.sqrt_pos.mpr two_pos)
    (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hprod_pos : 0 < ∏ j : Fin n, a j := Finset.prod_pos fun j _ => ha_pos j
  have hprod_a : (∏ j : Fin n, a j) =
      (2 : ℝ) ^ ((n : ℝ) / 2) / ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) := by
    simp only [a, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (Matrix.diagonal a)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := fun u j => a j * u j, invFun := fun v j => (a j)⁻¹ * v j
      left_inv := fun u => by ext j; simp [(ha_pos j).ne']
      right_inv := fun v => by ext j; simp [(ha_pos j).ne']
      measurable_toFun :=
        measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j)
      measurable_invFun :=
        measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j) }
  have hLe : (L : (Fin n → ℝ) → (Fin n → ℝ)) = e := by
    ext u j; simp [L, e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdetL : LinearMap.det L = ∏ j : Fin n, a j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (∏ j : Fin n, a j)⁻¹ • (volume : Measure (Fin n → ℝ)) := by
    rw [← hLe, Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdetL ▸ hprod_pos.ne'),
      hdetL, abs_of_pos (inv_pos.mpr hprod_pos)]
  let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => -(kappaFactor (c.tau j) / √2) * δ j
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun w => Complex.exp ((⟪w, ξ⟫ : ℂ) * Complex.I)
  let g : (Fin n → ℝ) → ℂ := fun v =>
    TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) •
      f (WithLp.toLp 2 v)
  have hfn : ∀ u : Fin n → ℝ, ((passageProb { c with x := u } : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ∑ j : Fin n, ((δ j * (u j / corrScale c.R c.m) : ℝ) : ℂ)) =
      (∏ j : Fin n, a j) • g (e u) := fun u => by
    have hchi : (fun j : Fin n => √2 * ({ c with x := u } : StripConfig n).chi j) = e u := by
      ext j; change √2 * ({ c with x := u } : StripConfig n).chi j = a j * u j
      dsimp only [a]; rw [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def]; ring
    have hphase :
        Complex.exp (-Complex.I * ∑ j : Fin n, ((δ j * (u j / corrScale c.R c.m) : ℝ) : ℂ)) =
        f (WithLp.toLp 2 (e u)) := by
      dsimp only [f]; congr 1
      have hinner : ⟪WithLp.toLp 2 (e u), ξ⟫ = -(∑ j : Fin n, δ j * (u j / corrScale c.R c.m)) := by
        rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [RCLike.inner_apply, conj_trivial, ξ, e, Equiv.coe_fn_mk,
          MeasurableEquiv.coe_mk, a]
        field_simp [(kappaFactor_pos (c.abs_tau_lt_one j)).ne', (Real.sqrt_pos.mpr two_pos).ne']
      rw [hinner, ← Complex.ofReal_sum]; push_cast; ring
    rw [hphase, passageProb_def]
    change (((2 : ℝ) ^ ((n : ℝ) / 2) /
        ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * ({ c with x := u } : StripConfig n).chi j) : ℝ) : ℂ) *
        f (WithLp.toLp 2 (e u)) = _
    rw [← hprod_a, hchi]; dsimp only [g]
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  simp_rw [hfn]
  rw [integral_smul, ← MeasureTheory.integral_map_equiv e g, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le), smul_smul, mul_inv_cancel₀ hprod_pos.ne',
    one_smul]
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix w • f w)
  change (∫ v : Fin n → ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) •
        f (WithLp.toLp 2 v)) = _
  have hchar : (∫ w : EuclideanSpace ℝ (Fin n),
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix w • f w) =
      MeasureTheory.charFun (ProbabilityTheory.multivariateGaussian 0 c.corrMatrix) ξ := by
    rw [MeasureTheory.charFun_apply,
      TauCeti.Probability.multivariateGaussian_eq_withDensity c.corrMatrix_posDef 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 c.corrMatrix)
        (ae_of_all _ fun w => TauCeti.Probability.multivariateGaussianPDF_lt_top 0 c.corrMatrix w)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only [f]
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, Complex.real_smul]
  have hquad : ((ξ : Fin n → ℝ) ⬝ᵥ c.corrMatrix.mulVec ξ) / 2 =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j := by
    rw [Finset.mul_sum]; simp only [dotProduct, Matrix.mulVec, StripConfig.corrMatrix_def,
      bridgeCorrMatrix_def, bridgeCorrCoeff_def, invPrecisionMatrixB_def, Matrix.of_apply, ξ,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [(kappaFactor_pos (c.abs_tau_lt_one i)).ne',
      (kappaFactor_pos (c.abs_tau_lt_one j)).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt two_pos.le]; ring
  have hquad_c : -((((ξ : Fin n → ℝ) ⬝ᵥ c.corrMatrix.mulVec ξ : ℝ) : ℂ) / 2) =
      (((-(1 / 4 : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, invPrecisionMatrixB c.tau i j * δ i * δ j) : ℝ) : ℂ) := by
    rw [neg_mul, ← hquad]; push_cast; ring
  rw [hmp, hchar, ProbabilityTheory.charFun_multivariateGaussian c.corrMatrix_posSemidef ξ,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad_c, Complex.ofReal_exp]

private lemma integral_spectralKernel_shear {n : ℕ} (c : StripConfig n) (δ : Fin n → ℝ) :
    (∫ t : ℝ, spectralKernel c.eta c.tau (shear t δ)) =
      ((√Real.pi : ℝ) : ℂ) * ∫ u : Fin n → ℝ, ((passageProb { c with x := u } : ℝ) : ℂ) *
        ∏ j : Fin n, Complex.exp
          (Complex.I * ((δ j * ((c.x j - u j) / corrScale c.R c.m) : ℝ) : ℂ)) := by
  have hsk : ∀ t : ℝ, spectralKernel c.eta c.tau (shear t δ) =
      ((∏ k : Fin (n + 1), Real.exp (-(deltaTau c.tau k * (shear t δ k) ^ 2 / 2)) : ℝ) : ℂ) *
        ∏ j : Fin n, Complex.exp (Complex.I * ((δ j * c.eta j : ℝ) : ℂ)) := fun t => by
    rw [spectralKernel_def, Complex.ofReal_prod]; congr 1
    · exact Finset.prod_congr rfl fun k _ => by rw [Complex.ofReal_exp, Complex.ofReal_neg]
    · exact Finset.prod_congr rfl fun j _ => by rw [shear_diff]
  simp_rw [hsk]
  rw [integral_mul_const, integral_complex_ofReal, integral_gauss_shear_eq, Complex.ofReal_mul,
    mul_assoc, ← charFun_passageProb_eq, ← integral_mul_const]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only
  rw [mul_assoc]; congr 1; rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_sum]; congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [StripConfig.eta_def, rescaledX_def]; push_cast; ring

/-! ### 3. Truncated Shell Fourier Engine and Sine-Integral Limits -/

private def shell1D (ε M : ℝ) : Set ℝ := {s | ε ≤ |s| ∧ |s| ≤ M}

private def shellBox (r : ℕ) (ε M : ℝ) : Set (Fin r → ℝ) := {δ | ∀ j : Fin r, δ j ∈ shell1D ε M}

private lemma measurableSet_shell1D (ε M : ℝ) : MeasurableSet (shell1D ε M) :=
  (measurableSet_le measurable_const measurable_id.norm).inter
    (measurableSet_le measurable_id.norm measurable_const)

private lemma measurableSet_shellBox (r : ℕ) (ε M : ℝ) : MeasurableSet (shellBox r ε M) := by
  rw [show shellBox r ε M = ⋂ j : Fin r, {δ : Fin r → ℝ | δ j ∈ shell1D ε M} by
    ext δ; simp [shellBox]]
  exact MeasurableSet.iInter fun j => (measurableSet_shell1D ε M).preimage (measurable_pi_apply j)

private lemma volume_shellBox_lt_top (r : ℕ) (ε M : ℝ) : volume (shellBox r ε M) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (s := shellBox r ε M)
    (t := Set.pi Set.univ fun _ : Fin r => Set.Icc (-M) M) fun δ hδ j _ => abs_le.mp (hδ j).2) ?_
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]

private lemma integral_shell1D_pole {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) (a : ℝ) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (∫ s in shell1D ε M, (-Complex.I) / (s : ℂ) * Complex.exp (Complex.I * ((s * a : ℝ) : ℂ))) =
      (((1 / Real.pi) * (Real.sineIntegral (M * a) - Real.sineIntegral (ε * a)) : ℝ) : ℂ) := by
  let h : ℝ → ℂ := fun s => (-Complex.I) / (s : ℂ) * Complex.exp (Complex.I * ((s * a : ℝ) : ℂ))
  have hshell : shell1D ε M = Set.Icc (-M) (-ε) ∪ Set.Icc ε M := by
    ext s; simp only [shell1D, mem_ofPred_eq, mem_union, mem_Icc]; constructor
    · rintro ⟨h1, h2⟩; rcases lt_or_ge s 0 with hs | hs
      · rw [abs_of_neg hs] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg hs] at h1 h2; exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (hε.trans_le h1)]; exact ⟨h1, h2⟩
  have hdisj : Disjoint (Set.Icc (-M) (-ε)) (Set.Icc ε M) := Set.disjoint_left.mpr fun s hs1 hs2 =>
    by linarith [(Set.mem_Icc.mp hs1).2, (Set.mem_Icc.mp hs2).1]
  have hcont : ∀ {K : Set ℝ}, (∀ s ∈ K, s ≠ 0) → ContinuousOn h K := fun hK =>
    (continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun s hs => Complex.ofReal_ne_zero.mpr (hK s hs)).mul
      ((by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (Complex.I * ((s * a : ℝ) : ℂ))).continuousOn)
  have hcont_pos : ContinuousOn h (Set.Icc ε M) :=
    hcont fun s hs => (hε.trans_le (Set.mem_Icc.mp hs).1).ne'
  have hcont_neg : ContinuousOn h (Set.Icc (-M) (-ε)) :=
    hcont fun s hs => by linarith [(Set.mem_Icc.mp hs).2]
  change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ s in shell1D ε M, h s) = _
  rw [hshell, setIntegral_union hdisj measurableSet_Icc
    hcont_neg.integrableOn_Icc hcont_pos.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_neg hεM), ← intervalIntegral.integral_of_le hεM,
    (intervalIntegral.integral_comp_neg (a := ε) (b := M) h).symm]
  have hii1 : IntervalIntegrable h volume ε M := (Set.uIcc_of_le hεM ▸ hcont_pos).intervalIntegrable
  have hii2 : IntervalIntegrable (fun s => h (-s)) volume ε M :=
    ((Set.uIcc_of_le hεM ▸ hcont_neg.comp continuous_neg.continuousOn fun s hs =>
      ⟨neg_le_neg (Set.mem_Icc.mp hs).2, neg_le_neg (Set.mem_Icc.mp hs).1⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add hii2 hii1]
  have hsum : ∀ s ∈ Set.uIcc ε M, h (-s) + h s = ((2 * (Real.sin (s * a) / s) : ℝ) : ℂ) :=
    fun s hs => by
      rw [Set.uIcc_of_le hεM] at hs
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε.trans_le (Set.mem_Icc.mp hs).1).ne'
      dsimp only [h]
      rw [mul_comm Complex.I (((-s * a : ℝ) : ℂ)), mul_comm Complex.I (((s * a : ℝ) : ℂ)),
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, show -s * a = -(s * a) by ring,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div]
      field_simp [hs0]; linear_combination -2 * (Real.sin (s * a) : ℂ) * Complex.I_sq
  rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul]
  have hftc : (∫ s in ε..M, Real.sin (s * a) / s) =
      Real.sineIntegral (M * a) - Real.sineIntegral (ε * a) := by
    by_cases ha : a = 0
    · subst ha; simp
    · have hsinc : ∀ s ∈ Set.uIcc ε M, Real.sin (s * a) / s = a * Real.sinc (s * a) :=
        fun s hs => by
          rw [Set.uIcc_of_le hεM] at hs
          have hs_ne : s ≠ 0 := (hε.trans_le (Set.mem_Icc.mp hs).1).ne'
          rw [Real.sinc_of_ne_zero (mul_ne_zero hs_ne ha)]; field_simp [hs_ne, ha]
      have hcomp := intervalIntegral.integral_comp_mul_right (a := ε) (b := M) Real.sinc ha
      simp only [smul_eq_mul] at hcomp
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (ε * a))
        (Real.continuous_sinc.intervalIntegrable (μ := volume) (ε * a) (M * a))
      rw [intervalIntegral.integral_congr hsinc, intervalIntegral.integral_const_mul, hcomp,
        ← mul_assoc, mul_inv_cancel₀ ha, one_mul, Real.sineIntegral_def, Real.sineIntegral_def]
      linarith
  rw [hftc, ← Complex.ofReal_mul]; congr 1
  rw [← mul_assoc, show (2 * Real.pi)⁻¹ * 2 = 1 / Real.pi by field_simp [Real.pi_pos.ne']]

private lemma shellBox_fourier_eq {r : ℕ} {lam : ℝ} {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (x₀ : Fin r → ℝ) {g : (Fin r → ℝ) → ℝ} (hg : Integrable g volume) :
    (((2 * Real.pi) ^ (-(r : ℤ)) : ℝ) : ℂ) *
        (∫ δ in shellBox r ε M, (∏ j : Fin r, (-Complex.I) / ((δ j : ℝ) : ℂ)) *
          ∫ u : Fin r → ℝ, ((g u : ℝ) : ℂ) *
            ∏ j : Fin r, Complex.exp (Complex.I * ((δ j * ((x₀ j - u j) / lam) : ℝ) : ℂ))) =
      ((∫ u : Fin r → ℝ, g u * ∏ j : Fin r, ((1 / Real.pi) *
        (Real.sineIntegral (M * ((x₀ j - u j) / lam)) -
          Real.sineIntegral (ε * ((x₀ j - u j) / lam))))) : ℝ) := by
  let μS : Measure (Fin r → ℝ) := volume.restrict (shellBox r ε M)
  have : IsFiniteMeasure μS :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_shellBox_lt_top r ε M⟩
  let F : (Fin r → ℝ) → (Fin r → ℝ) → ℂ := fun δ u =>
    (∏ j : Fin r, (-Complex.I) / ((δ j : ℝ) : ℂ)) * (((g u : ℝ) : ℂ) *
      ∏ j : Fin r, Complex.exp (Complex.I * ((δ j * ((x₀ j - u j) / lam) : ℝ) : ℂ)))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μS.prod volume) :=
    ((Finset.measurable_prod _ fun j _ => measurable_const.div
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply j).comp measurable_fst))).aestronglyMeasurable).mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd)).mul
        ((Finset.measurable_prod _ fun j _ =>
          (by fun_prop : Continuous fun p : (Fin r → ℝ) × (Fin r → ℝ) =>
            Complex.exp (Complex.I * ((p.1 j * ((x₀ j - p.2 j) / lam) : ℝ) : ℂ))).measurable)
          |>.aestronglyMeasurable))
  have hF_bound : ∀ δ ∈ shellBox r ε M, ∀ u : Fin r → ℝ, ‖F δ u‖ ≤ (ε⁻¹) ^ r * ‖g u‖ :=
    fun δ hδ u => by
      dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_real, norm_prod, norm_prod]
      have hp2 : (∏ j : Fin r,
          ‖Complex.exp (Complex.I * ((δ j * ((x₀ j - u j) / lam) : ℝ) : ℂ))‖) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hp2, mul_one]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (∏ j : Fin r, ‖(-Complex.I) / ((δ j : ℝ) : ℂ)‖)
          ≤ ∏ _j : Fin r, ε⁻¹ := by
            gcongr with j
            rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
            exact inv_anti₀ hε (hδ j).1
        _ = (ε⁻¹) ^ r := by simp
  have hm_δ : ∀ δ : Fin r → ℝ, AEStronglyMeasurable (fun u => F δ u) volume := fun δ =>
    AEStronglyMeasurable.const_mul ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hg.aestronglyMeasurable).mul
      (Finset.measurable_prod _ fun _ _ => by fun_prop).aestronglyMeasurable) _
  have hF_int : Integrable (Function.uncurry F) (μS.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    have hmed : ∀ᵐ δ ∂μS, δ ∈ shellBox r ε M := ae_restrict_mem (measurableSet_shellBox r ε M)
    refine ⟨?_, ?_⟩
    · filter_upwards [hmed] with δ hδ
      exact (hg.norm.const_mul ((ε⁻¹) ^ r)).mono' (hm_δ δ) (ae_of_all _ fun u => hF_bound δ hδ u)
    · refine (integrable_const ((ε⁻¹) ^ r * ∫ u, ‖g u‖)).mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [hmed] with δ hδ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ← integral_const_mul]
      exact integral_mono (((hg.norm.const_mul ((ε⁻¹) ^ r)).mono' (hm_δ δ)
        (ae_of_all _ fun u => hF_bound δ hδ u)).norm) (hg.norm.const_mul _) fun u => hF_bound δ hδ u
  have hpull : (∫ δ in shellBox r ε M, (∏ j : Fin r, (-Complex.I) / ((δ j : ℝ) : ℂ)) *
        ∫ u : Fin r → ℝ, ((g u : ℝ) : ℂ) *
          ∏ j : Fin r, Complex.exp (Complex.I * ((δ j * ((x₀ j - u j) / lam) : ℝ) : ℂ))) =
      ∫ δ, (∫ u : Fin r → ℝ, F δ u) ∂μS :=
    setIntegral_congr_fun (measurableSet_shellBox r ε M) fun δ _ => by
      dsimp only [F]; rw [integral_const_mul]
  rw [hpull, MeasureTheory.integral_integral_swap hF_int, ← integral_const_mul,
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun u => ?_); dsimp only
  have hinner : (∫ δ, F δ u ∂μS) = ((g u : ℝ) : ℂ) *
      ∏ j : Fin r, ∫ s in shell1D ε M, (-Complex.I) / (s : ℂ) *
        Complex.exp (Complex.I * ((s * ((x₀ j - u j) / lam) : ℝ) : ℂ)) := by
    have hrew : (∫ δ, F δ u ∂μS) = ((g u : ℝ) : ℂ) * ∫ δ : Fin r → ℝ,
        ∏ j : Fin r, (shell1D ε M).indicator (fun s : ℝ =>
          (-Complex.I) / (s : ℂ) * Complex.exp (Complex.I * ((s * ((x₀ j - u j) / lam) : ℝ) : ℂ)))
          (δ j) := by
      dsimp only [μS]
      rw [← integral_indicator (measurableSet_shellBox r ε M), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun δ => ?_); dsimp only
      by_cases hδ : δ ∈ shellBox r ε M
      · have hp : (∏ j : Fin r, (shell1D ε M).indicator (fun s : ℝ => (-Complex.I) / (s : ℂ) *
              Complex.exp (Complex.I * ((s * ((x₀ j - u j) / lam) : ℝ) : ℂ))) (δ j)) =
            (∏ j : Fin r, (-Complex.I) / ((δ j : ℝ) : ℂ)) *
              ∏ j : Fin r, Complex.exp (Complex.I * ((δ j * ((x₀ j - u j) / lam) : ℝ) : ℂ)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => Set.indicator_of_mem (hδ j) _
        rw [Set.indicator_of_mem hδ, hp]; dsimp only [F]; ring
      · rw [Set.indicator_of_notMem hδ]; simp only [shellBox, mem_ofPred_eq] at hδ
        push Not at hδ; rcases hδ with ⟨j₀, hj₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _), mul_zero]
    rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    congr 1; exact Finset.prod_congr rfl fun j _ => integral_indicator (measurableSet_shell1D ε M)
  have h2pi : (((2 * Real.pi) ^ (-(r : ℤ)) : ℝ) : ℂ) =
      ∏ _j : Fin r, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hinner, mul_left_comm _ ((g u : ℝ) : ℂ), h2pi, ← Finset.prod_mul_distrib]
  simp_rw [integral_shell1D_pole hε hεM]; rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]

private lemma ae_coords_ne {r : ℕ} (x₀ : Fin r → ℝ) :
    ∀ᵐ u : Fin r → ℝ ∂volume, ∀ j : Fin r, u j ≠ x₀ j := by
  rw [eventually_iff_exists_mem]
  refine ⟨{u : Fin r → ℝ | ∀ j : Fin r, u j ≠ x₀ j}, ?_, fun _ h => h⟩
  rw [mem_ae_iff, show {u : Fin r → ℝ | ∀ j : Fin r, u j ≠ x₀ j}ᶜ =
      ⋃ j : Fin r, {u : Fin r → ℝ | u j = x₀ j} by ext u; simp, measure_iUnion_null_iff]
  intro j; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  rw [show {u : Fin (m + 1) → ℝ | u j = x₀ j} = e ⁻¹' ({x₀ j} ×ˢ Set.univ) by ext u; simp [e],
    hmp.measure_preimage (((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private lemma tendsto_finset_prod_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sineIntegral_shell_atTop {r : ℕ} {lam : ℝ} (hlam : 0 < lam) (ε : ℝ)
    (x₀ : Fin r → ℝ) {g : (Fin r → ℝ) → ℝ} (hg : Integrable g volume) :
    Tendsto (fun M : ℝ => ∫ u : Fin r → ℝ, g u * ∏ j : Fin r, ((1 / Real.pi) *
        (Real.sineIntegral (M * ((x₀ j - u j) / lam)) -
          Real.sineIntegral (ε * ((x₀ j - u j) / lam))))) atTop
      (𝓝 (∫ u : Fin r → ℝ, g u * ∏ j : Fin r, (1 / 2 * Real.sign (x₀ j - u j) -
        1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam)))) := by
  let B : ℝ := (1 / Real.pi) * (Real.pi + 4)
  have hfac_le : ∀ (M : ℝ) (u : Fin r → ℝ) (j : Fin r),
      |(1 / Real.pi) * (Real.sineIntegral (M * ((x₀ j - u j) / lam)) -
          Real.sineIntegral (ε * ((x₀ j - u j) / lam)))| ≤ B := fun M u j => by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [abs_sub (Real.sineIntegral (M * ((x₀ j - u j) / lam)))
        (Real.sineIntegral (ε * ((x₀ j - u j) / lam))),
      Real.abs_sineIntegral_le (M * ((x₀ j - u j) / lam)),
      Real.abs_sineIntegral_le (ε * ((x₀ j - u j) / lam))]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u => B ^ r * ‖g u‖) (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M => ?_)
    (hg.norm.const_mul (B ^ r)) ?_
  · exact hg.aestronglyMeasurable.mul (Finset.measurable_prod _ fun j _ => measurable_const.mul
      ((Real.continuous_sineIntegral.measurable.comp (by fun_prop)).sub
        (Real.continuous_sineIntegral.measurable.comp (by fun_prop)))).aestronglyMeasurable
  · refine ae_of_all _ fun u => ?_
    rw [norm_mul, Real.norm_eq_abs (∏ j : Fin r, _), Finset.abs_prod, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc (∏ j : Fin r, |(1 / Real.pi) * (Real.sineIntegral (M * ((x₀ j - u j) / lam)) -
            Real.sineIntegral (ε * ((x₀ j - u j) / lam)))|)
        ≤ ∏ _j : Fin r, B := by gcongr with j; exact hfac_le M u j
      _ = B ^ r := by simp
  · filter_upwards [ae_coords_ne x₀] with u hu
    refine tendsto_const_nhds.mul (tendsto_finset_prod_real _ fun j _ => ?_)
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hu j).symm) with hneg | hpos
    · have hM := Filter.Tendsto.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hneg hlam) tendsto_id
      refine (((Real.tendsto_sineIntegral_atBot.comp hM).sub_const _).const_mul (1 / Real.pi))
        |>.trans_eq (congrArg nhds ?_)
      rw [Real.sign_of_neg hneg, mul_div_assoc]; field_simp [Real.pi_pos.ne']
    · have hM := Filter.Tendsto.atTop_mul_const (div_pos hpos hlam) tendsto_id
      refine (((Real.tendsto_sineIntegral_atTop.comp hM).sub_const _).const_mul (1 / Real.pi))
        |>.trans_eq (congrArg nhds ?_)
      rw [Real.sign_of_pos hpos, mul_div_assoc]; field_simp [Real.pi_pos.ne']

private lemma tendsto_sineIntegral_weight_nhds_zero {r : ℕ} (lam : ℝ) (x₀ : Fin r → ℝ)
    {g : (Fin r → ℝ) → ℝ} (hg : Integrable g volume) :
    Tendsto (fun ε : ℝ => ∫ u : Fin r → ℝ, g u * ∏ j : Fin r, (1 / 2 * Real.sign (x₀ j - u j) -
        1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam))) (𝓝 0)
      (𝓝 ((2 : ℝ) ^ (-(r : ℤ)) *
        ∫ u : Fin r → ℝ, g u * ∏ j : Fin r, if u j ≤ x₀ j then (1 : ℝ) else -1)) := by
  let K : ℝ := (1 / 2) * 1 + (1 / Real.pi) * (Real.pi / 2 + 2)
  have hfac_le : ∀ (ε : ℝ) (u : Fin r → ℝ) (j : Fin r),
      |1 / 2 * Real.sign (x₀ j - u j) -
        1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam)| ≤ K := fun ε u j => by
    have hsign_le : |Real.sign (x₀ j - u j)| ≤ 1 := by
      rcases Real.sign_apply_eq (x₀ j - u j) with h | h | h <;> { rw [h]; norm_num }
    calc |1 / 2 * Real.sign (x₀ j - u j) - 1 / Real.pi * Real.sineIntegral _|
        ≤ |1 / 2 * Real.sign (x₀ j - u j)| + |1 / Real.pi * Real.sineIntegral _| := abs_sub _ _
      _ = (1 / 2) * |Real.sign (x₀ j - u j)| + (1 / Real.pi) * |Real.sineIntegral _| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (one_div_pos.mpr Real.pi_pos)]
      _ ≤ K := add_le_add (mul_le_mul_of_nonneg_left hsign_le (by norm_num))
          (mul_le_mul_of_nonneg_left (Real.abs_sineIntegral_le _) (by positivity))
  have hlim : Tendsto (fun ε : ℝ => ∫ u : Fin r → ℝ, g u *
        ∏ j : Fin r, (1 / 2 * Real.sign (x₀ j - u j) -
          1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam))) (𝓝 0)
      (𝓝 (∫ u : Fin r → ℝ, g u * ∏ j : Fin r, (1 / 2 * Real.sign (x₀ j - u j)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u => K ^ r * ‖g u‖)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ?_)
      (hg.norm.const_mul (K ^ r)) (Eventually.of_forall fun u => ?_)
    · exact hg.aestronglyMeasurable.mul (Finset.measurable_prod _ fun j _ =>
        (measurable_const.mul (TauCeti.measurable_real_sign.comp
          (measurable_const.sub (measurable_pi_apply j)))).sub (measurable_const.mul
            (Real.continuous_sineIntegral.measurable.comp (by fun_prop)))).aestronglyMeasurable
    · refine ae_of_all _ fun u => ?_
      rw [norm_mul, Real.norm_eq_abs (∏ j : Fin r, _), Finset.abs_prod, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (∏ j : Fin r, |1 / 2 * Real.sign (x₀ j - u j) -
              1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam)|)
          ≤ ∏ _j : Fin r, K := by gcongr with j; exact hfac_le ε u j
        _ = K ^ r := by simp
    · refine tendsto_const_nhds.mul (tendsto_finset_prod_real _ fun j _ => ?_)
      have hc : Continuous (fun ε : ℝ => 1 / 2 * Real.sign (x₀ j - u j) -
          1 / Real.pi * Real.sineIntegral (ε * (x₀ j - u j) / lam)) :=
        continuous_const.sub
          (continuous_const.mul (Real.continuous_sineIntegral.comp (by fun_prop)))
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hae : (∫ u : Fin r → ℝ, g u * ∏ j : Fin r, (1 / 2 * Real.sign (x₀ j - u j))) =
      (2 : ℝ) ^ (-(r : ℤ)) *
        ∫ u : Fin r → ℝ, g u * ∏ j : Fin r, if u j ≤ x₀ j then (1 : ℝ) else -1 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_coords_ne x₀] with u hu
    have hsign : ∀ j : Fin r, Real.sign (x₀ j - u j) = if u j ≤ x₀ j then (1 : ℝ) else -1 :=
      fun j => by
        rcases lt_or_gt_of_ne (hu j) with hlt | hgt
        · simp [hlt.le, Real.sign_of_pos (sub_pos.mpr hlt)]
        · simp [not_le.mpr hgt, Real.sign_of_neg (sub_neg.mpr hgt)]
    simp_rw [hsign, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((1 / 2 : ℝ) ^ r) = (2 : ℝ) ^ (-(r : ℤ)) by
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]]; ring
  rw [← hae]; exact hlim

private lemma integrable_passageProb_x {n : ℕ} (c : StripConfig n) :
    Integrable (fun u : Fin n → ℝ => passageProb { c with x := u }) volume := by
  obtain ⟨C, _, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  exact ((Integrable.fintype_prod fun _ : Fin n => integrable_exp_neg_mul_sq hα).const_mul C).mono'
    (continuous_passageProb_x c).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hbound u)

private lemma tendsto_setIntegral_shell_subset {n : ℕ} (s : Finset (Fin n)) (ε : ℝ)
    {F : (Fin (n + 1) → ℝ) → ℂ}
    (hF : IntegrableOn F {θ | ∀ j ∈ s, ε ≤ |θ j.castSucc - θ j.succ|} volume) :
    Tendsto (fun M : ℝ =>
        ∫ θ in {θ : Fin (n + 1) → ℝ | ∀ j ∈ s, θ j.castSucc - θ j.succ ∈ shell1D ε M}, F θ) atTop
      (𝓝 (∫ θ in {θ : Fin (n + 1) → ℝ | ∀ j ∈ s, ε ≤ |θ j.castSucc - θ j.succ|}, F θ)) := by
  let D : Set (Fin (n + 1) → ℝ) := {θ | ∀ j ∈ s, ε ≤ |θ j.castSucc - θ j.succ|}
  let S : ℝ → Set (Fin (n + 1) → ℝ) := fun M => {θ | ∀ j ∈ s, θ j.castSucc - θ j.succ ∈ shell1D ε M}
  have hmD : MeasurableSet D := by
    rw [show D = ⋂ j : {j // j ∈ s},
        {θ : Fin (n + 1) → ℝ | ε ≤ |θ j.1.castSucc - θ j.1.succ|} by ext θ; simp [D]]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j.1.castSucc).sub (measurable_pi_apply j.1.succ)).norm)
  have hmS : ∀ M : ℝ, MeasurableSet (S M) := fun M => by
    rw [show S M = ⋂ j : {j // j ∈ s},
        {θ : Fin (n + 1) → ℝ | θ j.1.castSucc - θ j.1.succ ∈ shell1D ε M} by ext θ; simp [S]]
    exact MeasurableSet.iInter fun j => (measurableSet_shell1D ε M).preimage
      ((measurable_pi_apply j.1.castSucc).sub (measurable_pi_apply j.1.succ))
  have hF_ind : Integrable (D.indicator F) volume := (integrable_indicator_iff hmD).mpr hF
  change Tendsto (fun M : ℝ => ∫ θ in S M, F θ) atTop (𝓝 (∫ θ in D, F θ))
  simp_rw [← integral_indicator (hmS _), ← integral_indicator hmD]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun θ => ‖D.indicator F θ‖)
    (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M => ?_) hF_ind.norm
    (Eventually.of_forall fun θ => ?_)
  · exact (hF.mono_set fun θ hθ j hj => (hθ j hj).1).integrable_indicator (hmS M)
      |>.aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    by_cases hM : θ ∈ S M
    · rw [Set.indicator_of_mem hM, Set.indicator_of_mem (fun j hj => (hM j hj).1)]
    · rw [Set.indicator_of_notMem hM, norm_zero]; exact norm_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (∑ j : Fin n, |θ j.castSucc - θ j.succ|)] with M hM
    have hiff : θ ∈ S M ↔ θ ∈ D := ⟨fun h j hj => (h j hj).1, fun h j hj => ⟨h j hj,
      (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans hM⟩⟩
    by_cases hθ : θ ∈ D
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem (hiff.mpr hθ)]
    · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem (mt hiff.mp hθ)]

/-! ### 4. Exact Finite-`ε` Sine-Integral Formula and Principal-Value Limit -/

/-- Exact finite-cutoff evaluation of `pvClusterIntegral c ε` (`0 < ε`) as a passage-probability
expectation of regularized sine-integral step factors. -/
theorem pvClusterIntegral_eq_integral_sineIntegral {n : ℕ} (c : StripConfig n)
    {ε : ℝ} (hε : 0 < ε) :
    pvClusterIntegral c ε =
      ((∫ u : Fin n → ℝ, passageProb { c with x := u } *
        ∏ j : Fin n, (1 / 2 * Real.sign (c.x j - u j) -
          1 / Real.pi * Real.sineIntegral (ε * (c.x j - u j) / corrScale c.R c.m)) : ℝ) : ℂ) := by
  let F : (Fin (n + 1) → ℝ) → ℂ := fun θ => kinematicalPoleProd θ * spectralKernel c.eta c.tau θ
  let S : ℝ → Set (Fin (n + 1) → ℝ) := fun M =>
    {θ | ∀ j ∈ (Finset.univ : Finset (Fin n)), θ j.castSucc - θ j.succ ∈ shell1D ε M}
  have hD_eq : {θ : Fin (n + 1) → ℝ |
      ∀ j ∈ (Finset.univ : Finset (Fin n)), ε ≤ |θ j.castSucc - θ j.succ|} = pvDomain n ε := by
    ext θ; simp [pvDomain_def]
  have hF_dom : IntegrableOn F (pvDomain n ε) volume :=
    integrableOn_kinematicalPoleProd_mul_spectralKernel c hε
  let pref : ℂ := ((2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℤ)) : ℝ) : ℂ)
  have hL : Tendsto (fun M : ℝ => pref * ∫ θ in S M, F θ) atTop (𝓝 (pvClusterIntegral c ε)) := by
    rw [pvClusterIntegral_def, ← hD_eq]
    exact (tendsto_setIntegral_shell_subset Finset.univ ε (hD_eq.symm ▸ hF_dom)).const_mul pref
  have hshell_eq : ∀ {M : ℝ}, ε ≤ M → pref * (∫ θ in S M, F θ) =
      ((∫ u : Fin n → ℝ, passageProb { c with x := u } * ∏ j : Fin n, ((1 / Real.pi) *
        (Real.sineIntegral (M * ((c.x j - u j) / corrScale c.R c.m)) -
          Real.sineIntegral (ε * ((c.x j - u j) / corrScale c.R c.m))))) : ℝ) := by
    intro M hεM
    let box : Set (ℝ × (Fin n → ℝ)) := Set.univ ×ˢ shellBox n ε M
    have hmS : MeasurableSet (S M) := by
      rw [show S M = ⋂ j : Fin n, {θ : Fin (n + 1) → ℝ | θ j.castSucc - θ j.succ ∈ shell1D ε M} by
        ext θ; simp [S]]
      exact MeasurableSet.iInter fun j => (measurableSet_shell1D ε M).preimage
        ((measurable_pi_apply j.castSucc).sub (measurable_pi_apply j.succ))
    have hmp := measurePreserving_shearEquiv n
    have hpre : shearEquiv n ⁻¹' S M = box := by
      ext ⟨t, δ⟩
      change (∀ j : Fin n, j ∈ (Finset.univ : Finset (Fin n)) →
        shear t δ j.castSucc - shear t δ j.succ ∈ shell1D ε M) ↔ (t, δ) ∈ box
      simp [box, shellBox, shear_diff]
    have hF_sh : IntegrableOn F (S M) volume :=
      hF_dom.mono_set fun θ hθ j => (hθ j (Finset.mem_univ j)).1
    have hcomp_ind : ((S M).indicator F) ∘ shearEquiv n = box.indicator (F ∘ shearEquiv n) := by
      ext p; exact hpre ▸ (Set.indicator_comp_right (shearEquiv n) (x := p)).symm
    have hint_pull : Integrable (box.indicator (F ∘ shearEquiv n)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hcomp_ind]
      exact (hmp.integrable_comp_emb (shearEquiv n).measurableEmbedding).mpr
        ((integrable_indicator_iff hmS).mpr hF_sh)
    rw [← integral_indicator hmS, ← hmp.integral_comp (shearEquiv n).measurableEmbedding]
    change pref * (∫ p, ((S M).indicator F ∘ shearEquiv n) p) = _
    rw [hcomp_ind, Measure.volume_eq_prod, integral_prod_swap_iter hint_pull]
    have hind_pull : (∫ δ : Fin n → ℝ, ∫ t : ℝ, box.indicator (F ∘ shearEquiv n) (t, δ)) =
        ∫ δ in shellBox n ε M, ((√Real.pi : ℝ) : ℂ) *
          ((∏ j : Fin n, (-Complex.I) / ((δ j : ℝ) : ℂ)) *
            ∫ u : Fin n → ℝ, ((passageProb { c with x := u } : ℝ) : ℂ) * ∏ j : Fin n,
              Complex.exp (Complex.I * ((δ j * ((c.x j - u j) / corrScale c.R c.m) : ℝ) : ℂ))) := by
      rw [← integral_indicator (measurableSet_shellBox n ε M)]
      refine integral_congr_ae (ae_of_all _ fun δ => ?_); dsimp only
      by_cases hδ : δ ∈ shellBox n ε M
      · rw [Set.indicator_of_mem hδ]
        have hpt : ∀ t : ℝ, box.indicator (F ∘ shearEquiv n) (t, δ) =
            (∏ j : Fin n, (-Complex.I) / ((δ j : ℝ) : ℂ)) *
              spectralKernel c.eta c.tau (shear t δ) := fun t => by
          rw [Set.indicator_of_mem (show (t, δ) ∈ box from ⟨trivial, hδ⟩)]
          change F (shear t δ) = _; dsimp only [F]; congr 1; rw [kinematicalPoleProd_def]
          exact Finset.prod_congr rfl fun j _ => by rw [shear_diff]
        simp_rw [hpt]; rw [integral_const_mul, integral_spectralKernel_shear, mul_left_comm]
      · simp [box, hδ]
    have hpref_sqrt : pref * ((√Real.pi : ℝ) : ℂ) = (((2 * Real.pi) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
      dsimp only [pref]; rw [← Complex.ofReal_mul]; congr 1
      have hpi : 2 * √Real.pi * √Real.pi = 2 * Real.pi := by
        rw [mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      rw [show -(n + 1 : ℤ) = (-1 : ℤ) + -(n : ℤ) by ring, zpow_add₀ h2pi_ne, zpow_neg_one]
      linear_combination (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (-(n : ℤ)) * hpi +
        (2 * Real.pi) ^ (-(n : ℤ)) * mul_inv_cancel₀ h2pi_ne
    rw [hind_pull, integral_const_mul, ← mul_assoc, hpref_sqrt]
    exact shellBox_fourier_eq hε hεM c.x (integrable_passageProb_x c)
  have hR := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sineIntegral_shell_atTop (corrScale_pos c.hR c.hm) ε c.x
      (integrable_passageProb_x c))).congr'
    (by filter_upwards [eventually_ge_atTop ε] with M hM; exact (hshell_eq hM).symm)
  exact tendsto_nhds_unique hL hR

/-- Principal-value limit `Lbag kinematicalPoleProd Rbag = 2 ^ (-n) * stripClusterFun c` as
`ε → 0⁺`. -/
theorem tendsto_pvClusterIntegral_nhdsGT_zero {n : ℕ} (c : StripConfig n) :
    Tendsto (fun ε : ℝ => pvClusterIntegral c ε) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ (-(n : ℤ)) * stripClusterFun c : ℝ) : ℂ)) := by
  have h0 := (tendsto_sineIntegral_weight_nhds_zero (corrScale c.R c.m) c.x
    (integrable_passageProb_x c)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [← stripClusterFun_eq_integral_passageProb c] at h0
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pvClusterIntegral_eq_integral_sineIntegral c hε).symm

/-- Rescaled principal-value limit `2 ^ n * pvClusterIntegral c ε → stripClusterFun c`
as `ε → 0⁺`. -/
theorem tendsto_two_pow_mul_pvClusterIntegral_nhdsGT_zero {n : ℕ} (c : StripConfig n) :
    Tendsto (fun ε : ℝ => ((2 : ℂ) ^ n) * pvClusterIntegral c ε) (𝓝[>] 0)
      (𝓝 ((stripClusterFun c : ℝ) : ℂ)) := by
  refine ((tendsto_pvClusterIntegral_nhdsGT_zero c).const_mul ((2 : ℂ) ^ n)).trans_eq
    (congrArg nhds ?_)
  rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
  congr 1; rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n two_ne_zero),
    one_mul]


/-! ### 5. Subleading `(n - 1)`-Pole Principal-Value Kernel and Derivative Identities -/

/-- Principal-value cutoff domain `{θ | ∀ j ≠ k, ε ≤ |θ_j - θ_{j + 1}|}` omitting pole `k`. -/
def pvSubleadingDomain (n : ℕ) (k : Fin n) (ε : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {θ | ∀ j : Fin n, j ≠ k → ε ≤ |θ j.castSucc - θ j.succ|}

/-- Definitional unfolding of `pvSubleadingDomain`. -/
theorem pvSubleadingDomain_def (n : ℕ) (k : Fin n) (ε : ℝ) :
    pvSubleadingDomain n k ε = {θ | ∀ j : Fin n, j ≠ k → ε ≤ |θ j.castSucc - θ j.succ|} := by rfl

@[simp, grind =]
theorem mem_pvSubleadingDomain {n : ℕ} {k : Fin n} {ε : ℝ} {θ : Fin (n + 1) → ℝ} :
    θ ∈ pvSubleadingDomain n k ε ↔ ∀ j : Fin n, j ≠ k → ε ≤ |θ j.castSucc - θ j.succ| := by rfl

/-- Subleading `(n - 1)`-pole matrix element `∏_{j ≠ k} (-I) / (θ_j - θ_{j + 1})`. -/
def subleadingPoleProd {n : ℕ} (k : Fin n) (θ : Fin (n + 1) → ℝ) : ℂ :=
  ∏ j ∈ Finset.univ.erase k, (-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ)

/-- Definitional unfolding of `subleadingPoleProd`. -/
theorem subleadingPoleProd_def {n : ℕ} (k : Fin n) (θ : Fin (n + 1) → ℝ) :
    subleadingPoleProd k θ =
      ∏ j ∈ Finset.univ.erase k, (-Complex.I) / ((θ j.castSucc - θ j.succ : ℝ) : ℂ) := by rfl

/-- Homogeneity of degree `-n + 1` of the subleading `(n - 1)`-pole matrix element. -/
theorem subleadingPoleProd_smul {n : ℕ} (k : Fin n) {α : ℝ} (hα : 0 < α)
    {θ : Fin (n + 1) → ℝ} (hθ : ∀ j : Fin n, j ≠ k → θ j.castSucc ≠ θ j.succ) :
    subleadingPoleProd k (α • θ) =
      ((α ^ (-(n : ℤ) + 1) : ℝ) : ℂ) * subleadingPoleProd k θ := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpow : (((α ^ (-(n : ℤ) + 1) : ℝ) : ℂ)) = ∏ _j ∈ Finset.univ.erase k, ((α : ℂ))⁻¹ := by
    have hcard : (Finset.univ.erase k).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hcard, show -(n : ℤ) + 1 = -(((n - 1 : ℕ) : ℤ)) by have := k.pos; omega,
      Complex.ofReal_zpow, zpow_neg, zpow_natCast, inv_pow]
  rw [subleadingPoleProd_def, subleadingPoleProd_def, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjd : ((θ j.castSucc - θ j.succ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hθ j (Finset.ne_of_mem_erase hj)))
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, Complex.ofReal_mul]; field_simp [hαc, hjd]

/-- Integrability of `subleadingPoleProd k * spectralKernel c.eta c.tau` on
`pvSubleadingDomain n k ε`. -/
theorem integrableOn_subleadingPoleProd_mul_spectralKernel {n : ℕ} (c : StripConfig n)
    (k : Fin n) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ => subleadingPoleProd k θ * spectralKernel c.eta c.tau θ)
      (pvSubleadingDomain n k ε) volume := by
  have hset : {θ : Fin (n + 1) → ℝ | ∀ j ∈ Finset.univ.erase k, ε ≤ |θ j.castSucc - θ j.succ|} =
      pvSubleadingDomain n k ε := by ext θ; simp [pvSubleadingDomain_def]
  simpa only [subleadingPoleProd_def, hset] using
    integrableOn_poleProd_subset c (Finset.univ.erase k) hε

/-- Cutoff subleading principal-value integral `Lbag subleadingPoleProd k Rbag_ε` at cutoff `ε`. -/
def pvSubleadingIntegral {n : ℕ} (c : StripConfig n) (k : Fin n) (ε : ℝ) : ℂ :=
  ((2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) *
    ∫ θ in pvSubleadingDomain n k ε, subleadingPoleProd k θ * spectralKernel c.eta c.tau θ

/-- Definitional unfolding of `pvSubleadingIntegral`. -/
theorem pvSubleadingIntegral_def {n : ℕ} (c : StripConfig n) (k : Fin n) (ε : ℝ) :
    pvSubleadingIntegral c k ε = ((2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℤ)) : ℝ) : ℂ) *
      ∫ θ in pvSubleadingDomain n k ε, subleadingPoleProd k θ * spectralKernel c.eta c.tau θ := by
  rfl

private lemma continuous_fin_sum {α : Type*} [TopologicalSpace α] {r : ℕ}
    {f : Fin r → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a => ∑ i : Fin r, f i a) := by
  induction r with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Fin.sum_univ_succ]; exact (hf 0).add (ih fun i => hf i.succ)

private lemma continuous_fin_prod_complex {α : Type*} [TopologicalSpace α] {r : ℕ}
    {f : Fin r → α → ℂ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a => ∏ i : Fin r, f i a) := by
  induction r with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih fun i => hf i.succ)

private lemma integrable_pi_insertNth {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (k : Fin (m + 1)) {f : (Fin (m + 1) → ℝ) → E} (hf : Integrable f volume) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => f (k.insertNth z.1 z.2)) (volume.prod volume) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have heq : (fun z : ℝ × (Fin m → ℝ) => f (k.insertNth z.1 z.2)) = f ∘ e := by
    ext z; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  rw [← Measure.volume_eq_prod, heq]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf

private lemma integral_pi_insertNth_swap {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : Fin (m + 1)) {f : (Fin (m + 1) → ℝ) → E} (hf : Integrable f volume) :
    (∫ u : Fin (m + 1) → ℝ, f u) = ∫ u' : Fin m → ℝ, ∫ v : ℝ, f (k.insertNth v u') := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
  have heq : (fun z : ℝ × (Fin m → ℝ) => f (k.insertNth z.1 z.2)) = f ∘ e := by
    ext z; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  rw [← hmp.integral_comp e.measurableEmbedding f]
  change (∫ z : ℝ × (Fin m → ℝ), (f ∘ e) z) = _
  rw [← heq, Measure.volume_eq_prod, integral_prod_swap_iter (integrable_pi_insertNth k hf)]

private lemma fourier_real_gaussian {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) =
      ((√(Real.pi / b) * Real.exp (-ξ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  rw [fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (ξ : ℂ), ← Complex.ofReal_div,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le), ← Real.sqrt_eq_rpow,
    Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; push_cast; field_simp [hb.ne']

private lemma integrable_passageProb_insertNth {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) (s₀ : ℝ) :
    Integrable (fun u' : Fin m → ℝ => passageProb { c with x := k.insertNth s₀ u' }) volume := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  have hins_cont : Continuous (fun u' : Fin m → ℝ => k.insertNth (α := fun _ => ℝ) s₀ u') :=
    continuous_pi fun j => by
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_const
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk; simpa using continuous_apply i
  refine ((Integrable.fintype_prod fun _ : Fin m => integrable_exp_neg_mul_sq hα).const_mul C).mono'
    ((continuous_passageProb_x c).comp hins_cont).aestronglyMeasurable (ae_of_all _ fun u' => ?_)
  rw [Real.norm_eq_abs]
  have hb := hbound (k.insertNth s₀ u')
  rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same,
    show (∏ i : Fin m, Real.exp (-α * (k.insertNth (α := fun _ => ℝ) s₀ u' (k.succAbove i)) ^ 2)) =
      ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) from
      Finset.prod_congr rfl fun i _ => by rw [k.insertNth_apply_succAbove]] at hb
  have hexp_le : Real.exp (-α * s₀ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s₀])
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hexp_le) hC)

private lemma integral_spectralKernel_shear_insertNth {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) (δ' : Fin m → ℝ) :
    (∫ s : ℝ, ∫ t : ℝ, spectralKernel c.eta c.tau (shear t (k.insertNth s δ'))) =
      ((2 * Real.pi * √Real.pi * corrScale c.R c.m : ℝ) : ℂ) * ∫ u' : Fin m → ℝ,
        ((passageProb { c with x := k.insertNth (c.x k) u' } : ℝ) : ℂ) *
          ∏ i : Fin m, Complex.exp (Complex.I *
            ((δ' i * ((c.x (k.succAbove i) - u' i) / corrScale c.R c.m) : ℝ) : ℂ)) := by
  let lam : ℝ := corrScale c.R c.m
  have hlam : 0 < lam := corrScale_pos c.hR c.hm
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := precisionMatrixB c.tau
  have hB_symm : B.IsSymm := precisionMatrixB_isSymm c.tau
  have hB_pos : B.PosDef := precisionMatrixB_posDef c.tau c.tau_top c.tau_strictAnti c.tau_bot
  let ek : Fin (m + 1) → ℝ := Pi.single k (1 / lam)
  have hek_ne : ek ≠ 0 := fun h0 => by have hk := congrFun h0 k; simp [ek, hlam.ne'] at hk
  let α : ℝ := ek ⬝ᵥ B.mulVec ek
  have hα : 0 < α := by simpa only [star_trivial] using hB_pos.dotProduct_mulVec_pos hek_ne
  let η₀ : (Fin m → ℝ) → Fin (m + 1) → ℝ := fun u' => ({ c with x := k.insertNth 0 u' }).eta
  let v₀ : (Fin m → ℝ) → ℝ := fun u' => -(ek ⬝ᵥ B.mulVec (η₀ u')) / α
  let Crem : (Fin m → ℝ) → ℝ := fun u' => (η₀ u' ⬝ᵥ B.mulVec (η₀ u')) - α * (v₀ u') ^ 2
  let A : (Fin m → ℝ) → ℝ := fun u' =>
    (lam ^ (-(m + 1 : ℤ)) * normFactorN c.tau) * Real.exp (-Crem u')
  have hη₀_cont : Continuous η₀ := continuous_pi fun j => by
    by_cases hjk : j = k
    · subst hjk; simp [η₀, StripConfig.eta_def, rescaledX_def, continuous_const]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      simpa [η₀, StripConfig.eta_def, rescaledX_def, lam] using
        (continuous_apply i : Continuous fun u' : Fin m → ℝ => u' i).div_const lam
  have hv₀_cont : Continuous v₀ := by
    dsimp only [v₀, dotProduct, Matrix.mulVec]
    exact (Continuous.neg (continuous_fin_sum fun i => continuous_const.mul
      (continuous_fin_sum fun j => continuous_const.mul
        ((continuous_apply j).comp hη₀_cont)))).div_const α
  have hA_cont : Continuous A := by
    dsimp only [A, Crem, dotProduct, Matrix.mulVec]
    exact continuous_const.mul (Real.continuous_exp.comp (Continuous.neg
      ((continuous_fin_sum fun i => ((continuous_apply i).comp hη₀_cont).mul
        (continuous_fin_sum fun j => continuous_const.mul ((continuous_apply j).comp hη₀_cont))).sub
        (continuous_const.mul (hv₀_cont.pow 2)))))
  have hpp_gauss : ∀ (v : ℝ) (u' : Fin m → ℝ),
      passageProb { c with x := k.insertNth v u' } = A u' * Real.exp (-α * (v - v₀ u') ^ 2) :=
    fun v u' => by
      have heta_lin : ({ c with x := k.insertNth v u' } : StripConfig (m + 1)).eta =
          η₀ u' + v • ek := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, StripConfig.eta_def,
          rescaledX_def, η₀, ek]
        by_cases hjk : j = k
        · subst hjk; simp [lam]; ring
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk; simp [Fin.succAbove_ne k i]
      have hsym : (η₀ u') ⬝ᵥ B.mulVec ek = ek ⬝ᵥ B.mulVec (η₀ u') := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_symm.eq, dotProduct_comm]
      have hq : quadFormB ({ c with x := k.insertNth v u' } : StripConfig (m + 1)).eta c.tau =
          Crem u' + α * (v - v₀ u') ^ 2 := by
        have hα0 : ek ⬝ᵥ B.mulVec ek ≠ 0 := hα.ne'
        rw [quadFormB_eq_mulVec, heta_lin]
        change (η₀ u' + v • ek) ⬝ᵥ B.mulVec (η₀ u' + v • ek) = Crem u' + α * (v - v₀ u') ^ 2
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]; dsimp only [Crem, v₀, α]; field_simp [hα0]
        ring
      rw [passageProb_eq_normFactor_exp { c with x := k.insertNth v u' }]
      change (lam ^ (-(m + 1 : ℤ)) * normFactorN c.tau) * Real.exp (-quadFormB
        ({ c with x := k.insertNth v u' } : StripConfig (m + 1)).eta c.tau) = _
      rw [hq, show -(Crem u' + α * (v - v₀ u') ^ 2) = -Crem u' + -α * (v - v₀ u') ^ 2 by ring,
        Real.exp_add, ← mul_assoc]
  have hA_nonneg : ∀ u' : Fin m → ℝ, 0 ≤ A u' := fun u' => by
    have h := hpp_gauss (v₀ u') u'
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h ▸ passageProb_nonneg _
  have hA_int : Integrable A volume := by
    have hint_marg := (integrable_pi_insertNth k (integrable_passageProb_x c)).integral_prod_right
    have hmarg_eq : (fun u' : Fin m → ℝ => ∫ v : ℝ, passageProb { c with x := k.insertNth v u' }) =
        fun u' => √(Real.pi / α) * A u' := by
      ext u'; simp_rw [hpp_gauss]
      rw [integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun v : ℝ => Real.exp (-α * v ^ 2)) (v₀ u'),
        integral_gaussian, mul_comm]
    rw [hmarg_eq] at hint_marg
    have hsqrt_ne : √(Real.pi / α) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)).ne'
    simpa only [inv_mul_cancel_left₀ hsqrt_ne] using hint_marg.const_mul (√(Real.pi / α))⁻¹
  let β : ℝ := 1 / (4 * α * lam ^ 2)
  have hβ : 0 < β := by dsimp [β]; positivity
  let phaseRest : (Fin m → ℝ) → ℂ := fun u' =>
    ∏ i : Fin m, Complex.exp (Complex.I * ((δ' i * ((c.x (k.succAbove i) - u' i) / lam) : ℝ) : ℂ))
  let H : ℝ → (Fin m → ℝ) → ℂ := fun s u' =>
    ((A u' * √(Real.pi / α) * Real.exp (-β * s ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((c.x k - v₀ u') / lam : ℝ) : ℂ) * (s : ℂ)) * phaseRest u'
  have h1d_u : ∀ s : ℝ, (∫ u : Fin (m + 1) → ℝ, ((passageProb { c with x := u } : ℝ) : ℂ) *
        ∏ j : Fin (m + 1), Complex.exp (Complex.I *
          (((k.insertNth (α := fun _ => ℝ) s δ') j * ((c.x j - u j) / lam) : ℝ) : ℂ))) =
      ∫ u' : Fin m → ℝ, H s u' := fun s => by
    have hG_int : Integrable (fun u : Fin (m + 1) → ℝ =>
        ((passageProb { c with x := u } : ℝ) : ℂ) * ∏ j : Fin (m + 1), Complex.exp (Complex.I *
          (((k.insertNth (α := fun _ => ℝ) s δ') j * ((c.x j - u j) / lam) : ℝ) : ℂ))) volume :=
      (integrable_passageProb_x c).norm.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (continuous_passageProb_x c).aestronglyMeasurable).mul
          (Finset.measurable_prod _ fun _ _ => by fun_prop).aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_mul, Complex.norm_real, norm_prod,
          Finset.prod_eq_one fun j _ => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one])
    rw [integral_pi_insertNth_swap k hG_int]
    refine integral_congr_ae (ae_of_all _ fun u' => ?_); dsimp only [H]
    have hsplit : ∀ v : ℝ, ((passageProb { c with x := k.insertNth v u' } : ℝ) : ℂ) *
          (∏ j : Fin (m + 1), Complex.exp (Complex.I * (((k.insertNth (α := fun _ => ℝ) s δ') j *
            ((c.x j - (k.insertNth (α := fun _ => ℝ) v u') j) / lam) : ℝ) : ℂ))) =
        (((A u' : ℝ) : ℂ) * phaseRest u') *
          (Complex.exp (Complex.I * ((s * ((c.x k - v) / lam) : ℝ) : ℂ)) *
            Complex.exp (-((α : ℂ) * ((v - v₀ u' : ℝ) : ℂ) ^ 2))) := fun v => by
      have hexp_re : ((A u' * Real.exp (-α * (v - v₀ u') ^ 2) : ℝ) : ℂ) =
          ((A u' : ℝ) : ℂ) * Complex.exp (-((α : ℂ) * ((v - v₀ u' : ℝ) : ℂ) ^ 2)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      rw [hpp_gauss v u', hexp_re, Fin.prod_univ_succAbove _ k, k.insertNth_apply_same,
        k.insertNth_apply_same, show (∏ i : Fin m, Complex.exp (Complex.I *
            (((k.insertNth (α := fun _ => ℝ) s δ') (k.succAbove i) *
              ((c.x (k.succAbove i) - (k.insertNth (α := fun _ => ℝ) v u') (k.succAbove i)) /
                lam) : ℝ) : ℂ))) = phaseRest u' from
          Finset.prod_congr rfl fun i _ => by simp only [Fin.insertNth_apply_succAbove]]
      ring
    simp_rw [hsplit]; rw [integral_const_mul, ← MeasureTheory.integral_add_right_eq_self _ (v₀ u')]
    have hshift :
        (∫ w : ℝ, Complex.exp (Complex.I * ((s * ((c.x k - (w + v₀ u')) / lam) : ℝ) : ℂ)) *
          Complex.exp (-((α : ℂ) * ((w + v₀ u' - v₀ u' : ℝ) : ℂ) ^ 2))) =
        Complex.exp (Complex.I * (((c.x k - v₀ u') / lam : ℝ) : ℂ) * (s : ℂ)) *
          ∫ w : ℝ, Complex.exp (Complex.I * ((-s / lam : ℝ) : ℂ) * (w : ℂ)) *
            Complex.exp (-(α : ℂ) * (w : ℂ) ^ 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp only
      have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
      rw [add_sub_cancel_right, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hlam_c]; ring
    have hgauss_s : ((√(Real.pi / α) * Real.exp (-(-s / lam) ^ 2 / (4 * α)) : ℝ) : ℂ) =
        ((√(Real.pi / α) * Real.exp (-β * s ^ 2) : ℝ) : ℂ) := by
      congr 2; dsimp only [β]; field_simp [hα.ne', hlam.ne']
    rw [hshift, fourier_real_gaussian hα (-s / lam), hgauss_s,
      Complex.ofReal_mul (A u' * √(Real.pi / α)), Complex.ofReal_mul (A u'),
      Complex.ofReal_mul (√(Real.pi / α))]; ring
  rw [funext fun s => integral_spectralKernel_shear c (k.insertNth s δ'),
    integral_const_mul, funext h1d_u]
  have hH_cont : Continuous (Function.uncurry H) := by
    dsimp only [Function.uncurry, H, phaseRest]
    exact ((Complex.continuous_ofReal.comp (((hA_cont.comp continuous_snd).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.sub (hv₀_cont.comp continuous_snd)).div_const lam))).mul
        (Complex.continuous_ofReal.comp continuous_fst)))).mul
      (continuous_fin_prod_complex fun i => by fun_prop)
  have hH_norm : ∀ (s : ℝ) (u' : Fin m → ℝ),
      ‖H s u'‖ = (A u' * √(Real.pi / α)) * Real.exp (-β * s ^ 2) := fun s u' => by
    dsimp only [H, phaseRest]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hA_nonneg u') (Real.sqrt_nonneg _))
        (Real.exp_pos _).le),
      show Complex.I * (((c.x k - v₀ u') / lam : ℝ) : ℂ) * (s : ℂ) =
        ((((c.x k - v₀ u') / lam * s : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod,
      Finset.prod_eq_one fun i _ => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one]
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hH_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((hA_int.mul_const (√(Real.pi / α))).mul_const (Real.exp (-β * s ^ 2))).mono'
        (hH_cont.comp (Continuous.prodMk_right s)).aestronglyMeasurable
        (ae_of_all _ fun u' => by dsimp only [Function.uncurry]; rw [hH_norm])
    · rw [show (fun x : ℝ => ∫ y : Fin m → ℝ, ‖Function.uncurry H (x, y)‖) =
          fun x => (∫ y : Fin m → ℝ, A y * √(Real.pi / α)) * Real.exp (-β * x ^ 2) by
        ext x; dsimp only [Function.uncurry]; simp_rw [hH_norm, integral_mul_const]]
      exact (integrable_exp_neg_mul_sq hβ).const_mul _
  change ((√Real.pi : ℝ) : ℂ) * (∫ s : ℝ, ∫ u' : Fin m → ℝ, H s u') = _
  rw [MeasureTheory.integral_integral_swap hH_int]
  have hs_eval : ∀ u' : Fin m → ℝ, (∫ s : ℝ, H s u') = ((2 * Real.pi * lam : ℝ) : ℂ) *
      (((passageProb { c with x := k.insertNth (c.x k) u' } : ℝ) : ℂ) * phaseRest u') :=
    fun u' => by
      have hpull : (fun s : ℝ => H s u') = fun s : ℝ =>
          (((A u' * √(Real.pi / α) : ℝ) : ℂ) * phaseRest u') *
            (Complex.exp (Complex.I * (((c.x k - v₀ u') / lam : ℝ) : ℂ) * (s : ℂ)) *
              Complex.exp (-(β : ℂ) * (s : ℂ) ^ 2)) := by
        ext s; dsimp only [H]
        have hexp_b : ((Real.exp (-β * s ^ 2) : ℝ) : ℂ) = Complex.exp (-(β : ℂ) * (s : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [Complex.ofReal_mul (A u' * √(Real.pi / α)), hexp_b]; ring
      have hprod_sqrt : √(Real.pi / α) * √(Real.pi / β) = 2 * Real.pi * lam := by
        rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le hα.le), show (Real.pi / α) * (Real.pi / β) =
            (2 * Real.pi * lam) ^ 2 by dsimp only [β]; field_simp [hα.ne', hlam.ne']; ring,
          Real.sqrt_sq (by positivity)]
      have hgauss_x : ((√(Real.pi / β) * Real.exp (-((c.x k - v₀ u') / lam) ^ 2 / (4 * β)) : ℝ) :
          ℂ) = ((√(Real.pi / β) * Real.exp (-α * (c.x k - v₀ u') ^ 2) : ℝ) : ℂ) := by
        congr 2; dsimp only [β]; field_simp [hα.ne', hlam.ne']
      rw [hpull, integral_const_mul, fourier_real_gaussian hβ ((c.x k - v₀ u') / lam), hgauss_x,
        hpp_gauss (c.x k) u', Complex.ofReal_mul (A u'), Complex.ofReal_mul (A u'),
        Complex.ofReal_mul (√(Real.pi / β))]
      have hprod_c : ((√(Real.pi / α) : ℝ) : ℂ) * ((√(Real.pi / β) : ℝ) : ℂ) =
          ((2 * Real.pi * lam : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hprod_sqrt]
      linear_combination ((A u' : ℝ) : ℂ) * ((Real.exp (-α * (c.x k - v₀ u') ^ 2) : ℝ) : ℂ) *
        phaseRest u' * hprod_c
  simp_rw [hs_eval]; rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring

/-- Exact finite-cutoff evaluation of `pvSubleadingIntegral c k ε` (`0 < ε`) by pinning
`u_k = c.x k` and integrating the remaining `m` regularized sine-integral step factors. -/
theorem pvSubleadingIntegral_eq_integral_sineIntegral {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) {ε : ℝ} (hε : 0 < ε) :
    pvSubleadingIntegral c k ε =
      ((corrScale c.R c.m * ∫ u' : Fin m → ℝ,
        passageProb { c with x := k.insertNth (α := fun _ => ℝ) (c.x k) u' } *
          ∏ i : Fin m, (1 / 2 * Real.sign (c.x (k.succAbove i) - u' i) -
            1 / Real.pi * Real.sineIntegral
              (ε * (c.x (k.succAbove i) - u' i) / corrScale c.R c.m)) : ℝ) : ℂ) := by
  let lam : ℝ := corrScale c.R c.m
  let x' : Fin m → ℝ := c.x ∘ k.succAbove
  let F : (Fin (m + 2) → ℝ) → ℂ := fun θ => subleadingPoleProd k θ * spectralKernel c.eta c.tau θ
  let S : ℝ → Set (Fin (m + 2) → ℝ) := fun M =>
    {θ | ∀ j ∈ Finset.univ.erase k, θ j.castSucc - θ j.succ ∈ shell1D ε M}
  have hD_eq : {θ : Fin (m + 2) → ℝ |
      ∀ j ∈ Finset.univ.erase k, ε ≤ |θ j.castSucc - θ j.succ|} =
      pvSubleadingDomain (m + 1) k ε := by ext θ; simp [pvSubleadingDomain_def]
  have hF_dom : IntegrableOn F (pvSubleadingDomain (m + 1) k ε) volume :=
    integrableOn_subleadingPoleProd_mul_spectralKernel c k hε
  let pref : ℂ := ((2 * √Real.pi * (2 * Real.pi) ^ (-((m + 1 : ℕ) + 1 : ℤ)) : ℝ) : ℂ)
  have hL : Tendsto (fun M : ℝ => pref * ∫ θ in S M, F θ)
      atTop (𝓝 (pvSubleadingIntegral c k ε)) := by
    rw [pvSubleadingIntegral_def, ← hD_eq]
    exact (tendsto_setIntegral_shell_subset (Finset.univ.erase k) ε (hD_eq.symm ▸ hF_dom)).const_mul
      pref
  let gk : (Fin m → ℝ) → ℝ := fun u' => lam * passageProb { c with x := k.insertNth (c.x k) u' }
  have hgk_int : Integrable gk volume :=
    (integrable_passageProb_insertNth c k (c.x k)).const_mul lam
  have hshell_eq : ∀ {M : ℝ}, ε ≤ M → pref * (∫ θ in S M, F θ) =
      ((∫ u' : Fin m → ℝ, gk u' * ∏ i : Fin m, ((1 / Real.pi) *
        (Real.sineIntegral (M * ((x' i - u' i) / lam)) -
          Real.sineIntegral (ε * ((x' i - u' i) / lam))))) : ℝ) := by
    intro M hεM
    let box : Set (ℝ × (ℝ × (Fin m → ℝ))) := Set.univ ×ˢ (Set.univ ×ˢ shellBox m ε M)
    have hmS : MeasurableSet (S M) := by
      rw [show S M = ⋂ j : {j : Fin (m + 1) // j ∈ Finset.univ.erase k},
          {θ : Fin (m + 2) → ℝ | θ j.1.castSucc - θ j.1.succ ∈ shell1D ε M} by ext θ; simp [S]]
      exact MeasurableSet.iInter fun j => (measurableSet_shell1D ε M).preimage
        ((measurable_pi_apply j.1.castSucc).sub (measurable_pi_apply j.1.succ))
    let ek := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
    let eTot : (ℝ × (ℝ × (Fin m → ℝ))) ≃ᵐ (Fin (m + 2) → ℝ) :=
      (MeasurableEquiv.refl ℝ |>.prodCongr ek).trans (shearEquiv (m + 1))
    have heTot : ∀ (t s : ℝ) (δ' : Fin m → ℝ), eTot (t, s, δ') = shear t (k.insertNth s δ') :=
      fun t s δ' => by
        change shear t (ek (s, δ')) = _; dsimp only [ek]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    have hmp_tot : MeasurePreserving eTot volume volume :=
      (measurePreserving_shearEquiv (m + 1)).comp ((MeasurePreserving.id volume).prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm)
    have hpre : eTot ⁻¹' S M = box := by
      ext ⟨t, s, δ'⟩
      change (∀ j ∈ Finset.univ.erase k,
        eTot (t, s, δ') j.castSucc - eTot (t, s, δ') j.succ ∈ shell1D ε M) ↔ (t, s, δ') ∈ box
      rw [heTot]; simp only [box, shear_diff, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_prod, mem_univ, true_and, shellBox, mem_ofPred_eq]
      exact ⟨fun h i => by simpa using h (k.succAbove i) (Fin.succAbove_ne k i),
        fun h j hj => by obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using h i⟩
    have hF_sh : IntegrableOn F (S M) volume :=
      hF_dom.mono_set fun θ hθ j hj => (hθ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
    have hcomp_ind : ((S M).indicator F) ∘ eTot = box.indicator (F ∘ eTot) := by
      ext p; exact hpre ▸ (Set.indicator_comp_right eTot (x := p)).symm
    have hint_pull : Integrable (box.indicator (F ∘ eTot)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hcomp_ind]
      exact (hmp_tot.integrable_comp_emb eTot.measurableEmbedding).mpr
        ((integrable_indicator_iff hmS).mpr hF_sh)
    have hint_s : Integrable (fun q : ℝ × (Fin m → ℝ) => ∫ t : ℝ, box.indicator (F ∘ eTot) (t, q))
        (volume.prod volume) := by
      have hsw := hint_pull.swap
      rw [Measure.volume_eq_prod (α := ℝ) (β := Fin m → ℝ)] at hsw
      exact hsw.integral_prod_left
    rw [← integral_indicator hmS, ← hmp_tot.integral_comp eTot.measurableEmbedding]
    change pref * (∫ p, ((S M).indicator F ∘ eTot) p) = _
    rw [hcomp_ind, Measure.volume_eq_prod, integral_prod_swap_iter hint_pull,
      Measure.volume_eq_prod, integral_prod_swap_iter hint_s]
    have hind_pull : (∫ δ' : Fin m → ℝ, ∫ s : ℝ, ∫ t : ℝ, box.indicator (F ∘ eTot) (t, s, δ')) =
        ∫ δ' in shellBox m ε M, ((2 * Real.pi * √Real.pi : ℝ) : ℂ) *
          ((∏ i : Fin m, (-Complex.I) / ((δ' i : ℝ) : ℂ)) * ∫ u' : Fin m → ℝ, ((gk u' : ℝ) : ℂ) *
            ∏ i : Fin m, Complex.exp (Complex.I * ((δ' i * ((x' i - u' i) / lam) : ℝ) : ℂ))) := by
      rw [← integral_indicator (measurableSet_shellBox m ε M)]
      refine integral_congr_ae (ae_of_all _ fun δ' => ?_); dsimp only
      by_cases hδ' : δ' ∈ shellBox m ε M
      · rw [Set.indicator_of_mem hδ']
        have hpt : ∀ (s t : ℝ), box.indicator (F ∘ eTot) (t, s, δ') =
            (∏ i : Fin m, (-Complex.I) / ((δ' i : ℝ) : ℂ)) *
              spectralKernel c.eta c.tau (shear t (k.insertNth s δ')) := fun s t => by
          rw [Set.indicator_of_mem (show (t, s, δ') ∈ box from ⟨trivial, trivial, hδ'⟩)]
          change F (eTot (t, s, δ')) = _; rw [heTot]; dsimp only [F]; congr 1
          have herase : (Finset.univ : Finset (Fin (m + 1))).erase k =
              Finset.univ.map (Fin.succAboveEmb k) := by
            conv_lhs => rw [Fin.univ_succAbove m k]
            exact Finset.erase_cons _
          rw [subleadingPoleProd_def, herase, Finset.prod_map]
          exact Finset.prod_congr rfl fun i _ => by simp [shear_diff, Fin.succAboveEmb_apply]
        simp_rw [hpt, integral_const_mul]
        rw [integral_spectralKernel_shear_insertNth,
          show ((2 * Real.pi * √Real.pi * corrScale c.R c.m : ℝ) : ℂ) =
            ((2 * Real.pi * √Real.pi : ℝ) : ℂ) * ((lam : ℝ) : ℂ) by push_cast; ring,
          mul_assoc ((2 * Real.pi * √Real.pi : ℝ) : ℂ), ← integral_const_mul, mul_left_comm]
        congr 2; refine integral_congr_ae (ae_of_all _ fun u' => ?_); dsimp only [gk, x', lam]
        rw [Complex.ofReal_mul, mul_assoc]; rfl
      · simp [box, hδ']
    have hpref_c : pref * ((2 * Real.pi * √Real.pi : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(m : ℤ)) : ℝ) : ℂ) := by
      dsimp only [pref]; rw [← Complex.ofReal_mul]; congr 1
      have hpi : 2 * √Real.pi * (2 * Real.pi * √Real.pi) = (2 * Real.pi) ^ (2 : ℤ) := by
        rw [zpow_two, show 2 * √Real.pi * (2 * Real.pi * √Real.pi) =
          2 * (2 * Real.pi) * (√Real.pi * √Real.pi) by ring, Real.mul_self_sqrt Real.pi_pos.le]
        ring
      rw [mul_right_comm, hpi, ← zpow_add₀ (by positivity : 2 * Real.pi ≠ 0)]; congr 1; push_cast
      ring
    rw [hind_pull, integral_const_mul, ← mul_assoc, hpref_c]
    exact shellBox_fourier_eq hε hεM x' hgk_int
  have hR := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sineIntegral_shell_atTop (corrScale_pos c.hR c.hm) ε x' hgk_int)).congr'
    (by filter_upwards [eventually_ge_atTop ε] with M hM; exact (hshell_eq hM).symm)
  rw [tendsto_nhds_unique hL hR]; congr 1
  dsimp only [gk, x', lam, Function.comp_apply]; simp_rw [mul_assoc, integral_const_mul]

/-- Principal-value limit of the subleading `(n - 1)`-pole integral in terms of the horizontal
partial derivative `∂_{x_k} stripClusterFun`:
`pvSubleadingIntegral c k ε → 2 ^ (-(m + 1)) * corrScale c.R c.m * deriv (...) (c.x k)`. -/
theorem tendsto_pvSubleadingIntegral_nhdsGT_zero {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) :
    Tendsto (fun ε : ℝ => pvSubleadingIntegral c k ε) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ (-(m + 1 : ℤ)) * corrScale c.R c.m *
        deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k) : ℝ) : ℂ)) := by
  have h0 := ((tendsto_sineIntegral_weight_nhds_zero (corrScale c.R c.m) (c.x ∘ k.succAbove)
    (integrable_passageProb_insertNth c k (c.x k))).const_mul (corrScale c.R c.m)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hrhs : corrScale c.R c.m * ((2 : ℝ) ^ (-(m : ℤ)) *
        ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i : Fin m, if u' i ≤ (c.x ∘ k.succAbove) i then (1 : ℝ) else -1) =
      (2 : ℝ) ^ (-(m + 1 : ℤ)) * corrScale c.R c.m *
        deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k) := by
    rw [deriv_stripClusterFun_updateX c k]; dsimp only [Function.comp_apply]
    have hpow : (2 : ℝ) ^ (-(m + 1 : ℤ)) * 2 = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show -(m + 1 : ℤ) = -(m : ℤ) + (-1 : ℤ) by ring, zpow_add₀ two_ne_zero, zpow_neg_one]
      ring
    linear_combination corrScale c.R c.m *
      (∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (c.x k) u' } *
        ∏ i : Fin m, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1) * hpow.symm
  rw [hrhs] at h0
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pvSubleadingIntegral_eq_integral_sineIntegral c k hε).symm

/-- Differentiability and chain-rule derivative of `stripClusterFun` with respect to the rescaled
horizontal coordinate `η_k = x_k / corrScale c.R c.m`. -/
theorem hasDerivAt_stripClusterFun_eta {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1)) :
    HasDerivAt (fun ηk => stripClusterFun (c.updateX k (corrScale c.R c.m * ηk)))
      (corrScale c.R c.m * deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k))
      (c.eta k) := by
  have hx : corrScale c.R c.m * c.eta k = c.x k := by
    rw [StripConfig.eta_def, rescaledX_def]
    exact mul_div_cancel₀ (c.x k) (corrScale_pos c.hR c.hm).ne'
  have hd_in : HasDerivAt (fun ηk : ℝ => corrScale c.R c.m * ηk) (corrScale c.R c.m) (c.eta k) := by
    simpa using (hasDerivAt_id (c.eta k)).const_mul (corrScale c.R c.m)
  have hd_out : HasDerivAt (fun s => stripClusterFun (c.updateX k s))
      (deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k)) (corrScale c.R c.m * c.eta k) := by
    rw [hx, deriv_stripClusterFun_updateX c k]; exact hasDerivAt_stripClusterFun_updateX c k
  exact (hd_out.comp (c.eta k) hd_in).congr_deriv (by ring)

/-- Rescaled-coordinate form of the subleading `(n - 1)`-pole principal-value identity:
`pvSubleadingIntegral c k ε → 2 ^ (-(m + 1)) * ∂_{η_k} stripClusterFun` as `ε → 0⁺`. -/
theorem tendsto_pvSubleadingIntegral_nhdsGT_zero_eta {m : ℕ} (c : StripConfig (m + 1))
    (k : Fin (m + 1)) :
    Tendsto (fun ε : ℝ => pvSubleadingIntegral c k ε) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ (-(m + 1 : ℤ)) *
        deriv (fun ηk => stripClusterFun (c.updateX k (corrScale c.R c.m * ηk))) (c.eta k) : ℝ) :
        ℂ)) := by
  rw [(hasDerivAt_stripClusterFun_eta c k).deriv, ← mul_assoc]
  exact tendsto_pvSubleadingIntegral_nhdsGT_zero c k

end Papers.arxiv_2104_05073
