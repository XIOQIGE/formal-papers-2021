module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2102_06485.SemiDiscreteScheme

import Papers.arxiv_2102_06485.LinearEvolutionRegularity
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# 2D $H^1_p \cap L^\infty$ Product and Nonlinear Peridynamic Operator Estimates

This module establishes the 2D periodic $H^1_p(V) \cap L^\infty(V)$ bilinear product estimate,
odd-power and power-difference estimates, periodic convolution regularity, and local Lipschitz
estimates in $H^1_p(V)$ for the nonlinear peridynamic operator `\eqref{eq:Lnew}` from Luciano
Lopez and Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic
model on a 2D lamina"* (`arXiv:2102.06485v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.06485».exists_mul_periodicSobolev1_of_linf`:
  2D $H^1_p(V) \cap L^\infty(V)$ product bound
  `‖F * G‖_{H^1_p} ≤ 2 * (‖G‖_{L^\infty} * ‖F‖_{H^1_p} + ‖F‖_{L^\infty} * ‖G‖_{H^1_p})`.
* `Papers.«arxiv-2102.06485».exists_periodicPeridynamicOp_diff_periodicSobolev1`:
  local $H^1_p(V) \cap L^\infty(V)$ Lipschitz bound for `periodicPeridynamicOp L C r` (`Odd r`).

## Source correspondence

* `arXiv:2102.06485v1`, Section 2.1 (`\label{sec:spectral}`, `\label{th:convergence}`,
  lines 526--540): nonlinear operator estimates supporting
  `theorem1_semiDiscrete_convergence_nonlinear`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2102_06485

private instance instIsNegInvariantVolumeTorus2 :
    (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact Measure.pi.isNegInvariant _

private def lpCastVol {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVol {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (n : Fin 2 → ℤ) :
    mFourierCoeff (lpCastVol h f) n = mFourierCoeff f n := by subst h; rfl

private theorem integral_conj_mul_lpCastVol {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))}
    (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastVol h f) t) * (lpCastVol h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by subst h; rfl

private theorem mFourierCoeff_ofReal_eq {f : UnitAddTorus (Fin 2) → ℝ}
    (hf : Integrable f volume) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x ↦ (f x : ℂ)) k =
      ((torusCosCoeff f k : ℝ) : ℂ) + ((torusSinCoeff f k : ℝ) : ℂ) * I := by
  have hint : Integrable (fun x : UnitAddTorus (Fin 2) ↦ mFourier (-k) x * (f x : ℂ)) volume := by
    have h1 := (Complex.ofRealCLM.integrable_comp hf).bdd_smul 1
      (mFourier (-k)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-k) x).le)
    exact h1.congr (Eventually.of_forall fun _ ↦ rfl)
  have hre : torusCosCoeff f k = (mFourierCoeff (fun x ↦ (f x : ℂ)) k).re := by
    rw [torusCosCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp_rw [smul_eq_mul]
    rw [show (∫ x, mFourier (-k) x * (f x : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-k) x * (f x : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have him : torusSinCoeff f k = (mFourierCoeff (fun x ↦ (f x : ℂ)) k).im := by
    rw [torusSinCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp_rw [smul_eq_mul]
    rw [show (∫ x, mFourier (-k) x * (f x : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-k) x * (f x : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  apply Complex.ext <;> simp [hre, him]

private theorem mFourierCoeff_ofReal_norm_sq {f : UnitAddTorus (Fin 2) → ℝ}
    (hf : Integrable f volume) (k : Fin 2 → ℤ) :
    ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ^ 2 =
      torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2 := by
  rw [mFourierCoeff_ofReal_eq hf k, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private theorem hasSum_mFourierCoeff_mul_of_memLp' {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (k : Fin 2 → ℤ) :
    HasSum (fun m : Fin 2 → ℤ ↦ mFourierCoeff f (k - m) * mFourierCoeff g m)
      (mFourierCoeff (fun x ↦ f x * g x) k) := by
  have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2)
  let e := lpCastVol hvol
  have hF_mem : MemLp (fun x ↦ conj (mFourier (-k) x * f x)) 2 volume :=
    hf.of_le_mul (Complex.continuous_conj.comp_aestronglyMeasurable
        ((mFourier (-k)).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by rw [Complex.norm_conj, norm_mul, norm_mFourier_apply])
  let F : Lp ℂ 2 volume := hF_mem.toLp _
  let G : Lp ℂ 2 volume := hg.toLp _
  have hG_coeff (m : Fin 2 → ℤ) : mFourierCoeff (e G) m = mFourierCoeff g m := by
    rw [mFourierCoeff_lpCastVol, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; change mFourier (-m) x • G x = _; rw [hx])
  have hF_coeff (m : Fin 2 → ℤ) : conj (mFourierCoeff (e F) m) = mFourierCoeff f (k - m) := by
    have h1 : mFourierCoeff F m = ∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae (hF_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; change mFourier (-m) x • F x = _; rw [smul_eq_mul, hx])
    rw [mFourierCoeff_lpCastVol, h1,
      show conj (∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x)) =
        Complex.conjLIE.toLinearIsometry
          (∫ x, mFourier (-m) x * conj (mFourier (-k) x * f x)) from rfl,
      ← Complex.conjLIE.toLinearIsometry.integral_comp_comm,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change conj (mFourier (-m) x * conj (mFourier (-k) x * f x)) = mFourier (-(k - m)) x • f x
    rw [map_mul, conj_conj, smul_eq_mul, ← mul_assoc, ← mFourier_neg, neg_neg, ← mFourier_add]
    congr 2; rw [neg_sub, sub_eq_add_neg, add_comm]
  have hinner := (hasSum_prod_mFourierCoeff (e F) (e G)).congr_fun fun m ↦ by
    rw [hF_coeff, hG_coeff]
  have hinner_eq :
      (∫ t, conj ((e F) t) * (e G) t ∂(Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)) =
        mFourierCoeff (fun x ↦ f x * g x) k := by
    rw [integral_conj_mul_lpCastVol hvol F G, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [hF_mem.coeFn_toLp, hg.coeFn_toLp] with x hxF hxG
    rw [hxF, hxG, conj_conj, smul_eq_mul]; ring
  exact hinner_eq ▸ hinner

private theorem hasSum_mFourierCoeff_sq_norm_of_memLp {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2 volume) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2)
      (∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2) := by
  have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2)
  let e := lpCastVol hvol
  let F : Lp ℂ 2 volume := hf.toLp f
  have hF_coeff (k : Fin 2 → ℤ) : mFourierCoeff (e F) k = mFourierCoeff f k := by
    rw [mFourierCoeff_lpCastVol, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; change mFourier (-k) x • F x = _; rw [hx])
  have hsum := (Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff (e F) (e F))).congr_fun fun k ↦ by
    rw [Complex.reCLM_apply, hF_coeff, Complex.conj_mul', ← ofReal_pow, ofReal_re]
  have hnorm_eq :
      Complex.reCLM
          (∫ t, conj ((e F) t) * (e F) t ∂(Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)) =
        ∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2 := by
    rw [integral_conj_mul_lpCastVol hvol F F, Complex.reCLM_apply,
      show (∫ t, conj (F t) * F t).re = Complex.reCLM (∫ t, conj (F t) * F t) from rfl,
      ← Complex.reCLM.integral_comp_comm]
    · refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Complex.reCLM_apply, Complex.conj_mul', ← ofReal_pow, ofReal_re]
    · exact (L2.integrable_inner F F).congr
        (Eventually.of_forall fun t ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
  exact hnorm_eq ▸ hsum

private theorem exists_memLp_complex_of_summable_sq (c : (Fin 2 → ℤ) → ℂ)
    (hsum : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2) :
    ∃ f : UnitAddTorus (Fin 2) → ℂ, MemLp f 2 volume ∧
      (∀ k, mFourierCoeff f k = c k) ∧
      (∫ x : UnitAddTorus (Fin 2), ‖f x‖ ^ 2) = ∑' k, ‖c k‖ ^ 2 := by
  have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2)
  let e := lpCastVol hvol
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let F : Lp ℂ 2 volume := e.symm (mFourierBasis.repr.symm ⟨c, hmem⟩)
  have hcoeff (k : Fin 2 → ℤ) : mFourierCoeff F k = c k := by
    have h := mFourierBasis_repr (e F) k
    rw [mFourierCoeff_lpCastVol] at h
    simp only [F, LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨F, Lp.memLp F, hcoeff, ?_⟩
  rw [← (hasSum_mFourierCoeff_sq_norm_of_memLp (Lp.memLp F)).tsum_eq]
  exact tsum_congr fun k ↦ by rw [hcoeff]

private theorem tsum_sq_mFourierCoeff_mul_ofReal_le {H : UnitAddTorus (Fin 2) → ℂ}
    (hH : MemLp H 2 volume) (gCont : C(UnitAddTorus (Fin 2), ℝ))
    {Mg : ℝ} (hMg : ∀ x, |gCont x| ≤ Mg) :
    Summable (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff (fun x ↦ H x * (gCont x : ℂ)) k‖ ^ 2) ∧
      (∑' k : Fin 2 → ℤ, ‖mFourierCoeff (fun x ↦ H x * (gCont x : ℂ)) k‖ ^ 2) ≤
        Mg ^ 2 * ∑' k : Fin 2 → ℤ, ‖mFourierCoeff H k‖ ^ 2 := by
  have hHg : MemLp (fun x ↦ H x * (gCont x : ℂ)) 2 volume :=
    hH.of_le_mul (hH.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp gCont.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _))
  have hs1 := hasSum_mFourierCoeff_sq_norm_of_memLp hHg
  have hs2 := hasSum_mFourierCoeff_sq_norm_of_memLp hH
  have hH_int : Integrable (fun x ↦ ‖H x‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat] using hH.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hs1.summable, ?_⟩
  rw [hs1.tsum_eq, hs2.tsum_eq, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hH_int.const_mul (Mg ^ 2)) (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hMg x) 2) (sq_nonneg _)

private theorem partial_freq_sq_le (L : ℝ) (k : Fin 2 → ℤ) (i : Fin 2) :
    (2 * Real.pi * (k i : ℝ) / L) ^ 2 ≤ 1 + periodicFreqSq L k := by
  rw [periodicFreqSq_def]
  exact le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun j : Fin 2 ↦ (2 * Real.pi * (k j : ℝ) / L) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

private theorem norm_sq_periodicSobolev1_eq {L : ℝ} [hL : Fact (0 < L)]
    (F : PeriodicSobolev 2 L 1) (fCont : C(UnitAddTorus (Fin 2), ℝ))
    (hf : (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont) :
    ‖F‖ ^ 2 =
      L ^ 2 * (∑' k : Fin 2 → ℤ, ‖mFourierCoeff (fun x ↦ (fCont x : ℂ)) k‖ ^ 2) +
      L ^ 2 * (∑' k : Fin 2 → ℤ,
        (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖mFourierCoeff (fun x ↦ (fCont x : ℂ)) k‖ ^ 2) +
      L ^ 2 * (∑' k : Fin 2 → ℤ,
        (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖mFourierCoeff (fun x ↦ (fCont x : ℂ)) k‖ ^ 2) := by
  have hL_pos : 0 < L := hL.out
  have hf_int : Integrable fCont volume :=
    fCont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let a : (Fin 2 → ℤ) → ℂ := fun k ↦ mFourierCoeff (fun x ↦ (fCont x : ℂ)) k
  have ha_sq (k : Fin 2 → ℤ) :
      ‖a k‖ ^ 2 = torusCosCoeff F.val k ^ 2 + torusSinCoeff F.val k ^ 2 := by
    rw [mFourierCoeff_ofReal_norm_sq hf_int k,
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hf) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hf) k]
  have hsum_all : Summable fun k : Fin 2 → ℤ ↦ (1 + periodicFreqSq L k) ^ 1 * ‖a k‖ ^ 2 := by
    refine ((PeriodicSobolev.hasSum_norm_sq F).summable.mul_left (L ^ 2)⁻¹).congr fun k ↦ ?_
    rw [ha_sq]
    field_simp [hL_pos.ne']
  have hs0 : Summable fun k : Fin 2 → ℤ ↦ ‖a k‖ ^ 2 :=
    hsum_all.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      rw [pow_one, periodicFreqSq_def, Fin.sum_univ_two]
      have h1 : (1 : ℝ) ≤ 1 + ((2 * Real.pi * (k 0 : ℝ) / L) ^ 2 +
          (2 * Real.pi * (k 1 : ℝ) / L) ^ 2) := by
        linarith [sq_nonneg (2 * Real.pi * (k 0 : ℝ) / L), sq_nonneg (2 * Real.pi * (k 1 : ℝ) / L)]
      simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖a k‖)
  have hs1 : Summable fun k : Fin 2 → ℤ ↦ (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 :=
    hsum_all.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (partial_freq_sq_le L k 0) (sq_nonneg _)
  have hs2 : Summable fun k : Fin 2 → ℤ ↦ (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 :=
    hsum_all.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (partial_freq_sq_le L k 1) (sq_nonneg _)
  rw [PeriodicSobolev.norm_sq_eq_tsum]
  have hsplit : (fun k : Fin 2 → ℤ ↦ (1 + periodicFreqSq L k) ^ 1 *
        (torusCosCoeff F.val k ^ 2 + torusSinCoeff F.val k ^ 2)) =
      fun k ↦ (‖a k‖ ^ 2 + (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
        (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 := by
    ext k; rw [← ha_sq, pow_one, periodicFreqSq_def, Fin.sum_univ_two]; ring
  rw [hsplit, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1]
  ring

/-- 2D $H^1_p(V) \cap L^\infty(V)$ bilinear product estimate: if `F, G ∈ PeriodicSobolev 2 L 1`
admit continuous representatives bounded by `Mf, Mg ≥ 0`, their pointwise product lies in
`PeriodicSobolev 2 L 1` with norm `≤ 2 * (Mg * ‖F‖ + Mf * ‖G‖)`. -/
theorem exists_mul_periodicSobolev1_of_linf {L : ℝ} [hL : Fact (0 < L)]
    (F G : PeriodicSobolev 2 L 1) (fCont gCont : C(UnitAddTorus (Fin 2), ℝ))
    (hf : (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont)
    (hg : (G.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] gCont)
    {Mf Mg : ℝ} (hMf_nn : 0 ≤ Mf) (hMg_nn : 0 ≤ Mg)
    (hMf : ∀ x, |fCont x| ≤ Mf) (hMg : ∀ x, |gCont x| ≤ Mg) :
    ∃ FG : PeriodicSobolev 2 L 1,
      (FG.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] ⇑(fCont * gCont) ∧
      ‖FG‖ ≤ 2 * (Mg * ‖F‖ + Mf * ‖G‖) := by
  have hL_pos : 0 < L := hL.out
  have hf_mem2 : MemLp (fun x ↦ (fCont x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp fCont.continuous).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hg_mem2 : MemLp (fun x ↦ (gCont x : ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp gCont.continuous).memLp_of_hasCompactSupport
      (.of_compactSpace _)
  have hfg_cont : Continuous ⇑(fCont * gCont) := (fCont * gCont).continuous
  have hfg_memBox : MemLp ⇑(fCont * gCont) 2 (periodicBoxMeasure 2 L) :=
    hfg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf_int : Integrable fCont volume :=
    fCont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_int : Integrable gCont volume :=
    gCont.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfg_int : Integrable ⇑(fCont * gCont) volume :=
    hfg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  let a : (Fin 2 → ℤ) → ℂ := fun k ↦ mFourierCoeff (fun x ↦ (fCont x : ℂ)) k
  let b : (Fin 2 → ℤ) → ℂ := fun k ↦ mFourierCoeff (fun x ↦ (gCont x : ℂ)) k
  let c : (Fin 2 → ℤ) → ℂ := fun k ↦ mFourierCoeff (fun x ↦ ((fCont * gCont) x : ℂ)) k
  have ha_sq (k : Fin 2 → ℤ) :
      ‖a k‖ ^ 2 = torusCosCoeff F.val k ^ 2 + torusSinCoeff F.val k ^ 2 := by
    rw [mFourierCoeff_ofReal_norm_sq hf_int k,
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hf) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hf) k]
  have hb_sq (k : Fin 2 → ℤ) :
      ‖b k‖ ^ 2 = torusCosCoeff G.val k ^ 2 + torusSinCoeff G.val k ^ 2 := by
    rw [mFourierCoeff_ofReal_norm_sq hg_int k,
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hg) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hg) k]
  have hc_sq (k : Fin 2 → ℤ) :
      ‖c k‖ ^ 2 = torusCosCoeff (hfg_memBox.toLp _).val k ^ 2 +
        torusSinCoeff (hfg_memBox.toLp _).val k ^ 2 := by
    rw [mFourierCoeff_ofReal_norm_sq hfg_int k,
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hfg_memBox.coeFn_toLp) k,
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL_pos).1 hfg_memBox.coeFn_toLp) k]
  obtain ⟨hc0_sum, hc0_le⟩ := tsum_sq_mFourierCoeff_mul_ofReal_le hf_mem2 gCont hMg
  have hc0_fun : (fun k : Fin 2 → ℤ ↦ ‖c k‖ ^ 2) =
      fun k ↦ ‖mFourierCoeff (fun x ↦ (fCont x : ℂ) * (gCont x : ℂ)) k‖ ^ 2 := by
    ext k; simp [c]
  rw [← hc0_fun] at hc0_sum hc0_le
  have hpart (i : Fin 2) :
      Summable (fun k : Fin 2 → ℤ ↦ (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖c k‖ ^ 2) ∧
      (∑' k : Fin 2 → ℤ, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖c k‖ ^ 2) ≤
        2 * Mg ^ 2 * (∑' k : Fin 2 → ℤ, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
        2 * Mf ^ 2 * (∑' k : Fin 2 → ℤ, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖b k‖ ^ 2) := by
    let α : (Fin 2 → ℤ) → ℂ := fun k ↦ ((2 * Real.pi * (k i : ℝ) / L : ℝ) : ℂ) * a k
    let β : (Fin 2 → ℤ) → ℂ := fun k ↦ ((2 * Real.pi * (k i : ℝ) / L : ℝ) : ℂ) * b k
    have hα_sq (k : Fin 2 → ℤ) : ‖α k‖ ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 := by
      simp only [α, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hβ_sq (k : Fin 2 → ℤ) : ‖β k‖ ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖b k‖ ^ 2 := by
      simp only [β, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hα_sum : Summable fun k : Fin 2 → ℤ ↦ ‖α k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (((PeriodicSobolev.hasSum_norm_sq F).summable).mul_left (L ^ 2)⁻¹)
      rw [hα_sq, ← ha_sq]
      calc (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖a k‖ ^ 2
          ≤ (1 + periodicFreqSq L k) ^ 1 * ‖a k‖ ^ 2 := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_right (partial_freq_sq_le L k i) (sq_nonneg _)
        _ = (L ^ 2)⁻¹ * (L ^ 2 * (1 + periodicFreqSq L k) ^ 1 * ‖a k‖ ^ 2) := by
            field_simp [hL_pos.ne']
    have hβ_sum : Summable fun k : Fin 2 → ℤ ↦ ‖β k‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (((PeriodicSobolev.hasSum_norm_sq G).summable).mul_left (L ^ 2)⁻¹)
      rw [hβ_sq, ← hb_sq]
      calc (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖b k‖ ^ 2
          ≤ (1 + periodicFreqSq L k) ^ 1 * ‖b k‖ ^ 2 := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_right (partial_freq_sq_le L k i) (sq_nonneg _)
        _ = (L ^ 2)⁻¹ * (L ^ 2 * (1 + periodicFreqSq L k) ^ 1 * ‖b k‖ ^ 2) := by
            field_simp [hL_pos.ne']
    obtain ⟨DF, hDF_mem, hDF_c, _⟩ := exists_memLp_complex_of_summable_sq α hα_sum
    obtain ⟨DG, hDG_mem, hDG_c, _⟩ := exists_memLp_complex_of_summable_sq β hβ_sum
    obtain ⟨h1_sum, h1_le⟩ := tsum_sq_mFourierCoeff_mul_ofReal_le hDF_mem gCont hMg
    obtain ⟨h2_sum, h2_le⟩ := tsum_sq_mFourierCoeff_mul_ofReal_le hDG_mem fCont hMf
    have hDF_eq : (∑' k, ‖mFourierCoeff DF k‖ ^ 2) =
        ∑' k, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [hDF_c, hα_sq]
    have hDG_eq : (∑' k, ‖mFourierCoeff DG k‖ ^ 2) =
        ∑' k, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖b k‖ ^ 2 :=
      tsum_congr fun k ↦ by rw [hDG_c, hβ_sq]
    rw [hDF_eq] at h1_le
    rw [hDG_eq] at h2_le
    have hident (k : Fin 2 → ℤ) :
        ((2 * Real.pi * (k i : ℝ) / L : ℝ) : ℂ) * c k =
          mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k +
            mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k := by
      have hs_c : HasSum (fun m : Fin 2 → ℤ ↦ a (k - m) * b m) (c k) := by
        simpa [a, b, c] using hasSum_mFourierCoeff_mul_of_memLp' hf_mem2 hg_mem2 k
      have hs_1 : HasSum (fun m : Fin 2 → ℤ ↦ α (k - m) * b m)
          (mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k) := by
        simpa [α, b, hDF_c] using hasSum_mFourierCoeff_mul_of_memLp' hDF_mem hg_mem2 k
      have hs_2 : HasSum (fun m : Fin 2 → ℤ ↦ β (k - m) * a m)
          (mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k) := by
        simpa [β, a, hDG_c] using hasSum_mFourierCoeff_mul_of_memLp' hDG_mem hf_mem2 k
      have hs_2' : HasSum (fun m : Fin 2 → ℤ ↦ a (k - m) * β m)
          (mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k) :=
        ((Equiv.subLeft k).hasSum_iff.2 hs_2).congr_fun fun m ↦ by
          simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
      refine (hs_c.mul_left _).unique ((hs_1.add hs_2').congr_fun fun m ↦ ?_)
      simp only [α, β, Pi.sub_apply, Int.cast_sub, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_mul]
      ring
    have hpt (k : Fin 2 → ℤ) :
        (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖c k‖ ^ 2 ≤
          2 * ‖mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k‖ ^ 2 +
            2 * ‖mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k‖ ^ 2 := by
      have hlhs : (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖c k‖ ^ 2 =
          ‖((2 * Real.pi * (k i : ℝ) / L : ℝ) : ℂ) * c k‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hlhs, hident k]
      set u := mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k
      set v := mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k
      calc ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
        _ ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by linarith [sq_nonneg (‖u‖ - ‖v‖)]
    have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt
      ((h1_sum.mul_left 2).add (h2_sum.mul_left 2))
    refine ⟨hsum_lhs, ?_⟩
    calc ∑' k, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖c k‖ ^ 2
        ≤ ∑' k, (2 * ‖mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k‖ ^ 2 +
            2 * ‖mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum_lhs ((h1_sum.mul_left 2).add (h2_sum.mul_left 2))
      _ = 2 * (∑' k, ‖mFourierCoeff (fun x ↦ DF x * (gCont x : ℂ)) k‖ ^ 2) +
            2 * (∑' k, ‖mFourierCoeff (fun x ↦ DG x * (fCont x : ℂ)) k‖ ^ 2) := by
          rw [(h1_sum.mul_left 2).tsum_add (h2_sum.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * (Mg ^ 2 * ∑' k, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
            2 * (Mf ^ 2 * ∑' k, (2 * Real.pi * (k i : ℝ) / L) ^ 2 * ‖b k‖ ^ 2) := by linarith
      _ = _ := by ring
  obtain ⟨hp0_sum, hp0_le⟩ := hpart 0
  obtain ⟨hp1_sum, hp1_le⟩ := hpart 1
  have hsob_sum : Summable fun k : Fin 2 → ℤ ↦
      (1 + periodicFreqSq L k) ^ 1 *
        (torusCosCoeff (hfg_memBox.toLp _).val k ^ 2 +
          torusSinCoeff (hfg_memBox.toLp _).val k ^ 2) := by
    refine ((hc0_sum.add hp0_sum).add hp1_sum).congr fun k ↦ ?_
    rw [← hc_sq k, pow_one, periodicFreqSq_def, Fin.sum_univ_two]
    ring
  let FG : PeriodicSobolev 2 L 1 := ⟨hfg_memBox.toLp _, (memPeriodicSobolev_iff L 1 _).2 hsob_sum⟩
  refine ⟨FG, hfg_memBox.coeFn_toLp, ?_⟩
  have hF_sq : ‖F‖ ^ 2 = L ^ 2 * (∑' k, ‖a k‖ ^ 2) +
      L ^ 2 * (∑' k, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
      L ^ 2 * (∑' k, (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) :=
    norm_sq_periodicSobolev1_eq F fCont hf
  have hG_sq : ‖G‖ ^ 2 = L ^ 2 * (∑' k, ‖b k‖ ^ 2) +
      L ^ 2 * (∑' k, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖b k‖ ^ 2) +
      L ^ 2 * (∑' k, (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖b k‖ ^ 2) :=
    norm_sq_periodicSobolev1_eq G gCont hg
  have h0 := mul_le_mul_of_nonneg_left hc0_le (sq_nonneg L)
  have h1 := mul_le_mul_of_nonneg_left hp0_le (sq_nonneg L)
  have h2 := mul_le_mul_of_nonneg_left hp1_le (sq_nonneg L)
  have ha0_nn : 0 ≤ L ^ 2 * ∑' k : Fin 2 → ℤ, ‖a k‖ ^ 2 := by positivity
  have hb0_nn : 0 ≤ L ^ 2 * ∑' k : Fin 2 → ℤ, ‖b k‖ ^ 2 := by positivity
  have hFG_sq : ‖FG‖ ^ 2 ≤ (2 * (Mg * ‖F‖ + Mf * ‖G‖)) ^ 2 := by
    calc ‖FG‖ ^ 2
        = L ^ 2 * (∑' k, ‖c k‖ ^ 2) +
            L ^ 2 * (∑' k, (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 * ‖c k‖ ^ 2) +
            L ^ 2 * (∑' k, (2 * Real.pi * (k 1 : ℝ) / L) ^ 2 * ‖c k‖ ^ 2) :=
          norm_sq_periodicSobolev1_eq FG (fCont * gCont) hfg_memBox.coeFn_toLp
      _ ≤ 2 * (Mg ^ 2 * ‖F‖ ^ 2 + Mf ^ 2 * ‖G‖ ^ 2) := by
          rw [hF_sq, hG_sq]
          linarith [mul_nonneg (sq_nonneg Mg) ha0_nn, mul_nonneg (sq_nonneg Mf) hb0_nn]
      _ ≤ (2 * (Mg * ‖F‖ + Mf * ‖G‖)) ^ 2 := by
          have h1 : Mg ^ 2 * ‖F‖ ^ 2 = (Mg * ‖F‖) ^ 2 := by ring
          have h2 : Mf ^ 2 * ‖G‖ ^ 2 = (Mf * ‖G‖) ^ 2 := by ring
          rw [h1, h2]
          nlinarith [sq_nonneg (Mg * ‖F‖ - Mf * ‖G‖),
            mul_nonneg (mul_nonneg hMg_nn (norm_nonneg F)) (mul_nonneg hMf_nn (norm_nonneg G))]
  exact (abs_le_of_sq_le_sq' hFG_sq (by positivity)).2

private theorem exists_pow_periodicSobolev1_of_linf {L : ℝ} [Fact (0 < L)]
    (F : PeriodicSobolev 2 L 1) (fCont : C(UnitAddTorus (Fin 2), ℝ))
    (hf : (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont)
    {B : ℝ} (hB1 : 1 ≤ B) (hMf : ∀ x, |fCont x| ≤ B) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Fm : PeriodicSobolev 2 L 1,
      (Fm.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] (fun x ↦ fCont x ^ m) ∧
      ‖Fm‖ ≤ (4 * B) ^ (m - 1) * ‖F‖ := by
  have hB0 : 0 ≤ B := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨F, hf.trans (.of_forall fun x ↦ by simp), by simp⟩
  | succ m hm ih =>
    obtain ⟨Fm, hFm_ae, hFm_norm⟩ := ih
    have hFm_sup : ∀ x, |(fCont ^ m) x| ≤ B ^ m := fun x ↦ by
      simp only [ContinuousMap.pow_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) m
    obtain ⟨Fmp1, hFmp1_ae, hFmp1_norm⟩ := exists_mul_periodicSobolev1_of_linf Fm F
      (fCont ^ m) fCont hFm_ae hf (pow_nonneg hB0 m) hB0 hFm_sup hMf
    refine ⟨Fmp1, hFmp1_ae.trans (.of_forall fun x ↦ by simp [pow_succ]), ?_⟩
    have hBm_le : B ^ m ≤ B * (4 * B) ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm1, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 (by linarith) _) hB0
    have h4B_pow : (4 * B) ^ m = 4 * B * (4 * B) ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm1, pow_succ']
    simp only [Nat.add_sub_cancel]
    calc ‖Fmp1‖
        ≤ 2 * (B * ‖Fm‖ + B ^ m * ‖F‖) := hFmp1_norm
      _ ≤ 2 * (B * ((4 * B) ^ (m - 1) * ‖F‖) + B * (4 * B) ^ (m - 1) * ‖F‖) := by
            gcongr
      _ = (4 * B) ^ m * ‖F‖ := by rw [h4B_pow]; ring

private theorem abs_pow_sub_pow_le {a b B Mfg : ℝ} (hB0 : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hMfg0 : 0 ≤ Mfg) (hab : |a - b| ≤ Mfg) (m : ℕ) (hm : 1 ≤ m) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * B ^ (m - 1) * Mfg := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hab
  | succ m hm ih =>
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a + b ^ m * (a - b) := by ring
    have h1 : |(a ^ m - b ^ m) * a| ≤ ((m : ℝ) * B ^ (m - 1) * Mfg) * B := by
      rw [abs_mul]
      exact mul_le_mul ih ha (abs_nonneg _) (by positivity)
    have h2 : |b ^ m * (a - b)| ≤ B ^ m * Mfg := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb m) hab (abs_nonneg _) (pow_nonneg hB0 m)
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hBm : B ^ m = B ^ (m - 1) * B := by conv_lhs => rw [hm1, pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc |a ^ (m + 1) - b ^ (m + 1)|
        ≤ |(a ^ m - b ^ m) * a| + |b ^ m * (a - b)| := by rw [hsplit]; exact abs_add_le _ _
      _ ≤ ((m : ℝ) * B ^ (m - 1) * Mfg) * B + B ^ m * Mfg := add_le_add h1 h2
      _ = ((m : ℝ) + 1) * B ^ m * Mfg := by rw [hBm]; ring

private theorem exists_pow_sub_pow_periodicSobolev1_of_linf {L : ℝ} [Fact (0 < L)]
    (F G : PeriodicSobolev 2 L 1) (fCont gCont : C(UnitAddTorus (Fin 2), ℝ))
    (hf : (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont)
    (hg : (G.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] gCont)
    {B : ℝ} (hB1 : 1 ≤ B) (hMf : ∀ x, |fCont x| ≤ B) (hMg : ∀ x, |gCont x| ≤ B)
    {Mfg : ℝ} (hMfg0 : 0 ≤ Mfg) (hMfg : ∀ x, |fCont x - gCont x| ≤ Mfg)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ Dm : PeriodicSobolev 2 L 1,
      (Dm.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
        (fun x ↦ fCont x ^ m - gCont x ^ m) ∧
      ‖Dm‖ ≤ (m : ℝ) * (4 * B) ^ (m - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg) := by
  have hB0 : 0 ≤ B := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨F - G, ?_, ?_⟩
    · filter_upwards [hf, hg, Lp.coeFn_sub F.val G.val] with x hxF hxG hsub
      rw [PeriodicSobolev.val_sub, hsub, Pi.sub_apply, hxF, hxG]; simp
    · simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      linarith [mul_nonneg (add_nonneg (norm_nonneg F) (norm_nonneg G)) hMfg0]
  | succ m hm ih =>
    obtain ⟨Dm, hDm_ae, hDm_norm⟩ := ih
    obtain ⟨Gm, hGm_ae, hGm_norm⟩ :=
      exists_pow_periodicSobolev1_of_linf G gCont hg hB1 hMg m hm
    have hDm_sup : ∀ x, |(fCont ^ m - gCont ^ m) x| ≤ (m : ℝ) * B ^ (m - 1) * Mfg := fun x ↦ by
      simp only [ContinuousMap.sub_apply, ContinuousMap.pow_apply]
      exact abs_pow_sub_pow_le hB0 (hMf x) (hMg x) hMfg0 (hMfg x) m hm
    obtain ⟨P1, hP1_ae, hP1_norm⟩ := exists_mul_periodicSobolev1_of_linf Dm F
      (fCont ^ m - gCont ^ m) fCont hDm_ae hf (by positivity) hB0 hDm_sup hMf
    have hFG_ae : ((F - G).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
        ⇑(fCont - gCont) := by
      filter_upwards [hf, hg, Lp.coeFn_sub F.val G.val] with x hxF hxG hsub
      rw [PeriodicSobolev.val_sub, hsub, Pi.sub_apply, hxF, hxG]; simp
    have hGm_sup : ∀ x, |(gCont ^ m) x| ≤ B ^ m := fun x ↦ by
      simp only [ContinuousMap.pow_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMg x) m
    obtain ⟨P2, hP2_ae, hP2_norm⟩ := exists_mul_periodicSobolev1_of_linf Gm (F - G)
      (gCont ^ m) (fCont - gCont) hGm_ae hFG_ae (pow_nonneg hB0 m) hMfg0 hGm_sup hMfg
    refine ⟨P1 + P2, ?_, ?_⟩
    · filter_upwards [hP1_ae, hP2_ae, Lp.coeFn_add P1.val P2.val] with x hx1 hx2 hadd
      simp only [PeriodicSobolev.val_add, hadd, Pi.add_apply, hx1, hx2,
        ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.pow_apply]
      ring
    · have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      have h4B_pow : (4 * B) ^ m = 4 * B * (4 * B) ^ (m - 1) := by
        conv_lhs => rw [hm1, pow_succ']
      have hBm_le : B ^ m ≤ B * (4 * B) ^ (m - 1) := by
        conv_lhs => rw [hm1, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 (by linarith) _) hB0
      have hBm1_le : B ^ (m - 1) ≤ (4 * B) ^ (m - 1) :=
        pow_le_pow_left₀ hB0 (by linarith) _
      have h4B_nn : 0 ≤ (4 * B) ^ (m - 1) := pow_nonneg (by linarith) _
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hF_nn : 0 ≤ ‖F‖ := norm_nonneg F
      have hG_nn : 0 ≤ ‖G‖ := norm_nonneg G
      have hFG_nn : 0 ≤ ‖F - G‖ := norm_nonneg (F - G)
      have ht1 : 2 * B * ((m : ℝ) * (4 * B) ^ (m - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg)) +
          2 * ((m : ℝ) * B ^ (m - 1) * Mfg) * ‖F‖ ≤
            2 * B * (m : ℝ) * (4 * B) ^ (m - 1) * ‖F - G‖ +
            (2 * B * (m : ℝ) * (4 * B) ^ (m - 1) + 2 * (m : ℝ) * (4 * B) ^ (m - 1)) *
              (‖F‖ + ‖G‖) * Mfg := by
        have hstep1 : 2 * ((m : ℝ) * B ^ (m - 1) * Mfg) * ‖F‖ ≤
            2 * (m : ℝ) * (4 * B) ^ (m - 1) * (‖F‖ + ‖G‖) * Mfg := by
          have : B ^ (m - 1) * ‖F‖ ≤ (4 * B) ^ (m - 1) * (‖F‖ + ‖G‖) :=
            mul_le_mul hBm1_le (by linarith) hF_nn h4B_nn
          nlinarith [mul_nonneg hm_nn hMfg0]
        linarith
      have ht2 : 2 * (Mfg * ((4 * B) ^ (m - 1) * ‖G‖) + B ^ m * ‖F - G‖) ≤
          2 * B * (4 * B) ^ (m - 1) * ‖F - G‖ +
            2 * (4 * B) ^ (m - 1) * (‖F‖ + ‖G‖) * Mfg := by
        have hg1 : Mfg * ((4 * B) ^ (m - 1) * ‖G‖) ≤ (4 * B) ^ (m - 1) * (‖F‖ + ‖G‖) * Mfg := by
          nlinarith [mul_nonneg h4B_nn hMfg0]
        have hg2 : B ^ m * ‖F - G‖ ≤ B * (4 * B) ^ (m - 1) * ‖F - G‖ :=
          mul_le_mul_of_nonneg_right hBm_le hFG_nn
        linarith
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      calc ‖P1 + P2‖
          ≤ ‖P1‖ + ‖P2‖ := norm_add_le P1 P2
        _ ≤ 2 * (B * ‖Dm‖ + ((m : ℝ) * B ^ (m - 1) * Mfg) * ‖F‖) +
              2 * (Mfg * ‖Gm‖ + B ^ m * ‖F - G‖) := add_le_add hP1_norm hP2_norm
        _ ≤ 2 * (B * ((m : ℝ) * (4 * B) ^ (m - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg)) +
              ((m : ℝ) * B ^ (m - 1) * Mfg) * ‖F‖) +
              2 * (Mfg * ((4 * B) ^ (m - 1) * ‖G‖) + B ^ m * ‖F - G‖) := by gcongr
        _ ≤ (2 * B * (m : ℝ) * (4 * B) ^ (m - 1) + 2 * B * (4 * B) ^ (m - 1)) * ‖F - G‖ +
              (2 * B * (m : ℝ) * (4 * B) ^ (m - 1) + 2 * (m : ℝ) * (4 * B) ^ (m - 1) +
                2 * (4 * B) ^ (m - 1)) * (‖F‖ + ‖G‖) * Mfg := by linarith
        _ ≤ ((m : ℝ) + 1) * (4 * B) ^ m * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg) := by
              rw [h4B_pow]
              have hc1 : 2 * B * (m : ℝ) * (4 * B) ^ (m - 1) + 2 * B * (4 * B) ^ (m - 1) ≤
                  ((m : ℝ) + 1) * (4 * B * (4 * B) ^ (m - 1)) := by
                nlinarith [mul_nonneg hm_nn h4B_nn, mul_nonneg hB0 h4B_nn]
              have hc2 : 2 * B * (m : ℝ) * (4 * B) ^ (m - 1) +
                  2 * (m : ℝ) * (4 * B) ^ (m - 1) + 2 * (4 * B) ^ (m - 1) ≤
                  ((m : ℝ) + 1) * (4 * B * (4 * B) ^ (m - 1)) := by
                nlinarith [mul_nonneg hm_nn h4B_nn]
              nlinarith [mul_nonneg (add_nonneg hF_nn hG_nn) hMfg0]

private lemma integrable_sub_left_periodicBoxMeasure {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (x : UnitAddTorus (Fin 2)) :
    Integrable (fun y : UnitAddTorus (Fin 2) ↦ C (x - y)) (periodicBoxMeasure 2 L) := by
  have hC_vol : Integrable C (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))) := by
    have hne : ENNReal.ofReal (L ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.2 (pow_pos hL 2)
    rwa [periodicBoxMeasure_def, integrable_smul_measure hne ENNReal.ofReal_ne_top] at hInt
  rw [periodicBoxMeasure_def]
  exact (((MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))).measurePreserving_sub_left
    x).integrable_comp_of_integrable hC_vol).smul_measure ENNReal.ofReal_ne_top

private theorem exists_periodicBoxConv_periodicSobolev1 {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hInt : Integrable C (periodicBoxMeasure 2 L))
    (H : PeriodicSobolev 2 L 1) (hCont : C(UnitAddTorus (Fin 2), ℝ))
    (hH : (H.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] hCont)
    {Mh : ℝ} (hMh : ∀ x, |hCont x| ≤ Mh) :
    ∃ CH : PeriodicSobolev 2 L 1,
      (CH.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
        periodicBoxConv L C hCont ∧
      ‖CH‖ ≤ (3 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)) * ‖H‖ ∧
      ∀ x, |periodicBoxConv L C hCont x| ≤
        (∫ z, |C z| ∂(periodicBoxMeasure 2 L)) * Mh := by
  let IC : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  have hIC0 : 0 ≤ IC := integral_nonneg fun _ ↦ abs_nonneg _
  let CH : PeriodicSobolev 2 L 1 := linearPeridynamicCLM C hInt 1 H + micromodulusMass L C • H
  have hmass_shift (x : UnitAddTorus (Fin 2)) :
      micromodulusMass L C = ∫ y, C (x - y) ∂(periodicBoxMeasure 2 L) := by
    rw [micromodulusMass_def, integral_periodicBoxMeasure_real hL.out.le,
      integral_periodicBoxMeasure_real hL.out.le]
    congr 1
    exact (integral_sub_left_eq_self (μ := MeasureTheory.volume) C x).symm
  have hpt_eq (x : UnitAddTorus (Fin 2)) :
      periodicPeridynamicOp L C 1 hCont x + micromodulusMass L C * hCont x =
        periodicBoxConv L C hCont x := by
    have hshift := integrable_sub_left_periodicBoxMeasure hL.out hInt x
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hCont.continuous.continuousOn
    have hint1 : Integrable (fun y ↦ C (x - y) * (hCont y - hCont x) ^ 1)
        (periodicBoxMeasure 2 L) := by
      refine (hshift.bdd_mul (c := 2 * M0)
        ((hCont.continuous.sub continuous_const).pow 1).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [Real.norm_eq_abs, pow_one]
      have h1 : |hCont y| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 y (Set.mem_univ _)
      have h2 : |hCont x| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x (Set.mem_univ _)
      exact (abs_sub _ _).trans (by linarith)
    rw [periodicPeridynamicOp_apply, hmass_shift x, periodicBoxConv_apply,
      ← integral_mul_const]
    have hpe : (∫ y, C (y - x) * (hCont y - hCont x) ^ 1 ∂(periodicBoxMeasure 2 L)) =
        ∫ y, C (x - y) * (hCont y - hCont x) ^ 1 ∂(periodicBoxMeasure 2 L) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hCe : C (y - x) = C (x - y) := by simpa only [neg_sub] using hC_even (x - y)
      rw [hCe]
    rw [hpe, ← integral_add hint1 (hshift.mul_const (hCont x))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [pow_one]; ring
  have hpop := periodicPeridynamicL2_ae_eq_of_continuous hL.out hC_even hInt le_rfl hH
  have hae : (CH.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
      periodicBoxConv L C hCont := by
    have hval : (CH.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
        fun x ↦ (linearPeridynamicCLM C hInt 1 H).val x + micromodulusMass L C * hCont x := by
      filter_upwards [hH,
        Lp.coeFn_add (linearPeridynamicCLM C hInt 1 H).val (micromodulusMass L C • H).val,
        Lp.coeFn_smul (micromodulusMass L C) H.val] with x hx hadd hsmul
      dsimp only [CH]
      rw [PeriodicSobolev.val_add, hadd, Pi.add_apply, PeriodicSobolev.val_smul, hsmul,
        Pi.smul_apply, smul_eq_mul, hx]
    refine hval.trans ?_
    filter_upwards [hpop] with x hx
    rw [← periodicPeridynamicL2_one_eq hInt H, hx, hpt_eq]
  have hγ : |micromodulusMass L C| ≤ IC := by
    rw [micromodulusMass_def]; exact abs_integral_le_integral_abs
  have hnorm : ‖CH‖ ≤ 3 * IC * ‖H‖ := by
    calc ‖CH‖
        ≤ ‖linearPeridynamicCLM C hInt 1 H‖ + ‖micromodulusMass L C • H‖ := norm_add_le _ _
      _ ≤ 2 * IC * ‖H‖ + |micromodulusMass L C| * ‖H‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (norm_linearPeridynamicCLM_le hInt 1 H) le_rfl
      _ ≤ 2 * IC * ‖H‖ + IC * ‖H‖ := by gcongr
      _ = 3 * IC * ‖H‖ := by ring
  refine ⟨CH, hae, hnorm, fun x ↦ ?_⟩
  rw [periodicBoxConv_apply]
  have hshift := integrable_sub_left_periodicBoxMeasure hL.out hInt x
  calc |∫ y, C (x - y) * hCont y ∂(periodicBoxMeasure 2 L)|
      ≤ ∫ y, |C (x - y) * hCont y| ∂(periodicBoxMeasure 2 L) := abs_integral_le_integral_abs
    _ ≤ ∫ y, |C (x - y)| * Mh ∂(periodicBoxMeasure 2 L) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hshift.norm.mul_const Mh) (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hMh y) (abs_nonneg _)
    _ = (∫ y, |C (x - y)| ∂(periodicBoxMeasure 2 L)) * Mh := integral_mul_const _ _
    _ = IC * Mh := by
          congr 1; dsimp only [IC]
          rw [integral_periodicBoxMeasure_real hL.out.le,
            integral_periodicBoxMeasure_real hL.out.le]
          congr 1
          exact integral_sub_left_eq_self (μ := MeasureTheory.volume)
            (fun z : UnitAddTorus (Fin 2) ↦ |C z|) x

private theorem continuous_periodicBoxConv {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hInt : Integrable C (periodicBoxMeasure 2 L))
    {g : UnitAddTorus (Fin 2) → ℝ} (hg : Continuous g) :
    Continuous (periodicBoxConv L C g) := by
  have h1 : periodicBoxConv L C g =
      fun x ↦ periodicPeridynamicOp L C 1 g x + micromodulusMass L C * g x := by
    ext x
    have hmass_shift : micromodulusMass L C = ∫ y, C (x - y) ∂(periodicBoxMeasure 2 L) := by
      rw [micromodulusMass_def, integral_periodicBoxMeasure_real hL.le,
        integral_periodicBoxMeasure_real hL.le]
      congr 1
      exact (integral_sub_left_eq_self (μ := MeasureTheory.volume) C x).symm
    rw [periodicBoxConv_apply, periodicPeridynamicOp_apply, hmass_shift, ← integral_mul_const]
    have hshift := integrable_sub_left_periodicBoxMeasure hL hInt x
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    have hint1 : Integrable (fun y ↦ C (x - y) * (g y - g x) ^ 1) (periodicBoxMeasure 2 L) := by
      refine (hshift.bdd_mul (c := 2 * M0) ((hg.sub continuous_const).pow 1).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [Real.norm_eq_abs, pow_one]
      have h1 := hM0 y (Set.mem_univ _); rw [Real.norm_eq_abs] at h1
      have h2 := hM0 x (Set.mem_univ _); rw [Real.norm_eq_abs] at h2
      exact (abs_sub _ _).trans (by linarith)
    have hpe : (∫ y, C (y - x) * (g y - g x) ^ 1 ∂(periodicBoxMeasure 2 L)) =
        ∫ y, C (x - y) * (g y - g x) ^ 1 ∂(periodicBoxMeasure 2 L) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hCe : C (y - x) = C (x - y) := by simpa only [neg_sub] using hC_even (x - y)
      rw [hCe]
    rw [hpe, ← integral_add hint1 (hshift.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [pow_one]; ring
  rw [h1]
  exact (continuous_periodicPeridynamicOp hL hInt 1 hg).add (continuous_const.mul hg)

private theorem periodicBoxConv_sub_of_continuous {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    {g₁ g₂ : UnitAddTorus (Fin 2) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (x : UnitAddTorus (Fin 2)) :
    periodicBoxConv L C (fun y ↦ g₁ y - g₂ y) x =
      periodicBoxConv L C g₁ x - periodicBoxConv L C g₂ x := by
  have hshift := integrable_sub_left_periodicBoxMeasure hL hInt x
  have hbdd : ∀ {g : UnitAddTorus (Fin 2) → ℝ}, Continuous g →
      Integrable (fun y ↦ C (x - y) * g y) (periodicBoxMeasure 2 L) := by
    intro g hg
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    refine (hshift.bdd_mul (c := M0) hg.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have h1 := hM0 y (Set.mem_univ _); rw [Real.norm_eq_abs] at h1 ⊢; exact h1
  simp only [periodicBoxConv_apply, mul_sub]
  exact integral_sub (hbdd hg₁) (hbdd hg₂)

/-- Local $H^1_p(V) \cap L^\infty(V)$ Lipschitz bound for the nonlinear periodic peridynamic
operator `periodicPeridynamicOp L C r` (`Odd r`, even integrable `C`). -/
theorem exists_periodicPeridynamicOp_diff_periodicSobolev1 {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hInt : Integrable C (periodicBoxMeasure 2 L))
    {r : ℕ} (hr : Odd r) {B S : ℝ} (hB1 : 1 ≤ B) (hS0 : 0 ≤ S) :
    ∃ K₁ > 0, ∃ K₂ > 0,
      ∀ (F G : PeriodicSobolev 2 L 1) (fCont gCont : C(UnitAddTorus (Fin 2), ℝ)),
        ‖F‖ + ‖G‖ ≤ S →
        (F.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont →
        (G.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] gCont →
        (∀ x, |fCont x| ≤ B) → (∀ x, |gCont x| ≤ B) →
        ∀ {Mfg : ℝ}, 0 ≤ Mfg → (∀ x, |fCont x - gCont x| ≤ Mfg) →
        ∃ Φ : PeriodicSobolev 2 L 1,
          (Φ.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
            (fun x ↦ periodicPeridynamicOp L C r fCont x -
              periodicPeridynamicOp L C r gCont x) ∧
          ‖Φ‖ ≤ K₁ * ‖F - G‖ + K₂ * Mfg := by
  have hr1 : 1 ≤ r := hr.pos
  let IC : ℝ := ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
  have hIC0 : 0 ≤ IC := integral_nonneg fun _ ↦ abs_nonneg _
  have hB0 : 0 ≤ B := by linarith
  have h4B_ge1 : (1 : ℝ) ≤ 4 * B := by linarith
  let W : ℝ := (4 * B) ^ (2 * r)
  have hW_ge1 : 1 ≤ W := one_le_pow₀ h4B_ge1
  let C_base : ℝ := 4 * (IC + 1) * (r : ℝ) * W * (S + 1)
  let K₁ : ℝ := 1 + C_base + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
    (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1)
  let K₂ : ℝ := 1 + C_base * (S + 1) + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
    (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) * (S + 1)
  refine ⟨K₁, by positivity, K₂, by positivity, ?_⟩
  intro F G fCont gCont hFG_S hf hg hMf hMg Mfg hMfg0 hMfg
  obtain ⟨Dr, hDr_ae, hDr_norm⟩ := exists_pow_sub_pow_periodicSobolev1_of_linf
    F G fCont gCont hf hg hB1 hMf hMg hMfg0 hMfg r hr1
  let fPowR : C(UnitAddTorus (Fin 2), ℝ) := fCont ^ r - gCont ^ r
  have hfPowR_sup : ∀ x, |fPowR x| ≤ (r : ℝ) * B ^ (r - 1) * Mfg := fun x ↦ by
    simp only [fPowR, ContinuousMap.sub_apply, ContinuousMap.pow_apply]
    exact abs_pow_sub_pow_le hB0 (hMf x) (hMg x) hMfg0 (hMfg x) r hr1
  obtain ⟨CDr, hCDr_ae, hCDr_norm, _⟩ := exists_periodicBoxConv_periodicSobolev1
    hC_even hInt Dr fPowR hDr_ae hfPowR_sup
  have h4Br_le : (4 * B) ^ (r - 1) ≤ W := pow_le_pow_right₀ h4B_ge1 (by omega)
  have hDr_est : ‖Dr‖ ≤ (r : ℝ) * W * ‖F - G‖ + (r : ℝ) * W * S * Mfg := by
    have h1 : (r : ℝ) * (4 * B) ^ (r - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg) ≤
        (r : ℝ) * W * (‖F - G‖ + S * Mfg) := by gcongr
    linarith
  have hCDr_est : ‖CDr‖ ≤ 3 * IC * (r : ℝ) * W * ‖F - G‖ +
      3 * IC * (r : ℝ) * W * S * Mfg := by
    calc ‖CDr‖ ≤ 3 * IC * ‖Dr‖ := hCDr_norm
      _ ≤ 3 * IC * ((r : ℝ) * W * ‖F - G‖ + (r : ℝ) * W * S * Mfg) := by gcongr
      _ = _ := by ring
  have hγDr_est : ‖micromodulusMass L C • Dr‖ ≤ IC * (r : ℝ) * W * ‖F - G‖ +
      IC * (r : ℝ) * W * S * Mfg := by
    rw [norm_smul, Real.norm_eq_abs]
    have hγ : |micromodulusMass L C| ≤ IC := by
      rw [micromodulusMass_def]; exact abs_integral_le_integral_abs
    calc |micromodulusMass L C| * ‖Dr‖
        ≤ IC * ((r : ℝ) * W * ‖F - G‖ + (r : ℝ) * W * S * Mfg) := by gcongr
      _ = _ := by ring
  have hmid : ∀ ℓ ∈ Finset.Icc 1 (r - 1),
      ∃ Tℓ : PeriodicSobolev 2 L 1,
        (Tℓ.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
          (fun x ↦ fCont x ^ ℓ * periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
            gCont x ^ ℓ * periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x) ∧
        ‖Tℓ‖ ≤ (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
          (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hℓ1 : 1 ≤ ℓ := hℓ.1
    have hrℓ1 : 1 ≤ r - ℓ := by omega
    obtain ⟨Dℓ, hDℓ_ae, hDℓ_norm⟩ := exists_pow_sub_pow_periodicSobolev1_of_linf
      F G fCont gCont hf hg hB1 hMf hMg hMfg0 hMfg ℓ hℓ1
    obtain ⟨Frℓ, hFrℓ_ae, hFrℓ_norm⟩ := exists_pow_periodicSobolev1_of_linf
      F fCont hf hB1 hMf (r - ℓ) hrℓ1
    have hFrℓ_sup : ∀ x, |(fCont ^ (r - ℓ)) x| ≤ B ^ (r - ℓ) := fun x ↦ by
      simp only [ContinuousMap.pow_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) _
    obtain ⟨CFrℓ, hCFrℓ_ae, hCFrℓ_norm, hCFrℓ_sup⟩ := exists_periodicBoxConv_periodicSobolev1
      hC_even hInt Frℓ (fCont ^ (r - ℓ)) hFrℓ_ae hFrℓ_sup
    obtain ⟨Gℓ, hGℓ_ae, hGℓ_norm⟩ := exists_pow_periodicSobolev1_of_linf
      G gCont hg hB1 hMg ℓ hℓ1
    obtain ⟨Drℓ, hDrℓ_ae, hDrℓ_norm⟩ := exists_pow_sub_pow_periodicSobolev1_of_linf
      F G fCont gCont hf hg hB1 hMf hMg hMfg0 hMfg (r - ℓ) hrℓ1
    let dPowRℓ : C(UnitAddTorus (Fin 2), ℝ) := fCont ^ (r - ℓ) - gCont ^ (r - ℓ)
    have hdPowRℓ_sup : ∀ x, |dPowRℓ x| ≤ ((r - ℓ : ℕ) : ℝ) * B ^ ((r - ℓ) - 1) * Mfg := fun x ↦ by
      simp only [dPowRℓ, ContinuousMap.sub_apply, ContinuousMap.pow_apply]
      exact abs_pow_sub_pow_le hB0 (hMf x) (hMg x) hMfg0 (hMfg x) (r - ℓ) hrℓ1
    obtain ⟨CDrℓ, hCDrℓ_ae, hCDrℓ_norm, hCDrℓ_sup⟩ := exists_periodicBoxConv_periodicSobolev1
      hC_even hInt Drℓ dPowRℓ hDrℓ_ae hdPowRℓ_sup
    let cFrℓCont : C(UnitAddTorus (Fin 2), ℝ) :=
      ⟨periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)),
        continuous_periodicBoxConv hL.out hC_even hInt (fCont.continuous.pow _)⟩
    let cDrℓCont : C(UnitAddTorus (Fin 2), ℝ) :=
      ⟨periodicBoxConv L C ⇑dPowRℓ,
        continuous_periodicBoxConv hL.out hC_even hInt dPowRℓ.continuous⟩
    have hDℓ_sup : ∀ x, |(fCont ^ ℓ - gCont ^ ℓ) x| ≤ (ℓ : ℝ) * B ^ (ℓ - 1) * Mfg := fun x ↦ by
      simp only [ContinuousMap.sub_apply, ContinuousMap.pow_apply]
      exact abs_pow_sub_pow_le hB0 (hMf x) (hMg x) hMfg0 (hMfg x) ℓ hℓ1
    obtain ⟨A1, hA1_ae, hA1_norm⟩ := exists_mul_periodicSobolev1_of_linf Dℓ CFrℓ
      (fCont ^ ℓ - gCont ^ ℓ) cFrℓCont hDℓ_ae hCFrℓ_ae (by positivity)
      (mul_nonneg hIC0 (pow_nonneg hB0 _)) hDℓ_sup hCFrℓ_sup
    have hGℓ_sup : ∀ x, |(gCont ^ ℓ) x| ≤ B ^ ℓ := fun x ↦ by
      simp only [ContinuousMap.pow_apply, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMg x) ℓ
    obtain ⟨A2, hA2_ae, hA2_norm⟩ := exists_mul_periodicSobolev1_of_linf Gℓ CDrℓ
      (gCont ^ ℓ) cDrℓCont hGℓ_ae hCDrℓ_ae (pow_nonneg hB0 ℓ) (by positivity) hGℓ_sup hCDrℓ_sup
    refine ⟨A1 + A2, ?_, ?_⟩
    · filter_upwards [hA1_ae, hA2_ae, Lp.coeFn_add A1.val A2.val] with x hx1 hx2 hadd
      rw [PeriodicSobolev.val_add, hadd, Pi.add_apply, hx1, hx2]
      simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.pow_apply,
        cFrℓCont, cDrℓCont, ContinuousMap.coe_mk]
      have hd_eq : (⇑dPowRℓ : UnitAddTorus (Fin 2) → ℝ) =
          fun y ↦ fCont y ^ (r - ℓ) - gCont y ^ (r - ℓ) := by
        ext y; simp [dPowRℓ]
      have hconv_d : periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ) - gCont y ^ (r - ℓ)) x =
          periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
            periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x :=
        periodicBoxConv_sub_of_continuous hL.out hInt (fCont.continuous.pow (r - ℓ))
          (gCont.continuous.pow (r - ℓ)) x
      rw [hd_eq, hconv_d]; ring
    · have hpow_le_4Br {k : ℕ} (hk : k ≤ r) : B ^ k ≤ (4 * B) ^ r :=
        (pow_le_pow_left₀ hB0 (by linarith) _).trans (pow_le_pow_right₀ h4B_ge1 hk)
      have h4B_le_4Br {k : ℕ} (hk : k ≤ r) : (4 * B) ^ k ≤ (4 * B) ^ r :=
        pow_le_pow_right₀ h4B_ge1 hk
      have hW_sq : (4 * B) ^ r * (4 * B) ^ r = W := by
        dsimp only [W]; rw [← pow_add, two_mul]
      have hF_S : ‖F‖ ≤ S + 1 := by linarith [norm_nonneg G]
      have hG_S : ‖G‖ ≤ S + 1 := by linarith [norm_nonneg F]
      have hFG_S1 : ‖F‖ + ‖G‖ ≤ S + 1 := by linarith
      have hA1_bd : ‖A1‖ ≤ 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
          8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
        have hDℓ_bd : ‖Dℓ‖ ≤ (ℓ : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg) := by
          have : (ℓ : ℝ) * (4 * B) ^ (ℓ - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg) ≤
              (ℓ : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg) := by
            gcongr; omega
          exact hDℓ_norm.trans this
        have hCFrℓ_bd : ‖CFrℓ‖ ≤ 3 * (IC + 1) * (4 * B) ^ r * (S + 1) := by
          calc ‖CFrℓ‖ ≤ 3 * IC * ‖Frℓ‖ := hCFrℓ_norm
            _ ≤ 3 * IC * ((4 * B) ^ ((r - ℓ) - 1) * ‖F‖) := by gcongr
            _ ≤ 3 * (IC + 1) * (4 * B) ^ r * (S + 1) := by
                  have : IC * ((4 * B) ^ ((r - ℓ) - 1) * ‖F‖) ≤
                      (IC + 1) * ((4 * B) ^ r * (S + 1)) := by
                    gcongr
                    · linarith
                    · omega
                  linarith
        have h1 : IC * B ^ (r - ℓ) * ‖Dℓ‖ ≤
            (IC + 1) * (4 * B) ^ r * ((ℓ : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg)) := by
          gcongr
          · linarith
          · exact hpow_le_4Br (by omega)
        have h2 : ((ℓ : ℝ) * B ^ (ℓ - 1) * Mfg) * ‖CFrℓ‖ ≤
            ((ℓ : ℝ) * (4 * B) ^ r * Mfg) * (3 * (IC + 1) * (4 * B) ^ r * (S + 1)) := by
          gcongr; exact hpow_le_4Br (by omega)
        calc ‖A1‖
            ≤ 2 * (IC * B ^ (r - ℓ) * ‖Dℓ‖ + ((ℓ : ℝ) * B ^ (ℓ - 1) * Mfg) * ‖CFrℓ‖) := hA1_norm
          _ ≤ 2 * ((IC + 1) * (4 * B) ^ r * ((ℓ : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg)) +
                ((ℓ : ℝ) * (4 * B) ^ r * Mfg) * (3 * (IC + 1) * (4 * B) ^ r * (S + 1))) := by
                linarith
          _ = 2 * (ℓ : ℝ) * (IC + 1) * W * ‖F - G‖ +
                8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * Mfg := by
                rw [← hW_sq]; ring
          _ ≤ 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
                8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
                have h1' : 2 * (ℓ : ℝ) * (IC + 1) * W * ‖F - G‖ ≤
                    8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ := by
                  have : (2 : ℝ) ≤ 8 * (S + 1) := by linarith
                  calc 2 * (ℓ : ℝ) * (IC + 1) * W * ‖F - G‖
                      = 2 * ((ℓ : ℝ) * (IC + 1) * W * ‖F - G‖) := by ring
                    _ ≤ (8 * (S + 1)) * ((ℓ : ℝ) * (IC + 1) * W * ‖F - G‖) := by gcongr
                    _ = 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ := by ring
                have h2' : 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * Mfg ≤
                    8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
                  have : (1 : ℝ) ≤ S + 1 := by linarith
                  calc 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * Mfg
                      = 1 * (8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * Mfg) := by ring
                    _ ≤ (S + 1) * (8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * Mfg) := by gcongr
                    _ = 8 * (ℓ : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by ring
                linarith
      have hA2_bd : ‖A2‖ ≤ 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
          8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
        have hGℓ_bd : ‖Gℓ‖ ≤ (4 * B) ^ r * (S + 1) := by
          calc ‖Gℓ‖ ≤ (4 * B) ^ (ℓ - 1) * ‖G‖ := hGℓ_norm
            _ ≤ (4 * B) ^ r * (S + 1) := by gcongr; omega
        have hDrℓ_bd : ‖Drℓ‖ ≤ ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg) := by
          have : ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ ((r - ℓ) - 1) * (‖F - G‖ + (‖F‖ + ‖G‖) * Mfg) ≤
              ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg) := by
            gcongr; omega
          exact hDrℓ_norm.trans this
        have hCDrℓ_bd : ‖CDrℓ‖ ≤
            3 * (IC + 1) * ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg) := by
          calc ‖CDrℓ‖ ≤ 3 * IC * ‖Drℓ‖ := hCDrℓ_norm
            _ ≤ 3 * (IC + 1) * (((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg)) := by
                  have : IC * ‖Drℓ‖ ≤ (IC + 1) *
                      (((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * (‖F - G‖ + (S + 1) * Mfg)) := by
                    gcongr; linarith
                  linarith
            _ = _ := by ring
        have h1 : (IC * (((r - ℓ : ℕ) : ℝ) * B ^ ((r - ℓ) - 1) * Mfg)) * ‖Gℓ‖ ≤
            ((IC + 1) * (((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * Mfg)) * ((4 * B) ^ r * (S + 1)) := by
          gcongr
          · linarith
          · exact hpow_le_4Br (by omega)
        have h2 : B ^ ℓ * ‖CDrℓ‖ ≤
            (4 * B) ^ r * (3 * (IC + 1) * ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r *
              (‖F - G‖ + (S + 1) * Mfg)) := by
          gcongr; exact hpow_le_4Br (by omega)
        calc ‖A2‖
            ≤ 2 * ((IC * (((r - ℓ : ℕ) : ℝ) * B ^ ((r - ℓ) - 1) * Mfg)) * ‖Gℓ‖ +
                B ^ ℓ * ‖CDrℓ‖) := hA2_norm
          _ ≤ 2 * (((IC + 1) * (((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r * Mfg)) * ((4 * B) ^ r * (S + 1)) +
                (4 * B) ^ r * (3 * (IC + 1) * ((r - ℓ : ℕ) : ℝ) * (4 * B) ^ r *
                  (‖F - G‖ + (S + 1) * Mfg))) := by linarith
          _ = 6 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * ‖F - G‖ +
                8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * Mfg := by
                rw [← hW_sq]; ring
          _ ≤ 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
                8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
                have h1' : 6 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * ‖F - G‖ ≤
                    8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ := by
                  have : (6 : ℝ) ≤ 8 * (S + 1) := by linarith
                  calc 6 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * ‖F - G‖
                      = 6 * (((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * ‖F - G‖) := by ring
                    _ ≤ (8 * (S + 1)) * (((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * ‖F - G‖) := by gcongr
                    _ = 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * ‖F - G‖ := by ring
                have h2' : 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * Mfg ≤
                    8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
                  have : (1 : ℝ) ≤ S + 1 := by linarith
                  calc 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * Mfg
                      = 1 * (8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * Mfg) := by ring
                    _ ≤ (S + 1) * (8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * Mfg) := by
                          gcongr
                    _ = 8 * ((r - ℓ : ℕ) : ℝ) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by ring
                linarith
      calc ‖A1 + A2‖
          ≤ ‖A1‖ + ‖A2‖ := norm_add_le A1 A2
        _ ≤ _ := by linarith
  let Tℓ : ℕ → PeriodicSobolev 2 L 1 := fun ℓ ↦
    if hℓ : ℓ ∈ Finset.Icc 1 (r - 1) then (hmid ℓ hℓ).choose else 0
  have hTℓ_ae : ∀ ℓ ∈ Finset.Icc 1 (r - 1),
      ((Tℓ ℓ).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
        (fun x ↦ fCont x ^ ℓ * periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
          gCont x ^ ℓ * periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x) := by
    intro ℓ hℓ
    have hdef : Tℓ ℓ = (hmid ℓ hℓ).choose := by simp only [Tℓ, hℓ, ↓reduceDIte]
    rw [hdef]; exact (hmid ℓ hℓ).choose_spec.1
  have hTℓ_norm : ∀ ℓ ∈ Finset.Icc 1 (r - 1),
      ‖Tℓ ℓ‖ ≤ (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) * ‖F - G‖ +
        (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) * (S + 1) * Mfg := by
    intro ℓ hℓ
    have hdef : Tℓ ℓ = (hmid ℓ hℓ).choose := by simp only [Tℓ, hℓ, ↓reduceDIte]
    rw [hdef]; exact (hmid ℓ hℓ).choose_spec.2
  let S_mid : PeriodicSobolev 2 L 1 :=
    ∑ ℓ ∈ Finset.Icc 1 (r - 1), ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ
  let Φ : PeriodicSobolev 2 L 1 := CDr + S_mid - micromodulusMass L C • Dr
  refine ⟨Φ, ?_, ?_⟩
  · have hsum_ae : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 (r - 1) →
        (((∑ ℓ ∈ s, ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ).val :
            UnitAddTorus (Fin 2) → ℝ)) =ᵐ[periodicBoxMeasure 2 L]
          fun x ↦ ∑ ℓ ∈ s, ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) *
            (fCont x ^ ℓ * periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
              gCont x ^ ℓ * periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, PeriodicSobolev.val_zero]
        exact Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 2 L)
      | @insert a s ha ih =>
        have ha_mem : a ∈ Finset.Icc 1 (r - 1) := hs (Finset.mem_insert_self a s)
        have hs_sub : s ⊆ Finset.Icc 1 (r - 1) :=
          Finset.Subset.trans (Finset.subset_insert a s) hs
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (((r.choose a : ℝ) * (-1 : ℝ) ^ a) • Tℓ a).val
            (∑ ℓ ∈ s, ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ).val,
          Lp.coeFn_smul ((r.choose a : ℝ) * (-1 : ℝ) ^ a) (Tℓ a).val,
          hTℓ_ae a ha_mem, ih hs_sub] with x hadd hsmul hxa hxs
        rw [Finset.sum_insert ha, PeriodicSobolev.val_add, hadd, Pi.add_apply,
          PeriodicSobolev.val_smul, hsmul, Pi.smul_apply, smul_eq_mul, hxa, hxs]
    filter_upwards [hCDr_ae, hsum_ae (Finset.Icc 1 (r - 1)) (Finset.Subset.refl _), hDr_ae,
      Lp.coeFn_sub (CDr + S_mid).val (micromodulusMass L C • Dr).val,
      Lp.coeFn_add CDr.val S_mid.val,
      Lp.coeFn_smul (micromodulusMass L C) Dr.val] with x hx1 hx2 hx3 hsub hadd hsmul
    rw [periodicPeridynamicOp_eq_binomial_conv hL.out hr hC_even hInt fCont.continuous x,
      periodicPeridynamicOp_eq_binomial_conv hL.out hr hC_even hInt gCont.continuous x]
    dsimp only [Φ]
    rw [PeriodicSobolev.val_sub (CDr + S_mid) (micromodulusMass L C • Dr),
      hsub, Pi.sub_apply, PeriodicSobolev.val_add CDr S_mid, hadd, Pi.add_apply,
      PeriodicSobolev.val_smul (micromodulusMass L C) Dr, hsmul, Pi.smul_apply, smul_eq_mul,
      hx1, hx2, hx3]
    have hconv_sub : periodicBoxConv L C (⇑fPowR) x =
        periodicBoxConv L C (fun y ↦ fCont y ^ r) x -
          periodicBoxConv L C (fun y ↦ gCont y ^ r) x := by
      have hfPowR_eq : (⇑fPowR : UnitAddTorus (Fin 2) → ℝ) =
          fun y ↦ fCont y ^ r - gCont y ^ r := by
        ext y; simp [fPowR]
      rw [hfPowR_eq]
      exact periodicBoxConv_sub_of_continuous hL.out hInt (fCont.continuous.pow r)
        (gCont.continuous.pow r) x
    rw [hconv_sub]
    have hsum_eq : ∑ ℓ ∈ Finset.Icc 1 (r - 1),
        ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) *
          (fCont x ^ ℓ * periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
            gCont x ^ ℓ * periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x) =
        ∑ ℓ ∈ Finset.Icc 1 (r - 1),
          ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * fCont x ^ ℓ *
              periodicBoxConv L C (fun y ↦ fCont y ^ (r - ℓ)) x -
            (r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ * gCont x ^ ℓ *
              periodicBoxConv L C (fun y ↦ gCont y ^ (r - ℓ)) x) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hsum_eq, Finset.sum_sub_distrib]; ring
  · have hsum_norm : ‖S_mid‖ ≤
        (∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1)) *
            ‖F - G‖ +
        (∑ ℓ ∈ Finset.Icc 1 (r - 1),
          (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W *
            (S + 1) * (S + 1)) * Mfg := by
      dsimp only [S_mid]
      calc ‖∑ ℓ ∈ Finset.Icc 1 (r - 1), ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ‖
          ≤ ∑ ℓ ∈ Finset.Icc 1 (r - 1), ‖((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 (r - 1),
              ((r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W *
                (S + 1) * ‖F - G‖ +
              (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W *
                (S + 1) * (S + 1) * Mfg) := by
              refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
                mul_one, Nat.abs_cast]
              exact (mul_le_mul_of_nonneg_left (hTℓ_norm ℓ hℓ) (Nat.cast_nonneg _)).trans_eq
                (by ring)
        _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_mul]
    have hCDr_γ_bd : ‖CDr‖ + ‖micromodulusMass L C • Dr‖ ≤
        C_base * ‖F - G‖ + C_base * (S + 1) * Mfg := by
      have h1 : 4 * IC * (r : ℝ) * W * ‖F - G‖ ≤ C_base * ‖F - G‖ := by
        dsimp only [C_base]
        have : IC * 1 ≤ (IC + 1) * (S + 1) := mul_le_mul (by linarith) (by linarith) zero_le_one
          (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg r) (mul_nonneg (by positivity : 0 ≤ W)
          (norm_nonneg (F - G)))]
      have h2 : 4 * IC * (r : ℝ) * W * S * Mfg ≤ C_base * (S + 1) * Mfg := by
        dsimp only [C_base]
        have hS1 : 1 ≤ S + 1 := by linarith
        have hS2 : S ≤ (S + 1) * (S + 1) := by nlinarith
        calc 4 * IC * (r : ℝ) * W * S * Mfg
            ≤ 4 * (IC + 1) * (r : ℝ) * W * ((S + 1) * (S + 1)) * Mfg := by gcongr; linarith
          _ = 4 * (IC + 1) * (r : ℝ) * W * (S + 1) * (S + 1) * Mfg := by ring
      linarith
    have hK₁_ge : C_base + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1) ≤ K₁ := by
      dsimp only [K₁]; linarith
    have hK₂_ge : C_base * (S + 1) + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
        (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W *
          (S + 1) * (S + 1) ≤ K₂ := by
      dsimp only [K₂]; linarith
    calc ‖Φ‖
        ≤ ‖CDr + ∑ ℓ ∈ Finset.Icc 1 (r - 1), ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ‖ +
            ‖micromodulusMass L C • Dr‖ := norm_sub_le _ _
      _ ≤ ‖CDr‖ + ‖∑ ℓ ∈ Finset.Icc 1 (r - 1), ((r.choose ℓ : ℝ) * (-1 : ℝ) ^ ℓ) • Tℓ ℓ‖ +
            ‖micromodulusMass L C • Dr‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (C_base + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
            (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W * (S + 1)) *
              ‖F - G‖ +
          (C_base * (S + 1) + ∑ ℓ ∈ Finset.Icc 1 (r - 1),
            (r.choose ℓ : ℝ) * (8 * (ℓ : ℝ) + 8 * ((r - ℓ : ℕ) : ℝ)) * (IC + 1) * W *
              (S + 1) * (S + 1)) * Mfg := by linarith
      _ ≤ K₁ * ‖F - G‖ + K₂ * Mfg := by gcongr

end Papers.arxiv_2102_06485
