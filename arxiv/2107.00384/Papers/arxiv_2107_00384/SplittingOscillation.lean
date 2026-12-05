module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00384.SplittingAlgorithm

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2107_00384.SplittingCounterexamples

/-!
# Alternating-Minimization Oscillation Counterexample for Nonlinear FDEM Splitting

Proves a 2-layer physical `FDEMDevice` counterexample (`cfg.n = 2`, `cfg.μ₀ = vacuumPermeability`)
refuting full-sequence convergence `(Σ^{(k)}, Ξ^{(k)}) → (Σ*, Ξ*)` in Section 4
(`paper.tex`, lines 302–308) for `IsAltMinSeq` under all standing
hypotheses (`0 < N`, `Bδ ≠ 0`, `0 < γ`, `q ∈ Ioc 0 2`, `0 < β`).

* `erratum_altMin_not_tendsto` (`paper.tex`, `\label{sect:min}`, `\label{eq:alt_min}`,
  lines 302–308): tied global `Σ`-minimizers at `Ξ* = 0` oscillate when `q = 1` locks
  `Ξ^{(k)} = 0`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Zero-attraction at `q = 1` and multi-column oscillation reduction -/

private def colObj (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (β : ℝ) (σ : Fin cfg.n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * complexEuclidNormSq (fdemVec cfg σ - bδ) + (β / 2) * euclidNormSq σ
private lemma euclidNormSq_le_rpowSum_one_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v ≤ (rpowSum 1 v) ^ 2 := by
  classical
  have hsum : ∀ s : Finset ι, (∑ i ∈ s, |v i| ^ 2) ≤ (∑ i ∈ s, |v i|) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      nlinarith [ih,
        mul_nonneg (abs_nonneg (v a)) (Finset.sum_nonneg (s := t) fun i _ ↦ abs_nonneg (v i))]
  rw [euclidNormSq_def, rpowSum_def]; simpa only [sq_abs, Real.rpow_one] using hsum Finset.univ
private lemma frobeniusNormSq_sub_ge {n N : ℕ} (S Ξ : Matrix (Fin n) (Fin N) ℝ) :
    frobeniusNormSq S - frobeniusNormSq (S - Ξ) ≤
      2 * Real.sqrt (frobeniusNormSq S) * Real.sqrt (frobeniusNormSq Ξ) := by
  let toE (A : Matrix (Fin n) (Fin N) ℝ) : WithLp 2 (Fin n × Fin N → ℝ) :=
    WithLp.toLp 2 fun p ↦ A p.1 p.2
  have hns (A) : frobeniusNormSq A = ‖toE A‖ ^ 2 := by
    rw [frobeniusNormSq_def, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp [toE, Real.norm_eq_abs, sq_abs]
  rw [hns S, hns (S - Ξ), hns Ξ, show toE (S - Ξ) = toE S - toE Ξ from rfl,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (toE S) (toE Ξ)) 2
  rw [sq_abs] at hsq; nlinarith [sq_nonneg ‖toE Ξ‖]
private lemma exists_gamma_zero_min_xiSubproblemEnergy (cfg : FDEMDevice) (N : ℕ) {R β : ℝ}
    (hR : 0 ≤ R) (hβ : 0 < β) : ∃ γ > 0, ∀ S, frobeniusNormSq S ≤ R ^ 2 → ∀ Ξ,
      xiSubproblemEnergy cfg N γ 1 β S 0 ≤ xiSubproblemEnergy cfg N γ 1 β S Ξ := by
  obtain ⟨c₀, hc₀_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec cfg.n N
  have hsc₀ : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀_pos
  let γ : ℝ := β * (R + 1) / Real.sqrt c₀; refine ⟨γ, by positivity, fun S hS Ξ ↦ ?_⟩
  have hS_sqrt : Real.sqrt (frobeniusNormSq S) ≤ R := Real.sqrt_le_iff.mpr ⟨hR, hS⟩
  have hrpow_ge := (Real.sqrt_mul hc₀_pos.le (frobeniusNormSq Ξ)).symm.trans_le <|
    (Real.sqrt_le_sqrt ((hcoer Ξ).trans (euclidNormSq_le_rpowSum_one_sq _))).trans_eq
      (Real.sqrt_sq (rpowSum_nonneg _ _))
  have hmul := mul_le_mul_of_nonneg_left hrpow_ge (by positivity : 0 ≤ γ)
  rw [← mul_assoc, div_mul_cancel₀ _ hsc₀.ne'] at hmul
  have h1 := mul_le_mul_of_nonneg_left (frobeniusNormSq_sub_ge S Ξ) (by positivity : 0 ≤ β / 2)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : Real.sqrt (frobeniusNormSq S) ≤ R + 1)
    (Real.sqrt_nonneg (frobeniusNormSq Ξ))
  rw [xiSubproblemEnergy_def, xiSubproblemEnergy_def, fdemLaplacianVec_zero,
    rpowSum_zero_of_ne_zero one_ne_zero, mul_zero, zero_add, sub_zero, div_one]; nlinarith
private lemma altMin_not_tendsto_of_tied_col_min (cfg : FDEMDevice) {bδ : MeasIdx cfg → ℂ}
    (hbδ : bδ ≠ 0) {β : ℝ} (hβ : 0 < β) {σ_A σ_B : Fin cfg.n → ℝ}
    (hA_cone : σ_A ∈ nonnegCone (Fin cfg.n)) (hB_cone : σ_B ∈ nonnegCone (Fin cfg.n))
    (hAB_ne : σ_A ≠ σ_B)
    (hminA : ∀ σ ∈ nonnegCone (Fin cfg.n), colObj cfg bδ β σ_A ≤ colObj cfg bδ β σ)
    (hminB : ∀ σ ∈ nonnegCone (Fin cfg.n), colObj cfg bδ β σ_B ≤ colObj cfg bδ β σ)
    {N : ℕ} (hN : 0 < N) : ∃ (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β' : ℝ)
      (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ),
      Bδ ≠ 0 ∧ 0 < γ ∧ q ∈ Ioc (0 : ℝ) 2 ∧ 0 < β' ∧ IsAltMinSeq cfg N Bδ γ q β' Sseq Ξseq ∧
      ¬ ∃ Sstar Ξstar, Tendsto (fun k ↦ (Sseq k, Ξseq k)) atTop (𝓝 (Sstar, Ξstar)) := by
  let Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ := Matrix.of fun p _ ↦ bδ p
  have hBδ_ne : Bδ ≠ 0 := fun h0 ↦ hbδ <| funext fun p ↦ by
    simpa [Bδ] using congrArg (fun M : Matrix (MeasIdx cfg) (Fin N) ℂ ↦ M p ⟨0, hN⟩) h0
  let S_A := Matrix.of fun i (_ : Fin N) ↦ σ_A i; let S_B := Matrix.of fun i (_ : Fin N) ↦ σ_B i
  have hSAB_ne : S_A ≠ S_B := fun h ↦ hAB_ne <| funext fun i ↦ by
    simpa [S_A, S_B] using congrArg (fun M : Matrix (Fin cfg.n) (Fin N) ℝ ↦ M i ⟨0, hN⟩) h
  have hsum_cols (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
      sigmaSubproblemEnergy cfg N Bδ β 0 S = ∑ j : Fin N, colObj cfg bδ β (realMatCol S j) := by
    rw [sigmaSubproblemEnergy_def, sub_zero,
      complexFrobeniusNormSq_eq_sum_complexEuclidNormSq_matCol,
      frobeniusNormSq_eq_sum_euclidNormSq_realMatCol, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [colObj, Bδ]
    rw [show matCol (fdemDataMat cfg S - Matrix.of fun p _ ↦ bδ p) j =
      fdemVec cfg (realMatCol S j) - bδ by ext p; simp [matCol_apply, fdemDataMat_apply]]
  have hmin_mat {σ₀ : Fin cfg.n → ℝ} (h₀ : σ₀ ∈ nonnegCone (Fin cfg.n))
      (hmin₀ : ∀ σ ∈ nonnegCone (Fin cfg.n), colObj cfg bδ β σ₀ ≤ colObj cfg bδ β σ) (S) :
      sigmaSubproblemObj cfg N Bδ β 0 (Matrix.of fun i _ ↦ σ₀ i) ≤
        sigmaSubproblemObj cfg N Bδ β 0 S := by
    have hM : (Matrix.of fun i (_ : Fin N) ↦ σ₀ i) ∈ nonnegMatCone cfg.n N := fun i _ ↦ h₀ i
    by_cases hS : S ∈ nonnegMatCone cfg.n N
    · rw [sigmaSubproblemObj_of_mem 0 hM, sigmaSubproblemObj_of_mem 0 hS, EReal.coe_le_coe_iff,
        hsum_cols, hsum_cols]
      exact Finset.sum_le_sum fun j _ ↦ hmin₀ _ (mem_nonnegMatCone_iff_cols.mp hS j)
    · rw [sigmaSubproblemObj_of_notMem 0 hS]; exact le_top
  let R : ℝ := max (Real.sqrt (frobeniusNormSq S_A)) (Real.sqrt (frobeniusNormSq S_B))
  have hfrob {M : Matrix (Fin cfg.n) (Fin N) ℝ} (h : Real.sqrt (frobeniusNormSq M) ≤ R) :
      frobeniusNormSq M ≤ R ^ 2 :=
    (Real.sq_sqrt (frobeniusNormSq_nonneg _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  obtain ⟨γ, hγ_pos, hγ_xi⟩ := exists_gamma_zero_min_xiSubproblemEnergy cfg N
    (le_max_of_le_left (Real.sqrt_nonneg _)) hβ
  let Sseq (k : ℕ) := if k % 2 = 1 then S_A else S_B
  let Ξseq (_ : ℕ) : Matrix (Fin cfg.n) (Fin N) ℝ := 0
  have hseq : IsAltMinSeq cfg N Bδ γ 1 β Sseq Ξseq := fun k ↦ by
    refine ⟨fun S ↦ ?_, fun Ξ ↦ ?_⟩ <;> dsimp only [Sseq, Ξseq] <;> split_ifs
    exacts [hmin_mat hA_cone hminA S, hmin_mat hB_cone hminB S,
      hγ_xi S_A (hfrob (le_max_left _ _)) Ξ, hγ_xi S_B (hfrob (le_max_right _ _)) Ξ]
  refine ⟨Bδ, γ, 1, β, Sseq, Ξseq, hBδ_ne, hγ_pos, ⟨zero_lt_one, by norm_num⟩, hβ, hseq, ?_⟩
  rintro ⟨Sstar, _, htend⟩
  have hS_tend : Tendsto Sseq atTop (𝓝 Sstar) := continuous_fst.continuousAt.tendsto.comp htend
  have hodd_mono : StrictMono (fun m : ℕ ↦ 2 * m + 1) := fun _ _ hab ↦ by dsimp; omega
  have heven_mono : StrictMono (fun m : ℕ ↦ 2 * m + 2) := fun _ _ hab ↦ by dsimp; omega
  have hodd_eq : (Sseq ∘ fun m ↦ 2 * m + 1) = fun _ ↦ S_A := by ext m; simp [Sseq, Nat.add_mod]
  have heven_eq : (Sseq ∘ fun m ↦ 2 * m + 2) = fun _ ↦ S_B := by ext m; simp [Sseq]
  exact hSAB_ne ((tendsto_nhds_unique tendsto_const_nhds
    (hodd_eq ▸ hS_tend.comp hodd_mono.tendsto_atTop)).trans
    (tendsto_nhds_unique (heven_eq ▸ hS_tend.comp heven_mono.tendsto_atTop) tendsto_const_nhds))

/-! ### Section 2: Half-space (`n = 1`) vertical-dipole bounds and high-conductivity limit -/

private abbrev j0 (x : ℝ) : ℝ := Real.besselJ ((0 : ℤ) : ℝ) x
private def wDom (lam : ℝ) : ℝ := lam ^ 2 * Real.exp (-2 * lam)
private def negReflOne (s lam : ℝ) : ℂ :=
  -reflFactorGen 1 Nat.zero_lt_one Fin.elim0 vacuumPermeability
    (fun _ ↦ s) (fun _ ↦ vacuumPermeability) 1 lam
private def zOne (ρ s : ℝ) : ℂ :=
  fdemSingleGen 1 Nat.zero_lt_one Fin.elim0 vacuumPermeability 0
    (fun _ ↦ s) (fun _ ↦ vacuumPermeability) 1 1 ρ
private lemma integrableOn_wDom : IntegrableOn wDom (Ioi (0 : ℝ)) volume :=
  integrableOn_pow_mul_exp_neg_Ioi 2 two_pos
private lemma negReflOne_eq_one_sub {s lam : ℝ} (hlam : 0 < lam) :
    negReflOne s lam =
      1 - ((2 * lam : ℝ) : ℂ) / ((lam : ℂ) + propConst s vacuumPermeability 1 lam) := by
  dsimp only [negReflOne]
  rw [reflFactorGen_n_one Nat.zero_lt_one Fin.elim0 vacuumPermeability_pos (fun _ ↦ s)
    zero_lt_one]
  set u := propConst s vacuumPermeability 1 lam
  have hadd_re : 0 < ((lam : ℂ) + u).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [propConst_re_nonneg s vacuumPermeability 1 lam]
  have hadd_ne : (lam : ℂ) + u ≠ 0 := fun h0 ↦ by rw [h0] at hadd_re; exact lt_irrefl 0 hadd_re
  push_cast; field_simp [hadd_ne]; ring
private lemma negReflOne_bounds {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam) :
    ((0 ≤ (negReflOne s lam).re ∧ (negReflOne s lam).re ≤ 1) ∧
      (0 ≤ (negReflOne s lam).im ∧ (negReflOne s lam).im ≤ 1)) ∧
      (negReflOne s lam).re < 1 ∧ (0 < s → 0 < (negReflOne s lam).im) := by
  have hu_sq_re := propConst_sq_re s vacuumPermeability 1 lam
  have hu_sq_im := propConst_sq_im s vacuumPermeability 1 lam
  set u := propConst s vacuumPermeability 1 lam; set z := (lam : ℂ) + u
  have h : negReflOne s lam = 1 - ((2 * lam : ℝ) : ℂ) / z := negReflOne_eq_one_sub hlam
  have hzim : z.im = u.im := by simp [z]
  have hzre : z.re = lam + u.re := by simp [z]
  have hre : (negReflOne s lam).re = 1 - 2 * lam * z.re / Complex.normSq z := by
    rw [h, div_eq_mul_inv]; simp [Complex.inv_re]; ring
  have him : (negReflOne s lam).im = 2 * lam * u.im / Complex.normSq z := by
    rw [h, div_eq_mul_inv]; simp [Complex.inv_im, hzim]; ring
  have hu_re : 0 < u.re := (propConst_re_pos_and_abs_im_le (Or.inl hlam)).1
  have hu_im : 0 ≤ u.im := by nlinarith [mul_nonneg hs vacuumPermeability_pos.le]
  have hns_eq : Complex.normSq z = (lam + u.re) ^ 2 + u.im ^ 2 := by
    simp [z, Complex.normSq_apply, sq]
  have hns_pos : 0 < Complex.normSq z := by rw [hns_eq]; positivity
  have hzre_pos : 0 < z.re := by rw [hzre]; positivity
  rw [hre, him]
  exact ⟨⟨⟨sub_nonneg.mpr ((div_le_one hns_pos).mpr (by rw [hzre, hns_eq]; nlinarith)),
        sub_le_self _ (div_nonneg (by positivity) hns_pos.le)⟩,
      ⟨div_nonneg (by positivity) hns_pos.le, (div_le_one hns_pos).mpr (by
        rw [hns_eq]; nlinarith [sq_nonneg (lam - u.im), sq_nonneg u.re, mul_pos hlam hu_re])⟩⟩,
    sub_lt_self _ (by positivity), fun hs_pos ↦ div_pos
      (mul_pos (by positivity) (by nlinarith [mul_pos hs_pos vacuumPermeability_pos])) hns_pos⟩
private lemma continuousOn_negReflOne_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ negReflOne p.1 p.2) (univ ×ˢ Ioi (0 : ℝ)) :=
  ((continuousOn_reflFactorGen Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i)
    vacuumPermeability_pos (fun _ ↦ vacuumPermeability) (fun _ ↦ vacuumPermeability_pos)
    zero_lt_one).comp (s := univ ×ˢ Ioi (0 : ℝ))
    ((continuous_pi fun _ : Fin 1 ↦ continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hp ↦ Or.inl hp.2).neg
private lemma integrableOn_zOne_integrand (ρ s : ℝ) :
    IntegrableOn (fun lam : ℝ ↦ ((wDom lam * j0 (ρ * lam) : ℝ) : ℂ) * negReflOne s lam)
      (Ioi (0 : ℝ)) volume := by
  refine ((integrableOn_fdemIntegrand Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i)
    vacuumPermeability_pos (fun _ ↦ s) (fun _ ↦ vacuumPermeability)
    (fun _ ↦ vacuumPermeability_pos) 0 zero_lt_one zero_lt_one ρ).neg).congr_fun
    (fun lam _ ↦ ?_) measurableSet_Ioi
  simp only [wDom, negReflOne, j0, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero,
    Nat.cast_zero, pow_one, Pi.neg_apply, mul_comm lam ρ]; push_cast; ring_nf
private lemma zOne_eq_integral (ρ s : ℝ) : zOne ρ s = ((ρ ^ 3 : ℝ) : ℂ) * ∫ lam in Ioi (0 : ℝ),
      ((wDom lam * j0 (ρ * lam) : ℝ) : ℂ) * negReflOne s lam := by
  rw [zOne, fdemSingleGen_def, MeasureTheory.hankelTransform_def]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Nat.cast_zero, pow_one,
    show (3 - 0 : ℕ) = 3 by rfl, ← integral_const_mul]
  congr 1 with lam; dsimp [wDom, negReflOne, j0]; rw [mul_comm lam ρ]; push_cast; ring_nf
private lemma zOne_re_im_eq (ρ s : ℝ) : (zOne ρ s).re = ρ ^ 3 * ∫ lam in Ioi (0 : ℝ),
      (wDom lam * (negReflOne s lam).re) * j0 (ρ * lam) ∧
    (zOne ρ s).im = ρ ^ 3 * ∫ lam in Ioi (0 : ℝ),
      (wDom lam * (negReflOne s lam).im) * j0 (ρ * lam) := by
  have hint := integrableOn_zOne_integrand ρ s
  rw [zOne_eq_integral, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine ⟨congrArg (ρ ^ 3 * ·) ?_, congrArg (ρ ^ 3 * ·) ?_⟩
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp; ring)
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp; ring)

private lemma tendsto_zOne_natCast (ρ : ℝ) : Tendsto (fun K : ℕ ↦ zOne ρ (K : ℝ)) atTop
      (𝓝 (((ρ ^ 3 * ∫ lam in Ioi (0 : ℝ), wDom lam * j0 (ρ * lam) : ℝ)) : ℂ)) := by
  have hμ₀ : 0 < vacuumPermeability := vacuumPermeability_pos
  have hF_lim : Tendsto (fun K : ℕ ↦ ∫ lam in Ioi (0 : ℝ),
      ((wDom lam * j0 (ρ * lam) : ℝ) : ℂ) * negReflOne (K : ℝ) lam) atTop
      (𝓝 (∫ lam in Ioi (0 : ℝ), ((wDom lam * j0 (ρ * lam) : ℝ) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence wDom
      (fun K ↦ (integrableOn_zOne_integrand ρ (K : ℝ)).aestronglyMeasurable) integrableOn_wDom
      (fun K ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      have hR : ‖negReflOne (K : ℝ) lam‖ ≤ 1 := by
        rw [negReflOne, norm_neg]
        exact norm_reflFactorGen_le_one Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i) hμ₀
          (fun _ ↦ (K : ℝ)) (fun _ ↦ vacuumPermeability) (fun _ ↦ hμ₀) zero_lt_one hlam
      have hw_nn : 0 ≤ wDom lam := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
      exact (mul_le_of_le_one_right (mul_nonneg hw_nn (abs_nonneg _)) hR).trans
        (mul_le_of_le_one_right hw_nn (Real.abs_besselJ_int_le_one 0 _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      have hR_lim : Tendsto (fun K : ℕ ↦ negReflOne (K : ℝ) lam) atTop (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 2 * lam)).div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hμ₀)))
        filter_upwards [Ici_mem_atTop 1] with K (hK : 1 ≤ K)
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hu_re_nn := propConst_re_nonneg (K : ℝ) vacuumPermeability 1 lam
        have hsq_re := propConst_sq_re (K : ℝ) vacuumPermeability 1 lam
        have hsq_im := propConst_sq_im (K : ℝ) vacuumPermeability 1 lam
        set u := propConst (K : ℝ) vacuumPermeability 1 lam
        have hns_ge : (K : ℝ) * vacuumPermeability ≤ ‖(lam : ℂ) + u‖ ^ 2 := by
          have hid : (u.re ^ 2 + u.im ^ 2) ^ 2 =
            (u.re ^ 2 - u.im ^ 2) ^ 2 + (2 * u.re * u.im) ^ 2 := by ring
          rw [hsq_re, hsq_im] at hid
          have h2 : (K : ℝ) * vacuumPermeability ≤ u.re ^ 2 + u.im ^ 2 := by
            nlinarith [sq_nonneg (lam ^ 2), sq_nonneg u.re, sq_nonneg u.im, mul_pos hK_pos hμ₀]
          rw [← Complex.normSq_eq_norm_sq, show Complex.normSq ((lam : ℂ) + u) =
            (lam + u.re) ^ 2 + u.im ^ 2 by simp [Complex.normSq_apply, sq]]
          nlinarith [mul_nonneg hlam.le hu_re_nn, sq_nonneg lam]
        rw [Real.norm_of_nonneg (norm_nonneg _), negReflOne_eq_one_sub hlam,
          show 1 - ((2 * lam : ℝ) : ℂ) / ((lam : ℂ) + u) - 1 =
            -(((2 * lam : ℝ) : ℂ) / ((lam : ℂ) + u)) by ring,
          norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (mul_pos hK_pos hμ₀))
          ((Real.sqrt_le_sqrt hns_ge).trans_eq (Real.sqrt_sq (norm_nonneg _)))
      simpa only [mul_one] using tendsto_const_nhds.mul hR_lim
  simp_rw [zOne_eq_integral]; rw [Complex.ofReal_mul]
  convert tendsto_const_nhds.mul hF_lim using 2; congr 1
  exact (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi 0))
    (f := fun lam ↦ wDom lam * j0 (ρ * lam))).symm

private lemma integrableOn_wDom_mul {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_bnd : ∀ lam > 0, 0 ≤ g lam ∧ g lam ≤ 1) :
    IntegrableOn (fun lam ↦ wDom lam * g lam) (Ioi 0) volume :=
  Integrable.mono' integrableOn_wDom (integrableOn_wDom.aestronglyMeasurable.mul hg_meas) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hl
    have hw : 0 ≤ wDom lam := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hw (hg_bnd lam hl).1)]
    exact mul_le_of_le_one_right hw (hg_bnd lam hl).2

private lemma besselJ0_wDom_bounds {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_bnd : ∀ lam > 0, 0 ≤ g lam ∧ g lam ≤ 1) {L b ρ : ℝ} (hL : 0 < L) (hb : 0 ≤ b)
    (hJ_head : ∀ lam ∈ Ioc (0 : ℝ) L, b ≤ j0 (ρ * lam)) :
    b * ((∫ lam in Ioi (0 : ℝ), wDom lam * g lam) - ∫ lam in Ioi L, wDom lam) -
      ∫ lam in Ioi L, wDom lam ≤ ∫ lam in Ioi (0 : ℝ), (wDom lam * g lam) * j0 (ρ * lam) ∧
    ∫ lam in Ioi (0 : ℝ), (wDom lam * g lam) * j0 (ρ * lam) ≤
      ∫ lam in Ioi (0 : ℝ), wDom lam * g lam := by
  let W : ℝ → ℝ := fun lam ↦ wDom lam * g lam
  have hW_nn (lam) (hl : 0 < lam) : 0 ≤ W lam :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hg_bnd lam hl).1
  have hW_le (lam) (hl : 0 < lam) : W lam ≤ wDom lam :=
    mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hg_bnd lam hl).2
  have hW_int : IntegrableOn W (Ioi 0) volume := integrableOn_wDom_mul hg_meas hg_bnd
  have hWJ_int : IntegrableOn (fun lam ↦ W lam * j0 (ρ * lam)) (Ioi 0) volume :=
    Integrable.mono' hW_int (hW_int.aestronglyMeasurable.mul
      ((Real.continuous_besselJ_int 0).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hl
      rw [norm_mul, Real.norm_of_nonneg (hW_nn lam hl), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (hW_nn lam hl) (Real.abs_besselJ_int_le_one 0 _)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL.le).symm
  have hW_sum := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hW_int.mono_set Ioc_subset_Ioi_self) (hW_int.mono_set fun _ hx ↦ hL.trans hx)
  have hWJ_sum := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hWJ_int.mono_set Ioc_subset_Ioi_self) (hWJ_int.mono_set fun _ hx ↦ hL.trans hx)
  rw [← hsplit] at hW_sum hWJ_sum
  have hW_tail := setIntegral_mono_on (hW_int.mono_set fun _ hx ↦ hL.trans hx)
    (integrableOn_wDom.mono_set fun _ hx ↦ hL.trans hx) measurableSet_Ioi
    fun lam hl ↦ hW_le lam (hL.trans hl)
  have hhead : b * ∫ lam in Ioc 0 L, W lam ≤ ∫ lam in Ioc 0 L, W lam * j0 (ρ * lam) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hW_int.mono_set Ioc_subset_Ioi_self).const_mul _)
      (hWJ_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun lam hl ↦ by
      nlinarith [hJ_head lam hl, hW_nn lam hl.1]
  have htail : -(∫ lam in Ioi L, wDom lam) ≤ ∫ lam in Ioi L, W lam * j0 (ρ * lam) := by
    rw [← integral_neg]
    exact setIntegral_mono_on (integrableOn_wDom.mono_set fun _ hx ↦ hL.trans hx).neg
      (hWJ_int.mono_set fun _ hx ↦ hL.trans hx) measurableSet_Ioi fun lam hl ↦ by
      nlinarith [hW_nn lam (hL.trans hl), hW_le lam (hL.trans hl),
        (abs_le.mp (Real.abs_besselJ_int_le_one 0 (ρ * lam))).1]
  have hmul_b := mul_le_mul_of_nonneg_left (by linarith :
    (∫ lam in Ioi (0 : ℝ), W lam) - ∫ lam in Ioi L, wDom lam ≤ ∫ lam in Ioc 0 L, W lam) hb
  exact ⟨by linarith, setIntegral_mono_on hWJ_int hW_int measurableSet_Ioi fun lam hl ↦
    mul_le_of_le_one_right (hW_nn lam hl)
      ((le_abs_self _).trans (Real.abs_besselJ_int_le_one 0 _))⟩
private lemma measurable_negReflOne_re_im (s : ℝ) :
    AEStronglyMeasurable (fun lam ↦ (negReflOne s lam).re) (volume.restrict (Ioi 0)) ∧
    AEStronglyMeasurable (fun lam ↦ (negReflOne s lam).im) (volume.restrict (Ioi 0)) := by
  have hs : ContinuousOn (negReflOne s) (Ioi 0) :=
    continuousOn_negReflOne_prod.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hl ↦ ⟨trivial, hl⟩
  exact ⟨(Complex.continuous_re.comp_continuousOn hs).aestronglyMeasurable measurableSet_Ioi,
    (Complex.continuous_im.comp_continuousOn hs).aestronglyMeasurable measurableSet_Ioi⟩
private lemma exists_halfSpace_gaps :
    ∃ Δ₀ > 0, 0 < ∫ lam in Ioi (0 : ℝ), wDom lam * (negReflOne 1 lam).im ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ lam in Ioi (0 : ℝ), wDom lam * (negReflOne s lam).re ≤
        (∫ lam in Ioi (0 : ℝ), wDom lam) - Δ₀ := by
  have hw_nn (lam : ℝ) : 0 ≤ wDom lam := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hexp_le : ∀ lam ∈ Ioc (1 : ℝ) 2, Real.exp (-4) ≤ wDom lam := fun lam hlam ↦
    (one_mul _).symm.trans_le (mul_le_mul (by nlinarith [hlam.1])
      (Real.exp_le_exp.mpr (by linarith [hlam.2])) (Real.exp_pos _).le (sq_nonneg _))
  have hIoc_lb (g : ℝ → ℝ) (c : ℝ) (hg : IntegrableOn g (Ioi 0) volume) (hnn : ∀ x > 0, 0 ≤ g x)
      (hc : ∀ x ∈ Ioc (1 : ℝ) 2, c ≤ g x) : c ≤ ∫ x in Ioi (0 : ℝ), g x := by
    have hc1 : ∫ _ in Ioc (1 : ℝ) 2, c = c := by
      simp [Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
    exact (hc1 ▸ setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg.mono_set fun _ hx ↦ zero_lt_one.trans hx.1) measurableSet_Ioc hc).trans
      (setIntegral_mono_set hg
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hnn x hx)
        (Eventually.of_forall fun x hx ↦ show (0 : ℝ) < x from zero_lt_one.trans hx.1))
  let f_gap : ℝ × ℝ → ℝ := fun p ↦ 1 - (negReflOne p.1 p.2).re
  have hf_cont : ContinuousOn f_gap (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) :=
    continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
      (continuousOn_negReflOne_prod.mono fun _ hp ↦ ⟨trivial, zero_lt_one.trans_le hp.2.1⟩))
  obtain ⟨p₀, hp₀, hp₀_min⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (1 : ℝ)) (b := 2))).exists_isMinOn
    ⟨(0, 1), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩ hf_cont
  have hp₀_lt := (negReflOne_bounds hp₀.1.1 (zero_lt_one.trans_le hp₀.2.1)).2.1
  refine ⟨Real.exp (-4) * f_gap p₀, mul_pos (Real.exp_pos _) (sub_pos.mpr hp₀_lt),
    ?_, fun s hs ↦ ?_⟩
  · let f_im1 : ℝ → ℝ := fun lam ↦ (negReflOne 1 lam).im
    have hslice1 : ContinuousOn f_im1 (Icc 1 2) := Complex.continuous_im.comp_continuousOn <|
      continuousOn_negReflOne_prod.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨trivial, zero_lt_one.trans_le hx.1⟩
    obtain ⟨lam₁, hlam₁, hlam₁_min⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn
      ⟨1, le_rfl, by norm_num⟩ hslice1
    have hc₁ : 0 < f_im1 lam₁ :=
      (negReflOne_bounds zero_le_one (zero_lt_one.trans_le hlam₁.1)).2.2 zero_lt_one
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos (-4)) hc₁) <|
      hIoc_lb (fun lam ↦ wDom lam * f_im1 lam) (Real.exp (-4) * f_im1 lam₁)
        (integrableOn_wDom_mul (measurable_negReflOne_re_im 1).2
          fun _ hl ↦ (negReflOne_bounds zero_le_one hl).1.2)
        (fun lam hl ↦ mul_nonneg (hw_nn lam) (negReflOne_bounds zero_le_one hl).1.2.1)
        fun lam hl ↦ mul_le_mul (hexp_le lam hl)
          (isMinOn_iff.mp hlam₁_min lam ⟨hl.1.le, hl.2⟩) hc₁.le (hw_nn _)
  · have hw_int := integrableOn_wDom_mul (measurable_negReflOne_re_im s).1
      fun _ hl ↦ (negReflOne_bounds hs.1 hl).1.1
    have hsub_eq : (fun lam ↦ wDom lam * f_gap (s, lam)) =
        fun lam ↦ wDom lam - wDom lam * (negReflOne s lam).re := by ext; dsimp [f_gap]; ring
    have h1 := hIoc_lb (fun lam ↦ wDom lam * f_gap (s, lam)) (Real.exp (-4) * f_gap p₀)
      (hsub_eq ▸ integrableOn_wDom.sub hw_int)
      (fun lam hl ↦ mul_nonneg (hw_nn lam) (sub_nonneg.mpr (negReflOne_bounds hs.1 hl).1.1.2))
      fun lam hl ↦ mul_le_mul (hexp_le lam hl)
        (isMinOn_iff.mp hp₀_min (s, lam) ⟨hs, ⟨hl.1.le, hl.2⟩⟩)
        (sub_nonneg.mpr hp₀_lt.le) (hw_nn lam)
    rw [hsub_eq, integral_sub integrableOn_wDom hw_int] at h1; linarith
private lemma exists_rho_and_dir_zOne :
    ∃ (ρ₀ : ℝ) (u : ℂ) (s₂ η₀ : ℝ), 0 < ρ₀ ∧ u ≠ 0 ∧ 1 < s₂ ∧ 0 < η₀ ∧
      ((zOne ρ₀ 1) * star u).re < 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, η₀ ≤ ((zOne ρ₀ s₂) * star u).re - ((zOne ρ₀ s) * star u).re := by
  have hw_nn (lam : ℝ) : 0 ≤ wDom lam := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  obtain ⟨Δ₀, hΔ₀_pos, hI_im1_pos, hre_gap⟩ := exists_halfSpace_gaps
  generalize hI_inf : (∫ lam in Ioi (0 : ℝ), wDom lam) = I_inf at hre_gap
  generalize hI_im1 : (∫ lam in Ioi (0 : ℝ), wDom lam * (negReflOne 1 lam).im) = I_im1
    at hI_im1_pos
  have hI_inf_ge : Δ₀ ≤ I_inf := by
    have hnn := setIntegral_nonneg (μ := volume) measurableSet_Ioi fun lam hl ↦
      mul_nonneg (hw_nn lam) (negReflOne_bounds le_rfl hl).1.1.1
    linarith [hre_gap 0 ⟨le_rfl, zero_le_one⟩]
  have hI_inf_pos : 0 < I_inf := hΔ₀_pos.trans_le hI_inf_ge
  let c_im : ℝ := I_im1 / 8; have hc_im_pos : 0 < c_im := div_pos hI_im1_pos (by norm_num)
  let k_im : ℝ := (I_inf + 1) / c_im; have hk_im_pos : 0 < k_im := div_pos (by linarith) hc_im_pos
  let ε_tail : ℝ := min (I_im1 / 4) (min (Δ₀ / (4 * k_im)) (Δ₀ / 16))
  have hε_pos : 0 < ε_tail := lt_min (div_pos hI_im1_pos (by norm_num))
    (lt_min (div_pos hΔ₀_pos (mul_pos (by norm_num) hk_im_pos)) (div_pos hΔ₀_pos (by norm_num)))
  have htend_tail : Tendsto (fun L : ℝ ↦ ∫ lam in Ioi (0 : ℝ), (Ioi L).indicator wDom lam)
      atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence wDom
      (Eventually.of_forall fun _ ↦ integrableOn_wDom.aestronglyMeasurable.indicator
        measurableSet_Ioi)
      (Eventually.of_forall fun L ↦ Eventually.of_forall fun lam ↦ ?_) integrableOn_wDom ?_
    · rw [Real.norm_eq_abs]; by_cases hL : lam ∈ Ioi L
      · rw [indicator_of_mem hL, abs_of_nonneg (hw_nn lam)]
      · rw [indicator_of_notMem hL, abs_zero]; exact hw_nn lam
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
      exact tendsto_const_nhds.congr' (by
        filter_upwards [Ioi_mem_atTop lam] with L hL
        rw [indicator_of_notMem (Set.notMem_Ioi.mpr hL.le)])
  obtain ⟨L, hL_ind, hL_pos⟩ :=
    ((htend_tail.eventually (Iic_mem_nhds hε_pos)).and (Ioi_mem_atTop (0 : ℝ))).exists
  have hL_tail : ∫ lam in Ioi L, wDom lam ≤ ε_tail := by
    rwa [← inter_eq_right.mpr (Ioi_subset_Ioi hL_pos.le),
      ← setIntegral_indicator measurableSet_Ioi]
  have h8I_pos : 0 < 8 * (I_inf + 1) := by linarith
  have hb_frac_pos : 0 < Δ₀ / (8 * (I_inf + 1)) := div_pos hΔ₀_pos h8I_pos
  let b_lim : ℝ := 1 - Δ₀ / (8 * (I_inf + 1)); let b_thresh : ℝ := max (1 / 2) b_lim
  have hb_lim_nn : 0 ≤ b_lim := sub_nonneg.mpr ((div_le_one h8I_pos).mpr (by linarith))
  have hJ_nhds : {x : ℝ | b_thresh ≤ j0 x} ∈ 𝓝 0 := by
    have hcont : ContinuousAt j0 0 := (Real.continuous_besselJ_int 0).continuousAt
    rw [ContinuousAt, show j0 0 = 1 by
      dsimp [j0]; rw [Real.besselJ_int_eq_integral]; simp [Real.pi_ne_zero]] at hcont
    exact hcont.eventually (Ici_mem_nhds (max_lt (by norm_num) (sub_lt_self _ hb_frac_pos)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hJ_nhds
  let ρ₀ : ℝ := δ / (2 * L); have hρ₀_pos : 0 < ρ₀ := div_pos hδ_pos (mul_pos two_pos hL_pos)
  have hJ_head : ∀ lam ∈ Ioc (0 : ℝ) L, b_thresh ≤ j0 (ρ₀ * lam) := fun lam hlam ↦ hδ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mul_pos hρ₀_pos hlam.1)]
    exact (mul_le_mul_of_nonneg_left hlam.2 hρ₀_pos.le).trans_lt (by
      rw [show (δ / (2 * L)) * L = δ / 2 by field_simp [hL_pos.ne']]; exact half_lt_self hδ_pos)
  let u : ℂ := (1 : ℂ) - (k_im : ℂ) * Complex.I
  have hu_ne : u ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [u] at this
  have hstar_re (z : ℂ) : (z * star u).re = z.re - k_im * z.im := by
    simp [u, Complex.mul_re]; ring
  have hre_upper : ∀ s ∈ Icc (0 : ℝ) 1, (zOne ρ₀ s).re ≤ ρ₀ ^ 3 * (I_inf - Δ₀) := fun s hs ↦ by
    rw [(zOne_re_im_eq ρ₀ s).1]
    have hbnd := (besselJ0_wDom_bounds (measurable_negReflOne_re_im s).1
      (fun _ hl ↦ (negReflOne_bounds hs.1 hl).1.1) hL_pos le_rfl fun lam hlam ↦
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_left _ _).trans (hJ_head lam hlam))).2
    exact mul_le_mul_of_nonneg_left (hbnd.trans (hre_gap s hs)) (pow_nonneg hρ₀_pos.le 3)
  have hz1_neg : ((zOne ρ₀ 1) * star u).re < 0 := by
    have hbnd := (besselJ0_wDom_bounds (measurable_negReflOne_re_im 1).2
      (fun _ hl ↦ (negReflOne_bounds zero_le_one hl).1.2) hL_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
      fun lam hlam ↦ (le_max_left _ _).trans (hJ_head lam hlam)).1
    rw [hI_im1] at hbnd
    have him1_ge : ρ₀ ^ 3 * c_im ≤ (zOne ρ₀ 1).im := (zOne_re_im_eq ρ₀ 1).2 ▸
      mul_le_mul_of_nonneg_left
        (by dsimp [c_im] at hbnd ⊢; linarith [hL_tail.trans (min_le_left _ _)])
        (pow_nonneg hρ₀_pos.le 3)
    have hkc : k_im * (ρ₀ ^ 3 * c_im) = ρ₀ ^ 3 * (I_inf + 1) := by
      dsimp [k_im]; field_simp [hc_im_pos.ne']
    rw [hstar_re]; nlinarith [mul_le_mul_of_nonneg_left him1_ge hk_im_pos.le,
      hre_upper 1 ⟨zero_le_one, le_rfl⟩, pow_pos hρ₀_pos 3]
  have hs_upper : ∀ s ∈ Icc (0 : ℝ) 1,
      ((zOne ρ₀ s) * star u).re ≤ ρ₀ ^ 3 * (I_inf - 3 * Δ₀ / 4) := fun s hs ↦ by
    have hbnd := (besselJ0_wDom_bounds (measurable_negReflOne_re_im s).2
      (fun _ hl ↦ (negReflOne_bounds hs.1 hl).1.2) hL_pos le_rfl fun lam hlam ↦
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ((le_max_left _ _).trans (hJ_head lam hlam))).1
    have hε2 := hL_tail.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [zero_mul, zero_sub] at hbnd
    have hims_ge : -(ρ₀ ^ 3 * (Δ₀ / (4 * k_im))) ≤ (zOne ρ₀ s).im := by
      rw [(zOne_re_im_eq ρ₀ s).2]
      linarith [mul_le_mul_of_nonneg_left ((neg_le_neg hε2).trans hbnd) (pow_nonneg hρ₀_pos.le 3)]
    have hkc : k_im * -(ρ₀ ^ 3 * (Δ₀ / (4 * k_im))) = -(ρ₀ ^ 3 * (Δ₀ / 4)) := by
      field_simp [hk_im_pos.ne']
    rw [hstar_re]; linarith [mul_le_mul_of_nonneg_left hims_ge hk_im_pos.le, hre_upper s hs]
  have hlim_ge : I_inf - Δ₀ / 4 ≤ ∫ lam in Ioi (0 : ℝ), wDom lam * j0 (ρ₀ * lam) := by
    have hbnd := (besselJ0_wDom_bounds (g := fun _ ↦ 1) aestronglyMeasurable_const
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hL_pos hb_lim_nn
      fun lam hlam ↦ (le_max_right _ _).trans (hJ_head lam hlam)).1
    simp only [mul_one, hI_inf] at hbnd
    have hε3 := hL_tail.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : I_inf - Δ₀ / 8 ≤ b_lim * I_inf := by
      dsimp [b_lim]; have : Δ₀ / (8 * (I_inf + 1)) * I_inf ≤ Δ₀ / 8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ h8I_pos (by norm_num)]; nlinarith
      linarith
    have h2 : b_lim * ∫ lam in Ioi L, wDom lam ≤ Δ₀ / 16 := by
      nlinarith [sub_le_self (1 : ℝ) hb_frac_pos.le,
        setIntegral_nonneg (μ := volume) (s := Ioi L) measurableSet_Ioi fun x _ ↦ hw_nn x]
    calc I_inf - Δ₀ / 4 = (I_inf - Δ₀ / 8) - Δ₀ / 16 - Δ₀ / 16 := by ring
      _ ≤ b_lim * I_inf - b_lim * (∫ lam in Ioi L, wDom lam) - ∫ lam in Ioi L, wDom lam :=
          sub_le_sub (sub_le_sub h1 h2) hε3
      _ = b_lim * (I_inf - ∫ lam in Ioi L, wDom lam) - ∫ lam in Ioi L, wDom lam := by ring
      _ ≤ ∫ lam in Ioi (0 : ℝ), wDom lam * j0 (ρ₀ * lam) := hbnd
  set L_re : ℝ := ρ₀ ^ 3 * ∫ lam in Ioi (0 : ℝ), wDom lam * j0 (ρ₀ * lam)
  have htend_star : Tendsto (fun K : ℕ ↦ ((zOne ρ₀ (K : ℝ)) * star u).re) atTop (𝓝 L_re) := by
    have hz := (Complex.continuous_re.continuousAt (x := (L_re : ℂ) * star u)).tendsto.comp
      ((tendsto_zOne_natCast ρ₀).mul_const (star u))
    rwa [hstar_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hz
  have hlim_gt : ρ₀ ^ 3 * (I_inf - Δ₀ / 2) < L_re :=
    mul_lt_mul_of_pos_left (by linarith) (pow_pos hρ₀_pos 3)
  obtain ⟨K, hK_val, hK_ge⟩ :=
    ((htend_star.eventually (Ioi_mem_nhds hlim_gt)).and (Ici_mem_atTop 2)).exists
  refine ⟨ρ₀, u, (K : ℝ), ρ₀ ^ 3 * (Δ₀ / 4), hρ₀_pos, hu_ne, by exact_mod_cast (by omega : 1 < K),
    mul_pos (pow_pos hρ₀_pos 3) (div_pos hΔ₀_pos (by norm_num)), hz1_neg,
    fun s hs ↦ by linarith [hs_upper s hs]⟩

/-! ### Section 3: Thin-layer perturbation (`n = 2`), IVT tie-breaking, and main counterexample -/

private abbrev cfgTwo (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (d₀ : ℝ) (hd₀ : 0 < d₀) : FDEMDevice :=
  { n := 2, hn := Nat.zero_lt_two, mρ := 1, mh := 1, mω := 1, d := fun _ ↦ d₀, hd := fun _ ↦ hd₀,
    μ₀ := vacuumPermeability, hμ₀ := vacuumPermeability_pos, ρ := fun _ ↦ ρ₀, hρ := fun _ ↦ hρ₀,
    h := fun _ ↦ 1, hh := fun _ ↦ zero_lt_one, ω := fun _ ↦ 1, hω := fun _ ↦ zero_lt_one }
private def vecTwoLim (ρ₀ : ℝ) (d₀ : {d : ℝ // 0 ≤ d}) (σ : Fin 2 → ℝ) :
    Fin 2 × Fin 1 × Fin 1 × Fin 1 → ℂ :=
  fun ⟨ν, _, _, _⟩ ↦ fdemSingleGen 2 Nat.zero_lt_two (fun _ ↦ d₀.1) vacuumPermeability ν σ
    (fun _ ↦ vacuumPermeability) 1 1 ρ₀
private lemma continuous_complexEuclidNormSq_pi {ι : Type*} [Fintype ι] :
    Continuous (complexEuclidNormSq : (ι → ℂ) → ℝ) := by
  rw [show (complexEuclidNormSq : (ι → ℂ) → ℝ) = fun v ↦ ∑ p, ‖v p‖ ^ 2 from
    funext complexEuclidNormSq_eq_sum_norm_sq]
  exact continuous_finsetSum _ fun p _ ↦ ((continuous_apply p).norm).pow 2
private lemma cosh_ne_zero_of_re_pos' {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 := fun h0 ↦ by
  have h1 := Complex.cosh_add_sinh z; have h2 := Complex.cosh_sub_sinh z
  rw [h0, zero_add] at h1; rw [h0, zero_sub] at h2
  have hn := congrArg norm (h2.symm.trans (neg_inj.mpr h1))
  rw [norm_neg, Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hn
  linarith [Real.exp_injective hn]
private lemma two_zero_thickness (σ : Fin 2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    surfAdmLayer 2 (fun _ ↦ (0 : ℝ)) σ (fun _ ↦ vacuumPermeability) 1 lam ⟨0, Nat.zero_lt_two⟩ =
      charAdmLayer (σ 1) vacuumPermeability 1 lam ∧
    reflFactorGen 2 Nat.zero_lt_two (fun _ ↦ (0 : ℝ)) vacuumPermeability σ
      (fun _ ↦ vacuumPermeability) 1 lam =
    reflFactorGen 1 Nat.zero_lt_one Fin.elim0 vacuumPermeability (fun _ ↦ σ 1)
      (fun _ ↦ vacuumPermeability) 1 lam := by
  have hs : surfAdmLayer 2 (fun _ ↦ (0 : ℝ)) σ (fun _ ↦ vacuumPermeability) 1 lam
      ⟨0, Nat.zero_lt_two⟩ = charAdmLayer (σ 1) vacuumPermeability 1 lam := by
    rw [surfAdmLayer_step _ _ _ _ _ (k := ⟨0, Nat.zero_lt_two⟩) (by norm_num)]
    change surfAdmStep 0 (σ 0) vacuumPermeability 1 lam
      (surfAdmLayer 2 _ _ _ _ _ ⟨1, by norm_num⟩) = _
    rw [surfAdmLayer_last _ _ _ _ _ (k := ⟨1, by norm_num⟩) (by dsimp; omega), surfAdmStep_def]
    dsimp only; simp only [Complex.ofReal_zero, zero_mul, Complex.tanh_zero, mul_zero, add_zero]
    exact mul_div_cancel₀ _ (div_ne_zero (propConst_ne_zero (Or.inl hlam)) (mul_ne_zero
      Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_pos vacuumPermeability_pos zero_lt_one).ne')))
  exact ⟨hs, by rw [reflFactorGen_def, reflFactorGen_def, hs,
    surfAdmLayer_last Fin.elim0 _ _ _ _ (k := ⟨0, Nat.zero_lt_one⟩) (by dsimp; omega)]⟩
private lemma vecTwoLim_zero (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (σ : Fin 2 → ℝ) :
    vecTwoLim ρ₀ ⟨0, le_rfl⟩ σ = fdemVec (cfgTwo ρ₀ hρ₀ 1 zero_lt_one) (fun _ ↦ σ 1) := by
  ext ⟨ν, t, l, s⟩; rw [vecTwoLim, fdemVec_apply, fdemSingleGen_def, fdemSingleGen_def]
  dsimp only [cfgTwo]; refine congrArg (-((ρ₀ : ℂ) ^ (3 - ν.1)) * ·)
    (MeasureTheory.hankelTransform_congr_ae ?_ ρ₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  rw [(two_zero_thickness σ hlam).2, reflFactorGen_two_const Nat.zero_lt_two Nat.zero_lt_one
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) vacuumPermeability_pos (σ 1) zero_lt_one hlam]
private lemma continuous_vecTwoLim (ρ₀ : ℝ) :
    Continuous (fun p : {d : ℝ // 0 ≤ d} × (Fin 2 → ℝ) ↦ vecTwoLim ρ₀ p.1 p.2) := by
  let P := {d : ℝ // 0 ≤ d} × (Fin 2 → ℝ)
  set μ₀ := vacuumPermeability; have hμ₀ : 0 < μ₀ := vacuumPermeability_pos
  let R2 (p : P) (lam : ℝ) : ℂ :=
    reflFactorGen 2 Nat.zero_lt_two (fun _ ↦ p.1.1) μ₀ p.2 (fun _ ↦ μ₀) 1 lam
  refine continuous_pi fun ⟨ν, t, l, s⟩ ↦ ?_
  rw [show (fun p : P ↦ vecTwoLim ρ₀ p.1 p.2 ⟨ν, t, l, s⟩) = fun p ↦ -((ρ₀ : ℂ) ^ (3 - ν.1)) *
      ∫ lam in Ioi (0 : ℝ), ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * 1 * lam) : ℝ) : ℂ) *
        R2 p lam * (Real.besselJ (ν.1 : ℤ) (lam * ρ₀) : ℂ) * (lam : ℂ) by
    ext p; rw [vecTwoLim, fdemSingleGen_def, MeasureTheory.hankelTransform_def]]
  refine Continuous.mul continuous_const <| MeasureTheory.continuous_of_dominated
    (bound := fun lam : ℝ ↦ lam ^ (2 - ν.1) * Real.exp (-2 * 1 * lam)) ?_ ?_ ?_ ?_
  · intro p; rcases eq_or_lt_of_le p.1.2 with hd0 | hd_pos
    · refine (integrableOn_fdemIntegrand Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i) hμ₀
        (fun _ ↦ p.2 1) (fun _ ↦ μ₀) (fun _ ↦ hμ₀) ν zero_lt_one zero_lt_one ρ₀
        ).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      dsimp only [R2]; rw [← hd0, (two_zero_thickness p.2 hlam).2]
    · exact (integrableOn_fdemIntegrand Nat.zero_lt_two (fun _ ↦ p.1.1) (fun _ ↦ hd_pos) hμ₀ p.2
        (fun _ ↦ μ₀) (fun _ ↦ hμ₀) ν zero_lt_one zero_lt_one ρ₀).aestronglyMeasurable
  · intro p; filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hR_le : ‖R2 p lam‖ ≤ 1 := by
      dsimp only [R2]; rcases eq_or_lt_of_le p.1.2 with hd0 | hd_pos
      · rw [← hd0, (two_zero_thickness p.2 hlam).2]
        exact norm_reflFactorGen_le_one Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i) hμ₀
          (fun _ ↦ p.2 1) (fun _ ↦ μ₀) (fun _ ↦ hμ₀) zero_lt_one hlam
      · exact norm_reflFactorGen_le_one Nat.zero_lt_two (fun _ ↦ p.1.1) (fun _ ↦ hd_pos) hμ₀
          p.2 (fun _ ↦ μ₀) (fun _ ↦ hμ₀) zero_lt_one hlam
    have hJ_le := Real.abs_besselJ_int_le_one (ν.1 : ℤ) (lam * ρ₀)
    have hpow : lam ^ (1 - ν.1) * lam = lam ^ (2 - ν.1) := by
      have := Nat.lt_succ_iff.mp ν.2; rw [← pow_succ, show (1 - ν.1) + 1 = 2 - ν.1 by omega]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    rw [show lam ^ (1 - ν.1) * Real.exp (-2 * 1 * lam) * ‖R2 p lam‖ *
          |Real.besselJ (ν.1 : ℤ) (lam * ρ₀)| * lam =
        (lam ^ (2 - ν.1) * Real.exp (-2 * 1 * lam)) *
          (‖R2 p lam‖ * |Real.besselJ (ν.1 : ℤ) (lam * ρ₀)|) by rw [← hpow]; ring]
    exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hlam.le _) (Real.exp_pos _).le)
      (by nlinarith [abs_nonneg (Real.besselJ (ν.1 : ℤ) (lam * ρ₀))])
  · exact (integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1) two_pos).congr_fun
      (fun lam _ ↦ by ring_nf) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    let u (i : Fin 2) (p : P) : ℂ := propConst (p.2 i) μ₀ 1 lam
    let n (i : Fin 2) (p : P) : ℂ := charAdmLayer (p.2 i) μ₀ 1 lam
    let th (p : P) : ℂ := Complex.tanh ((p.1.1 : ℂ) * u 0 p)
    have hu (i) : Continuous (u i) := (continuousOn_propConst μ₀ 1).comp_continuous
      (show Continuous fun p : P ↦ (p.2 i, lam) from
        ((continuous_apply i).comp continuous_snd).prodMk continuous_const) fun _ ↦ Or.inl hlam
    have hn (i) : Continuous (n i) := (hu i).div_const _
    have harg : Continuous (fun p : P ↦ (p.1.1 : ℂ) * u 0 p) :=
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (hu 0)
    have htanh : Continuous th := by
      rw [show th = fun p : P ↦ Complex.sinh ((p.1.1 : ℂ) * u 0 p) /
          Complex.cosh ((p.1.1 : ℂ) * u 0 p) by ext p; exact Complex.tanh_eq_sinh_div_cosh _]
      refine (Complex.continuous_sinh.comp harg).div (Complex.continuous_cosh.comp harg)
        fun p ↦ ?_
      rcases eq_or_lt_of_le p.1.2 with hd0 | hd_pos
      · simp [← hd0]
      · refine cosh_ne_zero_of_re_pos' ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_pos hd_pos (propConst_re_pos_and_abs_im_le (Or.inl hlam)).1
    have hy0 : Continuous (fun p : P ↦
        surfAdmLayer 2 (fun _ ↦ p.1.1) p.2 (fun _ ↦ μ₀) 1 lam ⟨0, Nat.zero_lt_two⟩) := by
      rw [show (fun p : P ↦
            surfAdmLayer 2 (fun _ ↦ p.1.1) p.2 (fun _ ↦ μ₀) 1 lam ⟨0, Nat.zero_lt_two⟩) =
          fun p ↦ n 0 p * ((n 1 p + n 0 p * th p) / (n 0 p + n 1 p * th p)) by
        ext p; rw [surfAdmLayer_step _ _ _ _ _ (k := ⟨0, Nat.zero_lt_two⟩) (by norm_num)]
        change surfAdmStep p.1.1 (p.2 0) μ₀ 1 lam (surfAdmLayer 2 _ _ _ _ _ ⟨1, by norm_num⟩) = _
        rw [surfAdmLayer_last _ _ _ _ _ (k := ⟨1, by norm_num⟩) (by dsimp; omega),
          surfAdmStep_def]; rfl]
      refine (hn 0).mul (((hn 1).add ((hn 0).mul htanh)).div
        ((hn 0).add ((hn 1).mul htanh)) fun p ↦ ?_)
      rcases eq_or_lt_of_le p.1.2 with hd0 | hd_pos
      · dsimp [n, th]; simp only [← hd0, Complex.ofReal_zero, zero_mul, Complex.tanh_zero,
          mul_zero, add_zero]
        exact div_ne_zero (propConst_ne_zero (Or.inl hlam)) (mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.mpr (mul_pos hμ₀ zero_lt_one).ne'))
      · have hl1 := re_I_mul_omega_mul_surfAdmLayer_pos Fin.elim0 (fun i ↦ Fin.elim0 i)
          (fun _ : Fin 1 ↦ p.2 1) (fun _ : Fin 1 ↦ μ₀) (fun _ ↦ hμ₀)
          zero_lt_one (Or.inl hlam) ⟨0, Nat.zero_lt_one⟩
        rw [surfAdmLayer_last Fin.elim0 _ _ _ _ (k := ⟨0, Nat.zero_lt_one⟩)
          (by dsimp; omega)] at hl1
        exact (re_I_mul_omega_mul_surfAdmStep_pos hd_pos hμ₀ zero_lt_one (Or.inl hlam) hl1).1
    have hR_cont : Continuous fun p : P ↦ R2 p lam := by
      refine (continuous_const.sub hy0).div (continuous_const.add hy0) fun p ↦ ?_
      rcases eq_or_lt_of_le p.1.2 with hd0 | hd_pos
      · rw [← hd0, (two_zero_thickness p.2 hlam).1,
          ← surfAdmLayer_last Fin.elim0 (fun _ : Fin 1 ↦ p.2 1) (fun _ ↦ μ₀)
            1 lam (k := ⟨0, Nat.zero_lt_one⟩) (by dsimp; omega)]
        exact denom_reflFactorGen_ne_zero Nat.zero_lt_one Fin.elim0 (fun i ↦ Fin.elim0 i) hμ₀
          (fun _ ↦ p.2 1) (fun _ ↦ μ₀) (fun _ ↦ hμ₀) zero_lt_one (Or.inl hlam)
      · exact denom_reflFactorGen_ne_zero Nat.zero_lt_two (fun _ ↦ p.1.1) (fun _ ↦ hd_pos) hμ₀
          p.2 (fun _ ↦ μ₀) (fun _ ↦ hμ₀) zero_lt_one (Or.inl hlam)
    exact ((continuous_const.mul hR_cont).mul continuous_const).mul continuous_const
private lemma complexEuclidNormSq_sub_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (p₀ : ι) (R_b : ℝ) (u : ℂ) :
    let b : ι → ℂ := fun p ↦ if p = p₀ then (R_b : ℂ) * u else 0
    complexEuclidNormSq (v - b) =
      complexEuclidNormSq v - 2 * R_b * ((v p₀) * star u).re + complexEuclidNormSq b := by
  intro b; simp only [complexEuclidNormSq_def, Pi.sub_apply]
  have hterm (p : ι) : Complex.normSq (v p - b p) = Complex.normSq (v p) -
      (if p = p₀ then 2 * R_b * ((v p₀) * star u).re else 0) + Complex.normSq (b p) := by
    dsimp only [b]; split_ifs with hp
    · subst hp; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.im_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
private lemma exists_tied_col_min_two_layer :
    ∃ (cfg : FDEMDevice) (bδ : MeasIdx cfg → ℂ) (β : ℝ) (σ_A σ_B : Fin cfg.n → ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧ bδ ≠ 0 ∧ 0 < β ∧
      σ_A ∈ nonnegCone (Fin cfg.n) ∧ σ_B ∈ nonnegCone (Fin cfg.n) ∧ σ_A ≠ σ_B ∧
      (∀ σ ∈ nonnegCone (Fin cfg.n), colObj cfg bδ β σ_A ≤ colObj cfg bδ β σ) ∧
      (∀ σ ∈ nonnegCone (Fin cfg.n), colObj cfg bδ β σ_B ≤ colObj cfg bδ β σ) := by
  obtain ⟨ρ₀, u, s₂, η₀, hρ₀_pos, hu_ne, hs₂_gt, hη₀_pos, hz1_neg, hs₂_gap⟩ :=
    exists_rho_and_dir_zOne; let cfg₁ := cfgTwo ρ₀ hρ₀_pos 1 zero_lt_one
  let vec1 : ℝ → Fin 2 × Fin 1 × Fin 1 × Fin 1 → ℂ := fun s ↦ fdemVec cfg₁ (fun _ ↦ s)
  have hvec1_p0 (s : ℝ) : vec1 s (0, 0, 0, 0) = zOne ρ₀ s :=
    fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) vacuumPermeability_pos 0 s 1 1 ρ₀ zero_lt_one
  obtain ⟨M_vec, _, hM_vec⟩ := exists_complexFrobeniusNormSq_fdemDataMat_le cfg₁ 1
  have hvec1_bdd (s : ℝ) : complexEuclidNormSq (vec1 s) ≤ M_vec := by
    have h := hM_vec (Matrix.of fun _ _ ↦ s)
    rwa [complexFrobeniusNormSq_eq_sum_complexEuclidNormSq_matCol, Fin.sum_univ_one] at h
  let R_b : ℝ := max 1 (M_vec / η₀ + 1)
  have hR_b_pos : 0 < R_b := zero_lt_one.trans_le (le_max_left _ _)
  let bδ : Fin 2 × Fin 1 × Fin 1 × Fin 1 → ℂ :=
    fun p ↦ if p = (0, 0, 0, 0) then (R_b : ℂ) * u else 0
  have hbδ_ne : bδ ≠ 0 := fun h0 ↦ by
    have hp := congrFun h0 (0, 0, 0, 0)
    simp only [bδ, ite_true, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hp
    exact hp.elim hR_b_pos.ne' hu_ne
  let D₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * complexEuclidNormSq (vec1 s - bδ)
  have hD₁_cont : Continuous D₁ := continuous_const.mul (continuous_complexEuclidNormSq_pi.comp
    (((continuous_fdemVec cfg₁).comp (continuous_pi fun _ ↦ continuous_id)).sub continuous_const))
  have hD₁_zero : D₁ 0 = (1 / 2 : ℝ) * complexEuclidNormSq bδ := by
    dsimp [D₁]; rw [show vec1 0 = 0 from fdemVec_zero cfg₁, zero_sub, complexEuclidNormSq_def,
      complexEuclidNormSq_def]; simp [Complex.normSq_neg]
  have hD₁_eq (s : ℝ) : D₁ s =
      (1 / 2 : ℝ) * complexEuclidNormSq (vec1 s) - R_b * ((zOne ρ₀ s) * star u).re + D₁ 0 := by
    have hexp := complexEuclidNormSq_sub_ite (vec1 s) (0, 0, 0, 0) R_b u
    rw [hvec1_p0] at hexp; change (1 / 2 : ℝ) * complexEuclidNormSq (vec1 s - bδ) = _
    rw [hexp, hD₁_zero]; ring
  set gap₁ : ℝ := R_b * -((zOne ρ₀ 1) * star u).re
  have hgap₁_pos : 0 < gap₁ := mul_pos hR_b_pos (neg_pos.mpr hz1_neg)
  have hD₁_one_ge : D₁ 0 + gap₁ ≤ D₁ 1 := by
    rw [hD₁_eq 1]; dsimp [gap₁]; linarith [complexEuclidNormSq_nonneg (vec1 1)]
  have hD₁_s2_le : ∀ s ∈ Icc (0 : ℝ) 1, D₁ s₂ + η₀ ≤ D₁ s := fun s hs ↦ by
    have hRb_mul := mul_le_mul_of_nonneg_right (le_max_right 1 (M_vec / η₀ + 1)) hη₀_pos.le
    rw [add_mul, div_mul_cancel₀ _ hη₀_pos.ne', one_mul] at hRb_mul; rw [hD₁_eq s, hD₁_eq s₂]
    nlinarith [complexEuclidNormSq_nonneg (vec1 s), hvec1_bdd s₂, hs₂_gap s hs]
  have hs₂_pos : 0 < s₂ := zero_lt_one.trans hs₂_gt
  let β_small : ℝ := η₀ / (2 * s₂ ^ 2); have hβ_small_pos : 0 < β_small := by positivity
  let β_large : ℝ := complexEuclidNormSq bδ + 2 + β_small
  have hβ_le : β_small ≤ β_large := by dsimp [β_large]; linarith [complexEuclidNormSq_nonneg bδ]
  have hD₁0_nn : 0 ≤ D₁ 0 := hD₁_zero ▸ mul_nonneg (by norm_num) (complexEuclidNormSq_nonneg _)
  let R_box : ℝ := Real.sqrt (2 * (D₁ 0 + 2) / β_small) + 2 * s₂ + 1
  have hR_box_pos : 0 < R_box := by
    dsimp [R_box]; linarith [Real.sqrt_nonneg (2 * (D₁ 0 + 2) / β_small)]
  have hR_box_pen : D₁ 0 + 2 ≤ (β_small / 2) * R_box ^ 2 := by
    have h1 : Real.sqrt (2 * (D₁ 0 + 2) / β_small) ≤ R_box := by dsimp [R_box]; linarith
    have h2 := mul_le_mul_of_nonneg_left
      ((Real.sq_sqrt (div_nonneg (by linarith) hβ_small_pos.le)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)) (half_pos hβ_small_pos).le
    rwa [show (β_small / 2) * (2 * (D₁ 0 + 2) / β_small) = D₁ 0 + 2 by
      field_simp [hβ_small_pos.ne']] at h2
  let σ_s₂ : Fin 2 → ℝ := fun _ ↦ s₂; have hσ_s₂_norm : euclidNormSq σ_s₂ = 2 * s₂ ^ 2 := by
    rw [euclidNormSq_def, Fin.sum_univ_two]; dsimp [σ_s₂]; ring
  have hσ_s₂_box : euclidNormSq σ_s₂ ≤ R_box ^ 2 := by
    rw [hσ_s₂_norm]; have : 2 * s₂ ≤ R_box := by
      dsimp [R_box]; linarith [Real.sqrt_nonneg (2 * (D₁ 0 + 2) / β_small)]
    nlinarith
  let K_box : Set (Fin 2 → ℝ) := {σ | σ ∈ nonnegCone (Fin 2) ∧ euclidNormSq σ ≤ R_box ^ 2}
  have heuc_cont : Continuous (euclidNormSq : (Fin 2 → ℝ) → ℝ) := by
    rw [show (euclidNormSq : (Fin 2 → ℝ) → ℝ) = fun σ ↦ ∑ i, σ i ^ 2 from funext euclidNormSq_def]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2
  have hK_compact : IsCompact K_box := by
    refine (isCompact_univ_pi fun _ : Fin 2 ↦
      isCompact_Icc (a := 0) (b := R_box)).of_isClosed_subset
      ((isClosed_nonnegCone (Fin 2)).inter (isClosed_le heuc_cont continuous_const))
      fun σ ⟨hcone, hsq⟩ i _ ↦ ⟨hcone i, ?_⟩
    have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j)) (Finset.mem_univ i)).trans
      (euclidNormSq_def σ ▸ hsq)
    nlinarith [hcone i, hR_box_pos]
  let err (d₀ : {d : ℝ // 0 ≤ d}) (σ : Fin 2 → ℝ) : ℝ :=
    |(1 / 2 : ℝ) * complexEuclidNormSq (vecTwoLim ρ₀ d₀ σ - bδ) - D₁ (σ 1)|
  have herr_cont : Continuous (fun p : {d : ℝ // 0 ≤ d} × (Fin 2 → ℝ) ↦ err p.1 p.2) :=
    ((continuous_const.mul (continuous_complexEuclidNormSq_pi.comp
      ((continuous_vecTwoLim ρ₀).sub continuous_const))).sub
      (hD₁_cont.comp ((continuous_apply 1).comp continuous_snd))).abs
  set ε_g : ℝ := min (gap₁ / 2) (η₀ / 4)
  have hε_g_pos : 0 < ε_g := lt_min (half_pos hgap₁_pos) (div_pos hη₀_pos (by norm_num))
  have hex_d : ∃ k : ℕ, ∀ σ ∈ K_box, err ⟨1 / ((k : ℝ) + 1), by positivity⟩ σ < ε_g := by
    by_contra hno; push Not at hno; choose σk hσk_mem hσk_ge using hno
    obtain ⟨σstar, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hσk_mem
    have hd_lim : Tendsto (fun r : ℕ ↦ (⟨1 / ((φ r : ℝ) + 1), by positivity⟩ : {d : ℝ // 0 ≤ d}))
        atTop (𝓝 ⟨0, le_rfl⟩) := tendsto_subtype_rng.mpr <| tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have herr_lim := (herr_cont.continuousAt (x := (⟨0, le_rfl⟩, σstar))).tendsto.comp
      (hd_lim.prodMk_nhds hφ_lim)
    rw [show err ⟨0, le_rfl⟩ σstar = 0 by
      dsimp [err, D₁, vec1]; rw [vecTwoLim_zero ρ₀ hρ₀_pos σstar, sub_self, abs_zero]] at herr_lim
    exact not_le_of_gt hε_g_pos (ge_of_tendsto' herr_lim fun r ↦ hσk_ge (φ r))
  obtain ⟨k₀, hk₀⟩ := hex_d; let d₀ : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hd₀_pos : 0 < d₀ := by positivity
  let cfg := cfgTwo ρ₀ hρ₀_pos d₀ hd₀_pos
  have hcfg_approx : ∀ σ ∈ K_box,
      |(1 / 2 : ℝ) * complexEuclidNormSq (fdemVec cfg σ - bδ) - D₁ (σ 1)| < ε_g := fun σ hσ ↦ by
    rw [show fdemVec cfg σ = vecTwoLim ρ₀ ⟨d₀, hd₀_pos.le⟩ σ by ext ⟨ν, t, l, s⟩; rfl]
    exact hk₀ σ hσ
  have hΦ_cont (β : ℝ) : Continuous (colObj cfg bδ β) :=
    (continuous_const.mul (continuous_complexEuclidNormSq_pi.comp
      ((continuous_fdemVec cfg).sub continuous_const))).add (continuous_const.mul heuc_cont)
  have hΦ_zero (β : ℝ) : colObj cfg bδ β 0 = D₁ 0 := by
    dsimp [colObj]; rw [fdemVec_zero cfg, euclidNormSq_zero, mul_zero, add_zero, hD₁_zero]
    simp [Complex.normSq_neg, complexEuclidNormSq_def]; rfl
  have hΦ_s2 (β : ℝ) : colObj cfg bδ β σ_s₂ = D₁ s₂ + β * s₂ ^ 2 := by
    have hvec_eq : fdemVec cfg σ_s₂ = vec1 s₂ := by
      ext ⟨ν, t, l, s⟩; dsimp only [vec1]; rw [fdemVec_apply, fdemVec_apply]
      dsimp only [cfg, cfg₁, cfgTwo, σ_s₂]
      rw [fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ d₀) (fun _ ↦ hd₀_pos)
        vacuumPermeability_pos ν s₂ 1 1 ρ₀ zero_lt_one,
        fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          vacuumPermeability_pos ν s₂ 1 1 ρ₀ zero_lt_one]
    dsimp [colObj, D₁]; rw [hvec_eq, hσ_s₂_norm]; ring
  let AK : Set (Fin 2 → ℝ) := {σ ∈ K_box | σ 1 ≤ 1}
  let BK : Set (Fin 2 → ℝ) := {σ ∈ K_box | 1 ≤ σ 1}
  have hAK_compact : IsCompact AK :=
    hK_compact.inter_right (isClosed_le (continuous_apply 1) continuous_const)
  have hBK_compact : IsCompact BK :=
    hK_compact.inter_right (isClosed_le continuous_const (continuous_apply 1))
  have h0_AK : (0 : Fin 2 → ℝ) ∈ AK :=
    ⟨⟨zero_mem_nonnegCone _, by rw [euclidNormSq_zero]; exact sq_nonneg R_box⟩, zero_le_one⟩
  have hs2_BK : σ_s₂ ∈ BK := ⟨⟨fun _ ↦ hs₂_pos.le, hσ_s₂_box⟩, hs₂_gt.le⟩
  choose chA hchA_mem hchA_min using fun β ↦
    hAK_compact.exists_isMinOn ⟨0, h0_AK⟩ (hΦ_cont β).continuousOn
  choose chB hchB_mem hchB_min using fun β ↦
    hBK_compact.exists_isMinOn ⟨σ_s₂, hs2_BK⟩ (hΦ_cont β).continuousOn
  let mA (β : ℝ) := colObj cfg bδ β (chA β); let mB (β : ℝ) := colObj cfg bδ β (chB β)
  have hR21 : 0 < R_box ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one
  have hm_lip (S : Set (Fin 2 → ℝ)) (hsub : S ⊆ K_box) (ch : ℝ → Fin 2 → ℝ) (hmem : ∀ β, ch β ∈ S)
      (hmin : ∀ β, IsMinOn (colObj cfg bδ β) S (ch β)) :
      Continuous (fun β ↦ colObj cfg bδ β (ch β)) := by
    rw [Metric.continuous_iff]; intro β₁ ε hε
    refine ⟨ε / (R_box ^ 2 + 1), div_pos hε hR21, fun β₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiff : ∀ σ ∈ K_box,
        |colObj cfg bδ β₁ σ - colObj cfg bδ β₂ σ| ≤ (R_box ^ 2 / 2) * |β₁ - β₂| := fun σ hσ ↦ by
      rw [show colObj cfg bδ β₁ σ - colObj cfg bδ β₂ σ = ((β₁ - β₂) / 2) * euclidNormSq σ by
          dsimp [colObj]; ring,
        abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_nonneg (euclidNormSq_nonneg σ), div_mul_eq_mul_div, mul_comm]
      linarith [mul_le_mul_of_nonneg_right hσ.2 (abs_nonneg (β₁ - β₂))]
    have hle : |colObj cfg bδ β₂ (ch β₂) - colObj cfg bδ β₁ (ch β₁)| ≤
        (R_box ^ 2 / 2) * |β₂ - β₁| := by
      rw [abs_sub_comm β₂ β₁, abs_le]; constructor <;>
        linarith [isMinOn_iff.mp (hmin β₁) _ (hmem β₂), isMinOn_iff.mp (hmin β₂) _ (hmem β₁),
          (abs_le.mp (hdiff (ch β₂) (hsub (hmem β₂)))).2,
          (abs_le.mp (hdiff (ch β₁) (hsub (hmem β₁)))).1]
    have hm := mul_lt_mul_of_pos_left hdist hR21; rw [mul_div_cancel₀ _ hR21.ne'] at hm
    exact hle.trans_lt (by nlinarith [abs_nonneg (β₂ - β₁), sq_nonneg R_box])
  have hmA_cont : Continuous mA := hm_lip AK (fun _ h ↦ h.1) chA hchA_mem hchA_min
  have hmB_cont : Continuous mB := hm_lip BK (fun _ h ↦ h.1) chB hchB_mem hchB_min
  have hsmall_lt : mB β_small < mA β_small := by
    have hmB_le : mB β_small ≤ D₁ s₂ + η₀ / 2 := (hchB_min β_small hs2_BK).trans_eq
      (by rw [hΦ_s2]; dsimp [β_small]; field_simp [hs₂_pos.ne'])
    obtain ⟨hσ₀_box, hσ₀_le1⟩ := hchA_mem β_small
    have happr := (abs_lt.mp (hcfg_approx (chA β_small) hσ₀_box)).1
    have hpen_nn := mul_nonneg (half_pos hβ_small_pos).le (euclidNormSq_nonneg (chA β_small))
    dsimp [mA, colObj] at happr ⊢
    linarith [hD₁_s2_le (chA β_small 1) ⟨hσ₀_box.1 1, hσ₀_le1⟩, min_le_right (gap₁ / 2) (η₀ / 4)]
  have hlarge_lt : mA β_large < mB β_large := by
    have hmA_le : mA β_large ≤ D₁ 0 := (hchA_min β_large h0_AK).trans_eq (hΦ_zero β_large)
    have hσ₁_ge1 := (hchB_mem β_large).2
    have heuc_ge1 : 1 ≤ euclidNormSq (chB β_large) := by
      have : (chB β_large 1) ^ 2 ≤ euclidNormSq (chB β_large) :=
        euclidNormSq_def (chB β_large) ▸
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (chB β_large j)) (Finset.mem_univ 1)
      nlinarith
    have hdata_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (complexEuclidNormSq_nonneg (fdemVec cfg (chB β_large) - bδ))
    dsimp [mB, colObj, β_large] at hD₁_zero ⊢; nlinarith [hβ_small_pos]
  have h0_iv : (0 : ℝ) ∈ Icc ((mA - mB) β_large) ((mA - mB) β_small) :=
    ⟨by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨βstar, hβstar_mem, hβstar_eq⟩ :=
    intermediate_value_Icc' hβ_le (hmA_cont.sub hmB_cont).continuousOn h0_iv
  have hm_eq : mA βstar = mB βstar := sub_eq_zero.mp hβstar_eq
  have hβstar_pos : 0 < βstar := lt_of_lt_of_le hβ_small_pos hβstar_mem.1
  obtain ⟨hA_box, hA_le1⟩ := hchA_mem βstar; obtain ⟨hB_box, hB_ge1⟩ := hchB_mem βstar
  have hmA_le_D0 : mA βstar ≤ D₁ 0 := (hchA_min βstar h0_AK).trans_eq (hΦ_zero βstar)
  have hAB_ne : chA βstar ≠ chB βstar := fun heq ↦ by
    have h1_eq : chA βstar 1 = 1 := le_antisymm hA_le1 (heq ▸ hB_ge1)
    have happr := (abs_lt.mp (hcfg_approx (chA βstar) hA_box)).1
    have hpen_nn := mul_nonneg (half_pos hβstar_pos).le (euclidNormSq_nonneg (chA βstar))
    rw [h1_eq] at happr; dsimp [mA, colObj] at hmA_le_D0 happr
    linarith [min_le_left (gap₁ / 2) (η₀ / 4)]
  have hglobal : ∀ σ ∈ nonnegCone (Fin 2), mA βstar ≤ colObj cfg bδ βstar σ := fun σ hσ ↦ by
    by_cases hbox : euclidNormSq σ ≤ R_box ^ 2
    · rcases le_total (σ 1) 1 with hle | hge
      · exact hchA_min βstar ⟨⟨hσ, hbox⟩, hle⟩
      · rw [hm_eq]; exact hchB_min βstar ⟨⟨hσ, hbox⟩, hge⟩
    · push Not at hbox
      have hdata_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (complexEuclidNormSq_nonneg (fdemVec cfg σ - bδ))
      have hpen_ge : (β_small / 2) * R_box ^ 2 ≤ (βstar / 2) * euclidNormSq σ :=
        mul_le_mul (by linarith [hβstar_mem.1]) hbox.le (sq_nonneg _) (half_pos hβstar_pos).le
      dsimp [colObj]; linarith
  exact ⟨cfg, bδ, βstar, chA βstar, chB βstar, rfl, rfl, hbδ_ne, hβstar_pos, hA_box.1, hB_box.1,
    hAB_ne, fun σ hσ ↦ hglobal σ hσ, fun σ hσ ↦ hm_eq.symm.trans_le (hglobal σ hσ)⟩

/-- **Counterexample to full-sequence convergence of exact alternating minimization**: there
exists a multi-layer physical `FDEMDevice` (`cfg.n = 2`, `cfg.μ₀ = vacuumPermeability`) such that
for every horizontal sounding count `0 < N`, there exist nonzero data `Bδ ≠ 0`, regularization
weight `0 < γ`, exponent `q ∈ Ioc (0 : ℝ) 2`, penalty `0 < β`, and an exact alternating
minimization sequence `IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq` with distinct cluster points that
fails to converge as a full sequence as `k → ∞`. -/
theorem erratum_altMin_not_tendsto :
    ∃ cfg : FDEMDevice, cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      ∀ (N : ℕ), 0 < N →
        ∃ (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q β : ℝ)
          (Sseq Ξseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ),
          Bδ ≠ 0 ∧ 0 < γ ∧ q ∈ Ioc (0 : ℝ) 2 ∧ 0 < β ∧
          IsAltMinSeq cfg N Bδ γ q β Sseq Ξseq ∧
          ¬ ∃ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
            Tendsto (fun k ↦ (Sseq k, Ξseq k)) atTop (𝓝 (Sstar, Ξstar)) := by
  obtain ⟨cfg, bδ, β, σ_A, σ_B, hn, hμ₀, hbδ, hβ, hA_cone, hB_cone, hAB_ne, hminA, hminB⟩ :=
    exists_tied_col_min_two_layer; exact ⟨cfg, hn, hμ₀, fun N hN ↦
      altMin_not_tendsto_of_tied_col_min cfg hbδ hβ hA_cone hB_cone hAB_ne hminA hminB hN⟩

end Papers.arxiv_2107_00384
end
end
