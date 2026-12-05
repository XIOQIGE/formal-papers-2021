module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_01624.JointSuccessModel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Conditional Joint Success Reduction (`arXiv:2102.01624v1`, Section 2.5 & Section 4)

Coordinate independence of proper complex Gaussian small-scale fading, exact Fubini conditional
reduction of `statJointSuccessProb` to `condJointSuccessProb`, and rate-monotonicity properties,
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».iIndepFun_eval_stdComplexGaussianMeasure`,
  `Papers.«arxiv-2102.01624».iIndepFun_statZ1`,
  `Papers.«arxiv-2102.01624».integral_statZ1_eq_statPhaseOneProb`: independence and exact
  first-phase decoding probabilities of `statZ1`.
- `Papers.«arxiv-2102.01624».statJointSuccessProb_eq_integral_condJointSuccessProb`: exact Fubini
  and proper complex Gaussian conditional representation of `statJointSuccessProb`.
- `Papers.«arxiv-2102.01624».statJointSuccessProb_anti_rate`,
  `Papers.«arxiv-2102.01624».detJointSuccessProb_anti_rate`: antitonicity in multicast rate.

## Source correspondence

- Section 2.5(b) (`\label{subsec:metrics}`, `\eqref{eq:Prob_ph2J}`) and Section 4
  (`\label{sec:statCSI}`): `iIndepFun_statZ1`, `integral_statZ1_eq_statPhaseOneProb`,
  `statJointSuccessProb_eq_integral_condJointSuccessProb`, `statJointSuccessProb_anti_rate`,
  `detJointSuccessProb_anti_rate`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder Matrix NNReal Topology

namespace Papers.arxiv_2102_01624

/-! ### 2. Gaussian Coordinate Independence and Exact Conditional Reduction -/

section ConditionalReduction

private noncomputable def splitComplexVec (ι : Type*) [Fintype ι] :
    (ι → ℂ) →L[ℝ] (ι → Bool → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i b ↦ if b then (z i).im else (z i).re
      map_add' := fun z w ↦ by ext i b; cases b <;> simp
      map_smul' := fun r z ↦ by ext i b; cases b <;> simp }

private lemma iIndepFun_eval_properComplexGaussianMeasure_of_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ i j, i ≠ j → C i j = 0) :
    iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ z i) (properComplexGaussianMeasure m C) := by
  let μ := properComplexGaussianMeasure m C
  have hG : HasGaussianLaw (fun (z : ι → ℂ) (i : ι) (b : Bool) ↦
      if b then (z i).im else (z i).re) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (splitComplexVec ι)
  have hS := (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hcov : ∀ i j, i ≠ j → ∀ b₁ b₂ : Bool,
      cov[fun z : ι → ℂ ↦ if b₁ then (z i).im else (z i).re,
          fun z : ι → ℂ ↦ if b₂ then (z j).im else (z j).re; μ] = 0 := by
    intro i j hij b₁ b₂
    let idx₁ : ι ⊕ ι := if b₁ then Sum.inr i else Sum.inl i
    let idx₂ : ι ⊕ ι := if b₂ then Sum.inr j else Sum.inl j
    have hf₁ : (fun z : ι → ℂ ↦ if b₁ then (z i).im else (z i).re) =
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x idx₁) ∘ complexToRealEuclidean ι := by
      ext z; cases b₁ <;> simp [idx₁]
    have hf₂ : (fun z : ι → ℂ ↦ if b₂ then (z j).im else (z j).re) =
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x idx₂) ∘ complexToRealEuclidean ι := by
      ext z; cases b₂ <;> simp [idx₂]
    rw [hf₁, hf₂, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop),
      map_complexToRealEuclidean_properComplexGaussianMeasure,
      covariance_eval_multivariateGaussian hS idx₁ idx₂]
    have hC0 := hdiag i j hij
    cases b₁ <;> cases b₂ <;> simp [idx₁, idx₂, hC0]
  let recombine : (Bool → ℝ) → ℂ := fun f ↦ (f false : ℂ) + (f true : ℂ) * Complex.I
  have hrec : (fun (i : ι) (z : ι → ℂ) ↦
      recombine (fun b ↦ if b then (z i).im else (z i).re)) = fun i z ↦ z i := by
    ext i z; simp [recombine, Complex.re_add_im]
  rw [← hrec]
  exact (hG.iIndepFun_of_covariance_eval hcov).comp (fun _ ↦ recombine) fun _ ↦ by
    simp only [recombine]; fun_prop

/-- Coordinate evaluation maps `k ↦ (η ↦ η k)` are mutually independent under
`stdComplexGaussianMeasure (Fin K)`. -/
theorem iIndepFun_eval_stdComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] :
    iIndepFun (fun (i : ι) (η : ι → ℂ) ↦ η i) (stdComplexGaussianMeasure ι) := by
  rw [stdComplexGaussianMeasure_def]
  exact iIndepFun_eval_properComplexGaussianMeasure_of_diagonal 0 Matrix.PosSemidef.one
    fun _ _ hij ↦ Matrix.one_apply_ne hij

/-- Phase-1 decoding indicators `k ↦ (η ↦ statZ1 ξ₀ γ aGa r η k)` are mutually independent
under `stdComplexGaussianMeasure (Fin K)`. -/
theorem iIndepFun_statZ1 {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ) (r : ℝ) :
    iIndepFun (fun (k : Fin K) (η : Fin K → ℂ) ↦ statZ1 ξ₀ γ aGa r η k)
      (stdComplexGaussianMeasure (Fin K)) := by
  let φ : Fin K → ℂ → ℝ := fun k w ↦
    if r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖w‖ ^ 2 * aGa k) then 1 else 0
  have hfun : (fun (k : Fin K) (η : Fin K → ℂ) ↦ statZ1 ξ₀ γ aGa r η k) =
      fun k η ↦ φ k (η k) := by
    funext k η; exact statZ1_def ξ₀ γ aGa r η k
  rw [hfun]
  refine (iIndepFun_eval_stdComplexGaussianMeasure (ι := Fin K)).comp φ fun k ↦ ?_
  refine Measurable.ite (measurableSet_le measurable_const ?_) measurable_const measurable_const
  simp only [Real.logb]; fun_prop

/-- Expectation of `statZ1 ξ₀ γ aGa r · k` under `stdComplexGaussianMeasure (Fin K)` equals
`statPhaseOneProb ξ₀ (γ k) (aGa k) r`. -/
theorem integral_statZ1_eq_statPhaseOneProb {K : ℕ} (k : Fin K)
    {ξ₀ : ℝ} {γ aGa : Fin K → ℝ} (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ j, 0 ≤ γ j) (ha : ∀ j, 0 ≤ aGa j)
    (r : ℝ) :
    ∫ η, statZ1 ξ₀ γ aGa r η k ∂stdComplexGaussianMeasure (Fin K) =
      statPhaseOneProb ξ₀ (γ k) (aGa k) r := by
  let S : Set (Fin K → ℂ) := {η | r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k)}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_; simp only [Real.logb]; fun_prop
  have hfun : (fun η ↦ statZ1 ξ₀ γ aGa r η k) = S.indicator (1 : (Fin K → ℂ) → ℝ) := by
    ext η; by_cases hη : η ∈ S
    · have hη' : r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) := hη
      simp [statZ1_def, Set.indicator_of_mem hη, hη']
    · have hη' : ¬ r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η k‖ ^ 2 * aGa k) := hη
      simp [statZ1_def, Set.indicator_of_notMem hη, hη']
  rw [hfun, integral_indicator_one hS_meas]
  exact prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀ (hγ k) (ha k) r

private lemma expMeasure_one_real_Ici' {c : ℝ} (hc : 0 ≤ c) :
    (expMeasure 1).real (Ici c) = Real.exp (-c) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_expMeasure 1
  have hsub : Ici c ⊆ Ioi c ∪ {c} := fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ Or.inr h.symm) Or.inl
  have hle : (expMeasure 1).real (Ici c) ≤ (expMeasure 1).real (Ioi c) := by
    calc (expMeasure 1).real (Ici c)
        ≤ (expMeasure 1).real (Ioi c ∪ {c}) := measureReal_mono hsub
      _ ≤ (expMeasure 1).real (Ioi c) + (expMeasure 1).real {c} := measureReal_union_le _ _
      _ = (expMeasure 1).real (Ioi c) := by
            rw [measureReal_def, measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  have h01 : (expMeasure 1).real (Ici c) = (expMeasure 1).real (Ioi c) :=
    le_antisymm hle (measureReal_mono Ioi_subset_Ici_self)
  rw [h01, measureReal_Ioi_expMeasure zero_lt_one c, ite_eq_left hc, one_mul]

private lemma cond_section_prob_eq {K : ℕ} {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j)
    {r : ℝ} (hr : 0 < r) (U : Finset (Fin K)) :
    (stdComplexGaussianMeasure (Fin K × Fin K)).real
        {η_d2d : Fin K × Fin K → ℂ |
          ∀ k ∈ Finset.univ \ U, r ≤ phaseTwoRate ξ
            (fun j k ↦ d2dChannel (η_d2d (j, k)) (γd2d j k)) U k} =
      condJointSuccessProbOfSet γd2d ξ r U := by
  classical
  let D : Fin K → ℝ := fun k ↦ ∑ j ∈ U.erase k, γd2d j k * ξ j
  have hD_nonneg : ∀ k, 0 ≤ D k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγd2d j k) (hξ j)
  let L : Matrix (Fin K) (Fin K × Fin K) ℂ := fun k p ↦
    if p.2 = k ∧ p.1 ∈ U.erase k then ((Real.sqrt (ξ p.1) * Real.sqrt (γd2d p.1 k) : ℝ) : ℂ)
    else 0
  have hL_mulVec (η_d2d : Fin K × Fin K → ℂ) (k : Fin K) :
      (L *ᵥ η_d2d) k = ∑ j ∈ U.erase k,
        (Real.sqrt (ξ j) : ℂ) * d2dChannel (η_d2d (j, k)) (γd2d j k) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hswap : (∑ j : Fin K, ∑ k' : Fin K, L k (j, k') * η_d2d (j, k')) =
        ∑ j : Fin K, (if j ∈ U.erase k then
          ((Real.sqrt (ξ j) * Real.sqrt (γd2d j k) : ℝ) : ℂ) * η_d2d (j, k) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single k
        (fun k' _ hk' ↦ by dsimp [L]; rw [ite_eq_right (fun h ↦ hk' h.1), zero_mul])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim) |>.trans ?_
      dsimp [L]; by_cases hj : j ∈ U.erase k
      · rw [ite_eq_left hj, ite_eq_left ⟨rfl, hj⟩]
      · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj h.2), zero_mul]
    rw [hswap, ← Finset.sum_filter, show Finset.univ.filter (· ∈ U.erase k) = U.erase k by
      ext j; simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [d2dChannel_def]; push_cast; ring
  have hLLH : L * Lᴴ = Matrix.diagonal (fun k ↦ (D k : ℂ)) := by
    ext k₁ k₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases h12 : k₁ = k₂
    · subst h12; rw [ite_eq_left rfl, Fintype.sum_prod_type]
      have hterm : (∑ j : Fin K, ∑ k' : Fin K, L k₁ (j, k') * Lᴴ (j, k') k₁) =
          ∑ j : Fin K, (if j ∈ U.erase k₁ then (γd2d j k₁ * ξ j : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single k₁
          (fun k' _ hk' ↦ by dsimp [L]; rw [ite_eq_right (fun h ↦ hk' h.1), zero_mul])
          (fun hk ↦ (hk (Finset.mem_univ k₁)).elim) |>.trans ?_
        rw [Matrix.conjTranspose_apply]; dsimp [L]; by_cases hj : j ∈ U.erase k₁
        · rw [ite_eq_left hj, ite_eq_left ⟨rfl, hj⟩, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          calc (Real.sqrt (ξ j) * Real.sqrt (γd2d j k₁)) *
                (Real.sqrt (ξ j) * Real.sqrt (γd2d j k₁))
              = (Real.sqrt (γd2d j k₁) * Real.sqrt (γd2d j k₁)) *
                  (Real.sqrt (ξ j) * Real.sqrt (ξ j)) := by ring
            _ = γd2d j k₁ * ξ j := by
                rw [Real.mul_self_sqrt (hξ j), Real.mul_self_sqrt (hγd2d j k₁)]
        · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj h.2), zero_mul]
      rw [hterm, ← Finset.sum_filter, show Finset.univ.filter (· ∈ U.erase k₁) = U.erase k₁ by
        ext j; simp, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    · rw [ite_eq_right h12]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.conjTranspose_apply]
      dsimp only [L]
      split_ifs with h₁ h₂
      · exact (h12 (h₁.1.symm.trans h₂.1)).elim
      · simp
      · simp
      · simp
  let ν := properComplexGaussianMeasure 0 (Matrix.diagonal (fun k ↦ (D k : ℂ)))
  have hdiag_psd : (Matrix.diagonal (fun k ↦ (D k : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun k ↦ RCLike.nonneg_iff.mpr ⟨by simp [hD_nonneg k], by simp⟩
  have hmap_L : (stdComplexGaussianMeasure (Fin K × Fin K)).map (fun η ↦ L *ᵥ η) = ν := by
    rw [stdComplexGaussianMeasure_def]
    simpa [ν, hLLH] using map_affine_properComplexGaussianMeasure (0 : Fin K × Fin K → ℂ)
      (Matrix.PosSemidef.one : (1 : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ).PosSemidef) L 0
  let S : Finset (Fin K) := Finset.univ \ U
  have hset_pre : {η_d2d : Fin K × Fin K → ℂ |
      ∀ k ∈ S, r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η_d2d (j, k)) (γd2d j k)) U k} =
      (fun η_d2d ↦ L *ᵥ η_d2d) ⁻¹' ⋂ k ∈ S, {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2} := by
    ext η_d2d; simp only [mem_ofPred_eq, mem_preimage, mem_iInter, phaseTwoRate_def]
    refine forall₂_congr fun k _ ↦ ?_
    rw [← hL_mulVec η_d2d k, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact sub_le_iff_le_add'.symm
  have hL_meas : Measurable (fun η_d2d : Fin K × Fin K → ℂ ↦ L *ᵥ η_d2d) :=
    Measurable.of_eval fun k ↦ Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul (measurable_pi_apply p)
  have hS_meas : ∀ k, MeasurableSet {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2} := fun k ↦
    measurableSet_le measurable_const (by fun_prop)
  have hreal_map : (stdComplexGaussianMeasure (Fin K × Fin K)).real
      {η_d2d : Fin K × Fin K → ℂ |
        ∀ k ∈ S, r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η_d2d (j, k)) (γd2d j k)) U k} =
      ν.real (⋂ k ∈ S, {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2}) := by
    rw [hset_pre, ← map_measureReal_apply hL_meas
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ hS_meas k), hmap_L]
  have hind_z := iIndepFun_eval_properComplexGaussianMeasure_of_diagonal 0 hdiag_psd
    fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
  have hprod_meas : ν (⋂ k ∈ S, {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2}) =
      ∏ k ∈ S, ν {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2} := by
    simpa [Set.preimage] using (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind_z) S
      (sets := fun _ ↦ {w : ℂ | (2 : ℝ) ^ r - 1 ≤ ‖w‖ ^ 2})
      (fun _ _ ↦ measurableSet_le measurable_const (by fun_prop))
  have hfactor (k : Fin K) :
      ν.real {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2} =
        if D k ≤ 0 then 0 else Real.exp (-((2 ^ r - 1) / D k)) := by
    have _ := isProbabilityMeasure_expMeasure zero_lt_one
    have hlaw : ν.map (fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2) = (expMeasure 1).map (fun x ↦ D k * x) := by
      simpa [ν, Complex.ofReal_re] using
        map_norm_sq_sub_eval_properComplexGaussianMeasure (ι := Fin K) 0 hdiag_psd k
    have hthresh : 0 < (2 : ℝ) ^ r - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
    rw [show {z : Fin K → ℂ | (2 : ℝ) ^ r - 1 ≤ ‖z k‖ ^ 2} =
      (fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2) ⁻¹' Ici ((2 : ℝ) ^ r - 1) from rfl,
      ← map_measureReal_apply (by fun_prop) measurableSet_Ici, hlaw]
    by_cases hDk : D k ≤ 0
    · rw [ite_eq_left hDk, show (expMeasure 1).map (fun x ↦ D k * x) = Measure.dirac 0 by
        simp [le_antisymm hDk (hD_nonneg k)], measureReal_def,
        Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_notMem (not_le.mpr hthresh)]
      simp
    · have hDk_pos : 0 < D k := lt_of_not_ge hDk
      rw [ite_eq_right hDk, map_measureReal_apply (by fun_prop) measurableSet_Ici,
        show (fun x : ℝ ↦ D k * x) ⁻¹' Ici ((2 : ℝ) ^ r - 1) = Ici (((2 : ℝ) ^ r - 1) / D k) by
          ext x; simp only [mem_preimage, mem_Ici]; rw [div_le_iff₀ hDk_pos, mul_comm]]
      exact expMeasure_one_real_Ici' (div_nonneg hthresh.le hDk_pos.le)
  rw [hreal_map, measureReal_def, hprod_meas, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hfactor]
  rw [condJointSuccessProbOfSet_def, ite_eq_right (not_le.mpr hr)]
  dsimp only; by_cases hbad : ∃ k, k ∉ U ∧ D k ≤ 0
  · rw [ite_eq_left hbad]
    rcases hbad with ⟨k, hkU, hkD⟩
    exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkU⟩) (by simp [hkD])
  · rw [ite_eq_right hbad]; push Not at hbad
    rw [Finset.prod_congr rfl fun k hk ↦
        ite_eq_right (not_le.mpr (hbad k (Finset.mem_sdiff.mp hk).2)),
      ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Exact Fubini and proper complex Gaussian conditional representation of the two-phase joint
success probability:
$\mathrm{P}_{\mathrm{J}}(r, \mathbf{\Gamma}) = \mathbb{E}_{\eta_{\mathrm{dir}} \sim
\mathcal{CN}(0, I_K)} [\mathrm{condJointSuccessProb}(\dots, \eta_{\mathrm{dir}})]$. -/
theorem statJointSuccessProb_eq_integral_condJointSuccessProb {K : ℕ}
    {ξ₀ : ℝ} {γ aGa : Fin K → ℝ} {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ}
    (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k) (ha : ∀ k, 0 ≤ aGa k)
    (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j) (r : ℝ) :
    statJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      ∫ η_dir, condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir
        ∂stdComplexGaussianMeasure (Fin K) := by
  let E := statJointSuccessEvent ξ₀ γ aGa γd2d ξ r
  have hE_meas := measurableSet_statJointSuccessEvent ξ₀ γ aGa γd2d ξ r
  let μ₁ := stdComplexGaussianMeasure (Fin K)
  let μ₂ := stdComplexGaussianMeasure (Fin K × Fin K)
  rcases le_or_gt r 0 with hr | hr
  · have hE_univ : E = Set.univ := by
      ext ⟨η₁, η₂⟩; simp only [E, mem_statJointSuccessEvent_iff, mem_univ, iff_true]
      intro k; exact Or.inl (hr.trans (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg hξ₀ (hγ k)) (sq_nonneg _)) (ha k)))))
    rw [statJointSuccessProb_def]
    change (statJointMeasure K).real E = _
    rw [hE_univ, measureReal_def, measure_univ, ENNReal.toReal_one,
      show (fun η_dir ↦ condJointSuccessProb ξ₀ γ aGa γd2d ξ r η_dir) = fun _ ↦ 1 by
        ext η_dir; simp [condJointSuccessProb_def, hr], integral_const]
    simp
  · have hprob_fub : statJointSuccessProb ξ₀ γ aGa γd2d ξ r =
        ∫ η_dir, (∫ η_d2d,
          E.indicator (1 : ((Fin K → ℂ) × (Fin K × Fin K → ℂ)) → ℝ) (η_dir, η_d2d) ∂μ₂) ∂μ₁ := by
      rw [statJointSuccessProb_def]
      change (statJointMeasure K).real E = _
      rw [← integral_indicator_one hE_meas, statJointMeasure_def]
      exact integral_prod _ ((integrable_const (1 : ℝ)).indicator hE_meas)
    rw [hprob_fub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η_dir ↦ ?_)
    let E_sec : Set (Fin K × Fin K → ℂ) := {η_d2d | (η_dir, η_d2d) ∈ E}
    have hE_sec_meas : MeasurableSet E_sec :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hind_eq : (fun η_d2d ↦
        E.indicator (1 : ((Fin K → ℂ) × (Fin K × Fin K → ℂ)) → ℝ) (η_dir, η_d2d)) =
        E_sec.indicator (1 : (Fin K × Fin K → ℂ) → ℝ) := by
      ext η_d2d; by_cases hη : (η_dir, η_d2d) ∈ E
      · have hη' : η_d2d ∈ E_sec := hη
        rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη']; rfl
      · have hη' : η_d2d ∉ E_sec := hη
        rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη']
    dsimp only
    rw [hind_eq, integral_indicator_one hE_sec_meas,
      show E_sec = {η_d2d : Fin K × Fin K → ℂ |
        ∀ k ∈ Finset.univ \ statRelaySet ξ₀ γ aGa r η_dir,
          r ≤ phaseTwoRate ξ (fun j k ↦ d2dChannel (η_d2d (j, k)) (γd2d j k))
            (statRelaySet ξ₀ γ aGa r η_dir) k} by
        ext η_d2d
        simp only [E_sec, E, mem_ofPred_eq, mem_statJointSuccessEvent_iff, Finset.mem_sdiff,
          Finset.mem_univ, true_and, mem_statRelaySet_iff]
        exact ⟨fun h k hk ↦ (h k).resolve_left hk, fun h k ↦ by
          by_cases hk : r ≤ Real.logb 2 (1 + ξ₀ * γ k * ‖η_dir k‖ ^ 2 * aGa k)
          · exact Or.inl hk
          · exact Or.inr (h k hk)⟩,
      cond_section_prob_eq hγd2d hξ hr (statRelaySet ξ₀ γ aGa r η_dir),
      condJointSuccessProb_eq_ofSet]

/-- `statJointSuccessProb` is antitone in the target multicast rate `r` on `[0, ∞)`. -/
theorem statJointSuccessProb_anti_rate {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ} (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k)
    (ha : ∀ k, 0 ≤ aGa k) (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    statJointSuccessProb ξ₀ γ aGa γd2d ξ r₂ ≤
      statJointSuccessProb ξ₀ γ aGa γd2d ξ r₁ := by
  rw [statJointSuccessProb_eq_integral_condJointSuccessProb hξ₀ hγ ha hγd2d hξ r₂,
    statJointSuccessProb_eq_integral_condJointSuccessProb hξ₀ hγ ha hγd2d hξ r₁]
  have hint (r : ℝ) : Integrable (condJointSuccessProb ξ₀ γ aGa γd2d ξ r)
      (stdComplexGaussianMeasure (Fin K)) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_condJointSuccessProb ξ₀ γ aGa γd2d ξ r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have h := condJointSuccessProb_mem_Icc (ξ₀ := ξ₀) (γ := γ) (aGa := aGa) hγd2d hξ r η
        rw [Real.norm_of_nonneg h.1]; exact h.2)
  exact integral_mono (hint r₂) (hint r₁)
    (condJointSuccessProb_anti_rate ξ₀ γ aGa hγd2d hξ hr₁ hr)

/-- `detJointSuccessProb` is antitone in the target multicast rate `r` on `[0, ∞)`. -/
theorem detJointSuccessProb_anti_rate {K : ℕ} {ξ₀ : ℝ} {γ aGa : Fin K → ℝ}
    {γd2d : Fin K → Fin K → ℝ} {ξ : Fin K → ℝ} (hξ₀ : 0 ≤ ξ₀) (hγ : ∀ k, 0 ≤ γ k)
    (ha : ∀ k, 0 ≤ aGa k) (hγd2d : ∀ j k, 0 ≤ γd2d j k) (hξ : ∀ j, 0 ≤ ξ j)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    detJointSuccessProb ξ₀ γ aGa γd2d ξ r₂ ≤
      detJointSuccessProb ξ₀ γ aGa γd2d ξ r₁ := by
  classical
  have hp_anti (k : Fin K) :
      statPhaseOneProb ξ₀ (γ k) (aGa k) r₂ ≤ statPhaseOneProb ξ₀ (γ k) (aGa k) r₁ := by
    rw [← prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀ (hγ k) (ha k) r₂,
      ← prob_phaseOne_ge_eq_statPhaseOneProb k hξ₀ (hγ k) (ha k) r₁]
    exact measureReal_mono fun η hη ↦ hr.trans hη
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · conv_rhs => rw [detJointSuccessProb_def]; simp
    exact (detJointSuccessProb_mem_Icc ξ₀ γ aGa γd2d ξ r₂).2
  · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hr
    let p1 : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r₁
    let p2 : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r₂
    let d1 : Fin K → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, p1 j * γd2d j k * ξ j
    let d2 : Fin K → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, p2 j * γd2d j k * ξ j
    have hd_le (k : Fin K) : d2 k ≤ d1 k := Finset.sum_le_sum fun j _ ↦ by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hp_anti j) (mul_nonneg (hγd2d j k) (hξ j))
    by_cases hbad2 : ∃ k : Fin K, p2 k < 1 ∧ d2 k ≤ 0
    · rw [detJointSuccessProb_def, ite_eq_right (not_le.mpr hr₂_pos)]
      dsimp only; rw [ite_eq_left hbad2]
      exact (detJointSuccessProb_mem_Icc ξ₀ γ aGa γd2d ξ r₁).1
    · have hbad1 : ¬ ∃ k : Fin K, p1 k < 1 ∧ d1 k ≤ 0 := by
        rintro ⟨k, hk1, hkd1⟩
        exact hbad2 ⟨k, lt_of_le_of_lt (hp_anti k) hk1, (hd_le k).trans hkd1⟩
      rw [detJointSuccessProb_def, ite_eq_right (not_le.mpr hr₂_pos),
        detJointSuccessProb_def, ite_eq_right (not_le.mpr hr₁_pos)]
      dsimp only; rw [ite_eq_right hbad2, ite_eq_right hbad1, Real.exp_le_exp, neg_le_neg_iff]
      push Not at hbad1 hbad2
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hp1 := statPhaseOneProb_mem_Icc ξ₀ (γ k) (aGa k) r₁
      have hp2 := statPhaseOneProb_mem_Icc ξ₀ (γ k) (aGa k) r₂
      by_cases hk1 : p1 k = 1
      · rw [ite_eq_left hk1]; split_ifs with hk2
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr₂_pos.le))
            (sub_nonneg.mpr hp2.2)) (hbad2 k (lt_of_le_of_ne hp2.2 hk2)).le
      · have hk2_lt : p2 k < 1 := lt_of_le_of_lt (hp_anti k) (lt_of_le_of_ne hp1.2 hk1)
        rw [ite_eq_right hk1, ite_eq_right hk2_lt.ne]
        have hd2_pos := hbad2 k hk2_lt
        have hnum1 : 0 ≤ ((2 : ℝ) ^ r₁ - 1) * (1 - p1 k) := mul_nonneg
          (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr₁_pos.le)) (sub_nonneg.mpr hp1.2)
        have hnum_le : ((2 : ℝ) ^ r₁ - 1) * (1 - p1 k) ≤ ((2 : ℝ) ^ r₂ - 1) * (1 - p2 k) :=
          mul_le_mul (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr) 1)
            (sub_le_sub_left (hp_anti k) 1) (sub_nonneg.mpr hp1.2)
            (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr₂_pos.le))
        exact (div_le_div_of_nonneg_left hnum1 hd2_pos (hd_le k)).trans
          (div_le_div_of_nonneg_right hnum_le hd2_pos.le)

end ConditionalReduction

end Papers.arxiv_2102_01624
