module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.Technical
public import Papers.arxiv_2112_15073.ConvolutionLocal
public import Papers.arxiv_2112_15073.MetricTheta
public import Papers.arxiv_2112_15073.MetricIntegral
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The `μ`-Norm of Convolution Operators on `L²(𝕋)`

This module completes the formalization of Section 6 of Dmitry Treschev's paper "$\mu$-norm of
an operator", establishing the exact formula `‖Conv_λ‖_μ² = ρ(λ)` and the non-compactness
counterexample:

* `Papers.«arxiv-2112.15073».thetaFn_convOp`: constancy of the local concentration function
  `θ(x) = ρ(λ)` for `Conv_λ` on `𝕋 = AddCircle (2 * π)`.
* `Papers.«arxiv-2112.15073».conditionC1_convOp` and
  `Papers.«arxiv-2112.15073».conditionC2_convOp`: verification of regularity conditions **C1**
  and **C2** from Section 5 for `Conv_λ`.
* `Papers.«arxiv-2112.15073».muNormSq_convOp` and `Papers.«arxiv-2112.15073».muNorm_convOp`:
  Proposition `prop:piLambda`, giving `‖Conv_λ‖_μ² = ρ(λ)` and `‖Conv_λ‖_μ = √(ρ(λ))`.
* `Papers.«arxiv-2112.15073».squaresSet`, `Papers.«arxiv-2112.15073».squaresLam`,
  `Papers.«arxiv-2112.15073».rho_squaresLam_eq_zero`,
  `Papers.«arxiv-2112.15073».muNorm_convOp_squaresLam`, and
  `Papers.«arxiv-2112.15073».not_isCompactOperator_convOp_squaresLam`: the remark following
  Proposition `prop:piLambda` showing that the orthogonal projection onto `{e^{in²x} : n ∈ ℕ}`
  is a non-compact operator with `μ`-norm `0`.

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace Topology

local instance instFactTwoPiPosConv : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section ConvolutionFormula

/-- For any bounded Fourier multiplier sequence `λ`, the local concentration function `θ` of
`Conv_λ` on `AddCircle (2 * π)` is identically equal to `ρ(λ)`. -/
theorem thetaFn_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    thetaFn (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) lam hlam) = fun _ ↦ rho lam := by
  ext a
  have h1 : Tendsto
      (fun ε ↦ thetaEps (AddCircle.haarAddCircle (T := 2 * Real.pi))
        (convOp (T := 2 * Real.pi) lam hlam) a ε)
      (𝓝[>] 0)
      (𝓝 (thetaFn (AddCircle.haarAddCircle (T := 2 * Real.pi))
        (convOp (T := 2 * Real.pi) lam hlam) a)) :=
    tendsto_thetaEps_nhdsGT _ _ a
  simp_rw [thetaEps_def] at h1
  exact tendsto_nhds_unique h1 (tendsto_norm_convOp_projSet_ball_sq lam hlam a)

/-- Any bounded convolution operator `Conv_λ` on `L²(AddCircle (2 * π))` satisfies
Condition **C1** (`thetaFn` is continuous because it is constant). -/
theorem conditionC1_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    ConditionC1 (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) lam hlam) := by
  rw [conditionC1_iff, thetaFn_convOp lam hlam]
  exact continuous_const

/-- Any bounded convolution operator `Conv_λ` on `L²(AddCircle (2 * π))` satisfies
Condition **C2**. -/
theorem conditionC2_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    ConditionC2 (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) lam hlam) := by
  rw [conditionC2_iff]
  let W := convOp (T := 2 * Real.pi) lam hlam
  let S : ℝ → Set ℝ := fun ε ↦
    {η : ℝ | 0 ≤ η ∧
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.closedBall a ε →
        ∀ {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))},
          projSet AddCircle.haarAddCircle hY f = f →
          ‖W f‖ ^ 2 ≤ (rho lam + η) * ‖f‖ ^ 2}
  have hS_ne : ∀ ε : ℝ, (S ε).Nonempty := fun ε ↦ by
    refine ⟨‖W‖ ^ 2, sq_nonneg _, fun a Y hY _ f _ ↦ ?_⟩
    have hrho_nonneg : 0 ≤ rho lam := rho_nonneg hlam.choose_spec
    have hnorm : ‖W f‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm f) 2).trans_eq (mul_pow _ _ _)
    exact hnorm.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hrho_nonneg) (sq_nonneg _))
  have hS_bdd : ∀ ε : ℝ, BddBelow (S ε) := fun _ ↦ ⟨0, fun _ h ↦ h.1⟩
  let γ : ℝ → ℝ := fun ε ↦ sInf (S ε) + ε
  refine ⟨1 / 2, by norm_num, γ, ?_, fun {ε} hε {O} hO hO_diam x hxO ↦ ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨ε₀, hε₀_pos, hbd⟩ :=
      norm_convOp_projSet_sq_le_closedBall lam hlam (show 0 < δ / 4 by positivity)
    refine ⟨min ε₀ (δ / 2), lt_min hε₀_pos (half_pos hδ), fun {ε} hε_pos hdist ↦ ?_⟩
    have hε0 : 0 < ε := hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
    have hmem : δ / 4 ∈ S ε :=
      ⟨by positivity, fun a Y hY hYsub f hf ↦
        hbd hε0.le (hdist.le.trans (min_le_left _ _)) a hY hYsub hf⟩
    have hinf_le : sInf (S ε) ≤ δ / 4 := csInf_le (hS_bdd ε) hmem
    have hinf_nonneg : 0 ≤ sInf (S ε) := Real.sInf_nonneg fun _ h ↦ h.1
    have hγ_pos : 0 < γ ε := add_pos_of_nonneg_of_pos hinf_nonneg hε0
    have hγ_lt : γ ε < δ := by
      dsimp [γ]
      linarith [hdist.trans_le (min_le_right ε₀ (δ / 2))]
    rwa [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
  · have hinf_nonneg : 0 ≤ sInf (S ε) := Real.sInf_nonneg fun _ h ↦ h.1
    have hγ_pos : 0 < γ ε := add_pos_of_nonneg_of_pos hinf_nonneg hε
    obtain ⟨η, hη_mem, hη_lt⟩ := exists_lt_of_csInf_lt (hS_ne ε) (lt_add_of_pos_right _ hε)
    have hO_pos : 0 < AddCircle.haarAddCircle O :=
      hO.measure_pos AddCircle.haarAddCircle ⟨x, hxO⟩
    obtain ⟨q, hq_lb⟩ :=
      exists_mod_indicator_norm_convOp_sq_ge (T := 2 * Real.pi) lam hlam hO.measurableSet
        hO_pos hγ_pos
    let f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      fourierLp (T := 2 * Real.pi) ∞ q •
        indicatorConstLp 2 hO.measurableSet
          (measure_ne_top (AddCircle.haarAddCircle (T := 2 * Real.pi)) O) (1 : ℂ)
    have hf_proj : projSet AddCircle.haarAddCircle hO.measurableSet f = f :=
      projSet_fourierLp_smul_indicatorConstLp hO.measurableSet q (1 : ℂ)
    have hO_sub : O ⊆ Metric.closedBall x ε := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      have hbd : Bornology.IsBounded O := isCompact_univ.isBounded.subset (Set.subset_univ O)
      exact (Metric.dist_le_diam_of_mem hbd hy hxO).trans hO_diam
    have hf_ub : ‖W f‖ ^ 2 ≤ (rho lam + γ ε) * ‖f‖ ^ 2 := by
      have h1 := hη_mem.2 x hO.measurableSet hO_sub hf_proj
      exact h1.trans (mul_le_mul_of_nonneg_right (add_le_add_right hη_lt.le _) (sq_nonneg _))
    refine ⟨f, hf_proj, ?_, ?_⟩
    · filter_upwards [ae_norm_fourierLp_smul_indicatorConstLp (T := 2 * Real.pi)
          hO.measurableSet q (1 : ℂ)] with y hy hyO
      rw [hy hyO, norm_one]
      norm_num
    · have htheta : thetaFn (AddCircle.haarAddCircle (T := 2 * Real.pi)) W x = rho lam :=
        congrArg (· x) (thetaFn_convOp lam hlam)
      rw [htheta, abs_sub_le_iff]
      constructor <;> linarith

/-- **Proposition `prop:piLambda` (`\label{prop:piLambda}`)**: for any bounded Fourier multiplier
sequence `λ`, the squared `μ`-norm of `Conv_λ` on `L²(AddCircle (2 * π))` equals `ρ(λ)`. -/
theorem muNormSq_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) lam hlam) = rho lam := by
  rw [muNormSq_eq_integral_thetaFn _ _ (conditionC1_convOp lam hlam)
      (conditionC2_convOp lam hlam),
    thetaFn_convOp lam hlam, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- **Proposition `prop:piLambda`**: `‖Conv_λ‖_μ = √(ρ(λ))` on `L²(AddCircle (2 * π))`. -/
theorem muNorm_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    muNorm (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) lam hlam) = Real.sqrt (rho lam) := by
  rw [muNorm_def, muNormSq_convOp lam hlam]

end ConvolutionFormula

section SparseSquares

/-- The sparse set of squares `{n² : n ∈ ℕ} ⊆ ℤ`. -/
def squaresSet : Set ℤ :=
  {k | ∃ n : ℕ, k = (n : ℤ) ^ 2}

theorem squaresSet_def : squaresSet = {k | ∃ n : ℕ, k = (n : ℤ) ^ 2} := by
  rw [squaresSet]

theorem mem_squaresSet_iff (k : ℤ) : k ∈ squaresSet ↔ ∃ n : ℕ, k = (n : ℤ) ^ 2 :=
  Iff.rfl

/-- Indicator multiplier sequence `λ_k = 1` for `k ∈ squaresSet` and `0` otherwise. -/
def squaresLam (k : ℤ) : ℂ :=
  squaresSet.indicator (fun _ ↦ 1) k

theorem squaresLam_def : squaresLam = squaresSet.indicator (fun _ ↦ (1 : ℂ)) := by
  ext k
  rw [squaresLam]

@[simp]
theorem squaresLam_of_mem {k : ℤ} (hk : k ∈ squaresSet) : squaresLam k = 1 := by
  rw [squaresLam_def, Set.indicator_of_mem hk]

@[simp]
theorem squaresLam_of_notMem {k : ℤ} (hk : k ∉ squaresSet) : squaresLam k = 0 := by
  rw [squaresLam_def, Set.indicator_of_notMem hk]

theorem squaresLam_apply (k : ℤ) [Decidable (k ∈ squaresSet)] :
    squaresLam k = if k ∈ squaresSet then 1 else 0 := by
  by_cases hk : k ∈ squaresSet <;> simp [hk]

theorem norm_squaresLam_le_one (k : ℤ) : ‖squaresLam k‖ ≤ 1 := by
  classical
  rw [squaresLam_apply]
  split_ifs <;> norm_num

private lemma card_filter_squaresSet_le [DecidablePred (· ∈ squaresSet)] (I : IntInterval) :
    (I.toFinset.filter (· ∈ squaresSet)).card ≤ Nat.sqrt I.card + 2 := by
  by_cases hhi : I.hi < 0
  · have hemp : I.toFinset.filter (· ∈ squaresSet) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hmem
      rw [IntInterval.mem_toFinset_iff] at hk
      obtain ⟨n, rfl⟩ := (mem_squaresSet_iff k).1 hmem
      have h0 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at hhi
    let c : ℕ := Int.toNat (max I.lo 0)
    let b : ℕ := Int.toNat I.hi
    let r : ℕ := Nat.sqrt c
    let R : ℕ := r + 1 + Nat.sqrt I.card
    have hcb : (b : ℤ) - (c : ℤ) < (I.card : ℤ) := by
      have hc_eq : (c : ℤ) = max I.lo 0 := Int.toNat_of_nonneg (le_max_right _ _)
      have hb_eq : (b : ℤ) = I.hi := Int.toNat_of_nonneg hhi
      have hcard_eq : (I.card : ℤ) = I.hi - I.lo + 1 := by
        rw [IntInterval.card_def]
        exact Int.toNat_of_nonneg (by linarith [I.hle])
      have hmax : I.lo ≤ max I.lo 0 := le_max_left _ _
      omega
    have hsub : I.toFinset.filter (· ∈ squaresSet) ⊆
        (Finset.Icc r R).image (fun n : ℕ ↦ (n : ℤ) ^ 2) := by
      intro k hk
      rw [Finset.mem_filter, IntInterval.mem_toFinset_iff] at hk
      obtain ⟨⟨hklo, hkhi⟩, hmem⟩ := hk
      obtain ⟨n, rfl⟩ := (mem_squaresSet_iff k).1 hmem
      refine Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · have hcn : c ≤ n ^ 2 := by
          have hc_eq : (c : ℤ) = max I.lo 0 := Int.toNat_of_nonneg (le_max_right _ _)
          have h0 : (0 : ℤ) ≤ (n : ℤ) ^ 2 := sq_nonneg _
          exact_mod_cast (show (c : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) by push_cast; omega)
        have hsqrt : r ^ 2 ≤ n ^ 2 := (Nat.sqrt_le' c).trans hcn
        nlinarith
      · have hnb : n ^ 2 ≤ b := by
          have hb_eq : (b : ℤ) = I.hi := Int.toNat_of_nonneg hhi
          exact_mod_cast (show ((n ^ 2 : ℕ) : ℤ) ≤ (b : ℤ) by push_cast; omega)
        by_cases hnr : n ≤ r + 1
        · exact hnr.trans (Nat.le_add_right _ _)
        · push Not at hnr
          let t : ℕ := n - (r + 1)
          have hnt : n = (r + 1) + t := (Nat.add_sub_of_le hnr.le).symm
          have hlt_c : c < (r + 1) ^ 2 := Nat.lt_succ_sqrt' c
          have htsq_le : (r + 1) ^ 2 + t ^ 2 ≤ n ^ 2 := by
            rw [hnt]
            nlinarith
          have htsq_card : t ^ 2 ≤ I.card := by
            omega
          have ht_le : t ≤ Nat.sqrt I.card :=
            Nat.le_sqrt.2 (by simpa only [sq] using htsq_card)
          omega
    calc
      (I.toFinset.filter (· ∈ squaresSet)).card
          ≤ ((Finset.Icc r R).image (fun n : ℕ ↦ (n : ℤ) ^ 2)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc r R).card := Finset.card_image_le
      _ = Nat.sqrt I.card + 2 := by
        rw [Nat.card_Icc]
        dsimp [R]
        omega

/-- The asymptotic quadratic mean `ρ(squaresLam)` vanishes because
`#(I ∩ squaresSet) = O(√(#I))`. -/
theorem rho_squaresLam_eq_zero : rho squaresLam = 0 := by
  classical
  have hbd : ∀ I : IntInterval,
      rhoInterval squaresLam I ≤ (Real.sqrt (I.card : ℝ))⁻¹ + 2 * (I.card : ℝ)⁻¹ := by
    intro I
    rw [rhoInterval_def]
    have hsum_eq : ∑ k ∈ I.toFinset, ‖squaresLam k‖ ^ 2 =
        ((I.toFinset.filter (· ∈ squaresSet)).card : ℝ) := by
      have hpt : ∀ k ∈ I.toFinset,
          ‖squaresLam k‖ ^ 2 = if k ∈ squaresSet then (1 : ℝ) else 0 := fun k _ ↦ by
        rw [squaresLam_apply]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    have hcard_le : ((I.toFinset.filter (· ∈ squaresSet)).card : ℝ) ≤
        Real.sqrt (I.card : ℝ) + 2 := by
      have h1 : ((I.toFinset.filter (· ∈ squaresSet)).card : ℝ) ≤
          (Nat.sqrt I.card : ℝ) + 2 := by
        exact_mod_cast card_filter_squaresSet_le I
      have h2 : (Nat.sqrt I.card : ℝ) ≤ Real.sqrt (I.card : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast (by simpa only [sq] using Nat.sqrt_le I.card :
          (Nat.sqrt I.card) ^ 2 ≤ I.card)
      linarith
    have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
    have hsqrt_pos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.2 hI_pos
    calc
      (I.card : ℝ)⁻¹ * ∑ k ∈ I.toFinset, ‖squaresLam k‖ ^ 2
          = (I.card : ℝ)⁻¹ * ((I.toFinset.filter (· ∈ squaresSet)).card : ℝ) := by rw [hsum_eq]
      _ ≤ (I.card : ℝ)⁻¹ * (Real.sqrt (I.card : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = (Real.sqrt (I.card : ℝ))⁻¹ + 2 * (I.card : ℝ)⁻¹ := by
        have hinv_mul : (I.card : ℝ)⁻¹ * Real.sqrt (I.card : ℝ) = (Real.sqrt (I.card : ℝ))⁻¹ := by
          field_simp
          exact Real.sq_sqrt hI_pos.le
        rw [mul_add, hinv_mul, mul_comm _ (2 : ℝ)]
  have hcard_top : Tendsto (fun I : IntInterval ↦ (I.card : ℝ)) IntInterval.atCardTop atTop := by
    rw [IntInterval.atCardTop_def]
    exact tendsto_natCast_atTop_atTop.comp tendsto_comap
  have hlim_rhs : Tendsto
      (fun I : IntInterval ↦ (Real.sqrt (I.card : ℝ))⁻¹ + 2 * (I.card : ℝ)⁻¹)
      IntInterval.atCardTop (𝓝 0) := by
    have h1 : Tendsto (fun I : IntInterval ↦ (Real.sqrt (I.card : ℝ))⁻¹)
        IntInterval.atCardTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcard_top)
    have h2 : Tendsto (fun I : IntInterval ↦ 2 * (I.card : ℝ)⁻¹)
        IntInterval.atCardTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcard_top)
    simpa only [Function.comp_def, add_zero] using h1.add h2
  have hlim_rho : Tendsto (rhoInterval squaresLam) IntInterval.atCardTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (rhoInterval_nonneg squaresLam) hbd
  rw [rho_def]
  exact hlim_rho.limsup_eq

/-- The Fourier projection onto sparse squares `Conv_{squaresLam}` has `μ`-norm `0`. -/
theorem muNorm_convOp_squaresLam
    (hlam : ∃ C : ℝ, ∀ k, ‖squaresLam k‖ ≤ C := ⟨1, norm_squaresLam_le_one⟩) :
    muNorm (AddCircle.haarAddCircle (T := 2 * Real.pi))
      (convOp (T := 2 * Real.pi) squaresLam hlam) = 0 := by
  rw [muNorm_convOp, rho_squaresLam_eq_zero, Real.sqrt_zero]

/-- **Remark following `prop:piLambda`**: the orthogonal projection `Conv_{squaresLam}` onto
`{e^{in²x} : n ∈ ℕ}` is not a compact operator, even though its `μ`-norm vanishes. -/
theorem not_isCompactOperator_convOp_squaresLam
    (hlam : ∃ C : ℝ, ∀ k, ‖squaresLam k‖ ≤ C := ⟨1, norm_squaresLam_le_one⟩) :
    ¬ IsCompactOperator (convOp (T := 2 * Real.pi) squaresLam hlam) := by
  intro hcomp
  let W := convOp (T := 2 * Real.pi) squaresLam hlam
  obtain ⟨K, hK, hWK⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact W.toLinearMap zero_lt_one).1 hcomp
  have htb : TotallyBounded (W '' Metric.closedBall 0 1) := hK.totallyBounded.subset hWK
  obtain ⟨t, -, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded htb (1 / 2 : ℝ) (by positivity)
  let v : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun n ↦ fourierLp (T := 2 * Real.pi) 2 ((n : ℤ) ^ 2)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    dsimp [v]
    rw [← coe_fourierBasis (T := 2 * Real.pi)]
    exact (fourierBasis (T := 2 * Real.pi)).orthonormal.1 ((n : ℤ) ^ 2)
  have hv_mem : ∀ n : ℕ, v n ∈ W '' Metric.closedBall 0 1 := fun n ↦ by
    refine ⟨v n, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, hv_norm n, le_refl]
    · dsimp [W, v]
      rw [convOp_fourierLp, squaresLam_of_mem ⟨n, rfl⟩, one_smul]
  have hball : ∀ n : ℕ, ∃ y ∈ t, v n ∈ Metric.ball y (1 / 2) := fun n ↦ by
    have hcov := ht_cov (hv_mem n)
    simp only [Set.mem_iUnion, exists_prop] at hcov
    exact hcov
  choose g hg_mem hg_ball using hball
  let gSub : ℕ → t := fun n ↦ ⟨g n, hg_mem n⟩
  obtain ⟨m, n, hmn, hge_sub⟩ := ht_fin.exists_ne_map_eq_of_infinite gSub
  have hge : g m = g n := congrArg Subtype.val hge_sub
  have hdist_lt : dist (v m) (v n) < 1 := by
    calc
      dist (v m) (v n) ≤ dist (v m) (g m) + dist (g m) (v n) := dist_triangle _ _ _
      _ = dist (v m) (g m) + dist (v n) (g n) := by rw [hge, dist_comm (g n) (v n)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 (hg_ball m))
        (Metric.mem_ball.1 (hg_ball n))
      _ = 1 := by norm_num
  have hsq_ne : (m : ℤ) ^ 2 ≠ (n : ℤ) ^ 2 := by
    intro h
    apply hmn
    have hm_le : m ≤ n := by nlinarith
    have hn_le : n ≤ m := by nlinarith
    omega
  have hinner : ⟪v m, v n⟫ = 0 := by
    dsimp [v]
    rw [← coe_fourierBasis (T := 2 * Real.pi)]
    exact (fourierBasis (T := 2 * Real.pi)).orthonormal.2 hsq_ne
  have hdist_sq : dist (v m) (v n) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ) (v m) (v n), hinner, RCLike.zero_re,
      hv_norm m, hv_norm n]
    norm_num
  have hlt2 : dist (v m) (v n) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hdist_lt dist_nonneg (by norm_num)
  linarith

end SparseSquares

end Papers.arxiv_2112_15073
