module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_02525.Defs
public import Papers.arxiv_2102_02525.ModuloQuantizer
public import Papers.arxiv_2102_02525.RotationSubsampling

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Wyner-Ziv Protocol and Baseline MSE Upper Bound

Formalization of the rotated modulo quantizer $Q_{\mathrm{M}, R}$, the $r$-bit Wyner-Ziv quantizer
$Q_{\mathrm{WZ}}$, the general MSE decomposition for independent client estimators, the
bit-packed Wyner-Ziv SMP protocol, and the baseline upper bound of Liang and Wu
(`arXiv:2102.02525v1`).

## Source correspondence

- `final.tex` lines 158–166 (Theorem 1 `\label{baseline}`): `wynerZivProtocol_mse_le`,
  `wynerZivProtocol_mse_le_baseline`, `zeroCommProtocol_mse_le`, `theorem_baseline`,
  `theorem_baseline_small_n`.
- `final.tex` lines 199–221 (`Q_{\mathrm{M},R}`, `Q_{\mathrm{WZ}}`): `rotatedModuloVec`,
  `wynerZivVec`, `wynerZivProtocolOfW`, `wynerZivProtocol`.
- `final.tex` lines 565–570 (Lemma 2 `\label{upbound}`): `protocolMSE_le_worstCase_of_iIndepFun`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Protocol MSE Decomposition via Independent Client Estimators -/

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) : (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, g ω ∂μ
  have hnn : 0 ≤ ∫ ω, (g ω ^ 2 - 2 * m * g ω + m ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (g ω - m)]
  have h1 : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * g ω) μ := hg2.sub (hg.const_mul (2 * m))
  rw [integral_add h1 (integrable_const (m ^ 2)), integral_sub hg2 (hg.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn; linarith

private theorem sq_integral_norm_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E} (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    ‖∫ ω, f ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
    (sq_integral_le_integral_sq hf.norm hf2)

/-- MSE upper bound for an SMP protocol built from independent per-client estimators satisfying
pointwise MSE bounds `αb` and squared-bias bounds `βb`. -/
theorem protocolMSE_le_of_pointwise_iIndepFun {n d r : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {proto : SMPProtocol n d r Ω} {Q : ClientEstimator n d Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hest : ∀ ω, proto.estimate x y ω = (n : ℝ)⁻¹ • ∑ i : Fin n, Q.estimate i x y ω)
    (hind : iIndepFun (fun i ω ↦ Q.estimate i x y ω) P)
    (hmem : ∀ i, MemLp (fun ω ↦ Q.estimate i x y ω) 2 P) {αb βb : Fin n → ℝ}
    (hα : ∀ i, ∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P ≤ αb i)
    (hβ : ∀ i, ‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2 ≤ βb i) :
    protocolMSE P proto x y ≤
      ENNReal.ofReal (∑ i : Fin n, αb i / (n : ℝ) ^ 2 + ∑ i : Fin n, βb i / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let e : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ Q.estimate i x y ω - x i
  have hmem_e : ∀ i, MemLp (e i) 2 P := fun i ↦ (hmem i).sub (memLp_const (x i))
  have hmem_ek : ∀ i (k : Fin d), MemLp (fun ω ↦ e i ω k) 2 P := fun i k ↦
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' (hmem_e i)
  have hint_prod : ∀ i j (k : Fin d), Integrable (fun ω ↦ e i ω k * e j ω k) P :=
    fun i j k ↦ (hmem_ek i k).integrable_mul (hmem_ek j k)
  have hint_ij : ∀ i j, Integrable (fun ω ↦ ∑ k : Fin d, e i ω k * e j ω k) P :=
    fun i j ↦ integrable_finsetSum _ fun k _ ↦ hint_prod i j k
  have hnorm_eq : ∀ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, e i ω k * e j ω k := fun ω ↦ by
    rw [hest ω, empiricalMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, inv_pow,
      EuclideanSpace.real_norm_sq_eq]; congr 1
    simp_rw [WithLp.ofLp_sum, Finset.sum_apply, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hm_est : AEStronglyMeasurable (proto.estimate x y) P := by
    have heq : proto.estimate x y = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Q.estimate i x y ω :=
      funext hest
    rw [heq]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦ (hmem i).aestronglyMeasurable).const_smul ((n : ℝ)⁻¹)
  have hint_sq : Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, e i ω k * e j ω k :=
      funext hnorm_eq
    rw [heq]
    exact (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ij i j).const_mul _
  let μ : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (∫ ω, Q.estimate i x y ω ∂P) - x i
  have hμ_coord : ∀ i (k : Fin d), μ i k = ∫ ω, e i ω k ∂P := fun i k ↦ by
    rw [show μ i = ∫ ω, e i ω ∂P by
      dsimp [μ, e]; rw [integral_sub ((hmem i).integrable one_le_two) (integrable_const (x i)),
        integral_const, probReal_univ, one_smul]]
    exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      ((hmem_e i).integrable one_le_two)).symm
  have hij_le : ∀ i j, ∫ ω, (∑ k : Fin d, e i ω k * e j ω k) ∂P ≤
      (if i = j then ∫ ω, ‖e i ω‖ ^ 2 ∂P else 0) + ∑ k : Fin d, μ i k * μ j k := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [show (fun ω ↦ ∑ k : Fin d, e i ω k * e i ω k) = fun ω ↦ ‖e i ω‖ ^ 2 from funext
        fun _ ↦ (Finset.sum_congr rfl fun _ _ ↦ (sq _).symm).trans
          (EuclideanSpace.real_norm_sq_eq _).symm]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    · simp only [hij, ite_false, zero_add, integral_finsetSum _ fun k _ ↦ hint_prod i j k]
      refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
      have hm : ∀ c : ℝ, Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ v k - c := fun c ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const).measurable
      have hk := (hind.indepFun hij).comp (hm (x i k)) (hm (x j k))
      dsimp only [Function.comp_def, e, PiLp.sub_apply] at hk ⊢
      rw [hk.integral_fun_mul_eq_mul_integral (hmem_ek i k).aestronglyMeasurable
        (hmem_ek j k).aestronglyMeasurable, hμ_coord i k, hμ_coord j k]; rfl
  have hsum_le : (∑ i : Fin n, ∫ ω, (∑ j : Fin n, ∑ k : Fin d, e i ω k * e j ω k) ∂P) ≤
      (∑ i : Fin n, ∫ ω, ‖e i ω‖ ^ 2 ∂P) + (n : ℝ) * ∑ i : Fin n, ‖μ i‖ ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).le.trans
        (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hij_le i j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have hswap : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, μ i k * μ j k =
        ∑ k : Fin d, (∑ i : Fin n, μ i k) ^ 2 := by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ μ _ k * μ j k)]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [sq, Finset.sum_mul_sum]
    have hcross : ∑ k : Fin d, (∑ i : Fin n, μ i k) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖μ i‖ ^ 2 :=
      (Finset.sum_le_sum (g := fun k ↦ (n : ℝ) * ∑ i : Fin n, μ i k ^ 2) fun k _ ↦
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ μ i k)).trans_eq
          (by simp)).trans_eq <| by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg ((n : ℝ) * ·)
          (Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.real_norm_sq_eq _).symm)
    linarith
  refine protocolMSE_le_ofReal hm_est hint_sq ?_
  simp_rw [hnorm_eq]; rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  refine (mul_le_mul_of_nonneg_left (hsum_le.trans (add_le_add (Finset.sum_le_sum fun i _ ↦ hα i)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hβ i) hn_pos.le)))
    (inv_nonneg.mpr (sq_nonneg (n : ℝ)))).trans_eq ?_
  rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne'])

/-- Worst-case per-client MSE and squared-bias decomposition for an SMP protocol driven by
independent client estimators (Lemma 2). -/
theorem protocolMSE_le_worstCase_of_iIndepFun {n d r : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {proto : SMPProtocol n d r Ω} {Q : ClientEstimator n d Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hest : ∀ ω, proto.estimate x y ω = (n : ℝ)⁻¹ • ∑ i : Fin n, Q.estimate i x y ω)
    (hxy : ValidDistances x y Δs Δc) (hind : iIndepFun (fun i ω ↦ Q.estimate i x y ω) P)
    (hmem : ∀ i, MemLp (fun ω ↦ Q.estimate i x y ω) 2 P) :
    protocolMSE P proto x y ≤
      ∑ i : Fin n, worstCaseMSE P Δs Δc Q i / ENNReal.ofReal ((n : ℝ) ^ 2) +
      ∑ i : Fin n, worstCaseSqBias P Δs Δc Q i / ENNReal.ofReal (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := protocolMSE_le_of_pointwise_iIndepFun hn hest hind hmem
    (αb := fun i ↦ ∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P)
    (βb := fun i ↦ ‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine h1.trans ?_
  have hα_nn : ∀ i : Fin n, 0 ≤ (∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P) / (n : ℝ) ^ 2 :=
    fun i ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  have hβ_nn : ∀ i : Fin n, 0 ≤ ‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2 / (n : ℝ) :=
    fun i ↦ div_nonneg (sq_nonneg _) hn_pos.le
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ hα_nn i)
      (Finset.sum_nonneg fun i _ ↦ hβ_nn i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hα_nn i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hβ_nn i)]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hn_pos)]
    exact ENNReal.div_le_div_right (integral_norm_sq_le_worstCaseMSE hxy
      (hmem i).aestronglyMeasurable
      (((hmem i).sub (memLp_const (x i))).integrable_norm_pow (by norm_num))) _
  · rw [ENNReal.ofReal_div_of_pos hn_pos]
    exact ENNReal.div_le_div_right (norm_sq_bias_le_worstCaseSqBias hxy
      ((hmem i).integrable one_le_two)) _

/-! ### Wyner-Ziv Resolution Parameters and Randomness Spaces -/

/-- Bit length $b = \lceil \log_2(2 + \sqrt{12 \ln n}) \rceil$ per selected coordinate. -/
noncomputable def wynerZivBits (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (2 + Real.sqrt (12 * Real.log n)))

/-- Unfolding lemma for `wynerZivBits`. -/
theorem wynerZivBits_def (n : ℕ) :
    wynerZivBits n = Nat.ceil (Real.logb 2 (2 + Real.sqrt (12 * Real.log n))) := by rfl

/-- Resolution parameter $k = 2^{\mathrm{wynerZivBits}(n)}$ of the Wyner-Ziv quantizer. -/
noncomputable def wynerZivK (n : ℕ) : ℕ := 2 ^ wynerZivBits n

/-- Unfolding lemma for `wynerZivK`. -/
theorem wynerZivK_def (n : ℕ) : wynerZivK n = 2 ^ wynerZivBits n := by rfl

/-- `wynerZivK n` is always nonzero. -/
scoped instance instNeZeroWynerZivK (n : ℕ) : NeZero (wynerZivK n) :=
  ⟨by rw [wynerZivK_def]; exact pow_ne_zero _ (by norm_num)⟩

/-- For all `n`, `1 ≤ wynerZivBits n`. -/
theorem one_le_wynerZivBits (n : ℕ) : 1 ≤ wynerZivBits n := by
  rw [wynerZivBits_def]; refine Nat.lt_ceil.mpr ?_
  have h1 : (1 : ℝ) ≤ Real.logb 2 (2 + Real.sqrt (12 * Real.log n)) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Real.sqrt_nonneg (12 * Real.log n)])
  exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h1

/-- At `n = 1`, `wynerZivBits 1 = 1`. -/
@[simp] theorem wynerZivBits_one : wynerZivBits 1 = 1 := by rw [wynerZivBits_def]; simp

/-- For `n ≥ 2`, `3 ≤ wynerZivBits n`. -/
theorem three_le_wynerZivBits {n : ℕ} (hn : 2 ≤ n) : 3 ≤ wynerZivBits n := by
  rw [wynerZivBits_def]
  have hlogn : 0.6931471803 < Real.log (n : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hsqrt : (2 : ℝ) < Real.sqrt (12 * Real.log n) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h4eq : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  exact Nat.lt_ceil.mpr <| by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
      (by linarith : (4 : ℝ) < 2 + Real.sqrt (12 * Real.log n))
    rw [h4eq] at hlt; simpa using hlt

/-- For all `n`, `2 ≤ wynerZivK n`. -/
theorem two_le_wynerZivK (n : ℕ) : 2 ≤ wynerZivK n :=
  wynerZivK_def n ▸ (pow_one 2).symm.trans_le
    (Nat.pow_le_pow_right (by norm_num) (one_le_wynerZivBits n))

/-- For `n ≥ 2`, `8 ≤ wynerZivK n`. -/
theorem eight_le_wynerZivK {n : ℕ} (hn : 2 ≤ n) : 8 ≤ wynerZivK n :=
  wynerZivK_def n ▸ (by norm_num : 8 = 2 ^ 3).trans_le
    (Nat.pow_le_pow_right (by norm_num) (three_le_wynerZivBits hn))

/-- Lower bound `2 + √(12 ln n) ≤ wynerZivK n`. -/
theorem two_add_sqrt_le_wynerZivK (n : ℕ) :
    2 + Real.sqrt (12 * Real.log n) ≤ (wynerZivK n : ℝ) := by
  have hpos : 0 < 2 + Real.sqrt (12 * Real.log n) := by
    linarith [Real.sqrt_nonneg (12 * Real.log n)]
  have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.le_ceil (Real.logb 2 (2 + Real.sqrt (12 * Real.log n))))
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at hr
  simpa [wynerZivK_def, wynerZivBits_def] using hr

/-- Single-client randomness tuple `(rSign, u, S)` (Rademacher signs, dither `u`, subset `S`). -/
abbrev ClientRand (d' : ℕ) : Type := (Fin d' → ℝ) × ℝ × Finset (Fin d')

/-- Product probability measure for a single client's randomness `(rSign, u, S)`. -/
noncomputable def clientRandMeasure (d' s : ℕ) : Measure (ClientRand d') :=
  (rademacherSignMeasure d').prod (unitIntervalMeasure.prod (uniformSubsetMeasure d' s))

/-- Unfolding lemma for `clientRandMeasure`. -/
theorem clientRandMeasure_def (d' s : ℕ) : clientRandMeasure d' s =
    (rademacherSignMeasure d').prod (unitIntervalMeasure.prod (uniformSubsetMeasure d' s)) := by rfl

/-- `clientRandMeasure d' s` is a probability measure whenever `s ≤ d'`. -/
theorem isProbabilityMeasure_clientRandMeasure {d' s : ℕ} (hsd : s ≤ d') :
    IsProbabilityMeasure (clientRandMeasure d' s) := by
  rw [clientRandMeasure_def]; have := isProbabilityMeasure_uniformSubsetMeasure hsd; infer_instance

/-- Joint product probability measure across all `n` clients. -/
noncomputable def wynerZivRandMeasure (n d' s : ℕ) : Measure (Fin n → ClientRand d') :=
  Measure.pi fun _ ↦ clientRandMeasure d' s

/-- Unfolding lemma for `wynerZivRandMeasure`. -/
theorem wynerZivRandMeasure_def (n d' s : ℕ) :
    wynerZivRandMeasure n d' s = Measure.pi fun _ ↦ clientRandMeasure d' s := by rfl

/-- `wynerZivRandMeasure n d' s` is a probability measure whenever `s ≤ d'`. -/
theorem isProbabilityMeasure_wynerZivRandMeasure (n : ℕ) {d' s : ℕ} (hsd : s ≤ d') :
    IsProbabilityMeasure (wynerZivRandMeasure n d' s) := by
  rw [wynerZivRandMeasure_def]; have := isProbabilityMeasure_clientRandMeasure hsd; infer_instance

/-! ### Rotated Modulo Quantizer and Moment Bounds -/

/-- The rotated modulo quantizer $Q_{\mathrm{M}, R}(x, h)$, applying `moduloQuantize`
coordinatewise after randomized Hadamard rotation and inverting the rotation. -/
noncomputable def rotatedModuloVec {d' : ℕ} (k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (rSign : Fin d' → ℝ) (u : ℝ)
    (x h : EuclideanSpace ℝ (Fin d')) : EuclideanSpace ℝ (Fin d') :=
  hadamardInvRotate W rSign (WithLp.toLp 2 fun j ↦
    moduloQuantize k ε (hadamardRotate W rSign h j) (hadamardRotate W rSign x j) u)

/-- Unfolding lemma for `rotatedModuloVec`. -/
theorem rotatedModuloVec_def {d' : ℕ} (k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (rSign : Fin d' → ℝ) (u : ℝ)
    (x h : EuclideanSpace ℝ (Fin d')) : rotatedModuloVec k ε W rSign u x h =
      hadamardInvRotate W rSign (WithLp.toLp 2 fun j ↦
        moduloQuantize k ε (hadamardRotate W rSign h j) (hadamardRotate W rSign x j) u) := by rfl

/-- Applying `hadamardRotate` to `rotatedModuloVec` recovers its quantized coordinates. -/
theorem hadamardRotate_rotatedModuloVec {d' : ℕ} (k : ℕ) [NeZero k] (ε : ℝ)
    {W : Matrix (Fin d') (Fin d') ℝ} {rSign : Fin d' → ℝ}
    (hW : W.IsHadamard) (hs : ∀ j, rSign j = 1 ∨ rSign j = -1) (u : ℝ)
    (x h : EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    hadamardRotate W rSign (rotatedModuloVec k ε W rSign u x h) j =
      moduloQuantize k ε (hadamardRotate W rSign h j) (hadamardRotate W rSign x j) u := by
  rw [rotatedModuloVec_def, hadamardRotate_hadamardInvRotate hW hs]

private theorem measurable_hadamardRotate_coord {d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (v : EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    Measurable (fun rSign : Fin d' → ℝ ↦ hadamardRotate W rSign v j) := by
  rw [show (fun rSign : Fin d' → ℝ ↦ hadamardRotate W rSign v j) =
      fun rSign ↦ (Real.sqrt d')⁻¹ * ∑ k : Fin d', W j k * (rSign k * v k) from
    funext fun rSign ↦ hadamardRotate_apply W rSign v j]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply k).mul measurable_const))

private theorem measurable_hadamardInvRotate_apply {α : Type*} [MeasurableSpace α] {d' : ℕ}
    (W : Matrix (Fin d') (Fin d') ℝ) {rSign : α → Fin d' → ℝ} {v : α → Fin d' → ℝ}
    (hr : Measurable rSign) (hv : ∀ j, Measurable fun a ↦ v a j) :
    Measurable (fun a ↦ hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))) := by
  refine (WithLp.measurable_toLp 2 (Fin d' → ℝ)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  rw [show (fun a ↦ (hadamardInvRotate W (rSign a) (WithLp.toLp 2 (v a))).ofLp k) =
      fun a ↦ (Real.sqrt d')⁻¹ * rSign a k * ∑ j : Fin d', W j k * v a j from
    funext fun a ↦ hadamardInvRotate_apply W (rSign a) (WithLp.toLp 2 (v a)) k]
  exact (measurable_const.mul ((measurable_pi_apply k).comp hr)).mul
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hv j))

/-- Joint measurability of `rotatedModuloVec` in `(rSign, u)`. -/
theorem measurable_rotatedModuloVec {d' : ℕ} (k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (x h : EuclideanSpace ℝ (Fin d')) :
    Measurable (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x h) :=
  measurable_hadamardInvRotate_apply W (measurable_fst (α := Fin d' → ℝ) (β := ℝ)) fun j ↦
    measurable_moduloQuantize_comp k ε ((measurable_hadamardRotate_coord W h j).comp measurable_fst)
      ((measurable_hadamardRotate_coord W x j).comp measurable_fst) measurable_snd

/-- Tail-error coefficient appearing in the single-client moment bounds of `rotatedModuloVec`. -/
noncomputable def wynerZivTailCoeff (n : ℕ) : ℝ :=
  24 * ((wynerZivK n : ℝ) / ((wynerZivK n : ℝ) - 2)) ^ 2 * Real.log (Real.sqrt n) *
      (n : ℝ) ^ (-(3 : ℝ) / 2) +
    4 * (2 + 6 * Real.log (Real.sqrt n)) * (n : ℝ) ^ (-(3 : ℝ) / 2)

/-- Unfolding lemma for `wynerZivTailCoeff`. -/
theorem wynerZivTailCoeff_def (n : ℕ) : wynerZivTailCoeff n =
    24 * ((wynerZivK n : ℝ) / ((wynerZivK n : ℝ) - 2)) ^ 2 * Real.log (Real.sqrt n) *
        (n : ℝ) ^ (-(3 : ℝ) / 2) +
      4 * (2 + 6 * Real.log (Real.sqrt n)) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by rfl

/-- Nonnegativity of `wynerZivTailCoeff` for `n ≥ 1`. -/
theorem wynerZivTailCoeff_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ wynerZivTailCoeff n := by
  rw [wynerZivTailCoeff_def]
  have hlog : 0 ≤ Real.log (Real.sqrt n) :=
    Real.log_nonneg (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
  positivity

private noncomputable def rotModErr {d' : ℕ} (k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (x h : EuclideanSpace ℝ (Fin d'))
    (s : Fin d' → ℝ) (u : ℝ) (j : Fin d') : ℝ :=
  moduloQuantize k ε (hadamardRotate W s h j) (hadamardRotate W s x j) u - hadamardRotate W s x j

private lemma abs_rotModErr_le {d' : ℕ} (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) {s : Fin d' → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1) (x h : EuclideanSpace ℝ (Fin d')) (u : ℝ) (j : Fin d') :
    |rotModErr k ε W x h s u j| ≤ (k : ℝ) * ε / 2 + ‖x - h‖ := by
  have hdx : |hadamardRotate W s (x - h) j| ≤ ‖x - h‖ := by
    simpa [Real.norm_eq_abs, norm_hadamardRotate hW hs] using
      PiLp.norm_apply_le (hadamardRotate W s (x - h)) j
  rw [show rotModErr k ε W x h s u j = (moduloQuantize k ε (hadamardRotate W s h j)
      (hadamardRotate W s x j) u - hadamardRotate W s h j) - hadamardRotate W s (x - h) j by
    dsimp [rotModErr]; rw [hadamardRotate_sub, PiLp.sub_apply]; ring]
  exact (abs_sub _ _).trans (add_le_add (abs_moduloQuantize_sub_h_le k hε _ _ u) hdx)

private lemma integrable_rotModErr_tail {d' : ℕ} (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 ≤ ε)
    (Δ' : ℝ) {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (x h : EuclideanSpace ℝ (Fin d')) (j : Fin d') :
    Integrable (fun s : Fin d' → ℝ ↦ (if Δ' < |hadamardRotate W s (x - h) j| then (1 : ℝ) else 0) *
      ∫ u, rotModErr k ε W x h s u j ^ 2 ∂unitIntervalMeasure) (rademacherSignMeasure d') := by
  have hg_int : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ rotModErr k ε W x h p.1 p.2 j ^ 2)
      ((rademacherSignMeasure d').prod unitIntervalMeasure) :=
    Integrable.of_bound (((measurable_moduloQuantize_comp k ε
      ((measurable_hadamardRotate_coord W h j).comp measurable_fst)
      ((measurable_hadamardRotate_coord W x j).comp measurable_fst) measurable_snd).sub
      ((measurable_hadamardRotate_coord W x j).comp measurable_fst)).pow_const
      2).aestronglyMeasurable (((k : ℝ) * ε / 2 + ‖x - h‖) ^ 2)
      (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_sign_rademacherSignMeasure d')] with p hp
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_rotModErr_le k hε hW hp x h p.2 j) 2)
  have hleft := hg_int.integral_prod_left
  refine hleft.mono ((Measurable.ite (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_hadamardRotate_coord W (x - h) j)))
    measurable_const measurable_const).aestronglyMeasurable.mul hleft.aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_)
  have hnn : 0 ≤ ∫ u, rotModErr k ε W x h s u j ^ 2 ∂unitIntervalMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  split_ifs <;> simp only [one_mul, zero_mul, norm_zero, Real.norm_of_nonneg hnn]
  exacts [le_rfl, hnn]

private lemma rotatedModuloVec_tail_integral_le {n d' : ℕ} (hn : 2 ≤ n) (hd' : 1 ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x h : EuclideanSpace ℝ (Fin d')} {Δ : ℝ} (hΔ : 0 < Δ) (hxh : ‖x - h‖ ≤ Δ) :
    let Δ' : ℝ := Real.sqrt (6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((wynerZivK n : ℝ) - 2)
    ∑ j : Fin d', ∫ s, (if Δ' < |hadamardRotate W s (x - h) j| then (1 : ℝ) else 0) *
        ∫ u, rotModErr (wynerZivK n) ε W x h s u j ^ 2 ∂unitIntervalMeasure
        ∂rademacherSignMeasure d' ≤ wynerZivTailCoeff n * Δ ^ 2 := by
  intro Δ' ε
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd'_pos : (0 : ℝ) < d' := by positivity
  have hk8 : (8 : ℝ) ≤ (wynerZivK n : ℝ) := by exact_mod_cast eight_le_wynerZivK hn
  have hlog_pos : 0 < Real.log (Real.sqrt n) := Real.log_pos (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hn))
  have hΔ'sq : Δ' ^ 2 = 6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) :=
    Real.sq_sqrt (by positivity)
  have hΔ'_nonneg : 0 ≤ Δ' := Real.sqrt_nonneg _
  have hε_pos : 0 < ε := div_pos (by positivity) (by linarith)
  have hexp_eq : Real.exp (-Δ' ^ 2 * (d' : ℝ) / (2 * Δ ^ 2)) = (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [hΔ'sq, Real.log_sqrt hn_pos.le, show -(6 * (Δ ^ 2 / (d' : ℝ)) *
        (Real.log (n : ℝ) / 2)) * (d' : ℝ) / (2 * Δ ^ 2) = Real.log (n : ℝ) * (-(3 : ℝ) / 2) by
      field_simp [hΔ.ne', hd'_pos.ne']; ring, ← Real.rpow_def_of_pos hn_pos]
  have hpt_u : ∀ s j, ∫ u, rotModErr (wynerZivK n) ε W x h s u j ^ 2 ∂unitIntervalMeasure ≤
      2 * ((wynerZivK n : ℝ) * ε / 2) ^ 2 + 2 * (hadamardRotate W s (x - h) j) ^ 2 := fun s j ↦ by
    refine (integral_mono (integrable_moduloQuantize_sub_sq _ ε _ _) (integrable_const _)
      fun u ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    set a := moduloQuantize (wynerZivK n) ε (hadamardRotate W s h j)
      (hadamardRotate W s x j) u - hadamardRotate W s h j
    have ha2 : a ^ 2 ≤ ((wynerZivK n : ℝ) * ε / 2) ^ 2 :=
      sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_moduloQuantize_sub_h_le _ hε_pos.le _ _ u) 2
    rw [show moduloQuantize (wynerZivK n) ε (hadamardRotate W s h j) (hadamardRotate W s x j) u -
        hadamardRotate W s x j = a - hadamardRotate W s (x - h) j by
      dsimp [a]; rw [hadamardRotate_sub, PiLp.sub_apply]; ring]
    nlinarith [sq_nonneg (a + hadamardRotate W s (x - h) j)]
  let Bj : ℝ := 4 * ((wynerZivK n : ℝ) * ε / 2) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) +
    4 * (2 * (Δ ^ 2 / (d' : ℝ)) + Δ' ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2)
  have hj_le : ∀ j : Fin d', ∫ s, (if Δ' < |hadamardRotate W s (x - h) j| then (1 : ℝ) else 0) *
      ∫ u, rotModErr (wynerZivK n) ε W x h s u j ^ 2 ∂unitIntervalMeasure
      ∂rademacherSignMeasure d' ≤ Bj := fun j ↦ by
    let Z : (Fin d' → ℝ) → ℝ := fun s ↦ hadamardRotate W s (x - h) j
    have hZ_sg := hasSubgaussianMGF_hadamardRotate_coord hW (x - h) j
    have hZ_meas : Measurable Z := measurable_hadamardRotate_coord W (x - h) j
    have hset : MeasurableSet {s : Fin d' → ℝ | Δ' < |Z s|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ_meas)
    let c : ℝ := 2 * ((wynerZivK n : ℝ) * ε / 2) ^ 2
    have ha : Integrable ({s : Fin d' → ℝ | Δ' < |Z s|}.indicator (fun _ ↦ c))
        (rademacherSignMeasure d') := (integrable_const c).indicator hset
    have hb : Integrable (fun s : Fin d' → ℝ ↦
        2 * (Z s ^ 2 * (if Δ' < |Z s| then (1 : ℝ) else 0))) (rademacherSignMeasure d') :=
      ((hZ_sg.memLp 2).integrable_sq.mono (((hZ_meas.pow_const 2).mul (Measurable.ite hset
        measurable_const measurable_const)).aestronglyMeasurable) (ae_of_all _ fun s ↦ by
          change ‖Z s ^ 2 * if Δ' < |Z s| then (1 : ℝ) else 0‖ ≤ ‖Z s ^ 2‖
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)),
            Real.norm_of_nonneg (sq_nonneg _)]; split_ifs <;> simp [sq_nonneg])).const_mul 2
    have hbound_int : Integrable (fun s : Fin d' → ℝ ↦
        (if Δ' < |Z s| then (1 : ℝ) else 0) * (c + 2 * Z s ^ 2)) (rademacherSignMeasure d') :=
      (ha.add hb).congr (ae_of_all _ fun s ↦ by
        simp only [Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring)
    have h1 := integral_mono (integrable_rotModErr_tail (wynerZivK n) hε_pos.le Δ' hW x h j)
      hbound_int fun s ↦ by
        dsimp only [c, Z]; split_ifs; exacts [by simpa only [one_mul] using hpt_u s j, by simp]
    have hsplit : ∫ s, (if Δ' < |Z s| then (1 : ℝ) else 0) * (c + 2 * Z s ^ 2)
          ∂rademacherSignMeasure d' = (rademacherSignMeasure d').real {s | Δ' < |Z s|} * c +
          2 * ∫ s, Z s ^ 2 * (if Δ' < |Z s| then (1 : ℝ) else 0) ∂rademacherSignMeasure d' := by
      rw [show (fun s : Fin d' → ℝ ↦ (if Δ' < |Z s| then (1 : ℝ) else 0) * (c + 2 * Z s ^ 2)) =
          fun s ↦ {s | Δ' < |Z s|}.indicator (fun _ ↦ c) s +
            2 * (Z s ^ 2 * (if Δ' < |Z s| then (1 : ℝ) else 0)) from funext fun s ↦ by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring,
        integral_add ha hb, integral_indicator hset, setIntegral_const, smul_eq_mul,
        integral_const_mul]
    have htail1 : (rademacherSignMeasure d').real {s | Δ' < |Z s|} * c ≤
        4 * ((wynerZivK n : ℝ) * ε / 2) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      have hprob := (measureReal_mono (s₁ := {s | Δ' < |Z s|}) (s₂ := {s | Δ' ≤ |Z s|})
        (fun _ (hs : Δ' < |Z _|) ↦ le_of_lt hs) (measure_ne_top _ _)).trans
        (hadamardRotate_coord_tail hW hxh hΔ'_nonneg hΔ j)
      exact (mul_le_mul_of_nonneg_right (hexp_eq ▸ hprob) (by positivity)).trans_eq
        (by dsimp [c]; ring)
    have htail2 : 2 * ∫ s, Z s ^ 2 * (if Δ' < |Z s| then (1 : ℝ) else 0)
          ∂rademacherSignMeasure d' ≤
        4 * (2 * (Δ ^ 2 / (d' : ℝ)) + Δ' ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      by_cases h0 : ‖x - h‖ = 0
      · simp only [Z, norm_eq_zero.mp h0, hadamardRotate_zero, PiLp.zero_apply,
          zero_pow two_ne_zero, zero_mul, integral_zero, mul_zero]; positivity
      · have hnorm_pos : 0 < ‖x - h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hσ_le : ‖x - h‖ ^ 2 / (d' : ℝ) ≤ Δ ^ 2 / (d' : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hnorm_pos.le hxh 2) hd'_pos.le
        have hexp_le : Real.exp (-Δ' ^ 2 / (2 * (‖x - h‖ ^ 2 / (d' : ℝ)))) ≤
            (n : ℝ) ^ (-(3 : ℝ) / 2) := hexp_eq ▸ Real.exp_le_exp.mpr (by
          rw [show -Δ' ^ 2 * (d' : ℝ) / (2 * Δ ^ 2) = -Δ' ^ 2 / (2 * (Δ ^ 2 / (d' : ℝ))) by
            field_simp, neg_div, neg_div, neg_le_neg_iff]; gcongr)
        have hsg : ∫ s, Z s ^ 2 * (if Δ' < |Z s| then (1 : ℝ) else 0) ∂rademacherSignMeasure d' ≤
            2 * (2 * (‖x - h‖ ^ 2 / (d' : ℝ)) + Δ' ^ 2) *
              Real.exp (-Δ' ^ 2 / (2 * (‖x - h‖ ^ 2 / (d' : ℝ)))) :=
          integral_sq_indicator_gt_subgaussian hZ_sg hΔ'_nonneg
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left
          (by linarith : 2 * (‖x - h‖ ^ 2 / (d' : ℝ)) + Δ' ^ 2 ≤ 2 * (Δ ^ 2 / (d' : ℝ)) + Δ' ^ 2)
          (by norm_num : (0 : ℝ) ≤ 2)) hexp_le (Real.exp_pos _).le (by positivity)
        linarith
    exact h1.trans (hsplit.symm ▸ add_le_add htail1 htail2)
  refine (Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Bj]
  rw [wynerZivTailCoeff_def, show ((wynerZivK n : ℝ) * ε / 2) ^ 2 = ((wynerZivK n : ℝ) /
      ((wynerZivK n : ℝ) - 2)) ^ 2 * (6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n)) by
      dsimp [ε]; rw [← hΔ'sq]; ring, hΔ'sq]
  field_simp [hd'_pos.ne']; ring

private noncomputable def hadamardRotateCLM {d' : ℕ} (W : Matrix (Fin d') (Fin d') ℝ)
    (s : Fin d' → ℝ) : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d') :=
  LinearMap.toContinuousLinearMap
    { toFun := hadamardRotate W s, map_add' := hadamardRotate_add W s,
      map_smul' := hadamardRotate_smul W s }

/-- Single-client MSE and squared-bias upper bounds for `rotatedModuloVec`. -/
theorem rotatedModuloVec_mse_and_bias_le {n d' : ℕ} (hn : 2 ≤ n) (hd' : 1 ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x h : EuclideanSpace ℝ (Fin d')} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hxh : ‖x - h‖ ≤ Δ) :
    let k : ℕ := wynerZivK n
    let Δ' : ℝ := Real.sqrt (6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x h) P ∧
    Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2) P ∧
    (∫ p : (Fin d' → ℝ) × ℝ, ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2 ∂P ≤
      (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + wynerZivTailCoeff n) * Δ ^ 2) ∧
    (‖(∫ p : (Fin d' → ℝ) × ℝ, rotatedModuloVec k ε W p.1 p.2 x h ∂P) - x‖ ^ 2 ≤
      wynerZivTailCoeff n * Δ ^ 2) := by
  intro k Δ' ε P
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast eight_le_wynerZivK hn
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hε_nonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hmeas_vec := measurable_rotatedModuloVec k ε W x h
  have hnorm_bnd : ∀ p : (Fin d' → ℝ) × ℝ, (∀ j, p.1 j = 1 ∨ p.1 j = -1) →
      ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ≤ Real.sqrt d' * ((k : ℝ) * ε / 2 + ‖x - h‖) :=
    fun p hp ↦ by
      rw [← norm_hadamardRotate hW hp, hadamardRotate_sub, EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ : Fin d' ↦
          ((k : ℝ) * ε / 2 + ‖x - h‖) ^ 2) fun j _ ↦ by
        rw [PiLp.sub_apply, hadamardRotate_rotatedModuloVec k ε hW hp, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_rotModErr_le k hε_nonneg hW hp x h p.2 j) 2)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg d'), Real.sqrt_sq (by positivity)]
  have hae : ∀ᵐ p : (Fin d' → ℝ) × ℝ ∂P, ∀ j, p.1 j = 1 ∨ p.1 j = -1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')
  have hint_sub : Integrable
      (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x h - x) P :=
    Integrable.of_bound (hmeas_vec.sub measurable_const).aestronglyMeasurable
      (Real.sqrt d' * ((k : ℝ) * ε / 2 + ‖x - h‖)) (hae.mono fun p hp ↦ hnorm_bnd p hp)
  have hint_vec : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x h) P :=
    (hint_sub.add (integrable_const x)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  have hint_sq : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
      ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2) P :=
    Integrable.of_bound ((hmeas_vec.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      ((Real.sqrt d' * ((k : ℝ) * ε / 2 + ‖x - h‖)) ^ 2) (hae.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_bnd p hp) 2)
  refine ⟨hint_vec, hint_sq, ?_⟩
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · obtain rfl : x = h := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hxh (norm_nonneg _)))
    have hae_eq : (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x x) =ᵐ[P]
        fun _ ↦ x := hae.mono fun p hp ↦ by
      dsimp only; rw [rotatedModuloVec_def, show ε = 0 by simp [ε, Δ']]
      simp only [moduloQuantize_of_nonpos (le_refl 0)]
      exact hadamardInvRotate_hadamardRotate hW hp x
    refine ⟨?_, by rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]; simp⟩
    have h0 : (fun p : (Fin d' → ℝ) × ℝ ↦ ‖rotatedModuloVec k ε W p.1 p.2 x x - x‖ ^ 2) =ᵐ[P]
        fun _ ↦ 0 := hae_eq.mono fun p hp ↦ by dsimp only at hp ⊢; simp [hp]
    rw [integral_congr_ae h0, integral_zero]; norm_num
  · have hd'_pos : (0 : ℝ) < d' := by positivity
    have hlog_pos : 0 < Real.log (Real.sqrt n) := Real.log_pos (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hn))
    have hΔ'sq : Δ' ^ 2 = 6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) :=
      Real.sq_sqrt (by positivity)
    have hkε_cond : 2 * (ε + Δ') ≤ (k : ℝ) * ε := by
      dsimp [ε]; field_simp [hk2_pos.ne']; ring_nf; rfl
    let F : (Fin d' → ℝ) → ℝ → EuclideanSpace ℝ (Fin d') :=
      fun s u ↦ rotatedModuloVec k ε W s u x h - x
    let T : Fin d' → (Fin d' → ℝ) → ℝ := fun j s ↦
      (if Δ' < |hadamardRotate W s (x - h) j| then (1 : ℝ) else 0) *
        ∫ u, rotModErr k ε W x h s u j ^ 2 ∂unitIntervalMeasure
    have hint_tail : ∀ j : Fin d', Integrable (T j) (rademacherSignMeasure d') :=
      fun j ↦ integrable_rotModErr_tail k hε_nonneg Δ' hW x h j
    have htail_bd := rotatedModuloVec_tail_integral_le hn hd' hW hΔ_pos hxh
    have hF_mse : ∫ p : (Fin d' → ℝ) × ℝ, ‖F p.1 p.2‖ ^ 2 ∂P ≤
        (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + wynerZivTailCoeff n) * Δ ^ 2 := by
      have hsq_left : Integrable (fun s : Fin d' → ℝ ↦
          ∫ u, ‖F s u‖ ^ 2 ∂unitIntervalMeasure) (rademacherSignMeasure d') := by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using hint_sq.integral_prod_left
      rw [integral_prod (fun p : (Fin d' → ℝ) × ℝ ↦ ‖F p.1 p.2‖ ^ 2) hint_sq]
      have hae_s : ∀ᵐ s ∂rademacherSignMeasure d',
          ∫ u, ‖F s u‖ ^ 2 ∂unitIntervalMeasure ≤ ∑ j : Fin d', (ε ^ 2 / 4 + T j s) := by
        filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
        rw [show (fun u ↦ ‖F s u‖ ^ 2) = fun u ↦ ∑ j : Fin d', rotModErr k ε W x h s u j ^ 2 from
          funext fun u ↦ by
            dsimp [F, rotModErr]
            rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [PiLp.sub_apply, hadamardRotate_rotatedModuloVec k ε hW hs]]
        dsimp [rotModErr]
        rw [integral_finsetSum _ fun j _ ↦ integrable_moduloQuantize_sub_sq k ε _ _]
        refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp [T, rotModErr]
        by_cases htail : Δ' < |hadamardRotate W s (x - h) j|
        · simp only [htail, ↓reduceIte, one_mul]; linarith [sq_nonneg ε]
        · simp only [htail, ↓reduceIte, zero_mul, add_zero]
          exact integral_moduloQuantize_sub_sq_le hε_nonneg hkε_cond
            (by rw [← PiLp.sub_apply, ← hadamardRotate_sub]; exact not_lt.mp htail)
      have hfirst : (d' : ℝ) * (ε ^ 2 / 4) =
          6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 * Δ ^ 2 := by
        dsimp [ε]; rw [div_pow, mul_pow, div_div, hΔ'sq]
        field_simp [hd'_pos.ne', hk2_pos.ne']; ring
      have hint_sum : ∀ j, Integrable (fun s ↦ ε ^ 2 / 4 + T j s) (rademacherSignMeasure d') :=
        fun j ↦ (integrable_const _).add (hint_tail j)
      refine (integral_mono_ae hsq_left (integrable_finsetSum _ fun j _ ↦ hint_sum j)
        hae_s).trans ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_sum j]
      simp_rw [fun j ↦ integral_add (integrable_const (ε ^ 2 / 4)) (hint_tail j), integral_const,
        probReal_univ, one_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [k, ε] at htail_bd ⊢; linarith
    refine ⟨hF_mse, ?_⟩
    rw [show (∫ p : (Fin d' → ℝ) × ℝ, rotatedModuloVec k ε W p.1 p.2 x h ∂P) - x =
        ∫ p : (Fin d' → ℝ) × ℝ, F p.1 p.2 ∂P by
      dsimp [F]; rw [integral_sub hint_vec (integrable_const x), integral_const,
        probReal_univ, one_smul],
      integral_prod (fun p : (Fin d' → ℝ) × ℝ ↦ F p.1 p.2) hint_sub]
    have hF_left := hint_sub.integral_prod_left
    have hint_Fs_of : ∀ s, (∀ j, s j = 1 ∨ s j = -1) →
        Integrable (fun u ↦ F s u) unitIntervalMeasure := fun s hs ↦
      Integrable.of_bound ((hmeas_vec.comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).aestronglyMeasurable (Real.sqrt d' * ((k : ℝ) * ε / 2 + ‖x - h‖))
        (ae_of_all _ fun u ↦ hnorm_bnd (s, u) hs)
    have hae_s_bias : ∀ᵐ s ∂rademacherSignMeasure d',
        ‖∫ u, F s u ∂unitIntervalMeasure‖ ^ 2 ≤ ∑ j : Fin d', T j s := by
      filter_upwards [ae_sign_rademacherSignMeasure d'] with s hs
      have hint_Fs := hint_Fs_of s hs
      have hrot_eq : ‖∫ u, F s u ∂unitIntervalMeasure‖ ^ 2 =
          ‖∫ u, hadamardRotateCLM W s (F s u) ∂unitIntervalMeasure‖ ^ 2 := by
        rw [(hadamardRotateCLM W s).integral_comp_comm hint_Fs]
        change _ = ‖hadamardRotate W s (∫ u, F s u ∂unitIntervalMeasure)‖ ^ 2
        rw [norm_hadamardRotate hW hs]
      rw [hrot_eq, EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show (∫ u, hadamardRotateCLM W s (F s u) ∂unitIntervalMeasure) j =
          ∫ u, rotModErr k ε W x h s u j ∂unitIntervalMeasure from
        (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d') →L[ℝ] ℝ).integral_comp_comm
            ((hadamardRotateCLM W s).integrable_comp hint_Fs)).symm).trans
          (integral_congr_ae (ae_of_all _ fun u ↦ by
            change (hadamardRotate W s (F s u)) j = _; dsimp [F, rotModErr]
            rw [hadamardRotate_sub, PiLp.sub_apply, hadamardRotate_rotatedModuloVec k ε hW hs]))]
      dsimp [T, rotModErr]
      by_cases htail : Δ' < |hadamardRotate W s (x - h) j|
      · simp only [htail, ↓reduceIte, one_mul]; exact sq_integral_le_integral_sq
          ((integrable_moduloQuantize k ε _ _).sub (integrable_const _))
          (integrable_moduloQuantize_sub_sq k ε _ _)
      · simp only [htail, ↓reduceIte, zero_mul]
        have hxhj : |hadamardRotate W s x j - hadamardRotate W s h j| ≤ Δ' := by
          rw [← PiLp.sub_apply, ← hadamardRotate_sub]; exact not_lt.mp htail
        rw [show ∫ u, (moduloQuantize k ε (hadamardRotate W s h j) (hadamardRotate W s x j) u -
            hadamardRotate W s x j) ∂unitIntervalMeasure = 0 by
          rw [integral_sub (integrable_moduloQuantize k ε _ _) (integrable_const _),
            integral_moduloQuantize hε_nonneg hkε_cond hxhj, integral_const, probReal_univ,
            one_smul, sub_self]]; norm_num
    have hmean_int : Integrable (fun s : Fin d' → ℝ ↦
        ‖∫ u, F s u ∂unitIntervalMeasure‖ ^ 2) (rademacherSignMeasure d') :=
      Integrable.of_bound (hF_left.aestronglyMeasurable.norm.pow 2)
        ((Real.sqrt d' * ((k : ℝ) * ε / 2 + ‖x - h‖)) ^ 2)
        ((ae_sign_rademacherSignMeasure d').mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans
            ((integral_mono (hint_Fs_of s hs).norm (integrable_const _) fun u ↦
              hnorm_bnd (s, u) hs).trans_eq (by rw [integral_const, probReal_univ, one_smul]))) 2)
    refine (sq_integral_norm_le_integral_norm_sq hF_left hmean_int).trans
      ((integral_mono_ae hmean_int (integrable_finsetSum _ fun j _ ↦ hint_tail j)
        hae_s_bias).trans ?_)
    rw [integral_finsetSum _ fun j _ ↦ hint_tail j]; exact htail_bd

/-! ### Subsampled Wyner-Ziv Vector Estimator and Moment Bounds -/

/-- The Wyner-Ziv quantized vector $Q_{\mathrm{WZ}}(x, h)$, combining randomized Hadamard
rotation, coordinatewise modulo quantization, and uniform $s$-subset subsampling. -/
noncomputable def wynerZivVec {d' : ℕ} (s k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (ω : ClientRand d')
    (x h : EuclideanSpace ℝ (Fin d')) : EuclideanSpace ℝ (Fin d') :=
  subsampleRotatedVec W ω.1 ((s : ℝ) / (d' : ℝ))⁻¹ ω.2.2
    (WithLp.toLp 2 fun j ↦
      moduloQuantize k ε (hadamardRotate W ω.1 h j) (hadamardRotate W ω.1 x j) ω.2.1) h

/-- Unfolding lemma for `wynerZivVec`. -/
theorem wynerZivVec_def {d' : ℕ} (s k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (ω : ClientRand d') (x h : EuclideanSpace ℝ (Fin d')) :
    wynerZivVec s k ε W ω x h =
      subsampleRotatedVec W ω.1 ((s : ℝ) / (d' : ℝ))⁻¹ ω.2.2 (WithLp.toLp 2 fun j ↦
        moduloQuantize k ε (hadamardRotate W ω.1 h j) (hadamardRotate W ω.1 x j) ω.2.1) h := by
  rfl

/-- Measurability of `wynerZivVec` on `ClientRand d'`. -/
theorem measurable_wynerZivVec {d' : ℕ} (s k : ℕ) [NeZero k] (ε : ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (x h : EuclideanSpace ℝ (Fin d')) :
    Measurable (fun ω : ClientRand d' ↦ wynerZivVec s k ε W ω x h) := by
  rw [show (fun ω : ClientRand d' ↦ wynerZivVec s k ε W ω x h) =
      fun ω ↦ hadamardInvRotate W ω.1 (WithLp.toLp 2 fun j ↦
        (hadamardRotate W ω.1 h) j + if j ∈ ω.2.2 then
          ((s : ℝ) / (d' : ℝ))⁻¹ * (moduloQuantize k ε (hadamardRotate W ω.1 h j)
            (hadamardRotate W ω.1 x j) ω.2.1 - (hadamardRotate W ω.1 h) j) else 0) from
    funext fun ω ↦ by rw [wynerZivVec_def, subsampleRotatedVec_def]]
  have h1 : Measurable (fun ω : ClientRand d' ↦ ω.1) := measurable_fst
  refine measurable_hadamardInvRotate_apply W h1 fun j ↦ ?_
  have hRh := (measurable_hadamardRotate_coord W h j).comp h1
  have hq := measurable_moduloQuantize_comp k ε hRh
    ((measurable_hadamardRotate_coord W x j).comp h1)
    ((measurable_fst (α := ℝ) (β := Finset (Fin d'))).comp measurable_snd)
  exact hRh.add (Measurable.ite
    ((measurableSet_mem_finset j).preimage (measurable_snd.comp measurable_snd))
    (measurable_const.mul (hq.sub hRh)) measurable_const)

/-- `L^2`-integrability and moment bounds for `wynerZivVec` under `clientRandMeasure d' s`. -/
theorem wynerZivVec_mse_and_bias_le {n d' s : ℕ} (hn : 2 ≤ n) (hs_pos : 1 ≤ s) (hsd' : s ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x h : EuclideanSpace ℝ (Fin d')} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hxh : ‖x - h‖ ≤ Δ) :
    let k : ℕ := wynerZivK n
    let Δ' : ℝ := Real.sqrt (6 * (Δ ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
    let P := clientRandMeasure d' s
    MemLp (fun ω : ClientRand d' ↦ wynerZivVec s k ε W ω x h) 2 P ∧
    (∫ ω : ClientRand d', ‖wynerZivVec s k ε W ω x h - x‖ ^ 2 ∂P ≤ ((d' : ℝ) / (s : ℝ)) *
      (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + wynerZivTailCoeff n + 1 +
        2 * Real.sqrt (wynerZivTailCoeff n)) * Δ ^ 2) ∧
    (‖(∫ ω : ClientRand d', wynerZivVec s k ε W ω x h ∂P) - x‖ ^ 2 ≤
      wynerZivTailCoeff n * Δ ^ 2) := by
  intro k Δ' ε P
  have hd' : 1 ≤ d' := le_trans hs_pos hsd'
  set μ : ℝ := (s : ℝ) / (d' : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hμ_le_one : μ ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < d')).mpr (by exact_mod_cast hsd')
  have : IsProbabilityMeasure (uniformSubsetMeasure d' s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd'
  have : IsProbabilityMeasure P := isProbabilityMeasure_clientRandMeasure hsd'
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast eight_le_wynerZivK hn
  have hε_nonneg : 0 ≤ ε := by dsimp [ε]; exact div_nonneg (by positivity) (by linarith)
  let C : ℝ := Real.sqrt d' * (μ⁻¹ * ((k : ℝ) * ε / 2)) + ‖x - h‖
  have hnorm_bnd : ∀ ω : ClientRand d', (∀ j, ω.1 j = 1 ∨ ω.1 j = -1) →
      ‖wynerZivVec s k ε W ω x h - x‖ ≤ C := fun ω hsign ↦ by
    refine (norm_sub_le_norm_sub_add_norm_sub _ h _).trans
      (add_le_add ?_ (by rw [norm_sub_rev]))
    rw [← norm_hadamardRotate hW hsign, hadamardRotate_sub, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ : Fin d' ↦
        (μ⁻¹ * ((k : ℝ) * ε / 2)) ^ 2) fun j _ ↦ by
      rw [PiLp.sub_apply, wynerZivVec_def, hadamardRotate_subsampleRotatedVec hW hsign,
        Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only; split_ifs
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
        exact mul_le_mul_of_nonneg_left (abs_moduloQuantize_sub_h_le k hε_nonneg _ _ ω.2.1)
          (inv_nonneg.mpr hμ_pos.le)
      · simp only [add_zero, sub_self, abs_zero]; positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg d'), Real.sqrt_sq (by positivity)]
  have hmem_wz : MemLp (fun ω : ClientRand d' ↦ wynerZivVec s k ε W ω x h) 2 P :=
    ((MemLp.of_bound
      ((measurable_wynerZivVec s k ε W x h).sub measurable_const).aestronglyMeasurable
      C (by filter_upwards [Measure.quasiMeasurePreserving_fst.ae
              (ae_sign_rademacherSignMeasure d')] with ω hs; exact hnorm_bnd ω hs)).add
      (memLp_const x)).ae_eq (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  rcases rotatedModuloVec_mse_and_bias_le hn hd' hW hΔ hxh with
    ⟨hmr_int, hmr_sq_int, hmr_mse, hmr_bias⟩
  let P_ru := (rademacherSignMeasure d').prod unitIntervalMeasure
  have : IsProbabilityMeasure P_ru := by dsimp [P_ru]; infer_instance
  let eAssoc : ((Fin d' → ℝ) × ℝ) × Finset (Fin d') ≃ᵐ ClientRand d' := MeasurableEquiv.prodAssoc
  have hmp := measurePreserving_prodAssoc (rademacherSignMeasure d') unitIntervalMeasure
    (uniformSubsetMeasure d' s)
  have hP_eq : P = (rademacherSignMeasure d').prod
      (unitIntervalMeasure.prod (uniformSubsetMeasure d' s)) := clientRandMeasure_def d' s
  have hint_assoc : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ClientRand d' → G},
      Integrable g P →
      Integrable (fun z ↦ g (eAssoc z)) (P_ru.prod (uniformSubsetMeasure d' s)) :=
    fun hg ↦ (hmp.integrable_comp_emb eAssoc.measurableEmbedding).mpr (hP_eq ▸ hg)
  have hmr_sub_int : Integrable
      (fun p : (Fin d' → ℝ) × ℝ ↦ rotatedModuloVec k ε W p.1 p.2 x h - x) P_ru :=
    hmr_int.sub (integrable_const x)
  have hsq_mu_int : Integrable
      (fun p : (Fin d' → ℝ) × ℝ ↦ μ⁻¹ * ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2) P_ru :=
    hmr_sq_int.const_mul μ⁻¹
  refine ⟨hmem_wz, ?_, ?_⟩
  · rw [hP_eq, ← hmp.integral_comp' (g := fun ω ↦ ‖wynerZivVec s k ε W ω x h - x‖ ^ 2),
      integral_prod _ (hint_assoc (g := fun ω ↦ ‖wynerZivVec s k ε W ω x h - x‖ ^ 2)
        ((hmem_wz.sub (memLp_const x)).integrable_norm_pow (by norm_num)))]
    have hae_p : ∀ᵐ p ∂P_ru,
        (∫ S, ‖wynerZivVec s k ε W (eAssoc (p, S)) x h - x‖ ^ 2 ∂uniformSubsetMeasure d' s) =
        μ⁻¹ * ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2 + (1 - μ) / μ * ‖x - h‖ ^ 2 +
          2 * ((1 - μ) / μ) * inner ℝ (rotatedModuloVec k ε W p.1 p.2 x h - x) (x - h) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')]
        with p hp
      change ∫ S, ‖subsampleRotatedVec W p.1 μ⁻¹ S (WithLp.toLp 2 fun j ↦
          moduloQuantize k ε (hadamardRotate W p.1 h j) (hadamardRotate W p.1 x j) p.2) h -
        x‖ ^ 2 ∂uniformSubsetMeasure d' s = _
      rw [integral_subsampleRotatedVec_mse_exact hs_pos hsd' hW hp]; rfl
    have hlin_int : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
        2 * ((1 - μ) / μ) * inner ℝ (rotatedModuloVec k ε W p.1 p.2 x h - x) (x - h)) P_ru :=
      (((innerSL ℝ (x - h)).integrable_comp hmr_sub_int).congr (ae_of_all _ fun _ ↦ by
        simp only [innerSL_apply_apply]; exact real_inner_comm _ _)).const_mul _
    have hf1 : Integrable (fun p : (Fin d' → ℝ) × ℝ ↦
        μ⁻¹ * ‖rotatedModuloVec k ε W p.1 p.2 x h - x‖ ^ 2 + (1 - μ) / μ * ‖x - h‖ ^ 2) P_ru :=
      hsq_mu_int.add (integrable_const _)
    rw [integral_congr_ae hae_p, integral_add hf1 hlin_int,
      integral_add hsq_mu_int (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_const_mul, show ∫ p : (Fin d' → ℝ) × ℝ,
        inner ℝ (rotatedModuloVec k ε W p.1 p.2 x h - x) (x - h) ∂P_ru =
        inner ℝ ((∫ p : (Fin d' → ℝ) × ℝ, rotatedModuloVec k ε W p.1 p.2 x h ∂P_ru) - x)
          (x - h) by
      rw [integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)]
      change ∫ p, (innerSL ℝ (x - h)) (rotatedModuloVec k ε W p.1 p.2 x h - x) ∂P_ru = _
      rw [(innerSL ℝ (x - h)).integral_comp_comm hmr_sub_int, innerSL_apply_apply,
        integral_sub hmr_int (integrable_const x), integral_const, probReal_univ, one_smul,
        real_inner_comm]]
    have h2 : ‖(∫ p : (Fin d' → ℝ) × ℝ, rotatedModuloVec k ε W p.1 p.2 x h ∂P_ru) - x‖ ≤
        Real.sqrt (wynerZivTailCoeff n) * Δ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hΔ,
        ← Real.sqrt_mul (wynerZivTailCoeff_nonneg (by omega))]
      exact Real.sqrt_le_sqrt hmr_bias
    have hcs : inner ℝ ((∫ p : (Fin d' → ℝ) × ℝ, rotatedModuloVec k ε W p.1 p.2 x h ∂P_ru) - x)
        (x - h) ≤ Real.sqrt (wynerZivTailCoeff n) * Δ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul h2 hxh (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hcoeff1 : (1 - μ) / μ ≤ μ⁻¹ := by
      rw [div_le_iff₀ hμ_pos, inv_mul_cancel₀ hμ_pos.ne']; linarith
    have hcross : 2 * ((1 - μ) / μ) *
        inner ℝ ((∫ p, rotatedModuloVec k ε W p.1 p.2 x h ∂P_ru) - x) (x - h) ≤
        2 * μ⁻¹ * (Real.sqrt (wynerZivTailCoeff n) * Δ ^ 2) := by
      have h1mu_nn : 0 ≤ (1 - μ) / μ := div_nonneg (sub_nonneg.mpr hμ_le_one) hμ_pos.le
      rcases le_or_gt 0
          (inner ℝ ((∫ p, rotatedModuloVec k ε W p.1 p.2 x h ∂P_ru) - x) (x - h)) with hnn | hneg
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff1 (by norm_num)) hcs hnn (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) h1mu_nn) hneg.le).trans
          (by positivity)
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmr_mse (inv_nonneg.mpr hμ_pos.le))
      (mul_le_mul hcoeff1 (pow_le_pow_left₀ (norm_nonneg _) hxh 2) (sq_nonneg _)
        (inv_nonneg.mpr hμ_pos.le))) hcross).trans_eq ?_
    rw [show μ⁻¹ = (d' : ℝ) / (s : ℝ) by dsimp [μ]; rw [inv_div]]; ring
  · rw [hP_eq, ← hmp.integral_comp' (g := fun ω ↦ wynerZivVec s k ε W ω x h),
      integral_prod _ (hint_assoc (g := fun ω ↦ wynerZivVec s k ε W ω x h)
        (hmem_wz.integrable one_le_two))]
    have hae_p : ∀ᵐ p ∂P_ru,
        (∫ S, wynerZivVec s k ε W (eAssoc (p, S)) x h ∂uniformSubsetMeasure d' s) =
          rotatedModuloVec k ε W p.1 p.2 x h := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')]
        with p hp
      change ∫ S, subsampleRotatedVec W p.1 μ⁻¹ S (WithLp.toLp 2 fun j ↦
          moduloQuantize k ε (hadamardRotate W p.1 h j) (hadamardRotate W p.1 x j) p.2) h
        ∂uniformSubsetMeasure d' s = _
      exact integral_subsampleRotatedVec hs_pos hsd' hW hp _ h
    rw [integral_congr_ae hae_p]; exact hmr_bias

/-! ### Bit-Packed Wyner-Ziv SMP Protocol, Zero-Communication Protocol, and Baseline Theorem -/

/-- Pack `s` blocks of `b`-bit strings into an `r`-bit message whenever `s * b ≤ r`. -/
def packBitBlocks {s b r : ℕ} (_hsr : s * b ≤ r) (c : Fin s → Fin b → Bool) : Fin r → Bool :=
  fun idx ↦ if h : idx.val < s * b then
    have hb : 0 < b := by rcases Nat.eq_zero_or_pos b with rfl | hb <;> [simp at h; exact hb]
    c ⟨idx.val / b, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨idx.val % b, Nat.mod_lt _ hb⟩
  else false

/-- Unpack `s` blocks of `b`-bit strings from an `r`-bit message whenever `s * b ≤ r`. -/
def unpackBitBlocks {s b r : ℕ} (hsr : s * b ≤ r) (bits : Fin r → Bool) : Fin s → Fin b → Bool :=
  fun t l ↦ bits ⟨t.val * b + l.val, lt_of_lt_of_le
    (by rw [add_mul, one_mul]; omega : t.val * b + l.val < (t.val + 1) * b)
    (le_trans (Nat.mul_le_mul_right b t.isLt) hsr)⟩

/-- Unpacking a bit-packed message recovers the original block array. -/
theorem unpackBitBlocks_packBitBlocks {s b r : ℕ} (hsr : s * b ≤ r) (c : Fin s → Fin b → Bool) :
    unpackBitBlocks hsr (packBitBlocks hsr c) = c := by
  ext t l; dsimp [unpackBitBlocks, packBitBlocks]
  have hlt : t.val * b + l.val < s * b := lt_of_lt_of_le
    (by rw [add_mul, one_mul]; omega : t.val * b + l.val < (t.val + 1) * b)
    (Nat.mul_le_mul_right b t.isLt)
  rw [dite_eq_left hlt]; congr 1
  · ext; dsimp; rw [mul_comm t.val b, Nat.mul_add_div l.pos, Nat.div_eq_of_lt l.isLt, add_zero]
  · ext; dsimp; rw [mul_comm t.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]

/-- Left inverse to `moduloFinToBits`, decoding `b`-bit blocks back to `Fin k`. -/
noncomputable def bitsToModuloFin {k b : ℕ} (hk : k ≤ 2 ^ b) [NeZero k] :
    (Fin b → Bool) → Fin k := Function.invFun (moduloFinToBits hk)

/-- Round-trip cancellation `bitsToModuloFin hk (moduloFinToBits hk m) = m`. -/
theorem bitsToModuloFin_moduloFinToBits {k b : ℕ} (hk : k ≤ 2 ^ b) [NeZero k] (m : Fin k) :
    bitsToModuloFin hk (moduloFinToBits hk m) = m :=
  Function.leftInverse_invFun (moduloFinToBits_injective hk) m

/-- Per-client decoder for the bit-packed Wyner-Ziv protocol. -/
noncomputable def wynerZivSingleDecode (n d d' r s : ℕ) (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (Δs : Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (i : Fin n) (mi : Fin r → Bool) (yi : EuclideanSpace ℝ (Fin d))
    (ωi : ClientRand d') : EuclideanSpace ℝ (Fin d) :=
  let k : ℕ := wynerZivK n
  let Δ' : ℝ := Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
  let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
  if hS : ωi.2.2.card = s then
    let iso := ωi.2.2.orderIsoOfFin hS
    unpadVec (subsampleRotatedVec W ωi.1 ((s : ℝ) / (d' : ℝ))⁻¹ ωi.2.2
      (WithLp.toLp 2 fun j ↦ if hj : j ∈ ωi.2.2 then
        moduloDecode k ε (hadamardRotate W ωi.1 (zeroPadVec hd yi) j)
          ((bitsToModuloFin (wynerZivK_def n).le
            (unpackBitBlocks hsr mi (iso.symm ⟨j, hj⟩))).val : ℤ)
        else 0) (zeroPadVec hd yi))
  else yi

/-- General $r$-bit Wyner-Ziv SMP protocol parameterized by an arbitrary Hadamard matrix `W`
of dimension `d' ≥ d` and subsampling size `s` with `s * wynerZivBits n ≤ r`. -/
noncomputable def wynerZivProtocolOfW (n d d' r s : ℕ) (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (Δs : Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ) :
    SMPProtocol n d r (Fin n → ClientRand d') where
  encode := fun i xi ω ↦
    let ωi := ω i; let k := wynerZivK n
    let Δ' := Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε := 2 * Δ' / ((k : ℝ) - 2)
    if hS : ωi.2.2.card = s then
      let emb := ωi.2.2.orderEmbOfFin hS
      packBitBlocks hsr fun t : Fin s ↦ moduloFinToBits (wynerZivK_def n).le
        (moduloEncodeFin k ε (hadamardRotate W ωi.1 (zeroPadVec hd xi) (emb t)) ωi.2.1)
    else fun _ ↦ false
  decode := fun m y ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, wynerZivSingleDecode n d d' r s hd hsr Δs W i (m i) (y i) (ω i)

/-- Whenever `(ω i).2.2.card = s`, the single-client protocol estimate matches
`unpadVec (wynerZivVec ...)`. -/
theorem wynerZivSingleDecode_encode_eq {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (Δs : Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (i : Fin n) (xi yi : EuclideanSpace ℝ (Fin d)) (ω : Fin n → ClientRand d')
    (hS : (ω i).2.2.card = s) :
    let k : ℕ := wynerZivK n
    let Δ' : ℝ := Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
    wynerZivSingleDecode n d d' r s hd hsr Δs W i
        ((wynerZivProtocolOfW n d d' r s hd hsr Δs W).encode i xi ω) yi (ω i) =
      unpadVec (wynerZivVec s k ε W (ω i) (zeroPadVec hd xi) (zeroPadVec hd yi)) := by
  intro k Δ' ε; dsimp [wynerZivSingleDecode, wynerZivProtocolOfW]
  rw [dite_eq_left hS, dite_eq_left hS, unpackBitBlocks_packBitBlocks]
  simp_rw [bitsToModuloFin_moduloFinToBits]
  congr 1; rw [wynerZivVec_def, subsampleRotatedVec_def, subsampleRotatedVec_def]
  congr 1; ext j; dsimp only; split_ifs with hj
  · rw [show (ω i).2.2.orderEmbOfFin hS (((ω i).2.2.orderIsoOfFin hS).symm ⟨j, hj⟩) = j by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]]
    by_cases hε : ε ≤ 0
    · rw [moduloDecode_of_nonpos hε, moduloQuantize_of_nonpos hε]
    · rw [moduloQuantize_of_pos (not_le.mp hε)]
  · simp

/-- On `{ω | ∀ i, (ω i).2.2.card = s}`, `wynerZivProtocolOfW.estimate` equals the average of
`unpadVec (wynerZivVec ...)`. -/
theorem wynerZivProtocolOfW_estimate_eq_on {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (Δs : Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Fin n → ClientRand d')
    (hω : ∀ i, (ω i).2.2.card = s) :
    (wynerZivProtocolOfW n d d' r s hd hsr Δs W).estimate x y ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        let k : ℕ := wynerZivK n
        let Δ' : ℝ := Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
        let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
        unpadVec (wynerZivVec s k ε W (ω i) (zeroPadVec hd (x i)) (zeroPadVec hd (y i))) := by
  rw [SMPProtocol.estimate_def]; dsimp [wynerZivProtocolOfW]
  exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦
    wynerZivSingleDecode_encode_eq hd hsr Δs W i (x i) (y i) ω (hω i))

/-- The canonical $r$-bit Wyner-Ziv SMP protocol using Sylvester Hadamard padding to
`nextPowTwo d`. -/
noncomputable def wynerZivProtocol (n d r : ℕ) (Δs : Fin n → ℝ) :
    SMPProtocol n d r (Fin n → ClientRand (nextPowTwo d)) :=
  wynerZivProtocolOfW n d (nextPowTwo d) r (r / wynerZivBits n) (le_nextPowTwo d)
    (Nat.div_mul_le_self r (wynerZivBits n)) Δs
    (Matrix.reindex (finCongr (nextPowTwo_def d).symm) (finCongr (nextPowTwo_def d).symm)
      (sylvesterHadamard (Nat.clog 2 d)))

/-- The trivial zero-communication SMP protocol whose server returns `empiricalMean y`. -/
noncomputable def zeroCommProtocol (n d r : ℕ) : SMPProtocol n d r Unit where
  encode := fun _ _ _ _ ↦ false
  decode := fun _ y _ ↦ empiricalMean y

private theorem log_div_self_le_inv_exp {u : ℝ} (hu : 0 < u) : Real.log u / u ≤ (Real.exp 1)⁻¹ :=
  (div_le_iff₀ hu).mpr (by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
    rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp, div_eq_mul_inv] at h1; linarith)

private theorem wynerZiv_coeff_le_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    4 * (6 * Real.log (Real.sqrt n) / ((wynerZivK n : ℝ) - 2) ^ 2 + wynerZivTailCoeff n + 1 +
      2 * Real.sqrt (wynerZivTailCoeff n)) +
      (n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ) ≤ 79 - 1 / 8 := by
  have hn_real : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hk8 : (8 : ℝ) ≤ (wynerZivK n : ℝ) := by exact_mod_cast eight_le_wynerZivK (by omega)
  have hk_ratio : (wynerZivK n : ℝ) / ((wynerZivK n : ℝ) - 2) ≤ 4 / 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hk_ratio_sq : ((wynerZivK n : ℝ) / ((wynerZivK n : ℝ) - 2)) ^ 2 ≤ 16 / 9 :=
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) hk_ratio 2).trans_eq
      (by norm_num)
  have hlog_nn : 0 ≤ Real.log (Real.sqrt n) := Real.log_nonneg (by linarith)
  have hk_log : 6 * Real.log (Real.sqrt n) / ((wynerZivK n : ℝ) - 2) ^ 2 ≤ 1 / 4 := by
    have h2 := two_add_sqrt_le_wynerZivK n
    have h12 : 0 ≤ 12 * Real.log n :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n))
    have hsq : 12 * Real.log n ≤ ((wynerZivK n : ℝ) - 2) ^ 2 := by
      nlinarith [Real.sq_sqrt h12, Real.sqrt_nonneg (12 * Real.log n)]
    rw [show 6 * Real.log (Real.sqrt n) = 3 * Real.log n by rw [Real.log_sqrt hn_pos.le]; ring,
      div_le_iff₀ (sq_pos_of_pos (by linarith))]; linarith
  have hinv_exp : (Real.exp 1)⁻¹ ≤ 0.368 := by
    rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have hmul_rpow : (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [show (-(3 : ℝ) / 2) = -(1 + 1 / 2) by ring, Real.rpow_neg hn_pos.le,
      Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]; field_simp
  have hterm1_n : Real.log (Real.sqrt n) * ((n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤ 0.368 := by
    rw [hmul_rpow, ← div_eq_mul_inv]; exact (log_div_self_le_inv_exp (by linarith)).trans hinv_exp
  have hterm2_n : (2 + 6 * Real.log (Real.sqrt n)) * ((n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)) ≤
      3.208 := by
    rw [hmul_rpow] at hterm1_n ⊢
    have h2u : 2 * (Real.sqrt n)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hsqrt2
    linarith
  have hntail : (n : ℝ) * wynerZivTailCoeff n ≤ 28.54 := by
    rw [wynerZivTailCoeff_def, show (n : ℝ) * (24 * ((wynerZivK n : ℝ) /
          ((wynerZivK n : ℝ) - 2)) ^ 2 * Real.log (Real.sqrt n) * (n : ℝ) ^ (-(3 : ℝ) / 2) +
        4 * (2 + 6 * Real.log (Real.sqrt n)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) =
        24 * ((wynerZivK n : ℝ) / ((wynerZivK n : ℝ) - 2)) ^ 2 *
          (Real.log (Real.sqrt n) * ((n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2))) +
        4 * ((2 + 6 * Real.log (Real.sqrt n)) * ((n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2))) by ring]
    have ha := mul_le_mul (mul_le_mul_of_nonneg_left hk_ratio_sq (by norm_num : (0 : ℝ) ≤ 24))
      hterm1_n (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hterm2_n (by norm_num : (0 : ℝ) ≤ 4)]
  have htail : wynerZivTailCoeff n ≤ 7.135 := by
    nlinarith [wynerZivTailCoeff_nonneg (by omega : 1 ≤ n)]
  have hsqrt_tail : Real.sqrt (wynerZivTailCoeff n) ≤ 2.68 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.68)]; exact Real.sqrt_le_sqrt (by linarith)
  have hntail_b : (n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ) ≤ 28.54 / 3 :=
    div_le_div₀ (by norm_num) hntail (by norm_num)
      (by exact_mod_cast three_le_wynerZivBits (by omega))
  linarith

private noncomputable def unpadCLM (d d' : ℕ) :
    EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := unpadVec
      map_add' := fun _ _ ↦ by
        ext j; simp only [PiLp.add_apply, unpadVec_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext j; simp only [PiLp.smul_apply, unpadVec_apply, smul_eq_mul]; split_ifs <;> simp }

private theorem unpad_wynerZivVec_mse_and_bias_le {n d d' s : ℕ} (hn : 2 ≤ n)
    (hs_pos : 1 ≤ s) (hsd' : s ≤ d') (hd : d ≤ d') {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) (xi yi : EuclideanSpace ℝ (Fin d)) {Δi : ℝ}
    (hΔi : 0 ≤ Δi) (hxi : ‖xi - yi‖ ≤ Δi) :
    let k : ℕ := wynerZivK n
    let Δ' : ℝ := Real.sqrt (6 * (Δi ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
    let f : ClientRand d' → EuclideanSpace ℝ (Fin d) :=
      fun ωi ↦ unpadVec (wynerZivVec s k ε W ωi (zeroPadVec hd xi) (zeroPadVec hd yi))
    MemLp f 2 (clientRandMeasure d' s) ∧
    (∫ ωi, ‖f ωi - xi‖ ^ 2 ∂clientRandMeasure d' s ≤ ((d' : ℝ) / (s : ℝ)) *
      (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + wynerZivTailCoeff n + 1 +
        2 * Real.sqrt (wynerZivTailCoeff n)) * Δi ^ 2) ∧
    (‖(∫ ωi, f ωi ∂clientRandMeasure d' s) - xi‖ ^ 2 ≤ wynerZivTailCoeff n * Δi ^ 2) := by
  intro k Δ' ε f
  have : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  have hpad_norm : ‖zeroPadVec hd xi - zeroPadVec hd yi‖ ≤ Δi := by
    rwa [show zeroPadVec hd xi - zeroPadVec hd yi = zeroPadVec hd (xi - yi) by
      ext j; simp only [PiLp.sub_apply, zeroPadVec_apply]; split_ifs <;> simp, norm_zeroPadVec]
  rcases wynerZivVec_mse_and_bias_le hn hs_pos hsd' hW hΔi hpad_norm with
    ⟨hmem_i, hmse_i, hbias_i⟩
  have hmem_f : MemLp f 2 (clientRandMeasure d' s) := (unpadCLM d d').comp_memLp' hmem_i
  refine ⟨hmem_f, ?_, ?_⟩
  · refine (integral_mono ((hmem_f.sub (memLp_const xi)).integrable_norm_pow (by norm_num))
      ((hmem_i.sub (memLp_const (zeroPadVec hd xi))).integrable_norm_pow (by norm_num))
      fun ωi ↦ ?_).trans hmse_i
    have hunpad_sub : f ωi - xi = unpadVec (wynerZivVec s k ε W ωi (zeroPadVec hd xi)
        (zeroPadVec hd yi) - zeroPadVec hd xi) := by
      ext j; have hj : (j : ℕ) < d' := lt_of_lt_of_le j.isLt hd
      simp only [f, PiLp.sub_apply, unpadVec_apply, zeroPadVec_apply, hj, j.isLt, dite_true]
    dsimp only [Pi.sub_apply]; rw [hunpad_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2
  · have hcomm_int : (unpadCLM d d') (∫ ωi, wynerZivVec s k ε W ωi (zeroPadVec hd xi)
        (zeroPadVec hd yi) ∂clientRandMeasure d' s) = ∫ ωi, f ωi ∂clientRandMeasure d' s :=
      ((unpadCLM d d').integral_comp_comm (hmem_i.integrable one_le_two)).symm
    have hcomm : (∫ ωi, f ωi ∂clientRandMeasure d' s) - xi = unpadVec ((∫ ωi,
        wynerZivVec s k ε W ωi (zeroPadVec hd xi) (zeroPadVec hd yi) ∂clientRandMeasure d' s) -
          zeroPadVec hd xi) := by
      rw [← hcomm_int]; conv_lhs => rhs; rw [← unpadVec_zeroPadVec hd xi]
      exact (map_sub (unpadCLM d d') _ _).symm
    rw [hcomm]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2).trans hbias_i

/-- MSE upper bound for `wynerZivProtocolOfW` for any Hadamard matrix `W` of size `d'` with
`d ≤ d' ≤ 2 * d`. -/
theorem wynerZivProtocolOfW_mse_le {n d d' r : ℕ} (hn : 4 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ d')
    (hd'_le : (d' : ℝ) ≤ 2 * (d : ℝ)) {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    (hbr : wynerZivBits n ≤ r) (hrd : r ≤ d)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    let s := r / wynerZivBits n
    let P := wynerZivRandMeasure n d' s
    let proto := wynerZivProtocolOfW n d d' r s hd (Nat.div_mul_le_self r (wynerZivBits n)) Δs W
    protocolMSE P proto x y ≤ ENNReal.ofReal (
      (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) := by
  intro s P proto
  have hb_pos : 1 ≤ wynerZivBits n := one_le_wynerZivBits n
  have hs_pos : 1 ≤ s := Nat.div_pos hbr hb_pos
  have hsd' : s ≤ d' := le_trans (le_trans (Nat.div_le_self r (wynerZivBits n)) hrd) hd
  have : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  have : IsProbabilityMeasure P := isProbabilityMeasure_wynerZivRandMeasure n hsd'
  let X_single : ∀ i : Fin n, ClientRand d' → EuclideanSpace ℝ (Fin d) := fun i ωi ↦
    unpadVec (wynerZivVec s (wynerZivK n)
      (2 * Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n)) /
        ((wynerZivK n : ℝ) - 2)) W ωi (zeroPadVec hd (x i)) (zeroPadVec hd (y i)))
  have hsingle := fun i : Fin n ↦ unpad_wynerZivVec_mse_and_bias_le
    (le_trans (by norm_num : 2 ≤ 4) hn) hs_pos hsd' hd hW (x i) (y i)
    (hxy.nonneg_side i) (hxy.side_le i)
  let Q : ClientEstimator n d (Fin n → ClientRand d') :=
    { estimate := fun i _ y' ω ↦ wynerZivSingleDecode n d d' r s hd
        (Nat.div_mul_le_self r (wynerZivBits n)) Δs W i (proto.encode i (x i) ω) (y' i) (ω i) }
  have hP_pi : P = Measure.pi fun _ : Fin n ↦ clientRandMeasure d' s :=
    wynerZivRandMeasure_def n d' s
  have hQ_ae : ∀ i : Fin n, (fun ω ↦ Q.estimate i x y ω) =ᵐ[P] fun ω ↦ X_single i (ω i) :=
    fun i ↦ by
    have hae_S : ∀ᵐ S ∂uniformSubsetMeasure d' s, S.card = s := by
      rw [ae_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
      simp only [Set.mem_ofPred_eq]
      rw [show Finset.filter (fun S : Finset (Fin d') ↦ ¬ S.card = s)
          (subsetCardFinset d' s) = ∅ by ext S; simp [mem_subsetCardFinset]]; simp
    have hpi_ae : ∀ᵐ ω ∂P, (ω i).2.2.card = s := hP_pi ▸
      (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) i).quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hae_S))
    filter_upwards [hpi_ae] with ω hω
    exact wynerZivSingleDecode_encode_eq hd _ Δs W i (x i) (y i) ω hω
  have hmem_Q : ∀ i, MemLp (fun ω ↦ Q.estimate i x y ω) 2 P := fun i ↦
    ((hP_pi ▸ (hsingle i).1.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) i))).ae_eq (hQ_ae i).symm
  have hind_Q : iIndepFun (fun i ω ↦ Q.estimate i x y ω) P :=
    (hP_pi ▸ iIndepFun_pi fun i ↦ (hsingle i).1.aestronglyMeasurable.aemeasurable).congr
      fun i ↦ (hQ_ae i).symm
  have hmap_eval : ∀ (i : Fin n) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : ClientRand d' → G), AEStronglyMeasurable g (clientRandMeasure d' s) →
      ∫ ω, g (ω i) ∂(Measure.pi fun _ : Fin n ↦ clientRandMeasure d' s) =
        ∫ ωi, g ωi ∂clientRandMeasure d' s := fun i {G} _ _ g hg ↦ by
    have hmap := (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) i).map_eq
    rw [← hmap] at hg; conv_rhs => rw [← hmap]
    exact (integral_map (φ := Function.eval i) (measurable_pi_apply i).aemeasurable hg).symm
  set A : ℝ := 6 * Real.log (Real.sqrt n) / ((wynerZivK n : ℝ) - 2) ^ 2 +
    wynerZivTailCoeff n + 1 + 2 * Real.sqrt (wynerZivTailCoeff n)
  refine (protocolMSE_le_of_pointwise_iIndepFun (by omega)
    (fun ω ↦ by rw [SMPProtocol.estimate_def]; rfl) hind_Q hmem_Q
    (αb := fun i ↦ ((d' : ℝ) / (s : ℝ)) * A * (Δs i) ^ 2)
    (βb := fun i ↦ wynerZivTailCoeff n * (Δs i) ^ 2)
    (fun i ↦ by
      rw [integral_congr_ae (by filter_upwards [hQ_ae i] with ω hω; rw [hω]), hP_pi,
        hmap_eval i (fun ωi ↦ ‖X_single i ωi - x i‖ ^ 2)
          (((hsingle i).1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)]
      exact (hsingle i).2.1)
    (fun i ↦ by
      rw [integral_congr_ae (hQ_ae i), hP_pi,
        hmap_eval i (fun ωi ↦ X_single i ωi) (hsingle i).1.aestronglyMeasurable]
      exact (hsingle i).2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hr_pos : (0 : ℝ) < r := by have : 1 ≤ r := le_trans hb_pos hbr; positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hs_r_pos : (0 : ℝ) < s := by positivity
  have hb_r_pos : (0 : ℝ) < wynerZivBits n := by positivity
  have hr_lt : (r : ℝ) < 2 * (s : ℝ) * (wynerZivBits n : ℝ) := by
    have := Nat.mod_lt r hb_pos; have hdm := Nat.div_add_mod r (wynerZivBits n)
    change wynerZivBits n * s + r % wynerZivBits n = r at hdm
    have hdiv : r < (s + 1) * wynerZivBits n := by rw [add_mul, one_mul, mul_comm s]; linarith
    exact_mod_cast lt_of_lt_of_le hdiv (Nat.mul_le_mul_right _ (by omega : s + 1 ≤ 2 * s))
  have hinv_mu : (d' : ℝ) / (s : ℝ) ≤ 4 * (wynerZivBits n : ℝ) * ((d : ℝ) / (r : ℝ)) := by
    have h2 : (d' : ℝ) / (d : ℝ) ≤ 2 := (div_le_iff₀ hd_pos).mpr hd'_le
    have h3 : (r : ℝ) / (s : ℝ) ≤ 2 * (wynerZivBits n : ℝ) :=
      (div_le_iff₀ hs_r_pos).mpr (by linarith)
    calc (d' : ℝ) / (s : ℝ)
        = ((d' : ℝ) / (d : ℝ)) * ((r : ℝ) / (s : ℝ)) * ((d : ℝ) / (r : ℝ)) := by
          field_simp [hd_pos.ne', hr_pos.ne', hs_r_pos.ne']
      _ ≤ 2 * (2 * (wynerZivBits n : ℝ)) * ((d : ℝ) / (r : ℝ)) := by gcongr
      _ = 4 * (wynerZivBits n : ℝ) * ((d : ℝ) / (r : ℝ)) := by ring
  have h1_le_dr : 1 ≤ (d : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrd)
  have htail_nn := wynerZivTailCoeff_nonneg (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (Real.sqrt n) := Real.log_nonneg (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
  have hnn : 0 ≤ A := by dsimp [A]; positivity
  have hcoef_mul : (4 * A + (n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ)) *
      (wynerZivBits n : ℝ) ≤ 79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8 := by
    linarith [mul_le_mul_of_nonneg_right (wynerZiv_coeff_le_of_four_le hn) hb_r_pos.le]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha1 : ((d' : ℝ) / (s : ℝ)) * A * (Δs i) ^ 2 / (n : ℝ) ^ 2 ≤
      4 * A * (wynerZivBits n : ℝ) * ((Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) :=
    (show ((d' : ℝ) / (s : ℝ)) * A * (Δs i) ^ 2 / (n : ℝ) ^ 2 ≤
      (4 * (wynerZivBits n : ℝ) * ((d : ℝ) / (r : ℝ))) * A * (Δs i) ^ 2 / (n : ℝ) ^ 2 by
      gcongr).trans_eq (by ring)
  have hb1 : wynerZivTailCoeff n * (Δs i) ^ 2 / (n : ℝ) ≤
      ((n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ)) * (wynerZivBits n : ℝ) *
        ((Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) := by
    have hn_r : (0 : ℝ) < n := by positivity
    calc wynerZivTailCoeff n * (Δs i) ^ 2 / (n : ℝ)
        = ((n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ)) * (wynerZivBits n : ℝ) *
            ((Δs i) ^ 2 * 1 / (n : ℝ) ^ 2) := by field_simp [hb_r_pos.ne', hn_r.ne']
      _ ≤ ((n : ℝ) * wynerZivTailCoeff n / (wynerZivBits n : ℝ)) * (wynerZivBits n : ℝ) *
            ((Δs i) ^ 2 * ((d : ℝ) / (r : ℝ)) / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  exact (add_le_add ha1 hb1).trans ((by linarith : _ ≤ (4 * A + (n : ℝ) * wynerZivTailCoeff n /
      (wynerZivBits n : ℝ)) * (wynerZivBits n : ℝ) * ((Δs i) ^ 2 * (d : ℝ) /
      ((n : ℝ) ^ 2 * (r : ℝ)))).trans (mul_le_mul_of_nonneg_right hcoef_mul (by positivity)))

private theorem mul_sub_eighth_le {n d r : ℕ} (Δs : Fin n → ℝ) :
    (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) ≤
      (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) :=
  mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (wynerZivBits n)])
    (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Baseline MSE bound for `wynerZivProtocol` when `4 ≤ n` and `wynerZivBits n ≤ r ≤ d`. -/
theorem wynerZivProtocol_mse_le {n d r : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hbr : wynerZivBits n ≤ r) (hrd : r ≤ d)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
        (wynerZivProtocol n d r Δs) x y ≤ ENNReal.ofReal (
      (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) :=
  wynerZivProtocolOfW_mse_le hn hd (le_nextPowTwo d)
    (by exact_mod_cast (nextPowTwo_lt_two_mul hd).le)
    ((isHadamard_sylvesterHadamard (Nat.clog 2 d)).reindex _ _) hbr hrd hxy

/-- Baseline MSE corollary without the `- wynerZivBits n / 8` slack for `wynerZivProtocol`. -/
theorem wynerZivProtocol_mse_le_baseline {n d r : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hbr : wynerZivBits n ≤ r) (hrd : r ≤ d)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    protocolMSE (wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n))
        (wynerZivProtocol n d r Δs) x y ≤ ENNReal.ofReal (
      (79 * (wynerZivBits n : ℝ) + 26) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) :=
  (wynerZivProtocol_mse_le hn hd hbr hrd hxy).trans
    (ENNReal.ofReal_le_ofReal (mul_sub_eighth_le Δs))

/-- Exact-dimension MSE bound when `d = 2 ^ m`, avoiding padding. -/
theorem wynerZivProtocol_mse_le_exact_dim {n m r : ℕ} (hn : 4 ≤ n)
    (hbr : wynerZivBits n ≤ r) (hrd : r ≤ 2 ^ m)
    {x y : Fin n → EuclideanSpace ℝ (Fin (2 ^ m))} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    let s := r / wynerZivBits n
    let proto := wynerZivProtocolOfW n (2 ^ m) (2 ^ m) r s (le_refl (2 ^ m))
      (Nat.div_mul_le_self r (wynerZivBits n)) Δs (sylvesterHadamard m)
    protocolMSE (wynerZivRandMeasure n (2 ^ m) s) proto x y ≤ ENNReal.ofReal (
      (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (Δs i) ^ 2 * ((2 ^ m : ℕ) : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) :=
  wynerZivProtocolOfW_mse_le hn (Nat.one_le_pow m 2 (by norm_num)) (le_refl _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ m)]) (isHadamard_sylvesterHadamard m) hbr hrd hxy

/-- Baseline MSE bound for `zeroCommProtocol` when `1 ≤ n ≤ 104` and `1 ≤ r ≤ d`. -/
theorem zeroCommProtocol_mse_le {n d r : ℕ} (hn1 : 1 ≤ n) (hn104 : n ≤ 104)
    (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    protocolMSE (Measure.dirac ()) (zeroCommProtocol n d r) x y ≤ ENNReal.ofReal (
      (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
        ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  have hm_est : AEStronglyMeasurable ((zeroCommProtocol n d r).estimate x y) (Measure.dirac ())
    := by
    have heq : (zeroCommProtocol n d r).estimate x y = fun _ ↦ empiricalMean y := funext fun _ ↦ by
      simp [SMPProtocol.estimate_def, zeroCommProtocol]
    rw [heq]; exact aestronglyMeasurable_const
  have hint_sq : Integrable (fun ω ↦ ‖(zeroCommProtocol n d r).estimate x y ω -
    empiricalMean x‖ ^ 2)
      (Measure.dirac ()) := by
    simp only [SMPProtocol.estimate_def, zeroCommProtocol]; exact integrable_const _
  refine protocolMSE_le_ofReal hm_est hint_sq ?_
  simp only [SMPProtocol.estimate_def, zeroCommProtocol, integral_dirac]
  have hnorm : ‖empiricalMean y - empiricalMean x‖ ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (Δs i) ^ 2 / (n : ℝ) ^ 2 := by
    rw [empiricalMean_def, empiricalMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow, inv_pow]
    have hsum_le : ‖∑ i : Fin n, (y i - x i)‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖y i - x i‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ ‖y i - x i‖))
    have hside : ∑ i : Fin n, ‖y i - x i‖ ^ 2 ≤ ∑ i : Fin n, (Δs i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) (hxy.side_le i) 2
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hside hn_pos.le))
      (by positivity)).trans_eq (by
        rw [Finset.mul_sum, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hcoef : (n : ℝ) ≤ 79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8 := by
    have hn_real : (n : ℝ) ≤ 104 := by exact_mod_cast hn104
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [wynerZivBits_one]; norm_num
    · have hb3 : (3 : ℝ) ≤ (wynerZivBits n : ℝ) := by exact_mod_cast three_le_wynerZivBits hn2
      linarith
  have h1_le_dr : 1 ≤ (d : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrd)
  have hsum_le : ∑ i : Fin n, (Δs i) ^ 2 / (n : ℝ) ^ 2 ≤
      ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [show (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) =
        ((Δs i) ^ 2 / (n : ℝ) ^ 2) * ((d : ℝ) / (r : ℝ)) by ring]
      exact le_mul_of_one_le_right (by positivity) h1_le_dr
  have hb1 : (0 : ℝ) ≤ 79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8 := by
    have : (1 : ℝ) ≤ (wynerZivBits n : ℝ) := by exact_mod_cast one_le_wynerZivBits n
    linarith
  exact hnorm.trans ((mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ ↦ by
    positivity)).trans (mul_le_mul_of_nonneg_left hsum_le hb1))

/-- Existence of an $r$-bit SMP protocol achieving the baseline MSE upper bound for all `1 ≤ n`
and `wynerZivBits n ≤ r ≤ d`. Because `protocolMSE` takes value `⊤` on non-measurable or
non-square-integrable estimators, the finite `ENNReal.ofReal` upper bound automatically enforces
`AEStronglyMeasurable` and square-integrability of `proto.estimate x y`. -/
theorem theorem_baseline {n d r : ℕ} (hn : 1 ≤ n) (hbr : wynerZivBits n ≤ r) (hrd : r ≤ d)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (proto : SMPProtocol n d r Ω), ∀ x y, ValidDistances x y Δs Δc →
        protocolMSE P proto x y ≤ ENNReal.ofReal (
          (79 * (wynerZivBits n : ℝ) + 26) *
            ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) := by
  by_cases hn4 : 4 ≤ n
  · have hd : 1 ≤ d := le_trans (le_trans (one_le_wynerZivBits n) hbr) hrd
    have hs_le : r / wynerZivBits n ≤ nextPowTwo d :=
      le_trans (le_trans (Nat.div_le_self r _) hrd) (le_nextPowTwo d)
    exact ⟨Fin n → ClientRand (nextPowTwo d), inferInstance,
      wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n),
      isProbabilityMeasure_wynerZivRandMeasure n hs_le, wynerZivProtocol n d r Δs,
      fun _ _ hxy ↦ wynerZivProtocol_mse_le_baseline hn4 hd hbr hrd hxy⟩
  · have hr1 : 1 ≤ r := le_trans (one_le_wynerZivBits n) hbr
    exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, zeroCommProtocol n d r,
      fun _ _ hxy ↦ (zeroCommProtocol_mse_le hn (by omega) hr1 hrd hxy).trans
        (ENNReal.ofReal_le_ofReal (mul_sub_eighth_le Δs))⟩

/-- Existence of an $r$-bit SMP protocol achieving the baseline MSE upper bound for small client
counts `1 ≤ n ≤ 104` and all bit budgets `1 ≤ r ≤ d`. The finite `ENNReal.ofReal` upper bound
automatically enforces `AEStronglyMeasurable` and square-integrability of `proto.estimate x y`. -/
theorem theorem_baseline_small_n {n d r : ℕ} (hn1 : 1 ≤ n) (hn104 : n ≤ 104)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (proto : SMPProtocol n d r Ω), ∀ x y, ValidDistances x y Δs Δc →
        protocolMSE P proto x y ≤ ENNReal.ofReal (
          (79 * (wynerZivBits n : ℝ) + 26) *
            ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) :=
  ⟨Unit, inferInstance, Measure.dirac (), inferInstance, zeroCommProtocol n d r,
    fun _ _ hxy ↦ (zeroCommProtocol_mse_le hn1 hn104 hr1 hrd hxy).trans
      (ENNReal.ofReal_le_ofReal (mul_sub_eighth_le Δs))⟩

end Papers.arxiv_2102_02525
