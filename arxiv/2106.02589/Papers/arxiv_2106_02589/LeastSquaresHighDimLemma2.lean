module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2106_02589.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.SpikedSampleCovariance.QuadraticMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Bai–Silverstein Quadratic-Form Concentration (Lemma 2 of `arXiv:2106.02589`)

Formalizes Lemma 2 (`main.tex:479--489`) of Section 2.2 /
Appendix A.2 of `arXiv:2106.02589`, proving polynomial tail concentration
`P(|z_*^T A_p z_* - (σ^2 / p) tr(A_p)| > ε) ≤ C_const * p^(-1 - η/4)` for independent
standardized entries with uniformly bounded `(4 + η)`-th moments and an independent random
symmetric matrix `A_p` with uniformly bounded `ℓ²` operator norm.

## Main declarations

* `Papers.arxiv_2106_02589.baiSilverstein_quadraticForm_tail_le`: Lemma 2 concentration bound.

## Source correspondence

* `main.tex` (lines 479--489): Lemma 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2106_02589

section Lemma2

private lemma rpow_le_rpow_add_one {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ x ^ b + 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 ha).trans (by linarith [Real.rpow_nonneg hx b])
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hab).trans (by linarith)

private lemma integrable_of_abs_rpow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {r q : ℝ} (hf : AEMeasurable f P)
    (hr : Integrable (fun ω ↦ |f ω| ^ r) P) (hq0 : 0 ≤ q) (hqr : q ≤ r) :
    Integrable (fun ω ↦ |f ω| ^ q) P := by
  refine (hr.add (integrable_const (1 : ℝ))).mono'
    (hf.norm.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact rpow_le_rpow_add_one (abs_nonneg _) hq0 hqr

private lemma l2_opNorm_mulVec_norm_sq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    ∑ i : Fin p, (M *ᵥ v) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ i : Fin p, v i ^ 2 := by
  let xv : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  let yv : EuclideanSpace ℝ (Fin p) := (EuclideanSpace.equiv (Fin p) ℝ).symm (M *ᵥ xv)
  have h1 : ‖yv‖ ≤ ‖M‖ * ‖xv‖ := M.l2_opNorm_mulVec xv
  have hy : ‖yv‖ ^ 2 = ∑ i : Fin p, (M *ᵥ v) i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [yv, xv, Real.norm_eq_abs, sq_abs]
  have hx : ‖xv‖ ^ 2 = ∑ i : Fin p, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xv, Real.norm_eq_abs, sq_abs]
  rw [← hy, ← hx, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg yv) h1 2

private lemma abs_dotProduct_mulVec_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (u v : Fin p → ℝ) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * Real.sqrt (∑ i : Fin p, u i ^ 2) *
      Real.sqrt (∑ i : Fin p, v i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (M *ᵥ v)
  have hsq : |u ⬝ᵥ (M *ᵥ v)| ^ 2 ≤
      (‖M‖ * Real.sqrt (∑ i : Fin p, u i ^ 2) * Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ 2 := by
    rw [sq_abs]
    calc (∑ i : Fin p, u i * (M *ᵥ v) i) ^ 2
        ≤ (∑ i : Fin p, u i ^ 2) * ∑ i : Fin p, (M *ᵥ v) i ^ 2 := hcs
      _ ≤ (∑ i : Fin p, u i ^ 2) * (‖M‖ ^ 2 * ∑ i : Fin p, v i ^ 2) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_norm_sq M v)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (‖M‖ * Real.sqrt (∑ i : Fin p, u i ^ 2) * Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          ring
  have hrhs_nn : 0 ≤ ‖M‖ * Real.sqrt (∑ i : Fin p, u i ^ 2) *
      Real.sqrt (∑ i : Fin p, v i ^ 2) := by positivity
  nlinarith [abs_nonneg (u ⬝ᵥ (M *ᵥ v)), hrhs_nn]

private lemma abs_dotProduct_mulVec_le_of_entry_le {p : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin p) ℝ) {M_A : ℝ} (hM : ‖M‖ ≤ M_A / p) {u v : Fin p → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ M_A * a * b := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnorm_le : ∀ (w : Fin p → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |w i| ≤ c) →
      Real.sqrt (∑ i : Fin p, w i ^ 2) ≤ Real.sqrt p * c := fun w c hc hw ↦ by
    calc Real.sqrt (∑ i : Fin p, w i ^ 2)
        ≤ Real.sqrt (∑ _i : Fin p, c ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← sq_abs (w i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
      _ = Real.sqrt ((p : ℝ) * c ^ 2) := by simp
      _ = Real.sqrt p * c := by rw [Real.sqrt_mul hpR.le, Real.sqrt_sq hc]
  have hMAp : 0 ≤ M_A / p := (norm_nonneg M).trans hM
  calc |u ⬝ᵥ (M *ᵥ v)|
      ≤ ‖M‖ * Real.sqrt (∑ i : Fin p, u i ^ 2) * Real.sqrt (∑ i : Fin p, v i ^ 2) :=
        abs_dotProduct_mulVec_le M u v
    _ ≤ (M_A / p) * (Real.sqrt p * a) * (Real.sqrt p * b) :=
        mul_le_mul (mul_le_mul hM (hnorm_le u a ha hu) (Real.sqrt_nonneg _) hMAp)
          (hnorm_le v b hb hv) (Real.sqrt_nonneg _) (by positivity)
    _ = (M_A / p) * (Real.sqrt p * Real.sqrt p) * a * b := by ring
    _ = (M_A / p) * p * a * b := by rw [Real.mul_self_sqrt hpR.le]
    _ = M_A * a * b := by rw [div_mul_cancel₀ _ hpR.ne']

private lemma frobeniusSq_le_card_mul_l2_opNorm_sq {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.frobeniusSq M ≤ (p : ℝ) * ‖M‖ ^ 2 := by
  rw [Matrix.frobeniusSq_def]
  calc ∑ i : Fin p, ∑ j : Fin p, M i j ^ 2
      ≤ ∑ _i : Fin p, ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Matrix.sum_row_sq_le_l2_opNorm_sq M i
    _ = (p : ℝ) * ‖M‖ ^ 2 := by simp

private lemma sub_pow_four_le {a b : ℝ} : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b),
    sq_nonneg (a ^ 2 + b ^ 2)]

private lemma baiSilverstein_det_large_p {η ε C M_A σ : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hC : 0 < C) (hMA : 0 < M_A) (hσ : σ ≠ 0) :
    ∃ (P₀ : ℕ) (C_tail : ℝ), 0 < C_tail ∧ ∀ {p : ℕ}, P₀ < p →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {zStar : Fin p → Ω → ℝ},
        (∀ i, AEMeasurable (zStar i) P) →
        iIndepFun zStar P →
        (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + η)) P) →
        (∀ i, ∫ ω, zStar i ω ∂P = 0) →
        (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = σ ^ 2) →
        (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + η) ∂P ≤ C) →
        ∀ (M : Matrix (Fin p) (Fin p) ℝ), ‖M‖ ≤ M_A →
        P.real {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (M *ᵥ fun i ↦ zStar i ω) -
            (σ ^ 2 / p) * M.trace|} ≤
          C_tail * (p : ℝ) ^ (-1 - η / 4) := by
  set ε₀ : ℝ := ε / σ ^ 2
  have hε₀ : 0 < ε₀ := div_pos hε (sq_pos_of_ne_zero hσ)
  set C' : ℝ := C / |σ| ^ (4 + η)
  have hC' : 0 < C' := div_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr hσ) _)
  set θ : ℝ := (8 + η) / (4 * (4 + η))
  have hθ_pos : 0 < θ := by positivity
  set k : ℕ := max 1 (Nat.ceil (4 + η))
  set q : ℕ := 2 ^ (k + 1)
  have hq4 : 4 ≤ q := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hq_ge : 4 + η ≤ (q : ℝ) := by
    have hk_ceil : 4 + η ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    exact hk_ceil.trans (by exact_mod_cast le_trans (Nat.le_succ k) (Nat.lt_two_pow_self).le)
  set M4 : ℝ := max 1 (32 * (C' + 1 + (C' + 1) ^ 4))
  have hM4 : 1 ≤ M4 := le_max_left 1 _
  set δ_v : ℝ := min (1 / 2) (ε₀ / (4 * M_A + 1))
  have hδv_pos : 0 < δ_v := lt_min (by norm_num) (by positivity)
  set α_t : ℝ := (2 + η) * θ
  have hαt_pos : 0 < α_t := mul_pos (by linarith) hθ_pos
  set R₀ : ℝ := max ((4 * M_A * C' + M_A * C' ^ 2 + 1) / (ε₀ / 8)) ((C' + C' ^ 2) / δ_v)
  have hR₀_pos : 0 < R₀ := lt_max_of_lt_left (by positivity)
  set P₀ : ℕ := max 1 (Nat.ceil (R₀ ^ α_t⁻¹))
  set C_B : ℝ := (ε₀ / 4) ^ (-(q : ℝ)) * quadMomentConst k * M4 ^ (2 ^ k) *
    (M_A ^ (2 ^ (k + 1)) + 3 ^ (2 * q - 4) * M_A ^ q)
  have hqmc : 0 ≤ quadMomentConst k := (quadMomentConst_pos k).le
  have hC_B_nn : 0 ≤ C_B := by positivity
  refine ⟨P₀, C' + C_B + 1, by positivity, ?_⟩
  intro p hp Ω _ P _ zStar hz_meas hz_indep hz_int hz_mean hz_var hz_mom M hM
  have hp_pos : 0 < p := by dsimp only [P₀] at hp; omega
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hpR_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos
  set T : ℝ := (p : ℝ) ^ θ
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow hpR_ge1 hθ_pos.le
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hT_pow_gt : R₀ < T ^ (2 + η) := by
    have hceil : R₀ ^ α_t⁻¹ < (p : ℝ) := by
      have hle : (Nat.ceil (R₀ ^ α_t⁻¹) : ℝ) < p := by
        exact_mod_cast lt_of_le_of_lt (le_max_right 1 _) hp
      exact (Nat.le_ceil _).trans_lt hle
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hR₀_pos.le _) hceil hαt_pos
    rw [← Real.rpow_mul hR₀_pos.le, inv_mul_cancel₀ hαt_pos.ne', Real.rpow_one] at hpow
    rwa [show T ^ (2 + η) = (p : ℝ) ^ α_t by
      dsimp only [T, α_t]; rw [← Real.rpow_mul hpR_pos.le, mul_comm]]
  have hTm_small : (4 * M_A * C' + M_A * C' ^ 2 + 1) * T ^ (-(2 + η)) ≤ ε₀ / 8 := by
    have h1 : (4 * M_A * C' + M_A * C' ^ 2 + 1) / (ε₀ / 8) < T ^ (2 + η) :=
      (le_max_left _ _).trans_lt hT_pow_gt
    rw [Real.rpow_neg hT_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
    linarith [(div_lt_iff₀ (by positivity : 0 < ε₀ / 8)).mp h1]
  have hTv_small : (C' + C' ^ 2) * T ^ (-(2 + η)) ≤ δ_v := by
    have h1 : (C' + C' ^ 2) / δ_v < T ^ (2 + η) := (le_max_right _ _).trans_lt hT_pow_gt
    rw [Real.rpow_neg hT_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
    linarith [(div_lt_iff₀ hδv_pos).mp h1]
  -- Standardized coordinates `U i = (√p / σ) * zStar i`
  let U : Fin p → Ω → ℝ := fun i ω ↦ (Real.sqrt p / σ) * zStar i ω
  have hU_meas : ∀ i, AEMeasurable (U i) P := fun i ↦ (hz_meas i).const_mul _
  have hU_indep : iIndepFun U P :=
    hz_indep.comp (fun _ x ↦ (Real.sqrt p / σ) * x) fun _ ↦ measurable_const_mul _
  have hU_abs_eq : ∀ i ω, |U i ω| = |σ|⁻¹ * |Real.sqrt p * zStar i ω| := fun i ω ↦ by
    dsimp only [U]
    rw [show (Real.sqrt p / σ) * zStar i ω = σ⁻¹ * (Real.sqrt p * zStar i ω) by ring,
      abs_mul, abs_inv]
  have hU_int_mom : ∀ i, Integrable (fun ω ↦ |U i ω| ^ (4 + η)) P := fun i ↦ by
    have heq : (fun ω ↦ |U i ω| ^ (4 + η)) =
        fun ω ↦ |σ|⁻¹ ^ (4 + η) * |Real.sqrt p * zStar i ω| ^ (4 + η) := funext fun ω ↦ by
      rw [hU_abs_eq, Real.mul_rpow (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)]
    rw [heq]; exact (hz_int i).const_mul _
  have hU_int_pow : ∀ (n : ℕ), Even n → (n : ℝ) ≤ 4 + η →
      ∀ i, Integrable (fun ω ↦ U i ω ^ n) P := fun n hn_even hn i ↦ by
    have hq := integrable_of_abs_rpow_integrable (hU_meas i) (hU_int_mom i) (Nat.cast_nonneg n) hn
    refine hq.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [Real.rpow_natCast, hn_even.pow_abs]
  have hU_int1 : ∀ i, Integrable (U i) P := fun i ↦ by
    have h1 := integrable_of_abs_rpow_integrable (hU_meas i) (hU_int_mom i) zero_le_one
      (by linarith)
    exact (integrable_norm_iff (hU_meas i).aestronglyMeasurable).mp
      (h1.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_one, Real.norm_eq_abs]))
  have hU_int2 : ∀ i, Integrable (fun ω ↦ U i ω ^ 2) P :=
    hU_int_pow 2 even_two (by norm_num; linarith)
  have hU_int4 : ∀ i, Integrable (fun ω ↦ U i ω ^ 4) P :=
    hU_int_pow 4 ⟨2, rfl⟩ (by norm_num; linarith)
  have hU_mean : ∀ i, ∫ ω, U i ω ∂P = 0 := fun i ↦ by
    simp only [U, integral_const_mul, hz_mean i, mul_zero]
  have hU_var : ∀ i, ∫ ω, U i ω ^ 2 ∂P = 1 := fun i ↦ by
    have heq : (fun ω ↦ U i ω ^ 2) = fun ω ↦ (σ ^ 2)⁻¹ * (Real.sqrt p * zStar i ω) ^ 2 :=
      funext fun ω ↦ by dsimp only [U]; ring
    rw [heq, integral_const_mul, hz_var i, inv_mul_cancel₀ (sq_pos_of_ne_zero hσ).ne']
  have hU_mom : ∀ i, ∫ ω, |U i ω| ^ (4 + η) ∂P ≤ C' := fun i ↦ by
    have heq : (fun ω ↦ |U i ω| ^ (4 + η)) =
        fun ω ↦ (|σ| ^ (4 + η))⁻¹ * |Real.sqrt p * zStar i ω| ^ (4 + η) := funext fun ω ↦ by
      rw [hU_abs_eq, Real.mul_rpow (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _),
        Real.inv_rpow (abs_nonneg _)]
    rw [heq, integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hz_mom i) (Real.rpow_nonneg (abs_nonneg _) _)
  -- Truncate at `T` and center
  let Utrunc : Fin p → Ω → ℝ := fun i ω ↦ if |U i ω| ≤ T then U i ω else 0
  have hUt_meas : ∀ i, AEMeasurable (Utrunc i) P := fun i ↦
    ((measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp_aemeasurable (hU_meas i))
  have hUt_indep : iIndepFun Utrunc P :=
    hU_indep.comp (fun _ x ↦ if |x| ≤ T then x else 0) fun _ ↦
      measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const
  have hUt_bd : ∀ i ω, |Utrunc i ω| ≤ T := fun i ω ↦ by
    dsimp only [Utrunc]; split_ifs with h
    · exact h
    · simpa using hT_pos.le
  have hUt_int : ∀ i, Integrable (Utrunc i) P := fun i ↦
    Integrable.of_bound (hUt_meas i).aestronglyMeasurable T (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hUt_bd i ω)
  have hUt_int2 : ∀ i, Integrable (fun ω ↦ Utrunc i ω ^ 2) P := fun i ↦
    Integrable.of_bound ((hUt_meas i).pow_const 2).aestronglyMeasurable (T ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hUt_bd i ω) 2)
  have hUt_int4 : ∀ i, Integrable (fun ω ↦ Utrunc i ω ^ 4) P := fun i ↦
    Integrable.of_bound ((hUt_meas i).pow_const 4).aestronglyMeasurable (T ^ 4)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hUt_bd i ω) 4)
  let m : Fin p → ℝ := fun i ↦ ∫ ω, Utrunc i ω ∂P
  have hm_bd : ∀ i, |m i| ≤ C' * T ^ (-(3 + η)) := fun i ↦ by
    have hm_eq : m i = -∫ ω, (U i ω - Utrunc i ω) ∂P := by
      dsimp only [m]
      rw [integral_sub (hU_int1 i) (hUt_int i), hU_mean i, zero_sub, neg_neg]
    rw [hm_eq, abs_neg]
    have hpt : ∀ ω, |U i ω - Utrunc i ω| ≤ T ^ (-(3 + η)) * |U i ω| ^ (4 + η) := fun ω ↦ by
      dsimp only [Utrunc]; split_ifs with h
      · rw [sub_self, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
      · rw [sub_zero]
        have hgt : T < |U i ω| := lt_of_not_ge h
        have hr : 1 ≤ (|U i ω| / T) ^ (3 + η) :=
          Real.one_le_rpow ((one_le_div hT_pos).mpr hgt.le) (by linarith)
        have hdiv : (|U i ω| / T) ^ (3 + η) = |U i ω| ^ (3 + η) * T ^ (-(3 + η)) := by
          rw [Real.div_rpow (abs_nonneg _) hT_pos.le, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
        have hadd : |U i ω| ^ (4 + η) = |U i ω| * |U i ω| ^ (3 + η) := by
          rw [show (4 + η : ℝ) = 1 + (3 + η) by ring, Real.rpow_add (lt_trans hT_pos hgt),
            Real.rpow_one]
        calc |U i ω| = |U i ω| * 1 := (mul_one _).symm
          _ ≤ |U i ω| * (|U i ω| / T) ^ (3 + η) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
          _ = T ^ (-(3 + η)) * |U i ω| ^ (4 + η) := by rw [hdiv, hadd]; ring
    calc |∫ ω, (U i ω - Utrunc i ω) ∂P|
        ≤ ∫ ω, |U i ω - Utrunc i ω| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun ω ↦ U i ω - Utrunc i ω) (μ := P)
      _ ≤ ∫ ω, T ^ (-(3 + η)) * |U i ω| ^ (4 + η) ∂P :=
          integral_mono ((hU_int1 i).sub (hUt_int i)).norm ((hU_int_mom i).const_mul _) hpt
      _ = T ^ (-(3 + η)) * ∫ ω, |U i ω| ^ (4 + η) ∂P := integral_const_mul _ _
      _ ≤ T ^ (-(3 + η)) * C' := mul_le_mul_of_nonneg_left (hU_mom i)
          (Real.rpow_nonneg hT_pos.le _)
      _ = C' * T ^ (-(3 + η)) := mul_comm _ _
  have hm_abs_le_T : ∀ i, |m i| ≤ T := fun i ↦ by
    calc |m i| ≤ ∫ ω, |Utrunc i ω| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Utrunc i) (μ := P)
      _ ≤ ∫ _ω, T ∂P := integral_mono (hUt_int i).norm (integrable_const _) (hUt_bd i)
      _ = T := by simp
  let Ucent : Fin p → Ω → ℝ := fun i ω ↦ Utrunc i ω - m i
  have hUc_bd : ∀ i ω, |Ucent i ω| ≤ 2 * T := fun i ω ↦ by
    calc |Utrunc i ω - m i| ≤ |Utrunc i ω| + |m i| := abs_sub _ _
      _ ≤ T + T := add_le_add (hUt_bd i ω) (hm_abs_le_T i)
      _ = 2 * T := by ring
  let v : Fin p → ℝ := fun i ↦ ∫ ω, Ucent i ω ^ 2 ∂P
  have hv_eq : ∀ i, v i = ∫ ω, Utrunc i ω ^ 2 ∂P - m i ^ 2 := fun i ↦ by
    have hsub_int : Integrable (fun ω ↦ Utrunc i ω ^ 2 - 2 * m i * Utrunc i ω) P :=
      (hUt_int2 i).sub ((hUt_int i).const_mul (2 * m i))
    have hexp : (fun ω ↦ Ucent i ω ^ 2) =
        fun ω ↦ (Utrunc i ω ^ 2 - 2 * m i * Utrunc i ω) + m i ^ 2 := funext fun ω ↦ by
      dsimp only [Ucent]; ring
    rw [show v i = ∫ ω, Ucent i ω ^ 2 ∂P from rfl, hexp,
      integral_add hsub_int (integrable_const _),
      integral_sub (hUt_int2 i) ((hUt_int i).const_mul (2 * m i)), integral_const_mul,
      show ∫ ω, Utrunc i ω ∂P = m i from rfl]
    simp only [integral_const, probReal_univ, one_smul]; ring
  have hv_le1 : ∀ i, v i ≤ 1 := fun i ↦ by
    have hle : ∫ ω, Utrunc i ω ^ 2 ∂P ≤ 1 := by
      rw [← hU_var i]
      refine integral_mono (hUt_int2 i) (hU_int2 i) fun ω ↦ ?_
      dsimp only [Utrunc]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (U i ω)
    linarith [hv_eq i, sq_nonneg (m i)]
  have hv_sub_le : ∀ i, 1 - v i ≤ δ_v := fun i ↦ by
    have hdiff_le : ∫ ω, (U i ω ^ 2 - Utrunc i ω ^ 2) ∂P ≤ C' * T ^ (-(2 + η)) := by
      have hpt : ∀ ω, U i ω ^ 2 - Utrunc i ω ^ 2 ≤ T ^ (-(2 + η)) * |U i ω| ^ (4 + η) :=
          fun ω ↦ by
        dsimp only [Utrunc]; split_ifs with h
        · rw [sub_self]
          exact mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [zero_pow two_ne_zero, sub_zero]
          have hgt : T < |U i ω| := lt_of_not_ge h
          have hr : 1 ≤ (|U i ω| / T) ^ (2 + η) :=
            Real.one_le_rpow ((one_le_div hT_pos).mpr hgt.le) (by linarith)
          have hdiv : (|U i ω| / T) ^ (2 + η) = |U i ω| ^ (2 + η) * T ^ (-(2 + η)) := by
            rw [Real.div_rpow (abs_nonneg _) hT_pos.le, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
          have hadd : |U i ω| ^ (4 + η) = |U i ω| ^ 2 * |U i ω| ^ (2 + η) := by
            rw [show (4 + η : ℝ) = (2 : ℕ) + (2 + η) by push_cast; ring,
              Real.rpow_add (lt_trans hT_pos hgt), Real.rpow_natCast]
          calc U i ω ^ 2 = |U i ω| ^ 2 * 1 := by rw [sq_abs, mul_one]
            _ ≤ |U i ω| ^ 2 * (|U i ω| / T) ^ (2 + η) :=
                mul_le_mul_of_nonneg_left hr (sq_nonneg _)
            _ = T ^ (-(2 + η)) * |U i ω| ^ (4 + η) := by rw [hdiv, hadd]; ring
      calc ∫ ω, (U i ω ^ 2 - Utrunc i ω ^ 2) ∂P
          ≤ ∫ ω, T ^ (-(2 + η)) * |U i ω| ^ (4 + η) ∂P :=
            integral_mono ((hU_int2 i).sub (hUt_int2 i)) ((hU_int_mom i).const_mul _) hpt
        _ = T ^ (-(2 + η)) * ∫ ω, |U i ω| ^ (4 + η) ∂P := integral_const_mul _ _
        _ ≤ T ^ (-(2 + η)) * C' := mul_le_mul_of_nonneg_left (hU_mom i)
            (Real.rpow_nonneg hT_pos.le _)
        _ = C' * T ^ (-(2 + η)) := mul_comm _ _
    have hm_sq : m i ^ 2 ≤ C' ^ 2 * T ^ (-(2 + η)) := by
      have hT_mon : (T ^ (-(3 + η))) ^ 2 ≤ T ^ (-(2 + η)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by push_cast; linarith)
      calc m i ^ 2 = |m i| ^ 2 := (sq_abs _).symm
        _ ≤ (C' * T ^ (-(3 + η))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hm_bd i) 2
        _ = C' ^ 2 * (T ^ (-(3 + η))) ^ 2 := mul_pow _ _ _
        _ ≤ C' ^ 2 * T ^ (-(2 + η)) := mul_le_mul_of_nonneg_left hT_mon (sq_nonneg _)
    calc 1 - v i
        = (∫ ω, U i ω ^ 2 ∂P - ∫ ω, Utrunc i ω ^ 2 ∂P) + m i ^ 2 := by
          rw [hU_var i, hv_eq i]; ring
      _ = ∫ ω, (U i ω ^ 2 - Utrunc i ω ^ 2) ∂P + m i ^ 2 := by
          rw [integral_sub (hU_int2 i) (hUt_int2 i)]
      _ ≤ (C' + C' ^ 2) * T ^ (-(2 + η)) := by linarith
      _ ≤ δ_v := hTv_small
  have hv_ge_half : ∀ i, 1 / 2 ≤ v i := fun i ↦ by
    linarith [hv_sub_le i, (min_le_left (1 / 2) (ε₀ / (4 * M_A + 1)) : δ_v ≤ 1 / 2)]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ lt_of_lt_of_le (by norm_num) (hv_ge_half i)
  -- Standardized bounded vector `W i = (√(v i))⁻¹ * Ucent i`
  let W : Fin p → Ω → ℝ := fun i ω ↦ (Real.sqrt (v i))⁻¹ * Ucent i ω
  have hW_meas : ∀ i, AEMeasurable (W i) P := fun i ↦
    ((hUt_meas i).sub_const (m i)).const_mul _
  have hW_indep : iIndepFun W P :=
    hUt_indep.comp (fun i x ↦ (Real.sqrt (v i))⁻¹ * (x - m i)) fun _ ↦
      measurable_const_mul _ |>.comp (measurable_id.sub_const _)
  have hW_mean : ∀ i, ∫ ω, W i ω ∂P = 0 := fun i ↦ by
    simp only [W, Ucent, integral_const_mul, integral_sub (hUt_int i) (integrable_const _)]
    simp [m]
  have hW_var : ∀ i, ∫ ω, W i ω ^ 2 ∂P = 1 := fun i ↦ by
    have heq : (fun ω ↦ W i ω ^ 2) = fun ω ↦ (v i)⁻¹ * Ucent i ω ^ 2 := funext fun ω ↦ by
      dsimp only [W]; rw [mul_pow, inv_pow, Real.sq_sqrt (hv_pos i).le]
    rw [heq, integral_const_mul, show ∫ ω, Ucent i ω ^ 2 ∂P = v i from rfl,
      inv_mul_cancel₀ (hv_pos i).ne']
  have hW_bd : ∀ i, ∀ᵐ ω ∂P, |W i ω| ≤ 3 * T := fun i ↦ ae_of_all _ fun ω ↦ by
    have hsq : (Real.sqrt (v i))⁻¹ ≤ 3 / 2 := by
      have h2 : (2 : ℝ) / 3 ≤ Real.sqrt (v i) := by
        rw [Real.le_sqrt (by norm_num) (hv_pos i).le]; linarith [hv_ge_half i]
      rw [inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr (hv_pos i))]
      nlinarith
    calc |W i ω| = (Real.sqrt (v i))⁻¹ * |Ucent i ω| := by
          rw [show W i ω = (Real.sqrt (v i))⁻¹ * Ucent i ω from rfl, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      _ ≤ (3 / 2 : ℝ) * (2 * T) := mul_le_mul hsq (hUc_bd i ω) (abs_nonneg _) (by norm_num)
      _ = 3 * T := by ring
  have hW_int4 : ∀ i, Integrable (fun ω ↦ W i ω ^ 4) P := fun i ↦
    Integrable.of_bound ((hW_meas i).pow_const 4).aestronglyMeasurable ((3 * T) ^ 4)
      ((hW_bd i).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 4)
  have hW_m4 : ∀ i, ∫ ω, W i ω ^ 4 ∂P ≤ M4 := fun i ↦ by
    have hsq_inv : ((Real.sqrt (v i))⁻¹) ^ 4 ≤ 4 := by
      rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (hv_pos i).le]
      have hvi_sq : (1 / 4 : ℝ) ≤ v i ^ 2 := by nlinarith [hv_ge_half i]
      rw [inv_eq_one_div, div_le_iff₀ (pow_pos (hv_pos i) 2)]
      linarith
    have hm_mom1 : |m i| ≤ C' + 1 := by
      calc |m i| ≤ ∫ ω, |U i ω| ∂P := by
            refine (norm_integral_le_integral_norm (Utrunc i)).trans
              (integral_mono (hUt_int i).norm (hU_int1 i).norm fun ω ↦ ?_)
            dsimp only [Utrunc]; split_ifs <;> simp
        _ ≤ ∫ ω, (|U i ω| ^ (4 + η) + 1) ∂P := by
            refine integral_mono (hU_int1 i).norm ((hU_int_mom i).add (integrable_const _))
              fun ω ↦ ?_
            simpa [Real.rpow_one] using rpow_le_rpow_add_one (abs_nonneg (U i ω)) zero_le_one
              (by linarith)
        _ = (∫ ω, |U i ω| ^ (4 + η) ∂P) + 1 := by
            rw [integral_add (hU_int_mom i) (integrable_const _)]; simp
        _ ≤ C' + 1 := by linarith [hU_mom i]
    have hUt_4 : ∫ ω, Utrunc i ω ^ 4 ∂P ≤ C' + 1 := by
      calc ∫ ω, Utrunc i ω ^ 4 ∂P ≤ ∫ ω, U i ω ^ 4 ∂P := by
            refine integral_mono (hUt_int4 i) (hU_int4 i) fun ω ↦ ?_
            dsimp only [Utrunc]; split_ifs
            · exact le_rfl
            · rw [zero_pow (by norm_num)]; positivity
        _ ≤ ∫ ω, (|U i ω| ^ (4 + η) + 1) ∂P := by
            refine integral_mono (hU_int4 i) ((hU_int_mom i).add (integrable_const _))
              fun ω ↦ ?_
            have h4 := rpow_le_rpow_add_one (abs_nonneg (U i ω)) (by norm_num)
              (by linarith : (4 : ℝ) ≤ 4 + η)
            have h4eq : |U i ω| ^ (4 : ℝ) = U i ω ^ 4 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                Even.pow_abs (by decide : Even 4)]
            linarith
        _ ≤ C' + 1 := by
            rw [integral_add (hU_int_mom i) (integrable_const _)]; simp; linarith [hU_mom i]
    have hm4_le : m i ^ 4 ≤ (C' + 1) ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4) (m i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_mom1 4
    have hpt4 : ∀ ω, W i ω ^ 4 ≤ 4 * (8 * (Utrunc i ω ^ 4 + (C' + 1) ^ 4)) := fun ω ↦ by
      have hsub4 : Ucent i ω ^ 4 ≤ 8 * (Utrunc i ω ^ 4 + (C' + 1) ^ 4) :=
        sub_pow_four_le.trans (by gcongr)
      calc W i ω ^ 4 = ((Real.sqrt (v i))⁻¹) ^ 4 * Ucent i ω ^ 4 := by
            dsimp only [W]; ring
        _ ≤ 4 * (8 * (Utrunc i ω ^ 4 + (C' + 1) ^ 4)) :=
            mul_le_mul hsq_inv hsub4 (by positivity) (by norm_num)
    calc ∫ ω, W i ω ^ 4 ∂P
        ≤ ∫ ω, 4 * (8 * (Utrunc i ω ^ 4 + (C' + 1) ^ 4)) ∂P :=
          integral_mono (hW_int4 i)
            (((hUt_int4 i).add (integrable_const _)).const_mul _ |>.const_mul _) hpt4
      _ = 32 * ((∫ ω, Utrunc i ω ^ 4 ∂P) + (C' + 1) ^ 4) := by
          rw [integral_const_mul, integral_const_mul,
            integral_add (hUt_int4 i) (integrable_const _)]
          simp only [integral_const, probReal_univ, one_smul]; ring
      _ ≤ 32 * (C' + 1 + (C' + 1) ^ 4) := by linarith
      _ ≤ M4 := le_max_right _ _
  -- Rescaled matrix `M₀ = p⁻¹ • M` and `M_W = D M₀ D`
  let M₀ : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • M
  have hM₀_norm : ‖M₀‖ ≤ M_A / p := by
    calc ‖M₀‖ ≤ ‖(p : ℝ)⁻¹‖ * ‖M‖ := Matrix.l2OpNormedAlgebraReal.norm_smul_le _ M
      _ ≤ (p : ℝ)⁻¹ * M_A := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hpR_pos.le)]
          exact mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hpR_pos.le)
      _ = M_A / p := by ring
  have hM₀_frob : Matrix.frobeniusSq M₀ ≤ M_A ^ 2 / p := by
    calc Matrix.frobeniusSq M₀ ≤ (p : ℝ) * ‖M₀‖ ^ 2 := frobeniusSq_le_card_mul_l2_opNorm_sq M₀
      _ ≤ (p : ℝ) * (M_A / p) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM₀_norm 2) hpR_pos.le
      _ = M_A ^ 2 / p := by field_simp [hpR_pos.ne']
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  let M_W : Matrix (Fin p) (Fin p) ℝ := D * M₀ * D
  have hD_norm : ‖D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact hv_le1 i
  have hMW_norm : ‖M_W‖ ≤ M_A / p := by
    calc ‖M_W‖ ≤ ‖D * M₀‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖M₀‖) * ‖D‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖M₀‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _)) hD_norm
          (norm_nonneg _) (by positivity)
      _ = ‖M₀‖ := by ring
      _ ≤ M_A / p := hM₀_norm
  have hMW_frob : Matrix.frobeniusSq M_W ≤ M_A ^ 2 / p := by
    have hle : Matrix.frobeniusSq M_W ≤ Matrix.frobeniusSq M₀ := by
      simp only [Matrix.frobeniusSq_def, M_W, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hvivj : v i * v j ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hv_le1 i) (hv_pos j).le).trans
          (by rw [one_mul]; exact hv_le1 j)
      calc (Real.sqrt (v i) * M₀ i j * Real.sqrt (v j)) ^ 2
          = (v i * v j) * M₀ i j ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (hv_pos i).le, Real.sq_sqrt (hv_pos j).le]; ring
        _ ≤ 1 * M₀ i j ^ 2 := mul_le_mul_of_nonneg_right hvivj (sq_nonneg _)
        _ = M₀ i j ^ 2 := one_mul _
    exact hle.trans hM₀_frob
  -- Trace difference `|M_W.trace - M₀.trace| ≤ ε₀ / 4`
  have htrace_diff : |M_W.trace - M₀.trace| ≤ ε₀ / 4 := by
    have htr_eq : M_W.trace - M₀.trace = ∑ i : Fin p, (v i - 1) * M₀ i i := by
      simp only [Matrix.trace, Matrix.diag_apply, M_W, D, Matrix.mul_diagonal, Matrix.diagonal_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Real.sqrt (v i) * M₀ i i * Real.sqrt (v i) =
          (Real.sqrt (v i) ^ 2) * M₀ i i by ring, Real.sq_sqrt (hv_pos i).le]
      ring
    rw [htr_eq]
    calc |∑ i : Fin p, (v i - 1) * M₀ i i|
        ≤ ∑ i : Fin p, |(v i - 1) * M₀ i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin p, (ε₀ / (4 * M_A + 1)) * (M_A / p) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_sub_comm]
          have h1v : |1 - v i| ≤ ε₀ / (4 * M_A + 1) := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hv_le1 i))]
            exact (hv_sub_le i).trans (min_le_right _ _)
          have hMii_op : |M₀ i i| ≤ ‖M₀‖ := by
            simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M₀ i i
          exact mul_le_mul h1v (hMii_op.trans hM₀_norm) (abs_nonneg _) (by positivity)
      _ = (p : ℝ) * ((ε₀ / (4 * M_A + 1)) * (M_A / p)) := by simp
      _ ≤ ε₀ / 4 := by
          have hpne : (p : ℝ) ≠ 0 := hpR_pos.ne'
          have h1 : (p : ℝ) * ((ε₀ / (4 * M_A + 1)) * (M_A / p)) =
              ε₀ * (M_A / (4 * M_A + 1)) := by field_simp [hpne]
          rw [h1]
          have hma : M_A / (4 * M_A + 1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith [mul_le_mul_of_nonneg_left hma hε₀.le]
  -- Quadratic form event reduction
  have hsub_union :
      {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (M *ᵥ fun i ↦ zStar i ω) - (σ ^ 2 / p) * M.trace|} ⊆
      (⋃ i : Fin p, {ω | T < |U i ω|}) ∪
        {ω | ε₀ / 4 < |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace|} := by
    intro ω hω
    by_cases htrunc : ∃ i : Fin p, T < |U i ω|
    · exact Or.inl (Set.mem_iUnion.mpr htrunc)
    · refine Or.inr ?_
      push Not at htrunc
      have hU_eq : (fun i ↦ U i ω) = fun i ↦ Ucent i ω + m i := funext fun i ↦ by
        dsimp only [Ucent, Utrunc]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (htrunc i) h]; ring
      have hUc_eq : (fun i ↦ Ucent i ω) = fun i ↦ Real.sqrt (v i) * W i ω := funext fun i ↦ by
        dsimp only [W]; rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hv_pos i)).ne']
      have hquad_orig :
          (fun i ↦ zStar i ω) ⬝ᵥ (M *ᵥ fun i ↦ zStar i ω) - (σ ^ 2 / p) * M.trace =
            σ ^ 2 * ((fun i ↦ U i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ U i ω) - M₀.trace) := by
        have hz_eq : (fun i ↦ zStar i ω) = fun i ↦ (σ / Real.sqrt p) * U i ω := funext fun i ↦ by
          dsimp only [U]; field_simp [hσ, (Real.sqrt_pos.mpr hpR_pos).ne']
        rw [hz_eq]
        simp only [dotProduct, Matrix.mulVec, M₀, Matrix.smul_apply, smul_eq_mul,
          Matrix.trace_smul, Finset.mul_sum]
        have hsq_p : (σ / Real.sqrt p) * (σ / Real.sqrt p) = σ ^ 2 * (p : ℝ)⁻¹ := by
          rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hpR_pos.le, div_eq_mul_inv]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc (σ / Real.sqrt p * U i ω) * (M i j * (σ / Real.sqrt p * U j ω))
              = (σ / Real.sqrt p * (σ / Real.sqrt p)) * (U i ω * (M i j * U j ω)) := by ring
            _ = σ ^ 2 * (U i ω * ((p : ℝ)⁻¹ * M i j * U j ω)) := by rw [hsq_p]; ring
        · ring
      have hW_quad : (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) =
          (fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) := by
        rw [hUc_eq]
        simp only [dotProduct, Matrix.mulVec, M_W, D, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hdecomp : (fun i ↦ U i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ U i ω) =
          (fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) +
            m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) + (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m) +
            m ⬝ᵥ (M₀ *ᵥ m) := by
        rw [hU_eq, ← hW_quad]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_add_distrib, add_mul,
          mul_add]
        ring
      have hm_le_rpow : ∀ i, |m i| ≤ C' * T ^ (-(3 + η)) := hm_bd
      have hT_pow_eq : T ^ (-(3 + η)) * T = T ^ (-(2 + η)) := by
        calc T ^ (-(3 + η)) * T = T ^ (-(3 + η)) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = T ^ (-(3 + η) + 1) := (Real.rpow_add hT_pos _ _).symm
          _ = T ^ (-(2 + η)) := by congr 1; ring
      have hcross1 : |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω)| ≤ 2 * M_A * C' * T ^ (-(2 + η)) := by
        calc |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω)|
            ≤ M_A * (C' * T ^ (-(3 + η))) * (2 * T) :=
              abs_dotProduct_mulVec_le_of_entry_le hp_pos M₀ hM₀_norm (by positivity)
                (by positivity) hm_le_rpow (fun i ↦ hUc_bd i ω)
          _ = 2 * M_A * C' * (T ^ (-(3 + η)) * T) := by ring
          _ = 2 * M_A * C' * T ^ (-(2 + η)) := by rw [hT_pow_eq]
      have hcross2 : |(fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m)| ≤ 2 * M_A * C' * T ^ (-(2 + η)) := by
        calc |(fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m)|
            ≤ M_A * (2 * T) * (C' * T ^ (-(3 + η))) :=
              abs_dotProduct_mulVec_le_of_entry_le hp_pos M₀ hM₀_norm (by positivity)
                (by positivity) (fun i ↦ hUc_bd i ω) hm_le_rpow
          _ = 2 * M_A * C' * (T ^ (-(3 + η)) * T) := by ring
          _ = 2 * M_A * C' * T ^ (-(2 + η)) := by rw [hT_pow_eq]
      have hquad_m : |m ⬝ᵥ (M₀ *ᵥ m)| ≤ M_A * C' ^ 2 * T ^ (-(2 + η)) := by
        have hT_mon : (T ^ (-(3 + η))) ^ 2 ≤ T ^ (-(2 + η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by push_cast; linarith)
        calc |m ⬝ᵥ (M₀ *ᵥ m)|
            ≤ M_A * (C' * T ^ (-(3 + η))) * (C' * T ^ (-(3 + η))) :=
              abs_dotProduct_mulVec_le_of_entry_le hp_pos M₀ hM₀_norm (by positivity)
                (by positivity) hm_le_rpow hm_le_rpow
          _ = M_A * C' ^ 2 * (T ^ (-(3 + η))) ^ 2 := by ring
          _ ≤ M_A * C' ^ 2 * T ^ (-(2 + η)) := mul_le_mul_of_nonneg_left hT_mon (by positivity)
      have hrem : |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) + (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m) +
            m ⬝ᵥ (M₀ *ᵥ m) + (M_W.trace - M₀.trace)| ≤ 3 * ε₀ / 4 := by
        have hT_nn : 0 ≤ T ^ (-(2 + η)) := Real.rpow_nonneg hT_pos.le _
        have hsum3 : |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω)| + |(fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m)| +
            |m ⬝ᵥ (M₀ *ᵥ m)| ≤ ε₀ / 2 := by linarith
        calc |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) + (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m) +
              m ⬝ᵥ (M₀ *ᵥ m) + (M_W.trace - M₀.trace)|
            ≤ |m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) + (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m) +
                m ⬝ᵥ (M₀ *ᵥ m)| + |M_W.trace - M₀.trace| := abs_add_le _ _
          _ ≤ (|m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω)| + |(fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m)| +
                |m ⬝ᵥ (M₀ *ᵥ m)|) + |M_W.trace - M₀.trace| :=
              add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
          _ ≤ ε₀ / 2 + ε₀ / 4 := add_le_add hsum3 htrace_diff
          _ = 3 * ε₀ / 4 := by ring
      have hω' : ε₀ < |(fun i ↦ U i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ U i ω) - M₀.trace| := by
        rw [Set.mem_ofPred_eq, hquad_orig, abs_mul, abs_of_nonneg (sq_nonneg σ)] at hω
        exact (div_lt_iff₀' (sq_pos_of_ne_zero hσ)).mpr hω
      have htri : |(fun i ↦ U i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ U i ω) - M₀.trace| ≤
          |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace| + 3 * ε₀ / 4 := by
        rw [show (fun i ↦ U i ω) ⬝ᵥ (M₀ *ᵥ fun i ↦ U i ω) - M₀.trace =
            ((fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace) +
              (m ⬝ᵥ (M₀ *ᵥ fun i ↦ Ucent i ω) + (fun i ↦ Ucent i ω) ⬝ᵥ (M₀ *ᵥ m) +
                m ⬝ᵥ (M₀ *ᵥ m) + (M_W.trace - M₀.trace)) by rw [hdecomp]; ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hrem)
      simp only [Set.mem_ofPred_eq]; linarith
  -- Term 1: truncation union bound
  have hterm1 : P.real (⋃ i : Fin p, {ω | T < |U i ω|}) ≤ C' * (p : ℝ) ^ (-1 - η / 4) := by
    have hmarkov : ∀ i : Fin p, P.real {ω | T < |U i ω|} ≤ C' * T ^ (-(4 + η)) := fun i ↦ by
      have hsub : {ω | T < |U i ω|} ⊆ {ω | T ^ (4 + η) ≤ |U i ω| ^ (4 + η)} := fun ω hω ↦
        Real.rpow_le_rpow hT_pos.le (le_of_lt hω) (by positivity)
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
        Real.rpow_nonneg (abs_nonneg (U i ω)) _) (hU_int_mom i) (T ^ (4 + η))
      calc P.real {ω | T < |U i ω|} ≤ P.real {ω | T ^ (4 + η) ≤ |U i ω| ^ (4 + η)} :=
            measureReal_mono hsub
        _ ≤ (∫ ω, |U i ω| ^ (4 + η) ∂P) / T ^ (4 + η) :=
            (le_div_iff₀' (Real.rpow_pos_of_pos hT_pos _)).mpr hmk
        _ ≤ C' / T ^ (4 + η) := div_le_div_of_nonneg_right (hU_mom i) (Real.rpow_nonneg hT_pos.le _)
        _ = C' * T ^ (-(4 + η)) := by rw [div_eq_mul_inv, Real.rpow_neg hT_pos.le]
    have hexp : (p : ℝ) * T ^ (-(4 + η)) = (p : ℝ) ^ (-1 - η / 4) := by
      calc (p : ℝ) * T ^ (-(4 + η))
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (θ * -(4 + η)) := by
            dsimp only [T]; rw [← Real.rpow_mul hpR_pos.le]; nth_rw 1 [← Real.rpow_one (p : ℝ)]
        _ = (p : ℝ) ^ (1 + θ * -(4 + η)) := (Real.rpow_add hpR_pos _ _).symm
        _ = (p : ℝ) ^ (-1 - η / 4) := by
            congr 1; dsimp only [θ]; field_simp [show (4 + η : ℝ) ≠ 0 by linarith]; ring
    calc P.real (⋃ i : Fin p, {ω | T < |U i ω|})
        ≤ ∑ i : Fin p, P.real {ω | T < |U i ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin p, C' * T ^ (-(4 + η)) := Finset.sum_le_sum fun i _ ↦ hmarkov i
      _ = C' * ((p : ℝ) * T ^ (-(4 + η))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = C' * (p : ℝ) ^ (-1 - η / 4) := by rw [hexp]
  -- Term 2: Bai–Silverstein moment bound on `W` and `M_W`
  have hterm2 : P.real {ω | ε₀ / 4 < |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace|} ≤
      C_B * (p : ℝ) ^ (-1 - η / 4) := by
    have hmom := integral_quadForm_sub_trace_pow_two_pow_le hW_meas hW_indep hW_mean hW_var
      hW_m4 hW_bd (by linarith) hM4 k M_W
    have hq_even : Even q := by
      dsimp only [q]; rw [pow_succ]; exact ⟨2 ^ k, by ring⟩
    let Q : Ω → ℝ := fun ω ↦ (fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace
    have hQ_cont : Continuous fun x : Fin p → ℝ ↦ x ⬝ᵥ (M_W *ᵥ x) - M_W.trace := by
      refine Continuous.sub ?_ continuous_const
      simp only [dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
    have hQ_meas : AEMeasurable Q P :=
      hQ_cont.measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hW_meas)
    have hQ_int : Integrable (fun ω ↦ Q ω ^ q) P := by
      have hQ_bd : ∀ᵐ ω ∂P, |Q ω| ≤ (p : ℝ) ^ 2 * ‖M_W‖ * (3 * T) ^ 2 + |M_W.trace| := by
        refine (ae_all_iff.mpr hW_bd).mono fun ω hω ↦ ?_
        have hquad_bd : |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω)| ≤
            (p : ℝ) ^ 2 * ‖M_W‖ * (3 * T) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin p, |W i ω * ∑ j : Fin p, M_W i j * W j ω|
              ≤ ∑ _i : Fin p, (3 * T) * ∑ _j : Fin p, ‖M_W‖ * (3 * T) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul]
                refine mul_le_mul (hω i) ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _) (by positivity)
                rw [abs_mul]
                exact mul_le_mul (by simpa [Real.norm_eq_abs] using
                  Matrix.norm_apply_le_l2_opNorm M_W i j) (hω j) (abs_nonneg _) (norm_nonneg _)
            _ = (p : ℝ) ^ 2 * ‖M_W‖ * (3 * T) ^ 2 := by simp; ring
        exact (abs_sub _ _).trans (add_le_add hquad_bd le_rfl)
      refine Integrable.of_bound ((hQ_meas.pow_const q).aestronglyMeasurable)
        (((p : ℝ) ^ 2 * ‖M_W‖ * (3 * T) ^ 2 + |M_W.trace|) ^ q) (hQ_bd.mono fun ω hω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω q
    have hsub_Q : {ω | ε₀ / 4 < |Q ω|} ⊆ {ω | (ε₀ / 4) ^ q ≤ Q ω ^ q} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, ← hq_even.pow_abs (Q ω)]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt (Set.mem_ofPred_eq.mp hω)) q
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ by
      rw [← hq_even.pow_abs (Q ω)]; positivity) hQ_int ((ε₀ / 4) ^ q)
    have hp_pow1 : (p : ℝ) ^ (-((2 ^ k : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-1 - η / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le hpR_ge1 ?_
      have hq2 : (q : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        dsimp only [q]; rw [pow_succ', Nat.cast_mul]; norm_num
      linarith
    have hp_pow2 : T ^ (2 * q - 4) * (p : ℝ) ^ (-(q : ℝ) + 1) ≤ (p : ℝ) ^ (-1 - η / 4) := by
      have h1 : T ^ (2 * q - 4) * (p : ℝ) ^ (-(q : ℝ) + 1) =
          (p : ℝ) ^ (θ * (2 * (q : ℝ) - 4) - ((q : ℝ) - 1)) := by
        dsimp only [T]
        rw [← Real.rpow_natCast ((p : ℝ) ^ θ), ← Real.rpow_mul hpR_pos.le,
          ← Real.rpow_add hpR_pos]
        congr 1; push_cast [Nat.cast_sub (by omega : 4 ≤ 2 * q)]; ring
      rw [h1]
      refine Real.rpow_le_rpow_of_exponent_le hpR_ge1 ?_
      have halg : θ * (2 * (q : ℝ) - 4) - ((q : ℝ) - 1) =
          ((q : ℝ) - 2) * (-η / (2 * (4 + η))) - 1 := by
        dsimp only [θ]; field_simp [show (4 + η : ℝ) ≠ 0 by linarith]; ring
      rw [halg]
      have hneg : -η / (2 * (4 + η)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (by positivity)
      calc ((q : ℝ) - 2) * (-η / (2 * (4 + η))) - 1
          ≤ ((4 + η) / 2) * (-η / (2 * (4 + η))) - 1 :=
            sub_le_sub_right (mul_le_mul_of_nonpos_right (by linarith) hneg) 1
        _ = -1 - η / 4 := by field_simp [show (4 + η : ℝ) ≠ 0 by linarith]; ring
    have htermA : Matrix.frobeniusSq M_W ^ (2 ^ k) ≤
        M_A ^ (2 ^ (k + 1)) * (p : ℝ) ^ (-1 - η / 4) := by
      calc Matrix.frobeniusSq M_W ^ (2 ^ k)
          ≤ (M_A ^ 2 / p) ^ (2 ^ k) :=
            pow_le_pow_left₀ (Matrix.frobeniusSq_nonneg _) hMW_frob _
        _ = M_A ^ (2 ^ (k + 1)) * (p : ℝ) ^ (-((2 ^ k : ℕ) : ℝ)) := by
            rw [div_pow, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring,
              div_eq_mul_inv, Real.rpow_neg hpR_pos.le ((2 ^ k : ℕ) : ℝ), Real.rpow_natCast]
        _ ≤ M_A ^ (2 ^ (k + 1)) * (p : ℝ) ^ (-1 - η / 4) := by gcongr
    have htermB : (3 * T) ^ (2 * q - 4) * ‖M_W‖ ^ (q - 2) * Matrix.frobeniusSq M_W ≤
        3 ^ (2 * q - 4) * M_A ^ q * (p : ℝ) ^ (-1 - η / 4) := by
      have hMA_pow : M_A ^ (q - 2) * M_A ^ 2 = M_A ^ q := by
        rw [← pow_add, show q - 2 + 2 = q by omega]
      have hp_pow : (p : ℝ) ^ (-(q : ℝ) + 1) = ((p : ℝ) ^ (q - 2) * (p : ℝ))⁻¹ := by
        have hq_eq1 : (p : ℝ) ^ (q - 2) * (p : ℝ) = (p : ℝ) ^ (q - 1) := by
          rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
        have hq_eq2 : (p : ℝ) ^ q = (p : ℝ) ^ (q - 1) * (p : ℝ) := by
          rw [← pow_succ]; congr 1; omega
        rw [Real.rpow_add hpR_pos, Real.rpow_neg hpR_pos.le, Real.rpow_natCast, Real.rpow_one,
          hq_eq1, hq_eq2]
        field_simp [hpR_pos.ne']
      calc (3 * T) ^ (2 * q - 4) * ‖M_W‖ ^ (q - 2) * Matrix.frobeniusSq M_W
          ≤ (3 * T) ^ (2 * q - 4) * (M_A / p) ^ (q - 2) * (M_A ^ 2 / p) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hMW_norm _) (by positivity))
              hMW_frob (Matrix.frobeniusSq_nonneg _) (by positivity)
        _ = 3 ^ (2 * q - 4) * M_A ^ q * (T ^ (2 * q - 4) * (p : ℝ) ^ (-(q : ℝ) + 1)) := by
            rw [mul_pow, div_pow, ← hMA_pow, hp_pow]; ring
        _ ≤ 3 ^ (2 * q - 4) * M_A ^ q * (p : ℝ) ^ (-1 - η / 4) := by gcongr
    have hmom_bd : ∫ ω, Q ω ^ q ∂P ≤
        quadMomentConst k * M4 ^ (2 ^ k) *
          (M_A ^ (2 ^ (k + 1)) + 3 ^ (2 * q - 4) * M_A ^ q) * (p : ℝ) ^ (-1 - η / 4) := by
      calc ∫ ω, Q ω ^ q ∂P
          ≤ quadMomentConst k * M4 ^ (2 ^ k) *
              (Matrix.frobeniusSq M_W ^ (2 ^ k) +
                (3 * T) ^ (2 * q - 4) * ‖M_W‖ ^ (q - 2) * Matrix.frobeniusSq M_W) := hmom
        _ ≤ quadMomentConst k * M4 ^ (2 ^ k) *
              (M_A ^ (2 ^ (k + 1)) * (p : ℝ) ^ (-1 - η / 4) +
                3 ^ (2 * q - 4) * M_A ^ q * (p : ℝ) ^ (-1 - η / 4)) := by gcongr
        _ = _ := by ring
    calc P.real {ω | ε₀ / 4 < |Q ω|}
        ≤ P.real {ω | (ε₀ / 4) ^ q ≤ Q ω ^ q} := measureReal_mono hsub_Q
      _ ≤ (∫ ω, Q ω ^ q ∂P) / (ε₀ / 4) ^ q := (le_div_iff₀' (by positivity)).mpr hmk
      _ ≤ (quadMomentConst k * M4 ^ (2 ^ k) *
            (M_A ^ (2 ^ (k + 1)) + 3 ^ (2 * q - 4) * M_A ^ q) * (p : ℝ) ^ (-1 - η / 4)) /
            (ε₀ / 4) ^ q := div_le_div_of_nonneg_right hmom_bd (by positivity)
      _ = C_B * (p : ℝ) ^ (-1 - η / 4) := by
          dsimp only [C_B]
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]; ring
  calc P.real {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (M *ᵥ fun i ↦ zStar i ω) -
          (σ ^ 2 / p) * M.trace|}
      ≤ P.real ((⋃ i : Fin p, {ω | T < |U i ω|}) ∪
          {ω | ε₀ / 4 < |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace|}) :=
        measureReal_mono hsub_union
    _ ≤ P.real (⋃ i : Fin p, {ω | T < |U i ω|}) +
          P.real {ω | ε₀ / 4 < |(fun i ↦ W i ω) ⬝ᵥ (M_W *ᵥ fun i ↦ W i ω) - M_W.trace|} :=
        measureReal_union_le _ _
    _ ≤ (C' + C_B) * (p : ℝ) ^ (-1 - η / 4) := by linarith
    _ ≤ (C' + C_B + 1) * (p : ℝ) ^ (-1 - η / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 2 (Bai–Silverstein Lemma B.26)**: quadratic-form concentration around `(σ² / p) tr(A)`
with polynomial tail rate `C_const * p ^ (-1 - η / 4)`. -/
theorem baiSilverstein_quadraticForm_tail_le {η ε C M_A σ : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hC : 0 < C) (hMA : 0 ≤ M_A) :
    ∃ C_const > 0, ∀ {p : ℕ}, 0 < p → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {zStar : Fin p → Ω → ℝ} {A : Ω → Matrix (Fin p) (Fin p) ℝ},
      (∀ i, AEMeasurable (zStar i) P) →
      iIndepFun zStar P →
      (∀ i, Integrable (fun ω ↦ |Real.sqrt p * zStar i ω| ^ (4 + η)) P) →
      (∀ i, ∫ ω, zStar i ω ∂P = 0) →
      (∀ i, ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = σ ^ 2) →
      (∀ i, ∫ ω, |Real.sqrt p * zStar i ω| ^ (4 + η) ∂P ≤ C) →
      AEMeasurable A P →
      IndepFun (fun ω i ↦ zStar i ω) A P →
      (∀ᵐ ω ∂P, (A ω).IsSymm) →
      (∀ᵐ ω ∂P, ‖A ω‖ ≤ M_A) →
      P.real {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
          (σ ^ 2 / p) * (A ω).trace|} ≤
        C_const * (p : ℝ) ^ (-1 - η / 4) := by
  by_cases hσ : σ = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p hp Ω _ P _ zStar A hz_meas _ hz_int _ hz_var _ _ _ _ _
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hae_z : ∀ᵐ ω ∂P, ∀ i : Fin p, zStar i ω = 0 := ae_all_iff.mpr fun i ↦ by
      have hint2 : Integrable (fun ω ↦ (Real.sqrt p * zStar i ω) ^ 2) P := by
        have h2 := integrable_of_abs_rpow_integrable ((hz_meas i).const_mul _) (hz_int i)
          (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
        exact h2.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
      have h0 : ∫ ω, (Real.sqrt p * zStar i ω) ^ 2 ∂P = 0 := by rw [hz_var i, hσ]; ring
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ω ↦ sq_nonneg _)
        hint2).mp h0
      exact hae0.mono fun ω hω ↦
        (mul_eq_zero.mp (sq_eq_zero_iff.mp hω)).resolve_left (Real.sqrt_pos.mpr hpR).ne'
    have hzero : P {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
        (σ ^ 2 / p) * (A ω).trace|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hae_z
      intro hzi
      simp only [Set.mem_ofPred_eq, show (fun i ↦ zStar i ω) = 0 from funext hzi, zero_dotProduct,
        hσ, zero_pow two_ne_zero, zero_div, zero_mul, sub_zero, abs_zero] at hω
      linarith
    rw [Measure.real, hzero, ENNReal.toReal_zero]
    positivity
  rcases eq_or_lt_of_le hMA with rfl | hMA_pos
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p _ Ω _ P _ zStar A _ _ _ _ _ _ _ _ _ hA_norm
    have hzero : P {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
        (σ ^ 2 / p) * (A ω).trace|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hA_norm
      intro hAn
      have hA0 : A ω = 0 := norm_le_zero_iff.mp hAn
      simp only [Set.mem_ofPred_eq, hA0, Matrix.zero_mulVec, dotProduct_zero, Matrix.trace_zero,
        mul_zero, sub_zero, abs_zero] at hω
      linarith
    rw [Measure.real, hzero, ENNReal.toReal_zero]
    positivity
  obtain ⟨P₀, C_tail, hC_tail, hdet⟩ := baiSilverstein_det_large_p hη hε hC hMA_pos hσ
  refine ⟨max (((max P₀ 1 : ℕ) : ℝ) ^ (1 + η / 4)) C_tail,
    lt_of_lt_of_le hC_tail (le_max_right _ _), ?_⟩
  intro p hp Ω _ P _ zStar A hz_meas hz_indep hz_int hz_mean hz_var hz_mom hA_meas hZA_indep
    _ hA_norm
  have hpR_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  by_cases hp_le : p ≤ P₀
  · calc P.real {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
            (σ ^ 2 / p) * (A ω).trace|}
        ≤ 1 := measureReal_le_one
      _ = (p : ℝ) ^ (1 + η / 4) * (p : ℝ) ^ (-1 - η / 4) := by
          rw [← Real.rpow_add hpR_pos, show (1 + η / 4) + (-1 - η / 4) = 0 by ring, Real.rpow_zero]
      _ ≤ ((max P₀ 1 : ℕ) : ℝ) ^ (1 + η / 4) * (p : ℝ) ^ (-1 - η / 4) := by
          gcongr; exact_mod_cast hp_le.trans (le_max_left P₀ 1)
      _ ≤ max (((max P₀ 1 : ℕ) : ℝ) ^ (1 + η / 4)) C_tail * (p : ℝ) ^ (-1 - η / 4) := by
          gcongr; exact le_max_left _ _
  have hp_gt : P₀ < p := Nat.lt_of_not_ge hp_le
  let Z : Ω → Fin p → ℝ := fun ω i ↦ zStar i ω
  have hZ_meas : AEMeasurable Z P := aemeasurable_pi_iff.mpr hz_meas
  let S : Set ((Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ) :=
    {q | ε < |q.1 ⬝ᵥ (q.2 *ᵥ q.1) - (σ ^ 2 / p) * q.2.trace|}
  have hS_cont : Continuous fun q : (Fin p → ℝ) × Matrix (Fin p) (Fin p) ℝ ↦
      |q.1 ⬝ᵥ (q.2 *ᵥ q.1) - (σ ^ 2 / p) * q.2.trace| := by
    refine Continuous.abs (Continuous.sub ?_ ?_)
    · simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul
        (continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
            ((continuous_apply j).comp continuous_fst))
    · refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp continuous_snd))
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const hS_cont).measurableSet
  have hprod : P.map (fun ω ↦ (Z ω, A ω)) = (P.map Z).prod (P.map A) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_meas hA_meas).mp hZA_indep
  have h_eq : P {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
        (σ ^ 2 / p) * (A ω).trace|} =
      ((P.map Z).prod (P.map A)) S := by
    rw [← hprod, Measure.map_apply_of_aemeasurable (hZ_meas.prodMk hA_meas) hS_meas]; rfl
  have hdisint : ((P.map Z).prod (P.map A)) S =
      ∫⁻ M, (P.map Z) ((fun z ↦ (z, M)) ⁻¹' S) ∂(P.map A) :=
    Measure.prod_apply_symm hS_meas
  have hA_map_ae : ∀ᵐ M ∂(P.map A), ‖M‖ ≤ M_A := by
    have hms_n : MeasurableSet {M : Matrix (Fin p) (Fin p) ℝ | ‖M‖ ≤ M_A} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    exact (ae_map_iff hA_meas hms_n).mpr hA_norm
  have hfiber : ∀ᵐ M ∂(P.map A),
      (P.map Z) ((fun z ↦ (z, M)) ⁻¹' S) ≤ ENNReal.ofReal (C_tail * (p : ℝ) ^ (-1 - η / 4)) := by
    refine hA_map_ae.mono fun M hM ↦ ?_
    have hS_M : MeasurableSet ((fun z ↦ (z, M)) ⁻¹' S) :=
      hS_meas.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply_of_aemeasurable hZ_meas hS_M]
    have hbound := hdet hp_gt hz_meas hz_indep hz_int hz_mean hz_var hz_mom M hM
    rw [Measure.real] at hbound
    exact (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P _)).symm).trans
      (ENNReal.ofReal_le_ofReal hbound)
  have hprobA : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA_meas).mpr inferInstance
  have hle_enn : P {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
        (σ ^ 2 / p) * (A ω).trace|} ≤ ENNReal.ofReal (C_tail * (p : ℝ) ^ (-1 - η / 4)) := by
    rw [h_eq, hdisint]
    calc ∫⁻ M, (P.map Z) ((fun z ↦ (z, M)) ⁻¹' S) ∂(P.map A)
        ≤ ∫⁻ _M, ENNReal.ofReal (C_tail * (p : ℝ) ^ (-1 - η / 4)) ∂(P.map A) :=
          lintegral_mono_ae hfiber
      _ = ENNReal.ofReal (C_tail * (p : ℝ) ^ (-1 - η / 4)) := by simp
  calc P.real {ω | ε < |(fun i ↦ zStar i ω) ⬝ᵥ (A ω *ᵥ fun i ↦ zStar i ω) -
          (σ ^ 2 / p) * (A ω).trace|}
      ≤ (ENNReal.ofReal (C_tail * (p : ℝ) ^ (-1 - η / 4))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = C_tail * (p : ℝ) ^ (-1 - η / 4) := ENNReal.toReal_ofReal (by positivity)
    _ ≤ max (((max P₀ 1 : ℕ) : ℝ) ^ (1 + η / 4)) C_tail * (p : ℝ) ^ (-1 - η / 4) := by
        gcongr; exact le_max_right _ _

end Lemma2

end Papers.arxiv_2106_02589
