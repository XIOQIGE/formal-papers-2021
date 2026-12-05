module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.BlockPowerFactorization
public import Papers.arxiv_2101_12381.SmallTimeApprox
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-Time Exponential Approximations and Unified Theorem 1

Large-$t$ exponential approximations (`t > (2 * μ.real A)⁻¹`) and unified
`Theorem \ref{theo:correct}` (Remark 4 constants) from `arXiv:2101.12381v1`, for $\psi$-mixing
and $\phi$-mixing (complete grammar / `secondOrderReturnTime μ A ≤ n + 1` and repaired general
incomplete grammar), plus a joint non-vacuity witness on `fairCoinMeasure`.
-/

public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section
namespace Papers.arxiv_2101_12381
open ProbabilityTheory SymbolicDynamics

/-! ### Remark 4 large-$t$ constants -/
section Remark4Constants
variable {α : Type*} [MeasurableSpace α]
/-- Remark 4 large-$t$ hitting constant `C₂ = 194 * M + 206` for $\psi$-mixing. -/
@[expose] def psiLargeHitConst (μ : Measure (ℕ → α)) : ℝ := 194 * psiMixingConst μ + 206
/-- Definitional unfolding of `psiLargeHitConst`. -/
lemma psiLargeHitConst_def (μ : Measure (ℕ → α)) :
    psiLargeHitConst μ = 194 * psiMixingConst μ + 206 := rfl
/-- Remark 4 large-$t$ exponential rate constant `C₃ = 66 * M + 89` for $\psi$-mixing. -/
@[expose] def psiExpRateConst (μ : Measure (ℕ → α)) : ℝ := 66 * psiMixingConst μ + 89
/-- Definitional unfolding of `psiExpRateConst`. -/
lemma psiExpRateConst_def (μ : Measure (ℕ → α)) :
    psiExpRateConst μ = 66 * psiMixingConst μ + 89 := rfl
/-- Remark 4 large-$t$ return constant `C₅ = 197 * M + 220` for $\psi$-mixing. -/
@[expose] def psiLargeRetConst (μ : Measure (ℕ → α)) : ℝ := 197 * psiMixingConst μ + 220
/-- Definitional unfolding of `psiLargeRetConst`. -/
lemma psiLargeRetConst_def (μ : Measure (ℕ → α)) :
    psiLargeRetConst μ = 197 * psiMixingConst μ + 220 := rfl
/-- Remark 4 large-$t$ hitting constant `C₂ = 143` for $\phi$-mixing. -/
@[expose] def phiLargeHitConst : ℝ := 143
/-- Definitional unfolding of `phiLargeHitConst`. -/
lemma phiLargeHitConst_def : phiLargeHitConst = 143 := rfl
/-- Remark 4 large-$t$ exponential rate constant `C₃ = 61` for $\phi$-mixing. -/
@[expose] def phiExpRateConst : ℝ := 61
/-- Definitional unfolding of `phiExpRateConst`. -/
lemma phiExpRateConst_def : phiExpRateConst = 61 := rfl
/-- Remark 4 large-$t$ return constant `C₅ = 170` for $\phi$-mixing. -/
@[expose] def phiLargeRetConst : ℝ := 170
/-- Definitional unfolding of `phiLargeRetConst`. -/
lemma phiLargeRetConst_def : phiLargeRetConst = 170 := rfl
end Remark4Constants

/-! ### Abstract large-$t$ block decomposition and exponential engine -/
section AbstractLargeTime
private lemma exp_half_lt : Real.exp (1 / 2) < 1.64873 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith only [h1, Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
private lemma abs_exp_neg_sub_exp_neg_le_of {a b M : ℝ} (hba : b ≤ a) (hbM : Real.exp (-b) ≤ M) :
    |Real.exp (-b) - Real.exp (-a)| ≤ M * (a - b) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
    (show Real.exp (-b) - Real.exp (-a) = Real.exp (-b) * (1 - Real.exp (-(a - b))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring)]
  exact mul_le_mul hbM (by linarith only [Real.add_one_le_exp (-(a - b))]) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith only [hba]))) ((Real.exp_pos _).le.trans hbM)
private lemma exp_neg_mul_sub_le {ρ y x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hyx : y ≤ x)
    (hy0 : 0 ≤ y) : 0 ≤ Real.exp (-ρ * y) - Real.exp (-ρ * x) ∧
      Real.exp (-ρ * y) - Real.exp (-ρ * x) ≤ x - y := by
  have hbd := abs_exp_neg_sub_exp_neg_le_of (mul_le_mul_of_nonneg_left hyx hρ0)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ0 hy0)))
  rw [show -(ρ * y) = -ρ * y by ring, show -(ρ * x) = -ρ * x by ring, one_mul, ← mul_sub] at hbd
  exact ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith only [hρ0, hyx])),
    (le_abs_self _).trans (hbd.trans (mul_le_of_le_one_left (sub_nonneg.mpr hyx) hρ1))⟩
private lemma abs_mul_pow_sub_mul_pow_le {q₀ r₀ q₁ r₁ m : ℝ} {k : ℕ} (hk1 : 1 ≤ k)
    (hq₀0 : 0 ≤ q₀) (hr₀0 : 0 ≤ r₀) (hq₁0 : 0 ≤ q₁) (hr₁0 : 0 ≤ r₁) (hq₀m : q₀ ≤ m)
    (hr₀m : r₀ ≤ m) (hq₁m : q₁ ≤ m) (hr₁m : r₁ ≤ m) : |q₀ * r₀ ^ (k - 1) - q₁ * r₁ ^ (k - 1)| ≤
      (|q₀ - q₁| + ((k - 1 : ℕ) : ℝ) * |r₀ - r₁|) * m ^ (k - 1) := by
  have hm0 : 0 ≤ m := hq₀0.trans hq₀m
  induction k, hk1 using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
    have h1 : |(q₀ * r₀ ^ (k - 1) - q₁ * r₁ ^ (k - 1)) * r₀| ≤
        (|q₀ - q₁| + ((k - 1 : ℕ) : ℝ) * |r₀ - r₁|) * m ^ k := by
      rw [abs_mul, abs_of_nonneg hr₀0]; exact (mul_le_mul ih hr₀m hr₀0 (by positivity)).trans_eq
        (by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1])
    have h2 : |q₁ * r₁ ^ (k - 1) * (r₀ - r₁)| ≤ |r₀ - r₁| * m ^ k := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq₁0 (pow_nonneg hr₁0 _)), mul_comm _ |r₀ - r₁|]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul hq₁m (pow_le_pow_left₀ hr₁0 hr₁m _)
        (pow_nonneg hr₁0 _) hm0).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hk1]))
        (abs_nonneg _)
    have hkc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast (by omega : k - 1 + 1 = k)
    rw [Nat.add_sub_cancel, (show q₀ * r₀ ^ k - q₁ * r₁ ^ k = (q₀ * r₀ ^ (k - 1) - q₁ * r₁ ^
        (k - 1)) * r₀ + q₁ * r₁ ^ (k - 1) * (r₀ - r₁) by
      rw [(show r₀ ^ k = r₀ ^ (k - 1) * r₀ by rw [← pow_succ, Nat.sub_add_cancel hk1]),
        (show r₁ ^ k = r₁ ^ (k - 1) * r₁ by rw [← pow_succ, Nat.sub_add_cancel hk1])]; ring)]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [← hkc]; ring))
private lemma pow_succ_add_pred_mul_le {p : ℝ} (hp : 1 / 2 ≤ p) (k j : ℕ) (hk1 : 1 ≤ k) :
    p ^ (j + 1) + ((k - 1 : ℕ) : ℝ) * p ^ j ≤ 2 * (k : ℝ) * p ^ (j + 1) := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hjp : p ^ j ≤ 2 * p ^ (j + 1) := by rw [pow_succ']; nlinarith only [hp, pow_nonneg hp0 j]
  have hke : 1 + ((k - 1 : ℕ) : ℝ) = k := by exact_mod_cast (by omega : 1 + (k - 1) = k)
  exact (add_le_add (by linarith only [pow_nonneg hp0 (j + 1)] : p ^ (j + 1) ≤ 2 * p ^ (j + 1))
    (mul_le_mul_of_nonneg_left hjp (Nat.cast_nonneg _))).trans_eq (by rw [← hke]; ring)
private lemma blk_comb_le {a b p_r C_blk err S₁ S₀ B_p E : ℝ} {k : ℕ} (hb0 : 0 ≤ b)
    (hp0 : 0 ≤ p_r) (hp1 : p_r ≤ 1) (hC_blk0 : 0 ≤ C_blk) (herr0 : 0 ≤ err)
    (ha : a ≤ C_blk * err * S₁) (hb : b ≤ C_blk * err * ((k - 1 : ℕ) : ℝ) * S₀)
    (hs : S₁ + ((k - 1 : ℕ) : ℝ) * S₀ ≤ 2 * (k : ℝ) * S₁) (hSE : S₁ ≤ B_p * E) :
    a + b * p_r ≤ B_p * (2 * C_blk) * (k : ℝ) * err * E :=
  ((add_le_add ha (mul_le_mul hb hp1 hp0 (by linarith only [hb0, hb]))).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hSE (by positivity)))
      (mul_nonneg hC_blk0 herr0)).trans_eq (by ring))
private lemma pow_absorb {μA f r t ρ p K err C_r : ℝ} {k m : ℕ} (hμA : 0 < μA)
    (hf : f ≤ (2 * μA)⁻¹) (hf0 : 0 ≤ f) (hr0 : 0 ≤ r) (ht : t = k * f + r) (hm : m ≤ k)
    (hk : (k : ℝ) ≤ 2 * (3001 / 3000 : ℝ) * (μA * t)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp0 : 0 ≤ p)
    (hK0 : 0 ≤ K) (he0 : 0 ≤ err) (hp : p ≤ Real.exp (-ρ * μA * f) + K * err)
    (hCr : 2 * (3001 / 3000 : ℝ) * 1.64873 * K ≤ C_r) : p ^ m ≤
      Real.exp (μA * (((k - m : ℕ) : ℝ) * f + r)) * Real.exp (-μA * t * (ρ - C_r * err)) := by
  have hμf : μA * f ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hf hμA.le).trans_eq (by field_simp)
  have hexp : Real.exp (ρ * μA * f) ≤ 1.64873 :=
    (Real.exp_le_exp.mpr (by nlinarith only [hρ0, hρ1, hμf, hμA, hf0])).trans exp_half_lt.le
  have hfac : K * err ≤ Real.exp (-ρ * μA * f) * (1.64873 * K * err) :=
    (show K * err = Real.exp (-ρ * μA * f) * (Real.exp (ρ * μA * f) * (K * err)) by
      rw [← mul_assoc, ← Real.exp_add]; simp) ▸ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hexp (mul_nonneg hK0 he0)) (Real.exp_pos _).le).trans_eq (by ring)
  have hp_exp : p ≤ Real.exp (-ρ * μA * f + 1.64873 * K * err) :=
    (by linarith only [hp, hfac] : p ≤ Real.exp (-ρ * μA * f) * (1 + 1.64873 * K * err)).trans
      ((mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (1.64873 * K * err)])
        (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  have hm_err : (m : ℝ) * (1.64873 * K * err) ≤ C_r * err * (μA * t) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hk (by positivity)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCr he0) (by rw [ht]; positivity)).trans_eq' (by ring)))
  have hpm : p ^ m ≤ Real.exp ((m : ℝ) * (-ρ * μA * f) + C_r * err * (μA * t)) :=
    (pow_le_pow_left₀ hp0 hp_exp m).trans ((Real.exp_le_exp.mpr (by
      rw [mul_add]; linarith only [hm_err])).trans_eq' (Real.exp_nat_mul _ m))
  have hlin : (m : ℝ) * (-ρ * μA * f) = -ρ * μA * t + ρ * μA * (((k - m : ℕ) : ℝ) * f + r) := by
    rw [Nat.cast_sub hm, ht]; ring
  have hrm : ρ * (μA * (((k - m : ℕ) : ℝ) * f + r)) ≤
      μA * (((k - m : ℕ) : ℝ) * f + r) := mul_le_of_le_one_left
    (mul_nonneg hμA.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hf0) hr0)) hρ1
  exact hpm.trans ((Real.exp_le_exp.mpr (by nlinarith only [hlin, hrm])).trans_eq
    (Real.exp_add _ _))
private lemma large_time_bundle_core (p q : ℝ → ℝ) {μA ρ τ t err Cs K Cb Cr Ch Cret D R : ℝ}
    {fNat : ℕ} (hμA : 0 < μA) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h3000 : 3000 ≤ fNat)
    (hf_le : (fNat : ℝ) ≤ (2 * μA)⁻¹) (hf_gt : (2 * μA)⁻¹ < (fNat : ℝ) + 1)
    (ht_gt : (2 * μA)⁻¹ < t) (hτ0 : 0 ≤ τ) (hτ_mul : μA * τ < 1 / 2)
    (hc : 0 ≤ err ∧ 0 ≤ Cs ∧ Cs ≤ K ∧ 0 ≤ Cb ∧ 0 ≤ D ∧ τ * μA ≤ D * err ∧
      2 * (3001 / 3000 : ℝ) * 1.64873 * K ≤ Cr ∧
      2 * (3001 / 3000 : ℝ) * 1.64873 * (2 * Cb) + 2 * (3001 / 3000 : ℝ) * 2.7182818286 * Cs +
        2 * 1.64873 * Cs ≤ Ch ∧
      2 * (3001 / 3000 : ℝ) * 2.7182818286 * (2 * Cb) + 2 * (3001 / 3000 : ℝ) * 2.7182818286 *
        Cs + 2 * 1.64873 * (Cs + 1.64873 * D) ≤ Cret)
    (hp : ∀ s, 0 ≤ s → 0 ≤ p s ∧ p s ≤ 1) (hq0 : 0 ≤ q (fNat : ℝ))
    (hR_half : 1 / 2 ≤ R) (hR_le : R ≤ Real.exp (-ρ * μA * fNat) + K * err)
    (hsm : ∀ s, 0 ≤ s → s ≤ (2 * μA)⁻¹ → |p s - Real.exp (-ρ * μA * s)| ≤ Cs * err)
    (hqf : |q (fNat : ℝ) - ρ * Real.exp (-ρ * μA * fNat)| ≤ Cs * err)
    (hm_add : ∀ k : ℕ, 1 ≤ k → ∀ r, 0 ≤ r → |p ((k * fNat : ℕ) + r) - p ((k * fNat : ℕ) : ℝ) *
      p r| ≤ Cb * err * R ^ k) (hm_mul : ∀ k : ℕ, 1 ≤ k → |p ((k * fNat : ℕ) : ℝ) -
      p (fNat : ℝ) ^ k| ≤ Cb * err * ((k - 1 : ℕ) : ℝ) * R ^ (k - 1))
    (hc_add : ∀ k : ℕ, 1 ≤ k → ∀ r, 0 ≤ r → |q ((k * fNat : ℕ) + r) - q ((k * fNat : ℕ) : ℝ) *
      p r| ≤ Cb * err * R ^ (k - 1)) (hc_mul : ∀ k : ℕ, 1 ≤ k → |q ((k * fNat : ℕ) : ℝ) -
      q (fNat : ℝ) * p (fNat : ℝ) ^ (k - 1)| ≤ Cb * err * ((k - 1 : ℕ) : ℝ) * R ^ (k - 2)) :
    |p t - Real.exp (-ρ * μA * t)| ≤ Ch * μA * t * err * Real.exp (-μA * t * (ρ - Cr * err)) ∧
      |q t - ρ * Real.exp (-ρ * μA * (t - τ))| ≤
        Cret * μA * t * err * Real.exp (-μA * t * (ρ - Cr * err)) := by
  rcases hc with ⟨he0, hCs0, hCsK, hCb0, hD0, hτe, hCr, hCh, hCret⟩
  have hf_pos : (0 : ℝ) < fNat := by exact_mod_cast (by omega : 0 < fNat)
  have ht_pos : 0 < t := lt_trans (inv_pos.mpr (by positivity)) ht_gt
  set k := Nat.floor (t / (fNat : ℝ)); set r := t - (k : ℝ) * (fNat : ℝ)
  have hk1 : 1 ≤ k := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ t / fNat by
    rw [Nat.cast_one]; exact (one_le_div hf_pos).mpr (hf_le.trans_lt ht_gt).le)
  have hr0 : 0 ≤ r := by
    have h := (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht_pos.le hf_pos.le))
      hf_pos.le).trans_eq (div_mul_cancel₀ t hf_pos.ne'); dsimp [r]; linarith only [h]
  have hr_le : r ≤ (2 * μA)⁻¹ := (show r ≤ fNat by
    have hlt : t < ((k : ℝ) + 1) * fNat := (div_lt_iff₀ hf_pos).mp (Nat.lt_floor_add_one _)
    dsimp [r]; linarith only [hlt]).trans hf_le
  have ht_eq : t = (k : ℝ) * (fNat : ℝ) + r := by dsimp [r]; ring
  have hmul1 : ∀ {x : ℝ}, (2 * μA)⁻¹ < x → 1 < 2 * μA * x := fun {x} hx ↦ by
    have h := (mul_lt_mul_of_pos_left hx (mul_pos two_pos hμA)).trans_eq'
      (mul_inv_cancel₀ (mul_pos two_pos hμA).ne'); linarith only [h]
  have h1_2At : 1 ≤ 2 * (μA * t) := by linarith only [hmul1 ht_gt]
  have hk_le : (k : ℝ) ≤ 2 * (3001 / 3000 : ℝ) * (μA * t) := by
    have h1 := hmul1 hf_gt; have h3 := (by exact_mod_cast h3000 : (3000 : ℝ) ≤ fNat)
    have h1f : 1 ≤ 2 * (3001 / 3000 : ℝ) * (μA * fNat) := by nlinarith only [h1, h3, hμA]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg k) h1f).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by dsimp [r] at hr0; linarith only [hr0] : (k : ℝ) * fNat ≤ t)
        hμA.le) (by norm_num)).trans_eq' (by ring))
  have hAr : μA * r ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hr_le hμA.le).trans_eq (by field_simp)
  have hAf : μA * fNat ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hf_le hμA.le).trans_eq (by field_simp)
  have hexp_r : Real.exp (μA * r) ≤ 1.64873 := (Real.exp_le_exp.mpr hAr).trans exp_half_lt.le
  have hexp_rf : Real.exp (μA * (r + fNat)) ≤ 2.7182818286 :=
    (Real.exp_le_exp.mpr (by nlinarith only [hAr, hAf])).trans Real.exp_one_lt_d9.le
  have hK0 : 0 ≤ K := hCs0.trans hCsK
  have hCr0 : 0 ≤ Cr := (mul_nonneg (by norm_num) hK0).trans hCr
  have hmk : R ^ k ≤ Real.exp (μA * r) * Real.exp (-μA * t * (ρ - Cr * err)) :=
    (pow_absorb hμA hf_le (Nat.cast_nonneg fNat) hr0 ht_eq le_rfl hk_le hρ0 hρ1
      (by linarith only [hR_half]) hK0 he0 hR_le hCr).trans_eq (by
        rw [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add])
  have hmk1 : R ^ (k - 1) ≤ Real.exp (μA * (r + fNat)) * Real.exp (-μA * t * (ρ - Cr * err)) :=
    (pow_absorb hμA hf_le (Nat.cast_nonneg fNat) hr0 ht_eq (Nat.sub_le k 1) hk_le hρ0
      hρ1 (by linarith only [hR_half]) hK0 he0 hR_le hCr).trans_eq (by
        rw [show k - (k - 1) = 1 by omega, Nat.cast_one, one_mul, add_comm (fNat : ℝ) r])
  have hm_pow : (Real.exp (-ρ * μA * fNat) + K * err) ^ (k - 1) ≤
      Real.exp (μA * (r + fNat)) * Real.exp (-μA * t * (ρ - Cr * err)) :=
    (pow_absorb hμA hf_le (Nat.cast_nonneg fNat) hr0 ht_eq (Nat.sub_le k 1) hk_le hρ0
      hρ1 (add_nonneg (Real.exp_pos _).le (mul_nonneg hK0 he0)) hK0 he0 le_rfl hCr).trans_eq (by
        rw [show k - (k - 1) = 1 by omega, Nat.cast_one, one_mul, add_comm (fNat : ℝ) r])
  set E := Real.exp (-μA * t * (ρ - Cr * err)); have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hkt_eq : ((k * fNat : ℕ) : ℝ) + r = t := by rw [ht_eq]; push_cast; ring
  have hkf_eq : (k : ℝ) * (fNat : ℝ) = ((k * fNat : ℕ) : ℝ) := by push_cast; ring
  let ex : ℝ → ℝ := fun x ↦ Real.exp (-ρ * μA * x)
  set e := ex fNat; set m := e + K * err
  have hAt0 : 0 ≤ μA * t := by rw [ht_eq]; positivity
  have hKe : Cs * err ≤ K * err := mul_le_mul_of_nonneg_right hCsK he0
  have hm0 : 0 ≤ m := add_nonneg (Real.exp_pos _).le (mul_nonneg hK0 he0)
  have hf_diff := hsm fNat (Nat.cast_nonneg _) hf_le
  have hpf_le : p fNat ≤ m := by
    have := (abs_le.mp hf_diff).2; dsimp [m, e, ex]; linarith only [this, hKe]
  have step : ∀ (val : ℝ → ℝ) (Bp Cmix ρf τr Dv Cout : ℝ), 0 ≤ ρf → ρf ≤ 1 → 0 ≤ τr →
      μA * τr ≤ 1 / 2 → 0 ≤ Dv → τr * μA ≤ Dv * err → 0 ≤ Cmix → 0 ≤ Bp →
      2 * (3001 / 3000 : ℝ) * Bp * Cmix + 2 * (3001 / 3000 : ℝ) * 2.7182818286 * Cs +
        2 * 1.64873 * (Cs + 1.64873 * Dv) ≤ Cout → 0 ≤ val fNat →
      |val fNat - ρf * e| ≤ Cs * err → |val t - val ((k : ℝ) * fNat) * p r| +
        |val ((k : ℝ) * fNat) - val fNat * p fNat ^ (k - 1)| * p r ≤
        Bp * Cmix * (k : ℝ) * err * E → |val t - ρf * ex (t - τr)| ≤ Cout * μA * t * err * E := by
    intro val Bp Cmix ρf τr Dv Cout hρf0 hρf1 hτ0' hτh hDv0 hτe' hCm0 hBp0 hCout hq0' hq_bd hblk
    set T := ρf * ex (t - τr)
    have hρe : ρf * e ≤ e := mul_le_of_le_one_left (Real.exp_pos _).le hρf1
    have hq₀_m : val fNat ≤ m := by
      have := (abs_le.mp hq_bd).2; dsimp [m, e, ex] at hρe ⊢; linarith only [this, hρe, hKe]
    have hpow_diff : |val fNat * p fNat ^ (k - 1) - (ρf * e) * e ^ (k - 1)| ≤
        (k : ℝ) * (Cs * err) * m ^ (k - 1) := by
      have hkc : 1 + ((k - 1 : ℕ) : ℝ) = k := by exact_mod_cast (by omega : 1 + (k - 1) = k)
      refine (abs_mul_pow_sub_mul_pow_le hk1 hq0' (hp _ (Nat.cast_nonneg _)).1
        (mul_nonneg hρf0 (Real.exp_pos _).le) (Real.exp_pos _).le hq₀_m hpf_le
        (hρe.trans (le_add_of_nonneg_right (mul_nonneg hK0 he0)))
        (le_add_of_nonneg_right (mul_nonneg hK0 he0))).trans (mul_le_mul_of_nonneg_right ?_
        (pow_nonneg hm0 _))
      rw [← hkc, add_mul, one_mul]; exact add_le_add hq_bd (mul_le_mul_of_nonneg_left hf_diff
        (Nat.cast_nonneg _))
    have htail_eq : (ρf * e) * e ^ (k - 1) = ρf * ex ((k : ℝ) * fNat) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]; dsimp [e, ex]
      rw [← Real.exp_nat_mul]; congr 2; ring
    have hr_exp_bd : |(ρf * e) * e ^ (k - 1) * p r - T| ≤
        1.64873 * (Cs + 1.64873 * Dv) * err * E := by
      have heq : (ρf * e) * e ^ (k - 1) * p r - T =
          ρf * ex ((k : ℝ) * fNat) * (p r - ex (r - τr)) := by
        dsimp only [T]; rw [htail_eq]; dsimp only [ex]
        rw [show -ρ * μA * (t - τr) = -ρ * μA * ((k : ℝ) * fNat) + -ρ * μA * (r - τr) by
          rw [ht_eq]; ring, Real.exp_add]; ring
      have hshift : |ex r - ex (r - τr)| ≤ 1.64873 * Dv * err := by
        have hτb : -(ρ * μA * (r - τr)) ≤ 1 / 2 := by
          have h1 : μA * τr - μA * r ≤ μA * τr := sub_le_self _ (mul_nonneg hμA.le hr0)
          have h2 : ρ * (μA * τr - μA * r) ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left (h1.trans hτh) hρ0).trans (by linarith only [hρ1])
          linarith only [h2]
        have hbd := abs_exp_neg_sub_exp_neg_le_of (b := ρ * μA * (r - τr)) (a := ρ * μA * r)
          (mul_le_mul_of_nonneg_left (sub_le_self r hτ0') (mul_nonneg hρ0 hμA.le))
          ((Real.exp_le_exp.mpr hτb).trans exp_half_lt.le)
        rw [show -(ρ * μA * (r - τr)) = -ρ * μA * (r - τr) by ring,
          show -(ρ * μA * r) = -ρ * μA * r by ring, abs_sub_comm] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left ((show ρ * μA * r - ρ * μA * (r - τr) =
          ρ * (τr * μA) by ring) ▸ (mul_le_of_le_one_left (mul_nonneg hτ0' hμA.le) hρ1).trans
          hτe') (by norm_num)).trans_eq (by ring))
      have hdiff_r : |p r - ex (r - τr)| ≤ (Cs + 1.64873 * Dv) * err :=
        (abs_sub_le (p r) (ex r) _).trans ((add_le_add (hsm r hr0 hr_le) hshift).trans_eq (by ring))
      have hpref : ρf * ex ((k : ℝ) * fNat) ≤ 1.64873 * E := by
        have h1 : Real.exp (ρ * μA * r) ≤ 1.64873 :=
          (Real.exp_le_exp.mpr ((mul_assoc ρ μA r).symm ▸
            mul_le_of_le_one_left (mul_nonneg hμA.le hr0) hρ1)).trans hexp_r
        have h2 : ex t ≤ E := Real.exp_le_exp.mpr (by
          have hmul_nn : 0 ≤ (μA * t) * (Cr * err) := mul_nonneg hAt0 (mul_nonneg hCr0 he0)
          linarith only [hmul_nn])
        dsimp only [ex]; rw [show -ρ * μA * ((k : ℝ) * fNat) = ρ * μA * r + -ρ * μA * t by
          rw [ht_eq]; ring, Real.exp_add]
        exact (mul_le_mul_of_nonneg_right hρf1 (by positivity)).trans
          ((one_mul _).trans_le (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)))
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hρf0 (Real.exp_pos _).le)]
      exact (mul_le_mul hpref hdiff_r (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h12 : |val t - val ((k : ℝ) * fNat) * p r| + |val ((k : ℝ) * fNat) - val fNat *
        p fNat ^ (k - 1)| * p r ≤ (2 * (3001 / 3000 : ℝ) * Bp * Cmix) * μA * t * err * E :=
      hblk.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le (mul_nonneg hBp0 hCm0)) he0) hE0).trans_eq (by ring))
    have h3 : |val fNat * p fNat ^ (k - 1) - (ρf * e) * e ^ (k - 1)| * p r ≤
        (2 * (3001 / 3000 : ℝ) * 2.7182818286 * Cs) * μA * t * err * E :=
      (mul_le_mul_of_nonneg_left (hp r hr0).2 (abs_nonneg _)).trans
        ((mul_one _).trans_le ((hpow_diff.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right hk_le (mul_nonneg hCs0 he0))
          (hm_pow.trans (mul_le_mul_of_nonneg_right hexp_rf hE0)) (pow_nonneg hm0 _)
          (by positivity))).trans_eq (by ring)))
    have h4 : |(ρf * e) * e ^ (k - 1) * p r - T| ≤
        (2 * 1.64873 * (Cs + 1.64873 * Dv)) * μA * t * err * E :=
      (hr_exp_bd.trans (le_mul_of_one_le_right (by positivity) h1_2At)).trans_eq (by ring)
    have ha := abs_sub_le (val t) (val ((k : ℝ) * fNat) * p r) T
    have hb := abs_sub_le (val ((k : ℝ) * fNat) * p r) (val fNat * p fNat ^ (k - 1) * p r) T
    have hc := abs_sub_le (val fNat * p fNat ^ (k - 1) * p r) ((ρf * e) * e ^ (k - 1) * p r) T
    rw [← sub_mul, abs_mul, abs_of_nonneg (hp r hr0).1] at hb hc
    have hcomb : (2 * (3001 / 3000 : ℝ) * Bp * Cmix + 2 * (3001 / 3000 : ℝ) * 2.7182818286 *
        Cs + 2 * 1.64873 * (Cs + 1.64873 * Dv)) * μA * t * err * E ≤ Cout * μA * t * err * E := by
      nlinarith only [hCout, mul_nonneg (mul_nonneg hAt0 he0) hE0]
    linarith only [ha, hb, hc, h12, h3, h4, hcomb]
  refine ⟨?_, ?_⟩
  · have hblk : |p t - p ((k : ℝ) * fNat) * p r| + |p ((k : ℝ) * fNat) - p fNat * p fNat ^
        (k - 1)| * p r ≤ 1.64873 * (2 * Cb) * (k : ℝ) * err * E := by
      rw [hkf_eq, ← pow_succ', Nat.sub_add_cancel hk1, ← hkt_eq]
      have hs := pow_succ_add_pred_mul_le hR_half k (k - 1) hk1; rw [Nat.sub_add_cancel hk1] at hs
      exact blk_comb_le (abs_nonneg _) (hp r hr0).1 (hp r hr0).2 hCb0 he0 (hm_add k hk1 r hr0)
        (hm_mul k hk1) hs (hmk.trans (mul_le_mul_of_nonneg_right hexp_r hE0))
    simpa only [sub_zero, one_mul] using step p 1.64873 (2 * Cb) 1 0 0 Ch zero_le_one le_rfl
      le_rfl (by simp) le_rfl (by simp) (by positivity) (by norm_num) (by simpa using hCh)
      (hp fNat (Nat.cast_nonneg _)).1 (by rw [one_mul]; exact hf_diff) hblk
  · have hblk : |q t - q ((k : ℝ) * fNat) * p r| + |q ((k : ℝ) * fNat) - q fNat * p fNat ^
        (k - 1)| * p r ≤ 2.7182818286 * (2 * Cb) * (k : ℝ) * err * E := by
      rw [hkf_eq, ← hkt_eq]
      have hs : R ^ (k - 1) + ((k - 1 : ℕ) : ℝ) * R ^ (k - 2) ≤ 2 * (k : ℝ) * R ^ (k - 1) := by
        rcases Nat.eq_or_lt_of_le hk1 with hkeq | _
        · rw [← hkeq]; simp
        · simpa [show k - 2 + 1 = k - 1 by omega] using
            pow_succ_add_pred_mul_le hR_half k (k - 2) hk1
      exact blk_comb_le (abs_nonneg _) (hp r hr0).1 (hp r hr0).2 hCb0 he0 (hc_add k hk1 r hr0)
        (hc_mul k hk1) hs (hmk1.trans (mul_le_mul_of_nonneg_right hexp_rf hE0))
    exact step q 2.7182818286 (2 * Cb) ρ τ D Cret hρ0 hρ1 hτ0 hτ_mul.le hD0 hτe (by positivity)
      (by norm_num) hCret hq0 hqf hblk
end AbstractLargeTime

/-! ### Explicit large-$t$ bounds under $\psi$-mixing and $\phi$-mixing -/
section ExplicitLargeTimeBounds
variable {α : Type*} [MeasurableSpace α] [ms : MeasurableSingletonClass α]
  {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
private abbrev largeTimeProp (μ : Measure (ℕ → α)) (A : Set (ℕ → α))
    (Ch Cr_out Cr err t : ℝ) : Prop :=
  |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      Ch * μ.real A * t * err * Real.exp (-μ.real A * t * (potentialWell μ A - Cr * err)) ∧
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A *
        Real.exp (-potentialWell μ A * μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤
      Cr_out * μ.real A * t * err * Real.exp (-μ.real A * t * (potentialWell μ A - Cr * err))
private lemma nat_mul_measureReal_add_psi_le_psiError
    (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ} (w : Fin n → α) :
    (n : ℝ) * μ.real (wordCylinder w) + (psiMixingCoeff (coordProcess α) μ n).toReal ≤
      psiError μ w := by
  rw [psiError_def]; linarith [mul_le_mul_of_nonneg_left (measureReal_wordCylinder_le_wordSuffix
    hstat w (secondOrderReturnTime μ (wordCylinder w) - psiMixingDelay (coordProcess α) μ))
    (Nat.cast_nonneg n)]
private lemma nat_mul_measureReal_le_phiError (hstat : IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hne : (escapingReturnSet μ (wordCylinder w)).Nonempty) :
    (n : ℝ) * μ.real (wordCylinder w) ≤ phiError μ w := by
  rw [phiError_def]
  refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, secondOrderReturnTime_pos hne⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, _, rfl⟩; dsimp only
  have h1 : (n : ℝ) * μ.real (wordCylinder w) ≤ ((n : ℝ) +
      (shortestReturn μ (wordCylinder w) : ℝ)) * μ.real (wordSuffix w k) := mul_le_mul
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (measureReal_wordCylinder_le_wordSuffix hstat w k)
    measureReal_nonneg (by positivity)
  linarith [phiMixingCoeff_nonneg (coordProcess α) μ (secondOrderReturnTime μ (wordCylinder w) - k)]
omit ms [IsProbabilityMeasure μ] in
private lemma kacHalfScaleNat_le_inv_two_mul {A : Set (ℕ → α)} :
    (kacHalfScaleNat μ A : ℝ) ≤ (2 * μ.real A)⁻¹ :=
  kacHalfScaleNat_def μ A ▸ kacHalfScale_def μ A ▸ Nat.floor_le (kacHalfScale_nonneg μ A)
omit ms in
private lemma shortestReturn_le_kacHalfScaleNat {A : Set (ℕ → α)} (hA0 : μ A ≠ 0)
    (hmul : μ.real A * (shortestReturn μ A : ℝ) < 1 / 2) :
    (shortestReturn μ A : ℝ) ≤ (kacHalfScaleNat μ A : ℝ) := by
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  exact_mod_cast Nat.le_floor (show ((shortestReturn μ A : ℕ) : ℝ) ≤ kacHalfScale μ A by
    rw [kacHalfScale_def, inv_eq_one_div, le_div_iff₀ (mul_pos two_pos hApos)]
    linarith only [hmul])
omit ms [IsProbabilityMeasure μ] in
private lemma mvt_fNat_sub_2n {A : Set (ℕ → α)} {n : ℕ} (h2nf : 2 * n ≤ kacHalfScaleNat μ A) :
    Real.exp (-potentialWell μ A * μ.real A * ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ)) -
      Real.exp (-potentialWell μ A * μ.real A * (kacHalfScaleNat μ A : ℝ)) ≤
      2 * (n : ℝ) * μ.real A := by
  set fNat := kacHalfScaleNat μ A
  have hmvt := (exp_neg_mul_sub_le (potentialWell_nonneg μ A) (potentialWell_le_one μ A)
    (y := μ.real A * ((fNat - 2 * n : ℕ) : ℝ)) (x := μ.real A * fNat)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le fNat (2 * n)) measureReal_nonneg)
    (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))).2
  rw [show -potentialWell μ A * μ.real A * ((fNat - 2 * n : ℕ) : ℝ) = -potentialWell μ A *
      (μ.real A * ((fNat - 2 * n : ℕ) : ℝ)) by ring, show -potentialWell μ A * μ.real A * fNat =
      -potentialWell μ A * (μ.real A * fNat) by ring]
  exact hmvt.trans_eq (by rw [← mul_sub, show (fNat : ℝ) - ((fNat - 2 * n : ℕ) : ℝ) = 2 * n by
    rw [Nat.cast_sub h2nf, Nat.cast_mul, Nat.cast_ofNat]; ring]; ring)
omit ms [IsProbabilityMeasure μ] in
private lemma cond_fNat_sub_exp_le {A : Set (ℕ → α)}
    (hτ_le : (shortestReturn μ A : ℝ) ≤ (kacHalfScaleNat μ A : ℝ)) {B : ℝ}
    (hcond : |(μ[|A]).real (hittingTimeGtReal A (kacHalfScaleNat μ A : ℝ)) - potentialWell μ A *
      Real.exp (-potentialWell μ A * μ.real A *
        ((kacHalfScaleNat μ A : ℝ) - (shortestReturn μ A : ℝ)))| ≤ B) :
    |(μ[|A]).real (hittingTimeGtReal A (kacHalfScaleNat μ A : ℝ)) - potentialWell μ A *
      Real.exp (-potentialWell μ A * μ.real A * (kacHalfScaleNat μ A : ℝ))| ≤
      B + (shortestReturn μ A : ℝ) * μ.real A := by
  set fNat := kacHalfScaleNat μ A; set ρ := potentialWell μ A; set τ := shortestReturn μ A
  have hρ0 := potentialWell_nonneg μ A; have hρ1 := potentialWell_le_one μ A
  have ⟨hmvt_nn, hmvt_τ⟩ := exp_neg_mul_sub_le hρ0 hρ1 (y := μ.real A * ((fNat : ℝ) - τ))
    (x := μ.real A * fNat) (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
    measureReal_nonneg) (mul_nonneg measureReal_nonneg (sub_nonneg.mpr hτ_le))
  rw [show -ρ * (μ.real A * ((fNat : ℝ) - τ)) = -ρ * μ.real A * ((fNat : ℝ) - τ) by ring,
    show -ρ * (μ.real A * fNat) = -ρ * μ.real A * fNat by ring] at hmvt_nn hmvt_τ
  have htri := abs_add_le ((μ[|A]).real (hittingTimeGtReal A fNat) - ρ * Real.exp (-ρ * μ.real A *
    (fNat - τ))) (ρ * (Real.exp (-ρ * μ.real A * (fNat - τ)) - Real.exp (-ρ * μ.real A * fNat)))
  rw [abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hmvt_nn] at htri
  rw [show (μ[|A]).real (hittingTimeGtReal A fNat) - ρ * Real.exp (-ρ * μ.real A * fNat) =
    ((μ[|A]).real (hittingTimeGtReal A fNat) - ρ * Real.exp (-ρ * μ.real A * (fNat - τ))) +
      ρ * (Real.exp (-ρ * μ.real A * (fNat - τ)) - Real.exp (-ρ * μ.real A * fNat)) by ring]
  nlinarith only [htri, hcond, hmvt_τ, mul_le_of_le_one_left hmvt_nn hρ1]
private lemma psi_large_bundle (hstat : IsStationaryProcess (coordProcess α) μ)
    (hψ : IsProcessPsiMixing (coordProcess α) μ) {n : ℕ} (hn : psiThreshold μ ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : largeTimeProp μ (wordCylinder w)
      (psiLargeHitConst μ) (psiLargeRetConst μ) (psiExpRateConst μ) (psiError μ w) t := by
  set A := wordCylinder w; have hAm := measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hM1 := one_le_psiMixingConst μ; set fNat := kacHalfScaleNat μ A
  let ψn := (psiMixingCoeff (coordProcess α) μ n).toReal
  let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
  have hψn0 : 0 ≤ ψn := ENNReal.toReal_nonneg
  have hf_le : (fNat : ℝ) ≤ (2 * μ.real A)⁻¹ := kacHalfScaleNat_le_inv_two_mul
  have hf_gt : (2 * μ.real A)⁻¹ < (fNat : ℝ) + 1 := by
    dsimp [fNat]; rw [kacHalfScaleNat_def, kacHalfScale_def]; exact Nat.lt_floor_add_one _
  have hsmall_sub := (abs_le.mp (abs_hittingTimeGtReal_sub_exp_le_psi_small_const hstat hψ hn w hA0
    (Nat.cast_nonneg _) ((by exact_mod_cast Nat.sub_le fNat (2 * n) :
      ((fNat - 2 * n : ℕ) : ℝ) ≤ fNat).trans hf_le))).2
  have hψp : ψn * pSub ≤ ψn :=
    mul_le_of_le_one_right hψn0 ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hτ_le := shortestReturn_le_kacHalfScaleNat hA0 hmul
  have hcond := abs_cond_hittingTimeGtReal_sub_exp_le_psi_small hstat hψ hn w hA0 hτ_le hf_le
  rw [psiSmallRetConst_def] at hcond
  have hτ_err : (shortestReturn μ A : ℝ) * μ.real A ≤ 2 * psiError μ w :=
    mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_two_mul_psiError hstat hψ hn w hA0
  have herr_nn := psiError_nonneg μ w
  have hC1 : 0 ≤ 2 * (psiMixingConst μ + 1) * psiError μ w :=
    mul_nonneg (by linarith only [hM1]) herr_nn
  exact large_time_bundle_core (fun s ↦ μ.real (hittingTimeGtReal A s)) (fun s ↦ (μ[|A]).real
    (hittingTimeGtReal A s)) (Cs := 20 * psiMixingConst μ + 85 / 4)
    (K := 20 * psiMixingConst μ + 93 / 4) (Cb := 2 * (psiMixingConst μ + 1))
    (Cr := psiExpRateConst μ) (Ch := psiLargeHitConst μ) (Cret := psiLargeRetConst μ)
    (D := 2) (R := (ψn + 1) * pSub)
    hApos (potentialWell_nonneg μ A) (potentialWell_le_one μ A) h3000
    hf_le hf_gt ht_gt (Nat.cast_nonneg _) (mul_comm (μ.real A) _ ▸ hmul) ⟨herr_nn,
    by linarith only [hM1], by linarith only [hM1], by linarith only [hM1], zero_le_two, hτ_err,
    by rw [psiExpRateConst_def]; linarith only [hM1], by rw [psiLargeHitConst_def]; linarith,
    by rw [psiLargeRetConst_def]; linarith⟩
    (fun _ _ ↦ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    measureReal_nonneg ((half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat_sub hstat hAm hApos
      n).trans (le_mul_of_one_le_left measureReal_nonneg (by linarith only [hψn0])))
    (by linarith only [hsmall_sub, hψp, nat_mul_measureReal_add_psi_le_psiError hstat w,
      mvt_fNat_sub_2n h2nf, hψn0, show (ψn + 1) * pSub = ψn * pSub + pSub by ring])
    (fun _ hs0 hs_le ↦ abs_hittingTimeGtReal_sub_exp_le_psi_small_const hstat hψ hn w hA0
      hs0 hs_le)
    ((cond_fNat_sub_exp_le hτ_le hcond).trans (by nlinarith only [hτ_err, hM1, herr_nn]))
    (fun k hk1 r hr0 ↦ by
      have h := abs_measureReal_hittingTimeGtReal_add_sub_mul_le_psi hstat hψ hn w h2nf hk1 hr0
      dsimp only at h
      exact (h.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ((mul_pow (ψn + 1) pSub
        k).symm ▸ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hψn0])
        (Nat.sub_le k 1)) (pow_nonneg measureReal_nonneg _)) hC1).trans_eq (by ring)))
    (fun k hk1 ↦ by
      have h := abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_psi hstat hψ hn w h2nf hk1
      dsimp only at h
      have hpow : (ψn + 1) ^ (k - 2) * pSub ^ (k - 1) ≤ ((ψn + 1) * pSub) ^ (k - 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hψn0])
          (by omega)) (pow_nonneg measureReal_nonneg _)
      rw [mul_assoc (2 * (psiMixingConst μ + 1) * psiError μ w * ((k - 1 : ℕ) : ℝ))] at h
      exact (h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC1
        (Nat.cast_nonneg _)))).trans_eq (by ring))
    (fun k hk1 r hr0 ↦ (abs_cond_hittingTimeGtReal_add_sub_mul_le_psi hstat hψ hn w hA0 h2nf hk1
      hr0).trans_eq (by ring))
    (fun k hk1 ↦ (abs_cond_hittingTimeGtReal_mul_sub_pow_le_psi hstat hψ hn w hA0 h2nf
      hk1).trans_eq (by ring))
private lemma phi_cond_fNat_le (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ}
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0) {err : ℝ} (herr0 : 0 ≤ err)
    (hA_half : μ.real (wordCylinder w) ≤ 1 / 2 * err)
    (hτ_err : (shortestReturn μ (wordCylinder w) : ℝ) * μ.real (wordCylinder w) ≤ err)
    (hτ_le : (shortestReturn μ (wordCylinder w) : ℝ) ≤ (kacHalfScaleNat μ (wordCylinder w) : ℝ))
    (hPR : ∀ s, (shortestReturn μ (wordCylinder w) : ℝ) ≤ s → let A := wordCylinder w
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)| ≤
        4 * err) :
    |(μ[|wordCylinder w]).real (hittingTimeGtReal (wordCylinder w) (kacHalfScaleNat μ
      (wordCylinder w) : ℝ)) - potentialWell μ (wordCylinder w) * Real.exp (-potentialWell μ
      (wordCylinder w) * μ.real (wordCylinder w) * (kacHalfScaleNat μ (wordCylinder w) : ℝ))| ≤
      (51 / 4 : ℝ) * err := by
  set A := wordCylinder w; have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hf_le : (kacHalfScaleNat μ A : ℝ) ≤ (2 * μ.real A)⁻¹ := kacHalfScaleNat_le_inv_two_mul
  have hcond := abs_cond_hittingTimeGtReal_sub_exp_le_of_bound hstat (measurableSet_wordCylinder w)
    hA0 le_rfl herr0 (hA_half.trans (by linarith only [herr0])) hPR hτ_le hf_le
  have hf_mul_le : (kacHalfScaleNat μ A : ℝ) * μ.real A ≤ 1 / 2 := by
    dsimp only [A] at hf_le ⊢
    rw [inv_eq_one_div, le_div_iff₀ (mul_pos two_pos hApos)] at hf_le; linarith only [hf_le]
  have hmul17 : (2 * (4 : ℝ) + 1 / 2) * (kacHalfScaleNat μ A : ℝ) * μ.real A * err ≤
      (17 / 4 : ℝ) * err := by nlinarith only [hf_mul_le, herr0]
  exact (cond_fNat_sub_exp_le (A := A) (B := (39 / 4 : ℝ) * err) hτ_le
    (hcond.trans (by linarith only [hmul17, hA_half, hτ_err]))).trans
    (by linarith only [hτ_err, herr0])
private lemma phi_le_large_bundle (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : largeTimeProp μ (wordCylinder w)
      phiLargeHitConst phiLargeRetConst phiExpRateConst (phiError μ w) t := by
  set A := wordCylinder w; have hAm := measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hAlt : μ.real A < 1 :=
    (measureReal_lt_half_of_mul_shortestReturn_lt_half hstat hAm hA0 hmul).trans (by norm_num)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt
  have hf_le : (kacHalfScaleNat μ A : ℝ) ≤ (2 * μ.real A)⁻¹ := kacHalfScaleNat_le_inv_two_mul
  have hf_gt : (2 * μ.real A)⁻¹ < (kacHalfScaleNat μ A : ℝ) + 1 := by
    rw [kacHalfScaleNat_def, kacHalfScale_def]; exact Nat.lt_floor_add_one _
  have hτ_le := shortestReturn_le_kacHalfScaleNat hA0 hmul
  have hsmall := fun s hs0 hs ↦ abs_hittingTimeGtReal_sub_exp_le_phi_small_const_of_le hstat hphi
    hn1 w hA0 hAlt hnA (t := s) hs0 hs
  have hsmall_sub := (abs_le.mp (hsmall _ (Nat.cast_nonneg _)
    ((by exact_mod_cast Nat.sub_le (kacHalfScaleNat μ A) (2 * n) :
      ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ) ≤ kacHalfScaleNat μ A).trans hf_le))).2
  have hτ_err : (shortestReturn μ A : ℝ) * μ.real A ≤ phiError μ w :=
    mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_phiError hstat w hne
  exact large_time_bundle_core (fun s ↦ μ.real (hittingTimeGtReal A s)) (fun s ↦ (μ[|A]).real
    (hittingTimeGtReal A s)) (Cs := 51 / 4) (K := 63 / 4) (Cb := 4)
    (Cr := phiExpRateConst) (Ch := phiLargeHitConst) (Cret := phiLargeRetConst)
    (D := 1) (R := μ.real (hittingTimeGtReal A ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ)) +
      phiMixingCoeff (coordProcess α) μ n)
    hApos (potentialWell_nonneg μ A) (potentialWell_le_one μ A) h3000
    hf_le hf_gt ht_gt (Nat.cast_nonneg _) (mul_comm (μ.real A) _ ▸ hmul) ⟨phiError_nonneg μ w,
    by norm_num, by norm_num, by norm_num, zero_le_one, by linarith only [hτ_err],
    by rw [phiExpRateConst_def]; norm_num, by rw [phiLargeHitConst_def]; norm_num,
    by rw [phiLargeRetConst_def]; norm_num⟩
    (fun _ _ ↦ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    measureReal_nonneg (by linarith only
      [half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat_sub hstat hAm hApos n,
      phiMixingCoeff_nonneg (coordProcess α) μ n])
    (by linarith only [hsmall_sub, mvt_fNat_sub_2n h2nf,
      nat_mul_measureReal_le_phiError hstat w hne,
      phiMixingCoeff_le_phiError_of_le w hne (Nat.sub_le_of_le_add hnA)]) hsmall
    (phi_cond_fNat_le hstat w hA0 (phiError_nonneg μ w)
      (measureReal_le_half_phiError hstat hn1 w hA0 hne) hτ_err hτ_le (fun _ hs ↦
        abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le
          hstat hphi hn1 w hA0 hnA hs))
    (fun _ hk1 _ hr0 ↦ (abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi hstat hn1 w hne hnA
      h2nf hk1 hr0).trans_eq (by ring))
    (fun _ hk1 ↦ abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi hstat hn1 w hne hnA h2nf hk1)
    (fun _ hk1 _ hr0 ↦ (abs_cond_hittingTimeGtReal_add_sub_mul_le_phi hstat hn1 w hA0 hne hnA h2nf
      hk1 hr0).trans_eq (by ring))
    (fun _ hk1 ↦ abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi hstat hn1 w hA0 hne hnA h2nf hk1)
private lemma phi_repaired_large_bundle (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : largeTimeProp μ (wordCylinder w)
      phiLargeHitConst phiLargeRetConst phiExpRateConst (repairedPhiError μ w) t := by
  set A := wordCylinder w; have hAm := measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hAlt : μ.real A < 1 :=
    (measureReal_lt_half_of_mul_shortestReturn_lt_half hstat hAm hA0 hmul).trans (by norm_num)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt
  have hφ0 := phiMixingCoeff_nonneg (coordProcess α) μ n
  have hf_le : (kacHalfScaleNat μ A : ℝ) ≤ (2 * μ.real A)⁻¹ := kacHalfScaleNat_le_inv_two_mul
  have hf_gt : (2 * μ.real A)⁻¹ < (kacHalfScaleNat μ A : ℝ) + 1 := by
    rw [kacHalfScaleNat_def, kacHalfScale_def]; exact Nat.lt_floor_add_one _
  have hτ_le := shortestReturn_le_kacHalfScaleNat hA0 hmul
  have h4rep : 4 * phiError μ w + 2 * phiMixingCoeff (coordProcess α) μ n ≤
      4 * repairedPhiError μ w := by
    rw [repairedPhiError_def]; nlinarith [hφ0, measureReal_nonneg (μ := μ) (s := A)]
  have h2nφ : 2 * (n : ℝ) * μ.real A + phiMixingCoeff (coordProcess α) μ n ≤
      3 * repairedPhiError μ w := by
    have := nat_mul_measureReal_le_phiError hstat w hne; rw [repairedPhiError_def]
    nlinarith [phiError_nonneg μ w, hφ0, measureReal_nonneg (μ := μ) (s := A)]
  have hsmall := fun s hs0 hs ↦ abs_hittingTimeGtReal_sub_exp_le_phi_small_const_repaired hstat
    hphi hn1 w hA0 hAlt (t := s) hs0 hs
  have hsmall_sub := (abs_le.mp (hsmall _ (Nat.cast_nonneg _)
    ((by exact_mod_cast Nat.sub_le (kacHalfScaleNat μ A) (2 * n) :
      ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ) ≤ kacHalfScaleNat μ A).trans hf_le))).2
  have hτ_err : (shortestReturn μ A : ℝ) * μ.real A ≤ repairedPhiError μ w :=
    mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_repairedPhiError hstat w hne
  exact large_time_bundle_core (fun s ↦ μ.real (hittingTimeGtReal A s)) (fun s ↦ (μ[|A]).real
    (hittingTimeGtReal A s)) (Cs := 51 / 4) (K := 63 / 4) (Cb := 4)
    (Cr := phiExpRateConst) (Ch := phiLargeHitConst) (Cret := phiLargeRetConst)
    (D := 1) (R := μ.real (hittingTimeGtReal A ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ)) +
      phiMixingCoeff (coordProcess α) μ n)
    hApos (potentialWell_nonneg μ A) (potentialWell_le_one μ A) h3000
    hf_le hf_gt ht_gt (Nat.cast_nonneg _) (mul_comm (μ.real A) _ ▸ hmul) ⟨repairedPhiError_nonneg
    μ w, by norm_num, by norm_num, by norm_num, zero_le_one, by linarith only [hτ_err],
    by rw [phiExpRateConst_def]; norm_num, by rw [phiLargeHitConst_def]; norm_num,
    by rw [phiLargeRetConst_def]; norm_num⟩
    (fun _ _ ↦ ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    measureReal_nonneg (by linarith only
      [half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat_sub hstat hAm hApos n, hφ0])
    (by linarith only [hsmall_sub, mvt_fNat_sub_2n h2nf, h2nφ]) hsmall
    (phi_cond_fNat_le hstat w hA0 (repairedPhiError_nonneg μ w)
      (measureReal_le_half_repairedPhiError hstat hn1 w hA0 hne) hτ_err hτ_le (fun _ hs ↦
        (abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_repaired hstat hphi hn1 w hA0
          hs).trans (by
            rw [repairedPhiError_def]; nlinarith [hφ0, measureReal_nonneg (μ := μ) (s := A)])))
    (fun _ hk1 _ hr0 ↦ (abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi_repaired hstat hn1 w
      hne h2nf hk1 hr0).trans ((mul_le_mul_of_nonneg_left h4rep (pow_nonneg
        (add_nonneg measureReal_nonneg hφ0) _)).trans_eq (mul_comm _ _)))
    (fun _ hk1 ↦ (abs_measureReal_hittingTimeGtReal_mul_sub_pow_le_phi_repaired hstat hn1 w hne
      h2nf hk1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4rep
        (Nat.cast_nonneg _)) (pow_nonneg (add_nonneg measureReal_nonneg hφ0) _)))
    (fun _ hk1 _ hr0 ↦ (abs_cond_hittingTimeGtReal_add_sub_mul_le_phi_repaired hstat hn1 w hA0 hne
      h2nf hk1 hr0).trans ((mul_le_mul_of_nonneg_left h4rep (pow_nonneg
        (add_nonneg measureReal_nonneg hφ0) _)).trans_eq (mul_comm _ _)))
    (fun _ hk1 ↦ (abs_cond_hittingTimeGtReal_mul_sub_pow_le_phi_repaired hstat hn1 w hA0 hne h2nf
      hk1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4rep
        (Nat.cast_nonneg _)) (pow_nonneg (add_nonneg measureReal_nonneg hφ0) _)))
/-- Large-$t$ hitting-time exponential approximation under $\psi$-mixing. -/
theorem abs_measureReal_hittingTimeGtReal_sub_exp_large_le_psi
    (hstat : IsStationaryProcess (coordProcess α) μ) (hψ : IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      psiLargeHitConst μ * μ.real A * t * psiError μ w * Real.exp (-μ.real A * t *
        (potentialWell μ A - psiExpRateConst μ * psiError μ w)) :=
  (psi_large_bundle hstat hψ hn w hA0 hmul h3000 h2nf ht_gt).1
/-- Large-$t$ return-time exponential approximation under $\psi$-mixing. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_large_le_psi
    (hstat : IsStationaryProcess (coordProcess α) μ) (hψ : IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ psiLargeRetConst μ * μ.real A * t *
      psiError μ w * Real.exp (-μ.real A * t * (potentialWell μ A - psiExpRateConst μ *
        psiError μ w)) :=
  (psi_large_bundle hstat hψ hn w hA0 hmul h3000 h2nf ht_gt).2
/-- Large-$t$ hitting-time exponential approximation under $\phi$-mixing when `n_A ≤ n + 1`. -/
theorem abs_measureReal_hittingTimeGtReal_sub_exp_large_le_phi_of_le
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      phiLargeHitConst * μ.real A * t * phiError μ w * Real.exp (-μ.real A * t *
        (potentialWell μ A - phiExpRateConst * phiError μ w)) :=
  (phi_le_large_bundle hstat hphi hn1 w hA0 hmul hnA h3000 h2nf ht_gt).1
/-- Large-$t$ return-time exponential approximation under $\phi$-mixing when `n_A ≤ n + 1`. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_large_le_phi_of_le
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ phiLargeRetConst * μ.real A * t *
      phiError μ w * Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst *
        phiError μ w)) :=
  (phi_le_large_bundle hstat hphi hn1 w hA0 hmul hnA h3000 h2nf ht_gt).2
/-- Repaired large-$t$ hitting-time exponential approximation under general $\phi$-mixing. -/
theorem abs_measureReal_hittingTimeGtReal_sub_exp_large_le_phi_repaired
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      phiLargeHitConst * μ.real A * t * repairedPhiError μ w * Real.exp (-μ.real A * t *
        (potentialWell μ A - phiExpRateConst * repairedPhiError μ w)) :=
  (phi_repaired_large_bundle hstat hphi hn1 w hA0 hmul h3000 h2nf ht_gt).1
/-- Repaired large-$t$ return-time exponential approximation under general $\phi$-mixing. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_large_le_phi_repaired
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hmul : μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2)
    (h3000 : 3000 ≤ kacHalfScaleNat μ (wordCylinder w))
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (wordCylinder w)) {t : ℝ}
    (ht_gt : (2 * μ.real (wordCylinder w))⁻¹ < t) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ phiLargeRetConst * μ.real A * t *
      repairedPhiError μ w * Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst *
        repairedPhiError μ w)) :=
  (phi_repaired_large_bundle hstat hphi hn1 w hA0 hmul h3000 h2nf ht_gt).2
end ExplicitLargeTimeBounds

/-! ### Single-atom elimination, scale thresholds, and degenerate $\psi$-mixing -/
section ThresholdAndAtoms
variable {α : Type*} [MeasurableSpace α] [ms : MeasurableSingletonClass α]
  {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
include ms
private abbrev theorem1Pred (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α)
    (C₁ C₂ C₃ C₄ C₅ err : ℝ) : Prop := let A := wordCylinder w
  ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
      (-potentialWell μ A * μ.real A * t)| ≤ C₁ * ((shortestReturn μ A : ℝ) * μ.real A +
      t * μ.real A * err)) ∧ (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) -
      Real.exp (-potentialWell μ A * μ.real A * t)| ≤ C₂ * μ.real A * t * err *
      Real.exp (-μ.real A * t * (potentialWell μ A - C₃ * err)))) ∧
  ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
      (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
      (t - (shortestReturn μ A : ℝ)))| ≤ C₄ * err) ∧ (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t →
      (2 * μ.real A)⁻¹ < t → |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A *
      Real.exp (-potentialWell μ A * μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤
      C₅ * μ.real A * t * err * Real.exp (-μ.real A * t * (potentialWell μ A - C₃ * err))))
private lemma measure_coord_eq_compl_eq_zero (hstat : IsStationaryProcess (coordProcess α) μ)
    {a₀ : α} (ha₀ : μ {y | y 0 = a₀} = 1) (k : ℕ) : μ {y : ℕ → α | y k = a₀}ᶜ = 0 := by
  have hm0 : MeasurableSet {y : ℕ → α | y 0 = a₀} :=
    (measurableSet_singleton a₀).preimage (measurable_pi_apply 0)
  rw [show {y : ℕ → α | y k = a₀} = (TauCeti.Probability.shift α)^[k] ⁻¹' {y | y 0 = a₀} by
    ext y; simp [TauCeti.Probability.shift_iterate_apply], ← Set.preimage_compl,
    (measurePreserving_shift_iterate_of_isStationaryProcess hstat k).measure_preimage
      hm0.compl.nullMeasurableSet, measure_compl hm0 (measure_ne_top μ _), measure_univ, ha₀,
    tsub_self]
private lemma measure_wordCylinder_const_of_atom_eq_one
    (hstat : IsStationaryProcess (coordProcess α) μ) {a₀ : α}
    (ha₀ : μ {y | y 0 = a₀} = 1) (m : ℕ) : μ (wordCylinder (fun _ : Fin m ↦ a₀)) = 1 := by
  have hnull := measure_mono_null (show (wordCylinder (fun _ : Fin m ↦ a₀))ᶜ ⊆
      ⋃ i : Fin m, {y : ℕ → α | y i.val = a₀}ᶜ from fun y hy ↦ by
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot
    exact hy (mem_wordCylinder_iff.mpr hnot))
    (measure_iUnion_null fun i ↦ measure_coord_eq_compl_eq_zero hstat ha₀ i.val)
  have hsum := measure_add_measure_compl (measurableSet_wordCylinder (fun _ : Fin m ↦ a₀)) (μ := μ)
  rwa [hnull, add_zero, measure_univ] at hsum
/-- Uniform `μ.real A * shortestReturn μ A < 1 / 2` eventually implies no single-letter atoms. -/
theorem hatom_of_exists_mul_shortestReturn_lt_half (hstat : IsStationaryProcess (coordProcess α) μ)
    (hunif : ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2) :
    ∀ a : α, μ {y | y 0 = a} < 1 := by
  by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀_ge⟩ := hnot
  have ha₀ : μ {y | y 0 = a₀} = 1 := le_antisymm prob_le_one ha₀_ge
  obtain ⟨N, hN⟩ := hunif; set w₀ : Fin (max N 1) → α := fun _ ↦ a₀
  have hA1 := measure_wordCylinder_const_of_atom_eq_one hstat ha₀ (max N 1)
  have hlt := hN (max N 1) (le_max_left N 1) w₀ (by rw [hA1]; exact one_ne_zero)
  have hAr : μ.real (wordCylinder w₀) = 1 := by rw [measureReal_def, hA1, ENNReal.toReal_one]
  have hτ1 : (1 : ℝ) ≤ shortestReturn μ (wordCylinder w₀) := mod_cast shortestReturn_pos
    (measurePreserving_shift_of_isStationaryProcess hstat) (measurableSet_wordCylinder w₀)
    (by rw [hA1]; exact one_ne_zero)
  rw [hAr, one_mul] at hlt; linarith only [hlt, hτ1]
/-- Uniform convergence `μ.real A * shortestReturn μ A → 0` implies no single-letter atoms. -/
theorem hatom_of_tendsto_mul_shortestReturn (hstat : IsStationaryProcess (coordProcess α) μ)
    (htend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε) :
    ∀ a : α, μ {y | y 0 = a} < 1 :=
  hatom_of_exists_mul_shortestReturn_lt_half hstat (htend (1 / 2) (by norm_num))
omit ms [IsProbabilityMeasure μ] in
private lemma largeTime_scales_of_mul_lt {A : Set (ℕ → α)} (hApos : 0 < μ.real A)
    {n : ℕ} (hn1 : 1 ≤ n) (hle : (n : ℝ) * μ.real A < 1 / 6002) :
    2 * n ≤ kacHalfScaleNat μ A ∧ 3000 ≤ kacHalfScaleNat μ A := by
  have h6000 : 6000 * μ.real A ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right ((Nat.one_le_cast (α := ℝ)).mpr hn1) hApos.le]
  refine ⟨two_mul_le_kacHalfScaleNat_of_le hApos (by linarith only [hle]), ?_⟩
  rw [kacHalfScaleNat_def]; exact Nat.le_floor (show ((3000 : ℕ) : ℝ) ≤ kacHalfScale μ A by
    rw [kacHalfScale_def, inv_eq_one_div, le_div_iff₀ (mul_pos two_pos hApos)]; norm_num; linarith)
private lemma psiMixing_singleAtom_theorem1 (hstat : IsStationaryProcess (coordProcess α) μ)
    (hnot : ¬ ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      theorem1Pred μ w (psiSmallHitConst μ) (psiLargeHitConst μ) (psiExpRateConst μ)
        (psiSmallRetConst μ) (psiLargeRetConst μ) (psiError μ w) := by
  push Not at hnot; obtain ⟨a₀, ha₀_ge⟩ := hnot
  have ha₀ : μ {y | y 0 = a₀} = 1 := le_antisymm prob_le_one ha₀_ge
  refine ⟨1, le_rfl, fun n hn1 w hA0 ↦ ?_⟩; set A := wordCylinder w
  have hAm := measurableSet_wordCylinder w; have hA1 : μ A = 1 := by
    have hw : w = fun _ ↦ a₀ := funext fun i ↦ by_contradiction fun hne ↦ hA0 (measure_mono_null
      (show A ⊆ {y : ℕ → α | y i.val = a₀}ᶜ from fun y hy (heq : y i.val = a₀) ↦
        hne ((mem_wordCylinder_iff.mp hy i).symm.trans heq))
      (measure_coord_eq_compl_eq_zero hstat ha₀ i.val))
    dsimp [A]; rw [hw]; exact measure_wordCylinder_const_of_atom_eq_one hstat ha₀ n
  have hAr : μ.real A = 1 := by simp [measureReal_def, hA1]
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  set sh1 := (TauCeti.Probability.shift α)^[1] ⁻¹' A
  have hnull_sh : μ sh1ᶜ = 0 := by
    rw [measure_compl (hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1))
      (measure_ne_top μ _), (hmp.iterate 1).measure_preimage hAm.nullMeasurableSet,
      measure_univ, hA1, tsub_self]
  have hinter1 : μ (A ∩ sh1) = 1 := by
    have hnull : μ (A ∩ sh1)ᶜ = 0 := le_antisymm (by
      rw [show (A ∩ sh1)ᶜ = Aᶜ ∪ sh1ᶜ from Set.compl_inter A sh1]
      refine (measure_union_le _ _).trans ?_
      rw [measure_compl hAm (measure_ne_top μ _), measure_univ, hA1, hnull_sh]; norm_num) bot_le
    have hsum := measure_add_measure_compl
      (hAm.inter (hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1))) (μ := μ)
    rwa [hnull, add_zero, measure_univ] at hsum
  have hτ1 : shortestReturn μ A = 1 := le_antisymm
    (by
      rw [shortestReturn_def]
      exact Nat.sInf_le ⟨le_rfl, by
        rw [measureReal_def, cond_apply hAm μ, hA1, hinter1]; norm_num⟩)
    (shortestReturn_pos hmp hAm hA0)
  have hρ0 : potentialWell μ A = 0 := by
    have h := one_sub_potentialWell_eq hmp hAm hA0
    rw [hτ1, measureReal_def, measureReal_def, hinter1, hA1, ENNReal.toReal_one, div_one] at h
    linarith only [h]
  have herr_ge1 : 1 ≤ psiError μ w := hAr ▸ measureReal_le_psiError hstat hn1 w
  have hgt_lt1 : ∀ {t : ℝ}, 0 ≤ t → t < 1 → μ.real (hittingTimeGtReal A t) = 1 := fun {t} _ ht1 ↦ by
    rw [hittingTimeGtReal_eq, Nat.floor_eq_zero.mpr ht1, Nat.cast_zero, show {y : ℕ → α |
      (0 : ℕ∞) < hittingTime A y} = Set.univ from by ext y; simp [lt_of_lt_of_le (by decide :
        (0 : ℕ∞) < 1) (hittingTime_pos A y)], probReal_univ]
  have hgt_ge1 : ∀ {t : ℝ}, 1 ≤ t → μ.real (hittingTimeGtReal A t) = 0 := fun {t} ht1 ↦ by
    rw [measureReal_def, measure_mono_null (show hittingTimeGtReal A t ⊆ sh1ᶜ from fun y hy hy1 ↦
      (hittingTime_gt_iff.mp (by simpa [hittingTimeGtReal_eq] using hy)) 1 le_rfl
        (Nat.le_floor (by norm_num; exact ht1)) hy1) hnull_sh, ENNReal.toReal_zero]
  have hM1 := one_le_psiMixingConst μ; have herr_nn := psiError_nonneg μ w
  have hC₁ : 0 ≤ psiSmallHitConst μ := by rw [psiSmallHitConst_def]; linarith
  have hC₂ : 400 ≤ psiLargeHitConst μ := by rw [psiLargeHitConst_def]; linarith
  have hC₃ : 0 ≤ psiExpRateConst μ := by rw [psiExpRateConst_def]; linarith
  have hC₅ : 0 ≤ psiLargeRetConst μ := by rw [psiLargeRetConst_def]; linarith
  refine ⟨⟨fun t ht0 htle ↦ ?_, fun t htgt ↦ ?_⟩, ⟨fun t htge htle ↦ ?_, fun t htge _ ↦ ?_⟩⟩
  · rw [hAr] at htle; rw [hgt_lt1 ht0 (by linarith only [htle]), hρ0, hAr]
    simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, abs_zero]; exact mul_nonneg hC₁
      (by positivity)
  · rw [hAr] at htgt; rcases lt_or_ge t 1 with ht1 | ht1
    · rw [hgt_lt1 (by linarith only [htgt]) ht1, hρ0, hAr]
      simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, abs_zero]; positivity
    · rw [hgt_ge1 ht1, hρ0, hAr]; simp only [neg_zero, zero_mul, Real.exp_zero, zero_sub,
        abs_neg, abs_one, mul_one]
      have hte : 1 ≤ psiLargeHitConst μ * t * psiError μ w := by
        simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le (by linarith only [hC₂])
          (one_le_mul_of_one_le_of_one_le ht1 herr_ge1)
      exact hte.trans (le_mul_of_one_le_right (by linarith only [hte]) (Real.one_le_exp (by
        nlinarith only [mul_nonneg (by linarith only [ht1] : 0 ≤ t) (mul_nonneg hC₃ herr_nn)])))
  · rw [hτ1, Nat.cast_one] at htge; rw [hAr] at htle; norm_num at htle; linarith only [htge, htle]
  · rw [hτ1, Nat.cast_one] at htge
    have h0 : μ (hittingTimeGtReal A t) = 0 := by
      have := hgt_ge1 htge
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at this
    rw [measureReal_def, cond_apply hAm μ, hA1, inv_one, one_mul,
      measure_mono_null Set.inter_subset_right h0, ENNReal.toReal_zero, hρ0]
    simp only [zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₅ measureReal_nonneg)
      (by linarith only [htge])) herr_nn) (Real.exp_pos _).le
end ThresholdAndAtoms

/-! ### Unified `Theorem \ref{theo:correct}` statements -/
section UnifiedTheorem1
variable {α : Type*} [MeasurableSpace α] [ms : MeasurableSingletonClass α]
  {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
include ms
/-- **Unified `Theorem \ref{theo:correct}` under $\psi$-mixing** (exact Remark 4 constants,
without any extra `hatom` hypothesis). -/
theorem theorem_1_psi (hstat : IsStationaryProcess (coordProcess α) μ)
    (hψ : IsProcessPsiMixing (coordProcess α) μ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      let A := wordCylinder w
      ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ psiSmallHitConst μ * ((shortestReturn μ A : ℝ) *
            μ.real A + t * μ.real A * psiError μ w)) ∧
       (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ psiLargeHitConst μ * μ.real A * t * psiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - psiExpRateConst μ * psiError μ w)))) ∧
      ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ psiSmallRetConst μ * psiError μ w) ∧
       (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ psiLargeRetConst μ * μ.real A * t * psiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - psiExpRateConst μ *
              psiError μ w)))) := by
  by_cases hatom : ∀ a : α, μ {y | y 0 = a} < 1
  · obtain ⟨N₁, hN₁⟩ := tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing hstat hψ hatom
      (1 / 2) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := tendsto_uniform_psiError hstat hψ hatom (1 / 6002) (by norm_num)
    refine ⟨max (max N₁ N₂) (max (psiThreshold μ) 1),
      (le_max_right _ 1).trans (le_max_right _ _), fun n hn w hA0 ↦ ?_⟩; intro A
    have hmul := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) w hA0
    have hn_ψ : psiThreshold μ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hψ_nn : 0 ≤ (psiMixingCoeff (coordProcess α) μ n).toReal := ENNReal.toReal_nonneg
    obtain ⟨h2nf, h3000⟩ := largeTime_scales_of_mul_lt (ENNReal.toReal_pos hA0 (measure_ne_top μ A))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) (lt_of_le_of_lt
        (by linarith only [nat_mul_measureReal_add_psi_le_psiError hstat w, hψ_nn])
        (hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) w hA0))
    exact ⟨⟨fun _ ht0 htle ↦ abs_hittingTimeGtReal_sub_exp_le_psi_small hstat hψ hn_ψ w hA0
        ht0 htle,
      fun _ htgt ↦ abs_measureReal_hittingTimeGtReal_sub_exp_large_le_psi hstat hψ hn_ψ w hA0
        hmul h3000 h2nf htgt⟩,
      ⟨fun _ htge htle ↦ abs_cond_hittingTimeGtReal_sub_exp_le_psi_small hstat hψ hn_ψ w hA0
        htge htle,
      fun _ _ htgt ↦ abs_cond_hittingTimeGtReal_sub_exp_large_le_psi hstat hψ hn_ψ w hA0 hmul
        h3000 h2nf htgt⟩⟩
  · exact psiMixing_singleAtom_theorem1 hstat hatom
private lemma theorem_1_phi_core (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (htend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε)
    (err : ∀ {n : ℕ}, (Fin n → α) → ℝ) (N_extra : ℕ)
    (h_small : ∀ {n : ℕ}, 1 ≤ n → N_extra ≤ n → ∀ w : Fin n → α, μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) < 1 → let A := wordCylinder w
      (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst * ((shortestReturn μ A : ℝ) *
            μ.real A + t * μ.real A * err w)) ∧
      (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * err w))
    (h_large : ∀ {n : ℕ}, 1 ≤ n → N_extra ≤ n → ∀ w : Fin n → α, μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 →
      3000 ≤ kacHalfScaleNat μ (wordCylinder w) → 2 * n ≤ kacHalfScaleNat μ (wordCylinder w) →
      ∀ t : ℝ, (2 * μ.real (wordCylinder w))⁻¹ < t → largeTimeProp μ (wordCylinder w)
        phiLargeHitConst phiLargeRetConst phiExpRateConst (err w) t) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 → theorem1Pred μ w
      phiSmallHitConst phiLargeHitConst phiExpRateConst phiSmallRetConst phiLargeRetConst
      (err w) := by
  obtain ⟨N₁, hN₁⟩ := htend (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := tendsto_uniform_phiError hstat hphi hatom htend (1 / 6002) (by norm_num)
  refine ⟨max (max N₁ N₂) (max N_extra 1), (le_max_right _ 1).trans (le_max_right _ _),
    fun n hn w hA0 ↦ ?_⟩
  have hmul := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) w hA0
  have hn_ex : N_extra ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hApos : 0 < μ.real (wordCylinder w) := ENNReal.toReal_pos hA0 (measure_ne_top μ _)
  have hAlt : μ.real (wordCylinder w) < 1 := (measureReal_lt_half_of_mul_shortestReturn_lt_half
    hstat (measurableSet_wordCylinder w) hA0 hmul).trans (by norm_num)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt
  obtain ⟨h2nf, h3000⟩ := largeTime_scales_of_mul_lt hApos hn1 ((nat_mul_measureReal_le_phiError
    hstat w hne).trans_lt (hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) w hA0))
  obtain ⟨hs1, hs2⟩ := h_small hn1 hn_ex w hA0 hAlt
  exact ⟨⟨hs1, fun _ htgt ↦ (h_large hn1 hn_ex w hA0 hmul h3000 h2nf _ htgt).1⟩,
    ⟨hs2, fun _ _ htgt ↦ (h_large hn1 hn_ex w hA0 hmul h3000 h2nf _ htgt).2⟩⟩
/-- **Unified `Theorem \ref{theo:correct}` under $\phi$-mixing when `n_A ≤ n + 1` eventually**. -/
theorem theorem_1_phi_of_secondOrderReturnTime_le
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (htend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε)
    {N₁ : ℕ} (hnA : ∀ n ≥ N₁, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      secondOrderReturnTime μ (wordCylinder w) ≤ n + 1) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      let A := wordCylinder w
      ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst * ((shortestReturn μ A : ℝ) *
            μ.real A + t * μ.real A * phiError μ w)) ∧
       (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiLargeHitConst * μ.real A * t * phiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst * phiError μ w)))) ∧
      ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * phiError μ w) ∧
       (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiLargeRetConst * μ.real A * t * phiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst * phiError μ w)))) :=
  theorem_1_phi_core hstat hphi (hatom_of_tendsto_mul_shortestReturn hstat htend) htend
    (fun w ↦ phiError μ w) N₁ (fun hn1 hN w hA0 hAlt ↦
      ⟨fun _ ht0 htle ↦ abs_hittingTimeGtReal_sub_exp_le_phi_small_of_le hstat hphi hn1 w hA0 hAlt
        (hnA _ hN w hA0) ht0 htle, fun _ htge htle ↦
        abs_cond_hittingTimeGtReal_sub_exp_le_phi_small_of_le hstat hphi hn1 w hA0 hAlt
          (hnA _ hN w hA0) htge htle⟩)
    (fun hn1 hN w hA0 hmul h3000 h2nf _ htgt ↦
      phi_le_large_bundle hstat hphi hn1 w hA0 hmul (hnA _ hN w hA0) h3000 h2nf htgt)
/-- **Unified `Theorem \ref{theo:correct}` under $\phi$-mixing with complete grammar**. -/
theorem theorem_1_phi_completeGrammar
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (wordCylinder u) ≠ 0) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α),
      let A := wordCylinder w
      ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst * ((shortestReturn μ A : ℝ) *
            μ.real A + t * μ.real A * phiError μ w)) ∧
       (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiLargeHitConst * μ.real A * t * phiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst * phiError μ w)))) ∧
      ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * phiError μ w) ∧
       (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiLargeRetConst * μ.real A * t * phiError μ w *
            Real.exp (-μ.real A * t * (potentialWell μ A - phiExpRateConst * phiError μ w)))) := by
  have htend := tendsto_uniform_mul_shortestReturn_of_completeGrammar hstat hphi hatom hcg
  obtain ⟨n₀, hn₀, hmain⟩ := theorem_1_phi_of_secondOrderReturnTime_le hstat hphi htend (N₁ := 1)
    fun n hn1 w _ ↦ secondOrderReturnTime_le_succ_of_completeGrammar hstat hcg hn1 w (by
      have ha : μ.real {y : ℕ → α | y 0 = w ⟨0, hn1⟩} < 1 := by
        simpa [measureReal_def] using ENNReal.toReal_strict_mono ENNReal.one_ne_top (hatom _)
      exact (measureReal_mono (s₂ := {y | y 0 = w ⟨0, hn1⟩})
        (fun _ hy ↦ mem_wordCylinder_iff.mp hy ⟨0, hn1⟩) (measure_ne_top μ _)).trans_lt ha)
  exact ⟨n₀, hn₀, fun n hn w ↦ hmain n hn w (hcg n w)⟩
/-- **Unified repaired `Theorem \ref{theo:correct}` under general $\phi$-mixing**
(verbatim paper hypotheses without extra `hatom`, using `repairedPhiError`). -/
theorem theorem_1_phi_repaired
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (htend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      let A := wordCylinder w
      ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst * ((shortestReturn μ A : ℝ) *
            μ.real A + t * μ.real A * repairedPhiError μ w)) ∧
       (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
          (-potentialWell μ A * μ.real A * t)| ≤ phiLargeHitConst * μ.real A * t *
            repairedPhiError μ w * Real.exp (-μ.real A * t * (potentialWell μ A -
              phiExpRateConst * repairedPhiError μ w)))) ∧
      ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * repairedPhiError μ w) ∧
       (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
          (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
            (t - (shortestReturn μ A : ℝ)))| ≤ phiLargeRetConst * μ.real A * t *
            repairedPhiError μ w * Real.exp (-μ.real A * t * (potentialWell μ A -
              phiExpRateConst * repairedPhiError μ w)))) :=
  theorem_1_phi_core hstat hphi (hatom_of_tendsto_mul_shortestReturn hstat htend) htend
    (fun w ↦ repairedPhiError μ w) 1 (fun hn1 _ w hA0 hAlt ↦
      ⟨fun _ ht0 htle ↦ abs_hittingTimeGtReal_sub_exp_le_phi_small_repaired hstat hphi hn1 w hA0
        hAlt ht0 htle, fun _ htge htle ↦
        abs_cond_hittingTimeGtReal_sub_exp_le_phi_small_repaired hstat hphi hn1 w hA0 hAlt htge
          htle⟩)
    (fun hn1 _ w hA0 hmul h3000 h2nf _ htgt ↦
      phi_repaired_large_bundle hstat hphi hn1 w hA0 hmul h3000 h2nf htgt)
/-- Existential `Theorem \ref{theo:correct}` wrapper under $\psi$-mixing. -/
theorem theo_correct_psi (hstat : IsStationaryProcess (coordProcess α) μ)
    (hψ : IsProcessPsiMixing (coordProcess α) μ) :
    ∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
        let A := wordCylinder w
        ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₁ * ((shortestReturn μ A : ℝ) * μ.real A +
              t * μ.real A * psiError μ w)) ∧
         (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₂ * μ.real A * t * psiError μ w * Real.exp
              (-μ.real A * t * (potentialWell μ A - C₃ * psiError μ w)))) ∧
        ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₄ * psiError μ w) ∧
         (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₅ * μ.real A * t * psiError μ w * Real.exp
              (-μ.real A * t * (potentialWell μ A - C₃ * psiError μ w)))) := by
  have hM := one_le_psiMixingConst μ
  exact ⟨psiSmallHitConst μ, psiLargeHitConst μ, psiExpRateConst μ, psiSmallRetConst μ,
    psiLargeRetConst μ, by rw [psiSmallHitConst_def]; linarith,
    by rw [psiLargeHitConst_def]; linarith, by rw [psiExpRateConst_def]; linarith,
    by rw [psiSmallRetConst_def]; linarith, by rw [psiLargeRetConst_def]; linarith,
    theorem_1_psi hstat hψ⟩
/-- Existential `Theorem \ref{theo:correct}` wrapper under repaired general $\phi$-mixing. -/
theorem theo_correct_phi_repaired (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (htend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε) :
    ∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
        let A := wordCylinder w
        ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₁ * ((shortestReturn μ A : ℝ) * μ.real A +
              t * μ.real A * repairedPhiError μ w)) ∧
         (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₂ * μ.real A * t * repairedPhiError μ w *
              Real.exp (-μ.real A * t * (potentialWell μ A - C₃ * repairedPhiError μ w)))) ∧
        ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₄ * repairedPhiError μ w) ∧
         (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₅ * μ.real A * t * repairedPhiError μ w *
              Real.exp (-μ.real A * t * (potentialWell μ A - C₃ * repairedPhiError μ w)))) :=
  ⟨phiSmallHitConst, phiLargeHitConst, phiExpRateConst, phiSmallRetConst, phiLargeRetConst,
    by rw [phiSmallHitConst_def]; norm_num, by rw [phiLargeHitConst_def]; norm_num,
    by rw [phiExpRateConst_def]; norm_num, by rw [phiSmallRetConst_def]; norm_num,
    by rw [phiLargeRetConst_def]; norm_num, theorem_1_phi_repaired hstat hphi htend⟩
/-- Existential `Theorem \ref{theo:correct}` wrapper under complete-grammar $\phi$-mixing. -/
theorem theo_correct_phi_completeGrammar
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (wordCylinder u) ≠ 0) :
    ∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α),
        let A := wordCylinder w
        ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₁ * ((shortestReturn μ A : ℝ) * μ.real A +
              t * μ.real A * phiError μ w)) ∧
         (∀ t : ℝ, (2 * μ.real A)⁻¹ < t → |μ.real (hittingTimeGtReal A t) - Real.exp
            (-potentialWell μ A * μ.real A * t)| ≤ C₂ * μ.real A * t * phiError μ w * Real.exp
              (-μ.real A * t * (potentialWell μ A - C₃ * phiError μ w)))) ∧
        ((∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₄ * phiError μ w) ∧
         (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → (2 * μ.real A)⁻¹ < t → |(μ[|A]).real
            (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
              (t - (shortestReturn μ A : ℝ)))| ≤ C₅ * μ.real A * t * phiError μ w * Real.exp
              (-μ.real A * t * (potentialWell μ A - C₃ * phiError μ w)))) :=
  ⟨phiSmallHitConst, phiLargeHitConst, phiExpRateConst, phiSmallRetConst, phiLargeRetConst,
    by rw [phiSmallHitConst_def]; norm_num, by rw [phiLargeHitConst_def]; norm_num,
    by rw [phiExpRateConst_def]; norm_num, by rw [phiSmallRetConst_def]; norm_num,
    by rw [phiLargeRetConst_def]; norm_num, theorem_1_phi_completeGrammar hstat hphi hatom hcg⟩
end UnifiedTheorem1

/-! ### Joint non-vacuity witness on `fairCoinMeasure` -/
section NonVacuityWitness
/-- Joint non-vacuity witness instantiating `theorem_1_psi` and `theorem_1_phi_completeGrammar`
on `fairCoinMeasure`, with positive Remark 4 constants and `potentialWell = 1 / 2`. -/
theorem fairCoinMeasure_theorem1_witness :
    IsStationaryProcess (coordProcess Bool) fairCoinMeasure ∧
      IsProcessPsiMixing (coordProcess Bool) fairCoinMeasure ∧
      (∀ b : Bool, fairCoinMeasure {y : ℕ → Bool | y 0 = b} < 1) ∧
      (∀ (m : ℕ) (u : Fin m → Bool), fairCoinMeasure (wordCylinder u) ≠ 0) ∧
      (0 < psiSmallHitConst fairCoinMeasure ∧ 0 < psiLargeHitConst fairCoinMeasure ∧
        0 < psiExpRateConst fairCoinMeasure ∧ 0 < psiSmallRetConst fairCoinMeasure ∧
        0 < psiLargeRetConst fairCoinMeasure) ∧ (0 < phiSmallHitConst ∧ 0 < phiLargeHitConst ∧
        0 < phiExpRateConst ∧ 0 < phiSmallRetConst ∧ 0 < phiLargeRetConst) ∧
      potentialWell fairCoinMeasure (wordCylinder (fun _ : Fin 3 ↦ true)) = 1 / 2 ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → Bool), fairCoinMeasure (wordCylinder w) ≠ 0 →
        let A := wordCylinder w
        ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * fairCoinMeasure.real A)⁻¹ → |fairCoinMeasure.real
            (hittingTimeGtReal A t) - Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * t)| ≤ psiSmallHitConst fairCoinMeasure * ((shortestReturn
            fairCoinMeasure A : ℝ) * fairCoinMeasure.real A + t * fairCoinMeasure.real A *
            psiError fairCoinMeasure w)) ∧ (∀ t : ℝ, (2 * fairCoinMeasure.real A)⁻¹ < t →
            |fairCoinMeasure.real (hittingTimeGtReal A t) - Real.exp (-potentialWell
            fairCoinMeasure A * fairCoinMeasure.real A * t)| ≤ psiLargeHitConst fairCoinMeasure *
            fairCoinMeasure.real A * t * psiError fairCoinMeasure w * Real.exp
            (-fairCoinMeasure.real A * t * (potentialWell fairCoinMeasure A - psiExpRateConst
            fairCoinMeasure * psiError fairCoinMeasure w)))) ∧ ((∀ t : ℝ, (shortestReturn
            fairCoinMeasure A : ℝ) ≤ t → t ≤ (2 * fairCoinMeasure.real A)⁻¹ →
            |(fairCoinMeasure[|A]).real (hittingTimeGtReal A t) - potentialWell fairCoinMeasure A *
            Real.exp (-potentialWell fairCoinMeasure A * fairCoinMeasure.real A * (t -
            (shortestReturn fairCoinMeasure A : ℝ)))| ≤ psiSmallRetConst fairCoinMeasure * psiError
            fairCoinMeasure w) ∧ (∀ t : ℝ, (shortestReturn fairCoinMeasure A : ℝ) ≤ t → (2 *
            fairCoinMeasure.real A)⁻¹ < t → |(fairCoinMeasure[|A]).real (hittingTimeGtReal A t) -
            potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * (t - (shortestReturn fairCoinMeasure A : ℝ)))| ≤
            psiLargeRetConst fairCoinMeasure * fairCoinMeasure.real A * t * psiError fairCoinMeasure
            w * Real.exp (-fairCoinMeasure.real A * t * (potentialWell fairCoinMeasure A -
            psiExpRateConst fairCoinMeasure * psiError fairCoinMeasure w))))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → Bool), let A := wordCylinder w
        ((∀ t : ℝ, 0 ≤ t → t ≤ (2 * fairCoinMeasure.real A)⁻¹ → |fairCoinMeasure.real
            (hittingTimeGtReal A t) - Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * t)| ≤ phiSmallHitConst * ((shortestReturn fairCoinMeasure A :
            ℝ) * fairCoinMeasure.real A + t * fairCoinMeasure.real A *
            phiError fairCoinMeasure w)) ∧ (∀ t : ℝ, (2 * fairCoinMeasure.real A)⁻¹ < t →
            |fairCoinMeasure.real (hittingTimeGtReal A t) - Real.exp (-potentialWell
            fairCoinMeasure A * fairCoinMeasure.real A * t)| ≤ phiLargeHitConst *
            fairCoinMeasure.real A * t * phiError fairCoinMeasure w * Real.exp
            (-fairCoinMeasure.real A * t * (potentialWell fairCoinMeasure A - phiExpRateConst *
            phiError fairCoinMeasure w)))) ∧ ((∀ t : ℝ, (shortestReturn fairCoinMeasure A : ℝ) ≤
            t → t ≤ (2 * fairCoinMeasure.real A)⁻¹ → |(fairCoinMeasure[|A]).real (hittingTimeGtReal
            A t) - potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * (t - (shortestReturn fairCoinMeasure A : ℝ)))| ≤
            phiSmallRetConst * phiError fairCoinMeasure w) ∧ (∀ t : ℝ, (shortestReturn
            fairCoinMeasure A : ℝ) ≤ t → (2 * fairCoinMeasure.real A)⁻¹ < t → |(fairCoinMeasure[|A]
            ).real (hittingTimeGtReal A t) - potentialWell fairCoinMeasure A * Real.exp
            (-potentialWell fairCoinMeasure A * fairCoinMeasure.real A * (t - (shortestReturn
            fairCoinMeasure A : ℝ)))| ≤ phiLargeRetConst * fairCoinMeasure.real A * t *
            phiError fairCoinMeasure w * Real.exp (-fairCoinMeasure.real A * t * (potentialWell
            fairCoinMeasure A - phiExpRateConst * phiError fairCoinMeasure w))))) := by
  have hatom : ∀ b : Bool, fairCoinMeasure {y : ℕ → Bool | y 0 = b} < 1 := fun b ↦
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp <| by
      simpa [← measureReal_def, show {y : ℕ → Bool | y 0 = b} = wordCylinder (fun _ : Fin 1 ↦ b)
        from by ext y; simp [mem_wordCylinder_iff], measureReal_wordCylinder_fairCoinMeasure] using
        (by norm_num : (1 / 2 : ℝ) < 1)
  have hM := one_le_psiMixingConst fairCoinMeasure
  exact ⟨isStationaryProcess_fairCoinMeasure, isProcessPsiMixing_fairCoinMeasure, hatom,
    fun _ u ↦ measure_wordCylinder_fairCoinMeasure_ne_zero u,
    ⟨by rw [psiSmallHitConst_def]; linarith, by rw [psiLargeHitConst_def]; linarith,
      by rw [psiExpRateConst_def]; linarith, by rw [psiSmallRetConst_def]; linarith,
      by rw [psiLargeRetConst_def]; linarith⟩,
    ⟨by rw [phiSmallHitConst_def]; norm_num, by rw [phiLargeHitConst_def]; norm_num,
      by rw [phiExpRateConst_def]; norm_num, by rw [phiSmallRetConst_def]; norm_num,
      by rw [phiLargeRetConst_def]; norm_num⟩,
    potentialWell_allTrue_fairCoinMeasure (by decide),
    theorem_1_psi isStationaryProcess_fairCoinMeasure isProcessPsiMixing_fairCoinMeasure,
    theorem_1_phi_completeGrammar isStationaryProcess_fairCoinMeasure
      isProcessPsiMixing_fairCoinMeasure.isProcessPhiMixing hatom
      fun _ u ↦ measure_wordCylinder_fairCoinMeasure_ne_zero u⟩
end NonVacuityWitness
end Papers.arxiv_2101_12381
end
