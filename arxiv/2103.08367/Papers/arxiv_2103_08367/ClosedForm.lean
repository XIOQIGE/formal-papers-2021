module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "Closed-form expressions,
   generating function and Mehler-Heine type formula for the associated Meixner polynomials and
   some applications", arXiv:2103.08367 (v1), https://arxiv.org/abs/2103.08367. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import PaperLib.Analysis.OrthogonalPolynomials.Meixner
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1Transform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Closed-Form Expressions for Associated Meixner Polynomials

Formalization of background identities (`eq_AMPP_AMP`, `eq_AM_RR`, `eq_AM_RR_add_two`,
`eq_Meixner_poly`, `eq_Rel_M_M`), the radial Euler ODE (`hasDerivAt_t_mul_appellF1_succ`), the
small-disk Appell `F₁` generating function (`hasSum_assocMeixner_appellF1_small`), and the
terminating `₄F₃(1)` closed-form, classical Meixner (`γ = 0`), and reciprocity theorems
(`eval_assocMeixner_eq_closedForm_poleFree`, `eval_assocMeixner_eq_terminating4F3One`,
`eval_assocMeixner_eq_terminating4F3One_real`,
`eval_assocMeixner_zero_param_eq_meixner_closedForm`,
`eval_assocMeixner_eq_closedForm_reciprocity_poleFree`,
`eval_assocMeixner_eq_terminating4F3One_reciprocity`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08367

open Filter Finset Hypergeometric Polynomial
open scoped Nat Topology

/-! ### Section 1: Background Recurrences and Connection Identities -/

section Background

/-- Complex exponential connection expressing associated Meixner–Pollaczek polynomials in terms of
associated Meixner polynomials away from negative-integer poles of `γ + 1`. -/
theorem eq_AMPP_AMP (lam phi x γ : ℂ) (n : ℕ) (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) :
    (assocMeixnerPollaczek lam phi γ n).eval x =
      (Complex.exp (-Complex.I * (n : ℂ) * phi) / (ascPochhammer ℂ n).eval (γ + 1)) *
        (assocMeixner (2 * lam) (Complex.exp (-2 * Complex.I * phi)) γ n).eval
          (Complex.I * x - lam) :=
  eval_assocMeixnerPollaczek_eq_assocMeixner lam phi x γ n hγ

/-- Pointwise three-term recurrence for associated Meixner polynomials for `1 ≤ n` and `c ≠ 0`. -/
theorem eq_AM_RR {K : Type*} [Field K] (β : K) {c : K} (hc : c ≠ 0) (γ x : K) {n : ℕ}
    (hn : 1 ≤ n) :
    c * (assocMeixner β c γ (n + 1)).eval x =
      ((c - 1) * x + (c + 1) * ((n : K) + γ) + β * c) * (assocMeixner β c γ n).eval x -
        ((n : K) + γ) * ((n : K) + γ + β - 1) * (assocMeixner β c γ (n - 1)).eval x := by
  have h := eval_assocMeixner_recurrence β hc γ x n
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hn)] at h; linear_combination h

/-- Shifted pointwise three-term recurrence for associated Meixner polynomials (`c ≠ 0`). -/
theorem eq_AM_RR_add_two {K : Type*} [Field K] (β : K) {c : K} (hc : c ≠ 0) (γ x : K) (n : ℕ) :
    c * (assocMeixner β c γ (n + 2)).eval x =
      ((c - 1) * x + (c + 1) * ((n : K) + 1 + γ) + β * c) *
          (assocMeixner β c γ (n + 1)).eval x -
        ((n : K) + 1 + γ) * ((n : K) + γ + β) * (assocMeixner β c γ n).eval x := by
  linear_combination eval_assocMeixner_add_two β hc γ x n

/-- Gauss `₂F₁` hypergeometric representation of the classical Meixner polynomials. -/
theorem eq_Meixner_poly {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalRing K] (β c x : K) (n : ℕ) (hβ : ∀ k < n, β + (k : K) ≠ 0) :
    (meixner β c n).eval x =
      (ascPochhammer K n).eval β * ordinaryHypergeometric (-(n : K)) (-x) β (1 - c⁻¹) :=
  eval_meixner_eq_ordinaryHypergeometric β c x n hβ

/-- Pointwise Pfaff reciprocity for associated Meixner polynomials (`c ≠ 0`). -/
theorem eq_Rel_M_M {K : Type*} [Field K] (β : K) {c : K} (hc : c ≠ 0) (γ x : K) (n : ℕ) :
    (assocMeixner β c γ n).eval x = c⁻¹ ^ n * (assocMeixner β c⁻¹ γ n).eval (-β - x) := by
  simpa only [eval_mul, eval_C, eval_comp, eval_sub, eval_neg, eval_X] using
    congrArg (eval x) (assocMeixner_reciprocity β hc γ n)

end Background

/-! ### Section 2: Appell `F₁` Radial ODE and Small-Ball Generating Function -/

section GeneratingFunction

private lemma ascPochhammer_eval_ne_zero_lt {a : ℂ} {n : ℕ} (ha : ∀ k < n, a + (k : ℂ) ≠ 0) :
    (ascPochhammer ℂ n).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, h0⟩; exact ha k hk (by linear_combination h0)

private lemma ascPochhammer_eval_add_split_c {a : ℂ} (m n : ℕ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  rw [← ascPochhammer_mul, eval_mul, show (X + (m : ℂ[X])) =
    (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) by simp, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_neg_natCast_eq {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) = (-1 : ℂ) ^ k * (n ! : ℂ) / ((n - k)! : ℂ) := by
  have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rw [← hch]
  field_simp [Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

private lemma hasSum_diag {f : ℕ → ℕ → ℂ} {S : ℂ} (hf : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) S) :
    HasSum (fun N : ℕ ↦ ∑ k ∈ range (N + 1), f (N - k) k) S := by
  let e : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ := ⟨fun s ↦ (s.1 - s.2.1, s.2.1),
    fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩, fun ⟨_, ⟨_, _⟩⟩ ↦ Sigma.ext (Nat.sub_add_cancel
      (by omega)) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl), fun ⟨_, _⟩ ↦ by simp⟩
  exact ((Equiv.hasSum_iff e).mpr hf).sigma fun N ↦
    (Fin.sum_univ_eq_sum_range (fun k ↦ f (N - k) k) (N + 1)).symm ▸ hasSum_fintype _

private lemma differentiableAt_of_hasSum_ball {R : ℝ} {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w)) {z : ℂ} (hz : ‖z‖ < R) :
    DifferentiableAt ℂ g z := by
  obtain ⟨r, hzr, hrR⟩ := exists_between hz; have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  lift r to NNReal using hr0.le; let p := FormalMultilinearSeries.ofScalars ℂ c
  have mem_eb {w : ℂ} : w ∈ Metric.eball (0 : ℂ) r ↔ ‖w‖ < r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
  have hle : (r : ENNReal) ≤ p.radius := p.le_radius_of_tendsto
    ((tendsto_zero_iff_norm_tendsto_zero.mp (hg r (by simpa [Real.norm_of_nonneg hr0.le]
      using hrR)).summable.tendsto_atTop_zero).congr fun k ↦ by
      simp [p, FormalMultilinearSeries.coeff_ofScalars, Real.norm_of_nonneg hr0.le])
  have hfps : HasFPowerSeriesOnBall g p 0 r := ⟨hle, ENNReal.coe_pos.mpr hr0, fun hw ↦ by
    simpa [p, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
      hg _ ((mem_eb.mp hw).trans hrR)⟩
  exact (hfps.differentiableOn _ (mem_eb.mpr hzr)).differentiableAt
    (Metric.isOpen_eball.mem_nhds (mem_eb.mpr hzr))

private lemma mul_cpow_inv_of_re_pos {a b : ℂ} (s : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    (a * b⁻¹) ^ s = a ^ s * b ^ (-s) := by
  have ha0 : a ≠ 0 := fun h ↦ ha.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb.ne' (by simp [h])
  have hbi : 0 < b⁻¹.re := by rw [Complex.inv_re]; exact div_pos hb (Complex.normSq_pos.mpr hb0)
  have harg {w : ℂ} (hw : 0 < w.re) := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 (inv_ne_zero hb0)), Complex.log_mul ha0
    (inv_ne_zero hb0) ⟨by linarith [(harg ha).1, (harg hbi).1], by linarith [(harg ha).2,
      (harg hbi).2]⟩, Complex.log_inv b fun h ↦ by linarith [(harg hb).2, Real.pi_pos],
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0, ← Complex.exp_add]
  congr 1; ring

/-- **Radial Euler ODE for Appell's `F₁(a, b₁, b₂; a + 1; c₁ z, c₂ z)`**: on any disk `‖z‖ < R`
contained in the unit polydisc (`‖c₁‖ * R < 1`, `‖c₂‖ * R < 1`) with `a + 1 + k ≠ 0` (`∀ k`),
the diagonal slice `f(z) = F₁(a, b₁, b₂; a + 1; c₁ z, c₂ z)` is complex-differentiable and
satisfies `t * deriv f t + a * f t = a * (1 - c₁ * t) ^ (-b₁) * (1 - c₂ * t) ^ (-b₂)`. -/
theorem hasDerivAt_t_mul_appellF1_succ (a b₁ b₂ c₁ c₂ : ℂ)
    (ha : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0) {R : ℝ} (hR : 0 < R)
    (hc₁ : ‖c₁‖ * R < 1) (hc₂ : ‖c₂‖ * R < 1) {t : ℂ} (ht : ‖t‖ < R) :
    HasDerivAt (fun z : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c₁ * z) (c₂ * z))
        (deriv (fun z : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c₁ * z) (c₂ * z)) t) t ∧
      t * deriv (fun z : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c₁ * z) (c₂ * z)) t +
        a * appellF1 a b₁ b₂ (a + 1) (c₁ * t) (c₂ * t) =
        a * (1 - c₁ * t) ^ (-b₁) * (1 - c₂ * t) ^ (-b₂) := by
  let f (z : ℂ) := appellF1 a b₁ b₂ (a + 1) (c₁ * z) (c₂ * z)
  let H (N : ℕ) := ∑ m ∈ range (N + 1),
    appellF1Coeff a b₁ b₂ (a + 1) m (N - m) * c₁ ^ m * c₂ ^ (N - m)
  have hcz {w z : ℂ} (hw : ‖w‖ * R < 1) (hz : ‖z‖ < R) : ‖w * z‖ < 1 :=
    (norm_mul w z).symm ▸ (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)).trans_lt hw
  have hf_series (z : ℂ) (hz : ‖z‖ < R) : HasSum (fun N : ℕ ↦ H N * z ^ N) (f z) := by
    refine (hasSum_diag (f := fun m n ↦ appellF1Coeff a b₁ b₂ (a + 1) n m * (c₁ * z) ^ n *
      (c₂ * z) ^ m) ((Equiv.hasSum_iff (Equiv.prodComm ℕ ℕ)).mpr (hasSum_appellF1 a b₁ b₂ (a + 1)
      (hcz hc₁ hz) (hcz hc₂ hz)))).congr_fun fun N ↦ ?_
    rw [sum_mul]; refine sum_congr rfl fun m hm ↦ ?_; rw [mul_pow, mul_pow, show z ^ N =
      z ^ m * z ^ (N - m) by rw [← pow_add, Nat.add_sub_cancel'
        (Nat.lt_succ_iff.mp (mem_range.mp hm))]]; ring
  refine ⟨(differentiableAt_of_hasSum_ball hf_series ht).hasDerivAt, ?_⟩
  have hlhs : HasSum (fun N : ℕ ↦ ((N : ℂ) + a) * H N * t ^ N) (t * deriv f t + a * f t) :=
    ((Complex.hasSum_eulerThetaOp_ball hR hf_series ht).add
      ((hf_series t ht).mul_left a)).congr_fun fun _ ↦ by ring
  have hnorm_sum (b c' : ℂ) (hct : ‖c' * t‖ < 1) :
      Summable fun m : ℕ ↦ ‖(ascPochhammer ℂ m).eval b / (m ! : ℂ) * (c' * t) ^ m‖ :=
    ((summable_norm_appellF1Term 1 b 0 (1 : ℂ) hct
      (by norm_num : ‖(0 : ℂ)‖ < 1)).comp_injective (Prod.mk_left_injective 0)).congr
      fun m ↦ by
      simp only [Function.comp_def, appellF1Coeff_apply, add_zero, ascPochhammer_zero, eval_one,
        ascPochhammer_eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one]
      congr 1
      field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  have hrhs := (hasSum_sum_range_mul_of_summable_norm (hnorm_sum b₁ c₁ (hcz hc₁ ht))
    (hnorm_sum b₂ c₂ (hcz hc₂ ht))).mul_left a
  rw [(Complex.hasSum_one_sub_cpow_neg b₁ (hcz hc₁ ht)).tsum_eq,
    (Complex.hasSum_one_sub_cpow_neg b₂ (hcz hc₂ ht)).tsum_eq, ← mul_assoc] at hrhs
  refine hlhs.unique (hrhs.congr_fun fun N ↦ ?_); dsimp only [H]; rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_; have hmN := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have ha_id : ((N : ℂ) + a) * (ascPochhammer ℂ N).eval a =
      a * (ascPochhammer ℂ N).eval (a + 1) := by
    have h := ascPochhammer_eval_add_split_c (a := a) 1 N
    rw [add_comm 1 N, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one] at h
    linear_combination h
  rw [appellF1Coeff_apply, Nat.add_sub_cancel' hmN, mul_pow, mul_pow]
  field_simp [ascPochhammer_eval_ne_zero_lt fun k _ ↦ ha k,
    Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr (N - m).factorial_ne_zero]
  rw [← show t ^ m * t ^ (N - m) = t ^ N by rw [← pow_add, Nat.add_sub_cancel' hmN]]
  linear_combination (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ (N - m)).eval b₂ *
    c₁ ^ m * c₂ ^ (N - m) * (t ^ m * t ^ (N - m)) * ha_id

private lemma small_disk_bounds {c z : ℂ}
    (hz : ‖z‖ < min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))) :
    ‖z‖ < 1 / 4 ∧ ‖z / (z - 1)‖ < 1 / (2 * (‖1 - c‖ + 1)) ∧ ‖z / (z - 1)‖ < 1 / 3 ∧
      ‖c * z‖ < 1 / 4 ∧ ‖z * (1 - c) / (z - 1)‖ < 1 / 3 ∧
      ‖z * (1 - c) / (1 - c * z)‖ < 1 / 3 := by
  have hz14 := hz.trans_le (min_le_left _ _)
  have hz1c := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmul4 (a : ℂ) (hw : ‖z‖ < 1 / (4 * (‖a‖ + 1))) : ‖a * z‖ < 1 / 4 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hw (by positivity)).trans_eq
        (by field_simp [(by positivity : ‖a‖ + 1 ≠ 0)]))
  have hcz14 := hmul4 c (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h1z : 3 / 4 < ‖1 - z‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) z, (norm_one : ‖(1 : ℂ)‖ = 1), hz14]
  have hdiv : ‖z / (z - 1)‖ < 1 / (3 * (‖1 - c‖ + 1)) := by
    rw [norm_div, norm_sub_rev]
    exact (div_lt_div₀ hz1c h1z.le (by positivity) (by norm_num)).trans_eq (by field_simp)
  have hdiv3 (d : ℂ) (hd : 3 / 4 < ‖d‖) : ‖z * (1 - c) / d‖ < 1 / 3 := by
    rw [norm_div]; exact (div_lt_div₀ (mul_comm z (1 - c) ▸ hmul4 (1 - c) hz1c) hd.le
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
  refine ⟨hz14, hdiv.trans_le (by gcongr; linarith [norm_nonneg (1 - c)]),
    hdiv.trans_le (by gcongr; linarith [norm_nonneg (1 - c)]), hcz14,
    hdiv3 _ (by rwa [norm_sub_rev]),
    hdiv3 _ (by linarith [norm_sub_norm_le (1 : ℂ) (c * z), (norm_one : ‖(1 : ℂ)‖ = 1), hcz14])⟩

private lemma cpow_pfaff_cancel (c γ x z : ℂ) (hz1 : ‖z‖ < 1) (hcz1 : ‖c * z‖ < 1) :
    (1 - z / (z - 1)) ^ (-γ) = (1 - z) ^ γ ∧
      (1 - (1 - c) * (z / (z - 1))) ^ x = (1 - c * z) ^ x * (1 - z) ^ (-x) ∧
      (1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1) *
        ((1 - z) ^ γ * ((1 - c * z) ^ x * (1 - z) ^ (-x))) = (1 - c * z)⁻¹ := by
  have h1z := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hz1)
  have h1cz := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hcz1)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz1
  have h1t : (1 - z) ^ (x - γ) * (1 - z) ^ γ * (1 - z) ^ (-x) = 1 := by
    rw [← Complex.cpow_add _ _ h1z, ← Complex.cpow_add _ _ h1z,
      show x - γ + γ + -x = 0 by ring, Complex.cpow_zero]
  have h1ct : (1 - c * z) ^ (-x - 1) * (1 - c * z) ^ x = (1 - c * z)⁻¹ := by
    rw [← Complex.cpow_add _ _ h1cz, show -x - 1 + x = -1 by ring, Complex.cpow_neg_one]
  refine ⟨by rw [show 1 - z / (z - 1) = 1 * (1 - z)⁻¹ by field_simp [hz1', h1z]; ring,
      mul_cpow_inv_of_re_pos (-γ) (by norm_num) (Complex.re_one_sub_pos_of_norm_lt_one hz1),
      Complex.one_cpow, one_mul, neg_neg],
    by rw [show 1 - (1 - c) * (z / (z - 1)) = (1 - c * z) * (1 - z)⁻¹ by
        field_simp [hz1', h1z]; ring, mul_cpow_inv_of_re_pos x
      (Complex.re_one_sub_pos_of_norm_lt_one hcz1) (Complex.re_one_sub_pos_of_norm_lt_one hz1)],
    by linear_combination (1 - c * z)⁻¹ * h1t +
      ((1 - z) ^ (x - γ) * (1 - z) ^ γ * (1 - z) ^ (-x)) * h1ct⟩

private lemma pfaff_appellF1_cancel (β c γ x t : ℂ) (hγβ : ∀ k : ℕ, (γ + β) + (k : ℂ) ≠ 0)
    (ht : ‖t‖ < min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))) :
    (1 - t) ^ (x - γ) * (1 - c * t) ^ (-x - 1) *
        appellF1 (γ + β - 1) γ (-x) (γ + β) (t / (t - 1)) (t * (1 - c) / (t - 1)) =
      (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) := by
  have ⟨ht14, _, ht_x0, hct14, ht_y0, ht_y1⟩ := small_disk_bounds ht
  have ⟨ht1, hct1⟩ : ‖t‖ < 1 ∧ ‖c * t‖ < 1 := ⟨by linarith, by linarith⟩
  have h1ct := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hct1)
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at ht1
  have hx₀ : t / (t - 1) / (t / (t - 1) - 1) = t := by field_simp [ht1']; ring
  have hy₀ : t * (1 - c) / (t - 1) / (t * (1 - c) / (t - 1) - 1) =
      t * (1 - c) / (1 - c * t) := by field_simp [ht1', h1ct]; ring
  have hpf := appellF1_pfaff_transform (γ + β - 1) γ (-x) hγβ (ht_x0.trans (by norm_num))
    (ht_y0.trans (by norm_num)) (by rw [hx₀]; exact ht1) (by rw [hy₀]; linarith)
  rw [hx₀, hy₀, show (γ + β) - (γ + β - 1) = 1 by ring, neg_neg] at hpf
  obtain ⟨hcp1, hcp2, hcancel⟩ := cpow_pfaff_cancel c γ x t ht1 hct1
  rw [mul_div_assoc' (1 - c) t (t - 1), mul_comm (1 - c) t] at hcp2; rw [hpf, hcp1, hcp2]
  linear_combination appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) * hcancel

private lemma hasSum_shift_one {g : ℕ → ℂ} {z S : ℂ} (hg : HasSum (fun n : ℕ ↦ g n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else g (n - 1)) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simpa using (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

/-- **Small-disk Appell `F₁` generating function for associated Meixner polynomials**:
for `c ≠ 0` and `(γ + β) + k ≠ 0` (`∀ k : ℕ`), on the open disk
`‖t‖ < min (1/4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))`,
`∑' n, (c * t) ^ n / (γ + β)_n * M_n(x; β, c, γ) =`
`(1 - c * t)⁻¹ * F₁(1, γ, -x; γ + β; t, t * (1 - c) / (1 - c * t))`. -/
theorem hasSum_assocMeixner_appellF1_small (β c γ x : ℂ) (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, (γ + β) + (k : ℂ) ≠ 0) {t : ℂ}
    (ht : ‖t‖ < min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (ascPochhammer ℂ n).eval (γ + β) *
        (assocMeixner β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) := by
  let δ := min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))
  have hδ : 0 < δ := by positivity
  let R : ℝ := 1 / (2 * (‖1 - c‖ + 1))
  have hcR {a : ℂ} (ha : ‖a‖ < 2 * (‖1 - c‖ + 1)) : ‖a‖ * R < 1 := by
    rw [mul_one_div]; exact (div_lt_one (by positivity)).mpr ha
  let F (u : ℂ) := appellF1 (γ + β - 1) γ (-x) (γ + β) u ((1 - c) * u)
  let W (z : ℂ) := (1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1) * F (z / (z - 1))
  have hW_ode : ∀ z : ℂ, ‖z‖ < δ → HasDerivAt W (deriv W z) z ∧
      z * (1 - z) * (1 - c * z) * deriv W z +
        ((γ + β - 1) - ((c - 1) * x + (c + 1) * γ + β * c) * z + c * (γ + 1) * z ^ 2) *
          W z = γ + β - 1 := fun z hz ↦ by
    have ⟨hz14, hdiv_R, _, hcz14, _, _⟩ := small_disk_bounds hz
    have ⟨hz1, hcz1⟩ : ‖z‖ < 1 ∧ ‖c * z‖ < 1 := ⟨by linarith, by linarith⟩
    have hzs := Complex.slitPlane_one_sub_of_norm_lt_one hz1
    have hczs := Complex.slitPlane_one_sub_of_norm_lt_one hcz1
    have h1z := Complex.slitPlane_ne_zero hzs; have h1cz := Complex.slitPlane_ne_zero hczs
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz1
    obtain ⟨hdF, hF_ode⟩ := hasDerivAt_t_mul_appellF1_succ (γ + β - 1) γ (-x) 1 (1 - c)
      (fun k ↦ by simpa [sub_add_cancel] using hγβ k) (by positivity)
      (hcR (by rw [norm_one]; linarith [norm_nonneg (1 - c)]))
      (hcR (by linarith [norm_nonneg (1 - c)])) hdiv_R
    simp only [one_mul, sub_add_cancel, neg_neg] at hdF hF_ode
    have hd_div : HasDerivAt (fun z ↦ z / (z - 1)) (-1 / (z - 1) ^ 2) z :=
      ((hasDerivAt_id' z).fun_div ((hasDerivAt_id' z).sub_const 1) hz1').congr_deriv (by ring)
    have hdW := ((((hasDerivAt_id' z).const_sub 1).cpow_const (c := x - γ) hzs).fun_mul
      ((((hasDerivAt_id' z).const_mul c).const_sub 1).cpow_const (c := -x - 1) hczs)).fun_mul
      (by simpa only [Function.comp_def] using hdF.comp z hd_div)
    refine ⟨hdW.congr_deriv hdW.deriv.symm, ?_⟩; rw [hdW.deriv]
    have hpow1 {w : ℂ} (hw : w ≠ 0) (s : ℂ) : w * w ^ (s - 1) = w ^ s := by
      nth_rw 1 [← Complex.cpow_one w]; rw [← Complex.cpow_add _ _ hw]; congr 1; ring
    have hzu : z * (1 - z) * (-1 / (z - 1) ^ 2) = z / (z - 1) := by field_simp [hz1']; ring
    obtain ⟨hcp1, hcp2, hcancel⟩ := cpow_pfaff_cancel c γ x z hz1 hcz1
    have hF' : z / (z - 1) * deriv F (z / (z - 1)) = (γ + β - 1) * (1 - z) ^ γ *
        ((1 - c * z) ^ x * (1 - z) ^ (-x)) - (γ + β - 1) * F (z / (z - 1)) := by
      rw [← hcp1, ← hcp2]; linear_combination hF_ode
    linear_combination (-z * (1 - c * z) * (x - γ) * (1 - c * z) ^ (-x - 1) * F (z / (z - 1))) *
        hpow1 h1z (x - γ) + (z * (1 - z) * c * (x + 1) * (1 - z) ^ (x - γ) * F (z / (z - 1))) *
        hpow1 h1cz (-x - 1) + ((1 - c * z) * (1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1) *
        deriv F (z / (z - 1))) * hzu + ((1 - c * z) * (1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1))
        * hF' + (γ + β - 1) * (1 - c * z) * hcancel + (γ + β - 1) * mul_inv_cancel₀ h1cz
  have mem_b {z : ℂ} : z ∈ Metric.ball (0 : ℂ) δ ↔ ‖z‖ < δ := by simp [dist_zero_right]
  let w (n : ℕ) := (n ! : ℂ)⁻¹ * iteratedDeriv n W 0
  have hW_series (z : ℂ) (hz : ‖z‖ < δ) : HasSum (fun n : ℕ ↦ w n * z ^ n) (W z) :=
    (Complex.hasSum_taylorSeries_on_ball (fun z hz ↦ (hW_ode z
      (mem_b.mp hz)).1.differentiableAt.differentiableWithinAt) (mem_b.mpr hz)).congr_fun
      fun n ↦ by simp only [sub_zero, smul_eq_mul, w]; ring
  have hw0 : w 0 = 1 := by simp [w, W, F, Complex.one_cpow]
  let A : ℂ := (c - 1) * x + (c + 1) * γ + β * c; let B : ℂ := c * (γ + 1)
  let G (z : ℂ) := z * (1 - z) * (1 - c * z) * deriv W z + ((γ + β - 1) - A * z + B * z ^ 2) * W z
  let g_coeff (n : ℕ) := ((n : ℂ) + (γ + β - 1)) * w n - (if n = 0 then 0 else
    ((c + 1) * ((n : ℂ) - 1) + A) * w (n - 1)) +
    (if n < 2 then 0 else (c * ((n : ℂ) - 2) + B) * w (n - 2))
  have hG_series (z : ℂ) (hz : ‖z‖ < δ) : HasSum (fun n : ℕ ↦ g_coeff n * z ^ n) (G z) := by
    have hW0 := hW_series z hz; have hθ := Complex.hasSum_eulerThetaOp_ball hδ hW_series hz
    have hθ1 := hasSum_shift_one hθ; have hW1 := hasSum_shift_one hW0
    convert (((hθ.sub (hθ1.mul_left (c + 1))).add ((hasSum_shift_one hθ1).mul_left c)).add
      (((hW0.mul_left (γ + β - 1)).sub (hW1.mul_left A)).add
        ((hasSum_shift_one hW1).mul_left B))).congr_fun fun n ↦ ?_ using 1
    · dsimp only [G]; ring
    · rcases n with _ | _ | k <;> dsimp only [g_coeff] <;> simp <;> ring
  have hg0 (m : ℕ) : g_coeff (m + 1) = 0 := by
    have hit := Complex.iteratedDeriv_powerSeries hδ (m + 1) hG_series (z := 0) (by simpa)
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]), (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds 0 hδ) fun z hz ↦ (hW_ode z (mem_b.mp hz)).2).iteratedDeriv_eq (m + 1),
      iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)] at hit
    simpa [Nat.factorial_ne_zero] using hit.symm
  let p (n : ℕ) := c⁻¹ ^ n * (ascPochhammer ℂ n).eval (γ + β); let u (n : ℕ) := p n * w n
  have hpm (m : ℕ) : c * p (m + 1) = p m * ((m : ℂ) + γ + β) := by
    dsimp only [p]; rw [pow_succ', ascPochhammer_succ_eval]; field_simp [hc]; ring
  have hu_rec (m : ℕ) : c * u (m + 1) - ((c - 1) * x + (c + 1) * ((m : ℂ) + γ) + β * c) * u m +
      (if m = 0 then 0 else ((m : ℂ) + γ) * ((m : ℂ) + γ + β - 1) * u (m - 1)) = 0 := by
    have h0 := hg0 m; rcases m with _ | k
    · simp only [g_coeff, u, p, zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.reduceLT, Nat.cast_one,
        sub_self, mul_zero, add_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
        Nat.cast_zero, A] at h0 ⊢
      linear_combination h0 + w 1 * (by simpa [p] using hpm 0 : c * p 1 = γ + β)
    · have hpm1 : c * p (k + 2) = p (k + 1) * ((k : ℂ) + 1 + γ + β) := by
        simpa [Nat.cast_add, Nat.cast_one] using hpm (k + 1)
      simp only [g_coeff, u, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show ¬(k + 1 + 1 < 2) by omega, A, B] at h0 ⊢; push_cast at h0 ⊢
      linear_combination p (k + 1) * h0 + w (k + 2) * hpm1 - ((k : ℂ) + 1 + γ) * w k * hpm k
  have hWt := hW_series t ht
  rw [show W t = (1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t)) by
    dsimp only [W, F]; rw [mul_div_assoc', mul_comm (1 - c) t]
    exact pfaff_appellF1_cancel β c γ x t hγβ ht] at hWt
  refine hWt.congr_fun fun n ↦ ?_
  rw [← show u n = (assocMeixner β c γ n).eval x by
    simpa [u, p, hw0] using eq_mul_eval_assocMeixner_of_recurrence β hc γ x u hu_rec n, mul_pow]
  dsimp only [u, p]; rw [inv_pow]; field_simp [pow_ne_zero n hc,
    ascPochhammer_eval_ne_zero_lt (n := n) fun k _ ↦ hγβ k]

end GeneratingFunction

/-! ### Section 3: Closed-Form `₄F₃(1)` Theorems and Specializations -/

section ClosedForm

private lemma ascPochhammer_add_nat_ne_zero {a : ℂ} {n r s : ℕ}
    (ha : ∀ k < n, a + (k : ℂ) ≠ 0) (hrs : r + s ≤ n) : (ascPochhammer ℂ r).eval (a + s) ≠ 0 :=
  ascPochhammer_eval_ne_zero_lt fun i _ ↦ by rw [add_assoc, ← Nat.cast_add]; exact ha _ (by omega)

private lemma norm_ascPochhammer_add_nat_div_factorial_le (a : ℂ) (s r : ℕ) :
    ‖(ascPochhammer ℂ r).eval (a + s)‖ / (r ! : ℝ) ≤
      (2 : ℝ) ^ ⌈‖a‖⌉₊ * (2 : ℝ) ^ s * (2 : ℝ) ^ r := by
  let M := ⌈‖a‖⌉₊ + s
  have hprod : ‖(ascPochhammer ℂ r).eval (a + s)‖ ≤ ((M + r).descFactorial r : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ascPochhammer_succ_eval, norm_mul, show M + (r + 1) = M + r + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.cast_mul, mul_comm ((M + r + 1 : ℕ) : ℝ)]
      refine mul_le_mul ih ?_ (norm_nonneg _) (Nat.cast_nonneg _); push_cast [M]
      linarith [norm_add_le (a + (s : ℂ)) (r : ℂ), norm_add_le a (s : ℂ),
        Complex.norm_natCast s, Complex.norm_natCast r, Nat.le_ceil ‖a‖]
  have hch : (M + r).descFactorial r ≤ r ! * 2 ^ (M + r) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.mul_le_mul_left _ <|
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))).trans
        (Nat.sum_range_choose _).le
  rw [div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos), ← pow_add, ← pow_add]
  exact hprod.trans (by exact_mod_cast hch.trans_eq (mul_comm _ _))

private lemma exists_factorial_div_norm_ascPochhammer_two_pow {v : ℂ}
    (hv : ∀ n : ℕ, v + (n : ℂ) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval v‖ ≤ C * (2 : ℝ) ^ N := by
  let K := 2 * (⌈‖v‖⌉₊ + 1); let s (N : ℕ) := (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval v‖
  let C := ∑ k ∈ range (K + 1), s k; have hC0 : 0 ≤ C := sum_nonneg fun _ _ ↦ by positivity
  have hle {k} (hk : k ≤ K) : s k ≤ C :=
    single_le_sum (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨C, hC0, fun N ↦ ?_⟩; induction N with
  | zero => simpa [s] using hle (Nat.zero_le K)
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · exact (hle hNK).trans (le_mul_of_one_le_right hC0 (by exact_mod_cast Nat.one_le_two_pow))
    · have hvn : 0 < ‖v + (N : ℂ)‖ := norm_pos_iff.mpr (hv N)
      have hstep : ((N : ℝ) + 1) / ‖v + (N : ℂ)‖ ≤ 2 := by
        have hrev := norm_sub_norm_le (N : ℂ) (-v)
        rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at hrev
        have hKN : (2 * (⌈‖v‖⌉₊ + 1) : ℝ) ≤ N := by exact_mod_cast (show K ≤ N by omega)
        rw [div_le_iff₀ hvn]; linarith [Nat.le_ceil ‖v‖]
      have hrec : s (N + 1) = s N * (((N : ℝ) + 1) / ‖v + (N : ℂ)‖) := by
        dsimp only [s]; rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add_one]; field_simp [norm_ne_zero_iff.mpr
            (ascPochhammer_eval_ne_zero_lt fun _ _ ↦ hv _), hvn.ne']
      change s (N + 1) ≤ C * (2 : ℝ) ^ (N + 1); rw [hrec, pow_succ]
      exact (mul_le_mul ih hstep (by positivity) (by positivity)).trans_eq (by ring)

private def cfSum (β c γ x : ℂ) (n : ℕ) : ℂ :=
  c⁻¹ ^ n * ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) / (n ! : ℂ)) *
    ∑ k ∈ range (n + 1), (1 - c) ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
      ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + β))) *
      ∑ j ∈ range (n - k + 1), ((ascPochhammer ℂ j).eval ((k : ℂ) - n) *
        (ascPochhammer ℂ k).eval (γ + β + x + j) * (ascPochhammer ℂ j).eval (γ + β - 1) *
        (ascPochhammer ℂ j).eval γ) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + β + k) *
        (ascPochhammer ℂ j).eval (γ + 1 + k))

private def cfTerm (β c γ x z : ℂ) (m k j : ℕ) : ℂ :=
  ((ascPochhammer ℂ m).eval (γ + 1 + k + j) / (m ! : ℂ) * z ^ m) *
    (((ascPochhammer ℂ k).eval (γ + β + x + j) / (ascPochhammer ℂ k).eval (γ + β + j)) *
      (z * (c - 1)) ^ k) * (((ascPochhammer ℂ j).eval (γ + β - 1) *
        (ascPochhammer ℂ j).eval γ / ((ascPochhammer ℂ j).eval (γ + β) * (j ! : ℂ))) * (-z) ^ j)

private lemma cfTerm_summable_norm (β c γ x z : ℂ) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0)
    (hz64 : ‖z‖ < 1 / 64) (hz16c : ‖z‖ < 1 / (16 * (‖1 - c‖ + 1))) :
    Summable (fun p : ℕ × (ℕ × ℕ) ↦ ‖cfTerm β c γ x z p.1 p.2.1 p.2.2‖) := by
  have hγβ' (s : ℕ) : (γ + β) + (s : ℂ) ≠ 0 := by simpa [add_assoc] using hγβ s
  obtain ⟨Cv, hCv0, hCv_le⟩ := exists_factorial_div_norm_ascPochhammer_two_pow hγβ'
  let C₀ := (2 : ℝ) ^ ⌈‖γ + 1‖⌉₊ * (2 : ℝ) ^ ⌈‖γ + β + x‖⌉₊ *
    (2 : ℝ) ^ ⌈‖γ + β - 1‖⌉₊ * (2 : ℝ) ^ ⌈‖γ‖⌉₊ * Cv
  have hq₂ : 8 * ‖1 - c‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg (1 - c), norm_nonneg z,
    (lt_div_iff₀' (by positivity : (0 : ℝ) < 16 * (‖1 - c‖ + 1))).mp hz16c]
  have hg {q : ℝ} (hq : q < 1) (h0 : 0 ≤ q := by positivity) := summable_geometric_of_lt_one h0 hq
  refine ((((hg (by linarith : 2 * ‖z‖ < 1)).mul_of_nonneg ((hg hq₂).mul_of_nonneg
    (hg (by linarith : 32 * ‖z‖ < 1)) (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C₀).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ⟨m, k, j⟩ ↦ ?_)
  let P (r : ℕ) (a : ℂ) := ‖(ascPochhammer ℂ r).eval a‖
  have hv_ne (r s : ℕ) : P r (γ + β + s) ≠ 0 := norm_ne_zero_iff.mpr
    (ascPochhammer_eval_ne_zero_lt fun i _ ↦ by rw [add_assoc, ← Nat.cast_add]; exact hγβ' _)
  have fne (r : ℕ) : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hch_le : (k ! : ℝ) * (j ! : ℝ) / ((j + k)! : ℝ) ≤ 1 := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at hch
    rw [div_le_one (Nat.cast_pos.mpr (j + k).factorial_pos)]
    exact_mod_cast (Nat.le_mul_of_pos_left (k ! * j !)
      (Nat.choose_pos (Nat.le_add_right j k))).trans_eq (by rw [← hch]; ring)
  have hsplit : P (j + k) (γ + β) = P j (γ + β) * P k (γ + β + j) := by
    dsimp only [P]; rw [ascPochhammer_eval_add_split_c, norm_mul]
  have hm_le : P m (γ + 1 + k + j) / (m ! : ℝ) ≤
      (2 : ℝ) ^ ⌈‖γ + 1‖⌉₊ * (2 : ℝ) ^ k * (2 : ℝ) ^ j * (2 : ℝ) ^ m := by
    simpa only [P, Nat.cast_add, add_assoc, pow_add, mul_assoc] using
      norm_ascPochhammer_add_nat_div_factorial_le (γ + 1) (k + j) m
  have hk1 := norm_ascPochhammer_add_nat_div_factorial_le (γ + β + x) j k
  have hj1 := norm_ascPochhammer_add_nat_div_factorial_le (γ + β - 1) 0 j
  have hj2 := norm_ascPochhammer_add_nat_div_factorial_le γ 0 j
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at hj1 hj2; have hCv := hCv_le (j + k)
  have halg (a b c d u v fm fk fj fjk zm zk zj : ℝ) (h : fm ≠ 0 ∧ fk ≠ 0 ∧ fj ≠ 0 ∧ fjk ≠ 0 ∧
      u ≠ 0 ∧ v ≠ 0) : (a / fm * zm) * (b / v * zk) * (c * d / (u * fj) * zj) = (a / fm) *
      (b / fk) * (c / fj) * (d / fj) * (fk * fj / fjk) * (fjk / (u * v)) * zm * zk * zj := by
    rcases h with ⟨_, _, _, _, _, _⟩; field_simp
  calc ‖cfTerm β c γ x z m k j‖
      = (P m (γ + 1 + k + j) / (m ! : ℝ)) * (P k (γ + β + x + j) / (k ! : ℝ)) *
        (P j (γ + β - 1) / (j ! : ℝ)) * (P j γ / (j ! : ℝ)) * ((k ! : ℝ) * (j ! : ℝ) /
        ((j + k)! : ℝ)) * (((j + k)! : ℝ) / P (j + k) (γ + β)) * ‖z‖ ^ m * (‖1 - c‖ * ‖z‖) ^ k *
        ‖z‖ ^ j := by
        dsimp only [cfTerm]; simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow,
          norm_neg, norm_sub_rev c 1]; rw [hsplit, mul_comm ‖z‖ ‖1 - c‖]
        exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨fne m, fne k, fne j, fne (j + k),
          by simpa only [Nat.cast_zero, add_zero] using hv_ne j 0, hv_ne k j⟩
    _ ≤ ((2 : ℝ) ^ ⌈‖γ + 1‖⌉₊ * (2 : ℝ) ^ k * (2 : ℝ) ^ j * (2 : ℝ) ^ m) * ((2 : ℝ) ^
        ⌈‖γ + β + x‖⌉₊ * (2 : ℝ) ^ j * (2 : ℝ) ^ k) * ((2 : ℝ) ^ ⌈‖γ + β - 1‖⌉₊ * (2 : ℝ) ^ j) *
        ((2 : ℝ) ^ ⌈‖γ‖⌉₊ * (2 : ℝ) ^ j) * 1 * (Cv * (2 : ℝ) ^ (j + k)) * ‖z‖ ^ m *
        (‖1 - c‖ * ‖z‖) ^ k * ‖z‖ ^ j := by gcongr
    _ = C₀ * ((2 * ‖z‖) ^ m * ((8 * ‖1 - c‖ * ‖z‖) ^ k * (32 * ‖z‖) ^ j)) := by
        dsimp only [C₀]; rw [pow_add (2 : ℝ) j k, show (8 : ℝ) = 2 * 2 * 2 by norm_num,
          show (32 : ℝ) = 2 * 2 * 2 * 2 * 2 by norm_num]; simp only [mul_pow]; ring

private lemma hasSum_cfTerm_lhs (β c γ x z : ℂ) (hc : c ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0)
    (hsum : Summable (fun p : ℕ × (ℕ × ℕ) ↦ cfTerm β c γ x z p.1 p.2.1 p.2.2)) :
    HasSum (fun n' : ℕ ↦ (c * z) ^ n' / (ascPochhammer ℂ n').eval (γ + β) * cfSum β c γ x n')
      (∑' p : ℕ × (ℕ × ℕ), cfTerm β c γ x z p.1 p.2.1 p.2.2) := by
  let eA : (Σ p : ℕ × ℕ, Fin (p.1 + 1)) ≃ ℕ × (ℕ × ℕ) := ⟨fun s ↦ (s.1.1 - s.2.1, s.1.2, s.2.1),
    fun q ↦ ⟨(q.1 + q.2.2, q.2.1), ⟨q.2.2, by omega⟩⟩, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Sigma.ext
      (Prod.ext (Nat.sub_add_cancel (by omega)) rfl) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl),
      fun ⟨_, _, _⟩ ↦ by simp⟩
  refine (hasSum_diag (f := fun a b ↦ ∑ j ∈ range (a + 1), cfTerm β c γ x z (a - j) b j)
    (((Equiv.hasSum_iff eA).mpr hsum.hasSum).sigma fun p ↦ (Fin.sum_univ_eq_sum_range (fun j ↦
      cfTerm β c γ x z (p.1 - j) p.2 j) (p.1 + 1)).symm ▸ hasSum_fintype _)).congr_fun fun n' ↦ ?_
  have fne (r : ℕ) : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hpref : (c * z) ^ n' / (ascPochhammer ℂ n').eval (γ + β) * (c⁻¹ ^ n' *
      ((ascPochhammer ℂ n').eval (γ + 1) * (ascPochhammer ℂ n').eval (γ + β) / (n' ! : ℂ))) =
      z ^ n' * ((ascPochhammer ℂ n').eval (γ + 1) / (n' ! : ℂ)) := by
    rw [mul_pow, inv_pow]; field_simp [pow_ne_zero n' hc,
      ascPochhammer_eval_ne_zero_lt (n := n') fun s _ ↦ hγβ s, fne n']
  dsimp only [cfSum]; rw [← mul_assoc, hpref, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn' := Nat.lt_succ_iff.mp (mem_range.mp hk); rw [← mul_assoc _ _ (∑ j ∈ _, _), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_; have hjkn' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  set m : ℕ := n' - k - j; have hm_eq : m + k + j = n' := by omega
  have h1 : (ascPochhammer ℂ n').eval (γ + 1) = (ascPochhammer ℂ k).eval (γ + 1) *
      (ascPochhammer ℂ j).eval (γ + 1 + k) * (ascPochhammer ℂ m).eval (γ + 1 + k + j) := by
    rw [← hm_eq, show m + k + j = k + j + m by omega, ascPochhammer_eval_add_split_c,
      ascPochhammer_eval_add_split_c, Nat.cast_add, ← add_assoc (γ + 1)]
  have h2 : (ascPochhammer ℂ k).eval (-(n' : ℂ)) * (ascPochhammer ℂ j).eval ((k : ℂ) - n') *
      (m ! : ℂ) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ j * (n' ! : ℂ) := by
    have hnk := ascPochhammer_neg_natCast_eq hkn'; rw [show n' - k = m + j by omega] at hnk
    have hnj := ascPochhammer_neg_natCast_eq (Nat.le_add_left j m)
    rw [Nat.add_sub_cancel m j, show -((m + j : ℕ) : ℂ) = (k : ℂ) - n' by
      rw [← hm_eq]; push_cast; ring] at hnj
    rw [hnk, hnj]; field_simp [fne m, fne n', fne (m + j)]
  have h3 : (ascPochhammer ℂ k).eval (γ + β) * (ascPochhammer ℂ j).eval (γ + β + k) =
      (ascPochhammer ℂ j).eval (γ + β) * (ascPochhammer ℂ k).eval (γ + β + j) := by
    rw [← ascPochhammer_eval_add_split_c, ← ascPochhammer_eval_add_split_c, add_comm k j]
  have h4 : z ^ n' * (1 - c) ^ k * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ j) =
      z ^ m * (z * (c - 1)) ^ k * (-z) ^ j := by
    rw [← hm_eq, pow_add, pow_add, mul_pow, neg_pow z j,
      show (c - 1) ^ k = (-1 : ℂ) ^ k * (1 - c) ^ k by rw [← mul_pow]; congr 1; ring]; ring
  dsimp only [cfTerm]; field_simp [fne n', fne m, fne j, ascPochhammer_eval_ne_zero_lt (n := k)
      fun i _ ↦ hγ i, ascPochhammer_eval_ne_zero_lt (n := k) fun i _ ↦ hγβ i,
    ascPochhammer_eval_ne_zero_lt (n := j) fun i _ ↦ hγβ i,
    ascPochhammer_add_nat_ne_zero (fun i _ ↦ hγ i) (by omega : j + k ≤ n'),
    ascPochhammer_add_nat_ne_zero (fun i _ ↦ hγβ i) (by omega : j + k ≤ n'),
    ascPochhammer_add_nat_ne_zero (fun i _ ↦ hγβ i) (by omega : k + j ≤ n')]
  let Q := (ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ j).eval (γ + 1 + k) *
    (ascPochhammer ℂ m).eval (γ + 1 + k + j) * (ascPochhammer ℂ k).eval (γ + β + x + j) *
    (ascPochhammer ℂ j).eval (γ + β - 1) * (ascPochhammer ℂ j).eval γ
  rw [h1]; linear_combination Q * ((ascPochhammer ℂ j).eval (γ + β) * (ascPochhammer ℂ k).eval
    (γ + β + j) * ((z ^ n' * (1 - c) ^ k) * h2 + (n' ! : ℂ) * h4) -
    (n' ! : ℂ) * z ^ m * (z * (c - 1)) ^ k * (-z) ^ j * h3)

private lemma hasSum_cfTerm_rhs (β c γ x z : ℂ) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0)
    (hzδ : ‖z‖ < min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1)))))
    (hsum : Summable (fun p : ℕ × (ℕ × ℕ) ↦ cfTerm β c γ x z p.1 p.2.1 p.2.2)) :
    (∑' p : ℕ × (ℕ × ℕ), cfTerm β c γ x z p.1 p.2.1 p.2.2) =
      (1 - c * z)⁻¹ * appellF1 1 γ (-x) (γ + β) z (z * (1 - c) / (1 - c * z)) := by
  have ⟨hz14, _, hz_x0, hcz14, hz_y0, _⟩ := small_disk_bounds hzδ
  have ⟨hz1, hcz1⟩ : ‖z‖ < 1 ∧ ‖c * z‖ < 1 := ⟨by linarith, by linarith⟩
  have h1z := Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hz1)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hz1
  let e_rev : ℕ × (ℕ × ℕ) ≃ ℕ × (ℕ × ℕ) := ⟨fun p ↦ (p.2.2, p.2.1, p.1),
    fun q ↦ (q.2.2, q.2.1, q.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB' : Summable fun q : ℕ × (ℕ × ℕ) ↦ cfTerm β c γ x z q.2.2 q.2.1 q.1 :=
    e_rev.summable_iff.mpr hsum
  have hcol (j : ℕ) := hB'.comp_injective (Prod.mk_right_injective j)
  have htsum : (∑' p : ℕ × (ℕ × ℕ), cfTerm β c γ x z p.1 p.2.1 p.2.2) =
      ∑' q : ℕ × (ℕ × ℕ), cfTerm β c γ x z q.2.2 q.2.1 q.1 :=
    (e_rev.tsum_eq fun p : ℕ × (ℕ × ℕ) ↦ cfTerm β c γ x z p.1 p.2.1 p.2.2).symm
  have hS_split : (∑' p : ℕ × (ℕ × ℕ), cfTerm β c γ x z p.1 p.2.1 p.2.2) =
      ∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, cfTerm β c γ x z m k j := by
    rw [htsum, hB'.tsum_prod' hcol]
    exact tsum_congr fun j ↦ (hcol j).tsum_prod' fun k ↦
      (hcol j).comp_injective (Prod.mk_right_injective k)
  let w := z * (c - 1) / (1 - z)
  let Jf (j : ℕ) := ((ascPochhammer ℂ j).eval (γ + β - 1) * (ascPochhammer ℂ j).eval γ /
    ((ascPochhammer ℂ j).eval (γ + β) * (j ! : ℂ))) * (z / (z - 1)) ^ j
  have hm_tsum (k j : ℕ) : ∑' m : ℕ, cfTerm β c γ x z m k j = (1 - z) ^ (-γ - 1) *
      (((ascPochhammer ℂ k).eval (γ + β + x + j) / (ascPochhammer ℂ k).eval (γ + β + j)) *
        w ^ k) * Jf j := by
    have hpow : (1 - z) ^ (-(γ + 1 + k + j)) = (1 - z) ^ (-γ - 1) * ((1 - z) ^ k)⁻¹ *
        ((1 - z) ^ j)⁻¹ := by
      rw [show -(γ + 1 + k + j) = (-γ - 1) + -(k : ℂ) + -(j : ℂ) by ring, Complex.cpow_add _ _
        h1z, Complex.cpow_add _ _ h1z, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast,
        Complex.cpow_natCast]
    dsimp only [cfTerm, Jf]; rw [tsum_mul_right, tsum_mul_right,
      (Complex.hasSum_one_sub_cpow_neg _ hz1).tsum_eq, hpow,
      ← show (z * (c - 1)) ^ k / (1 - z) ^ k = w ^ k by rw [← div_pow],
      ← show (-z) ^ j / (1 - z) ^ j = (z / (z - 1)) ^ j by
        rw [← div_pow, show -z / (1 - z) = z / (z - 1) by field_simp [hz1', h1z]; ring]]
    simp only [div_eq_mul_inv]; ring
  have hw_eq : w = z * (1 - c) / (z - 1) := by dsimp only [w]; field_simp [h1z, hz1']; ring
  have hw_norm : ‖w‖ < 1 := hw_eq ▸ hz_y0.trans (by norm_num)
  have hk_tsum (j : ℕ) : ∑' k : ℕ, ∑' m : ℕ, cfTerm β c γ x z m k j =
      ((1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1)) *
        (Jf j * ordinaryHypergeometric (γ + β - 1 + j) (-x) (γ + β + j) w) := by
    simp_rw [hm_tsum]
    have hpull : (∑' k : ℕ, (1 - z) ^ (-γ - 1) * (((ascPochhammer ℂ k).eval (γ + β + x + j) /
        (ascPochhammer ℂ k).eval (γ + β + j)) * w ^ k) * Jf j) = (1 - z) ^ (-γ - 1) * Jf j *
        ∑' k : ℕ, ordinaryHypergeometricCoefficient (γ + β + x + j) 1 (γ + β + j) k * w ^ k := by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [ordinaryHypergeometricCoefficient,
        ascPochhammer_eval_one]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    have heuler := Complex.ordinaryHypergeometric_euler_transform (γ + β + x + j) 1
      (c := γ + β + j) (fun m ↦ by simpa [add_assoc, Nat.cast_add] using hγβ (j + m)) hw_norm
    rw [show (γ + β + (j : ℂ)) - (γ + β + x + (j : ℂ)) - 1 = -x - 1 by ring,
      show (γ + β + (j : ℂ)) - (γ + β + x + (j : ℂ)) = -x by ring,
      show (γ + β + (j : ℂ)) - 1 = γ + β - 1 + (j : ℂ) by ring] at heuler
    have hcp : (1 - z) ^ (-γ - 1) * (1 - w) ^ (-x - 1) =
        (1 - z) ^ (x - γ) * (1 - c * z) ^ (-x - 1) := by
      rw [show 1 - w = (1 - c * z) * (1 - z)⁻¹ by dsimp only [w]; field_simp [h1z]; ring,
        mul_cpow_inv_of_re_pos (-x - 1) (Complex.re_one_sub_pos_of_norm_lt_one hcz1)
          (Complex.re_one_sub_pos_of_norm_lt_one hz1), show -(-x - 1) = x + 1 by ring,
        mul_left_comm ((1 - z) ^ (-γ - 1)), ← Complex.cpow_add _ _ h1z,
        show -γ - 1 + (x + 1) = x - γ by ring, mul_comm]
    rw [hpull, (hasSum_ordinaryHypergeometric (γ + β + x + j) 1 (γ + β + j) hw_norm).tsum_eq,
      heuler, ordinaryHypergeometric_symm (-x) (γ + β - 1 + j)]
    linear_combination (Jf j * ordinaryHypergeometric (γ + β - 1 + j) (-x) (γ + β + j) w) * hcp
  rw [hS_split]; simp_rw [hk_tsum, tsum_mul_left]
  rw [show (∑' j : ℕ, Jf j * ordinaryHypergeometric (γ + β - 1 + j) (-x) (γ + β + j) w) =
      appellF1 (γ + β - 1) γ (-x) (γ + β) (z / (z - 1)) (z * (1 - c) / (z - 1)) by
    rw [appellF1_eq_tsum_ordinaryHypergeometric (γ + β - 1) γ (-x) (c := γ + β)
      (fun k ↦ by simpa [add_assoc] using hγβ k) (hz_x0.trans (by norm_num))
      (hz_y0.trans (by norm_num)), hw_eq]; refine tsum_congr fun j ↦ ?_; dsimp only [Jf]; ring]
  exact pfaff_appellF1_cancel β c γ x z (fun k ↦ by simpa [add_assoc] using hγβ k) hzδ

private lemma closedForm_triple_sum_eq (β c γ x : ℂ) (hc : c ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) (n : ℕ) :
    (assocMeixner β c γ n).eval x = cfSum β c γ x n := by
  let δ' := min (min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1)))))
    (min (1 / 64) (1 / (16 * (‖1 - c‖ + 1))))
  have hδ' : 0 < δ' := by positivity
  let Rz (z : ℂ) := (1 - c * z)⁻¹ * appellF1 1 γ (-x) (γ + β) z (z * (1 - c) / (1 - c * z))
  have hBall (f : ℕ → ℂ) (hf : ∀ z, ‖z‖ < δ' →
      HasSum (fun m ↦ c ^ m / (ascPochhammer ℂ m).eval (γ + β) * f m * z ^ m) (Rz z)) :
      (n ! : ℂ) * (c ^ n / (ascPochhammer ℂ n).eval (γ + β) * f n) = iteratedDeriv n Rz 0 := by
    have hit := Complex.iteratedDeriv_powerSeries hδ' n hf (z := 0) (by simpa)
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])] at hit
    simpa [Nat.descFactorial_self] using hit.symm
  have hsum_eq := hBall (cfSum β c γ x) fun z hz ↦ by
    have hsum := (cfTerm_summable_norm β c γ x z hγβ (hz.trans_le ((min_le_right _ _).trans
      (min_le_left _ _))) (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).of_norm
    dsimp only [Rz]; rw [← hasSum_cfTerm_rhs β c γ x z hγβ (hz.trans_le (min_le_left _ _)) hsum]
    exact (hasSum_cfTerm_lhs β c γ x z hc hγ hγβ hsum).congr_fun fun m ↦ by rw [mul_pow]; ring
  have hsum_M := hBall (fun m ↦ (assocMeixner β c γ m).eval x) fun z hz ↦
    (hasSum_assocMeixner_appellF1_small β c γ x hc (fun k ↦ by simpa [add_assoc] using hγβ k)
      (hz.trans_le (min_le_left _ _))).congr_fun fun m ↦ by rw [mul_pow]; ring
  exact mul_left_cancel₀ (div_ne_zero (pow_ne_zero n hc) (ascPochhammer_eval_ne_zero_lt (n := n)
    fun s _ ↦ by simpa [add_assoc] using hγβ s)) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    n.factorial_ne_zero) (hsum_M.trans hsum_eq.symm))

private lemma continuous_eval_assocMeixner (β c x : ℂ) (n : ℕ) :
    Continuous (fun g : ℂ ↦ (assocMeixner β c g n).eval x) := by
  induction n using Nat.strongRecOn with | ind n ih => match n with
    | 0 => simp [continuous_const]
    | 1 => simp only [assocMeixner_one, eval_mul, eval_C, eval_add, eval_X]; fun_prop
    | k + 2 =>
      have hfun (g : ℂ) : (assocMeixner β c g (k + 2)).eval x = c⁻¹ * (((c - 1) * x +
          ((c + 1) * ((k : ℂ) + 1 + g) + β * c)) * (assocMeixner β c g (k + 1)).eval x -
          ((k : ℂ) + 1 + g) * ((k : ℂ) + g + β) * (assocMeixner β c g k).eval x) := by
        rw [assocMeixner_def]; simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X]
      simp_rw [hfun]; have h1 := ih (k + 1) (by omega); have h0 := ih k (by omega); fun_prop

private lemma continuous_ascPochhammer_eval (n : ℕ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (fun g ↦ (ascPochhammer ℂ n).eval (f g)) := by
  induction n with
  | zero => simp [continuous_const]
  | succ _ ih => simp_rw [ascPochhammer_succ_eval]; exact ih.mul (hf.add continuous_const)

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- **Pole-free closed-form expression for associated Meixner polynomials**:
for `c ≠ 0`, `γ + 1 + k ≠ 0` (`∀ k < n`), and `γ + β + k ≠ 0` (`∀ k < n`), holds identically
for all `x : ℂ` (without requiring `γ + β + x` to avoid nonpositive integers). -/
theorem eval_assocMeixner_eq_closedForm_poleFree (β c γ x : ℂ) (n : ℕ) (hc : c ≠ 0)
    (hγ : ∀ k < n, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k < n, γ + β + (k : ℂ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      c⁻¹ ^ n * ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) /
          (n ! : ℂ)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + β))) *
          ∑ j ∈ range (n - k + 1),
            ((ascPochhammer ℂ j).eval ((k : ℂ) - n) *
              (ascPochhammer ℂ k).eval (γ + β + x + j) *
              (ascPochhammer ℂ j).eval (γ + β - 1) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + β + k) *
              (ascPochhammer ℂ j).eval (γ + 1 + k)) := by
  change (assocMeixner β c γ n).eval x = cfSum β c γ x n
  let δ₀ := min (if γ.im < 0 then -γ.im else 1) (if γ.im + β.im < 0 then -(γ.im + β.im) else 1)
  have hδ₀ : 0 < δ₀ := lt_min (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  let path : ℝ → ℂ := fun ε ↦ γ + Complex.I * (ε : ℂ)
  have him : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₀, (path ε).im ≠ 0 ∧ (path ε + β).im ≠ 0 := fun ε hε ↦ by
    have h1 := hε.2.trans_le (min_le_left _ _); have h2 := hε.2.trans_le (min_le_right _ _)
    split_ifs at h1 <;> split_ifs at h2 <;> simp [path] <;> constructor <;> linarith [hε.1]
  have cP (m : ℕ) (a : ℂ) : ContinuousAt (fun g ↦ (ascPochhammer ℂ m).eval (g + a)) γ :=
    (continuous_ascPochhammer_eval m (continuous_id.add continuous_const)).continuousAt
  have hcont_rhs : ContinuousAt (fun g ↦ cfSum β c g x n) γ := by
    simp only [cfSum, add_assoc, sub_eq_add_neg]
    refine (continuousAt_const.mul (ContinuousAt.div ((cP n 1).mul (cP n β)) continuousAt_const
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero))).mul (continuousAt_sum _ _ γ fun k hk ↦ ?_)
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine (continuousAt_const.mul (ContinuousAt.div continuousAt_const ((cP k 1).mul (cP k β))
      (mul_ne_zero (by simpa using ascPochhammer_add_nat_ne_zero (r := k) (s := 0) hγ (by omega))
        (by simpa using ascPochhammer_add_nat_ne_zero (r := k) (s := 0) hγβ (by omega))))).mul
      (continuousAt_sum _ _ γ fun j hj ↦ ?_); have hjkn := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne1 : (ascPochhammer ℂ j).eval (γ + (β + k)) ≠ 0 := by
      simpa [add_assoc] using ascPochhammer_add_nat_ne_zero (r := j) (s := k) hγβ (by omega)
    have hne2 : (ascPochhammer ℂ j).eval (γ + (1 + k)) ≠ 0 := by
      simpa [add_assoc] using ascPochhammer_add_nat_ne_zero (r := j) (s := k) hγ (by omega)
    exact ContinuousAt.div (((continuousAt_const.mul (cP k (β + (x + j)))).mul
      (cP j (β + -1))).mul (continuous_ascPochhammer_eval j continuous_id).continuousAt)
      ((continuousAt_const.mul (cP j (β + k))).mul (cP j (1 + k)))
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero) hne1) hne2)
  have hpath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 γ) := by simpa [path] using
    ((by fun_prop : Continuous path).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (((continuous_eval_assocMeixner β c x n).continuousAt.tendsto.comp
    hpath).congr' ?_) (hcont_rhs.tendsto.comp hpath)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  exact closedForm_triple_sum_eq β c (path ε) x hc
    (fun k hk ↦ (him ε hε).1 (by simpa using congrArg Complex.im hk))
    (fun k hk ↦ (him ε hε).2 (by simpa using congrArg Complex.im hk)) n

/-- **Closed-form expression for associated Meixner polynomials in terms of terminating
`₄F₃(1)` series**: for `c ≠ 0`, `γ + 1 + k ≠ 0`, `γ + β + k ≠ 0` (`∀ k < n`), and
`γ + β + x + j ≠ 0` (`∀ j < n`). -/
theorem eval_assocMeixner_eq_terminating4F3One (β c γ x : ℂ) (n : ℕ) (hc : c ≠ 0)
    (hγ : ∀ k < n, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k < n, γ + β + (k : ℂ) ≠ 0)
    (hγβx : ∀ j < n, γ + β + x + (j : ℂ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      c⁻¹ ^ n * ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) /
          (n ! : ℂ)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ + β + x) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + β))) *
          terminating4F3One (n - k) (γ + β + x + k) (γ + β - 1) γ
            (γ + β + x) (γ + β + k) (γ + 1 + k) := by
  rw [eval_assocMeixner_eq_closedForm_poleFree β c γ x n hc hγ hγβ]; congr 1
  refine sum_congr rfl fun k hk ↦ ?_; have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [terminating4F3One_def, terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_; have hjkn := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsplit1 : (ascPochhammer ℂ k).eval (γ + β + x) * (ascPochhammer ℂ j).eval (γ + β + x + k) =
      (ascPochhammer ℂ j).eval (γ + β + x) * (ascPochhammer ℂ k).eval (γ + β + x + j) := by
    rw [← ascPochhammer_eval_add_split_c, ← ascPochhammer_eval_add_split_c, add_comm k j]
  rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
    show (-((n - k : ℕ) : ℂ)) = (k : ℂ) - n by rw [Nat.cast_sub hkn]; ring]
  field_simp [by simpa using ascPochhammer_add_nat_ne_zero hγβx (by omega : j + 0 ≤ n),
    Nat.cast_ne_zero.mpr j.factorial_ne_zero,
    by simpa using ascPochhammer_add_nat_ne_zero hγ (by omega : k + 0 ≤ n),
    by simpa using ascPochhammer_add_nat_ne_zero hγβ (by omega : k + 0 ≤ n),
    ascPochhammer_add_nat_ne_zero hγβ (by omega : j + k ≤ n),
    ascPochhammer_add_nat_ne_zero hγ (by omega : j + k ≤ n)]
  linear_combination (1 - c) ^ k * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
    (ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ j).eval (γ + β - 1) *
    (ascPochhammer ℂ j).eval γ * hsplit1.symm

/-- Real-parameter specialization of the terminating `₄F₃(1)` closed-form expression for
`assocMeixner` under `0 < c`, `0 ≤ γ`, `0 < γ + β`, and `γ + β + x + j ≠ 0` (`∀ j < n`). -/
theorem eval_assocMeixner_eq_terminating4F3One_real (β c γ x : ℝ) (n : ℕ) (hc : 0 < c)
    (hγ : 0 ≤ γ) (hγβ : 0 < γ + β) (hγβx : ∀ j < n, γ + β + x + (j : ℝ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      c⁻¹ ^ n * ((ascPochhammer ℝ n).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + β) /
          (n ! : ℝ)) *
        ∑ k ∈ range (n + 1), (1 - c) ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ + β + x) /
            ((ascPochhammer ℝ k).eval (γ + 1) * (ascPochhammer ℝ k).eval (γ + β))) *
          terminating4F3One (n - k) (γ + β + x + k) (γ + β - 1) γ
            (γ + β + x) (γ + β + k) (γ + 1 + k) := by
  refine Complex.ofReal_injective ?_; change Complex.ofRealHom _ = Complex.ofRealHom _
  simpa only [map_mul, map_div₀, map_pow, map_inv₀, map_sub, map_add, map_neg, map_one,
    map_natCast, map_sum, ← Polynomial.eval_map_apply, map_assocMeixner, ascPochhammer_map,
    map_terminating4F3One, Complex.ofRealHom_eq_coe] using
    eval_assocMeixner_eq_terminating4F3One (β : ℂ) c γ x n (by exact_mod_cast hc.ne')
      (fun k _ ↦ by exact_mod_cast (by positivity : (0 : ℝ) < γ + 1 + k).ne')
      (fun k _ ↦ by exact_mod_cast (by positivity : (0 : ℝ) < γ + β + k).ne')
      (fun j hj ↦ by exact_mod_cast hγβx j hj)

/-- Specialization of the closed-form expression at `γ = 0` recovers the classical Meixner
`₂F₁` formula (`c ≠ 0` and `β + k ≠ 0` for `k < n`). -/
theorem eval_assocMeixner_zero_param_eq_meixner_closedForm (β c x : ℂ) (n : ℕ)
    (hc : c ≠ 0) (hβ : ∀ k < n, β + (k : ℂ) ≠ 0) :
    (assocMeixner β c 0 n).eval x =
      (ascPochhammer ℂ n).eval β * ordinaryHypergeometric (-(n : ℂ)) (-x) β (1 - c⁻¹) := by
  rw [eval_assocMeixner_eq_closedForm_poleFree β c 0 x n hc (fun k _ ↦ by norm_cast; omega)
    (fun k hk ↦ by simpa using hβ k hk)]
  have hj0 (k : ℕ) : ∑ j ∈ range (n - k + 1), ((ascPochhammer ℂ j).eval ((k : ℂ) - n) *
      (ascPochhammer ℂ k).eval (0 + β + x + j) * (ascPochhammer ℂ j).eval (0 + β - 1) *
      (ascPochhammer ℂ j).eval 0) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (0 + β + k) *
      (ascPochhammer ℂ j).eval (0 + 1 + (k : ℂ))) = (ascPochhammer ℂ k).eval (β + x) := by
    rw [sum_eq_single 0 (fun j _ hj ↦ by simp [ascPochhammer_ne_zero_eval_zero ℂ hj])
      (fun h0 ↦ absurd (mem_range.mpr (Nat.zero_lt_succ _)) h0)]; simp
  simp_rw [hj0, zero_add, ascPochhammer_eval_one]
  rw [show (∑ k ∈ range (n + 1), (1 - c) ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
      ((k ! : ℂ) * (ascPochhammer ℂ k).eval β)) * (ascPochhammer ℂ k).eval (β + x)) =
      ordinaryHypergeometric (-(n : ℂ)) (β + x) β (1 - c) by
    rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
    exact sum_congr rfl fun k _ ↦ by rw [ordinaryHypergeometricCoefficient]; ring,
    show (n ! : ℂ) * (ascPochhammer ℂ n).eval β / (n ! : ℂ) = (ascPochhammer ℂ n).eval β by
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero],
    Complex.ordinaryHypergeometric_neg_natCast_pfaff_transform n (β + x) hβ (z := 1 - c)
      (fun h ↦ hc (by linear_combination -h)), show 1 - (1 - c) = c by ring, Complex.cpow_natCast,
    show β - (β + x) = -x by ring, show (1 - c) / (1 - c - 1) = 1 - c⁻¹ by field_simp [hc]; ring]
  linear_combination (ascPochhammer ℂ n).eval β * ordinaryHypergeometric (-(n : ℂ)) (-x) β
    (1 - c⁻¹) * (by rw [← mul_pow, inv_mul_cancel₀ hc, one_pow] : c⁻¹ ^ n * c ^ n = 1)

/-- Pole-free reciprocity form of the closed-form expression for associated Meixner polynomials
(`c ≠ 0`, `γ + 1 + k ≠ 0`, `γ + β + k ≠ 0` for `k < n`). -/
theorem eval_assocMeixner_eq_closedForm_reciprocity_poleFree (β c γ x : ℂ) (n : ℕ) (hc : c ≠ 0)
    (hγ : ∀ k < n, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k < n, γ + β + (k : ℂ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1), ((c - 1) / c) ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + β))) *
          ∑ j ∈ range (n - k + 1),
            ((ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ k).eval (γ - x + j) *
              (ascPochhammer ℂ j).eval (γ + β - 1) * (ascPochhammer ℂ j).eval γ) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + β + k) *
              (ascPochhammer ℂ j).eval (γ + 1 + k)) := by
  rw [eq_Rel_M_M β hc γ x n, eval_assocMeixner_eq_closedForm_poleFree β c⁻¹ γ (-β - x) n
    (inv_ne_zero hc) hγ hγβ, inv_inv, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc,
    one_pow, one_mul]
  simp only [show 1 - c⁻¹ = (c - 1) / c by field_simp [hc],
    show ∀ j : ℕ, γ + β + (-β - x) + (j : ℂ) = γ - x + (j : ℂ) by intro; ring]

/-- Reciprocity `₄F₃(1)` closed-form expression for associated Meixner polynomials in terms of
`(c - 1) / c` and `γ - x` (`c ≠ 0`, `γ + 1 + k ≠ 0`, `γ + β + k ≠ 0` for `k < n`, and
`γ - x + j ≠ 0` for `j < n`). -/
theorem eval_assocMeixner_eq_terminating4F3One_reciprocity (β c γ x : ℂ) (n : ℕ) (hc : c ≠ 0)
    (hγ : ∀ k < n, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k < n, γ + β + (k : ℂ) ≠ 0)
    (hγx : ∀ j < n, γ - x + (j : ℂ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1), ((c - 1) / c) ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + β))) *
          terminating4F3One (n - k) (γ - x + k) (γ + β - 1) γ
            (γ - x) (γ + β + k) (γ + 1 + k) := by
  rw [eq_Rel_M_M β hc γ x n, eval_assocMeixner_eq_terminating4F3One β c⁻¹ γ (-β - x) n
    (inv_ne_zero hc) hγ hγβ
    (fun j hj ↦ (show γ + β + (-β - x) + (j : ℂ) = γ - x + (j : ℂ) by ring) ▸ hγx j hj),
    inv_inv, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  simp only [show 1 - c⁻¹ = (c - 1) / c by field_simp [hc], show γ + β + (-β - x) = γ - x by ring]

end ClosedForm

end Papers.arxiv_2103_08367

end
