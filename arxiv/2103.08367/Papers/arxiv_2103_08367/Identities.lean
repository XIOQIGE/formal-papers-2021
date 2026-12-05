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
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussContiguous
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2103_08367.ClosedForm
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Associated Meixner Identities, Finite `₄F₃(1)` Sums, and Miller–Paris Special Cases

Formalization of Section 2.2 of `arXiv:2103.08367v1` under standard Lean axioms:

1. **Bilinear `₂F₁` identity (`\eqref{m_n}`) and errata**:
   `eval_assocMeixner_eq_bilin_hypergeometric`, `eval_assocMeixner_eq_bilin_hypergeometric_real`,
   `erratum_m_n_missing_beta_nonpos_pole`, and `erratum_m_n_missing_disk`.
2. **Finite `₄F₃(1)` sum (`Corollary 2.2`, `\eqref{sum_fin_4F3}`) and errata**:
   `sum_fin_4F3_poleFree`, `sum_fin_4F3`, `sum_fin_4F3_real`,
   `erratum_cor22_missing_neg_int_cond`, and `erratum_cor22_missing_disk`.
3. **Special cases and Miller–Paris reduction (`\eqref{3F2_pocha}`, unnumbered `equation*`
   displays at `main.tex:319-340`, `343-352`, `355-363`)**:
   `terminating3F2_unit_shift_eq`, `sum_fin_3F2_spec`, `terminating3F2_miller_paris`,
   `eval_assocMeixner_c_one_eq_3F2`, `eval_assocMeixner_c_one_eq_sub_pochhammer`,
   `eval_assocMeixner_c_one_eq_3F2_of_ne_one`, and `identities_nonvacuity`.
-/

public section

noncomputable section

open Finset Filter Hypergeometric Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2103_08367

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_ne_zero_lt {K : Type*} [Field K] {a : K} {n : ℕ}
    (ha : ∀ k < n, a + (k : K) ≠ 0) : (ascPochhammer K n).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, h0⟩
  exact ha k hk (by linear_combination h0)

private lemma ascPochhammer_add_nat_ne_zero {K : Type*} [Field K] {a : K} {n r s : ℕ}
    (ha : ∀ k < n, a + (k : K) ≠ 0) (hrs : r + s ≤ n) :
    (ascPochhammer K r).eval (a + s) ≠ 0 :=
  ascPochhammer_eval_ne_zero_lt fun i _ ↦ by
    rw [add_assoc, ← Nat.cast_add]; exact ha _ (by omega)

private lemma ascPochhammer_eval_add_split {K : Type*} [Field K] (a : K) (m n : ℕ) :
    (ascPochhammer K (m + n)).eval a =
      (ascPochhammer K m).eval a * (ascPochhammer K n).eval (a + m) := by
  have h1 : (X + (m : K[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ K) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_succ_left_eval {K : Type*} [Field K] (a : K) (n : ℕ) :
    (ascPochhammer K (n + 1)).eval a = a * (ascPochhammer K n).eval (a + 1) := by
  have h1 : (X + 1 : K[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ K) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [Field K] (n : ℕ) :
    (ascPochhammer K n).eval 1 = (n ! : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring

private lemma ascPochhammer_neg_natCast_div_factorial {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) :
    (ascPochhammer K k).eval (-(n : K)) / (k ! : K) = (-1 : K) ^ k * (n.choose k : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma ordinaryHypergeometric_ofReal (a b c x : ℝ) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_; simp only [smul_eq_mul]; push_cast
  have hpoch (r : ℝ) : Complex.ofReal ((ascPochhammer ℝ n).eval r) =
      (ascPochhammer ℂ n).eval (r : ℂ) := by
    change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
    rw [← eval_map_apply, ascPochhammer_map]; rfl
  rw [hpoch a, hpoch b, hpoch c]

private lemma natCast_ne_pos_div (p q : ℕ) (hq : 0 < q) (hp : ¬ q ∣ p) (n : ℕ) :
    (n : ℝ) ≠ (p : ℝ) / q := fun h ↦
  hp ⟨n, by exact_mod_cast (by field_simp [hq.ne'] at h; linarith : (p : ℝ) = q * n)⟩

private lemma not_summable_ohg_of_one_lt_norm (a b e x : ℝ)
    (habc : ∀ kn : ℕ, (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -e) (hx : 1 < ‖x‖) :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b e n * x ^ n) := by
  intro hs
  have h0 : Tendsto (fun n : ℕ ↦ ‖ordinaryHypergeometricSeries ℝ a b e n‖ * (‖x‖₊ : ℝ) ^ n)
      atTop (𝓝 0) := by
    simpa only [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm,
      coe_nnNorm, ← norm_pow, ← norm_mul, norm_zero] using hs.tendsto_atTop_zero.norm
  have hle := (ordinaryHypergeometricSeries ℝ a b e).le_radius_of_tendsto h0
  rw [ordinaryHypergeometricSeries_radius_eq_one ℝ a b e habc] at hle
  exact not_le_of_gt (by exact_mod_cast hx : (1 : ENNReal) < ‖x‖₊) hle

private lemma ohg_pos_params_ne (a b e : ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (kn : ℕ) :
    (kn : ℝ) ≠ -a ∧ (kn : ℝ) ≠ -b ∧ (kn : ℝ) ≠ -e :=
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) kn], by linarith [Nat.cast_nonneg (α := ℝ) kn],
   by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩

private lemma continuous_ascPochhammer_eval {X : Type*} [TopologicalSpace X] (k : ℕ)
    {f : X → ℂ} (hf : Continuous f) : Continuous (fun z ↦ (ascPochhammer ℂ k).eval (f z)) := by
  induction k with
  | zero => simpa using continuous_const
  | succ k ih => simp_rw [ascPochhammer_succ_eval]; exact ih.mul (hf.add continuous_const)

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

private lemma tendsto_range_sum {α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (m : ℕ) {f : ℕ → α → β} {g : ℕ → β}
    (hf : ∀ i < m, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ range m, f i x) l (𝓝 (∑ i ∈ range m, g i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [sum_range_succ]; exact (ih fun i hi ↦ hf i (by omega)).add (hf m (Nat.lt_succ_self m))

private lemma eventually_nhdsWithin_all_add_sub_ne_zero (c : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, c + (ε : ℂ) + k ≠ 0 ∧ c - (ε : ℂ) + k ≠ 0 := by
  let K : ℕ := ⌈‖c‖⌉₊ + 2
  let δk : ℕ → ℝ := fun k ↦ if (c + k).re = 0 then 1 else |(c + k).re|
  let δ : ℝ := min 1 ((range K).inf' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ δk)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by
    dsimp only [δk]; split_ifs with h <;> [linarith; exact abs_pos.mpr h])
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε_ball hε_pos
  rw [Set.mem_Ioi] at hε_pos
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le] at hε_ball
  intro k
  have check_sign (s : ℝ) (hs : s = ε ∨ s = -ε) : (c + (s : ℂ) + k).re ≠ 0 := by
    rw [add_right_comm, Complex.add_re, Complex.ofReal_re]
    by_cases hk : k < K
    · have hεk := lt_of_lt_of_le hε_ball
        ((min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hk)))
      dsimp only [δk] at hεk; split_ifs at hεk with hzr
      · rw [hzr, zero_add]; rcases hs with rfl | rfl <;> linarith
      · rcases hs with rfl | rfl <;> rcases abs_cases (c + k).re with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · have h1 : -c.re ≤ ‖c‖ := (neg_le_abs c.re).trans (Complex.abs_re_le_norm c)
      have h2 : ‖c‖ ≤ (⌈‖c‖⌉₊ : ℝ) := Nat.le_ceil ‖c‖
      have hk_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hk)
      have hre_gt : 1 < (c + k).re := by
        rw [Complex.add_re, Complex.natCast_re]; push_cast [K] at *; linarith
      have hε1 : ε < 1 := hε_ball.trans_le (min_le_left _ _)
      rcases hs with rfl | rfl <;> linarith
  exact ⟨fun h ↦ check_sign ε (.inl rfl) (by rw [h, Complex.zero_re]),
    fun h ↦ check_sign (-ε) (.inr rfl) (by simpa [sub_eq_add_neg] using congrArg Complex.re h)⟩

private lemma norm_ascPochhammer_le_real (a : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (ascPochhammer ℝ k).eval ‖a‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih (by simpa [Complex.norm_natCast] using norm_add_le a (k : ℂ))
      (norm_nonneg _) (ascPochhammer_eval_nonneg (norm_nonneg a) k)

private lemma summable_ohg_term (a b c z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ ordinaryHypergeometricCoefficient a b c k * z ^ k) := by
  have hrad : (‖z‖₊ : ENNReal) < (ordinaryHypergeometricSeries ℂ a b c).radius :=
    lt_of_lt_of_le (by exact_mod_cast hz : (‖z‖₊ : ENNReal) < 1)
      (TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝔸 := ℂ) a b c)
  refine ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_mul_pow hrad).of_norm_bounded
    fun k ↦ ?_
  rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul,
    norm_pow]

private lemma tendsto_ordinaryHypergeometric_param_c (a b c z : ℂ)
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hz : ‖z‖ < 1) :
    Tendsto (fun ε : ℝ ↦ ordinaryHypergeometric a b (c + (ε : ℂ)) z)
      (𝓝[>] 0) (𝓝 (ordinaryHypergeometric a b c z)) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  let M : ℕ := ⌈‖c‖⌉₊ + 2
  let d : ℝ := min 1 ((range M).inf' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ fun m ↦ ‖c + (m : ℂ)‖)
  have hd0 : 0 < d := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun m _ ↦
    norm_pos_iff.mpr (hc m))
  have hd_le (m : ℕ) (hm : m < M) : d ≤ ‖c + (m : ℂ)‖ :=
    (min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hm))
  let C_M : ℝ := (ascPochhammer ℝ M).eval ‖a‖ * (ascPochhammer ℝ M).eval ‖b‖ / (d / 2) ^ M *
    ‖z‖ ^ M
  let bound (r : ℕ) : ℝ :=
    C_M * ‖ordinaryHypergeometricCoefficient (‖a‖ + M) (‖b‖ + M) 1 r‖ * ‖z‖ ^ r
  have hterm (k : ℕ) : Tendsto (fun ε : ℝ ↦
      ordinaryHypergeometricCoefficient a b (c + (ε : ℂ)) k * z ^ k) (𝓝[>] 0)
      (𝓝 (ordinaryHypergeometricCoefficient a b c k * z ^ k)) := by
    have hpoch := ((continuous_ascPochhammer_eval k
      (Continuous.const_add Complex.continuous_ofReal c)).continuousAt (x := 0)).tendsto
    have hne : (ascPochhammer ℂ k).eval (c + ((0 : ℝ) : ℂ)) ≠ 0 := by
      simpa using ascPochhammer_eval_ne_zero_lt fun i _ ↦ hc i
    simpa [ordinaryHypergeometricCoefficient] using ((tendsto_const_nhds.mul
      ((hpoch.inv₀ hne).mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r : ℕ,
      ‖ordinaryHypergeometricCoefficient a b (c + (ε : ℂ)) (r + M) * z ^ (r + M)‖ ≤
        bound r := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hd0 two_pos))] with ε hε_ball hε_pos
    rw [Set.mem_Ioi] at hε_pos
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le] at hε_ball
    have hε12 : ε < 1 / 2 := hε_ball.trans_le (min_le_left _ _)
    have hεd2 : ε < d / 2 := hε_ball.trans_le (min_le_right _ _)
    have hc_pow : (d / 2) ^ M ≤ ‖(ascPochhammer ℂ M).eval (c + (ε : ℂ))‖ := by
      have hstep (k : ℕ) (hk : k ≤ M) :
          (d / 2) ^ k ≤ ‖(ascPochhammer ℂ k).eval (c + (ε : ℂ))‖ := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [ascPochhammer_succ_eval, norm_mul, pow_succ]
          have h1 := norm_sub_norm_le (c + (m : ℂ)) (-(ε : ℂ))
          rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
            ← add_right_comm] at h1
          exact mul_le_mul (ih (by omega)) (by linarith [hd_le m (by omega)])
            (by positivity) (norm_nonneg _)
      exact hstep M le_rfl
    have hc_M (r : ℕ) : (d / 2) ^ M * (r ! : ℝ) ≤
        ‖(ascPochhammer ℂ (r + M)).eval (c + (ε : ℂ))‖ := by
      rw [Nat.add_comm r M, ascPochhammer_eval_add_split, norm_mul]
      refine mul_le_mul hc_pow ?_ (by positivity) (norm_nonneg _)
      induction r with
      | zero => simp
      | succ r ih =>
        rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul,
          mul_comm ((r + 1 : ℕ) : ℝ)]
        have hm1 : ((r + 1 : ℕ) : ℝ) ≤ ‖c + (ε : ℂ) + M + r‖ := by
          have hrev := norm_sub_norm_le ((M + r : ℕ) : ℂ) (-(c + (ε : ℂ)))
          rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add] at hrev
          have hce : ‖c + (ε : ℂ)‖ ≤ ‖c‖ + 1 / 2 := (norm_add_le _ _).trans
            (by rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; linarith)
          have hceil : ‖c‖ ≤ (⌈‖c‖⌉₊ : ℝ) := Nat.le_ceil _
          have hnorm : ‖c + (ε : ℂ) + M + r‖ = ‖((M + r : ℕ) : ℂ) + (c + (ε : ℂ))‖ := by
            congr 1; push_cast; ring
          rw [hnorm]; push_cast [M] at hrev ⊢; linarith
        exact mul_le_mul ih hm1 (by positivity) (norm_nonneg _)
    intro r
    have ha_M := ascPochhammer_eval_nonneg (norm_nonneg a) M
    have hb_M := ascPochhammer_eval_nonneg (norm_nonneg b) M
    have ha_r := ascPochhammer_eval_nonneg (by positivity : 0 ≤ ‖a‖ + M) r
    have hb_r := ascPochhammer_eval_nonneg (by positivity : 0 ≤ ‖b‖ + M) r
    have hcoeff : ‖ordinaryHypergeometricCoefficient (‖a‖ + M) (‖b‖ + M) 1 r‖ =
        (ascPochhammer ℝ r).eval (‖a‖ + M) * (ascPochhammer ℝ r).eval (‖b‖ + M) /
          (r ! : ℝ) ^ 2 := by
      rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_eq_factorial r,
        Real.norm_of_nonneg (by positivity)]; ring
    have hnum : ‖(ascPochhammer ℂ (r + M)).eval a‖ * ‖(ascPochhammer ℂ (r + M)).eval b‖ ≤
        (ascPochhammer ℝ M).eval ‖a‖ * (ascPochhammer ℝ M).eval ‖b‖ *
          ((ascPochhammer ℝ r).eval (‖a‖ + M) * (ascPochhammer ℝ r).eval (‖b‖ + M)) := by
      calc _ ≤ (ascPochhammer ℝ (r + M)).eval ‖a‖ * (ascPochhammer ℝ (r + M)).eval ‖b‖ :=
            mul_le_mul (norm_ascPochhammer_le_real a _) (norm_ascPochhammer_le_real b _)
              (norm_nonneg _) (ascPochhammer_eval_nonneg (norm_nonneg a) _)
        _ = _ := by
            rw [Nat.add_comm r M, ascPochhammer_eval_add_split ‖a‖ M r,
              ascPochhammer_eval_add_split ‖b‖ M r]; ring
    have hden : (d / 2) ^ M * (r ! : ℝ) ^ 2 ≤
        ((r + M)! : ℝ) * ‖(ascPochhammer ℂ (r + M)).eval (c + (ε : ℂ))‖ :=
      calc (d / 2) ^ M * (r ! : ℝ) ^ 2 = (r ! : ℝ) * ((d / 2) ^ M * (r ! : ℝ)) := by ring
        _ ≤ ((r + M)! : ℝ) * ‖(ascPochhammer ℂ (r + M)).eval (c + (ε : ℂ))‖ :=
            mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_add_right r M)) (hc_M r)
              (by positivity) (Nat.cast_nonneg _)
    dsimp only [bound]
    rw [hcoeff, ordinaryHypergeometricCoefficient, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_inv, norm_inv, Complex.norm_natCast, norm_pow, pow_add]
    calc (((r + M)! : ℝ)⁻¹ * ‖(ascPochhammer ℂ (r + M)).eval a‖ *
            ‖(ascPochhammer ℂ (r + M)).eval b‖ *
            ‖(ascPochhammer ℂ (r + M)).eval (c + (ε : ℂ))‖⁻¹) * (‖z‖ ^ r * ‖z‖ ^ M)
        = (‖(ascPochhammer ℂ (r + M)).eval a‖ * ‖(ascPochhammer ℂ (r + M)).eval b‖) /
            (((r + M)! : ℝ) * ‖(ascPochhammer ℂ (r + M)).eval (c + (ε : ℂ))‖) *
            (‖z‖ ^ M * ‖z‖ ^ r) := by ring
      _ ≤ ((ascPochhammer ℝ M).eval ‖a‖ * (ascPochhammer ℝ M).eval ‖b‖ *
            ((ascPochhammer ℝ r).eval (‖a‖ + M) * (ascPochhammer ℝ r).eval (‖b‖ + M))) /
            ((d / 2) ^ M * (r ! : ℝ) ^ 2) * (‖z‖ ^ M * ‖z‖ ^ r) := by gcongr
      _ = C_M * ((ascPochhammer ℝ r).eval (‖a‖ + M) * (ascPochhammer ℝ r).eval (‖b‖ + M) /
            (r ! : ℝ) ^ 2) * ‖z‖ ^ r := by dsimp only [C_M]; ring
  have hbound_sum : Summable bound := by
    have hrad : (ordinaryHypergeometricSeries ℝ (‖a‖ + M) (‖b‖ + M) 1).radius = 1 :=
      ordinaryHypergeometricSeries_radius_eq_one ℝ (‖a‖ + M) (‖b‖ + M) 1 fun kn ↦
        ⟨by intro h; have : 0 < ‖a‖ + (M : ℝ) := by dsimp [M]; positivity
            linarith [Nat.cast_nonneg (α := ℝ) kn],
         by intro h; have : 0 < ‖b‖ + (M : ℝ) := by dsimp [M]; positivity
            linarith [Nat.cast_nonneg (α := ℝ) kn],
         by intro h; linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
    refine (((ordinaryHypergeometricSeries ℝ (‖a‖ + M) (‖b‖ + M) 1).summable_norm_mul_pow
      (r := ‖z‖₊) (by rw [hrad]; exact_mod_cast hz)).mul_left C_M).congr fun r ↦ ?_
    simp only [bound, ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm,
      coe_nnNorm]; ring
  have hhead : Tendsto (fun ε : ℝ ↦ ∑ k ∈ range M,
      ordinaryHypergeometricCoefficient a b (c + (ε : ℂ)) k * z ^ k) (𝓝[>] 0)
      (𝓝 (∑ k ∈ range M, ordinaryHypergeometricCoefficient a b c k * z ^ k)) :=
    tendsto_range_sum M fun k _ ↦ hterm k
  have htail := tendsto_tsum_of_dominated_convergence hbound_sum (fun r ↦ hterm (r + M)) hdom
  have hcomb := hhead.add htail
  rw [(summable_ohg_term a b c z hz).sum_add_tsum_nat_add M] at hcomb
  simp only [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
  exact hcomb.congr fun ε ↦ (summable_ohg_term a b (c + (ε : ℂ)) z hz).sum_add_tsum_nat_add M

/-! ### Section 1: Bilinear `₂F₁` Identity `\eqref{m_n}` (`(2.15)`) and Errata -/

section BilinearIdentity

private lemma bilin_branch1_rec (β c γ x : ℂ) (hc : c ≠ 0) (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    (hc_disk : ‖(c - 1) / c‖ < 1) (n : ℕ) :
    let g₁ (k : ℕ) := (ascPochhammer ℂ k).eval (γ + β - 1) *
      ordinaryHypergeometric (-x) (1 - (k : ℂ) - γ) β ((c - 1) / c)
    c * g₁ (n + 2) - ((c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c) * g₁ (n + 1) +
      ((n : ℂ) + γ) * ((n : ℂ) + γ + β - 1) * g₁ n = 0 := by
  intro g₁
  have hcont := ordinaryHypergeometric_contiguous_b (-x) (-(n : ℂ) - γ) (e := β)
    (z := (c - 1) / c) hβ hc_disk
  rw [show 1 - (c - 1) / c = c⁻¹ by field_simp [hc]; ring] at hcont
  have hpow1 : (ascPochhammer ℂ (n + 2)).eval (γ + β - 1) =
      (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) * ((n : ℂ) + γ + β) := by
    rw [ascPochhammer_succ_eval]; push_cast; ring
  have hpow0 : (ascPochhammer ℂ (n + 1)).eval (γ + β - 1) =
      (ascPochhammer ℂ n).eval (γ + β - 1) * ((n : ℂ) + γ + β - 1) := by
    rw [ascPochhammer_succ_eval]; ring
  have hmid : c * (β - 2 * (-(n : ℂ) - γ) - (-x - (-(n : ℂ) - γ)) * ((c - 1) / c)) =
      (c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c := by field_simp [hc]; ring
  dsimp only [g₁]
  rw [show 1 - ((n + 2 : ℕ) : ℂ) - γ = -(n : ℂ) - γ - 1 by push_cast; ring,
    show 1 - ((n + 1 : ℕ) : ℂ) - γ = -(n : ℂ) - γ by push_cast; ring,
    show 1 - (n : ℂ) - γ = -(n : ℂ) - γ + 1 by ring, hpow1]
  linear_combination (-c * (ascPochhammer ℂ (n + 1)).eval (γ + β - 1)) * hcont +
    ((ascPochhammer ℂ (n + 1)).eval (γ + β - 1) *
      ordinaryHypergeometric (-x) (-(n : ℂ) - γ) β ((c - 1) / c)) * hmid -
    ((n : ℂ) + γ) * ordinaryHypergeometric (-x) (-(n : ℂ) - γ + 1) β ((c - 1) / c) *
      ((ascPochhammer ℂ (n + 1)).eval (γ + β - 1) * mul_inv_cancel₀ hc + hpow0)

private lemma bilin_branch2_rec (β c γ x : ℂ) (hc : c ≠ 0) (h2β : ∀ k : ℕ, 2 - β + (k : ℂ) ≠ 0)
    (hc_disk : ‖(c - 1) / c‖ < 1) (n : ℕ) :
    let g₂ (k : ℕ) := (ascPochhammer ℂ k).eval γ *
      ordinaryHypergeometric (1 - β - x) (2 - (k : ℂ) - γ - β) (2 - β) ((c - 1) / c)
    c * g₂ (n + 2) - ((c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c) * g₂ (n + 1) +
      ((n : ℂ) + γ) * ((n : ℂ) + γ + β - 1) * g₂ n = 0 := by
  intro g₂
  have hcont := ordinaryHypergeometric_contiguous_b (1 - β - x) (-(n : ℂ) - γ - β + 1)
    (e := 2 - β) (z := (c - 1) / c) h2β hc_disk
  rw [show 1 - (c - 1) / c = c⁻¹ by field_simp [hc]; ring] at hcont
  have hpow1 : (ascPochhammer ℂ (n + 2)).eval γ =
      (ascPochhammer ℂ (n + 1)).eval γ * ((n : ℂ) + γ + 1) := by
    rw [ascPochhammer_succ_eval]; push_cast; ring
  have hpow0 : (ascPochhammer ℂ (n + 1)).eval γ =
      (ascPochhammer ℂ n).eval γ * ((n : ℂ) + γ) := by rw [ascPochhammer_succ_eval]; ring
  have hmid : c * ((2 - β) - 2 * (-(n : ℂ) - γ - β + 1) -
      ((1 - β - x) - (-(n : ℂ) - γ - β + 1)) * ((c - 1) / c)) =
      (c - 1) * x + (c + 1) * ((n : ℂ) + γ) + β * c := by field_simp [hc]; ring
  dsimp only [g₂]
  rw [show 2 - ((n + 2 : ℕ) : ℂ) - γ - β = -(n : ℂ) - γ - β + 1 - 1 by push_cast; ring,
    show 2 - ((n + 1 : ℕ) : ℂ) - γ - β = -(n : ℂ) - γ - β + 1 by push_cast; ring,
    show 2 - (n : ℂ) - γ - β = -(n : ℂ) - γ - β + 1 + 1 by ring, hpow1]
  linear_combination (-c * (ascPochhammer ℂ (n + 1)).eval γ) * hcont +
    ((ascPochhammer ℂ (n + 1)).eval γ *
      ordinaryHypergeometric (1 - β - x) (-(n : ℂ) - γ - β + 1) (2 - β) ((c - 1) / c)) * hmid -
    ((n : ℂ) + γ + β - 1) *
      ordinaryHypergeometric (1 - β - x) (-(n : ℂ) - γ - β + 1 + 1) (2 - β) ((c - 1) / c) *
      ((ascPochhammer ℂ (n + 1)).eval γ * mul_inv_cancel₀ hc + hpow0)

/-- **Bilinear `₂F₁` identity (`\eqref{m_n}`, `(2.15)`)** for associated Meixner polynomials:
for `c ≠ 0`, `‖(c - 1) / c‖ < 1`, `β ≠ 1`, `β + k ≠ 0`, and `2 - β + k ≠ 0` (`∀ k : ℕ`). -/
theorem eval_assocMeixner_eq_bilin_hypergeometric (β c γ x : ℂ) (n : ℕ) (hc : c ≠ 0)
    (hc_disk : ‖(c - 1) / c‖ < 1) (hβ1 : β ≠ 1) (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    (h2β : ∀ k : ℕ, 2 - β + (k : ℂ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      (β - 1)⁻¹ *
        ((ascPochhammer ℂ (n + 1)).eval (γ + β - 1) *
          ordinaryHypergeometric (x + 1) γ (2 - β) ((c - 1) / c) *
          ordinaryHypergeometric (-x) (-(n : ℂ) - γ) β ((c - 1) / c) -
        (ascPochhammer ℂ (n + 1)).eval γ *
          ordinaryHypergeometric (x + β) (γ + β - 1) β ((c - 1) / c) *
          ordinaryHypergeometric (1 - β - x) (-(n : ℂ) - γ - β + 1) (2 - β)
            ((c - 1) / c)) := by
  let z := (c - 1) / c
  let C₁ := ordinaryHypergeometric (x + 1) γ (2 - β) z
  let C₂ := ordinaryHypergeometric (x + β) (γ + β - 1) β z
  let g₁ (k : ℕ) := (ascPochhammer ℂ k).eval (γ + β - 1) *
    ordinaryHypergeometric (-x) (1 - (k : ℂ) - γ) β z
  let g₂ (k : ℕ) := (ascPochhammer ℂ k).eval γ *
    ordinaryHypergeometric (1 - β - x) (2 - (k : ℂ) - γ - β) (2 - β) z
  let f (k : ℕ) := (β - 1)⁻¹ * (C₁ * g₁ (k + 1) - C₂ * g₂ (k + 1))
  have hz1 : 1 - z ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.slitPlane_one_sub_of_norm_lt_one hc_disk)
  have hu0 : C₁ * g₁ 0 - C₂ * g₂ 0 = 0 := by
    have he1 := Complex.ordinaryHypergeometric_euler_transform (x + 1) γ h2β hc_disk
    have he2 := Complex.ordinaryHypergeometric_euler_transform (-x) (1 - γ) hβ hc_disk
    rw [show 2 - β - (x + 1) - γ = 1 - β - x - γ by ring,
      show 2 - β - (x + 1) = 1 - β - x by ring, show 2 - β - γ = 2 - γ - β by ring] at he1
    rw [show β - (-x) - (1 - γ) = β + x + γ - 1 by ring,
      show β - (-x) = x + β by ring, show β - (1 - γ) = γ + β - 1 by ring] at he2
    have hcp : (1 - z) ^ (1 - β - x - γ) * (1 - z) ^ (β + x + γ - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hz1, show 1 - β - x - γ + (β + x + γ - 1) = 0 by ring,
        Complex.cpow_zero]
    dsimp only [C₁, g₁, C₂, g₂]
    simp only [ascPochhammer_zero, eval_one, one_mul, Nat.cast_zero, sub_zero]
    rw [he1, he2]; dsimp only [z] at hcp ⊢
    linear_combination C₂ * ordinaryHypergeometric (1 - β - x) (2 - γ - β) (2 - β) z * hcp
  have hf0 : f 0 = 1 := by
    have he2 := Complex.ordinaryHypergeometric_euler_transform (x + β) (γ + β - 1) hβ hc_disk
    have he4 := Complex.ordinaryHypergeometric_euler_transform
      (1 - β - x) (1 - γ - β) h2β hc_disk
    rw [show β - (x + β) - (γ + β - 1) = 1 - β - x - γ by ring,
      show β - (x + β) = -x by ring, show β - (γ + β - 1) = 1 - γ by ring] at he2
    rw [show 2 - β - (1 - β - x) - (1 - γ - β) = β + x + γ by ring,
      show 2 - β - (1 - β - x) = x + 1 by ring,
      show 2 - β - (1 - γ - β) = γ + 1 by ring] at he4
    have hcp : (1 - z) ^ (1 - β - x - γ) * (1 - z) ^ (β + x + γ) = 1 - z := by
      rw [← Complex.cpow_add _ _ hz1, show 1 - β - x - γ + (β + x + γ) = 1 by ring,
        Complex.cpow_one]
    have hwr := ordinaryHypergeometric_wronskian_shift_b (x + 1) γ h2β
      (by simpa [sub_sub_cancel] using hβ) hc_disk
    rw [show γ - (2 - β) + 1 = γ + β - 1 by ring, show 1 - (x + 1) = -x by ring,
      show 2 - (2 - β) = β by ring, show 1 - (2 - β) = β - 1 by ring] at hwr
    have hnum : C₁ * g₁ 1 - C₂ * g₂ 1 = β - 1 := by
      dsimp only [C₁, g₁, C₂, g₂]; simp only [ascPochhammer_one, eval_X, Nat.cast_one]
      rw [show 1 - (1 : ℂ) - γ = -γ by ring, show 2 - (1 : ℂ) - γ - β = 1 - γ - β by ring,
        he2, he4]; dsimp only [z] at hcp ⊢
      linear_combination hwr - γ * ordinaryHypergeometric (x + 1) (γ + 1) (2 - β) z *
        ordinaryHypergeometric (-x) (1 - γ) β z * hcp
    dsimp only [f]; rw [hnum, inv_mul_cancel₀ (sub_ne_zero.mpr hβ1)]
  have hrec : ∀ m : ℕ, c * f (m + 1) - ((c - 1) * x + (c + 1) * ((m : ℂ) + γ) + β * c) * f m +
      (if m = 0 then 0 else ((m : ℂ) + γ) * ((m : ℂ) + γ + β - 1) * f (m - 1)) = 0 := by
    intro m; rcases m with _ | m
    · have hb1 := bilin_branch1_rec β c γ x hc hβ hc_disk 0
      have hb2 := bilin_branch2_rec β c γ x hc h2β hc_disk 0
      dsimp only [f, C₁, C₂, g₁, g₂, z] at hu0 ⊢
      simp only [Nat.cast_zero, zero_add, ↓reduceIte, sub_zero] at hb1 hb2 hu0 ⊢
      linear_combination (β - 1)⁻¹ * (C₁ * hb1 - C₂ * hb2 - γ * (γ + β - 1) * hu0)
    · have hb1 := bilin_branch1_rec β c γ x hc hβ hc_disk (m + 1)
      have hb2 := bilin_branch2_rec β c γ x hc h2β hc_disk (m + 1)
      dsimp only [f, C₁, C₂, g₁, g₂, z]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show m + 1 + 1 + 1 = m + 1 + 2 by omega] at hb1 hb2 ⊢
      linear_combination (β - 1)⁻¹ * (C₁ * hb1 - C₂ * hb2)
  have heq := eq_mul_eval_assocMeixner_of_recurrence β hc γ x f hrec n
  rw [hf0, one_mul] at heq; dsimp only [f, C₁, C₂, g₁, g₂, z] at heq; rw [← heq]
  simp only [Nat.cast_add, Nat.cast_one, show 1 - ((n : ℂ) + 1) - γ = -(n : ℂ) - γ by ring,
    show 2 - ((n : ℂ) + 1) - γ - β = -(n : ℂ) - γ - β + 1 by ring]; ring

/-- Real-parameter specialization of `\eqref{m_n}` (`(2.15)`) for `1 / 2 < c`, `β ≠ 1`,
`β + k ≠ 0`, and `2 - β + k ≠ 0` (`∀ k : ℕ`). -/
theorem eval_assocMeixner_eq_bilin_hypergeometric_real (β c γ x : ℝ) (n : ℕ) (hc : 1 / 2 < c)
    (hβ1 : β ≠ 1) (hβ : ∀ k : ℕ, β + (k : ℝ) ≠ 0) (h2β : ∀ k : ℕ, 2 - β + (k : ℝ) ≠ 0) :
    (assocMeixner β c γ n).eval x =
      (β - 1)⁻¹ *
        ((ascPochhammer ℝ (n + 1)).eval (γ + β - 1) *
          ordinaryHypergeometric (x + 1) γ (2 - β) ((c - 1) / c) *
          ordinaryHypergeometric (-x) (-(n : ℝ) - γ) β ((c - 1) / c) -
        (ascPochhammer ℝ (n + 1)).eval γ *
          ordinaryHypergeometric (x + β) (γ + β - 1) β ((c - 1) / c) *
          ordinaryHypergeometric (1 - β - x) (-(n : ℝ) - γ - β + 1) (2 - β)
            ((c - 1) / c)) := by
  have hc_disk : ‖(((c : ℂ) - 1) / c)‖ < 1 := by
    rw [show (((c : ℂ) - 1) / c) = (((c - 1) / c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < c), div_lt_one (by linarith),
      abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine Complex.ofReal_injective ?_; change Complex.ofRealHom _ = Complex.ofRealHom _
  have hC := eval_assocMeixner_eq_bilin_hypergeometric (β : ℂ) c γ x n
    (by exact_mod_cast (by linarith : c ≠ 0)) hc_disk (by exact_mod_cast hβ1)
    (fun k ↦ by exact_mod_cast hβ k) (fun k ↦ by exact_mod_cast h2β k)
  simpa only [map_mul, map_div₀, map_sub, map_add, map_neg, map_inv₀, map_one, map_natCast,
    ← eval_map_apply, map_assocMeixner, ascPochhammer_map, Complex.ofRealHom_eq_coe,
    ← ordinaryHypergeometric_ofReal, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using hC

/-- **Erratum for `\eqref{m_n}` (`main.tex:265-266`) — missing `β ∉ {0, -1, -2, ...}` pole guard**:
at `γ = 2, β = 0, c = 2, x = 2, n = 1`, all paper restrictions hold, yet `β = 0` produces a
genuine non-removable pole (`(0)_1 = 0` in the `₂F₁` denominators while the `k = 1` numerator
factors `(-x)(-n - γ)` and `(x + β)(γ + β - 1)` are nonzero). -/
theorem erratum_m_n_missing_beta_nonpos_pole :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 + 0 ∧ (2 : ℝ) + 0 ≠ 1 ∧ (∀ k : ℕ, (0 : ℝ) ≠ (k : ℝ) + 1) ∧
      (0 : ℝ) < 2 ∧ (2 : ℝ) ≠ 1 ∧ |((2 : ℝ) - 1) / 2| < 1 ∧
      (ascPochhammer ℝ 1).eval (0 : ℝ) = 0 ∧
      ((-2 : ℝ) * (-(1 : ℝ) - 2) ≠ 0 ∧ ((2 : ℝ) + 0) * ((2 : ℝ) + 0 - 1) ≠ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ by positivity, by norm_num, by norm_num,
    by norm_num, by simp, ⟨by norm_num, by norm_num⟩⟩

/-- **Erratum for `\eqref{m_n}` (`main.tex:264-266`) — missing `|(c - 1) / c| < 1` convergence
domain**: at `c = 1 / 3, β = 3 / 4, γ = 3 / 2, x = 1 / 8, n = 0`, all paper restrictions hold,
yet all four `₂F₁` series fail to converge (`¬ Summable`). -/
theorem erratum_m_n_missing_disk :
    (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 3 / 2 + 3 / 4 ∧ (3 / 2 : ℝ) + 3 / 4 ≠ 1 ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ≠ (k : ℝ) + 1) ∧
      (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) ≠ 1 ∧ ((1 / 3 : ℝ) - 1) / (1 / 3 : ℝ) = -2 ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient ((1 / 8 : ℝ) + 1) (3 / 2) (2 - 3 / 4) k * (-2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (-(1 / 8 : ℝ)) (-(0 : ℝ) - 3 / 2) (3 / 4) k *
          (-2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient ((1 / 8 : ℝ) + 3 / 4) ((3 / 2 : ℝ) + 3 / 4 - 1)
          (3 / 4) k * (-2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (1 - 3 / 4 - (1 / 8 : ℝ)) (-(0 : ℝ) - 3 / 2 - 3 / 4 + 1)
          (2 - 3 / 4) k * (-2 : ℝ) ^ k) := by
  have h1 := ohg_pos_params_ne ((1 / 8 : ℝ) + 1) (3 / 2) (2 - 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ n : ℕ, (n : ℝ) ≠ -(-(1 / 8 : ℝ)) ∧ (n : ℝ) ≠ -(-(0 : ℝ) - 3 / 2) ∧
      (n : ℝ) ≠ -(3 / 4 : ℝ) := fun n ↦
    ⟨by simpa using natCast_ne_pos_div 1 8 (by norm_num) (by decide) n,
     by simpa using natCast_ne_pos_div 3 2 (by norm_num) (by decide) n, by intro h; linarith⟩
  have h3 := ohg_pos_params_ne ((1 / 8 : ℝ) + 3 / 4) ((3 / 2 : ℝ) + 3 / 4 - 1) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 : ∀ n : ℕ, (n : ℝ) ≠ -(1 - 3 / 4 - (1 / 8 : ℝ)) ∧
      (n : ℝ) ≠ -(-(0 : ℝ) - 3 / 2 - 3 / 4 + 1) ∧ (n : ℝ) ≠ -(2 - 3 / 4 : ℝ) := fun n ↦
    ⟨by intro h; linarith,
     by rw [show -(-(0 : ℝ) - 3 / 2 - 3 / 4 + 1) = 5 / 4 by norm_num]
        exact natCast_ne_pos_div 5 4 (by norm_num) (by decide) n,
     by intro h; linarith⟩
  have hx : 1 < ‖(-2 : ℝ)‖ := by norm_num
  have hc : ((1 / 3 : ℝ) - 1) / (1 / 3 : ℝ) = -2 := by norm_num
  exact ⟨by norm_num, by norm_num, by norm_num,
    fun k h ↦ by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith,
    by norm_num, by norm_num, hc,
    not_summable_ohg_of_one_lt_norm _ _ _ _ h1 hx, not_summable_ohg_of_one_lt_norm _ _ _ _ h2 hx,
    not_summable_ohg_of_one_lt_norm _ _ _ _ h3 hx, not_summable_ohg_of_one_lt_norm _ _ _ _ h4 hx⟩

end BilinearIdentity

/-! ### Section 2: Corollary 2.2 `\eqref{sum_fin_4F3}` (`(2.16)`) and Errata -/

section SumFin4F3

/-- **Pole-free finite `₄F₃(1)` sum formula (`Corollary 2.2`, `\eqref{sum_fin_4F3}`)** on `‖t‖ < 1`,
without requiring `a + y + j ≠ 0`. -/
theorem sum_fin_4F3_poleFree (a b y t : ℂ) (n : ℕ) (ht : ‖t‖ < 1) (hba : b ≠ a)
    (hab_pos : ∀ k : ℕ, a - b + 1 + (k : ℂ) ≠ 0)
    (hba_pos : ∀ k : ℕ, b - a + 1 + (k : ℂ) ≠ 0)
    (ha : ∀ k < n, a + 1 + (k : ℂ) ≠ 0) (hb : ∀ k < n, b + 1 + (k : ℂ) ≠ 0) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
          ((ascPochhammer ℂ k).eval (a + 1) * (ascPochhammer ℂ k).eval (b + 1))) *
        ∑ j ∈ range (n - k + 1),
          ((ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ k).eval (a + y + j) *
            (ascPochhammer ℂ j).eval a * (ascPochhammer ℂ j).eval b) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (a + 1 + k) *
            (ascPochhammer ℂ j).eval (b + 1 + k)) =
      (n ! : ℂ) / (b - a) *
        (b / (ascPochhammer ℂ n).eval (a + 1) *
          ordinaryHypergeometric (1 - y) a (a - b + 1) t *
          ordinaryHypergeometric y (-(n : ℂ) - a) (b - a + 1) t -
        (1 - t) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b + 1)) *
          ordinaryHypergeometric (1 - y) ((n : ℂ) + a + 1) (a - b + 1) t *
          ordinaryHypergeometric y (1 - a) (b - a + 1) t) := by
  let L (w : ℂ) : ℂ := ∑ k ∈ range (n + 1), w ^ k *
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
        ((ascPochhammer ℂ k).eval (a + 1) * (ascPochhammer ℂ k).eval (b + 1))) *
      ∑ j ∈ range (n - k + 1),
        ((ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ k).eval (a + y + j) *
          (ascPochhammer ℂ j).eval a * (ascPochhammer ℂ j).eval b) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (a + 1 + k) *
          (ascPochhammer ℂ j).eval (b + 1 + k))
  let R (w : ℂ) : ℂ := (n ! : ℂ) / (b - a) *
      (b / (ascPochhammer ℂ n).eval (a + 1) *
        ordinaryHypergeometric (1 - y) a (a - b + 1) w *
        ordinaryHypergeometric y (-(n : ℂ) - a) (b - a + 1) w -
      (1 - w) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b + 1)) *
        ordinaryHypergeometric (1 - y) ((n : ℂ) + a + 1) (a - b + 1) w *
        ordinaryHypergeometric y (1 - a) (b - a + 1) w)
  change L t = R t
  have hL_ana : AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) 1) := by
    have hsum : L = ∑ k ∈ range (n + 1), fun w : ℂ ↦ w ^ k *
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
          ((ascPochhammer ℂ k).eval (a + 1) * (ascPochhammer ℂ k).eval (b + 1))) *
        ∑ j ∈ range (n - k + 1),
          ((ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ k).eval (a + y + j) *
            (ascPochhammer ℂ j).eval a * (ascPochhammer ℂ j).eval b) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (a + 1 + k) *
            (ascPochhammer ℂ j).eval (b + 1 + k)) := by ext w; simp [L]
    rw [hsum]
    exact Finset.analyticOnNhd_sum (range (n + 1)) fun k _ ↦
      (((analyticOnNhd_id (𝕜 := ℂ) (E := ℂ)).pow k).mul analyticOnNhd_const).mul
        analyticOnNhd_const
  have hR_ana : AnalyticOnNhd ℂ R (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul
      (((analyticOnNhd_const.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)).mul
        (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)).sub
        (((((analyticOnNhd_const.sub analyticOnNhd_id).pow (n + 1)).mul analyticOnNhd_const).mul
          (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)).mul
          (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ _ _ _)))
  have hev : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw1; exact lt_irrefl 1 hw1
    have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
    have hw_div : ‖w / (w - 1)‖ < 1 :=
      (Complex.norm_div_sub_one_lt_one_iff hw_ne1).mpr (lt_of_le_of_lt (Complex.re_le_norm w) hw)
    have ha_sum : b + (a - b + 1) = a + 1 := by ring
    have hcf := eval_assocMeixner_eq_closedForm_poleFree (a - b + 1) (1 - w) b (y - 1) n h1w_ne
      hb (fun k hk ↦ ha_sum.symm ▸ ha k hk)
    have hz_eq : ((1 - w) - 1) / (1 - w) = w / (w - 1) := by field_simp [h1w_ne]; ring
    have hbl := eval_assocMeixner_eq_bilin_hypergeometric (a - b + 1) (1 - w) b (y - 1) n h1w_ne
      (by rw [hz_eq]; exact hw_div) (fun h ↦ hba (by linear_combination -h)) hab_pos
      (fun k ↦ by simpa [show 2 - (a - b + 1) = b - a + 1 by ring] using hba_pos k)
    have hp1 := Complex.ordinaryHypergeometric_pfaff_transform_right (1 - y) a hab_pos hw1 hw_div
    have hp2 := Complex.ordinaryHypergeometric_pfaff_transform_right y (-(n : ℂ) - a) hba_pos
      hw1 hw_div
    have hp3 := Complex.ordinaryHypergeometric_pfaff_transform (1 - y) ((n : ℂ) + a + 1) hab_pos
      hw1 hw_div
    have hp4 := Complex.ordinaryHypergeometric_pfaff_transform y (1 - a) hba_pos hw1 hw_div
    have hcp1 : (1 - w) ^ (-a) * (1 - w) ^ (-(-(n : ℂ) - a)) = (1 - w) ^ n := by
      rw [← Complex.cpow_add _ _ h1w_ne, show -a + -(-(n : ℂ) - a) = (n : ℂ) by ring,
        Complex.cpow_natCast]
    have hcp2 : (1 - w) ^ (-(1 - y)) * (1 - w) ^ (-y) = (1 - w)⁻¹ := by
      rw [← Complex.cpow_add _ _ h1w_ne, show -(1 - y) + -y = -1 by ring, Complex.cpow_neg_one]
    have ha_ne := ascPochhammer_eval_ne_zero_lt ha
    have hb_ne := ascPochhammer_eval_ne_zero_lt hb
    have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hL_eq : (assocMeixner (a - b + 1) (1 - w) b n).eval (y - 1) =
        (1 - w)⁻¹ ^ n * ((ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (a + 1) /
          (n ! : ℂ)) * L w := by
      rw [hcf]; simp only [ha_sum, show 1 - (1 - w) = w by ring]; dsimp only [L]
      congr 1; refine sum_congr rfl fun k _ ↦ ?_; congr 1
      · rw [mul_comm ((ascPochhammer ℂ k).eval (b + 1))]
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [show a + 1 + (y - 1) + (j : ℂ) = a + y + j by ring, add_sub_cancel_right]
    have hR_eq : (assocMeixner (a - b + 1) (1 - w) b n).eval (y - 1) =
        (1 - w)⁻¹ ^ n * ((ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (a + 1) /
          (n ! : ℂ)) * R w := by
      rw [hbl, show b + (a - b + 1) - 1 = a by ring, ascPochhammer_succ_left_eval a n,
        ascPochhammer_succ_left_eval b n, hz_eq,
        show (a - b + 1) - 1 = a - b by ring, show (y - 1) + 1 = y by ring,
        show -(y - 1) = 1 - y by ring, show (y - 1) + (a - b + 1) = a - b + y by ring,
        show 1 - (a - b + 1) - (y - 1) = b - a + 1 - y by ring,
        show -(n : ℂ) - b - (a - b + 1) + 1 = -(n : ℂ) - a by ring,
        show 2 - (a - b + 1) = b - a + 1 by ring]
      have hpow_n : (1 - w)⁻¹ ^ n * (1 - w) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h1w_ne, one_pow]
      have hpow_np1 : (1 - w) ^ (n + 1) * ((1 - w) ^ (-(1 - y)) * (1 - w) ^ (-y)) =
          (1 - w) ^ n := by rw [hcp2, pow_succ, mul_assoc, mul_inv_cancel₀ h1w_ne, mul_one]
      let F1 := ordinaryHypergeometric (a - b + y) a (a - b + 1) (w / (w - 1))
      let F2 := ordinaryHypergeometric (b - a + 1 - y) (-(n : ℂ) - a) (b - a + 1) (w / (w - 1))
      let G1 := ordinaryHypergeometric (1 - y) (-(n : ℂ) - b) (a - b + 1) (w / (w - 1))
      let G2 := ordinaryHypergeometric y b (b - a + 1) (w / (w - 1))
      have hR_fact : R w = (1 - w) ^ n * ((n ! : ℂ) / (b - a) *
          (b / (ascPochhammer ℂ n).eval (a + 1) * F1 * F2 -
          a / (ascPochhammer ℂ n).eval (b + 1) * G1 * G2)) := by
        dsimp only [R]; rw [hp1, hp2, hp3, hp4]
        rw [show a - b + 1 - (1 - y) = a - b + y by ring,
          show a - b + 1 - ((n : ℂ) + a + 1) = -(n : ℂ) - b by ring,
          show b - a + 1 - (1 - a) = b by ring]
        change (n ! : ℂ) / (b - a) * (b / (ascPochhammer ℂ n).eval (a + 1) *
            ((1 - w) ^ (-a) * F1) * ((1 - w) ^ (-(-(n : ℂ) - a)) * F2) -
          (1 - w) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b + 1)) *
            ((1 - w) ^ (-(1 - y)) * G1) * ((1 - w) ^ (-y) * G2)) = _
        calc _ = (n ! : ℂ) / (b - a) * (b / (ascPochhammer ℂ n).eval (a + 1) *
              ((1 - w) ^ (-a) * (1 - w) ^ (-(-(n : ℂ) - a))) * F1 * F2 -
            ((1 - w) ^ (n + 1) * ((1 - w) ^ (-(1 - y)) * (1 - w) ^ (-y))) *
              (a / (ascPochhammer ℂ n).eval (b + 1)) * G1 * G2) := by ring
          _ = _ := by rw [hcp1, hpow_np1]; ring
      change _ = (1 - w)⁻¹ ^ n * ((ascPochhammer ℂ n).eval (b + 1) *
          (ascPochhammer ℂ n).eval (a + 1) / (n ! : ℂ)) * R w
      rw [hR_fact, mul_mul_mul_comm, hpow_n, one_mul]
      field_simp [hfac_ne, ha_ne, hb_ne, sub_ne_zero.mpr hba, sub_ne_zero.mpr hba.symm]; ring
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (inv_ne_zero h1w_ne))
      (div_ne_zero (mul_ne_zero hb_ne ha_ne) hfac_ne)) (hL_eq.symm.trans hR_eq)
  exact hL_ana.eqOn_of_preconnected_of_eventuallyEq hR_ana
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev
    (by simpa [Metric.mem_ball, dist_zero_right] using ht)

/-- **Corollary 2.2 (`\eqref{sum_fin_4F3}`, `(2.16)`)**: finite `₄F₃(1)` summation formula
expressing a terminating weighted sum of `₄F₃(1)` in terms of bilinear `₂F₁` products on
`‖t‖ < 1`. -/
theorem sum_fin_4F3 (a b y t : ℂ) (n : ℕ) (ht : ‖t‖ < 1) (hba : b ≠ a)
    (hab_pos : ∀ k : ℕ, a - b + 1 + (k : ℂ) ≠ 0)
    (hba_pos : ∀ k : ℕ, b - a + 1 + (k : ℂ) ≠ 0)
    (hay : ∀ j < n, a + y + (j : ℂ) ≠ 0)
    (ha : ∀ k < n, a + 1 + (k : ℂ) ≠ 0) (hb : ∀ k < n, b + 1 + (k : ℂ) ≠ 0) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + y) /
          ((ascPochhammer ℂ k).eval (a + 1) * (ascPochhammer ℂ k).eval (b + 1))) *
        terminating4F3One (n - k) (a + y + k) a b (a + y) (b + 1 + k) (a + 1 + k) =
      (n ! : ℂ) / (b - a) *
        (b / (ascPochhammer ℂ n).eval (a + 1) *
          ordinaryHypergeometric (1 - y) a (a - b + 1) t *
          ordinaryHypergeometric y (-(n : ℂ) - a) (b - a + 1) t -
        (1 - t) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b + 1)) *
          ordinaryHypergeometric (1 - y) ((n : ℂ) + a + 1) (a - b + 1) t *
          ordinaryHypergeometric y (1 - a) (b - a + 1) t) := by
  rw [← sum_fin_4F3_poleFree a b y t n ht hba hab_pos hba_pos ha hb]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [terminating4F3One_def, terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjkn := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsplit1 : (ascPochhammer ℂ k).eval (a + y) * (ascPochhammer ℂ j).eval (a + y + k) =
      (ascPochhammer ℂ j).eval (a + y) * (ascPochhammer ℂ k).eval (a + y + j) := by
    rw [← ascPochhammer_eval_add_split, ← ascPochhammer_eval_add_split, add_comm k j]
  rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
    show (-((n - k : ℕ) : ℂ)) = (k : ℂ) - n by rw [Nat.cast_sub hkn]; ring]
  field_simp [by simpa using ascPochhammer_add_nat_ne_zero hay (by omega : j + 0 ≤ n),
    Nat.cast_ne_zero.mpr j.factorial_ne_zero,
    by simpa using ascPochhammer_add_nat_ne_zero ha (by omega : k + 0 ≤ n),
    by simpa using ascPochhammer_add_nat_ne_zero hb (by omega : k + 0 ≤ n),
    ascPochhammer_add_nat_ne_zero ha (by omega : j + k ≤ n),
    ascPochhammer_add_nat_ne_zero hb (by omega : j + k ≤ n)]
  linear_combination t ^ k * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
    (ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ j).eval a *
    (ascPochhammer ℂ j).eval b * hsplit1

/-- Real-parameter specialization of Corollary 2.2 (`\eqref{sum_fin_4F3}`) for `a > 0`, `b > -1`,
`|t| < 1`, `b - a ∉ ℤ`, and `a + y + j ≠ 0` (`∀ j < n`). -/
theorem sum_fin_4F3_real (a b y t : ℝ) (n : ℕ) (ha0 : 0 < a) (hb1 : -1 < b)
    (ht : |t| < 1) (hba_int : ∀ k : ℤ, b - a ≠ (k : ℝ))
    (hay : ∀ j < n, a + y + (j : ℝ) ≠ 0) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + y) /
          ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (b + 1))) *
        terminating4F3One (n - k) (a + y + k) a b (a + y) (b + 1 + k) (a + 1 + k) =
      (n ! : ℝ) / (b - a) *
        (b / (ascPochhammer ℝ n).eval (a + 1) *
          ordinaryHypergeometric (1 - y) a (a - b + 1) t *
          ordinaryHypergeometric y (-(n : ℝ) - a) (b - a + 1) t -
        (1 - t) ^ (n + 1) * (a / (ascPochhammer ℝ n).eval (b + 1)) *
          ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t *
          ordinaryHypergeometric y (1 - a) (b - a + 1) t) := by
  refine Complex.ofReal_injective ?_; change Complex.ofRealHom _ = Complex.ofRealHom _
  have hab_pos : ∀ k : ℕ, (a : ℂ) - b + 1 + (k : ℂ) ≠ 0 := fun k h0 ↦ hba_int ((k : ℤ) + 1) (by
    have hre : a - b + 1 + (k : ℝ) = 0 := by exact_mod_cast h0
    push_cast; linarith)
  have hba_pos : ∀ k : ℕ, (b : ℂ) - a + 1 + (k : ℂ) ≠ 0 := fun k h0 ↦ hba_int (-((k : ℤ) + 1)) (by
    have hre : b - a + 1 + (k : ℝ) = 0 := by exact_mod_cast h0
    push_cast; linarith)
  have hC := sum_fin_4F3 (a : ℂ) b y t n (by simpa using ht)
    (fun h ↦ hba_int 0 (by have hre : b = a := by exact_mod_cast h
                           rw [hre, sub_self]; norm_cast))
    hab_pos hba_pos (fun j hj ↦ by exact_mod_cast hay j hj)
    (fun k _ ↦ by exact_mod_cast (by positivity : (0 : ℝ) < a + 1 + k).ne')
    (fun k _ ↦ by exact_mod_cast (by linarith : (0 : ℝ) < b + 1 + k).ne')
  simpa only [map_mul, map_div₀, map_sub, map_add, map_neg, map_pow, map_one, map_natCast,
    map_sum, ← eval_map_apply, ascPochhammer_map, map_terminating4F3One, Complex.ofRealHom_eq_coe,
    ← ordinaryHypergeometric_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast] using hC

/-- **Erratum for Corollary 2.2 (`main.tex:301`) — missing `b - a ≠ -1, -2, ...` condition**:
at `a = 2, b = 1, y = 1 / 2, n = 0, t = 1 / 2`, every stated condition holds, yet `b - a + 1 = 0`
produces a genuine non-removable pole (`(b - a + 1)_1 = 0` in the `₂F₁` denominators while the
`k = 1` numerator products `y(-n - a)` and `y(1 - a)` are nonzero). -/
theorem erratum_cor22_missing_neg_int_cond :
    (0 : ℝ) < 2 ∧ (-1 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (∀ k : ℕ, (1 : ℝ) - 2 ≠ (k : ℝ)) ∧
      |(1 / 2 : ℝ)| < 1 ∧ (ascPochhammer ℝ 1).eval ((1 : ℝ) - 2 + 1) = 0 ∧
      ((1 / 2 : ℝ) * (-(0 : ℝ) - 2) ≠ 0 ∧ (1 / 2 : ℝ) * (1 - 2) ≠ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ by linarith, by norm_num,
    by norm_num [ascPochhammer_one], ⟨by norm_num, by norm_num⟩⟩

/-- **Erratum for Corollary 2.2 (`main.tex:301`) — missing `|t| < 1` convergence condition**:
at `a = 1 / 2, b = 3 / 4, y = 1 / 8, n = 0, t = 2`, all paper restrictions hold, yet all four
`₂F₁` series diverge (`¬ Summable`). -/
theorem erratum_cor22_missing_disk :
    (0 : ℝ) < 1 / 2 ∧ (-1 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≠ 0 ∧
      (∀ k : ℤ, (3 / 4 : ℝ) - 1 / 2 ≠ (k : ℝ)) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (1 - 1 / 8 : ℝ) (1 / 2) (1 / 2 - 3 / 4 + 1) k *
          (2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (-(0 : ℝ) - 1 / 2) (3 / 4 - 1 / 2 + 1) k *
          (2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (1 - 1 / 8 : ℝ) ((0 : ℝ) + 1 / 2 + 1)
          (1 / 2 - 3 / 4 + 1) k * (2 : ℝ) ^ k) ∧
      ¬ Summable (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 - 1 / 2) (3 / 4 - 1 / 2 + 1) k *
          (2 : ℝ) ^ k) := by
  have h1 := ohg_pos_params_ne (1 - 1 / 8 : ℝ) (1 / 2) (1 / 2 - 3 / 4 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ n : ℕ, (n : ℝ) ≠ -(1 / 8 : ℝ) ∧ (n : ℝ) ≠ -(-(0 : ℝ) - 1 / 2) ∧
      (n : ℝ) ≠ -(3 / 4 - 1 / 2 + 1 : ℝ) := fun n ↦
    ⟨by intro h; linarith, by simpa using natCast_ne_pos_div 1 2 (by norm_num) (by decide) n,
     by intro h; linarith⟩
  have h3 := ohg_pos_params_ne (1 - 1 / 8 : ℝ) ((0 : ℝ) + 1 / 2 + 1) (1 / 2 - 3 / 4 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := ohg_pos_params_ne (1 / 8 : ℝ) (1 - 1 / 2) (3 / 4 - 1 / 2 + 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hx : 1 < ‖(2 : ℝ)‖ := by norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ by
    have : (1 : ℤ) = 4 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * k)
    omega,
    not_summable_ohg_of_one_lt_norm _ _ _ _ h1 hx, not_summable_ohg_of_one_lt_norm _ _ _ _ h2 hx,
    not_summable_ohg_of_one_lt_norm _ _ _ _ h3 hx, not_summable_ohg_of_one_lt_norm _ _ _ _ h4 hx⟩

end SumFin4F3

/-! ### Section 3: Special Cases `\eqref{3F2_pocha}`, Unnumbered `equation*`s
  (`main.tex:319-340`, `343-352`, `355-363`) -/

section SpecialCases

private lemma binom_alt_shift_pochhammer_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) {a : K}
    (ha : ∀ k < n, a + 1 + (k : K) ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
        ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)) =
      (n ! : K) / (ascPochhammer K n).eval (a + 1) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha0 : a + 1 ≠ 0 := by simpa using ha 0 (Nat.succ_pos n)
    have ha_n : ∀ k < n, a + 1 + (k : K) ≠ 0 := fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)
    have ha1_n : ∀ k < n, (a + 1) + 1 + (k : K) ≠ 0 := fun k hk ↦ by
      rw [show (a + 1) + 1 + (k : K) = a + 1 + ((k + 1 : ℕ) : K) by push_cast; ring]
      exact ha (k + 1) (Nat.succ_lt_succ hk)
    have hsplit : ∑ k ∈ range (n + 2), (-1 : K) ^ k * ((n + 1).choose k : K) *
        ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)) =
        (∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1))) -
        (a / (a + 1)) * (∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval (a + 1) / (ascPochhammer K k).eval (a + 1 + 1))) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, ascPochhammer_zero,
        eval_one, div_one]
      have hbody : ∑ x ∈ range (n + 1), (-1 : K) ^ (x + 1) * ((n + 1).choose (x + 1) : K) *
          ((ascPochhammer K (x + 1)).eval a / (ascPochhammer K (x + 1)).eval (a + 1)) =
          ∑ x ∈ range (n + 1), ((-1 : K) ^ (x + 1) * (n.choose (x + 1) : K) *
            ((ascPochhammer K (x + 1)).eval a / (ascPochhammer K (x + 1)).eval (a + 1)) -
          (a / (a + 1)) * ((-1 : K) ^ x * (n.choose x : K) *
            ((ascPochhammer K x).eval (a + 1) / (ascPochhammer K x).eval (a + 1 + 1)))) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, ascPochhammer_succ_left_eval a x,
          ascPochhammer_succ_left_eval (a + 1) x, pow_succ]
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hbody, sum_sub_distrib, ← mul_sum, sum_range_succ (fun x ↦ (-1 : K) ^ (x + 1) *
        (n.choose (x + 1) : K) * ((ascPochhammer K (x + 1)).eval a /
          (ascPochhammer K (x + 1)).eval (a + 1))) n,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      have hshift : ∑ x ∈ range n, (-1 : K) ^ (x + 1) * (n.choose (x + 1) : K) *
          ((ascPochhammer K (x + 1)).eval a / (ascPochhammer K (x + 1)).eval (a + 1)) =
          ∑ x ∈ range (n + 1), (-1 : K) ^ x * (n.choose x : K) *
            ((ascPochhammer K x).eval a / (ascPochhammer K x).eval (a + 1)) - 1 := by
        rw [sum_range_succ' (fun k ↦ (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1))) n]; simp
      rw [hshift]; simp; ring
    have hp1 := ascPochhammer_succ_eval n (a + 1)
    have hne1 := ascPochhammer_eval_ne_zero_lt ha_n
    have hne2 := ascPochhammer_eval_ne_zero_lt ha1_n
    have hne_last : a + 1 + (n : K) ≠ 0 :=
      fun h ↦ ascPochhammer_eval_ne_zero_lt ha (by rw [hp1, h, mul_zero])
    have h1 : (n ! : K) / (ascPochhammer K n).eval (a + 1) =
        (n ! : K) * (a + 1 + n) / (ascPochhammer K (n + 1)).eval (a + 1) := by
      rw [hp1]; field_simp [hne1, hne_last]
    have h2 : (a / (a + 1)) * ((n ! : K) / (ascPochhammer K n).eval (a + 1 + 1)) =
        a * (n ! : K) / (ascPochhammer K (n + 1)).eval (a + 1) := by
      rw [ascPochhammer_succ_left_eval (a + 1) n]; field_simp [ha0, hne2]
    rw [hsplit, ih ha_n, ih ha1_n, h1, h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

/-- **Terminating `₃F₂(1)` unit-shift summation formula (`\eqref{3F2_pocha}`, `(2.17)`)** over any
characteristic-zero field `K`: for `b ≠ a`, `a + 1 + k ≠ 0`, and `b + 1 + k ≠ 0` (`∀ k < n`),
`₃F₂(-n, a, b; a + 1, b + 1 | 1) = (n! / (b - a)) * (b / (a + 1)_n - a / (b + 1)_n)`. -/
theorem terminating3F2_unit_shift_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) {a b : K}
    (hab : b ≠ a) (ha : ∀ k < n, a + 1 + (k : K) ≠ 0) (hb : ∀ k < n, b + 1 + (k : K) ≠ 0) :
    terminatingGeneralized n ![-(n : K), a, b] ![a + 1, b + 1] 1 =
      (n ! : K) / (b - a) *
        (b / (ascPochhammer K n).eval (a + 1) - a / (ascPochhammer K n).eval (b + 1)) := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hterm (k : ℕ) (hk : k ≤ n) :
      (b - a) * generalizedCoeff ![-(n : K), a, b] ![a + 1, b + 1] 1 k =
        b * ((-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1))) -
        a * ((-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1))) := by
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    have hha : (ascPochhammer K k).eval (a + 1) ≠ 0 := by
      simpa using ascPochhammer_add_nat_ne_zero ha (by omega : k + 0 ≤ n)
    have hhb : (ascPochhammer K k).eval (b + 1) ≠ 0 := by
      simpa using ascPochhammer_add_nat_ne_zero hb (by omega : k + 0 ≤ n)
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdiv := ascPochhammer_neg_natCast_div_factorial (K := K) k n
    rw [div_eq_iff hfk] at hdiv
    have hpf : (b - a) * (ascPochhammer K k).eval a * (ascPochhammer K k).eval b =
        b * (ascPochhammer K k).eval a * (ascPochhammer K k).eval (b + 1) -
        a * (ascPochhammer K k).eval b * (ascPochhammer K k).eval (a + 1) := by
      rcases k with _ | k
      · simp
      · rw [ascPochhammer_succ_left_eval a k, ascPochhammer_succ_left_eval b k,
          ascPochhammer_succ_eval k (a + 1), ascPochhammer_succ_eval k (b + 1)]; ring
    field_simp [hha, hhb, hfk]; rw [hdiv]
    linear_combination (-1 : K) ^ k * (n.choose k : K) * (k ! : K) * hpf
  have hsum : (b - a) * terminatingGeneralized n ![-(n : K), a, b] ![a + 1, b + 1] 1 =
      (n ! : K) * (b / (ascPochhammer K n).eval (a + 1) -
        a / (ascPochhammer K n).eval (b + 1)) := by
    rw [terminatingGeneralized_def, mul_sum, sum_congr rfl fun k hk ↦
      hterm k (Nat.lt_succ_iff.mp (mem_range.mp hk)), sum_sub_distrib, ← mul_sum, ← mul_sum,
      binom_alt_shift_pochhammer_sum n ha, binom_alt_shift_pochhammer_sum n hb]; ring
  calc terminatingGeneralized n ![-(n : K), a, b] ![a + 1, b + 1] 1
      = ((b - a) * terminatingGeneralized n ![-(n : K), a, b] ![a + 1, b + 1] 1) / (b - a) := by
        field_simp [hba_ne]
    _ = _ := by rw [hsum]; ring

/-- **Particular case (unnumbered `equation*`, `main.tex:319-340`)** (`y = 1` specialization of
`\eqref{sum_fin_4F3}`): on `‖t‖ < 1`, for `b ≠ a`, `b - a + 1 + k ≠ 0` (`∀ k`), `a + 1 + k ≠ 0`,
and `b + 1 + k ≠ 0` (`∀ k < n`). -/
theorem sum_fin_3F2_spec (a b t : ℂ) (n : ℕ) (ht : ‖t‖ < 1) (hba : b ≠ a)
    (hba_pos : ∀ k : ℕ, b - a + 1 + (k : ℂ) ≠ 0)
    (ha : ∀ k < n, a + 1 + (k : ℂ) ≠ 0) (hb : ∀ k < n, b + 1 + (k : ℂ) ≠ 0) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (ascPochhammer ℂ k).eval (b + 1)) *
        terminatingGeneralized (n - k) ![(k : ℂ) - n, a, b] ![a + 1, b + 1 + k] 1 =
      (n ! : ℂ) / (b - a) *
        (b / (ascPochhammer ℂ n).eval (a + 1) *
          ordinaryHypergeometric 1 (-(n : ℂ) - a) (b - a + 1) t -
        (1 - t) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b + 1)) *
          ordinaryHypergeometric 1 (1 - a) (b - a + 1) t) := by
  have h2F1_zero (u r : ℂ) : ordinaryHypergeometric 0 u r t = 1 := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; rw [smul_eq_mul, ascPochhammer_ne_zero_eval_zero ℂ hk]; simp
  have hbase (b' : ℂ) (hb'a : b' ≠ a) (hab' : ∀ k : ℕ, a - b' + 1 + (k : ℂ) ≠ 0)
      (hba' : ∀ k : ℕ, b' - a + 1 + (k : ℂ) ≠ 0) (hb' : ∀ k < n, b' + 1 + (k : ℂ) ≠ 0) :
      ∑ k ∈ range (n + 1), t ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (ascPochhammer ℂ k).eval (b' + 1)) *
          terminatingGeneralized (n - k) ![(k : ℂ) - n, a, b'] ![a + 1, b' + 1 + k] 1 =
        (n ! : ℂ) / (b' - a) *
          (b' / (ascPochhammer ℂ n).eval (a + 1) *
            ordinaryHypergeometric 1 (-(n : ℂ) - a) (b' - a + 1) t -
          (1 - t) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (b' + 1)) *
            ordinaryHypergeometric 1 (1 - a) (b' - a + 1) t) := by
    have h4 := sum_fin_4F3 a b' 1 t n ht hb'a hab' hba' ha ha hb'
    simp only [sub_self, h2F1_zero, mul_one] at h4; rw [← h4]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpk : (ascPochhammer ℂ k).eval (a + 1) ≠ 0 := by
      simpa using ascPochhammer_add_nat_ne_zero ha (by omega : k + 0 ≤ n)
    have hterm : terminating4F3One (n - k) (a + 1 + k) a b' (a + 1) (b' + 1 + k) (a + 1 + k) =
        terminatingGeneralized (n - k) ![(k : ℂ) - n, a, b'] ![a + 1, b' + 1 + k] 1 := by
      rw [terminating4F3One_def, terminatingGeneralized_def, terminatingGeneralized_def]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjkn := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [generalizedCoeff_def, generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three,
        Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
        show (-((n - k : ℕ) : ℂ)) = (k : ℂ) - n by rw [Nat.cast_sub hkn]; ring]
      field_simp [ascPochhammer_add_nat_ne_zero ha (by omega : j + k ≤ n)]
    rw [hterm]; field_simp [hpk]
  let fL (z : ℂ) : ℂ := ∑ k ∈ range (n + 1), t ^ k *
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (ascPochhammer ℂ k).eval (z + 1)) *
      terminatingGeneralized (n - k) ![(k : ℂ) - n, a, z] ![a + 1, z + 1 + k] 1
  let fR (z : ℂ) : ℂ := (n ! : ℂ) / (z - a) *
      (z / (ascPochhammer ℂ n).eval (a + 1) *
        ordinaryHypergeometric 1 (-(n : ℂ) - a) (z - a + 1) t -
      (1 - t) ^ (n + 1) * (a / (ascPochhammer ℂ n).eval (z + 1)) *
        ordinaryHypergeometric 1 (1 - a) (z - a + 1) t)
  have hcP (k : ℕ) (c₀ : ℂ) :
      Tendsto (fun ε : ℝ ↦ (ascPochhammer ℂ k).eval (b + (ε : ℂ) + c₀)) (𝓝[>] 0)
        (𝓝 ((ascPochhammer ℂ k).eval (b + c₀))) := by
    simpa using ((continuous_ascPochhammer_eval k
      ((Complex.continuous_ofReal.const_add b).add_const c₀)).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hfL : Tendsto (fun ε : ℝ ↦ fL (b + (ε : ℂ))) (𝓝[>] 0) (𝓝 (fL b)) := by
    refine tendsto_range_sum (n + 1) fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    refine (tendsto_const_nhds.mul (tendsto_const_nhds.div (by simpa [add_assoc] using hcP k 1)
      (by simpa using ascPochhammer_add_nat_ne_zero hb (by omega : k + 0 ≤ n)))).mul ?_
    simp only [terminatingGeneralized_def, generalizedCoeff_def, one_pow, mul_one,
      Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine tendsto_range_sum (n - k + 1) fun j hj ↦ ?_
    have hjkn : j ≤ n - k := Nat.lt_succ_iff.mp hj
    exact Tendsto.div (tendsto_const_nhds.mul (by simpa using hcP j 0))
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (by simpa [add_assoc] using hcP j (1 + k))))
      (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
        (mul_ne_zero (by simpa using ascPochhammer_add_nat_ne_zero ha (by omega : j + 0 ≤ n))
          (ascPochhammer_add_nat_ne_zero hb (by omega : j + k ≤ n))))
  have hfR : Tendsto (fun ε : ℝ ↦ fR (b + (ε : ℂ))) (𝓝[>] 0) (𝓝 (fR b)) := by
    have hb_t : Tendsto (fun ε : ℝ ↦ b + (ε : ℂ)) (𝓝[>] 0) (𝓝 b) := by
      simpa using ((Complex.continuous_ofReal.const_add b).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hg1 : Tendsto (fun ε : ℝ ↦ ordinaryHypergeometric 1 (-(n : ℂ) - a)
        (b + (ε : ℂ) - a + 1) t) (𝓝[>] 0)
        (𝓝 (ordinaryHypergeometric 1 (-(n : ℂ) - a) (b - a + 1) t)) := by
      simpa [show ∀ ε : ℝ, b - a + 1 + (ε : ℂ) = b + (ε : ℂ) - a + 1 by intro; ring] using
        tendsto_ordinaryHypergeometric_param_c 1 (-(n : ℂ) - a) (b - a + 1) t hba_pos ht
    have hg2 : Tendsto (fun ε : ℝ ↦ ordinaryHypergeometric 1 (1 - a)
        (b + (ε : ℂ) - a + 1) t) (𝓝[>] 0)
        (𝓝 (ordinaryHypergeometric 1 (1 - a) (b - a + 1) t)) := by
      simpa [show ∀ ε : ℝ, b - a + 1 + (ε : ℂ) = b + (ε : ℂ) - a + 1 by intro; ring] using
        tendsto_ordinaryHypergeometric_param_c 1 (1 - a) (b - a + 1) t hba_pos ht
    exact (tendsto_const_nhds.div (hb_t.sub tendsto_const_nhds) (sub_ne_zero.mpr hba)).mul
      (((hb_t.div_const _).mul hg1).sub ((tendsto_const_nhds.mul (tendsto_const_nhds.div
        (hcP n 1) (ascPochhammer_eval_ne_zero_lt hb))).mul hg2))
  have heq : (fun ε : ℝ ↦ fL (b + (ε : ℂ))) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ fR (b + (ε : ℂ)) := by
    filter_upwards [eventually_nhdsWithin_all_add_sub_ne_zero (b - a),
      eventually_nhdsWithin_all_add_sub_ne_zero (a - b + 1),
      eventually_nhdsWithin_all_add_sub_ne_zero (b - a + 1),
      eventually_nhdsWithin_all_add_sub_ne_zero (b + 1)] with ε h1 h2 h3 h4
    exact hbase (b + (ε : ℂ)) (fun hba' ↦ (h1 0).1 (by linear_combination sub_eq_zero.mpr hba'))
      (fun k h0 ↦ (h2 k).2 (by linear_combination h0))
      (fun k h0 ↦ (h3 k).1 (by linear_combination h0))
      (fun k _ h0 ↦ (h4 k).1 (by linear_combination h0))
  exact tendsto_nhds_unique (hfL.congr' heq) hfR

private def mpTerm {K : Type*} [Field K] (n : ℕ) (a b : K) (l : ℕ) : K :=
  ((ascPochhammer K l).eval (a - b) * (ascPochhammer K n).eval (1 + (l : K))) /
    ((ascPochhammer K l).eval (1 + a) * (ascPochhammer K n).eval (1 + a + l))

private lemma mpTerm_step {K : Type*} [Field K] (n l : ℕ) {a b : K}
    (ha : ∀ j < l + 1 + n, a + 1 + (j : K) ≠ 0) :
    (a - b + l) * mpTerm n a b l - a * (a - b) / (a + 1) * mpTerm n (a + 1) b l =
      ((l : K) + 1) * mpTerm n a b (l + 1) := by
  have ha' : ∀ j < l + 1 + n, (1 + a) + (j : K) ≠ 0 := fun j hj ↦ by
    rw [add_comm 1 a]; exact ha j hj
  have ha0 : a + 1 ≠ 0 := by simpa using ha 0 (by omega)
  have h1 : (ascPochhammer K l).eval (1 + a) ≠ 0 := by
    simpa using ascPochhammer_add_nat_ne_zero ha' (by omega : l + 0 ≤ l + 1 + n)
  have h2 : (ascPochhammer K (l + 1)).eval (1 + a) ≠ 0 := by
    simpa using ascPochhammer_add_nat_ne_zero ha' (by omega : (l + 1) + 0 ≤ l + 1 + n)
  have h3 : (ascPochhammer K l).eval (1 + (a + 1)) ≠ 0 := by
    rw [show (1 : K) + (a + 1) = (1 + a) + (1 : ℕ) by ring]
    exact ascPochhammer_add_nat_ne_zero ha' (by omega : l + 1 ≤ l + 1 + n)
  have h4 := ascPochhammer_add_nat_ne_zero ha' (by omega : n + l ≤ l + 1 + n)
  have h5 := ascPochhammer_add_nat_ne_zero ha' (by omega : n + (l + 1) ≤ l + 1 + n)
  have h6 : (ascPochhammer K n).eval (1 + (a + 1) + l) ≠ 0 := by
    simpa [show (1 : K) + (a + 1) + l = 1 + a + ((l + 1 : ℕ) : K) by push_cast; ring] using h5
  have h7 := ascPochhammer_add_nat_ne_zero ha' (by omega : (n + 1) + l ≤ l + 1 + n)
  have h1al : 1 + a + l ≠ 0 := by simpa [add_comm 1 a] using ha l (by omega)
  have h1aln : 1 + a + l + n ≠ 0 := by
    simpa [add_comm 1 a, add_assoc] using ha (l + n) (by omega)
  have h_l1 := ascPochhammer_succ_eval l (1 + a)
  have h_l2 : (ascPochhammer K (l + 1)).eval (1 + a) =
      (a + 1) * (ascPochhammer K l).eval (1 + (a + 1)) := by
    rw [ascPochhammer_succ_left_eval (1 + a) l, add_comm 1 a, add_assoc]; congr 2; ring
  have h_n1 := ascPochhammer_succ_eval n (1 + a + l)
  have h_n2 : (ascPochhammer K (n + 1)).eval (1 + a + l) =
      (1 + a + l) * (ascPochhammer K n).eval (1 + a + ((l + 1 : ℕ) : K)) := by
    rw [ascPochhammer_succ_left_eval (1 + a + l) n]; congr 2; push_cast; ring
  have h_n3 : (ascPochhammer K (n + 1)).eval (1 + a + l) =
      (1 + a + l) * (ascPochhammer K n).eval (1 + (a + 1) + l) := by
    rw [h_n2]; congr 2; push_cast; ring
  have hpab : (a - b) * (ascPochhammer K l).eval ((a + 1) - b) =
      (ascPochhammer K (l + 1)).eval (a - b) := by
    rw [ascPochhammer_succ_left_eval (a - b) l]; congr 2; ring
  have hpl : ((l : K) + 1) * (ascPochhammer K n).eval (1 + ((l + 1 : ℕ) : K)) =
      (ascPochhammer K n).eval (1 + (l : K)) * (1 + (l : K) + n) := by
    rw [show (1 : K) + ((l + 1 : ℕ) : K) = (1 + (l : K)) + 1 by push_cast; ring,
      show (l : K) + 1 = 1 + (l : K) by ring, ← ascPochhammer_succ_left_eval (1 + (l : K)) n,
      ascPochhammer_succ_eval n (1 + (l : K)), add_assoc]
  have ht1 : (a - b + l) * mpTerm n a b l = ((a - b + l) * (ascPochhammer K l).eval (a - b) *
      (ascPochhammer K n).eval (1 + (l : K)) * (1 + a + l) * (1 + a + l + n)) /
      ((ascPochhammer K (l + 1)).eval (1 + a) * (ascPochhammer K (n + 1)).eval (1 + a + l)) := by
    dsimp only [mpTerm]; rw [h_l1, h_n1]; field_simp [h1, h4, h1al, h1aln]
  have ht2 : a * (a - b) / (a + 1) * mpTerm n (a + 1) b l =
      (a * (ascPochhammer K (l + 1)).eval (a - b) * (ascPochhammer K n).eval (1 + (l : K)) *
        (1 + a + l)) / ((ascPochhammer K (l + 1)).eval (1 + a) *
        (ascPochhammer K (n + 1)).eval (1 + a + l)) := by
    dsimp only [mpTerm]
    rw [show (a * (a - b) / (a + 1)) * (((ascPochhammer K l).eval ((a + 1) - b) *
        (ascPochhammer K n).eval (1 + (l : K))) / ((ascPochhammer K l).eval (1 + (a + 1)) *
        (ascPochhammer K n).eval (1 + (a + 1) + l))) =
        (a * ((a - b) * (ascPochhammer K l).eval ((a + 1) - b)) *
          (ascPochhammer K n).eval (1 + (l : K)) * (1 + a + l)) /
        (((a + 1) * (ascPochhammer K l).eval (1 + (a + 1))) *
          ((1 + a + l) * (ascPochhammer K n).eval (1 + (a + 1) + l))) by
      field_simp [ha0, h3, h6, h1al]]
    rw [hpab, ← h_l2, ← h_n3]
  have ht3 : ((l : K) + 1) * mpTerm n a b (l + 1) =
      ((ascPochhammer K (l + 1)).eval (a - b) * (ascPochhammer K n).eval (1 + (l : K)) *
        (1 + (l : K) + n) * (1 + a + l)) / ((ascPochhammer K (l + 1)).eval (1 + a) *
        (ascPochhammer K (n + 1)).eval (1 + a + l)) := by
    dsimp only [mpTerm]
    rw [show ((l : K) + 1) * (((ascPochhammer K (l + 1)).eval (a - b) *
        (ascPochhammer K n).eval (1 + ((l + 1 : ℕ) : K))) / ((ascPochhammer K (l + 1)).eval (1 +
          a) *
        (ascPochhammer K n).eval (1 + a + ((l + 1 : ℕ) : K)))) =
        ((ascPochhammer K (l + 1)).eval (a - b) * (((l : K) + 1) *
          (ascPochhammer K n).eval (1 + ((l + 1 : ℕ) : K))) * (1 + a + l)) /
        ((ascPochhammer K (l + 1)).eval (1 + a) *
          ((1 + a + l) * (ascPochhammer K n).eval (1 + a + ((l + 1 : ℕ) : K)))) by
      field_simp [h2, h5, h1al]]
    rw [hpl, ← h_n2]; ring
  rw [ht1, ht2, ht3, ascPochhammer_succ_eval l (a - b)]; field_simp [h2, h7]; ring

private lemma mpSum_recurrence {K : Type*} [Field K] (n m : ℕ) {a b : K}
    (ha : ∀ j < m + 1 + n, a + 1 + (j : K) ≠ 0) :
    (a - b + m) * (∑ l ∈ range m, mpTerm n a b l) -
        a * (a - b) / (a + 1) * (∑ l ∈ range m, mpTerm n (a + 1) b l) =
      (m : K) * (∑ l ∈ range (m + 1), mpTerm n a b l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ ha j (by omega))
    have hs := mpTerm_step n m (a := a) (b := b) (fun j hj ↦ ha j (by omega))
    have hr := sum_range_succ (mpTerm n a b) m
    rw [hr] at hm
    rw [sum_range_succ (mpTerm n (a + 1) b) m, sum_range_succ (mpTerm n a b) (m + 1), hr]
    push_cast; linear_combination hm + hs

/-- **Miller–Paris `₃F₂(1)` summation formula (unnumbered `equation*`, `main.tex:343-352`)**
over any characteristic-zero field `K`: for `a ≠ 0`, `a + 1 + j ≠ 0` (`∀ j < m + n`),
`b + 1 + k ≠ 0` (`∀ k < n`), and `a - b + l ≠ 0` (`∀ l < m`). -/
theorem terminating3F2_miller_paris {K : Type*} [Field K] [CharZero K] (m n : ℕ) {a b : K}
    (ha0 : a ≠ 0) (ha : ∀ j < m + n, a + 1 + (j : K) ≠ 0)
    (hb : ∀ k < n, b + 1 + (k : K) ≠ 0) (hab : ∀ l < m, a - b + (l : K) ≠ 0) :
    terminatingGeneralized n ![-(n : K), a, b] ![a + m, b + 1] 1 =
      ((ascPochhammer K m).eval a / (ascPochhammer K m).eval (a - b)) *
        ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
          (b / a) * ∑ l ∈ range m,
            ((ascPochhammer K l).eval (a - b) * (ascPochhammer K n).eval (1 + (l : K))) /
              ((ascPochhammer K l).eval (1 + a) * (ascPochhammer K n).eval (1 + a + l))) := by
  induction m generalizing a with
  | zero =>
    simp only [Nat.cast_zero, add_zero, ascPochhammer_zero, eval_one, div_one, range_zero,
      sum_empty, mul_zero, sub_zero, one_mul, ascPochhammer_eval_one_eq_factorial]
    have hneg_cancel : terminatingGeneralized n ![-(n : K), a, b] ![a, b + 1] 1 =
        ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1)) := by
      rw [terminatingGeneralized_def]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hak : (ascPochhammer K k).eval a ≠ 0 := ascPochhammer_eval_ne_zero_lt fun i hi ↦ by
        rcases i with _ | i
        · simpa using ha0
        · simpa [add_assoc, add_comm 1 (i : K)] using ha i (by omega)
      have hbk : (ascPochhammer K k).eval (b + 1) ≠ 0 := by
        simpa using ascPochhammer_add_nat_ne_zero hb (by omega : k + 0 ≤ n)
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have hdiv := ascPochhammer_neg_natCast_div_factorial (K := K) k n
      rw [div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)] at hdiv
      field_simp [hak, hbk, Nat.cast_ne_zero.mpr k.factorial_ne_zero]; rw [hdiv]; ring
    rw [hneg_cancel, binom_alt_shift_pochhammer_sum n hb, add_comm 1 b]
  | succ m ih =>
    rcases m with _ | m
    · simp only [Nat.zero_add, Nat.cast_one, ascPochhammer_one, eval_X, range_one, sum_singleton,
        Nat.cast_zero, ascPochhammer_zero, eval_one, one_mul, add_zero,
        ascPochhammer_eval_one_eq_factorial]
      rw [terminating3F2_unit_shift_eq n (fun h ↦ hab 0 Nat.zero_lt_one (by linear_combination -h))
        (fun k hk ↦ ha k (by omega)) hb]
      have hab0 : a - b ≠ 0 := by simpa using hab 0 Nat.zero_lt_one
      have hba0 : b - a ≠ 0 := fun h ↦ hab0 (by linear_combination -h)
      have ha1n := ascPochhammer_eval_ne_zero_lt fun k hk ↦ ha k (by omega)
      have hb1n := ascPochhammer_eval_ne_zero_lt hb
      rw [add_comm 1 a, add_comm 1 b]; field_simp [ha0, hab0, hba0, ha1n, hb1n]; ring
    · have ha1 : a + 1 ≠ 0 := by simpa using ha 0 (by omega)
      have ha1_m1 : ∀ j < (m + 1) + n, (a + 1) + 1 + (j : K) ≠ 0 := fun j hj ↦ by
        rw [show (a + 1) + 1 + (j : K) = a + 1 + ((j + 1 : ℕ) : K) by push_cast; ring]
        exact ha (j + 1) (by omega)
      have hab_m1 : ∀ l < m + 1, a - b + (l : K) ≠ 0 := fun l hl ↦ hab l (by omega)
      have hab1_m1 : ∀ l < m + 1, (a + 1) - b + (l : K) ≠ 0 := fun l hl ↦ by
        rw [show a + 1 - b + (l : K) = a - b + ((l + 1 : ℕ) : K) by push_cast; ring]
        exact hab (l + 1) (by omega)
      have ih1 := ih ha0 (fun j hj ↦ ha j (by omega)) hab_m1
      have ih2 := ih ha1 ha1_m1 hab1_m1
      have hrec_lhs : ((m + 1 : ℕ) : K) *
          terminatingGeneralized n ![-(n : K), a, b] ![a + (m + 2 : ℕ), b + 1] 1 =
          (a + (m + 1 : ℕ)) *
            terminatingGeneralized n ![-(n : K), a, b] ![a + (m + 1 : ℕ), b + 1] 1 -
          a * terminatingGeneralized n ![-(n : K), a + 1, b] ![(a + 1) + (m + 1 : ℕ), b + 1] 1 := by
        simp only [terminatingGeneralized_def, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp only [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one]
        have hpk1 : (ascPochhammer K k).eval (a + (m + 1 : ℕ)) ≠ 0 := by
          rw [show a + ((m + 1 : ℕ) : K) = (a + 1) + (m : ℕ) by push_cast; ring]
          exact ascPochhammer_add_nat_ne_zero ha (by omega)
        have hpk2 : (ascPochhammer K k).eval (a + (m + 2 : ℕ)) ≠ 0 := by
          rw [show a + ((m + 2 : ℕ) : K) = (a + 1) + ((m + 1 : ℕ) : K) by push_cast; ring]
          exact ascPochhammer_add_nat_ne_zero ha (by omega)
        have hpb : (ascPochhammer K k).eval (b + 1) ≠ 0 := by
          simpa using ascPochhammer_add_nat_ne_zero hb (by omega : k + 0 ≤ n)
        have hpa_k : a * (ascPochhammer K k).eval (a + 1) =
            (ascPochhammer K k).eval a * (a + k) := by
          rw [← ascPochhammer_succ_left_eval, ascPochhammer_succ_eval]
        have hpm_k : (a + (m + 1 : ℕ)) * (ascPochhammer K k).eval (a + (m + 2 : ℕ)) =
            (ascPochhammer K k).eval (a + (m + 1 : ℕ)) * (a + (m + 1 : ℕ) + k) := by
          rw [show a + ((m + 2 : ℕ) : K) = (a + ((m + 1 : ℕ) : K)) + 1 by push_cast; ring,
            ← ascPochhammer_succ_left_eval, ascPochhammer_succ_eval]
        rw [show (a + 1) + ((m + 1 : ℕ) : K) = a + ((m + 2 : ℕ) : K) by push_cast; ring]
        field_simp [hpk1, hpk2, hpb, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
        linear_combination (ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval b *
          ((ascPochhammer K k).eval (a + (m + 1 : ℕ)) * hpa_k -
            (ascPochhammer K k).eval a * hpm_k)
      have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hs := mpSum_recurrence n (m + 1) (a := a) (b := b) (fun j hj ↦ ha j (by omega))
      have hab_ne1 := ascPochhammer_eval_ne_zero_lt hab_m1
      have hab_ne2 := ascPochhammer_eval_ne_zero_lt hab
      have hab_ne3 := ascPochhammer_eval_ne_zero_lt hab1_m1
      have hf1 : (a + (m + 1 : ℕ)) * ((ascPochhammer K (m + 1)).eval a /
          (ascPochhammer K (m + 1)).eval (a - b)) =
          ((ascPochhammer K (m + 2)).eval a / (ascPochhammer K (m + 2)).eval (a - b)) *
            (a - b + (m + 1 : ℕ)) := by
        rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) (a - b),
          mul_div_assoc', div_mul_eq_mul_div,
          div_eq_div_iff hab_ne1 (mul_ne_zero hab_ne1 (hab (m + 1) (by omega)))]
        ring
      have hf2 : a * ((ascPochhammer K (m + 1)).eval (a + 1) /
          (ascPochhammer K (m + 1)).eval ((a + 1) - b)) =
          ((ascPochhammer K (m + 2)).eval a / (ascPochhammer K (m + 2)).eval (a - b)) *
            (a - b) := by
        rw [ascPochhammer_succ_left_eval a (m + 1),
          show (ascPochhammer K (m + 2)).eval (a - b) =
            (a - b) * (ascPochhammer K (m + 1)).eval (a + 1 - b) by
            rw [ascPochhammer_succ_left_eval (a - b) (m + 1)]; congr 2; ring]
        field_simp [hab_ne2, hab_ne3, show a - b ≠ 0 by simpa using hab 0 (by omega)]
      have hlin : (a - b + ((m + 1 : ℕ) : K)) * ((ascPochhammer K n).eval 1 /
            (ascPochhammer K n).eval (1 + b) - (b / a) * ∑ l ∈ range (m + 1), mpTerm n a b l) -
          (a - b) * ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
            (b / (a + 1)) * ∑ l ∈ range (m + 1), mpTerm n (a + 1) b l) =
          ((m + 1 : ℕ) : K) * ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
            (b / a) * ∑ l ∈ range (m + 2), mpTerm n a b l) := by
        have ha_div : (a - b) * (b / (a + 1)) = b * (a * (a - b) / (a + 1)) / a := by
          field_simp [ha0, ha1]
        have hs' : (a - b + ((m + 1 : ℕ) : K)) * (∑ l ∈ range (m + 1), mpTerm n a b l) -
            a * (a - b) / (a + 1) * (∑ l ∈ range (m + 1), mpTerm n (a + 1) b l) =
            ((m + 1 : ℕ) : K) * (∑ l ∈ range (m + 2), mpTerm n a b l) := by simpa using hs
        linear_combination (-b / a) * hs' + (∑ l ∈ range (m + 1), mpTerm n (a + 1) b l) * ha_div
      refine mul_left_cancel₀ hm1_ne ?_
      rw [hrec_lhs, ih1, ih2]
      change (a + ((m + 1 : ℕ) : K)) * ((ascPochhammer K (m + 1)).eval a /
          (ascPochhammer K (m + 1)).eval (a - b) *
          ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
            (b / a) * ∑ l ∈ range (m + 1), mpTerm n a b l)) -
        a * ((ascPochhammer K (m + 1)).eval (a + 1) /
          (ascPochhammer K (m + 1)).eval ((a + 1) - b) *
          ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
            (b / (a + 1)) * ∑ l ∈ range (m + 1), mpTerm n (a + 1) b l)) =
        ((m + 1 : ℕ) : K) * (((ascPochhammer K (m + 2)).eval a /
          (ascPochhammer K (m + 2)).eval (a - b)) *
          ((ascPochhammer K n).eval 1 / (ascPochhammer K n).eval (1 + b) -
            (b / a) * ∑ l ∈ range (m + 2), mpTerm n a b l))
      rw [← mul_assoc _ _ (_ - _), hf1, ← mul_assoc a, hf2]
      linear_combination ((ascPochhammer K (m + 2)).eval a /
        (ascPochhammer K (m + 2)).eval (a - b)) * hlin

/-- **Specialization `c = 1` (unnumbered `equation*`, `main.tex:355-363`, first equality)**
over `ℂ`: for `γ + 1 + k ≠ 0` and `γ + β + k ≠ 0` (`∀ k < n`), `M_n(x; β, 1, γ)` is independent
of `x` and equals `((γ + 1)_n * (γ + β)_n / n!) * ₃F₂(-n, γ + β - 1, γ; γ + β, γ + 1 | 1)`. -/
theorem eval_assocMeixner_c_one_eq_3F2 (β γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + 1 + (k : ℂ) ≠ 0) (hγβ : ∀ k < n, γ + β + (k : ℂ) ≠ 0) :
    (assocMeixner β 1 γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + 1) * (ascPochhammer ℂ n).eval (γ + β) / (n ! : ℂ)) *
        terminatingGeneralized n ![-(n : ℂ), γ + β - 1, γ] ![γ + β, γ + 1] 1 := by
  rw [eval_assocMeixner_eq_closedForm_poleFree β 1 γ x n one_ne_zero hγ hγβ, inv_one, one_pow,
    one_mul, sub_self, sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk])
      (fun h0 ↦ absurd (mem_range.mpr (Nat.zero_lt_succ _)) h0)]
  simp only [pow_zero, ascPochhammer_zero, eval_one, one_mul, mul_one, Nat.sub_zero,
    Nat.cast_zero, zero_sub, add_zero, terminatingGeneralized_def, generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_one]
  congr 1; refine sum_congr rfl fun k _ ↦ by ring

/-- **Specialization `c = 1` (unnumbered `equation*`, `main.tex:355-363`, second equality)**
over any field `K`: for `β ≠ 1`,
`M_n(x; β, 1, γ) = (β - 1)⁻¹ * ((γ + β - 1)_{n+1} - (γ)_{n+1})`. -/
theorem eval_assocMeixner_c_one_eq_sub_pochhammer {K : Type*} [Field K] (β γ x : K) (n : ℕ)
    (hβ : β ≠ 1) :
    (assocMeixner β 1 γ n).eval x =
      (β - 1)⁻¹ *
        ((ascPochhammer K (n + 1)).eval (γ + β - 1) - (ascPochhammer K (n + 1)).eval γ) := by
  have h := mul_eval_assocMeixner_one_right β γ x n; rw [← h]; field_simp [sub_ne_zero.mpr hβ]

/-- **Specialization `c = 1` (unnumbered `equation*`, `main.tex:355-363`, first equality over
`[Field K] [CharZero K]`)** when `β ≠ 1`, `γ + 1 + k ≠ 0`, and `γ + β + k ≠ 0` (`∀ k < n`). -/
theorem eval_assocMeixner_c_one_eq_3F2_of_ne_one {K : Type*} [Field K] [CharZero K]
    (β γ x : K) (n : ℕ) (hβ : β ≠ 1) (hγ : ∀ k < n, γ + 1 + (k : K) ≠ 0)
    (hγβ : ∀ k < n, γ + β + (k : K) ≠ 0) :
    (assocMeixner β 1 γ n).eval x =
      ((ascPochhammer K n).eval (γ + 1) * (ascPochhammer K n).eval (γ + β) / (n ! : K)) *
        terminatingGeneralized n ![-(n : K), γ + β - 1, γ] ![γ + β, γ + 1] 1 := by
  have h3f2 := terminating3F2_unit_shift_eq n (a := γ + β - 1) (b := γ)
    (fun h ↦ hβ (by linear_combination -h))
    (fun k hk ↦ by simpa [sub_add_cancel] using hγβ k hk) hγ
  rw [show γ + β - 1 + 1 = γ + β by ring] at h3f2
  rw [eval_assocMeixner_c_one_eq_sub_pochhammer β γ x n hβ, h3f2,
    ascPochhammer_succ_left_eval (γ + β - 1) n, ascPochhammer_succ_left_eval γ n,
    show γ + β - 1 + 1 = γ + β by ring]
  have hne1 := ascPochhammer_eval_ne_zero_lt hγβ
  have hne2 := ascPochhammer_eval_ne_zero_lt hγ
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have h1β : γ - (γ + β - 1) ≠ 0 := fun h ↦ hβ1 (by linear_combination -h)
  field_simp [hne1, hne2, hfac, hβ1, h1β]; ring

/-- **Non-vacuity witness** simultaneously inhabiting the hypotheses and nontrivial evaluations of
`\eqref{m_n}`, Corollary 2.2 `\eqref{sum_fin_4F3}`, `\eqref{3F2_pocha}`, the unnumbered
`equation*` (`main.tex:319-340`), the Miller–Paris `equation*` (`main.tex:343-352`), and the
`c = 1` `equation*` (`main.tex:355-363`). -/
theorem identities_nonvacuity :
    ((1 / 2 : ℝ) < 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧
      (∀ k : ℕ, (1 / 2 : ℝ) + k ≠ 0) ∧ (∀ k : ℕ, 2 - (1 / 2 : ℝ) + k ≠ 0) ∧
      (assocMeixner (1 / 2 : ℝ) 2 1 1).eval 1 = 5 / 2) ∧
    ((0 : ℝ) < 1 ∧ (-1 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≠ 0 ∧ |(1 / 2 : ℝ)| < 1 ∧
      (∀ k : ℤ, (1 / 2 : ℝ) - 1 ≠ k) ∧ (∀ j : ℕ, j < 1 → (1 : ℝ) + 1 + j ≠ 0) ∧
      ∑ k ∈ range 2, (1 / 2 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (-(1 : ℝ)) * (ascPochhammer ℝ k).eval (1 + 1) /
            ((ascPochhammer ℝ k).eval (1 + 1) * (ascPochhammer ℝ k).eval (1 / 2 + 1))) *
          terminating4F3One (1 - k) ((1 : ℝ) + 1 + k) 1 (1 / 2) (1 + 1) (1 / 2 + 1 + k)
            (1 + 1 + k) = 1 / 2) ∧
    ((2 : ℚ) ≠ 1 ∧ (∀ k : ℕ, k < 1 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0) ∧
      (∀ k : ℕ, k < 1 → (2 : ℚ) + 1 + (k : ℚ) ≠ 0) ∧
      terminatingGeneralized 1 ![-(1 : ℚ), 1, 2] ![1 + 1, 2 + 1] 1 = 2 / 3) ∧
    ((3 : ℚ) ≠ 0 ∧ (∀ j : ℕ, j < 3 → (3 : ℚ) + 1 + (j : ℚ) ≠ 0) ∧
      (∀ k : ℕ, k < 1 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0) ∧
      (∀ l : ℕ, l < 2 → (3 : ℚ) - 1 + (l : ℚ) ≠ 0) ∧
      terminatingGeneralized 1 ![-(1 : ℚ), 3, 1] ![3 + 2, 1 + 1] 1 = 7 / 10) ∧
    ((assocMeixner (1 / 2 : ℂ) 1 1 1).eval 1 = 5 / 2) := by
  refine ⟨⟨by norm_num, by norm_num, fun k ↦ by positivity, fun k h ↦ by linarith, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun k hk ↦ by
      have : -(1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : -(1 : ℝ) = 2 * k)
      omega, fun j _ ↦ by positivity, ?_⟩,
    ⟨by norm_num, fun k _ ↦ by positivity, fun k _ ↦ by positivity, ?_⟩,
    ⟨by norm_num, fun j _ ↦ by positivity, fun k _ ↦ by positivity,
      fun l _ h ↦ by have : (0 : ℚ) ≤ l := Nat.cast_nonneg l; linarith, ?_⟩, ?_⟩
  · rw [assocMeixner_one]; norm_num
  · rw [sum_range_succ, sum_range_one]
    simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, one_div, pow_one, ascPochhammer_one,
      eval_X]
    norm_num [terminating4F3One_one, terminating4F3One_zero]
  · have h := terminating3F2_unit_shift_eq 1 (a := (1 : ℚ)) (b := 2) (by norm_num)
      (fun k _ ↦ by positivity) (fun k _ ↦ by positivity)
    norm_num [ascPochhammer_one] at h ⊢; exact h
  · have h := terminating3F2_miller_paris 2 1 (a := (3 : ℚ)) (b := 1) (by norm_num)
      (fun j _ ↦ by positivity) (fun k _ ↦ by positivity)
      (fun l _ hl ↦ by have : (0 : ℚ) ≤ l := Nat.cast_nonneg l; linarith)
    simp only [ascPochhammer_one, ascPochhammer_succ_eval, eval_X, sum_range_succ, sum_range_zero,
      zero_add, ascPochhammer_zero, eval_one] at h
    norm_num at h ⊢; exact h
  · rw [eval_assocMeixner_c_one_eq_sub_pochhammer (1 / 2 : ℂ) 1 1 1 (by norm_num)]
    simp [ascPochhammer_succ_eval, ascPochhammer_one]; norm_num

end SpecialCases

end Papers.arxiv_2103_08367

end
