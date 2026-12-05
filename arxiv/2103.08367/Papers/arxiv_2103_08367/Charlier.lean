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

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedCharlier
public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertPhi1
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Associated Charlier Polynomials: Limits, Closed Forms, and Generating Functions

This module formalizes Section 3.1 (and the corresponding proof in Section 5) of Khalid Ahbli,
*Closed-form expressions, generating function and Mehler-Heine type formula for the associated
Meixner polynomials and some applications* (`arXiv:2103.08367v1`), establishing:

1. **Meixner-to-Charlier limit** (`(3.1)-(3.2)`): asymptotic Pochhammer ratio limits and the
   confluent limit from `Polynomial.assocMeixner` to `Polynomial.assocCharlier`.
2. **Generating function, ODE, and integral representation** (`Proposition 3.1`, `(3.6)-(3.12)`):
   the Euler-operator relation for `humbertPhi1 a b (a + 1)`, the differential equation `(3.8)`
   for the associated Charlier generating function, `\eqref{gener_ACP}` (`(3.6)`),
   `\eqref{gener_CP}` (`(3.7)`), and the Euler integral representation `\eqref{int_repr_GF_ACP}`
   (`(3.11)-(3.12)`).
3. **Closed-form expressions** (`\eqref{ACP_exp}` `(3.3)`, `\eqref{3F2_trans}` `(3.4)`,
   `\eqref{ACP_exp2}` `(3.5)`): Sheppard's terminating `₃F₂(1)` transformation, pole-free and
   terminating `₃F₂(1)` closed forms for `Polynomial.assocCharlier` over `ℂ` and `ℝ` (`a > 0`).
4. **Corollary 3.1 and erratum** (`(3.13)-(3.14)`, `\eqref{gener_2_CP}`): bilinear Charlier
   expansion, weighted Charlier generating function away from nonpositive integer `γ`, its
   `n = 0`-repaired version valid at `γ = 0`, and a pole counterexample refuting the
   `(γ arbitrary)` claim at `γ = -1`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology NNReal

namespace Papers.arxiv_2103_08367

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_ne_zero_of_lt {K : Type*} [Field K] {c : K} (n : ℕ)
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_lt n fun k _ ↦ hc k

private lemma ascPochhammer_eval_add_split {K : Type*} [Field K] (a : K) (m n : ℕ) :
    (ascPochhammer K (m + n)).eval a =
      (ascPochhammer K m).eval a * (ascPochhammer K n).eval (a + m) := by
  have h1 : (X + (m : K[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ K) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_succ_left_eval {K : Type*} [Field K] (n : ℕ) (a : K) :
    (ascPochhammer K (n + 1)).eval a = a * (ascPochhammer K n).eval (a + 1) := by
  have h1 : (X + 1 : K[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ K) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_neg_natCast_eq {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer K k).eval (-(n : K)) = (-1 : K) ^ k * ((n ! : K) / ((n - k)! : K)) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hkn
    have hfac1 : ((n - k)! : K) = ((n - k : ℕ) : K) * ((n - (k + 1))! : K) := by
      have hm := Nat.mul_factorial_pred (Nat.sub_pos_of_lt hkn).ne'
      rw [show n - k - 1 = n - (k + 1) by omega] at hm
      exact_mod_cast hm.symm
    have hfac_ne : ((n - (k + 1))! : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - (k + 1)).factorial_ne_zero
    have hdiff_ne : ((n - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsubc : -(n : K) + (k : K) = -((n - k : ℕ) : K) := by rw [Nat.cast_sub hk]; ring
    rw [ascPochhammer_succ_eval, ih hk, pow_succ, hsubc, hfac1]
    field_simp [hfac_ne, hdiff_ne]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    {j n : ℕ} (hjn : j ≤ n) : (ascPochhammer K j).eval (-(n : K)) ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_lt j fun k hk h0 ↦
    (lt_of_lt_of_le hk hjn).ne (Nat.cast_injective (by linear_combination -h0)).symm

private lemma ofReal_ascPochhammer_eval (r : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (r : ℂ) := by
  change Complex.ofRealHom ((ascPochhammer ℝ k).eval r) = _
  rw [← eval_map_apply, ascPochhammer_map]; rfl

private lemma ofReal_eval_assocCharlier (a γ x : ℝ) (n : ℕ) :
    (((assocCharlier a γ n).eval x : ℝ) : ℂ) =
      (assocCharlier (a : ℂ) (γ : ℂ) n).eval (x : ℂ) := by
  change Complex.ofRealHom ((assocCharlier a γ n).eval x) = _
  rw [← eval_map_apply, map_assocCharlier]; rfl

private lemma ofReal_terminatingGeneralized {p q : ℕ} (m : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (z : ℝ) : ((Hypergeometric.terminatingGeneralized m a b z : ℝ) : ℂ) =
      Hypergeometric.terminatingGeneralized m (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ))
        (z : ℂ) := by
  change Complex.ofRealHom _ = _; rw [Hypergeometric.map_terminatingGeneralized]; rfl

private lemma continuous_ascPochhammer_eval (k : ℕ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (fun z ↦ (ascPochhammer ℂ k).eval (f z)) := by
  induction k with
  | zero => simpa using continuous_const
  | succ k ih => simp_rw [ascPochhammer_succ_eval]; exact ih.mul (hf.add continuous_const)

private lemma continuous_eval_assocCharlier (a x : ℂ) (n : ℕ) :
    Continuous (fun γ : ℂ ↦ (assocCharlier a γ n).eval x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [assocCharlier_zero, eval_one]; exact continuous_const
    · simp_rw [Nat.zero_add, assocCharlier_one, eval_mul, eval_add, eval_neg, eval_X, eval_C]
      exact continuous_const.mul (continuous_const.add (continuous_id.add continuous_const))
    · simp only [assocCharlier_succ_succ, eval_mul, eval_C, eval_sub, eval_add, eval_neg, eval_X]
      have hlin : Continuous (fun γ : ℂ ↦ -x + ((k : ℂ) + 1 + γ + a)) :=
        continuous_const.add ((continuous_const.add continuous_id).add continuous_const)
      exact continuous_const.mul ((hlin.mul (ih (k + 1) (Nat.lt_succ_self (k + 1)))).sub
        ((continuous_const.add continuous_id).mul
          (ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))))))

private lemma continuousAt_range_sum {f : ℕ → ℂ → ℂ} {γ : ℂ} (m : ℕ)
    (hf : ∀ k < m, ContinuousAt (f k) γ) : ContinuousAt (fun z ↦ ∑ k ∈ range m, f k z) γ := by
  induction m with
  | zero => simp [continuousAt_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

private lemma eq_of_nhdsWithin_zero_eq (f g : ℂ → ℂ) {γ : ℂ}
    (hf : ContinuousAt f γ) (hg : ContinuousAt g γ)
    (heq : (fun ε : ℝ ↦ f (γ + ε)) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ g (γ + ε)) : f γ = g γ := by
  have hcoe : Tendsto (fun ε : ℝ ↦ γ + (ε : ℂ)) (𝓝[>] 0) (𝓝 γ) := by
    have hc : Continuous (fun ε : ℝ ↦ γ + (ε : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((hf.tendsto.comp hcoe).congr' heq) (hg.tendsto.comp hcoe)

private lemma eventually_nhdsWithin_all_add_ne_zero (c : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, c + (ε : ℂ) + k ≠ 0 := by
  let K : ℕ := ⌈‖c‖⌉₊ + 1
  let δk : ℕ → ℝ := fun k ↦ if (c + k).re < 0 then -(c + k).re else 1
  let δ : ℝ := min 1 ((range K).inf' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ δk)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by
    dsimp only [δk]; split_ifs with h <;> linarith)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε_ball hε_pos
  rw [Set.mem_Ioi] at hε_pos
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le] at hε_ball
  intro k h0
  have hre0 : (c + k).re + ε = 0 := by
    have hre := congrArg Complex.re h0
    rwa [add_right_comm, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  by_cases hk : k < K
  · have hεk : ε < δk k :=
      lt_of_lt_of_le hε_ball ((min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hk)))
    dsimp only [δk] at hεk; split_ifs at hεk <;> linarith
  · have hre_pos : 0 < (c + k).re := by
      have h1 : -c.re ≤ ‖c‖ := (neg_le_abs c.re).trans (Complex.abs_re_le_norm c)
      have h2 : ‖c‖ ≤ (⌈‖c‖⌉₊ : ℝ) := Nat.le_ceil ‖c‖
      have hk_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp hk)
      rw [Complex.add_re, Complex.natCast_re]; push_cast [K] at *; linarith
    linarith

private lemma exists_pos_le_norm_add_nat (c : ℂ) (hc : ∀ m : ℕ, c + m ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, d ≤ ‖c + m‖ := by
  let K : ℕ := ⌈‖c‖⌉₊ + 2
  let d : ℝ := min 1 ((range K).inf' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ fun m ↦ ‖c + m‖)
  refine ⟨d, lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun m _ ↦ norm_pos_iff.mpr (hc m)),
    fun m ↦ ?_⟩
  by_cases hm : m < K
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hm))
  · have htri : (m : ℝ) ≤ ‖c + m‖ + ‖c‖ := by
      calc (m : ℝ) = ‖(m : ℂ)‖ := (Complex.norm_natCast m).symm
        _ = ‖(c + m) + (-c)‖ := by ring_nf
        _ ≤ ‖c + m‖ + ‖-c‖ := norm_add_le _ _
        _ = ‖c + m‖ + ‖c‖ := by rw [norm_neg]
    have hceil : ‖c‖ + 2 ≤ (K : ℝ) := by have := Nat.le_ceil ‖c‖; push_cast [K]; linarith
    have hm_real : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (not_lt.mp hm)
    exact (min_le_left _ _).trans (by linarith)

private lemma norm_div_add_nat_le (γ : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) :
    ∃ Cγ : ℝ, 1 ≤ Cγ ∧ ∀ j : ℕ,
      ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1)‖ ≤ Cγ := by
  by_cases hγ0 : γ = 0
  · refine ⟨1, le_rfl, fun j ↦ ?_⟩
    cases j with
    | zero => simp
    | succ j => rw [hγ0, ascPochhammer_ne_zero_eval_zero ℂ (Nat.succ_ne_zero j)]; simp
  · have hγ_all : ∀ n : ℕ, γ + n ≠ 0 := fun n ↦ by
      cases n with
      | zero => simpa using hγ0
      | succ n => exact fun h0 ↦ hγ n (by push_cast at h0 ⊢; linear_combination h0)
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_le_norm_add_nat γ hγ_all
    refine ⟨max 1 (‖γ‖ / d), le_max_left _ _, fun j ↦ ?_⟩
    have hne := ascPochhammer_eval_ne_zero_of_forall hγ j
    have hmul : (ascPochhammer ℂ j).eval γ * (γ + j) = γ * (ascPochhammer ℂ j).eval (γ + 1) := by
      rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left_eval]
    have hpoch : (ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1) = γ / (γ + j) := by
      field_simp [hγ_all j, hne]; exact hmul
    rw [hpoch, norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg γ) hd_pos (hd j)).trans (le_max_right _ _)

private lemma summable_norm_of_hasSum_ball {c : ℕ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w))
    {t : ℂ} (ht : ‖t‖ < R) : Summable (fun n : ℕ ↦ ‖c n * t ^ n‖) := by
  let r : ℝ := (‖t‖ + R) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg t]
  have htr : ‖t‖ < r := by dsimp [r]; linarith
  have hra : ‖(r : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; dsimp [r]; linarith
  have hlim := (hg (r : ℂ) hra).summable.tendsto_atTop_zero.norm; simp only [norm_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M : ℝ := max 1 ((range (N + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦
    ‖c k * (r : ℂ) ^ k‖)
  refine ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr0.le)
    ((div_lt_one hr0).mpr htr)).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hMn : ‖c n * (r : ℂ) ^ n‖ ≤ M := by
    by_cases hn : n < N + 1
    · exact (le_sup' (fun k ↦ ‖c k * (r : ℂ) ^ k‖) (mem_range.mpr hn)).trans (le_max_right _ _)
    · have h1 := hN n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le.trans (le_max_left _ _)
  rw [show ‖c n * t ^ n‖ = ‖c n * (r : ℂ) ^ n‖ * (‖t‖ / r) ^ n by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr0.ne']]
  exact mul_le_mul_of_nonneg_right hMn (pow_nonneg (by positivity) n)

private lemma hasSum_cauchyProduct_ball {c₁ c₂ : ℕ → ℂ} {g₁ g₂ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h₁ : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c₁ n * w ^ n) (g₁ w))
    (h₂ : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c₂ n * w ^ n) (g₂ w))
    {t : ℂ} (ht : ‖t‖ < R) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ range (n + 1), c₁ k * c₂ (n - k)) * t ^ n) (g₁ t * g₂ t) := by
  have hmul := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_of_hasSum_ball hR h₁ ht) (summable_norm_of_hasSum_ball hR h₂ ht)
  rw [(h₁ t ht).tsum_eq, (h₂ t ht).tsum_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show t ^ n = t ^ k * t ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]; ring

private lemma differentiableAt_of_hasSum_ball {c : ℕ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) : DifferentiableAt ℂ g z := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr_lt ↦ ?_
    have hr_real : (r : ℝ) < R := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr_lt
    have hw : ‖((r : ℝ) : ℂ)‖ < R := by
      rwa [Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg r)]
    have hlim := (hg ((r : ℝ) : ℂ) hw).summable.tendsto_atTop_zero.norm
    simp only [norm_zero] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    let C : ℝ := max 1 ((range (N + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos N)⟩
      fun k ↦ ‖c k‖ * (r : ℝ) ^ k)
    refine FormalMultilinearSeries.le_radius_of_bound p C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    by_cases hn : n < N
    · exact (le_sup' (fun k ↦ ‖c k‖ * (r : ℝ) ^ k) (mem_range.mpr (Nat.lt_succ_of_lt hn))).trans
        (le_max_right _ _)
    · have h1 := hN n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg r)] at h1
      exact h1.le.trans (le_max_left _ _)
  have hfps : HasFPowerSeriesOnBall g p 0 (ENNReal.ofReal R) :=
    ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ by
      have hy_norm : ‖y‖ < R := by
        rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff hR] at hy
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
        using hg y hy_norm⟩
  refine (hfps.analyticOnNhd z ?_).differentiableAt
  rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff hR]

private lemma eq_zero_of_hasSum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) 0) (n : ℕ) : c n = 0 := by
  have hiter := Complex.iteratedDeriv_powerSeries hR n hc (z := 0) (by simpa using hR)
  rw [iteratedDeriv_const] at hiter
  have hval : (∑' k : ℕ, ((k + n).descFactorial n : ℂ) * c (k + n) * (0 : ℂ) ^ k) =
      (n ! : ℂ) * c n := by
    rw [tsum_eq_single 0]; · simp [Nat.descFactorial_self]
    · intro k hk; simp [zero_pow hk]
  rw [hval] at hiter
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (by simpa using hiter.symm)

private lemma humbertPhi1_zero_first (b x y : ℂ) : Hypergeometric.humbertPhi1 0 b 1 x y = 1 := by
  rw [Hypergeometric.humbertPhi1_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hmn
    rw [Hypergeometric.humbertPhi1Coeff_def,
      ascPochhammer_ne_zero_eval_zero ℂ (fun h ↦ hmn (by ext <;> omega))]; simp

/-! ### Section 1: Meixner-to-Charlier Limit (`(3.1)-(3.2)`) -/

section MeixnerToCharlierLimit

private lemma tendsto_inv_norm_atTop :
    Tendsto (fun β : ℂ ↦ β⁻¹) (comap norm atTop) (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (tendsto_inv_atTop_zero.comp tendsto_comap).congr fun β ↦ (norm_inv β).symm

private lemma tendsto_linear_div_linear (c₁ d₁ : ℂ) {c₂ : ℂ} (hc₂ : c₂ ≠ 0) (d₂ : ℂ) :
    Tendsto (fun β : ℂ ↦ (c₁ * β + d₁) / (c₂ * β + d₂))
      (comap norm atTop) (nhds (c₁ / c₂)) := by
  have hnum : Tendsto (fun β : ℂ ↦ c₁ + d₁ * β⁻¹) (comap norm atTop) (nhds c₁) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_norm_atTop)
  have hden : Tendsto (fun β : ℂ ↦ c₂ + d₂ * β⁻¹) (comap norm atTop) (nhds c₂) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_norm_atTop)
  refine (hnum.div hden hc₂).congr' ?_
  filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_comap (0 : ℂ)] with β hβ
  simp only [Pi.div_apply]; field_simp [hβ]

/-- **Limit formula `(3.2)` (`\eqref{limit_pocha}`)**: for fixed `x, y, b : ℂ` with `y ≠ 0` and
all `k : ℕ`, `(β * x) ^ k / (β * y + b)_k → (x / y) ^ k` as `‖β‖ → ∞`. -/
theorem tendsto_pow_div_ascPochhammer (x : ℂ) {y : ℂ} (hy : y ≠ 0) (b : ℂ) (k : ℕ) :
    Tendsto (fun β : ℂ ↦ (β * x) ^ k / (ascPochhammer ℂ k).eval (β * y + b))
      (comap norm atTop) (nhds ((x / y) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod := ih.mul (tendsto_linear_div_linear x 0 hy (b + k))
    rw [← pow_succ] at hprod
    refine hprod.congr fun β ↦ ?_
    rw [pow_succ, ascPochhammer_succ_eval, div_mul_div_comm]; congr 1 <;> ring

/-- **Pochhammer-numerator variant of `(3.2)`**: for fixed `x, y, b : ℂ` with `y ≠ 0` and all
`k : ℕ`, `(β * x)_k / (β * y + b)_k → (x / y) ^ k` as `‖β‖ → ∞`. -/
theorem tendsto_ascPochhammer_mul_pow_div_ascPochhammer (x : ℂ) {y : ℂ} (hy : y ≠ 0)
    (b : ℂ) (k : ℕ) :
    Tendsto
      (fun β : ℂ ↦ (ascPochhammer ℂ k).eval (β * x) / (ascPochhammer ℂ k).eval (β * y + b))
      (comap norm atTop) (nhds ((x / y) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprod := ih.mul (tendsto_linear_div_linear x k hy (b + k))
    rw [← pow_succ] at hprod
    refine hprod.congr fun β ↦ ?_
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, div_mul_div_comm]; congr 1 <;> ring

/-- **Meixner-to-Charlier limit `(3.1)` (`\eqref{LR_CM}`)**: for `a ≠ 0`, `γ, x : ℂ`, and `n : ℕ`,
`((γ + β)_n)⁻¹ * M_n(x; β, a / (a + β), γ) → C_n(x; a, γ)` as `‖β‖ → ∞`. -/
theorem tendsto_eval_assocMeixner_div_eq_assocCharlier {a : ℂ} (ha : a ≠ 0) (γ x : ℂ) (n : ℕ) :
    Tendsto
      (fun β : ℂ ↦ ((ascPochhammer ℂ n).eval (γ + β))⁻¹ *
        (assocMeixner β (a / (a + β)) γ n).eval x)
      (comap norm atTop) (nhds ((assocCharlier a γ n).eval x)) := by
  have h11 : ∀ c₁ c₂ : ℂ, Tendsto (fun β : ℂ ↦ (β + c₁) / (β + c₂))
      (comap norm atTop) (nhds 1) := fun c₁ c₂ ↦ by
    simpa [one_mul, div_one] using tendsto_linear_div_linear 1 c₁ one_ne_zero c₂
  have h01 : ∀ c₁ c₂ : ℂ, Tendsto (fun β : ℂ ↦ c₁ / (β + c₂))
      (comap norm atTop) (nhds 0) := fun c₁ c₂ ↦ by
    simpa [zero_mul, zero_add, one_mul, zero_div] using
      tendsto_linear_div_linear 0 c₁ one_ne_zero c₂
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [assocMeixner_zero, assocCharlier_zero]
    · have hsum : Tendsto (fun β : ℂ ↦ (β + 0) / (β + γ) * (a⁻¹ * (-x + γ + a)) +
          2 * γ / (β + γ)) (comap norm atTop) (nhds (1 * (a⁻¹ * (-x + γ + a)) + 0)) :=
        ((h11 0 γ).mul_const _).add (h01 (2 * γ) γ)
      rw [show (1 : ℂ) * (a⁻¹ * (-x + γ + a)) + 0 = (assocCharlier a γ 1).eval x by
        simp only [assocCharlier_one, eval_mul, eval_C, eval_add, eval_neg, eval_X]; ring] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_comap (-a),
        eventually_ne_of_tendsto_norm_atTop tendsto_comap (-γ)] with β hβa hβγ
      have haβ : a + β ≠ 0 := fun h ↦ hβa (by linear_combination h)
      have hγβ : γ + β ≠ 0 := fun h ↦ hβγ (by linear_combination h)
      have hβγ' : β + γ ≠ 0 := fun h ↦ hγβ (by linear_combination h)
      rw [Nat.zero_add, assocMeixner_one, ascPochhammer_one, eval_X]
      simp only [eval_mul, eval_C, eval_add, eval_X]
      field_simp [ha, haβ, hγβ, hβγ']; ring
    · have hc1 := ((h11 0 ((m : ℂ) + 1 + γ)).const_mul (a⁻¹ * (-x + m + 1 + γ + a))).add
        (h01 (2 * ((m : ℂ) + 1 + γ)) ((m : ℂ) + 1 + γ))
      have hc0 := (h11 a ((m : ℂ) + 1 + γ)).const_mul (a⁻¹ * ((m : ℂ) + 1 + γ))
      have hcomb := (hc1.mul (ih (m + 1) (Nat.lt_succ_self (m + 1)))).sub
        (hc0.mul (ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))))
      have hlim : (a⁻¹ * (-x + m + 1 + γ + a) * 1 + 0) * (assocCharlier a γ (m + 1)).eval x -
          a⁻¹ * ((m : ℂ) + 1 + γ) * 1 * (assocCharlier a γ m).eval x =
          (assocCharlier a γ (m + 2)).eval x := by
        simp only [assocCharlier_succ_succ, eval_mul, eval_C, eval_sub, eval_add, eval_neg, eval_X]
        ring
      rw [hlim] at hcomb
      have hev_all : ∀ᶠ β : ℂ in comap norm atTop, ∀ k : Fin (m + 2), γ + β + k ≠ 0 :=
        eventually_all.mpr fun k ↦ (eventually_ne_of_tendsto_norm_atTop tendsto_comap
          (-(γ + k))).mono fun β hβ h0 ↦ hβ (by linear_combination h0)
      refine hcomb.congr' ?_
      filter_upwards [eventually_ne_of_tendsto_norm_atTop tendsto_comap (-a), hev_all]
        with β hβa hβ_fin
      have haβ : a + β ≠ 0 := fun h ↦ hβa (by linear_combination h)
      have hc_ne : a / (a + β) ≠ 0 := div_ne_zero ha haβ
      have hm_ne : (ascPochhammer ℂ m).eval (γ + β) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_lt m fun k hk ↦ hβ_fin ⟨k, by omega⟩
      have hp1 : γ + β + ((m : ℂ) + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hβ_fin ⟨m + 1, by omega⟩
      have hp0 : γ + β + (m : ℂ) ≠ 0 := hβ_fin ⟨m, by omega⟩
      have hrec := eval_assocMeixner_add_two β hc_ne γ x m
      have hrec' : (assocMeixner β (a / (a + β)) γ (m + 2)).eval x =
          (((a / (a + β) - 1) * x + (a / (a + β) + 1) * ((m : ℂ) + 1 + γ) +
              β * (a / (a + β))) * (assocMeixner β (a / (a + β)) γ (m + 1)).eval x -
            ((m : ℂ) + 1 + γ) * ((m : ℂ) + γ + β) *
              (assocMeixner β (a / (a + β)) γ m).eval x) / (a / (a + β)) := by
        rw [eq_div_iff hc_ne]; linear_combination hrec
      rw [ascPochhammer_succ_eval (m + 1), Nat.cast_add, Nat.cast_one,
        ascPochhammer_succ_eval m, hrec']
      generalize (assocMeixner β (a / (a + β)) γ (m + 1)).eval x = M1
      generalize (assocMeixner β (a / (a + β)) γ m).eval x = M0
      rw [show β + ((m : ℂ) + 1 + γ) = γ + β + ((m : ℂ) + 1) by ring]
      field_simp [ha, haβ, hm_ne, hp1, hp0]; ring

/-- Real `β → +∞` specialization of `(3.1)` (`\eqref{LR_CM}`) for `a > 0` (`γ, x : ℝ`). -/
theorem tendsto_eval_assocMeixner_div_eq_assocCharlier_real {a : ℝ} (ha : 0 < a) (γ x : ℝ) (n : ℕ) :
    Tendsto
      (fun β : ℝ ↦ ((ascPochhammer ℝ n).eval (γ + β))⁻¹ *
        (assocMeixner β (a / (a + β)) γ n).eval x)
      atTop (nhds ((assocCharlier a γ n).eval x)) := by
  have hC := tendsto_eval_assocMeixner_div_eq_assocCharlier (Complex.ofReal_ne_zero.mpr ha.ne')
    (γ : ℂ) (x : ℂ) n
  have hcoe : Tendsto (fun β : ℝ ↦ (β : ℂ)) atTop (comap norm atTop) :=
    tendsto_comap_iff.mpr <| tendsto_abs_atTop_atTop.congr
      fun β : ℝ ↦ by simp [Complex.norm_real, Real.norm_eq_abs]
  have hre := (Complex.reCLM.continuous.tendsto _).comp (hC.comp hcoe)
  rw [← ofReal_eval_assocCharlier, Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr fun β ↦ ?_
  have hM : (assocMeixner (β : ℂ) ((a : ℂ) / ((a : ℂ) + β)) (γ : ℂ) n).eval (x : ℂ) =
      (((assocMeixner β (a / (a + β)) γ n).eval x : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom ((assocMeixner β (a / (a + β)) γ n).eval x)
    rw [← eval_map_apply, map_assocMeixner]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_add]
  have hp : (ascPochhammer ℂ n).eval ((γ : ℂ) + β) =
      (((ascPochhammer ℝ n).eval (γ + β) : ℝ) : ℂ) := by
    rw [ofReal_ascPochhammer_eval, Complex.ofReal_add]
  simp only [Function.comp_apply, Complex.reCLM_apply, hM, hp, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end MeixnerToCharlierLimit

/-! ### Section 2: Generating Function (`Proposition 3.1`), ODE, and Integral Representation -/

section GeneratingFunction

private def humbertDiagCoeff (a b c c₁ c₂ : ℂ) (N : ℕ) : ℂ :=
  ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval c) *
    ∑ m ∈ range (N + 1),
      ((ascPochhammer ℂ m).eval b / (m ! : ℂ) * c₁ ^ m) * (c₂ ^ (N - m) / ((N - m)! : ℂ))

private lemma hasSum_humbertPhi1_comp_linear (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0)
    (c₁ c₂ : ℂ) {R : ℝ} (hc₁R : ‖c₁‖ * R < 1) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun N : ℕ ↦ humbertDiagCoeff a b c c₁ c₂ N * z ^ N)
      (Hypergeometric.humbertPhi1 a b c (c₁ * z) (c₂ * z)) := by
  have hc₁z : ‖c₁ * z‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.le (norm_nonneg c₁)) hc₁R
  let F : ℕ × ℕ → ℂ := fun mn ↦
    Hypergeometric.humbertPhi1Coeff a b c mn.1 mn.2 * (c₁ * z) ^ mn.1 * (c₂ * z) ^ mn.2
  let e : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun mn ↦ ⟨mn.1 + mn.2, ⟨mn.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨N, ⟨m, hm⟩⟩ ↦ by
        have hN : m + (N - m) = N := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
        exact Sigma.ext hN ((Fin.heq_ext_iff (congrArg Nat.succ hN)).mpr rfl)
      right_inv := fun ⟨m, n⟩ ↦ by simp }
  have hfib := ((Equiv.hasSum_iff e).mpr
    (Hypergeometric.hasSum_humbertPhi1 a b hc hc₁z (c₂ * z))).sigma
      fun N ↦ hasSum_fintype (fun m : Fin (N + 1) ↦ F (e ⟨N, m⟩))
  refine hfib.congr_fun fun N ↦ ?_
  have hsum_e : ∑ m : Fin (N + 1), F (e ⟨N, m⟩) = ∑ m ∈ range (N + 1), F (m, N - m) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  dsimp only [humbertDiagCoeff]
  rw [hsum_e, mul_sum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  have hadd : m + (N - m) = N := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))
  dsimp only [F]
  rw [Hypergeometric.humbertPhi1Coeff_def, hadd, mul_pow, mul_pow,
    show z ^ N = z ^ m * z ^ (N - m) by rw [← pow_add, hadd]]
  ring

/-- **Euler differential relation for `Φ₁(a, b; a + 1; c₁ z, c₂ z)`**: for `a, b, c₁, c₂ : ℂ`
with `(a + 1) + k ≠ 0` (`∀ k : ℕ`), `R > 0`, `‖c₁‖ * R < 1`, and `‖t‖ < R`,
`t * deriv (fun z ↦ Φ₁(a, b; a + 1; c₁ z, c₂ z)) t + a * Φ₁(a, b; a + 1; c₁ t, c₂ t) =
  a * (1 - c₁ t) ^ (-b) * exp(c₂ t)`. -/
theorem hasDerivAt_t_mul_humbertPhi1_succ (a b c₁ c₂ : ℂ) (ha : ∀ k : ℕ, (a + 1) + k ≠ 0)
    {R : ℝ} (hR : 0 < R) (hc₁R : ‖c₁‖ * R < 1) {t : ℂ} (ht : ‖t‖ < R) :
    t * deriv (fun z ↦ Hypergeometric.humbertPhi1 a b (a + 1) (c₁ * z) (c₂ * z)) t +
        a * Hypergeometric.humbertPhi1 a b (a + 1) (c₁ * t) (c₂ * t) =
      a * (1 - c₁ * t) ^ (-b) * Complex.exp (c₂ * t) := by
  let d : ℕ → ℂ := humbertDiagCoeff a b (a + 1) c₁ c₂
  have hf_sum : ∀ w : ℂ, ‖w‖ < R → HasSum (fun N : ℕ ↦ d N * w ^ N)
      (Hypergeometric.humbertPhi1 a b (a + 1) (c₁ * w) (c₂ * w)) := fun w hw ↦
    hasSum_humbertPhi1_comp_linear a b ha c₁ c₂ hc₁R hw
  have hcomb := (Complex.hasSum_eulerThetaOp_ball hR hf_sum ht).add ((hf_sum t ht).mul_left a)
  have hc₁t : ‖c₁ * t‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.le (norm_nonneg c₁)) hc₁R
  let u : ℕ → ℂ := fun m ↦ (ascPochhammer ℂ m).eval b / (m ! : ℂ) * (c₁ * t) ^ m
  let v : ℕ → ℂ := fun n ↦ (c₂ * t) ^ n / (n ! : ℂ)
  have hu_sum : HasSum u ((1 - c₁ * t) ^ (-b)) := Complex.hasSum_one_sub_cpow_neg b hc₁t
  have hv_sum : HasSum v (Complex.exp (c₂ * t)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (c₂ * t)
  have hu_norm : Summable (fun m ↦ ‖u m‖) := by
    have h1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n ↦ by
      rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n
    have hinj : Function.Injective (fun m : ℕ ↦ (m, 0)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    refine ((Hypergeometric.summable_norm_humbertPhi1 1 b h1 hc₁t 0).comp_injective hinj).congr
      fun m ↦ ?_
    have hm1 : (ascPochhammer ℂ m).eval (1 : ℂ) ≠ 0 := by
      rw [ascPochhammer_eval_one]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [u, Function.comp_apply, Hypergeometric.humbertPhi1Coeff_def, add_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
    rw [mul_div_mul_left _ _ hm1]
  have hv_norm : Summable (fun n ↦ ‖v n‖) :=
    (Real.summable_pow_div_factorial ‖c₂ * t‖).congr fun n ↦ by simp [v]
  have hprod := (hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm).mul_left a
  rw [hu_sum.tsum_eq, hv_sum.tsum_eq, ← mul_assoc] at hprod
  refine hcomb.unique (hprod.congr_fun fun N ↦ ?_)
  have hpoch : ((N : ℂ) + a) * ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval (a + 1)) =
      a := by
    have hne := ascPochhammer_eval_ne_zero_of_forall ha N
    have h1 : (ascPochhammer ℂ N).eval a * (a + (N : ℂ)) =
        a * (ascPochhammer ℂ N).eval (a + 1) := by
      rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left_eval]
    field_simp [hne]; linear_combination h1
  have hsum_eq : (∑ m ∈ range (N + 1),
        ((ascPochhammer ℂ m).eval b / (m ! : ℂ) * c₁ ^ m) * (c₂ ^ (N - m) / ((N - m)! : ℂ))) *
      t ^ N = ∑ m ∈ range (N + 1), u m * v (N - m) := by
    rw [sum_mul]; refine sum_congr rfl fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
    dsimp only [u, v]
    rw [mul_pow, mul_pow, show t ^ N = t ^ m * t ^ (N - m) by rw [← pow_add, Nat.add_sub_of_le hmN]]
    ring
  calc (N : ℂ) * d N * t ^ N + a * (d N * t ^ N)
      = (((N : ℂ) + a) * ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval (a + 1))) *
          ((∑ m ∈ range (N + 1), ((ascPochhammer ℂ m).eval b / (m ! : ℂ) * c₁ ^ m) *
            (c₂ ^ (N - m) / ((N - m)! : ℂ))) * t ^ N) := by
          dsimp only [d, humbertDiagCoeff]; ring
    _ = a * ∑ m ∈ range (N + 1), u m * v (N - m) := by rw [hpoch, hsum_eq]

private def assocCharlierGF (a γ x t : ℂ) : ℂ :=
  Complex.exp t * (1 - t / a) ^ x *
    Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t)

/-- **Differential equation `(3.8)` (`\eqref{equ-diff-ACP}`)**: for `a ≠ 0`, `γ + 1 + k ≠ 0`
(`∀ k : ℕ`), and `‖t‖ < ‖a‖`, `G(t) = exp t * (1 - t / a)^x * Φ₁(γ, x + 1; γ + 1; t / a, -t)`
satisfies `t * (a - t) * G'(t) + (t ^ 2 + (x - a - γ) * t + a * γ) * G(t) = a * γ`. -/
theorem ode_assocCharlier_gf {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    let G : ℂ → ℂ :=
      fun z ↦ Complex.exp z * (1 - z / a) ^ x *
        Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (z / a) (-z)
    t * (a - t) * deriv G t + (t ^ 2 + (x - a - γ) * t + a * γ) * G t = a * γ := by
  intro G
  let H : ℂ → ℂ := fun z ↦ Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (a⁻¹ * z) ((-1) * z)
  let R : ℝ := (‖t‖ + ‖a‖) / 2
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg t]
  have hRa : R < ‖a‖ := by dsimp [R]; linarith
  have htR : ‖t‖ < R := by dsimp [R]; linarith
  have haR : ‖a⁻¹‖ * R < 1 := by rw [norm_inv, inv_mul_lt_one₀ ha_pos]; exact hRa
  have hH_ode := hasDerivAt_t_mul_humbertPhi1_succ γ (x + 1) a⁻¹ (-1) hγ hR haR htR
  have hH_diff : DifferentiableAt ℂ H t := differentiableAt_of_hasSum_ball hR
    (fun w hw ↦ hasSum_humbertPhi1_comp_linear γ (x + 1) hγ a⁻¹ (-1) haR hw) htR
  have hta : ‖t / a‖ < 1 := by rw [norm_div]; exact (div_lt_one ha_pos).mpr ht
  have hslit := Complex.slitPlane_one_sub_of_norm_lt_one hta
  have h1ta_ne := Complex.slitPlane_ne_zero hslit
  have hd_lin : HasDerivAt (fun z : ℂ ↦ 1 - z / a) (-a⁻¹) t := by
    simpa [Pi.sub_def, div_eq_mul_inv] using
      (hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_id t).div_const a)
  have hd_G : HasDerivAt G
      (((Complex.exp t * (1 - t / a) ^ x +
          Complex.exp t * (x * (1 - t / a) ^ (x - 1) * (-a⁻¹))) * H t) +
        Complex.exp t * (1 - t / a) ^ x * deriv H t) t := by
    rw [show G = fun z ↦ Complex.exp z * (1 - z / a) ^ x * H z by
      ext z; simp only [G, H, div_eq_inv_mul, neg_one_mul]]
    exact ((Complex.hasDerivAt_exp t).mul (hd_lin.cpow_const hslit)).mul hH_diff.hasDerivAt
  have h_at : a - t = a * (1 - t / a) := by field_simp [ha]
  have hpow_1 : (a - t) * ((1 - t / a) ^ (x - 1) * (-a⁻¹)) = -((1 - t / a) ^ x) := by
    have h_eq : (1 - t / a) * (1 - t / a) ^ (x - 1) = (1 - t / a) ^ x := by
      conv_lhs => lhs; rw [← Complex.cpow_one (1 - t / a)]
      rw [← Complex.cpow_add _ _ h1ta_ne, add_sub_cancel]
    rw [h_at]; calc a * (1 - t / a) * ((1 - t / a) ^ (x - 1) * (-a⁻¹))
        = -(a * a⁻¹) * ((1 - t / a) * (1 - t / a) ^ (x - 1)) := by ring
      _ = -((1 - t / a) ^ x) := by rw [mul_inv_cancel₀ ha, neg_mul, one_mul, h_eq]
  have hpow_inv : (a - t) * ((1 - t / a) ^ x * (1 - t / a) ^ (-(x + 1))) = a := by
    have h_eq : (1 - t / a) ^ x * (1 - t / a) ^ (-(x + 1)) = (1 - t / a) ^ (-1 : ℂ) := by
      rw [← Complex.cpow_add _ _ h1ta_ne]; congr 1; ring
    rw [h_eq, Complex.cpow_neg_one, h_at, mul_assoc, mul_inv_cancel₀ h1ta_ne, mul_one]
  have hH_mul : t * deriv H t = γ * (1 - t / a) ^ (-(x + 1)) * Complex.exp (-t) - γ * H t := by
    have h1 : t * deriv H t + γ * H t = γ * (1 - t / a) ^ (-(x + 1)) * Complex.exp (-t) := by
      simpa only [H, div_eq_inv_mul, neg_one_mul] using hH_ode
    linear_combination h1
  have hG_eq : G t = Complex.exp t * (1 - t / a) ^ x * H t := by
    simp only [G, H, div_eq_inv_mul, neg_one_mul]
  have hexp_mul : Complex.exp t * Complex.exp (-t) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hd_G.deriv, hG_eq]
  calc _ = t * Complex.exp t * x * ((a - t) * ((1 - t / a) ^ (x - 1) * (-a⁻¹))) * H t +
        (a - t) * Complex.exp t * (1 - t / a) ^ x * (t * deriv H t) +
        (t * (a - t) + t ^ 2 + (x - a - γ) * t + a * γ) *
          (Complex.exp t * (1 - t / a) ^ x * H t) := by ring
    _ = γ * (Complex.exp t * Complex.exp (-t)) *
          ((a - t) * ((1 - t / a) ^ x * (1 - t / a) ^ (-(x + 1)))) := by
        rw [hpow_1, hH_mul]; ring
    _ = a * γ := by rw [hexp_mul, hpow_inv]; ring

private lemma hasSum_assocCharlierGF_ball {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) :
    ∃ g : ℕ → ℂ, g 0 = 1 ∧ ∀ w : ℂ, ‖w‖ < ‖a‖ →
      HasSum (fun n : ℕ ↦ g n * w ^ n) (assocCharlierGF a γ x w) := by
  let c₁ : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹
  let c₂ : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval (-x) / (n ! : ℂ) * a⁻¹ ^ n
  let c₃ : ℕ → ℂ := humbertDiagCoeff γ (x + 1) (γ + 1) a⁻¹ (-1)
  let c₁₂ : ℕ → ℂ := fun n ↦ ∑ k ∈ range (n + 1), c₁ k * c₂ (n - k)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 : ∀ z : ℂ, ‖z‖ < ‖a‖ → HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (Complex.exp z) :=
    fun z _ ↦ by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun n ↦ by dsimp [c₁]; ring
  have h2 : ∀ z : ℂ, ‖z‖ < ‖a‖ → HasSum (fun n : ℕ ↦ c₂ n * z ^ n) ((1 - z / a) ^ x) :=
    fun z hz ↦ by
      have hza : ‖z / a‖ < 1 := by rw [norm_div]; exact (div_lt_one ha_pos).mpr hz
      have hs := Complex.hasSum_one_sub_cpow_neg (-x) hza; rw [neg_neg] at hs
      exact hs.congr_fun fun n ↦ by dsimp [c₂]; simp only [div_eq_mul_inv, mul_pow]; ring
  have h3 : ∀ z : ℂ, ‖z‖ < ‖a‖ → HasSum (fun n : ℕ ↦ c₃ n * z ^ n)
      (Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (z / a) (-z)) := fun z hz ↦ by
    let R : ℝ := (‖z‖ + ‖a‖) / 2
    have hRa : R < ‖a‖ := by dsimp [R]; linarith
    have haR : ‖a⁻¹‖ * R < 1 := by rw [norm_inv, inv_mul_lt_one₀ ha_pos]; exact hRa
    simpa only [c₃, div_eq_inv_mul, neg_one_mul] using
      hasSum_humbertPhi1_comp_linear γ (x + 1) hγ a⁻¹ (-1) haR (by dsimp [R]; linarith)
  refine ⟨fun n ↦ ∑ k ∈ range (n + 1), c₁₂ k * c₃ (n - k),
    by simp [c₁, c₂, c₃, c₁₂, humbertDiagCoeff], fun w hw ↦ ?_⟩
  exact hasSum_cauchyProduct_ball ha_pos
    (fun z hz ↦ hasSum_cauchyProduct_ball ha_pos h1 h2 hz) h3 hw

private lemma hasSum_shift_one {f : ℕ → ℂ} {w S : ℂ} (h : HasSum (fun k ↦ f k * w ^ k) S) :
    HasSum (fun k ↦ (if k = 0 then 0 else f (k - 1)) * w ^ k) (w * S) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simp only [↓reduceIte, zero_mul, sub_zero]
  exact (h.mul_left w).congr_fun fun k ↦ by simp [pow_succ']; ring

private lemma hasSum_shift_two {f : ℕ → ℂ} {w S : ℂ} (h : HasSum (fun k ↦ f k * w ^ k) S) :
    HasSum (fun k ↦ (if k < 2 then 0 else f (k - 2)) * w ^ k) (w ^ 2 * S) := by
  rw [← hasSum_nat_add_iff' 2, sum_range_succ, sum_range_one]
  simp only [Nat.zero_lt_succ, Nat.one_lt_two, ↓reduceIte, zero_mul, add_zero, sub_zero]
  exact (h.mul_left (w ^ 2)).congr_fun fun k ↦ by
    rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, pow_add]; ring

/-- **Proposition 3.1 (`\eqref{gener_ACP}`)**: for `a ≠ 0`, `γ + 1 + k ≠ 0` (`∀ k : ℕ`),
`x : ℂ`, and `‖t‖ < ‖a‖`, `∑' n, t ^ n / (γ + 1)_n * C_n(x; a, γ)` equals
`exp t * (1 - t / a)^x * Φ₁(γ, x + 1; γ + 1; t / a, -t)`. -/
theorem hasSum_assocCharlier_gf {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    HasSum
      (fun n : ℕ ↦ t ^ n / (ascPochhammer ℂ n).eval (γ + 1) * (assocCharlier a γ n).eval x)
      (Complex.exp t * (1 - t / a) ^ x *
        Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t)) := by
  obtain ⟨g, hg0, hG_sum⟩ := hasSum_assocCharlierGF_ball ha γ x hγ
  let G := assocCharlierGF a γ x
  let u : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval (γ + 1) * g n
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let rhsCoeff : ℕ → ℂ := fun k ↦ match k with
    | 0 => a * γ * g 0
    | n + 1 => a * ((n : ℂ) + 1 + γ) * g (n + 1) - (-x + (n : ℂ) + γ + a) * g n +
        (if n = 0 then 0 else g (n - 1))
  have hode_sum : ∀ w : ℂ, ‖w‖ < ‖a‖ →
      HasSum (fun k : ℕ ↦ rhsCoeff k * w ^ k) (a * γ) := fun w hw ↦ by
    have hth := Complex.hasSum_eulerThetaOp_ball ha_pos hG_sum hw
    have htot := (((hth.mul_left a).add ((hasSum_shift_one hth).mul_left (-1))).add
      ((hG_sum w hw).mul_left (a * γ))).add
      (((hasSum_shift_one (hG_sum w hw)).mul_left (x - a - γ)).add (hasSum_shift_two (hG_sum w hw)))
    have hval : a * (w * deriv G w) + -1 * (w * (w * deriv G w)) + a * γ * G w +
        ((x - a - γ) * (w * G w) + w ^ 2 * G w) = a * γ := by
      have hode := ode_assocCharlier_gf ha γ x hγ hw
      change w * (a - w) * deriv G w + (w ^ 2 + (x - a - γ) * w + a * γ) * G w = a * γ at hode
      linear_combination hode
    rw [hval] at htot
    refine htot.congr_fun fun k ↦ ?_
    rcases k with _ | _ | m
    · simp [rhsCoeff]
    · simp [rhsCoeff]; ring
    · have h2m : ¬ m + 2 < 2 := by omega
      simp only [rhsCoeff, h2m, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show m + 1 + 1 - 2 = m by omega]; ring
  have hzero_sum : ∀ w : ℂ, ‖w‖ < ‖a‖ →
      HasSum (fun k : ℕ ↦ (if k = 0 then 0 else rhsCoeff k) * w ^ k) 0 := fun w hw ↦ by
    have h0 := (hode_sum w hw).sub
      (hasSum_single (0 : ℕ) (f := fun k ↦ if k = 0 then a * γ else 0)
        fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
    simp only [↓reduceIte, sub_self] at h0
    refine h0.congr_fun fun k ↦ ?_; cases k <;> simp [rhsCoeff, hg0]
  have hcoeff0 : ∀ n : ℕ, rhsCoeff (n + 1) = 0 := fun n ↦ by
    simpa using eq_zero_of_hasSum_pow_zero ha_pos hzero_sum (n + 1)
  have hu_rec : ∀ n : ℕ, a * u (n + 1) - (-x + (n : ℂ) + γ + a) * u n +
      (if n = 0 then 0 else ((n : ℂ) + γ) * u (n - 1)) = 0 := fun n ↦ by
    have hmul := congrArg ((ascPochhammer ℂ n).eval (γ + 1) * ·) (hcoeff0 n)
    rw [mul_zero] at hmul
    cases n with
    | zero =>
      simp only [rhsCoeff, Nat.cast_zero, zero_add, add_zero, ↓reduceIte] at hmul ⊢
      dsimp only [u] at hmul ⊢
      rw [ascPochhammer_one, eval_X, ascPochhammer_zero, eval_one, one_mul]
      rw [ascPochhammer_zero, eval_one, one_mul] at hmul
      linear_combination hmul
    | succ m =>
      simp only [rhsCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hmul ⊢
      dsimp only [u] at hmul ⊢
      rw [ascPochhammer_succ_eval (m + 1) (γ + 1)]
      rw [ascPochhammer_succ_eval m (γ + 1)] at hmul ⊢
      rw [show γ + 1 + ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 + 1 + γ by push_cast; ring]
      rw [show γ + 1 + (m : ℂ) = (m : ℂ) + 1 + γ by ring] at hmul ⊢
      push_cast at hmul ⊢
      linear_combination hmul
  have hu_eq : ∀ n : ℕ, u n = (assocCharlier a γ n).eval x := fun n ↦ by
    have h := eq_mul_eval_assocCharlier_of_recurrence ha γ x u hu_rec n
    rwa [show u 0 = 1 by simp [u, hg0], one_mul] at h
  refine (hG_sum t ht).congr_fun fun n ↦ ?_
  have hne := ascPochhammer_eval_ne_zero_of_forall hγ n
  have hgn : g n = (assocCharlier a γ n).eval x / (ascPochhammer ℂ n).eval (γ + 1) := by
    rw [← hu_eq n]; dsimp only [u]; field_simp [hne]
  rw [hgn]; ring

/-- **Classical Charlier generating function (`\eqref{gener_CP}`)**: for `a ≠ 0`, `x : ℂ`, and
`‖t‖ < ‖a‖`, `∑' n, t ^ n / n! * C_n(x; a) = exp t * (1 - t / a)^x`. -/
theorem hasSum_charlier_gf {a : ℂ} (ha : a ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℂ) * (charlierPoly ℂ a n).eval x)
      (Complex.exp t * (1 - t / a) ^ x) := by
  have hγ : ∀ k : ℕ, (0 : ℂ) + 1 + k ≠ 0 := fun k ↦ by
    rw [zero_add, add_comm]; exact_mod_cast Nat.succ_ne_zero k
  have h := hasSum_assocCharlier_gf ha 0 x hγ ht
  rw [zero_add, humbertPhi1_zero_first, mul_one] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [ascPochhammer_eval_one, assocCharlier_zero_param ha n]

/-- **Integral representation of the generating function (`\eqref{int_repr_GF_ACP}`,
`(3.11)-(3.12)`)**: for `0 < γ.re`, `a ≠ 0`, `x : ℂ`, and `‖t‖ < ‖a‖`,
`∑' n, t ^ n / (γ + 1)_n * C_n(x; a, γ) = γ * exp t * (1 - t / a)^x *
  ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (γ - 1) * exp (-t * u) * (1 - (t / a) * u) ^ (-(x + 1))`. -/
theorem integral_eq_assocCharlier_gf {a γ : ℂ} (ha : a ≠ 0) (hγ : 0 < γ.re) (x : ℂ)
    {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    HasSum
      (fun n : ℕ ↦ t ^ n / (ascPochhammer ℂ n).eval (γ + 1) * (assocCharlier a γ n).eval x)
      (γ * Complex.exp t * (1 - t / a) ^ x *
        ∫ u in (0 : ℝ)..1,
          (u : ℂ) ^ (γ - 1) * Complex.exp (-t * (u : ℂ)) *
            (1 - (t / a) * (u : ℂ)) ^ (-(x + 1))) := by
  have hγ_ne : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hta : ‖t / a‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr ha)).mpr ht
  have hgf := hasSum_assocCharlier_gf ha γ x hγ_ne ht
  rw [Hypergeometric.humbertPhi1_eq_integral_succ hγ (x + 1) hta (-t)] at hgf
  simpa only [mul_assoc, mul_left_comm] using hgf

end GeneratingFunction

/-! ### Section 3: Closed-Form Expressions (`\eqref{ACP_exp}`, `\eqref{3F2_trans}`,
`\eqref{ACP_exp2}`) -/

section ClosedForm

/-- **Sheppard's terminating `₃F₂(1)` transformation (`\eqref{3F2_trans}`)**:
for `m : ℕ` and `a, b, c, d : K` over a characteristic-zero field `K` with nonzero denominator
Pochhammer factors `(c)_m`, `(d)_m`, and `(a - c + 1 - m)_m`,
`₃F₂(-m, a, b; c, d; 1) = ((c - a)_m / (c)_m) * ₃F₂(-m, a, d - b; a - c + 1 - m, d; 1)`. -/
theorem sheppard_3F2_transform {K : Type*} [Field K] [CharZero K] (m : ℕ) (a b c d : K)
    (hc : ∀ k < m, c + k ≠ 0) (hd : ∀ k < m, d + k ≠ 0)
    (hac : ∀ k < m, a - c + 1 - m + k ≠ 0) :
    Hypergeometric.terminatingGeneralized m ![-(m : K), a, b] ![c, d] 1 =
      ((ascPochhammer K m).eval (c - a) / (ascPochhammer K m).eval c) *
        Hypergeometric.terminatingGeneralized m ![-(m : K), a, d - b]
          ![a - c + 1 - m, d] 1 := by
  have hcm := ascPochhammer_eval_ne_zero_of_lt m hc
  have h_sh := Hypergeometric.sheppard_terminating_3F2 m a b d c hd hc
    (fun k hk ↦ by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hac k hk)
  have hL : Hypergeometric.terminatingGeneralized m ![-(m : K), a, b] ![c, d] 1 =
      Hypergeometric.terminatingGeneralized m ![-(m : K), a, b] ![d, c] 1 := by
    rw [← Hypergeometric.terminatingGeneralized_comp_perm_lower m ![-(m : K), a, b] ![d, c] 1
      (Equiv.swap 0 1)]
    congr 1; ext i; fin_cases i <;> rfl
  have hR : Hypergeometric.terminatingGeneralized m ![-(m : K), a, d - b] ![a - c + 1 - m, d] 1 =
      Hypergeometric.terminatingGeneralized m ![-(m : K), a, d - b]
        ![d, 1 + a - c - m] 1 := by
    rw [← Hypergeometric.terminatingGeneralized_comp_perm_lower m ![-(m : K), a, d - b]
      ![d, 1 + a - c - m] 1 (Equiv.swap 0 1)]
    congr 1; ext i; fin_cases i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [hL, hR, div_mul_eq_mul_div, eq_div_iff hcm, mul_comm _ ((ascPochhammer K m).eval c)]
  exact h_sh

private def closedFormFirstSum (a γ x : ℂ) (n : ℕ) : ℂ :=
  ((ascPochhammer ℂ n).eval (γ + 1) / (n ! : ℂ)) *
    ∑ k ∈ range (n + 1),
      (-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (ascPochhammer ℂ k).eval (γ + 1)) *
        ∑ j ∈ range (n - k + 1),
          ((ascPochhammer ℂ j).eval ((k : ℂ) - n) *
            (ascPochhammer ℂ k).eval (γ - x + j) * (ascPochhammer ℂ j).eval γ) /
          ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + k + 1))

private def closedFormSecondSum (a γ x : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k ! : ℂ)) *
      ∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ (k - j)).eval (γ - x + j)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ)))

private def cfFirstInner (a γ x t : ℂ) (k j : ℕ) : ℂ :=
  ((-t) ^ j / (j ! : ℂ) * ((ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1))) *
    ((ascPochhammer ℂ k).eval (γ - x + j) / (ascPochhammer ℂ k).eval (γ + 1 + j) * (t / a) ^ k)

private lemma norm_ascPochhammer_shifted_ratio_le (γ x : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j k : ℕ,
      ‖(ascPochhammer ℂ k).eval (γ - x + j) / (ascPochhammer ℂ k).eval (γ + 1 + j)‖ ≤ L ^ k := by
  obtain ⟨d₀, hd₀_pos, hd₀⟩ := exists_pos_le_norm_add_nat (γ + 1) hγ
  let L : ℝ := 1 + ‖x + 1‖ / d₀
  refine ⟨L, by dsimp [L]; linarith [div_nonneg (norm_nonneg (x + 1)) hd₀_pos.le], fun j k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul, pow_succ]
    have hne : γ + 1 + j + k ≠ 0 := fun h0 ↦ hγ (j + k) (by push_cast; linear_combination h0)
    have hsplit : (γ - x + j + k) / (γ + 1 + j + k) = 1 - (x + 1) / (γ + 1 + j + k) := by
      field_simp [hne]; ring
    have hdn : d₀ ≤ ‖γ + 1 + j + k‖ := by simpa [Nat.cast_add, add_assoc] using hd₀ (j + k)
    have hstep : ‖(γ - x + j + k) / (γ + 1 + j + k)‖ ≤ L := by
      rw [hsplit]
      calc ‖1 - (x + 1) / (γ + 1 + j + k)‖
          ≤ ‖(1 : ℂ)‖ + ‖(x + 1) / (γ + 1 + j + k)‖ := norm_sub_le _ _
        _ = 1 + ‖x + 1‖ / ‖γ + 1 + j + k‖ := by rw [norm_one, norm_div]
        _ ≤ 1 + ‖x + 1‖ / d₀ := by gcongr
    exact mul_le_mul ih hstep (norm_nonneg _) (pow_nonneg (by positivity) k)

private lemma closedFormFirstSum_fiber_eq {a γ x t : ℂ} (ha : a ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) {m k j : ℕ} (hk : k ≤ m) (hj : j ≤ m - k) :
    (t ^ (m - k - j) / ((m - k - j)! : ℂ)) * cfFirstInner a γ x t k j =
      (((ascPochhammer ℂ m).eval (γ + 1) / (m ! : ℂ)) *
        ((-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(m : ℂ)) / (ascPochhammer ℂ k).eval (γ + 1)) *
          (((ascPochhammer ℂ j).eval ((k : ℂ) - m) * (ascPochhammer ℂ k).eval (γ - x + j) *
            (ascPochhammer ℂ j).eval γ) / ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + k + 1))))) /
        (ascPochhammer ℂ m).eval (γ + 1) * t ^ m := by
  have hγm_ne := ascPochhammer_eval_ne_zero_of_forall hγ m
  have hγk_ne := ascPochhammer_eval_ne_zero_of_forall hγ k
  have hγj_ne := ascPochhammer_eval_ne_zero_of_forall hγ j
  have hγkj_ne := ascPochhammer_eval_ne_zero_of_forall (c := γ + k + 1)
    (fun i h0 ↦ hγ (k + i) (by push_cast; linear_combination h0)) j
  have hfm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfmk_ne : ((m - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  have hfmkj_ne : ((m - k - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k - j).factorial_ne_zero
  have hpoch_comm : (ascPochhammer ℂ j).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + 1 + j) =
      (ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ j).eval (γ + k + 1) := by
    have h1 := ascPochhammer_eval_add_split (γ + 1) j k
    have h2 := ascPochhammer_eval_add_split (γ + 1) k j
    rw [add_comm j k] at h1; rw [← h1, h2]; ring_nf
  have hpoch_sub : (ascPochhammer ℂ k).eval (γ + 1 + j) =
      (ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ j).eval (γ + k + 1) /
        (ascPochhammer ℂ j).eval (γ + 1) := by
    rw [eq_div_iff hγj_ne]; linear_combination hpoch_comm
  have hneg1 := ascPochhammer_neg_natCast_eq (K := ℂ) hk
  have hneg2 : (ascPochhammer ℂ j).eval ((k : ℂ) - m) =
      (-1 : ℂ) ^ j * (((m - k)! : ℂ) / ((m - k - j)! : ℂ)) := by
    rw [show (k : ℂ) - (m : ℂ) = -(((m - k : ℕ) : ℂ)) by rw [Nat.cast_sub hk]; ring]
    exact ascPochhammer_neg_natCast_eq hj
  dsimp only [cfFirstInner]
  rw [hneg1, hneg2, hpoch_sub, show (-a)⁻¹ = (-1 : ℂ) * a⁻¹ by rw [inv_neg, neg_one_mul],
    show (-t) = (-1 : ℂ) * t by ring, mul_pow, mul_pow, div_pow, inv_pow,
    show t ^ m = t ^ (m - k - j) * t ^ j * t ^ k by
      rw [← pow_add, ← pow_add, show m - k - j + j + k = m by omega]]
  field_simp [pow_ne_zero k ha, hγm_ne, hγk_ne, hγj_ne, hγkj_ne, hfm_ne, hfj_ne, hfmk_ne, hfmkj_ne]
  ring_nf; rw [show (-1 : ℂ) ^ (k * 2) = 1 by rw [mul_comm, pow_mul]; simp]; ring

private lemma tsum_cfFirstInner_eq {a γ x t : ℂ} (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0)
    (hta : ‖t / a‖ < 1) (hsum : Summable (fun kj : ℕ × ℕ ↦ cfFirstInner a γ x t kj.1 kj.2)) :
    (∑' kj : ℕ × ℕ, cfFirstInner a γ x t kj.1 kj.2) =
      (1 - t / a) ^ x * Hypergeometric.humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t) := by
  have hswap : Summable (fun jk : ℕ × ℕ ↦ cfFirstInner a γ x t jk.2 jk.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun kj : ℕ × ℕ ↦ cfFirstInner a γ x t kj.1 kj.2)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hswap.tsum_prod' (fun j ↦ hswap.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
  have hinner : ∀ j : ℕ, (∑' k : ℕ, cfFirstInner a γ x t k j) = (1 - t / a) ^ x *
      ((ascPochhammer ℂ j).eval γ / ((ascPochhammer ℂ j).eval (γ + 1) * (j ! : ℂ)) *
        ordinaryHypergeometric (γ + j) (x + 1) (γ + 1 + j) (t / a) * (-t) ^ j) := by
    intro j
    have hF : (fun k : ℕ ↦ cfFirstInner a γ x t k j) = fun k ↦
        ((-t) ^ j / (j ! : ℂ) * ((ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1))) *
          ((ascPochhammer ℂ k).eval (γ - x + j) / (ascPochhammer ℂ k).eval (γ + 1 + j) *
            (t / a) ^ k) := rfl
    rw [hF, tsum_mul_left]
    have h2F1 : HasSum (fun k : ℕ ↦ (ascPochhammer ℂ k).eval (γ - x + j) /
        (ascPochhammer ℂ k).eval (γ + 1 + j) * (t / a) ^ k)
        (ordinaryHypergeometric (γ - x + j) 1 (γ + 1 + j) (t / a)) := by
      refine (hasSum_ordinaryHypergeometric (γ - x + j) 1 (γ + 1 + j) hta).congr_fun fun k ↦ ?_
      rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    have hγj : ∀ k : ℕ, (γ + 1 + j) + k ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using hγ (j + k)
    have heul := Complex.ordinaryHypergeometric_euler_transform (γ - x + j) 1 hγj hta
    rw [show (γ + 1 + (j : ℂ)) - (γ - x + (j : ℂ)) - 1 = x by ring,
      show (γ + 1 + (j : ℂ)) - (γ - x + (j : ℂ)) = x + 1 by ring,
      show (γ + 1 + (j : ℂ)) - 1 = γ + j by ring,
      ordinaryHypergeometric_symm (x + 1) (γ + j)] at heul
    rw [h2F1.tsum_eq, heul]; ring
  simp_rw [hinner, tsum_mul_left,
    ← Hypergeometric.humbertPhi1_eq_tsum_ordinaryHypergeometric γ (x + 1) hγ hta (-t)]

private lemma hasSum_closedFormFirstSum_eq_assocCharlierGF {a γ x : ℂ} (ha : a ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) {L Cγ : ℝ} (hL : 1 ≤ L) (hCγ : 0 < Cγ)
    (hratio_le : ∀ j k : ℕ,
      ‖(ascPochhammer ℂ k).eval (γ - x + j) / (ascPochhammer ℂ k).eval (γ + 1 + j)‖ ≤ L ^ k)
    (hCγ_le : ∀ j : ℕ, ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1)‖ ≤ Cγ)
    {t : ℂ} (ht : ‖t‖ < ‖a‖ / (2 * L)) :
    HasSum (fun m : ℕ ↦ closedFormFirstSum a γ x m / (ascPochhammer ℂ m).eval (γ + 1) * t ^ m)
      (assocCharlierGF a γ x t) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hta_L1 : L * ‖t‖ / ‖a‖ < 1 := by
    have h1 : ‖t‖ * (2 * L) < ‖a‖ := (lt_div_iff₀ (by positivity : 0 < 2 * L)).mp ht
    rw [div_lt_one (norm_pos_iff.mpr ha)]; nlinarith [norm_nonneg t]
  have hta : ‖t / a‖ < 1 := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg t) hL)
      (norm_nonneg a)).trans_lt hta_L1
  have hinner_norm : Summable (fun kj : ℕ × ℕ ↦ ‖cfFirstInner a γ x t kj.1 kj.2‖) := by
    have hmaj : Summable (fun kj : ℕ × ℕ ↦ (L * ‖t‖ / ‖a‖) ^ kj.1 *
        (Cγ * (‖t‖ ^ kj.2 / (kj.2 ! : ℝ)))) :=
      (summable_geometric_of_lt_one (by positivity) hta_L1).mul_of_nonneg
        ((Real.summable_pow_div_factorial ‖t‖).mul_left Cγ) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, j⟩ ↦ ?_
    dsimp only [cfFirstInner]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, norm_pow]
    calc ‖t‖ ^ j / (j ! : ℝ) * ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1)‖ *
          (‖(ascPochhammer ℂ k).eval (γ - x + j) / (ascPochhammer ℂ k).eval (γ + 1 + j)‖ *
            ‖t / a‖ ^ k)
        ≤ (‖t‖ ^ j / (j ! : ℝ) * Cγ) * (L ^ k * ‖t / a‖ ^ k) := by
          gcongr; exacts [hCγ_le j, hratio_le j k]
      _ = (L * ‖t‖ / ‖a‖) ^ k * (Cγ * (‖t‖ ^ j / (j ! : ℝ))) := by
          rw [norm_div, ← mul_pow, mul_div_assoc']; ring
  let F : ℕ × (ℕ × ℕ) → ℂ := fun p ↦ (t ^ p.1 / (p.1 ! : ℂ)) * cfFirstInner a γ x t p.2.1 p.2.2
  have hF_sum : Summable F := by
    have hexp_n : Summable (fun m : ℕ ↦ ‖t ^ m / (m ! : ℂ)‖) :=
      (Real.summable_pow_div_factorial ‖t‖).congr fun m ↦ by simp
    exact ((hexp_n.mul_of_nonneg hinner_norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun p ↦ by simp [F]).of_norm
  have heq_rhs : (∑' p : ℕ × (ℕ × ℕ), F p) = assocCharlierGF a γ x t := by
    have hprod := hF_sum.tsum_prod' fun m ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hexp : HasSum (fun m : ℕ ↦ t ^ m / (m ! : ℂ)) (Complex.exp t) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp t
    have hprod2 : (∑' m : ℕ, ∑' kj : ℕ × ℕ, F (m, kj)) =
        (∑' m : ℕ, t ^ m / (m ! : ℂ)) * ∑' kj : ℕ × ℕ, cfFirstInner a γ x t kj.1 kj.2 := by
      dsimp only [F]; simp_rw [tsum_mul_left, tsum_mul_right]
    rw [hprod, hprod2, hexp.tsum_eq, tsum_cfFirstInner_eq hγ hta hinner_norm.of_norm,
      assocCharlierGF, mul_assoc]
  let e : (Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1)) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun ⟨n, k, j⟩ ↦ (n - k.1 - j.1, k.1, j.1)
      invFun := fun ⟨m, k, j⟩ ↦
        ⟨m + k + j, ⟨k, Nat.lt_succ_of_le (by omega)⟩,
          ⟨j, Nat.lt_succ_of_le (by dsimp only; omega)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ by
        have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
        have hj' : j ≤ n - k := Nat.lt_succ_iff.mp hj
        have hn : n - k - j + k + j = n := by omega
        refine Sigma.ext hn ?_
        have hidx : ∀ {A B : ℕ} (h : A = B) {k₁ : Fin (A + 1)} {k₂ : Fin (B + 1)}
            {j₁ : Fin (A - k₁.1 + 1)} {j₂ : Fin (B - k₂.1 + 1)},
            k₁.1 = k₂.1 → j₁.1 = j₂.1 →
            HEq (⟨k₁, j₁⟩ : Σ i : Fin (A + 1), Fin (A - i.1 + 1))
              (⟨k₂, j₂⟩ : Σ i : Fin (B + 1), Fin (B - i.1 + 1)) := by
          rintro A _ rfl ⟨a1, _⟩ ⟨b1, _⟩ ⟨a2, _⟩ ⟨b2, _⟩ h1 h2; subst h1 h2; rfl
        exact hidx hn rfl rfl
      right_inv := fun ⟨m, k, j⟩ ↦ by dsimp; ext <;> [omega; rfl; rfl] }
  have hsig : HasSum (fun s : Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1) ↦ F (e s))
      (assocCharlierGF a γ x t) := by rw [← heq_rhs]; exact (Equiv.hasSum_iff e).mpr hF_sum.hasSum
  refine (hsig.sigma (fun _ ↦ hasSum_fintype _)).congr_fun fun m ↦ ?_
  rw [Fintype.sum_sigma]
  dsimp only [closedFormFirstSum]
  rw [mul_sum, sum_div, sum_mul, ← Fin.sum_univ_eq_sum_range _ (m + 1)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum, mul_sum, sum_div, sum_mul, ← Fin.sum_univ_eq_sum_range _ (m - k.1 + 1)]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [F, e]
  exact (closedFormFirstSum_fiber_eq ha hγ (Nat.lt_succ_iff.mp k.2)
    (Nat.lt_succ_iff.mp j.2)).symm

private lemma eval_assocCharlier_eq_closedFormFirstSum_of_forall {a γ x : ℂ} (ha : a ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) (n : ℕ) :
    (assocCharlier a γ n).eval x = closedFormFirstSum a γ x n := by
  obtain ⟨L, hL, hratio_le⟩ := norm_ascPochhammer_shifted_ratio_le γ x hγ
  obtain ⟨Cγ, hCγ, hCγ_le⟩ := norm_div_add_nat_le γ hγ
  let δ : ℝ := min (‖a‖ / (2 * L)) ‖a‖
  have hδ_pos : 0 < δ :=
    lt_min (div_pos (norm_pos_iff.mpr ha) (by positivity)) (norm_pos_iff.mpr ha)
  have hdiff : ∀ t : ℂ, ‖t‖ < δ → HasSum (fun m ↦ ((assocCharlier a γ m).eval x -
      closedFormFirstSum a γ x m) / (ascPochhammer ℂ m).eval (γ + 1) * t ^ m) 0 := fun t ht ↦ by
    have h1 : HasSum (fun m ↦ (assocCharlier a γ m).eval x / (ascPochhammer ℂ m).eval (γ + 1) *
        t ^ m) (assocCharlierGF a γ x t) :=
      (hasSum_assocCharlier_gf ha γ x hγ (lt_of_lt_of_le ht (min_le_right _ _))).congr_fun
        fun _ ↦ by ring
    have h2 := hasSum_closedFormFirstSum_eq_assocCharlierGF ha hγ hL
      (lt_of_lt_of_le zero_lt_one hCγ) hratio_le hCγ_le
      (lt_of_lt_of_le ht (min_le_left _ _))
    have hs := h1.sub h2; rw [sub_self] at hs
    exact hs.congr_fun fun _ ↦ by ring
  have h0 := eq_zero_of_hasSum_pow_zero hδ_pos hdiff n
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
    (ascPochhammer_eval_ne_zero_of_forall hγ n))

/-- **Pole-free first closed-form expression for associated Charlier polynomials**:
for `a ≠ 0`, `∀ k < n, γ + 1 + k ≠ 0`, and any `x : ℂ`,
`C_n(x; a, γ) = ((γ + 1)_n / n!) * ∑ k ≤ n, (-a)⁻¹ ^ k * ((-n)_k / (γ + 1)_k) *
  ∑ j ≤ n - k, ((k - n)_j * (γ - x + j)_k * (γ)_j) / (j! * (γ + k + 1)_j)`. -/
theorem eval_assocCharlier_eq_closedForm_first_poleFree {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (n : ℕ) (hγ : ∀ k < n, γ + 1 + k ≠ 0) :
    (assocCharlier a γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + 1) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          (-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
            (ascPochhammer ℂ k).eval (γ + 1)) *
            ∑ j ∈ range (n - k + 1),
              ((ascPochhammer ℂ j).eval ((k : ℂ) - n) *
                (ascPochhammer ℂ k).eval (γ - x + j) *
                (ascPochhammer ℂ j).eval γ) /
              ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + k + 1)) := by
  refine eq_of_nhdsWithin_zero_eq (fun z ↦ (assocCharlier a z n).eval x)
    (closedFormFirstSum a · x n) (continuous_eval_assocCharlier a x n).continuousAt ?_ ?_
  · refine (((continuous_ascPochhammer_eval n
      (continuous_id.add continuous_const)).div_const _).continuousAt).mul
      (continuousAt_range_sum (n + 1) fun k hk ↦ ?_)
    have hk_ne := ascPochhammer_eval_ne_zero_of_lt k fun i hi ↦ hγ i (by omega)
    have hdiv : ContinuousAt (fun z : ℂ ↦ (ascPochhammer ℂ k).eval (-(n : ℂ)) /
        (ascPochhammer ℂ k).eval (z + 1)) γ :=
      continuousAt_const.div (continuous_ascPochhammer_eval k
        (continuous_id.add continuous_const)).continuousAt hk_ne
    refine (continuousAt_const.mul hdiv).mul (continuousAt_range_sum (n - k + 1) fun j hj ↦ ?_)
    have hjk_ne := ascPochhammer_eval_ne_zero_of_lt (c := γ + k + 1) j fun i hi h0 ↦
      hγ (k + i) (by omega) (by push_cast; linear_combination h0)
    have hnum : ContinuousAt (fun z : ℂ ↦ (ascPochhammer ℂ j).eval ((k : ℂ) - n) *
        (ascPochhammer ℂ k).eval (z - x + j) * (ascPochhammer ℂ j).eval z) γ :=
      ((continuous_const.mul (continuous_ascPochhammer_eval k
        ((continuous_id.sub continuous_const).add continuous_const))).mul
        (continuous_ascPochhammer_eval j continuous_id)).continuousAt
    have hden : ContinuousAt (fun z : ℂ ↦ (j ! : ℂ) * (ascPochhammer ℂ j).eval (z + k + 1)) γ :=
      (continuous_const.mul (continuous_ascPochhammer_eval j
        ((continuous_id.add continuous_const).add continuous_const))).continuousAt
    exact hnum.div hden (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero) hjk_ne)
  · filter_upwards [eventually_nhdsWithin_all_add_ne_zero (γ + 1)] with ε hε
    exact eval_assocCharlier_eq_closedFormFirstSum_of_forall ha
      (fun k h0 ↦ hε k (by linear_combination h0)) n

/-- **First closed-form `₃F₂(1)` expression (`\eqref{ACP_exp}`)**: for `a ≠ 0`, `γ, x : ℂ`,
`n : ℕ` with `∀ k < n, γ + 1 + k ≠ 0` and `∀ j < n, γ - x + j ≠ 0`,
`C_n(x; a, γ) = ((γ + 1)_n / n!) * ∑ k ≤ n, (-a)⁻¹ ^ k * ((-n)_k (γ - x)_k / (γ + 1)_k) *
  ₃F₂(k - n, γ - x + k, γ; γ - x, γ + k + 1 | 1)`. -/
theorem eval_assocCharlier_eq_terminating3F2_first {a : ℂ} (ha : a ≠ 0) (γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + 1 + k ≠ 0) (hγx : ∀ j < n, γ - x + j ≠ 0) :
    (assocCharlier a γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + 1) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          (-a)⁻¹ ^ k *
            ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) /
              (ascPochhammer ℂ k).eval (γ + 1)) *
            Hypergeometric.terminatingGeneralized (n - k)
              ![(k : ℂ) - n, γ - x + k, γ] ![γ - x, γ + k + 1] 1 := by
  rw [eval_assocCharlier_eq_closedForm_first_poleFree ha γ x n hγ]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hj_ne := ascPochhammer_eval_ne_zero_of_lt j fun i hi ↦ hγx i (by omega)
  have hγk_ne := ascPochhammer_eval_ne_zero_of_lt k fun i hi ↦ hγ i (by omega)
  have hγkj_ne := ascPochhammer_eval_ne_zero_of_lt (c := γ + k + 1) j fun i hi h0 ↦
    hγ (k + i) (by omega) (by push_cast; linear_combination h0)
  have hsplit : (ascPochhammer ℂ j).eval (γ - x) * (ascPochhammer ℂ k).eval (γ - x + j) =
      (ascPochhammer ℂ k).eval (γ - x) * (ascPochhammer ℂ j).eval (γ - x + k) := by
    rw [← ascPochhammer_eval_add_split (γ - x) j k, add_comm j k,
      ascPochhammer_eval_add_split (γ - x) k j]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
  generalize (-a)⁻¹ ^ k = pak
  field_simp [hj_ne, Nat.cast_ne_zero.mpr j.factorial_ne_zero, hγk_ne, hγkj_ne]
  linear_combination pak * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
    (ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ j).eval γ * hsplit

/-- Real `a > 0` specialization of `\eqref{ACP_exp}`. -/
theorem eval_assocCharlier_eq_terminating3F2_first_real {a : ℝ} (ha : 0 < a) (γ x : ℝ) (n : ℕ)
    (hγ : ∀ k < n, γ + 1 + k ≠ 0) (hγx : ∀ j < n, γ - x + j ≠ 0) :
    (assocCharlier a γ n).eval x =
      ((ascPochhammer ℝ n).eval (γ + 1) / (n ! : ℝ)) *
        ∑ k ∈ range (n + 1),
          (-a)⁻¹ ^ k *
            ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x) /
              (ascPochhammer ℝ k).eval (γ + 1)) *
            Hypergeometric.terminatingGeneralized (n - k)
              ![(k : ℝ) - n, γ - x + k, γ] ![γ - x, γ + k + 1] 1 := by
  apply Complex.ofReal_injective
  have hC := eval_assocCharlier_eq_terminating3F2_first (Complex.ofReal_ne_zero.mpr ha.ne')
    (γ : ℂ) (x : ℂ) n (fun k hk ↦ by exact_mod_cast hγ k hk)
    (fun j hj ↦ by exact_mod_cast hγx j hj)
  rw [ofReal_eval_assocCharlier, hC]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, ofReal_ascPochhammer_eval]
  refine congr_arg₂ (· * ·) rfl (sum_congr rfl fun k _ ↦ congr_arg₂ (· * ·) rfl ?_)
  rw [ofReal_terminatingGeneralized]; congr 1 <;> ext i <;> fin_cases i <;> simp

private lemma closedFormSecondSum_inner_eq {γ x : ℂ} {k n : ℕ} (hkn : k ≤ n)
    (hγx : ∀ j < k, γ - x + j ≠ 0) :
    (ascPochhammer ℂ k).eval (γ - x) *
        Hypergeometric.terminatingGeneralized k ![-(k : ℂ), γ, (k : ℂ) - n]
          ![-(n : ℂ), γ - x] 1 =
      ∑ j ∈ range (k + 1),
        ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
          (ascPochhammer ℂ j).eval ((k : ℂ) - n) * (ascPochhammer ℂ (k - j)).eval (γ - x + j)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ))) := by
  rw [Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsplit : (ascPochhammer ℂ k).eval (γ - x) =
      (ascPochhammer ℂ j).eval (γ - x) * (ascPochhammer ℂ (k - j)).eval (γ - x + j) := by
    have h := ascPochhammer_eval_add_split (γ - x) j (k - j)
    rwa [Nat.add_sub_of_le hjk] at h
  have hγxj_ne := ascPochhammer_eval_ne_zero_of_lt j fun i hi ↦ hγx i (by omega)
  have hnj_ne := ascPochhammer_eval_neg_natCast_ne_zero (K := ℂ) (le_trans hjk hkn)
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_pow, mul_one]
  rw [hsplit]; field_simp [hγxj_ne, Nat.cast_ne_zero.mpr j.factorial_ne_zero, hnj_ne]

private lemma eval_assocCharlier_eq_closedFormSecondSum_of_ne {a γ x : ℂ} (ha : a ≠ 0) (n : ℕ)
    (hγ : ∀ k < n, γ + 1 + k ≠ 0) (hγx : ∀ j < n, γ - x + j ≠ 0) :
    (assocCharlier a γ n).eval x = closedFormSecondSum a γ x n := by
  rw [eval_assocCharlier_eq_terminating3F2_first ha γ x n hγ hγx, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hperm : Hypergeometric.terminatingGeneralized (n - k) ![(k : ℂ) - n, γ - x + k, γ]
        ![γ - x, γ + k + 1] 1 =
      Hypergeometric.terminatingGeneralized (n - k) ![-((n - k : ℕ) : ℂ), γ, γ - x + k]
        ![γ + k + 1, γ - x] 1 := by
    rw [← Hypergeometric.terminatingGeneralized_comp_perm_upper (n - k)
      ![-((n - k : ℕ) : ℂ), γ, γ - x + k] ![γ + k + 1, γ - x] 1 (Equiv.swap 1 2),
      ← Hypergeometric.terminatingGeneralized_comp_perm_lower (n - k) _ ![γ + k + 1, γ - x] 1
        (Equiv.swap 0 1)]
    congr 1 <;> ext i <;> fin_cases i <;>
      simp [Equiv.swap_apply_of_ne_of_ne, Nat.cast_sub hkn]
  have h_sh := sheppard_3F2_transform (n - k) γ (γ - x + k) (γ + k + 1) (γ - x)
    (fun j hj h0 ↦ hγ (k + j) (by omega) (by push_cast; linear_combination h0))
    (fun j hj ↦ hγx j (by omega))
    (fun j hj h0 ↦ (show j < n by omega).ne (Nat.cast_injective (by
      rw [Nat.cast_sub hkn] at h0; linear_combination h0)))
  have hfg : Hypergeometric.terminatingGeneralized (n - k)
        ![-((n - k : ℕ) : ℂ), γ, (γ - x) - (γ - x + k)]
        ![γ - (γ + k + 1) + 1 - (n - k : ℕ), γ - x] 1 =
      Hypergeometric.terminatingGeneralized k ![-(k : ℂ), γ, (k : ℂ) - n]
        ![-(n : ℂ), γ - x] 1 := by
    rw [Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (M := n) (i₀ := 0) _ _ rfl
        (Nat.sub_le n k),
      Hypergeometric.terminatingGeneralized_eq_sum_range_of_le (M := n) (i₀ := 0) _ _ rfl hkn]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Hypergeometric.generalizedCoeff_comp_perm_upper ![-(k : ℂ), γ, (k : ℂ) - n]
      ![-(n : ℂ), γ - x] 1 j (Equiv.swap 0 2)]
    congr 1 <;> ext i <;> fin_cases i <;>
      simp [Equiv.swap_apply_of_ne_of_ne, Nat.cast_sub hkn]; ring
  have h1 : (ascPochhammer ℂ (n - k)).eval (γ + k + 1 - γ) = (n ! : ℂ) / (k ! : ℂ) := by
    have hadd := ascPochhammer_eval_add_split (1 : ℂ) k (n - k)
    rw [Nat.add_sub_of_le hkn, ascPochhammer_eval_one, ascPochhammer_eval_one] at hadd
    rw [show γ + k + 1 - γ = 1 + k by ring, eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero),
      mul_comm, ← hadd]
  have h2 : (ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ (n - k)).eval (γ + k + 1) =
      (ascPochhammer ℂ n).eval (γ + 1) := by
    have hadd := ascPochhammer_eval_add_split (γ + 1) k (n - k)
    rw [Nat.add_sub_of_le hkn, show γ + 1 + k = γ + k + 1 by ring] at hadd; exact hadd.symm
  have hγk_ne := ascPochhammer_eval_ne_zero_of_lt k fun i hi ↦ hγ i (by omega)
  have hγnk_ne := ascPochhammer_eval_ne_zero_of_lt (c := γ + k + 1) (n - k) fun i hi h0 ↦
    hγ (k + i) (by omega) (by push_cast; linear_combination h0)
  have hfac : ((ascPochhammer ℂ n).eval (γ + 1) / (n ! : ℂ)) * ((-a)⁻¹ ^ k *
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) /
        (ascPochhammer ℂ k).eval (γ + 1)) * ((ascPochhammer ℂ (n - k)).eval (γ + k + 1 - γ) /
          (ascPochhammer ℂ (n - k)).eval (γ + k + 1))) = (-a)⁻¹ ^ k *
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k ! : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) := by
    rw [h1, ← h2]; generalize (-a)⁻¹ ^ k = pak
    field_simp [hγk_ne, hγnk_ne, Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  rw [hperm, h_sh, hfg]
  calc _ = (((ascPochhammer ℂ n).eval (γ + 1) / (n ! : ℂ)) * ((-a)⁻¹ ^ k *
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) /
          (ascPochhammer ℂ k).eval (γ + 1)) * ((ascPochhammer ℂ (n - k)).eval (γ + k + 1 - γ) /
            (ascPochhammer ℂ (n - k)).eval (γ + k + 1)))) *
        Hypergeometric.terminatingGeneralized k ![-(k : ℂ), γ, (k : ℂ) - n]
          ![-(n : ℂ), γ - x] 1 := by ring
    _ = ((-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k ! : ℂ))) *
        ((ascPochhammer ℂ k).eval (γ - x) * Hypergeometric.terminatingGeneralized k
          ![-(k : ℂ), γ, (k : ℂ) - n] ![-(n : ℂ), γ - x] 1) := by rw [hfac]; ring
    _ = _ := by rw [closedFormSecondSum_inner_eq hkn fun j hj ↦ hγx j (by omega)]

/-- **Pole-free second closed-form expression for associated Charlier polynomials**:
for `a ≠ 0` and ANY `γ, x : ℂ` and `n : ℕ` (with NO pole assumptions on `γ` or `γ - x`),
`C_n(x; a, γ) = ∑ k ≤ n, (-a)⁻¹ ^ k * ((-n)_k / k!) *
  ∑ j ≤ k, ((-k)_j * (γ)_j * (k - n)_j * (γ - x + j)_{k - j}) / (j! * (-n)_j)`. -/
theorem eval_assocCharlier_eq_closedForm_second_poleFree {a : ℂ} (ha : a ≠ 0) (γ x : ℂ)
    (n : ℕ) :
    (assocCharlier a γ n).eval x =
      ∑ k ∈ range (n + 1),
        (-a)⁻¹ ^ k * ((ascPochhammer ℂ k).eval (-(n : ℂ)) / (k ! : ℂ)) *
          ∑ j ∈ range (k + 1),
            ((ascPochhammer ℂ j).eval (-(k : ℂ)) * (ascPochhammer ℂ j).eval γ *
              (ascPochhammer ℂ j).eval ((k : ℂ) - n) *
              (ascPochhammer ℂ (k - j)).eval (γ - x + j)) /
            ((j ! : ℂ) * (ascPochhammer ℂ j).eval (-(n : ℂ))) := by
  refine eq_of_nhdsWithin_zero_eq (fun z ↦ (assocCharlier a z n).eval x)
    (closedFormSecondSum a · x n) (continuous_eval_assocCharlier a x n).continuousAt ?_ ?_
  · refine continuousAt_range_sum (n + 1) fun k _ ↦
      continuousAt_const.mul (continuousAt_range_sum (k + 1) fun j _ ↦ ?_)
    have hnum : Continuous (fun z : ℂ ↦ (ascPochhammer ℂ j).eval (-(k : ℂ)) *
        (ascPochhammer ℂ j).eval z * (ascPochhammer ℂ j).eval ((k : ℂ) - n) *
        (ascPochhammer ℂ (k - j)).eval (z - x + j)) :=
      ((continuous_const.mul (continuous_ascPochhammer_eval j continuous_id)).mul
        continuous_const).mul (continuous_ascPochhammer_eval (k - j)
          ((continuous_id.sub continuous_const).add continuous_const))
    exact (hnum.div_const _).continuousAt
  · filter_upwards [eventually_nhdsWithin_all_add_ne_zero (γ + 1),
      eventually_nhdsWithin_all_add_ne_zero (γ - x)] with ε hε1 hε2
    exact eval_assocCharlier_eq_closedFormSecondSum_of_ne ha n
      (fun k _ h0 ↦ hε1 k (by linear_combination h0))
      (fun j _ h0 ↦ hε2 j (by linear_combination h0))

/-- **Second closed-form `₃F₂(1)` expression (`\eqref{ACP_exp2}`)**: for `a ≠ 0`, `γ, x : ℂ`,
`n : ℕ` with `∀ j < n, γ - x + j ≠ 0` (note: NO condition on `γ + 1 + k`),
`C_n(x; a, γ) = ∑ k ≤ n, (-a)⁻¹ ^ k * ((-n)_k (γ - x)_k / k!) *
  ₃F₂(-k, γ, k - n; -n, γ - x | 1)`. -/
theorem eval_assocCharlier_eq_terminating3F2_second {a : ℂ} (ha : a ≠ 0) (γ x : ℂ) (n : ℕ)
    (hγx : ∀ j < n, γ - x + j ≠ 0) :
    (assocCharlier a γ n).eval x =
      ∑ k ∈ range (n + 1),
        (-a)⁻¹ ^ k *
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (γ - x) / (k ! : ℂ)) *
          Hypergeometric.terminatingGeneralized k ![-(k : ℂ), γ, (k : ℂ) - n]
            ![-(n : ℂ), γ - x] 1 := by
  rw [eval_assocCharlier_eq_closedForm_second_poleFree ha γ x n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← closedFormSecondSum_inner_eq hkn fun j hj ↦ hγx j (by omega)]; ring

/-- Real `a > 0` specialization of `\eqref{ACP_exp2}`. -/
theorem eval_assocCharlier_eq_terminating3F2_second_real {a : ℝ} (ha : 0 < a) (γ x : ℝ) (n : ℕ)
    (hγx : ∀ j < n, γ - x + j ≠ 0) :
    (assocCharlier a γ n).eval x =
      ∑ k ∈ range (n + 1),
        (-a)⁻¹ ^ k *
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (γ - x) / (k ! : ℝ)) *
          Hypergeometric.terminatingGeneralized k ![-(k : ℝ), γ, (k : ℝ) - n]
            ![-(n : ℝ), γ - x] 1 := by
  apply Complex.ofReal_injective
  have hC := eval_assocCharlier_eq_terminating3F2_second (Complex.ofReal_ne_zero.mpr ha.ne')
    (γ : ℂ) (x : ℂ) n (fun j hj ↦ by exact_mod_cast hγx j hj)
  rw [ofReal_eval_assocCharlier, hC]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_natCast,
    ofReal_ascPochhammer_eval]
  refine sum_congr rfl fun k _ ↦ congr_arg₂ (· * ·) rfl ?_
  rw [ofReal_terminatingGeneralized]; congr 1 <;> ext i <;> fin_cases i <;> simp

end ClosedForm

/-! ### Section 4: Corollary 3.1 (`(3.13)`, `\eqref{gener_2_CP}` `(3.14)`) and Erratum -/

section Corollary31AndErratum

private lemma summable_norm_charlier_weighted_gf {a γ : ℂ} (ha : a ≠ 0)
    (hγ : ∀ n : ℕ, γ + n ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    Summable (fun n : ℕ ↦ ‖γ / (γ + n) * (charlierPoly ℂ a n).eval x * t ^ n / (n ! : ℂ)‖) := by
  have hγ₁ : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ hγ (k + 1) (by push_cast; linear_combination h0)
  obtain ⟨Cγ, hCγ, hCγ_le⟩ := norm_div_add_nat_le γ hγ₁
  have hcg : ∀ w : ℂ, ‖w‖ < ‖a‖ →
      HasSum (fun n : ℕ ↦ (charlierPoly ℂ a n).eval x / (n ! : ℂ) * w ^ n)
        (Complex.exp w * (1 - w / a) ^ x) := fun w hw ↦
    (hasSum_charlier_gf ha x hw).congr_fun fun _ ↦ by ring
  have hs := summable_norm_of_hasSum_ball (norm_pos_iff.mpr ha) hcg ht
  refine (hs.mul_left Cγ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [show γ / (γ + n) * (charlierPoly ℂ a n).eval x * t ^ n / (n ! : ℂ) =
    (γ / (γ + n)) * ((charlierPoly ℂ a n).eval x / (n ! : ℂ) * t ^ n) by ring, norm_mul]
  have hbd : ‖γ / (γ + n)‖ ≤ Cγ := by
    cases n with
    | zero => simpa [div_self (by simpa using hγ 0)] using hCγ
    | succ n =>
      have hpoch : (ascPochhammer ℂ (n + 1)).eval γ / (ascPochhammer ℂ (n + 1)).eval (γ + 1) =
          γ / (γ + (n + 1 : ℕ)) := by
        have hne_n := ascPochhammer_eval_ne_zero_of_forall hγ₁ n
        rw [ascPochhammer_succ_left_eval n γ, ascPochhammer_succ_eval n (γ + 1),
          show γ + 1 + (n : ℂ) = γ + ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        field_simp [hne_n, hγ (n + 1)]
      rw [← hpoch]; exact hCγ_le (n + 1)
  exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

/-- **Weighted Charlier generating function (`\eqref{gener_2_CP}`, `(3.14)`)**: for `a ≠ 0`,
`γ + n ≠ 0` (`∀ n : ℕ`), `x : ℂ`, and `‖t‖ < ‖a‖`,
`∑' n, (γ / (γ + n)) * C_n(x; a) * t ^ n / n! = Φ₁(γ, -x; γ + 1; t / a, t)`.
(Note: the hypothesis `∀ n, γ + n ≠ 0` is essential because `γ = 0` makes the `n = 0` ratio
`γ / (γ + 0)` indeterminate `0 / 0`, while negative integers `γ ∈ ℤ_{< 0}` introduce
division-by-zero poles in `γ / (γ + n)` and `(γ + 1)_n`; see `hasSum_charlier_weighted_gf_repaired`
and `erratum_gener_2_CP_pole_at_neg_one`.) -/
theorem hasSum_charlier_weighted_gf {a γ : ℂ} (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ + n ≠ 0)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    HasSum (fun n : ℕ ↦ γ / (γ + n) * (charlierPoly ℂ a n).eval x * t ^ n / (n ! : ℂ))
      (Hypergeometric.humbertPhi1 γ (-x) (γ + 1) (t / a) t) := by
  have hγ₁ : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ hγ (k + 1) (by push_cast; linear_combination h0)
  let c : ℕ → ℂ := fun n ↦ γ / (γ + n) * (charlierPoly ℂ a n).eval x / (n ! : ℂ)
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, c n * w ^ n
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hF_sum : ∀ w : ℂ, ‖w‖ < ‖a‖ → HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) := fun w hw ↦
    ((summable_norm_charlier_weighted_gf ha hγ x hw).of_norm.congr fun _ ↦ by
      dsimp [c]; ring).hasSum
  let H : ℂ → ℂ := fun w ↦ Hypergeometric.humbertPhi1 γ (-x) (γ + 1) (w / a) w
  have hH_sum : ∀ w : ℂ, ‖w‖ < ‖a‖ →
      HasSum (fun n : ℕ ↦ humbertDiagCoeff γ (-x) (γ + 1) a⁻¹ 1 n * w ^ n) (H w) := fun w hw ↦ by
    let R : ℝ := (‖w‖ + ‖a‖) / 2
    have hRa : R < ‖a‖ := by dsimp [R]; linarith
    have haR : ‖a⁻¹‖ * R < 1 := by rw [norm_inv, inv_mul_lt_one₀ ha_pos]; exact hRa
    simpa only [H, div_eq_inv_mul, one_mul] using
      hasSum_humbertPhi1_comp_linear γ (-x) hγ₁ a⁻¹ 1 haR (z := w) (by dsimp [R]; linarith)
  have h_eq : ∀ w : ℂ, ‖w‖ < ‖a‖ → HasSum (fun n : ℕ ↦
      ((n : ℂ) + γ) * (c n - humbertDiagCoeff γ (-x) (γ + 1) a⁻¹ 1 n) * w ^ n) 0 := fun w hw ↦ by
    have hF_lhs :=
      (Complex.hasSum_eulerThetaOp_ball ha_pos hF_sum hw).add ((hF_sum w hw).mul_left γ)
    have hF_rhs : HasSum (fun n : ℕ ↦ ((n : ℂ) + γ) * c n * w ^ n)
        (γ * (Complex.exp w * (1 - w / a) ^ x)) := by
      refine ((hasSum_charlier_gf ha x hw).mul_left γ).congr_fun fun n ↦ ?_
      dsimp only [c]; field_simp [hγ n]; ring
    have hF_ode := hF_lhs.unique (hF_rhs.congr_fun fun _ ↦ by ring)
    have hH_ode : w * deriv H w + γ * H w = γ * (Complex.exp w * (1 - w / a) ^ x) := by
      let R : ℝ := (‖w‖ + ‖a‖) / 2
      have hRa : R < ‖a‖ := by dsimp [R]; linarith
      have haR : ‖a⁻¹‖ * R < 1 := by rw [norm_inv, inv_mul_lt_one₀ ha_pos]; exact hRa
      have hd := hasDerivAt_t_mul_humbertPhi1_succ γ (-x) a⁻¹ 1 hγ₁
        (by dsimp [R]; linarith [norm_nonneg w]) haR (t := w) (by dsimp [R]; linarith)
      have hfun : (fun z ↦ Hypergeometric.humbertPhi1 γ (-x) (γ + 1) (a⁻¹ * z) (1 * z)) = H := by
        ext z; simp [H, div_eq_inv_mul]
      rw [hfun, show Hypergeometric.humbertPhi1 γ (-x) (γ + 1) (a⁻¹ * w) (1 * w) = H w by
        simp [H, div_eq_inv_mul]] at hd
      rw [hd]; simp only [div_eq_inv_mul, neg_neg, one_mul]; ring
    have hH_lhs := (Complex.hasSum_eulerThetaOp_ball ha_pos hH_sum hw).add
      ((hH_sum w hw).mul_left γ)
    rw [hH_ode] at hH_lhs; rw [hF_ode] at hF_lhs
    have hsub := hF_lhs.sub hH_lhs; rw [sub_self] at hsub; exact hsub.congr_fun fun _ ↦ by ring
  have hcoeff_eq : ∀ n : ℕ, c n = humbertDiagCoeff γ (-x) (γ + 1) a⁻¹ 1 n := fun n ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_hasSum_pow_zero ha_pos h_eq n)).resolve_left
      (by simpa [add_comm] using hγ n))
  refine (hH_sum t ht).congr_fun fun n ↦ ?_; rw [← hcoeff_eq n]; dsimp only [c]; ring

/-- **Repaired weighted Charlier generating function (`\eqref{gener_2_CP}` with `n = 0` split)**:
valid for ALL `γ` satisfying `∀ k : ℕ, γ + 1 + k ≠ 0` (including `γ = 0`), replacing the `n = 0`
summand `γ / (γ + 0)` by `1`. -/
theorem hasSum_charlier_weighted_gf_repaired {a γ : ℂ} (ha : a ≠ 0)
    (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < ‖a‖) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else
        γ / (γ + n) * (charlierPoly ℂ a n).eval x * t ^ n / (n ! : ℂ))
      (Hypergeometric.humbertPhi1 γ (-x) (γ + 1) (t / a) t) := by
  by_cases hγ0 : γ = 0
  · subst hγ0; rw [zero_add, humbertPhi1_zero_first]
    refine (hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0)
      fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn).congr_fun fun n ↦ ?_
    cases n <;> simp
  · have hγ_all : ∀ n : ℕ, γ + n ≠ 0 := fun n ↦ by
      cases n with
      | zero => simpa using hγ0
      | succ n => exact fun h0 ↦ hγ n (by push_cast at h0 ⊢; linear_combination h0)
    refine (hasSum_charlier_weighted_gf ha hγ_all x ht).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [hγ0]
    | succ n => simp

/-- **Corollary 3.1 (`(3.13)`)**: for `a ≠ 0`, `γ, x : ℂ`, `n : ℕ` with `∀ k ≤ n, γ + k ≠ 0`,
`(n! / (γ + 1)_n) * C_n(x; a, γ) =
  ∑ k ≤ n, C(n, k) * (γ * (-1)^k / (γ + k)) * C_{n-k}(x; a) * C_k(-x - 1; -a)`. -/
theorem eval_assocCharlier_eq_sum_charlierPoly {a : ℂ} (ha : a ≠ 0) (γ x : ℂ) (n : ℕ)
    (hγ : ∀ k ≤ n, γ + k ≠ 0) :
    (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ + 1) * (assocCharlier a γ n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (γ * (-1 : ℂ) ^ k / (γ + k)) *
          (charlierPoly ℂ a (n - k)).eval x * (charlierPoly ℂ (-a) k).eval (-x - 1) := by
  have hbase : ∀ γ' : ℂ, (∀ k : ℕ, γ' + k ≠ 0) →
      (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ' + 1) * (assocCharlier a γ' n).eval x =
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (γ' * (-1 : ℂ) ^ k / (γ' + k)) *
          (charlierPoly ℂ a (n - k)).eval x * (charlierPoly ℂ (-a) k).eval (-x - 1) := by
    intro γ' hγ'
    have hγ'₁ : ∀ k : ℕ, γ' + 1 + k ≠ 0 := fun k h0 ↦
      hγ' (k + 1) (by push_cast; linear_combination h0)
    let c₁ : ℕ → ℂ := fun k ↦
      γ' / (γ' + k) * (charlierPoly ℂ (-a) k).eval (-x - 1) * (-1) ^ k / (k ! : ℂ)
    let c₂ : ℕ → ℂ := fun m ↦ (charlierPoly ℂ a m).eval x / (m ! : ℂ)
    have h1 : ∀ w : ℂ, ‖w‖ < ‖a‖ → HasSum (fun k ↦ c₁ k * w ^ k)
        (Hypergeometric.humbertPhi1 γ' (x + 1) (γ' + 1) (w / a) (-w)) := fun w hw ↦ by
      have hs := hasSum_charlier_weighted_gf (neg_ne_zero.mpr ha) hγ' (-x - 1)
        (t := -w) (by simpa [norm_neg] using hw)
      rw [show -(-x - 1) = x + 1 by ring, show (-w) / (-a) = w / a by ring] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [show (-w) = (-1 : ℂ) * w by ring, mul_pow]; dsimp only [c₁]; ring
    have h2 : ∀ w : ℂ, ‖w‖ < ‖a‖ → HasSum (fun m ↦ c₂ m * w ^ m)
        (Complex.exp w * (1 - w / a) ^ x) := fun w hw ↦
      (hasSum_charlier_gf ha x hw).congr_fun fun _ ↦ by dsimp only [c₂]; ring
    have hdiff : ∀ t : ℂ, ‖t‖ < ‖a‖ → HasSum (fun m : ℕ ↦
        ((assocCharlier a γ' m).eval x / (ascPochhammer ℂ m).eval (γ' + 1) -
          ∑ k ∈ range (m + 1), c₁ k * c₂ (m - k)) * t ^ m) 0 := fun t ht ↦ by
      have hgf : HasSum (fun m : ℕ ↦ (assocCharlier a γ' m).eval x /
          (ascPochhammer ℂ m).eval (γ' + 1) * t ^ m)
          (Complex.exp t * (1 - t / a) ^ x *
            Hypergeometric.humbertPhi1 γ' (x + 1) (γ' + 1) (t / a) (-t)) :=
        (hasSum_assocCharlier_gf ha γ' x hγ'₁ ht).congr_fun fun _ ↦ by ring
      have hmul := hasSum_cauchyProduct_ball (norm_pos_iff.mpr ha) h1 h2 ht
      rw [mul_comm] at hmul
      have hs := hgf.sub hmul; rw [sub_self] at hs; exact hs.congr_fun fun _ ↦ by ring
    have hmul := congrArg ((n ! : ℂ) * ·)
      (sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero (norm_pos_iff.mpr ha) hdiff n))
    rw [mul_sum] at hmul
    calc (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ' + 1) * (assocCharlier a γ' n).eval x
        = (n ! : ℂ) * ((assocCharlier a γ' n).eval x / (ascPochhammer ℂ n).eval (γ' + 1)) := by ring
      _ = ∑ k ∈ range (n + 1), (n ! : ℂ) * (c₁ k * c₂ (n - k)) := hmul
      _ = _ := by
          refine sum_congr rfl fun k hk ↦ ?_
          have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
            exact_mod_cast
              Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
          dsimp only [c₁, c₂]
          field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero, hγ' k]
          rw [← hch]; ring
  have hγn_ne := ascPochhammer_eval_ne_zero_of_lt (c := γ + 1) n fun k hk h0 ↦
    hγ (k + 1) (by omega) (by push_cast; linear_combination h0)
  refine eq_of_nhdsWithin_zero_eq
    (fun z ↦ (n ! : ℂ) / (ascPochhammer ℂ n).eval (z + 1) * (assocCharlier a z n).eval x)
    (fun z ↦ ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (z * (-1 : ℂ) ^ k / (z + k)) *
      (charlierPoly ℂ a (n - k)).eval x * (charlierPoly ℂ (-a) k).eval (-x - 1))
    ((continuousAt_const.div (continuous_ascPochhammer_eval n
      (continuous_id.add continuous_const)).continuousAt hγn_ne).mul
      (continuous_eval_assocCharlier a x n).continuousAt)
    (continuousAt_range_sum (n + 1) fun k hk ↦ ?_) ?_
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    exact (((continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).div
      (continuousAt_id.add continuousAt_const) (hγ k hkn))).mul continuousAt_const).mul
      continuousAt_const)
  · filter_upwards [eventually_nhdsWithin_all_add_ne_zero γ] with ε hε
    exact hbase (γ + (ε : ℂ)) hε

/-- **Erratum refuting the `(γ arbitrary)` claim in `\eqref{gener_2_CP}` (`(3.14)`)**:
at `γ = -1, a = 1, x = 0, t = 1 / 2`, we have `‖t‖ < ‖a‖`, yet the `n = 1` denominator
`γ + 1 = 0` vanishes while the `n = 1` numerator `(-1) * C_1(0; 1) * (1 / 2)^1 ≠ 0`, and
the first `Φ₁` denominator Pochhammer factor `(γ + 1)_1 = 0` vanishes. -/
theorem erratum_gener_2_CP_pole_at_neg_one :
    ‖(1 / 2 : ℂ)‖ < ‖(1 : ℂ)‖ ∧
      (-1 : ℂ) + 1 = 0 ∧
      (-1 : ℂ) * (charlierPoly ℂ 1 1).eval 0 * (1 / 2 : ℂ) ^ 1 ≠ 0 ∧
      (ascPochhammer ℂ 1).eval ((-1 : ℂ) + 1) = 0 := by
  refine ⟨by norm_num, by ring, ?_, ?_⟩
  · rw [Polynomial.eval_zero_charlierPoly]
    norm_num
  · simp

end Corollary31AndErratum

end Papers.arxiv_2103_08367

end
