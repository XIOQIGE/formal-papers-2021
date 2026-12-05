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

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertPhi1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Associated Laguerre Polynomials: Limits, Closed Forms, and Generating Functions

Formalization of Section 3.2 and Proposition 3.2 (Section 5) of Khalid Ahbli, *Closed-form
expressions, generating function and Mehler-Heine type formula for the associated Meixner
polynomials and some applications* (`arXiv:2103.08367v1`): limit relations from associated
Meixner and Meixner–Pollaczek polynomials (`\eqref{LR_ALP-AMP}`, `Remark 3.1`), generating
functions and connection formulas (`Proposition 3.2`, `\eqref{gen_ALP_1}`, `\eqref{gener_LP}`,
`(3.20)`, `\eqref{Cor_gener_ALP_1}`, `\eqref{par_case}`, `Remark 3.2`), errata refuting
`\eqref{Cor_gener_ALP_1}` at `γ = -1` and `t.re ≥ 1 / 2`, and `₃F₂(1)` closed forms
(`\eqref{ALP_exp}`, `Remark 3.1 (3.17)`).
-/

public section
noncomputable section
namespace Papers.arxiv_2103_08367
open Finset Polynomial Filter Topology Hypergeometric

/-! ### Private Algebraic, Continuity, and Power-Series Helpers -/

private lemma poch_ne_zero (c : ℂ) {k m n : ℕ} (hc : ∀ j < n, c + j ≠ 0) (hkm : k + m ≤ n) :
    (ascPochhammer ℂ m).eval (c + k) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨i, hi, h0⟩
  exact hc (k + i) (by omega) (by push_cast; linear_combination h0)
private lemma poch_ne_zero_add_one {c : ℂ} {k n : ℕ} (hc : ∀ j < n, c + j + 1 ≠ 0)
    (hkn : k ≤ n) : (ascPochhammer ℂ k).eval (c + 1) ≠ 0 := by
  simpa using poch_ne_zero (c + 1) (k := 0) (fun i hi h0 ↦ hc i hi (by linear_combination h0))
    (by omega)
private lemma poch_ne_zero_forall (c : ℂ) (hc : ∀ j : ℕ, c + j ≠ 0) (m : ℕ) :
    (ascPochhammer ℂ m).eval c ≠ 0 := by simpa using poch_ne_zero c (k := 0) (fun j _ ↦ hc j) le_rfl

private lemma ascPochhammer_neg_natCast_eq {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * ((n.factorial : ℂ) / ((n - k).factorial : ℂ)) := by
  have h1 := ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k
  rw [div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)] at h1
  have hch : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  field_simp [Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]; rw [h1]
  linear_combination (-1 : ℂ) ^ k * hch

private lemma norm_ascPochhammer_div_factorial_le (a : ℂ) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval a‖ / (k.factorial : ℝ) ≤ 2 ^ (⌈‖a‖⌉₊ + k) := by
  let M := ⌈‖a‖⌉₊
  suffices ‖(ascPochhammer ℂ k).eval a‖ / (k.factorial : ℝ) ≤ ((M + k).choose k : ℝ) from
    this.trans (by exact_mod_cast Nat.choose_le_two_pow (M + k) k)
  induction k with | zero => simp | succ m ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, mul_comm (m + 1), Nat.cast_mul,
      mul_div_mul_comm]
    have h1 : ‖a + m‖ / ((m + 1 : ℕ) : ℝ) ≤ ((M + m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      gcongr; have := (norm_add_le a m).trans (add_le_add (Nat.le_ceil ‖a‖) le_rfl)
      rw [Complex.norm_natCast] at this; push_cast; linarith
    have hnat : ((M + m).choose m : ℝ) * ((M + m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((M + (m + 1)).choose (m + 1) : ℝ) := by
        exact_mod_cast show (M + m).choose m * (M + m + 1) = (m + 1) * (M + (m + 1)).choose (m + 1)
          by rw [show M + (m + 1) = M + m + 1 by omega]
             linarith [Nat.add_one_mul_choose_eq (M + m) m]
    exact (mul_le_mul ih h1 (by positivity) (by positivity)).trans_eq
      (by rw [← mul_div_assoc, hnat, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr m.succ_ne_zero)])

private lemma lower_bound_add_nat_norm (c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ m : ℕ, d₀ ≤ ‖c + m‖ := by
  let K := ⌈‖c‖⌉₊ + 2
  refine ⟨min 1 ((range K).inf' ⟨0, mem_range.mpr (by positivity)⟩ fun m ↦ ‖c + m‖),
    lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun m _ ↦ norm_pos_iff.mpr (hc m)),
    min_le_left _ _, fun m ↦ ?_⟩
  by_cases hm : m < K; · exact (min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hm))
  · have := norm_sub_norm_le (m : ℂ) (-c)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast, add_comm (m : ℂ)] at this
    have hK : (K : ℝ) ≤ m := Nat.cast_le.mpr (not_lt.mp hm); push_cast [K] at hK
    exact (min_le_left _ _).trans (by linarith [Nat.le_ceil ‖c‖])

private lemma eventually_nhdsWithin_all_add_ne_zero (c : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, c + (ε : ℂ) + k ≠ 0 := by
  let K := ⌈‖c‖⌉₊ + 1; let δk : ℕ → ℝ := fun k ↦ if c.re + k < 0 then -(c.re + k) else 1
  have hδ : 0 < min 1 ((range K).inf' ⟨0, mem_range.mpr (by positivity)⟩ δk) := lt_min zero_lt_one
    ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by dsimp [δk]; split_ifs <;> linarith)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε (hε0 : 0 < ε) k h0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε0.le] at hε
  have hre : c.re + ε + k = 0 := by simpa using congrArg Complex.re h0
  by_cases hk : k < K
  · have h1 := hε.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hk)))
    dsimp only [δk] at h1; split_ifs at h1 <;> linarith
  · have hK : (K : ℝ) ≤ k := Nat.cast_le.mpr (not_lt.mp hk); push_cast [K] at hK
    linarith [(neg_le_abs c.re).trans ((Complex.abs_re_le_norm c).trans (Nat.le_ceil ‖c‖))]

private lemma eq_of_nhdsWithin_zero_eq {f g : ℂ → ℂ} {γ : ℂ} (hf : ContinuousAt f γ)
    (hg : ContinuousAt g γ) (heq : (fun ε : ℝ ↦ f (γ + ε)) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ g (γ + ε)) :
    f γ = g γ :=
  have h : Tendsto (fun ε : ℝ ↦ γ + (ε : ℂ)) (𝓝[>] 0) (nhds γ) := tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : ContinuousAt (fun ε : ℝ ↦ γ + (ε : ℂ)) 0).tendsto)
  tendsto_nhds_unique ((hf.tendsto.comp h).congr' heq) (hg.tendsto.comp h)

private lemma continuousAt_eval_assocLaguerre (α x : ℂ) {γ : ℂ} {n : ℕ}
    (hγ : ∀ k < n, γ + k + 1 ≠ 0) :
    ContinuousAt (fun γ' : ℂ ↦ (assocLaguerre α γ' n).eval x) γ := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | m
    · simp only [assocLaguerre_zero, eval_one]; exact continuousAt_const
    · simp only [Nat.zero_add, assocLaguerre_one, eval_mul, eval_C, eval_sub, eval_X]
      exact ((continuousAt_id.add continuousAt_const).inv₀ (by simpa using hγ 0 (by omega))).mul
        (by fun_prop)
    · simp only [assocLaguerre_succ_succ, eval_mul, eval_C, eval_sub, eval_X]
      exact (ContinuousAt.inv₀ (by fun_prop) fun h0 ↦ hγ (m + 1) (Nat.lt_succ_self _)
        (by push_cast; linear_combination h0)).mul (((by fun_prop : ContinuousAt
          (fun γ' : ℂ ↦ 2 * ((m : ℂ) + 1 + γ') + α + 1 - x) γ).mul (ih (m + 1) (by omega)
          fun k hk ↦ hγ k (by omega))).sub ((by fun_prop : ContinuousAt
            (fun γ' : ℂ ↦ (m : ℂ) + 1 + γ' + α) γ).mul (ih m (by omega) fun k hk ↦
              hγ k (by omega))))

private lemma bound_of_hasSum_real {c : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable fun n ↦ c n * (r : ℂ) ^ n) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖c n‖ * r ^ n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero.norm 1 zero_lt_one
  refine ⟨max 1 ((range (N + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦ ‖c k‖ * r ^ k),
    by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (le_sup' (fun k ↦ ‖c k‖ * r ^ k) (mem_range.mpr (by omega))).trans (le_max_right 1 _)
  · simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hr] using
      (hN n (not_lt.mp hn)).le.trans (le_max_left _ _)

private lemma analyticOnNhd_tsum_ball {c : ℕ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w)) :
    AnalyticOnNhd ℂ g (Metric.ball 0 R) := fun w hw ↦ by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hfp : HasFPowerSeriesOnBall g p 0 (ENNReal.ofReal R) :=
    ⟨ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
      obtain ⟨C, _, hC⟩ := bound_of_hasSum_real r.2
        (hg (r : ℝ) (by simpa [Real.norm_of_nonneg r.2] using hr)).summable
      exact FormalMultilinearSeries.le_radius_of_bound p C fun n ↦ by simpa [p] using hC n,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff hR] at hy
      simpa [p, smul_eq_mul, mul_comm] using hg y hy⟩
  rw [Metric.mem_ball, dist_zero_right] at hw; exact hfp.analyticOnNhd w (by
    rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff hR])

private lemma hasSum_taylor_ball {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n g 0 / (n.factorial : ℂ)) * z ^ n) (g z) :=
  (Complex.hasSum_taylorSeries_on_ball hg.differentiableOn (by simpa)).congr_fun fun n ↦ by
    simp [smul_eq_mul, div_eq_mul_inv]; ring
private lemma eq_zero_of_hasSum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) 0) (n : ℕ) : c n = 0 := by
  have hi := Complex.iteratedDeriv_powerSeries (g := fun _ ↦ 0) hR n hc (z := 0) (by simpa)
  rw [iteratedDeriv_const, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]] at hi
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    (by simpa [Nat.descFactorial_self] using hi.symm)
private lemma hasSum_pow_mul {a : ℕ → ℂ} {t S : ℂ} (k : ℕ)
    (h : HasSum (fun n : ℕ ↦ a n * t ^ n) S) :
    HasSum (fun n : ℕ ↦ (if n < k then 0 else a (n - k)) * t ^ n) (t ^ k * S) := by
  refine (hasSum_nat_add_iff' k).mp ?_
  rw [sum_eq_zero fun i hi ↦ by simp [mem_range.mp hi], sub_zero]
  exact (h.mul_left (t ^ k)).congr_fun fun n ↦ by simp [show ¬(n + k < k) by omega, pow_add]; ring
private lemma cpow_eq_mul_cpow_sub_one {z : ℂ} (hz : z ≠ 0) (c : ℂ) : z ^ c = z * z ^ (c - 1) := by
  conv_lhs => rw [show c = 1 + (c - 1) by ring]; rw [Complex.cpow_add _ _ hz, Complex.cpow_one]

private lemma eq_eval_assocLaguerre_of_ode (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + k + 1 ≠ 0)
    {R : ℝ} (hR : 0 < R) {c : ℕ → ℂ} {g : ℂ → ℂ} (hc0 : c 0 = 1)
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w))
    (hode : ∀ w : ℂ, ‖w‖ < R → w * (1 - w) ^ 2 * deriv g w +
        (γ - (2 * γ + α + 1 - x) * w + (γ + α + 1) * w ^ 2) * g w = γ) (n : ℕ) :
    c n = (assocLaguerre α γ n).eval x := by
  let D : ℕ → ℂ := fun | 0 => γ * c 0 - γ | k + 1 => ((k : ℂ) + γ + 1) * c (k + 1) -
    (2 * ((k : ℂ) + γ) + α + 1 - x) * c k + if k = 0 then 0 else ((k : ℂ) + γ + α) * c (k - 1)
  have hD0 : ∀ w : ℂ, ‖w‖ < R → HasSum (fun m : ℕ ↦ D m * w ^ m) 0 := fun w hw ↦ by
    have hth := Complex.hasSum_eulerThetaOp_ball hR hg hw; have h0 := hg w hw
    have hconst : HasSum (fun m : ℕ ↦ (if m = 0 then γ else 0) * w ^ m) γ :=
      (hasSum_ite_eq (0 : ℕ) γ).congr_fun fun m ↦ by rcases m with _ | m <;> simp
    have hcomb := ((((hth.sub ((hasSum_pow_mul 1 hth).mul_left 2)).add (hasSum_pow_mul 2 hth)).add
      (h0.mul_left γ)).sub ((hasSum_pow_mul 1 h0).mul_left (2 * γ + α + 1 - x))).add
      ((hasSum_pow_mul 2 h0).mul_left (γ + α + 1)) |>.sub hconst
    rw [show w * deriv g w - 2 * (w ^ 1 * (w * deriv g w)) + w ^ 2 * (w * deriv g w) + γ * g w -
      (2 * γ + α + 1 - x) * (w ^ 1 * g w) + (γ + α + 1) * (w ^ 2 * g w) - γ = 0 by
      rw [pow_one]; linear_combination hode w hw] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    rcases m with _ | _ | k
    · simp [D]
    · simp [D]; ring
    · simp only [D, show ¬ k + 2 < 1 by omega, show ¬ k + 2 < 2 by omega, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]; push_cast; ring
  simpa [hc0] using eq_mul_eval_assocLaguerre_of_recurrence α γ x hγ c
    (fun m ↦ eq_zero_of_hasSum_pow_zero hR hD0 (m + 1)) n

private def humbertDiagCoeff (a b c y : ℂ) (N : ℕ) : ℂ :=
  ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval c) * ∑ m ∈ range (N + 1),
    ((ascPochhammer ℂ m).eval b / (m.factorial : ℂ)) * (y ^ (N - m) / ((N - m).factorial : ℂ))

private lemma hasSum_humbertPhi1_comp_linear (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (y : ℂ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun N ↦ humbertDiagCoeff a b c y N * z ^ N) (humbertPhi1 a b c z (y * z)) := by
  let e : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ :=
    ⟨fun s ↦ (s.2.1, s.1 - s.2.1), fun mn ↦ ⟨mn.1 + mn.2, ⟨mn.1, Nat.lt_succ_of_le (by omega)⟩⟩,
     fun ⟨N, ⟨m, hm⟩⟩ ↦ by
       have hN : m + (N - m) = N := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
       exact Sigma.ext hN ((Fin.heq_ext_iff (congrArg Nat.succ hN)).mpr rfl),
     fun ⟨_, _⟩ ↦ by simp⟩
  refine (((Equiv.hasSum_iff e).mpr (hasSum_humbertPhi1 a b hc hz (y * z))).sigma
    fun _ ↦ hasSum_fintype _).congr_fun fun N ↦ ?_
  dsimp only [humbertDiagCoeff, Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ humbertPhi1Coeff a b c m (N - m) * z ^ m *
    (y * z) ^ (N - m)) (N + 1), mul_sum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  have hadd : m + (N - m) = N := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))
  rw [humbertPhi1Coeff_def, hadd, mul_pow, show z ^ N = z ^ m * z ^ (N - m) by rw [← pow_add, hadd]]
  ring

private lemma hasDerivAt_t_mul_humbertPhi1_succ (a b y : ℂ) (ha : ∀ k : ℕ, (a + 1) + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) :
    t * deriv (fun z ↦ humbertPhi1 a b (a + 1) z (y * z)) t + a * humbertPhi1 a b (a +
      1) t (y * t) =
      a * (1 - t) ^ (-b) * Complex.exp (y * t) := by
  have hf : ∀ w, ‖w‖ < 1 → HasSum (fun N ↦ humbertDiagCoeff a b (a + 1) y N * w ^ N)
      (humbertPhi1 a b (a + 1) w (y * w)) := fun _ hw ↦ hasSum_humbertPhi1_comp_linear a b ha y hw
  have hcomb := (Complex.hasSum_eulerThetaOp_ball zero_lt_one hf ht).add ((hf t ht).mul_left a)
  let u : ℕ → ℂ := fun m ↦ (ascPochhammer ℂ m).eval b / (m.factorial : ℂ) * t ^ m
  let v : ℕ → ℂ := fun n ↦ (y * t) ^ n / (n.factorial : ℂ)
  have hu_norm : Summable fun m ↦ ‖u m‖ := by
    refine ((summable_norm_humbertPhi1 1 b (c := (1 : ℂ)) (fun n ↦ by
      rw [add_comm]; exact_mod_cast Nat.succ_ne_zero n) ht 0).comp_injective
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun m : ℕ ↦ (m, 0))).congr
      fun m ↦ ?_
    have hm1 : (ascPochhammer ℂ m).eval (1 : ℂ) ≠ 0 := by
      rw [ascPochhammer_eval_one]; exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [u, Function.comp_apply, humbertPhi1Coeff_def, add_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, pow_zero, mul_div_mul_left _ _ hm1]
  have hv_norm : Summable fun n ↦ ‖v n‖ := by
    simpa [v, norm_div, norm_pow, norm_mul, Complex.norm_natCast] using
      Real.summable_pow_div_factorial (‖y‖ * ‖t‖)
  have hprod := (hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm).mul_left a
  rw [(Complex.hasSum_one_sub_cpow_neg b ht).tsum_eq, (show HasSum v (Complex.exp (y * t)) by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (y * t)).tsum_eq,
    ← mul_assoc] at hprod
  refine hcomb.unique (hprod.congr_fun fun N ↦ ?_)
  have hpoch : ((N : ℂ) + a) *
      ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval (a + 1)) = a := by
    have h1 := (ascPochhammer_succ_eval N a).symm.trans (ascPochhammer_eval_succ_left N a)
    field_simp [poch_ne_zero_forall (a + 1) ha N]; linear_combination h1
  dsimp only [humbertDiagCoeff, u, v]
  rw [show (N : ℂ) * (_ * _) * t ^ N + a * (_ * _ * t ^ N) = (((N : ℂ) + a) *
      ((ascPochhammer ℂ N).eval a / (ascPochhammer ℂ N).eval (a + 1))) *
      ((∑ m ∈ range (N + 1), _) * t ^ N) by ring, hpoch, sum_mul]
  refine congrArg (a * ·) (sum_congr rfl fun m hm ↦ ?_)
  rw [mul_pow, show t ^ N = t ^ m * t ^ (N - m) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))]]; ring

private lemma analyticOnNhd_humbertPhi1_comp (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (y : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ humbertPhi1 a b c z (y * z)) (Metric.ball 0 1) :=
  analyticOnNhd_tsum_ball zero_lt_one fun _ hz ↦ hasSum_humbertPhi1_comp_linear a b hc y hz

/-! ### Section 1: Meixner-to-Laguerre and AMPP-to-Laguerre Limits -/

section LimitRelations

private lemma tendsto_threeTerm_rec {α : Type*} {f : Filter α} (F : ℕ → α → ℂ) (L : ℕ → ℂ)
    (N : ℕ) (h0 : Tendsto (F 0) f (nhds (L 0))) (h1 : Tendsto (F 1) f (nhds (L 1)))
    (a b : ℕ → α → ℂ) (c a₀ b₀ : ℕ → ℂ)
    (ha : ∀ m, m + 2 ≤ N → Tendsto (a m) f (nhds (a₀ m)))
    (hb : ∀ m, m + 2 ≤ N → Tendsto (b m) f (nhds (b₀ m)))
    (hF : ∀ m, m + 2 ≤ N → F (m + 2) =ᶠ[f] fun t ↦ a m t * (b m t * F (m + 1) t - c m * F m t))
    (hL : ∀ m, m + 2 ≤ N → L (m + 2) = a₀ m * (b₀ m * L (m + 1) - c m * L m)) :
    ∀ n ≤ N, Tendsto (F n) f (nhds (L n)) := by
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · rw [hL m hn]
      exact ((ha m hn).mul (((hb m hn).mul (ih _ (Nat.lt_succ_self _)
        (by omega))).sub (tendsto_const_nhds.mul (ih _ (by omega) (by omega))))).congr'
        (hF m hn).symm

/-- **Meixner-to-Laguerre limit (`\eqref{LR_ALP-AMP}`)**: for `∀ k < n, γ + k + 1 ≠ 0`,
`L_n^{(α)}(x; γ) = lim_{c → 1} (1 / (γ + 1)_n) * M_n(x / (1 - c); α + 1, c, γ)`. -/
theorem tendsto_eval_assocMeixner_div_eq_assocLaguerre (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) :
    Tendsto (fun c : ℂ ↦ ((ascPochhammer ℂ n).eval (γ + 1))⁻¹ *
        (assocMeixner (α + 1) c γ n).eval (x / (1 - c)))
      (𝓝[≠] (1 : ℂ)) (nhds ((assocLaguerre α γ n).eval x)) := by
  have h0 : ∀ᶠ c : ℂ in 𝓝[≠] 1, c ≠ 0 ∧ c ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with c h1 h0; exact ⟨h0, h1⟩
  let F : ℕ → ℂ → ℂ := fun k c ↦
    ((ascPochhammer ℂ k).eval (γ + 1))⁻¹ * (assocMeixner (α + 1) c γ k).eval (x / (1 - c))
  refine tendsto_threeTerm_rec F (fun k ↦ (assocLaguerre α γ k).eval x) n
    (by simp [F, assocMeixner_zero, assocLaguerre_zero]) ?_ (fun m c ↦ (c * ((m : ℂ) + γ + 2))⁻¹)
    (fun m c ↦ -x + (c + 1) * ((m : ℂ) + 1 + γ) + (α + 1) * c) (fun m ↦ (m : ℂ) + 1 + γ + α)
    (fun m ↦ ((1 : ℂ) * ((m : ℂ) + γ + 2))⁻¹)
    (fun m ↦ -x + (1 + 1) * ((m : ℂ) + 1 + γ) + (α + 1) * 1)
    (fun m hm ↦ (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)).inv₀ <|
      by simpa using fun h ↦ hγ (m + 1) (by omega) (by push_cast; linear_combination h))
    (fun m _ ↦ tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun c : ℂ ↦
      -x + (c + 1) * ((m : ℂ) + 1 + γ) + (α + 1) * c).continuousAt.tendsto)
    (fun m hm ↦ by
      have hm1 : (m : ℂ) + 1 + γ ≠ 0 := fun h ↦ hγ m (by omega) (by linear_combination h)
      have hm2 : (m : ℂ) + γ + 2 ≠ 0 :=
        fun h ↦ hγ (m + 1) (by omega) (by push_cast; linear_combination h)
      filter_upwards [h0] with c ⟨hc0, hc1⟩
      have hrec := eval_assocMeixner_add_two (α + 1) hc0 γ (x / (1 - c)) m
      rw [show (c - 1) * (x / (1 - c)) = -x by field_simp [sub_ne_zero.mpr hc1.symm]; ring] at hrec
      dsimp only [F]; rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        show γ + 1 + (m : ℂ) = m + 1 + γ by ring,
        show γ + 1 + ((m + 1 : ℕ) : ℂ) = m + γ + 2 by push_cast; ring]
      field_simp [hc0, hm1, hm2, poch_ne_zero_add_one hγ (by omega : m ≤ n)]
      linear_combination hrec)
    (fun _ _ ↦ by simp only [assocLaguerre_succ_succ, eval_mul, eval_C, eval_sub, eval_X]; ring)
    n le_rfl
  have hc : ContinuousAt
      (fun c : ℂ ↦ (γ + 1)⁻¹ * (c⁻¹ * (-x + (c + 1) * γ + (α + 1) * c))) 1 :=
    continuousAt_const.mul ((continuousAt_id.inv₀ one_ne_zero).mul (by fun_prop))
  rw [show (assocLaguerre α γ 1).eval x =
      (γ + 1)⁻¹ * ((1 : ℂ)⁻¹ * (-x + (1 + 1) * γ + (α + 1) * 1)) by
    simp only [assocLaguerre_one, eval_mul, eval_C, eval_sub, eval_X]; ring]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr' ?_
  filter_upwards [h0] with c ⟨_, hc1⟩
  have hm : (c - 1) * (x / (1 - c)) = -x := by field_simp [sub_ne_zero.mpr hc1.symm]; ring
  simp only [F, assocMeixner_one, ascPochhammer_one, eval_mul, eval_C, eval_add, eval_X, hm]; ring

/-- Real-variable form of the Meixner-to-Laguerre limit (`\eqref{LR_ALP-AMP}`). -/
theorem tendsto_eval_assocMeixner_div_eq_assocLaguerre_real (α γ x : ℝ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℝ) + 1 ≠ 0) :
    Tendsto (fun c : ℝ ↦ ((ascPochhammer ℝ n).eval (γ + 1))⁻¹ *
        (assocMeixner (α + 1) c γ n).eval (x / (1 - c)))
      (𝓝[≠] (1 : ℝ)) (nhds ((assocLaguerre α γ n).eval x)) := by
  have hc := tendsto_eval_assocMeixner_div_eq_assocLaguerre α γ x n
    (fun k hk ↦ by exact_mod_cast hγ k hk)
  have hmap : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] (1 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨Complex.continuous_ofReal.continuousWithinAt, eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun _ h1 h ↦ h1 (Complex.ofReal_injective h))⟩
  rw [show (assocLaguerre (α : ℂ) (γ : ℂ) n).eval (x : ℂ) =
      (((assocLaguerre α γ n).eval x : ℝ) : ℂ) by
    change _ = Complex.ofRealHom _; rw [← eval_map_apply, map_assocLaguerre]; simp] at hc
  refine Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.mpr
    ((hc.comp hmap).congr' (Eventually.of_forall fun c ↦ ?_))
  have hM : (assocMeixner ((α : ℂ) + 1) (c : ℂ) (γ : ℂ) n).eval ((x : ℂ) / (1 - c)) =
      (((assocMeixner (α + 1) c γ n).eval (x / (1 - c)) : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom _; rw [← eval_map_apply, map_assocMeixner]; simp
  have hp : (ascPochhammer ℂ n).eval ((γ : ℂ) + 1) =
      (((ascPochhammer ℝ n).eval (γ + 1) : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom _; rw [← eval_map_apply, ascPochhammer_map]; simp
  dsimp only [Function.comp_apply]; rw [hM, hp]; push_cast; rfl

/-- **Associated Meixner–Pollaczek to Laguerre limit (`Remark 3.1`)**:
for `∀ k < n, γ + k + 1 ≠ 0`,
`L_n^{(α)}(x; γ) = lim_{φ → 0} P_n^{((α + 1)/2)}(-x / (2 sin φ); φ, γ)`. -/
theorem tendsto_eval_assocMeixnerPollaczek_eq_assocLaguerre (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) :
    Tendsto (fun φ : ℂ ↦ (assocMeixnerPollaczek ((α + 1) / 2) φ γ n).eval
        (-x / (2 * Complex.sin φ)))
      (𝓝[≠] (0 : ℂ)) (nhds ((assocLaguerre α γ n).eval x)) := by
  have hball : ∀ᶠ φ : ℂ in 𝓝[≠] 0, Complex.sin φ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos)] with φ hφ0 hφb hsin
    rw [Metric.mem_ball, dist_zero_right] at hφb; obtain ⟨k, rfl⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs fun hk ↦ hφ0 (by simp [hk])
    have hn : ‖(k : ℂ) * Real.pi‖ = |(k : ℝ)| * Real.pi := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  let P : ℕ → ℂ → ℂ := fun k φ ↦
    (assocMeixnerPollaczek ((α + 1) / 2) φ γ k).eval (-x / (2 * Complex.sin φ))
  refine tendsto_threeTerm_rec P (fun k ↦ (assocLaguerre α γ k).eval x) n
    (by simp [P, assocMeixnerPollaczek_zero, assocLaguerre_zero]) ?_ (fun m _ ↦ ((m : ℂ) + γ + 2)⁻¹)
    (fun m φ ↦ -x + (2 * ((m : ℂ) + 1 + γ) + α + 1) * Complex.cos φ)
    (fun m ↦ (m : ℂ) + 1 + γ + α) (fun m ↦ ((m : ℂ) + γ + 2)⁻¹)
    (fun m ↦ -x + (2 * ((m : ℂ) + 1 + γ) + α + 1) * 1) (fun _ _ ↦ tendsto_const_nhds)
    (fun m _ ↦ tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa [Complex.cos_zero] using (by fun_prop : ContinuousAt
        (fun φ : ℂ ↦ -x + (2 * ((m : ℂ) + 1 + γ) + α + 1) * Complex.cos φ) 0).tendsto)
    (fun m hm ↦ by
      have hm2 : γ + (m : ℂ) + 2 ≠ 0 :=
        fun h0 ↦ hγ (m + 1) (by omega) (by push_cast; linear_combination h0)
      filter_upwards [hball] with φ hsin; set z := -x / (2 * Complex.sin φ)
      have hrec := eval_assocMeixnerPollaczek_add_two ((α + 1) / 2) φ γ z m hm2
      have hmul : z * Complex.sin φ = -x / 2 := by dsimp [z]; field_simp [hsin]
      rw [show 2 * (z * Complex.sin φ + ((m : ℂ) + 1 + γ + (α + 1) / 2) * Complex.cos φ) =
          -x + (2 * ((m : ℂ) + 1 + γ) + α + 1) * Complex.cos φ by rw [hmul]; ring,
        show (m : ℂ) + γ + 2 * ((α + 1) / 2) = m + 1 + γ + α by ring] at hrec
      dsimp only [P]; rw [← show z = -x / (2 * Complex.sin φ) from rfl]
      field_simp [show (m : ℂ) + γ + 2 ≠ 0 from fun h0 ↦ hm2 (by linear_combination h0)]
      linear_combination hrec)
    (fun _ _ ↦ by simp only [assocLaguerre_succ_succ, eval_mul, eval_C, eval_sub, eval_X]; ring)
    n le_rfl
  rw [show (assocLaguerre α γ 1).eval x = (γ + 1)⁻¹ * (-x + (2 * γ + α + 1) * Complex.cos 0) by
    simp only [assocLaguerre_one, Complex.cos_zero, eval_mul, eval_C, eval_sub, eval_X]; ring]
  refine (tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : ContinuousAt
    (fun φ : ℂ ↦ (γ + 1)⁻¹ * (-x + (2 * γ + α + 1) * Complex.cos φ)) 0).tendsto).congr' ?_
  filter_upwards [hball] with φ hsin
  simp only [P, assocMeixnerPollaczek_one, eval_mul, eval_C, eval_add, eval_X]; field_simp [hsin]
  ring

end LimitRelations

/-! ### Section 2: Generating Functions, Connection Formula, Remark 3.2, and Errata -/

section GeneratingFunctions

private def laguerreGF (α x t : ℂ) : ℂ := (1 - t) ^ (-α - 1) * Complex.exp (x * t / (t - 1))
private def weightedLaguerreGF (α γ x t : ℂ) : ℂ :=
  (1 - t) ^ (-γ) * Hypergeometric.humbertPhi1 γ (γ - α) (γ + 1) (t / (t - 1)) (x * t / (t - 1))
private def assocLaguerreGF (α γ x t : ℂ) : ℂ := (1 - t) ^ (-γ - α - 1) *
  Complex.exp (x * t / (t - 1)) * Hypergeometric.humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1))
    (-x * t / (t - 1))

private lemma sub_one_ne_zero {t : ℂ} (ht : ‖t‖ < 1) : t - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ by rw [h, norm_one] at ht; linarith

private lemma one_sub_ne_zero {t : ℂ} (ht : ‖t‖ < 1) : 1 - t ≠ 0 :=
  (Complex.mem_slitPlane_iff_arg.mp (Complex.slitPlane_one_sub_of_norm_lt_one ht)).2

private lemma one_sub_cpow_inv {t : ℂ} (ht : ‖t‖ < 1) (c : ℂ) : (1 - t)⁻¹ ^ c = (1 - t) ^ (-c) := by
  rw [Complex.inv_cpow (1 - t) c
    (Complex.mem_slitPlane_iff_arg.mp (Complex.slitPlane_one_sub_of_norm_lt_one ht)).1,
    Complex.cpow_neg]

private lemma hasDerivAt_laguerreGF (α x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasDerivAt (laguerreGF α x) (((α + 1) / (1 - t) - x / (1 - t) ^ 2) * laguerreGF α x t) t := by
  have h1t := one_sub_ne_zero ht
  have hd_pow := ((hasDerivAt_id' t).const_sub (1 : ℂ)).cpow_const
    (c := -α - 1) (Complex.slitPlane_one_sub_of_norm_lt_one ht)
  have hd_arg : HasDerivAt (fun u : ℂ ↦ x * u / (u - 1))
      ((x * (t - 1) - x * t * 1) / (t - 1) ^ 2) t :=
    (((hasDerivAt_id' t).const_mul x).div ((hasDerivAt_id' t).sub_const 1)
      (sub_one_ne_zero ht)).congr_deriv (by ring)
  refine (hd_pow.mul ((Complex.hasDerivAt_exp _).comp t hd_arg)).congr_deriv ?_
  dsimp only [Function.comp_apply, laguerreGF]
  rw [cpow_eq_mul_cpow_sub_one h1t (-α - 1), show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
  field_simp [h1t]; ring

private lemma humbertPhi1_zero_param (b c u v : ℂ) : Hypergeometric.humbertPhi1 0 b c u v = 1 := by
  rw [Hypergeometric.humbertPhi1_def, tsum_eq_single (0, 0)]; · simp
  · rintro ⟨m, n⟩ hmn; rw [Hypergeometric.humbertPhi1Coeff_def,
      ascPochhammer_ne_zero_eval_zero ℂ fun h ↦ hmn (by ext <;> omega)]; simp

/-- **Generating function of classical Laguerre polynomials (`\eqref{gener_LP}`)**:
for `‖t‖ < 1`, `∑ t^n L_n^{(α)}(x) = (1 - t)^(-α - 1) exp(x t / (t - 1))`. -/
theorem hasSum_genLaguerre_gf (α x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (genLaguerre ℂ α n).eval x)
      ((1 - t) ^ (-α - 1) * Complex.exp (x * t / (t - 1))) := by
  have han : AnalyticOnNhd ℂ (laguerreGF α x) (Metric.ball 0 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (Complex.slitPlane_one_sub_of_norm_lt_one hw)).mul (((analyticAt_const.mul analyticAt_id).div
        (analyticAt_id.sub analyticAt_const) (sub_one_ne_zero hw)).cexp)
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ ↦
      (iteratedDeriv n (laguerreGF α x) 0 / (n.factorial : ℂ)) * w ^ n) (laguerreGF α x w) :=
    fun _ hw ↦ hasSum_taylor_ball han hw
  have hode : ∀ w : ℂ, ‖w‖ < 1 → w * (1 - w) ^ 2 * deriv (laguerreGF α x) w +
      (0 - (2 * 0 + α + 1 - x) * w + (0 + α + 1) * w ^ 2) * laguerreGF α x w = 0 := fun w hw ↦ by
    rw [(hasDerivAt_laguerreGF α x hw).deriv]; field_simp [one_sub_ne_zero hw]; ring
  have hcn : ∀ n : ℕ, iteratedDeriv n (laguerreGF α x) 0 / (n.factorial : ℂ) =
      (genLaguerre ℂ α n).eval x := fun n ↦ by
    simpa [assocLaguerre_zero_param] using eq_eval_assocLaguerre_of_ode α 0 x
      (fun k ↦ by exact_mod_cast Nat.succ_ne_zero k) zero_lt_one (by simp [laguerreGF]) hsum hode n
  exact (hsum t ht).congr_fun fun n ↦ by rw [hcn n, mul_comm]

private lemma summable_norm_genLaguerre_gf (α x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(genLaguerre ℂ α n).eval x * t ^ n‖) := by
  let r := (‖t‖ + 1) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg t]
  obtain ⟨C, _, hC⟩ := bound_of_hasSum_real hr_pos.le ((hasSum_genLaguerre_gf α x (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith)).congr_fun
      fun n ↦ mul_comm _ _).summable
  refine ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr_pos.le)
    ((div_lt_one hr_pos).mpr (by dsimp [r]; linarith))).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, show ‖(genLaguerre ℂ α n).eval x‖ * ‖t‖ ^ n =
    (‖(genLaguerre ℂ α n).eval x‖ * r ^ n) * (‖t‖ / r) ^ n by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

private lemma summable_norm_weightedLaguerre_gf (α γ x : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(γ / (n + γ)) * (genLaguerre ℂ α n).eval x * t ^ n‖) := by
  let N := ⌈‖γ‖⌉₊ + 1
  let C := max ‖γ‖ ((range N).sup' ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ ‖γ / (k + γ)‖)
  refine ((summable_norm_genLaguerre_gf α x ht).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [mul_assoc, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hn : n < N
  · exact (le_sup' (fun k : ℕ ↦ ‖γ / (k + γ)‖) (mem_range.mpr hn)).trans (le_max_right _ _)
  · have h := norm_sub_norm_le (n : ℂ) (-γ)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h
    have h1 : (⌈‖γ‖⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (not_lt.mp hn)
    rw [norm_div]; exact (div_le_self (norm_nonneg _) (by linarith [Nat.le_ceil ‖γ‖])).trans
      (le_max_left _ _)

private lemma analyticOnNhd_weightedLaguerreGF (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0) :
    AnalyticOnNhd ℂ (weightedLaguerreGF α γ x) {t : ℂ | ‖t‖ < 1 ∧ t.re < 1 / 2} := by
  have hφ := analyticOnNhd_humbertPhi1_comp γ (γ - α) hγ x
  intro t ⟨ht, hre⟩
  have hu : t / (t - 1) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (Complex.norm_div_sub_one_lt_one_iff (sub_ne_zero.mp (sub_one_ne_zero ht))).mpr hre
  rw [show weightedLaguerreGF α γ x = fun u : ℂ ↦ (1 - u) ^ (-γ) * Hypergeometric.humbertPhi1
      γ (γ - α) (γ + 1) (u / (u - 1)) (x * (u / (u - 1))) by
    ext u; simp [weightedLaguerreGF, mul_div_assoc']]
  exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
    (Complex.slitPlane_one_sub_of_norm_lt_one ht)).mul ((hφ _ hu).comp
      (f := fun u : ℂ ↦ u / (u - 1)) (analyticAt_id.div (analyticAt_id.sub analyticAt_const)
        (sub_one_ne_zero ht)))

private lemma hasDerivAt_weightedLaguerreGF (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) (hre : t.re < 1 / 2) :
    t * deriv (weightedLaguerreGF α γ x) t + γ * weightedLaguerreGF α γ x t =
      γ * laguerreGF α x t := by
  have h1t := one_sub_ne_zero ht; have ht1 := sub_one_ne_zero ht
  let G : ℂ → ℂ := fun z ↦ Hypergeometric.humbertPhi1 γ (γ - α) (γ + 1) z (x * z)
  have hu_lt : ‖t / (t - 1)‖ < 1 :=
    (Complex.norm_div_sub_one_lt_one_iff (sub_ne_zero.mp ht1)).mpr hre
  have hdG : HasDerivAt G (deriv G (t / (t - 1))) (t / (t - 1)) :=
    (analyticOnNhd_humbertPhi1_comp γ (γ - α) hγ x _
      (by simpa [Metric.mem_ball, dist_zero_right] using hu_lt)).differentiableAt.hasDerivAt
  have hdu : HasDerivAt (fun u : ℂ ↦ u / (u - 1)) (-1 / (t - 1) ^ 2) t :=
    ((hasDerivAt_id' t).div ((hasDerivAt_id' t).sub_const 1) ht1).congr_deriv (by ring)
  have hdpow : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-γ)) ((-γ) * (1 - t) ^ (-γ - 1) * (-1)) t :=
    ((hasDerivAt_id' t).const_sub (1 : ℂ)).cpow_const (Complex.slitPlane_one_sub_of_norm_lt_one ht)
  have hcomp := hdG.comp t hdu
  have hdW : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (-γ) * G (u / (u - 1)))
      ((-γ * (1 - t) ^ (-γ - 1) * -1) * G (t / (t - 1)) +
        (1 - t) ^ (-γ) * (deriv G (t / (t - 1)) * (-1 / (t - 1) ^ 2))) t := hdpow.mul hcomp
  have hfun : weightedLaguerreGF α γ x = fun u : ℂ ↦ (1 - u) ^ (-γ) * G (u / (u - 1)) := by
    ext u; simp [weightedLaguerreGF, G, mul_div_assoc']
  have heul := hasDerivAt_t_mul_humbertPhi1_succ γ (γ - α) x hγ hu_lt
  have hpow2 : (1 - t / (t - 1)) ^ (-(γ - α)) = (1 - t) ^ (γ - α) := by
    rw [show 1 - t / (t - 1) = (1 - t)⁻¹ by field_simp [ht1, h1t]; ring,
      one_sub_cpow_inv ht, neg_neg]
  rw [hfun, hdW.deriv, show t * (((-γ) * (1 - t) ^ (-γ - 1) * (-1)) * G (t / (t - 1)) +
      (1 - t) ^ (-γ) * (deriv G (t / (t - 1)) * (-1 / (t - 1) ^ 2))) +
      γ * ((1 - t) ^ (-γ) * G (t / (t - 1))) =
      (1 - t) ^ (-γ - 1) * ((t / (t - 1)) * deriv G (t / (t - 1)) + γ * G (t / (t - 1))) by
    rw [cpow_eq_mul_cpow_sub_one h1t (-γ), show (t - 1) ^ 2 = (1 - t) ^ 2 by ring]
    field_simp [h1t]; ring, heul, hpow2, ← mul_assoc, mul_left_comm ((1 - t) ^ (-γ - 1)) γ,
    show (1 - t) ^ (-γ - 1) * (1 - t) ^ (γ - α) = (1 - t) ^ (-α - 1) by
      rw [← Complex.cpow_add _ _ h1t]; ring_nf]
  simp only [laguerreGF, mul_div_assoc']; ring

private lemma hasSum_weightedLaguerre_of_eq {α γ x : ℂ} {U : Set ℂ} (hU : Convex ℝ U)
    (hU0 : (0 : ℂ) ∈ U) (hU1 : U ⊆ Metric.ball 0 1) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (h0 : ∀ u : ℂ, ‖u‖ < 1 / 2 →
      HasSum (fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ α n).eval x * u ^ n) (g u))
    {t : ℂ} (ht : t ∈ U) :
    HasSum (fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ α n).eval x * t ^ n) (g t) := by
  have hs : ∀ u : ℂ, ‖u‖ < 1 →
      Summable fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ α n).eval x * u ^ n :=
    fun u hu ↦ (summable_norm_weightedLaguerre_gf α γ x hu).of_norm
  have hev : (fun u ↦ ∑' n : ℕ, (γ / (n + γ)) * (genLaguerre ℂ α n).eval x * u ^ n) =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    exact (h0 u (by simpa [Metric.mem_ball, dist_zero_right] using hu)).tsum_eq
  rw [← ((analyticOnNhd_tsum_ball zero_lt_one fun u hu ↦ (hs u hu).hasSum).mono
    hU1).eqOn_of_preconnected_of_eventuallyEq hg hU.isPreconnected hU0 hev ht]
  exact (hs t (by simpa [Metric.mem_ball, dist_zero_right] using hU1 ht)).hasSum

/-- **Weighted Laguerre generating function (`\eqref{Cor_gener_ALP_1}`)**:
for `∀ k : ℕ, γ + k ≠ 0`, `‖t‖ < 1`, and `t.re < 1 / 2`,
`∑ (γ / (n + γ)) * L_n^{(α)}(x) * t^n = (1 - t)^(-γ) Φ₁(γ, γ - α; γ + 1; t/(t-1), x t/(t-1))`. -/
theorem hasSum_genLaguerre_weighted_gf (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) (hre : t.re < 1 / 2) :
    HasSum (fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ α n).eval x * t ^ n)
      ((1 - t) ^ (-γ) * Hypergeometric.humbertPhi1 γ (γ - α) (γ + 1)
        (t / (t - 1)) (x * t / (t - 1))) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ hγ (k + 1) (by push_cast; linear_combination h0)
  have hΨ_an : AnalyticOnNhd ℂ (weightedLaguerreGF α γ x)
      (Metric.ball 0 1 ∩ {u : ℂ | u.re < 1 / 2}) := fun u hu ↦
    analyticOnNhd_weightedLaguerreGF α γ x hγ1 u ⟨by simpa using hu.1, hu.2⟩
  let d : ℕ → ℂ := fun n ↦ iteratedDeriv n (weightedLaguerreGF α γ x) 0 / (n.factorial : ℂ)
  have hsum : ∀ z : ℂ, ‖z‖ < 1 / 2 →
      HasSum (fun n : ℕ ↦ d n * z ^ n) (weightedLaguerreGF α γ x z) := fun z hz ↦
    hasSum_taylor_ball (hΨ_an.mono fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu.trans (by norm_num),
        (Complex.re_le_norm u).trans_lt hu⟩) hz
  have hd_eq : ∀ n : ℕ, d n = (γ / (n + γ)) * (genLaguerre ℂ α n).eval x := fun n ↦ by
    have hD0 : ∀ w : ℂ, ‖w‖ < 1 / 2 →
        HasSum (fun m : ℕ ↦ ((m + γ) * d m - γ * (genLaguerre ℂ α m).eval x) * w ^ m) 0 :=
      fun w hw ↦ by
        have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
        have hlg : HasSum (fun n : ℕ ↦ (γ * (genLaguerre ℂ α n).eval x) * w ^ n)
            (γ * laguerreGF α x w) :=
          ((hasSum_genLaguerre_gf α x hw1).mul_left γ).congr_fun fun n ↦ by ring
        have h3 := ((Complex.hasSum_eulerThetaOp_ball (by norm_num : (0 : ℝ) < 1 / 2) hsum hw).add
          ((hsum w hw).mul_left γ)).sub hlg
        rw [hasDerivAt_weightedLaguerreGF α γ x hγ1 hw1 ((Complex.re_le_norm w).trans_lt hw),
          sub_self] at h3; exact h3.congr_fun fun m ↦ by ring
    have hDn := eq_zero_of_hasSum_pow_zero (by norm_num) hD0 n
    field_simp [show (n : ℂ) + γ ≠ 0 by rw [add_comm]; exact hγ n]; linear_combination hDn
  exact hasSum_weightedLaguerre_of_eq ((convex_ball (0 : ℂ) 1).inter
    (convex_halfSpace_re_lt (1 / 2))) ⟨by simp, by norm_num⟩ Set.inter_subset_left hΨ_an
    (fun u hu ↦ (hsum u hu).congr_fun fun n ↦ by rw [hd_eq n])
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using ht, hre⟩

private lemma hasSum_assocLaguerre_gf_of_forall (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) (hre : t.re < 1 / 2) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocLaguerre α γ n).eval x) (assocLaguerreGF α γ x t) ∧
      (∀ n : ℕ, (assocLaguerre α γ n).eval x = ∑ k ∈ range (n + 1), (γ / (k + γ)) *
        (genLaguerre ℂ α (n - k)).eval x * (genLaguerre ℂ (-α) k).eval (-x)) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ hγ (k + 1) (by push_cast; linear_combination h0)
  let c : ℕ → ℂ := fun m ↦ ∑ k ∈ range (m + 1), (γ / (k + γ)) *
    (genLaguerre ℂ α (m - k)).eval x * (genLaguerre ℂ (-α) k).eval (-x)
  let Λ : ℂ → ℂ := laguerreGF α x * weightedLaguerreGF (-α) γ (-x)
  have hΛ_eq : ∀ {w : ℂ}, ‖w‖ < 1 → Λ w = assocLaguerreGF α γ x w := fun {w} hw ↦ by
    have hpow : (1 - w) ^ (-α - 1) * (1 - w) ^ (-γ) = (1 - w) ^ (-γ - α - 1) := by
      rw [← Complex.cpow_add _ _ (one_sub_ne_zero hw)]; ring_nf
    dsimp only [Λ, Pi.mul_apply, laguerreGF, weightedLaguerreGF, assocLaguerreGF]
    rw [sub_neg_eq_add, show (-x) * w / (w - 1) = -x * w / (w - 1) by ring, ← hpow]; ring
  have hΛ_sum : ∀ w : ℂ, ‖w‖ < 1 → w.re < 1 / 2 → HasSum (fun m : ℕ ↦ c m * w ^ m) (Λ w) :=
    fun w hw hre' ↦ by
      have hp := hasSum_sum_range_mul_of_summable_norm
        (summable_norm_weightedLaguerre_gf (-α) γ (-x) hw) (summable_norm_genLaguerre_gf α x hw)
      have hL := (hasSum_genLaguerre_gf α x hw).congr_fun fun n ↦ mul_comm _ _
      have hW : HasSum (fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ (-α) n).eval (-x) * w ^ n)
          (weightedLaguerreGF (-α) γ (-x) w) := by
        simpa [weightedLaguerreGF] using hasSum_genLaguerre_weighted_gf (-α) γ (-x) hγ hw hre'
      rw [hW.tsum_eq, hL.tsum_eq, mul_comm (weightedLaguerreGF (-α) γ (-x) w)] at hp
      refine hp.congr_fun fun m ↦ ?_; dsimp only [c]; rw [sum_mul]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [show w ^ m = w ^ k * w ^ (m - k) by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))]]; ring
  have hode : ∀ w : ℂ, ‖w‖ < 1 / 2 → w * (1 - w) ^ 2 * deriv Λ w +
      (γ - (2 * γ + α + 1 - x) * w + (γ + α + 1) * w ^ 2) * Λ w = γ := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := hw.trans (by norm_num); have h1w := one_sub_ne_zero hw1
    have hwre : w.re < 1 / 2 := (Complex.re_le_norm w).trans_lt hw
    have hdΨ := (analyticOnNhd_weightedLaguerreGF (-α) γ (-x) hγ1 w
      ⟨hw1, hwre⟩).differentiableAt.hasDerivAt
    have hgg : (1 - w) ^ 2 * (laguerreGF α x w * laguerreGF (-α) (-x) w) = 1 := by
      dsimp only [laguerreGF]
      rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ h1w, ← Complex.exp_add,
        show (-α - 1) + (-(-α) - 1) = (-2 : ℂ) by ring,
        show x * w / (w - 1) + -x * w / (w - 1) = 0 by ring, Complex.exp_zero, mul_one,
        ← Complex.cpow_natCast (1 - w) 2, ← Complex.cpow_add _ _ h1w]; simp
    have hΨ : w * deriv (weightedLaguerreGF (-α) γ (-x)) w =
        γ * laguerreGF (-α) (-x) w - γ * weightedLaguerreGF (-α) γ (-x) w := by
      linear_combination hasDerivAt_weightedLaguerreGF (-α) γ (-x) hγ1 hw1 hwre
    have hs : (1 - w) ^ 2 * ((α + 1) / (1 - w) - x / (1 - w) ^ 2) = (1 - w) * (α + 1) - x := by
      field_simp [h1w]
    rw [((hasDerivAt_laguerreGF α x hw1).mul hdΨ).deriv]; dsimp only [Λ, Pi.mul_apply]
    linear_combination w * laguerreGF α x w * weightedLaguerreGF (-α) γ (-x) w * hs +
      (1 - w) ^ 2 * laguerreGF α x w * hΨ + γ * hgg
  have hcn := eq_eval_assocLaguerre_of_ode α γ x (fun k h0 ↦ hγ1 k (by linear_combination h0))
    (by norm_num : (0 : ℝ) < 1 / 2) (by simp [c, div_self (by simpa using hγ 0)])
    (fun w hw ↦ hΛ_sum w (hw.trans (by norm_num)) ((Complex.re_le_norm w).trans_lt hw)) hode
  exact ⟨hΛ_eq ht ▸ (hΛ_sum t ht hre).congr_fun fun n ↦ by rw [hcn n, mul_comm],
    fun n ↦ (hcn n).symm⟩

/-- **Generating function of associated Laguerre polynomials (`Proposition 3.2`)**
(`\eqref{gen_ALP_1}`): for `∀ k : ℕ, γ + 1 + k ≠ 0`, `‖t‖ < 1`, and `t.re < 1 / 2`,
`∑ t^n L_n^{(α)}(x; γ) =
  (1 - t)^(-γ - α - 1) exp(x t / (t - 1)) Φ₁(γ, γ + α; γ + 1; t/(t-1), -x t/(t-1))`. -/
theorem hasSum_assocLaguerre_gf (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) (hre : t.re < 1 / 2) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocLaguerre α γ n).eval x)
      ((1 - t) ^ (-γ - α - 1) * Complex.exp (x * t / (t - 1)) *
        Hypergeometric.humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1))) := by
  by_cases h0 : γ = 0
  · subst h0
    simpa [humbertPhi1_zero_param, assocLaguerre_zero_param] using hasSum_genLaguerre_gf α x ht
  · refine (hasSum_assocLaguerre_gf_of_forall α γ x (fun k ↦ by
      rcases k with _ | k
      · simpa using h0
      · exact fun h0' ↦ hγ k (by push_cast at h0' ⊢; linear_combination h0')) ht hre).1

/-- Disk version (`‖t‖ < 1 / 2`) of `hasSum_assocLaguerre_gf` (`Proposition 3.2`). -/
theorem hasSum_assocLaguerre_gf_ball (α γ x : ℂ) (hγ : ∀ k : ℕ, γ + 1 + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocLaguerre α γ n).eval x)
      ((1 - t) ^ (-γ - α - 1) * Complex.exp (x * t / (t - 1)) *
        Hypergeometric.humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1))) :=
  hasSum_assocLaguerre_gf α γ x hγ (ht.trans (by norm_num)) ((Complex.re_le_norm t).trans_lt ht)

/-- **Connection formula (`(3.20)`)**: for `∀ k ≤ n, γ + k ≠ 0`,
`L_n^{(α)}(x; γ) = ∑_{k=0}^n (γ / (k + γ)) L_{n-k}^{(α)}(x) L_k^{(-α)}(-x)`. -/
theorem eval_assocLaguerre_eq_sum_genLaguerre (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k ≤ n, γ + (k : ℂ) ≠ 0) :
    (assocLaguerre α γ n).eval x =
      ∑ k ∈ range (n + 1), (γ / (k + γ)) *
        (genLaguerre ℂ α (n - k)).eval x * (genLaguerre ℂ (-α) k).eval (-x) := by
  refine eq_of_nhdsWithin_zero_eq (continuousAt_eval_assocLaguerre α x fun k hk h0 ↦
      hγ (k + 1) hk (by push_cast; linear_combination h0))
    (tendsto_finsetSum _ fun k hk ↦ ((continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by rw [add_comm]; exact hγ k (Nat.lt_succ_iff.mp (mem_range.mp hk)))).mul
        continuousAt_const).mul continuousAt_const) ?_
  filter_upwards [eventually_nhdsWithin_all_add_ne_zero γ] with ε hε
  exact (hasSum_assocLaguerre_gf_of_forall α (γ + ε) x hε (t := 0) (by simp) (by norm_num)).2 n

/-- **Particular case `α = γ` (`\eqref{par_case}`)**: for `∀ k : ℕ, γ + k ≠ 0` and `‖t‖ < 1`,
`∑ (γ / (n + γ)) * L_n^{(γ)}(x) * t^n = (1 - t)^(-γ) * ₁F₁(γ; γ + 1; x t / (t - 1))`. -/
theorem hasSum_genLaguerre_weighted_gf_self (γ x : ℂ) (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (γ / (n + γ)) * (genLaguerre ℂ γ n).eval x * t ^ n)
      ((1 - t) ^ (-γ) * Complex.kummerM γ (γ + 1) (x * t / (t - 1))) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + k ≠ 0 := fun k h0 ↦ hγ (k + 1) (by push_cast; linear_combination h0)
  let R : ℂ → ℂ := fun u ↦ (1 - u) ^ (-γ) * Complex.kummerM γ (γ + 1) (x * u / (u - 1))
  have hR_an : AnalyticOnNhd ℂ R (Metric.ball 0 1) := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact (((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id).cpow
      (analyticAt_const (v := -γ)) (Complex.slitPlane_one_sub_of_norm_lt_one hu)).mul
      ((Complex.analyticOnNhd_kummerM γ hγ1 _ (Set.mem_univ _)).comp
        (((analyticAt_const (v := x)).mul analyticAt_id).div
          (analyticAt_id.sub (analyticAt_const (v := (1 : ℂ)))) (sub_one_ne_zero hu)))
  refine hasSum_weightedLaguerre_of_eq (convex_ball (0 : ℂ) 1) (by simp) Set.Subset.rfl hR_an
    (fun u hu ↦ ?_) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have hu1 : ‖u‖ < 1 := hu.trans (by norm_num)
  have hre : u.re < 1 / 2 := (Complex.re_le_norm u).trans_lt hu
  have hu' : ‖u / (u - 1)‖ < 1 :=
    (Complex.norm_div_sub_one_lt_one_iff (sub_ne_zero.mp (sub_one_ne_zero hu1))).mpr hre
  have hphi : Hypergeometric.humbertPhi1 γ (γ - γ) (γ + 1) (u / (u - 1)) (x * u / (u - 1)) =
      Complex.kummerM γ (γ + 1) (x * u / (u - 1)) := by
    rw [sub_self, Hypergeometric.humbertPhi1_eq_tsum_kummerM γ 0 hγ1 hu', tsum_eq_single 0]
    · simp
    · intro m hm; rw [ascPochhammer_ne_zero_eval_zero ℂ hm]; simp
  dsimp only [R]; rw [← hphi]; exact hasSum_genLaguerre_weighted_gf γ γ x hγ hu1 hre

/-- **Remark 3.2 exponential limit**: `lim_{|μ| → ∞} (1 - z / μ)^(-μ) = exp z`. -/
theorem tendsto_one_sub_div_cpow_eq_exp (z : ℂ) :
    Tendsto (fun μ : ℂ ↦ (1 - z / μ) ^ (-μ)) (Filter.comap norm Filter.atTop)
      (nhds (Complex.exp z)) := by
  have hlarge : ∀ᶠ μ : ℂ in Filter.comap norm Filter.atTop, 2 * ‖z‖ + 1 ≤ ‖μ‖ :=
    Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (2 * ‖z‖ + 1))
  have hlog_err : ∀ᶠ μ : ℂ in Filter.comap norm Filter.atTop,
      ‖Complex.log (1 - z / μ) * (-μ) - z‖ ≤ ‖z‖ ^ 2 / ‖μ‖ := by
    filter_upwards [hlarge] with μ hμ
    have hμ_pos : 0 < ‖μ‖ := by linarith [norm_nonneg z]
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
    have hw_lt : ‖-z / μ‖ ≤ 1 / 2 := by rw [norm_div, norm_neg, div_le_iff₀ hμ_pos]; linarith
    have hbd := Complex.norm_log_one_add_sub_self_le (hw_lt.trans_lt (by norm_num))
    rw [show 1 + (-z / μ) = 1 - z / μ by ring] at hbd
    have hinv : (1 - ‖-z / μ‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    rw [show Complex.log (1 - z / μ) * (-μ) - z =
        (Complex.log (1 - z / μ) - (-z / μ)) * (-μ) by field_simp [hμ0]; ring, norm_mul, norm_neg]
    calc ‖Complex.log (1 - z / μ) - (-z / μ)‖ * ‖μ‖
        ≤ (‖-z / μ‖ ^ 2 * 2 / 2) * ‖μ‖ :=
          mul_le_mul_of_nonneg_right (hbd.trans (by gcongr)) (norm_nonneg _)
      _ = ‖z‖ ^ 2 / ‖μ‖ := by rw [norm_div, norm_neg, div_pow]; field_simp [hμ_pos.ne']
  have hexp_arg := tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hlog_err <| by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Filter.tendsto_comap :
        Tendsto (norm : ℂ → ℝ) (Filter.comap norm Filter.atTop) Filter.atTop)).const_mul (‖z‖ ^ 2)
  have hcpow : (fun μ : ℂ ↦ (1 - z / μ) ^ (-μ)) =ᶠ[Filter.comap norm Filter.atTop]
      fun μ : ℂ ↦ Complex.exp (Complex.log (1 - z / μ) * (-μ)) := by
    filter_upwards [hlarge] with μ hμ
    rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero (by
      rw [norm_div, div_lt_one (by linarith [norm_nonneg z])]; linarith [norm_nonneg z]))]
  exact ((Complex.continuous_exp.tendsto z).comp hexp_arg).congr' hcpow.symm

/-- **Remark 3.2 Appell-to-Humbert limit**:
for `∀ k : ℕ, c + k ≠ 0` and `‖x‖ < 1`,
`lim_{|μ| → ∞} F₁(a; b, μ; c; x, y / μ) = Φ₁(a; b; c; x, y)`. -/
theorem tendsto_appellF1_eq_humbertPhi1 (a b c x y : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0)
    (hx : ‖x‖ < 1) :
    Tendsto (fun μ : ℂ ↦ Hypergeometric.appellF1 a b μ c x (y / μ))
      (Filter.comap norm Filter.atTop) (nhds (Hypergeometric.humbertPhi1 a b c x y)) :=
  Hypergeometric.tendsto_appellF1_comp_div_eq_humbertPhi1 a b hc hx y

/-- **Erratum (`\eqref{Cor_gener_ALP_1}`, `main.tex:523`)**: the paper's claim that
`\eqref{Cor_gener_ALP_1}` holds for `γ arbitrary` fails at `γ = -1` (`α = 0, x = 0, t = 1 / 4`):
even though `‖t‖ < 1` and `t.re < 1 / 2`, the `n = 1` denominator `1 + γ = 0` vanishes while the
numerator `(-1) * L_1^{(0)}(0) * (1 / 4)^1 = -1 / 4 ≠ 0`, and the first `Φ₁` denominator
Pochhammer factor `(γ + 1)_1 = 0` vanishes. -/
theorem erratum_Cor_gener_ALP_1_pole_at_neg_one :
    ‖(1 / 4 : ℂ)‖ < 1 ∧ (1 / 4 : ℂ).re < 1 / 2 ∧
      (1 : ℂ) + (-1 : ℂ) = 0 ∧
      (-1 : ℂ) * (genLaguerre ℂ 0 1).eval 0 * (1 / 4 : ℂ) ^ 1 ≠ 0 ∧
      (ascPochhammer ℂ 1).eval ((-1 : ℂ) + 1) = 0 := by
  refine ⟨by norm_num, by norm_num, by ring, ?_, ?_⟩
  · rw [Polynomial.genLaguerre_one]
    simp
  · simp

/-- **Erratum (`\eqref{Cor_gener_ALP_1}`, `main.tex:523`)**: even inside `‖t‖ < 1`, if
`t.re ≥ 1 / 2` (here `t = 3 / 4`, `α = 0`, `γ = 1`, `x = 0`), the series defining
`Φ₁(γ, γ - α; γ + 1; t / (t - 1), x t / (t - 1))` diverges (`¬ Summable`). -/
theorem erratum_Cor_gener_ALP_1_not_summable_of_re_ge_half :
    let α : ℂ := 0; let γ : ℂ := 1; let x : ℂ := 0; let t : ℂ := 3 / 4
    ‖t‖ < 1 ∧ (∀ n : ℕ, (n : ℂ) + γ ≠ 0) ∧
      ¬ Summable (fun mn : ℕ × ℕ ↦ Hypergeometric.humbertPhi1Coeff γ (γ - α) (γ + 1) mn.1 mn.2 *
          (t / (t - 1)) ^ mn.1 * (x * t / (t - 1)) ^ mn.2) := by
  dsimp only; refine ⟨by norm_num, fun n ↦ by exact_mod_cast Nat.succ_ne_zero n, fun hs ↦ ?_⟩
  have ht0 := (hs.comp_injective
    (fun _ _ h ↦ (Prod.mk.inj h).1 : Function.Injective fun m : ℕ ↦ (m, 0))).tendsto_atTop_zero.norm
  simp only [Function.comp_apply, norm_zero] at ht0
  have hge : ∀ m : ℕ, (1 : ℝ) ≤ ‖Hypergeometric.humbertPhi1Coeff 1 (1 - 0) (1 + 1) m 0 *
      ((3 / 4 : ℂ) / (3 / 4 - 1)) ^ m * (0 * (3 / 4 : ℂ) / (3 / 4 - 1)) ^ 0‖ := fun m ↦ by
    have hm1 : (ascPochhammer ℂ m).eval (2 : ℂ) = ((m + 1).factorial : ℂ) := by
      have h2 := Hypergeometric.ascPochhammer_eval_succ_left (R := ℂ) m 1
      rw [one_add_one_eq_two, ascPochhammer_eval_one, one_mul] at h2; exact h2.symm
    have hcoef : Hypergeometric.humbertPhi1Coeff 1 (1 - 0) (1 + 1) m 0 = ((m + 1 : ℕ) : ℂ)⁻¹ := by
      simp only [Hypergeometric.humbertPhi1Coeff_def, sub_zero, one_add_one_eq_two, add_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, ascPochhammer_eval_one, hm1, Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr m.succ_ne_zero]
    rw [hcoef, show (3 / 4 : ℂ) / (3 / 4 - 1) = -3 by norm_num, pow_zero, mul_one, norm_mul,
      norm_inv, Complex.norm_natCast, norm_pow, norm_neg, show ‖(3 : ℂ)‖ = 3 by norm_num,
      inv_mul_eq_div, one_le_div (by exact_mod_cast m.succ_pos)]
    exact_mod_cast (Nat.rec (by norm_num) (fun k ih ↦ by
      rw [pow_succ]; linarith [Nat.one_le_pow k 3 (by decide)]) m : m + 1 ≤ 3 ^ m)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 hge]

end GeneratingFunctions

/-! ### Section 3: Closed-Form Expressions (`\eqref{ALP_exp}` and `Remark 3.1 (3.17)`) -/

section ClosedForms

private def tripleTerm3F2 (α γ x t : ℂ) (m k j : ℕ) : ℂ :=
  ((ascPochhammer ℂ m).eval (γ + α + 1 + k + j) / (m.factorial : ℂ) * t ^ m) *
    (((-x * t) ^ k * (-t) ^ j * (ascPochhammer ℂ j).eval (γ + α) * (ascPochhammer ℂ j).eval γ) /
      ((j.factorial : ℂ) * (ascPochhammer ℂ (k + j)).eval (γ + 1)))

private lemma norm_inv_ascPochhammer_shift_le {γ : ℂ} {d₀ : ℝ} (hd₀_pos : 0 < d₀)
    (hd₀_bd : ∀ m : ℕ, d₀ ≤ ‖(γ + 1) + m‖) (k j : ℕ) :
    ‖((ascPochhammer ℂ k).eval (γ + 1 + j))⁻¹‖ ≤ (d₀⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, mul_inv, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    rw [norm_inv]; exact inv_anti₀ hd₀_pos (by simpa [Nat.cast_add, add_assoc] using hd₀_bd (j + s))

private lemma summable_norm_tripleTerm3F2 (α γ x t : ℂ) (hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0)
    {d₀ : ℝ} (hd₀_pos : 0 < d₀) (hd₀_bd : ∀ m : ℕ, d₀ ≤ ‖(γ + 1) + m‖)
    (ht1 : ‖t‖ < 1 / 8) (htx : 4 * (‖x‖ + 1) * ‖t‖ < d₀) :
    Summable (fun p : ℕ × ℕ × ℕ ↦ ‖tripleTerm3F2 α γ x t p.1 p.2.1 p.2.2‖) := by
  let Cγ := max 1 (‖γ‖ / d₀)
  have h2x : 2 * ‖x‖ * ‖t‖ / d₀ < 1 := by
    rw [div_lt_one hd₀_pos]; nlinarith [norm_nonneg x, norm_nonneg t]
  have hg : Summable fun p : ℕ × ℕ × ℕ ↦ (2 ^ ⌈‖γ + α + 1‖⌉₊ * 2 ^ ⌈‖γ + α‖⌉₊ * Cγ) *
      ((2 * ‖t‖) ^ p.1 * ((2 * ‖x‖ * ‖t‖ / d₀) ^ p.2.1 * (4 * ‖t‖) ^ p.2.2)) :=
    ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) h2x).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) (by linarith))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, k, j⟩ ↦ ?_
  have hb1 : ‖(ascPochhammer ℂ m).eval (γ + α + 1 + k + j)‖ / (m.factorial : ℝ) ≤
      2 ^ ⌈‖γ + α + 1‖⌉₊ * 2 ^ k * 2 ^ j * 2 ^ m := by
    have hce : ⌈‖γ + α + 1 + (k : ℂ) + j‖⌉₊ ≤ ⌈‖γ + α + 1‖⌉₊ + k + j := Nat.ceil_le.mpr <| by
      have := (norm_add_le (γ + α + 1 + k) j).trans (add_le_add (norm_add_le (γ + α + 1) k) le_rfl)
      simp only [Complex.norm_natCast] at this; push_cast; linarith [Nat.le_ceil ‖γ + α + 1‖]
    refine (norm_ascPochhammer_div_factorial_le _ m).trans ((pow_le_pow_right₀ (by norm_num)
      (by omega : ⌈‖γ + α + 1 + (k : ℂ) + j‖⌉₊ + m ≤ ⌈‖γ + α + 1‖⌉₊ + k + j + m)).trans_eq ?_)
    rw [pow_add, pow_add, pow_add]
  have hb_ratio : ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1)‖ ≤ Cγ := by
    rcases j with _ | j; · simp [Cγ]
    · rw [Hypergeometric.ascPochhammer_eval_succ_left, ascPochhammer_succ_eval, mul_comm γ,
        mul_div_mul_left _ _ (poch_ne_zero_forall (γ + 1) hγ1 j), norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg γ) hd₀_pos (hd₀_bd j)).trans (le_max_right _ _)
  have hF_eq : ‖tripleTerm3F2 α γ x t m k j‖ =
      (‖(ascPochhammer ℂ m).eval (γ + α + 1 + k + j)‖ / (m.factorial : ℝ)) * ‖t‖ ^ m *
      (‖(ascPochhammer ℂ j).eval (γ + α)‖ / (j.factorial : ℝ)) *
      ‖(ascPochhammer ℂ j).eval γ / (ascPochhammer ℂ j).eval (γ + 1)‖ *
      ‖((ascPochhammer ℂ k).eval (γ + 1 + j))⁻¹‖ * ‖x‖ ^ k * ‖t‖ ^ k * ‖t‖ ^ j := by
    dsimp only [tripleTerm3F2]
    rw [show (ascPochhammer ℂ (k + j)).eval (γ + 1) = (ascPochhammer ℂ j).eval (γ + 1) *
      (ascPochhammer ℂ k).eval (γ + 1 + j) by
        rw [add_comm k j, Hypergeometric.ascPochhammer_eval_add]]
    simp only [norm_mul, norm_div, norm_inv, norm_pow, norm_neg, Complex.norm_natCast]; ring
  have hb2 : ‖(ascPochhammer ℂ j).eval (γ + α)‖ / (j.factorial : ℝ) ≤ 2 ^ ⌈‖γ + α‖⌉₊ * 2 ^ j :=
    (norm_ascPochhammer_div_factorial_le _ j).trans_eq (by rw [pow_add])
  have hb_inv := norm_inv_ascPochhammer_shift_le hd₀_pos hd₀_bd k j; rw [hF_eq]
  calc _ ≤ (2 ^ ⌈‖γ + α + 1‖⌉₊ * 2 ^ k * 2 ^ j * 2 ^ m) * ‖t‖ ^ m * (2 ^ ⌈‖γ + α‖⌉₊ * 2 ^ j) *
          Cγ * (d₀⁻¹) ^ k * ‖x‖ ^ k * ‖t‖ ^ k * ‖t‖ ^ j := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
        show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, inv_pow]; ring

private lemma hasSum_tripleTerm3F2 (α γ x t : ℂ) (hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0)
    (ht : ‖t‖ < 1 / 8)
    (hs : Summable (fun p : ℕ × ℕ × ℕ ↦ tripleTerm3F2 α γ x t p.1 p.2.1 p.2.2)) :
    HasSum (fun p : ℕ × ℕ × ℕ ↦ tripleTerm3F2 α γ x t p.1 p.2.1 p.2.2)
      (assocLaguerreGF α γ x t) := by
  have ht1 : ‖t‖ < 1 := ht.trans (by norm_num)
  have h1t := one_sub_ne_zero ht1; have ht_sub := sub_one_ne_zero ht1
  let eAssoc : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
    ⟨fun ⟨kj, m⟩ ↦ (m, kj), fun ⟨m, kj⟩ ↦ (kj, m), fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  have hF' := eAssoc.summable_iff.mpr hs
  let G : ℕ → ℕ → ℂ := fun k j ↦
    ((-x * t) * (1 - t)⁻¹) ^ k * ((-t) * (1 - t)⁻¹) ^ j * (ascPochhammer ℂ j).eval (γ + α) *
      (ascPochhammer ℂ j).eval γ / ((j.factorial : ℂ) * (ascPochhammer ℂ (k + j)).eval (γ + 1))
  have hinner_m : ∀ kj : ℕ × ℕ, (∑' m : ℕ, tripleTerm3F2 α γ x t m kj.1 kj.2) =
      (1 - t) ^ (-γ - α - 1) * G kj.1 kj.2 := fun ⟨k, j⟩ ↦ by
    have hpow : (1 - t) ^ (-(γ + α + 1 + k + j)) =
        (1 - t) ^ (-γ - α - 1) * (1 - t)⁻¹ ^ k * (1 - t)⁻¹ ^ j := by
      rw [← Complex.cpow_natCast (1 - t)⁻¹ k, ← Complex.cpow_natCast (1 - t)⁻¹ j,
        one_sub_cpow_inv ht1, one_sub_cpow_inv ht1, ← Complex.cpow_add _ _ h1t,
        ← Complex.cpow_add _ _ h1t]; ring_nf
    dsimp only [tripleTerm3F2, G]
    rw [tsum_mul_right, (Complex.hasSum_one_sub_cpow_neg (γ + α + 1 + k + j) ht1).tsum_eq,
      hpow, mul_pow, mul_pow]; ring
  have hdouble : Summable (fun kj : ℕ × ℕ ↦ G kj.1 kj.2) := by
    have hne : (1 - t) ^ (-γ - α - 1) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h1t]; exact Complex.exp_ne_zero _
    exact ((hF'.prod.congr hinner_m).mul_left ((1 - t) ^ (-γ - α - 1))⁻¹).congr
      fun kj ↦ by simp [inv_mul_cancel_left₀ hne]
  have hs_jk := (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hdouble
  have hinner_j : ∀ j : ℕ, (∑' k : ℕ, G k j) = Complex.exp (x * t / (t - 1)) *
      (((ascPochhammer ℂ j).eval γ * (ascPochhammer ℂ j).eval (γ + α) /
        ((ascPochhammer ℂ j).eval (γ + 1) * (j.factorial : ℂ))) *
        Complex.kummerM (γ + j) (γ + 1 + j) (-x * t / (t - 1)) * (t / (t - 1)) ^ j) := fun j ↦ by
    have hγj : ∀ k : ℕ, (γ + 1 + j) + k ≠ 0 :=
      fun k ↦ by simpa [add_assoc, Nat.cast_add] using hγ1 (j + k)
    have hkt := Complex.kummerM_kummer_transform 1 hγj (x * t / (t - 1))
    rw [show (γ + 1 + (j : ℂ)) - 1 = γ + j by ring,
      show -(x * t / (t - 1)) = -x * t / (t - 1) by ring] at hkt
    have hterm : ∀ k : ℕ, G k j = (((ascPochhammer ℂ j).eval γ * (ascPochhammer ℂ j).eval (γ + α) /
        ((ascPochhammer ℂ j).eval (γ + 1) * (j.factorial : ℂ))) * (t / (t - 1)) ^ j) *
        ((ascPochhammer ℂ k).eval 1 / ((ascPochhammer ℂ k).eval (γ + 1 + j) * (k.factorial : ℂ)) *
          (x * t / (t - 1)) ^ k) := fun k ↦ by
      dsimp only [G]
      rw [show (-x * t) * (1 - t)⁻¹ = x * t / (t - 1) by field_simp [h1t, ht_sub]; ring,
        show (-t) * (1 - t)⁻¹ = t / (t - 1) by field_simp [h1t, ht_sub]; ring,
        ascPochhammer_eval_one, add_comm k j, Hypergeometric.ascPochhammer_eval_add]
      field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
        Nat.cast_ne_zero.mpr k.factorial_ne_zero, poch_ne_zero_forall (γ + 1) hγ1 j,
        poch_ne_zero_forall (γ + 1 + j) hγj k]
    simp_rw [hterm, tsum_mul_left, (Complex.hasSum_kummerM 1 hγj (x * t / (t - 1))).tsum_eq, hkt]
    ring
  have hu_norm : ‖t / (t - 1)‖ < 1 := (Complex.norm_div_sub_one_lt_one_iff
    (sub_ne_zero.mp ht_sub)).mpr ((Complex.re_le_norm t).trans_lt (ht.trans (by norm_num)))
  refine hs.hasSum_iff.mpr ?_
  calc ∑' p : ℕ × ℕ × ℕ, tripleTerm3F2 α γ x t p.1 p.2.1 p.2.2
      = ∑' p : (ℕ × ℕ) × ℕ, tripleTerm3F2 α γ x t p.2 p.1.1 p.1.2 := (eAssoc.tsum_eq _).symm
    _ = ∑' kj : ℕ × ℕ, ∑' m : ℕ, tripleTerm3F2 α γ x t m kj.1 kj.2 := hF'.tsum_prod' hF'.prod_factor
    _ = (1 - t) ^ (-γ - α - 1) * ∑' kj : ℕ × ℕ, G kj.1 kj.2 := by
        rw [tsum_congr hinner_m, tsum_mul_left]
    _ = (1 - t) ^ (-γ - α - 1) * ∑' j : ℕ, ∑' k : ℕ, G k j := by
        rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun kj : ℕ × ℕ ↦ G kj.1 kj.2)]
        exact congrArg ((1 - t) ^ (-γ - α - 1) * ·) (hs_jk.tsum_prod' hs_jk.prod_factor)
    _ = assocLaguerreGF α γ x t := by
        rw [tsum_congr hinner_j, tsum_mul_left,
          ← Hypergeometric.humbertPhi1_eq_tsum_kummerM γ (γ + α) hγ1 hu_norm (-x * t / (t - 1)),
          ← mul_assoc]; rfl

private lemma fib_tripleTerm3F2 (α γ x t : ℂ) (hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0)
    (hγα1 : ∀ k : ℕ, (γ + α + 1) + k ≠ 0) (m : ℕ) :
    (∑ k : Fin (m + 1), ∑ j : Fin (m - k.1 + 1), tripleTerm3F2 α γ x t (m - k.1 - j.1) k.1 j.1) =
      ((ascPochhammer ℂ m).eval (γ + α + 1) / (m.factorial : ℂ)) *
        (∑ k ∈ range (m + 1), ((ascPochhammer ℂ k).eval (-(m : ℂ)) * x ^ k /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + α + 1))) *
          Hypergeometric.terminatingGeneralized (m - k)
            ![(k : ℂ) - m, γ + α, γ] ![γ + α + k + 1, γ + k + 1] 1) * t ^ m := by
  symm; rw [mul_sum, sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦
    ∑ j : Fin (m - k + 1), tripleTerm3F2 α γ x t (m - k - j.1) k j.1) (m + 1)]
  refine sum_congr rfl fun k hk ↦ ?_; have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ tripleTerm3F2 α γ x t (m - k - j) k j) (m - k + 1),
    Hypergeometric.terminatingGeneralized_def, mul_comm _ (t ^ m), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_; have hjm : j ≤ m - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hγj := poch_ne_zero_forall (γ + k + 1)
    (fun i h0 ↦ hγ1 (k + i) (by push_cast; linear_combination h0)) j
  have hγαj := poch_ne_zero_forall (γ + α + k + 1)
    (fun i h0 ↦ hγα1 (k + i) (by push_cast; linear_combination h0)) j
  have hneg_j : (ascPochhammer ℂ j).eval ((k : ℂ) - m) =
      (-1 : ℂ) ^ j * (((m - k).factorial : ℂ) / ((m - k - j).factorial : ℂ)) := by
    rw [show (k : ℂ) - m = -((m - k : ℕ) : ℂ) by rw [Nat.cast_sub hkm]; ring]
    exact ascPochhammer_neg_natCast_eq hjm
  have hpoch_γα : (ascPochhammer ℂ m).eval (γ + α + 1) = (ascPochhammer ℂ k).eval (γ + α + 1) *
      (ascPochhammer ℂ j).eval (γ + α + k + 1) *
      (ascPochhammer ℂ (m - k - j)).eval (γ + α + 1 + k + j) := by
    conv_lhs => rw [show m = (k + j) + (m - k - j) by omega, Hypergeometric.ascPochhammer_eval_add
      (k + j) (m - k - j), Hypergeometric.ascPochhammer_eval_add k j]
    congr 1; · congr 1; congr 1; ring
    · congr 1; push_cast; ring
  have hpoch_γ : (ascPochhammer ℂ (k + j)).eval (γ + 1) =
      (ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ j).eval (γ + k + 1) := by
    rw [Hypergeometric.ascPochhammer_eval_add, show γ + 1 + (k : ℂ) = γ + k + 1 by ring]
  dsimp only [tripleTerm3F2]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [ascPochhammer_neg_natCast_eq hkm, hneg_j, hpoch_γα, hpoch_γ,
    show t ^ m = t ^ (m - k - j) * t ^ k * t ^ j by
      rw [← pow_add, ← pow_add, show m - k - j + k + j = m by omega],
    show (-x * t) ^ k = (-1 : ℂ) ^ k * x ^ k * t ^ k by ring,
    show (-t) ^ j = (-1 : ℂ) ^ j * t ^ j by ring]
  field_simp [poch_ne_zero_forall (γ + 1) hγ1 k, poch_ne_zero_forall (γ + α + 1) hγα1 k, hγj, hγαj,
    Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr j.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero,
    Nat.cast_ne_zero.mpr (m - k - j).factorial_ne_zero]

private lemma eval_assocLaguerre_eq_terminating3F2_of_forall (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k : ℕ, γ + (k : ℂ) + 1 ≠ 0) (hγα : ∀ k : ℕ, γ + α + (k : ℂ) + 1 ≠ 0) :
    (assocLaguerre α γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + α + 1) / (n.factorial : ℂ)) * ∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
          ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + α + 1))) *
        Hypergeometric.terminatingGeneralized (n - k)
          ![(k : ℂ) - n, γ + α, γ] ![γ + α + k + 1, γ + k + 1] 1 := by
  have hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0 := fun k h0 ↦ hγ k (by linear_combination h0)
  have hγα1 : ∀ k : ℕ, (γ + α + 1) + k ≠ 0 := fun k h0 ↦ hγα k (by linear_combination h0)
  obtain ⟨d₀, hd₀_pos, _, hd₀_bd⟩ := lower_bound_add_nat_norm (γ + 1) hγ1
  let e : (Σ m : ℕ, Σ k : Fin (m + 1), Fin (m - k.1 + 1)) ≃ ℕ × ℕ × ℕ :=
    ⟨fun ⟨m, k, j⟩ ↦ (m - k.1 - j.1, k.1, j.1), fun ⟨m, k, j⟩ ↦ ⟨m + k + j,
      ⟨k, Nat.lt_succ_of_le (by omega)⟩,
      ⟨j, Nat.lt_succ_of_le (by change j ≤ m + k + j - k; omega)⟩⟩,
     fun ⟨m, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ by
       have hk' : k ≤ m := Nat.lt_succ_iff.mp hk; have hj' : j ≤ m - k := Nat.lt_succ_iff.mp hj
       have hm : m - k - j + k + j = m := by omega
       have hidx : ∀ {A B : ℕ} (h : A = B) (u : Σ i : Fin (A + 1), Fin (A - i.1 + 1))
           (v : Σ i : Fin (B + 1), Fin (B - i.1 + 1)), u.1.1 = v.1.1 → u.2.1 = v.2.1 → HEq u v := by
         rintro A _ rfl ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h1 h2; cases h1; cases h2; rfl
       exact Sigma.ext hm (hidx hm _ _ rfl rfl),
     fun ⟨m, k, j⟩ ↦ Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)⟩
  let T : ℕ → ℂ := fun m ↦ ((ascPochhammer ℂ m).eval (γ + α + 1) / (m.factorial : ℂ)) *
    ∑ k ∈ range (m + 1), ((ascPochhammer ℂ k).eval (-(m : ℂ)) * x ^ k /
      ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + α + 1))) *
      Hypergeometric.terminatingGeneralized (m - k)
        ![(k : ℂ) - m, γ + α, γ] ![γ + α + k + 1, γ + k + 1] 1
  have hdiff : ∀ t : ℂ, ‖t‖ < min (1 / 8) (d₀ / (4 * (‖x‖ + 1))) →
      HasSum (fun m : ℕ ↦ ((assocLaguerre α γ m).eval x - T m) * t ^ m) 0 := fun t ht ↦ by
    have ht1 : ‖t‖ < 1 / 8 := ht.trans_le (min_le_left _ _)
    have htx : 4 * (‖x‖ + 1) * ‖t‖ < d₀ := by
      have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (‖x‖ + 1))).mp
        (ht.trans_le (min_le_right _ _)); linarith
    have hfib : HasSum (fun m : ℕ ↦ T m * t ^ m) (assocLaguerreGF α γ x t) :=
      (((Equiv.hasSum_iff e).mpr (hasSum_tripleTerm3F2 α γ x t hγ1 ht1
        (summable_norm_tripleTerm3F2 α γ x t hγ1 hd₀_pos hd₀_bd ht1 htx).of_norm)).sigma
          fun _ ↦ hasSum_fintype _).congr_fun fun m ↦ by
            dsimp only [Function.comp_apply, e, T]; rw [Fintype.sum_sigma]
            exact (fib_tripleTerm3F2 α γ x t hγ1 hγα1 m).symm
    have hL := hasSum_assocLaguerre_gf_ball α γ x (fun k h0 ↦ hγ k (by linear_combination h0))
      (ht1.trans (by norm_num))
    simpa [assocLaguerreGF, sub_mul, mul_comm (t ^ _)] using hL.sub hfib
  exact sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero
    (lt_min (by norm_num) (div_pos hd₀_pos (by positivity))) hdiff n)

private lemma eval_assocLaguerre_eq_3F2_of_tendsto (α γ x : ℂ) (n : ℕ) (b : ℂ → ℂ)
    (a : ℕ → Fin 3 → ℂ → ℂ) (d : ℕ → Fin 2 → ℂ → ℂ)
    (hγ : ∀ k < n, γ + k + 1 ≠ 0) (hb : ContinuousAt b γ)
    (hb_ne : ∀ k ≤ n, (ascPochhammer ℂ k).eval (b γ) ≠ 0)
    (ha : ∀ k ≤ n, ∀ i, ContinuousAt (a k i) γ) (hd : ∀ k ≤ n, ∀ j, ContinuousAt (d k j) γ)
    (hd_ne : ∀ k ≤ n, ∀ j, ∀ m ≤ n - k, (ascPochhammer ℂ m).eval (d k j γ) ≠ 0)
    (heq : (fun ε : ℝ ↦ (assocLaguerre α (γ + ε) n).eval x) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦
      ((ascPochhammer ℂ n).eval (b (γ + ε)) / (n.factorial : ℂ)) * ∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
          ((ascPochhammer ℂ k).eval (γ + ε + 1) * (ascPochhammer ℂ k).eval (b (γ + ε)))) *
        Hypergeometric.terminatingGeneralized (n - k) (a k · (γ + ε)) (d k · (γ + ε)) 1) :
    (assocLaguerre α γ n).eval x =
      ((ascPochhammer ℂ n).eval (b γ) / (n.factorial : ℂ)) * ∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
          ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (b γ))) *
        Hypergeometric.terminatingGeneralized (n - k) (a k · γ) (d k · γ) 1 := by
  let g : ℂ → ℂ := fun γ' ↦ ((ascPochhammer ℂ n).eval (b γ') / (n.factorial : ℂ)) *
    ∑ k ∈ range (n + 1), ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
        ((ascPochhammer ℂ k).eval (γ' + 1) * (ascPochhammer ℂ k).eval (b γ'))) *
      Hypergeometric.terminatingGeneralized (n - k) (a k · γ') (d k · γ') 1
  refine eq_of_nhdsWithin_zero_eq (continuousAt_eval_assocLaguerre α x hγ) ?_ heq (g := g)
  refine (((ascPochhammer ℂ n).continuous.continuousAt.comp hb).div continuousAt_const
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mul (tendsto_finsetSum _ fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine ((continuousAt_const (y := (ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k)).div
    (((ascPochhammer ℂ k).continuous.continuousAt.comp (by fun_prop : ContinuousAt (· + 1) γ)).mul
      ((ascPochhammer ℂ k).continuous.continuousAt.comp hb))
    (mul_ne_zero (poch_ne_zero_add_one hγ hkn) (hb_ne k hkn))).mul ?_
  simp only [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
    one_pow, mul_one]
  exact tendsto_finsetSum _ fun m hm ↦ ContinuousAt.div
    (tendsto_finsetProd _ fun i _ ↦ (ascPochhammer ℂ m).continuous.continuousAt.comp (ha k hkn i))
    (continuousAt_const.mul (tendsto_finsetProd _ fun j _ ↦
      (ascPochhammer ℂ m).continuous.continuousAt.comp (hd k hkn j)))
    (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne k hkn j m
        (Nat.lt_succ_iff.mp (mem_range.mp hm))))

private lemma terminating3F2_swap (m : ℕ) (a₀ a₁ a₂ b₀ b₁ z : ℂ) :
    Hypergeometric.terminatingGeneralized m ![a₀, a₁, a₂] ![b₀, b₁] z =
      Hypergeometric.terminatingGeneralized m ![a₀, a₂, a₁] ![b₁, b₀] z := by
  rw [show (![a₀, a₁, a₂] : Fin 3 → ℂ) = ![a₀, a₂, a₁] ∘ Equiv.swap 1 2 by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def],
    show (![b₀, b₁] : Fin 2 → ℂ) = ![b₁, b₀] ∘ Equiv.swap 0 1 by ext j; fin_cases j <;> simp,
    Hypergeometric.terminatingGeneralized_comp_perm_upper,
    Hypergeometric.terminatingGeneralized_comp_perm_lower]

/-- **Closed-form expression for associated Laguerre polynomials (`\eqref{ALP_exp}`)**:
for `∀ k < n, γ + k + 1 ≠ 0` and `∀ k < n, γ + α + k + 1 ≠ 0`,
`L_n^{(α)}(x; γ) = ((γ + α + 1)_n / n!) * ∑_{k=0}^n ((-n)_k x^k / ((γ + 1)_k (γ + α + 1)_k)) *
  ₃F₂(k - n, γ + α, γ; γ + α + k + 1, γ + k + 1 | 1)`. -/
theorem eval_assocLaguerre_eq_terminating3F2 (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) (hγα : ∀ k < n, γ + α + (k : ℂ) + 1 ≠ 0) :
    (assocLaguerre α γ n).eval x =
      ((ascPochhammer ℂ n).eval (γ + α + 1) / (n.factorial : ℂ)) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![(k : ℂ) - n, γ + α, γ] ![γ + α + k + 1, γ + k + 1] 1 := by
  refine eval_assocLaguerre_eq_3F2_of_tendsto α γ x n (fun γ' ↦ γ' + α + 1)
    (fun k i γ' ↦ ![(k : ℂ) - n, γ' + α, γ'] i) (fun k j γ' ↦ ![γ' + α + k + 1, γ' + k + 1] j)
    hγ (by fun_prop) (fun k hk ↦ poch_ne_zero_add_one hγα hk)
    (fun k _ i ↦ by fin_cases i <;> fun_prop) (fun k _ j ↦ by fin_cases j <;> fun_prop)
    (fun k hkn j m hm ↦ by
      fin_cases j <;> dsimp <;> rw [add_right_comm]
      · exact poch_ne_zero (γ + α + 1) (fun i hi h0 ↦ hγα i hi (by linear_combination h0))
          (by omega)
      · exact poch_ne_zero (γ + 1) (fun i hi h0 ↦ hγ i hi (by linear_combination h0)) (by omega)) ?_
  filter_upwards [eventually_nhdsWithin_all_add_ne_zero (γ + 1),
    eventually_nhdsWithin_all_add_ne_zero (γ + α + 1)] with ε h1 h2
  exact eval_assocLaguerre_eq_terminating3F2_of_forall α (γ + ε) x n
    (fun k h0 ↦ h1 k (by linear_combination h0)) (fun k h0 ↦ h2 k (by linear_combination h0))

private lemma eval_assocLaguerre_eq_terminating3F2_second_aux (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) (hγα : ∀ k < n, γ + α + (k : ℂ) + 1 ≠ 0)
    (hα : ∀ k < n, α + 1 + (k : ℂ) ≠ 0) :
    (assocLaguerre α γ n).eval x =
      ((ascPochhammer ℂ n).eval (α + 1) / (n.factorial : ℂ)) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![(k : ℂ) - n, 1 - α + k, γ] ![-α - n, γ + k + 1] 1 := by
  rw [eval_assocLaguerre_eq_terminating3F2 α γ x n hγ hγα, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hγαk := poch_ne_zero_add_one hγα hkn
  have hαk := poch_ne_zero_add_one (fun j hj h0 ↦ hα j hj (by linear_combination h0)) hkn
  have hsp (z : ℂ) : (ascPochhammer ℂ n).eval z =
      (ascPochhammer ℂ k).eval z * (ascPochhammer ℂ (n - k)).eval (z + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, Hypergeometric.ascPochhammer_eval_add]
  have hEA : ∀ j < n - k, 1 + γ - (γ + α + (k : ℂ) + 1) - ((n - k : ℕ) : ℂ) + j ≠ 0 :=
    fun j hj h0 ↦ by
      have hne := hα (n - 1 - j) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hne
      rw [Nat.cast_sub hkn] at h0; push_cast at hne h0; exact hne (by linear_combination -h0)
  have hshep := Hypergeometric.sheppard_terminating_3F2 (n - k) γ (γ + α) (γ + k + 1)
    (γ + α + k + 1) (fun j hj h0 ↦ hγ (k + j) (by omega) (by push_cast; linear_combination h0))
    (fun j hj h0 ↦ hγα (k + j) (by omega) (by push_cast; linear_combination h0)) hEA
  rw [terminating3F2_swap, show (k : ℂ) - n = -((n - k : ℕ) : ℂ) by rw [Nat.cast_sub hkn]; ring]
  have hpre : ((ascPochhammer ℂ n).eval (γ + α + 1) / (n.factorial : ℂ)) *
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
        ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (γ + α + 1))) =
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
        ((n.factorial : ℂ) * (ascPochhammer ℂ k).eval (γ + 1))) *
      (ascPochhammer ℂ (n - k)).eval (γ + α + k + 1) := by
    rw [hsp (γ + α + 1), show γ + α + 1 + (k : ℂ) = γ + α + k + 1 by ring]; field_simp [hγαk]
  rw [← mul_assoc, hpre, mul_assoc, hshep, show (γ + α + (k : ℂ) + 1) - γ = α + k + 1 by ring,
    hsp (α + 1), show α + 1 + (k : ℂ) = α + k + 1 by ring,
    terminating3F2_swap (n - k) (-((n - k : ℕ) : ℂ)) (1 - α + (k : ℂ)) γ (-α - n) (γ + k + 1),
    show (γ + (k : ℂ) + 1) - (γ + α) = 1 - α + k by ring,
    show 1 + γ - (γ + α + (k : ℂ) + 1) - ((n - k : ℕ) : ℂ) = -α - n by
      rw [Nat.cast_sub hkn]; ring]
  field_simp [hαk]

/-- **Second closed-form expression (`Remark 3.1`, `(3.17)`)**:
for `∀ k < n, γ + k + 1 ≠ 0` and `∀ k < n, α + 1 + k ≠ 0`,
`L_n^{(α)}(x; γ) = ((α + 1)_n / n!) * ∑_{k=0}^n ((-n)_k x^k / ((γ + 1)_k (α + 1)_k)) *
  ₃F₂(k - n, 1 - α + k, γ; -α - n, γ + k + 1 | 1)`. -/
theorem eval_assocLaguerre_eq_terminating3F2_second (α γ x : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) (hα : ∀ k < n, α + 1 + (k : ℂ) ≠ 0) :
    (assocLaguerre α γ n).eval x =
      ((ascPochhammer ℂ n).eval (α + 1) / (n.factorial : ℂ)) *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * x ^ k /
            ((ascPochhammer ℂ k).eval (γ + 1) * (ascPochhammer ℂ k).eval (α + 1))) *
          Hypergeometric.terminatingGeneralized (n - k)
            ![(k : ℂ) - n, 1 - α + k, γ] ![-α - n, γ + k + 1] 1 := by
  refine eval_assocLaguerre_eq_3F2_of_tendsto α γ x n (fun _ ↦ α + 1)
    (fun k i γ' ↦ ![(k : ℂ) - n, 1 - α + k, γ'] i) (fun k j γ' ↦ ![-α - n, γ' + k + 1] j) hγ
    continuousAt_const
    (fun k hk ↦ poch_ne_zero_add_one (fun i hi h0 ↦ hα i hi (by linear_combination h0)) hk)
    (fun k _ i ↦ by fin_cases i <;> fun_prop) (fun k _ j ↦ by fin_cases j <;> fun_prop)
    (fun k hkn j m hm ↦ by
      fin_cases j <;> dsimp
      · simpa using poch_ne_zero (-α - n) (k := 0) (n := m) (fun i hi h0 ↦ by
          have hne := hα (n - 1 - i) (by omega)
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hne
          push_cast at hne; exact hne (by linear_combination -h0)) (zero_add m).le
      · rw [add_right_comm]
        exact poch_ne_zero (γ + 1) (fun i hi h0 ↦ hγ i hi (by linear_combination h0)) (by omega)) ?_
  filter_upwards [eventually_nhdsWithin_all_add_ne_zero (γ + 1),
    eventually_nhdsWithin_all_add_ne_zero (γ + α + 1)] with ε h1 h2
  exact eval_assocLaguerre_eq_terminating3F2_second_aux α (γ + ε) x n
    (fun k _ h0 ↦ h1 k (by linear_combination h0)) (fun k _ h0 ↦ h2 k (by linear_combination h0)) hα

end ClosedForms
end Papers.arxiv_2103_08367
end
