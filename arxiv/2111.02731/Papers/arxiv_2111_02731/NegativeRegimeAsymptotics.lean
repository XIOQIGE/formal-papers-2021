module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2111_02731.AsymptoticHelpers
public import Papers.arxiv_2111_02731.SamplingModels

/-!
# Negative-Regime Asymptotics for NB-CPSM and EP-SM (`arXiv:2111.02731v1`, Section 2)

This module formalizes the large-$n$ asymptotics in the negative parameter regime
($\alpha = -\sigma < 0$, $z = -\zeta < 0$, $\sigma > 0$, $\zeta > 0$):

1. **Tilted Poisson concentration (`tendsto_tildeXMeasure_div_rpow`)**:
   via log-concavity and consecutive-ratio bounds for the tilted Poisson weights
   $w_n(m) = \frac{\zeta^m}{m!} (m\sigma)_{(n)}$ ($m \ge 1$), the latent variable
   $\tilde{X}_{\alpha, z, n} \sim \mathrm{tildeXMeasure}(\alpha, z, n)$ concentrates around
   $c_\ast n^{-\alpha/(1-\alpha)}$ where $c_\ast = (\alpha z)^{1/(1-\alpha)} / (-\alpha)$:
   $$\frac{\tilde{X}_{\alpha, z, n}}{n^{-\alpha/(1-\alpha)}}
     \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1/(1-\alpha)}}{-\alpha}.$$
2. **NB-CPSM normalizer shift asymptotic (`tendsto_nbNormalizer_sub_div_nbNormalizer`)**:
   $$\lim_{n \to \infty} n^d
     \frac{\sum_{j=0}^{n-d} \mathscr{C}(n - d, j; \alpha) z^j}
          {\sum_{j=0}^{n} \mathscr{C}(n, j; \alpha) z^j} = 1.$$
3. **EP-SM negative-regime block count limit (`tendsto_epBlockCount_neg`)**:
   for fixed $m \ge 1$, $K_n(\alpha, -m\alpha) \stackrel{w}{\longrightarrow} m$ as $n \to \infty$.
4. **Theorem 1 (ii) and Theorem 3 (ii)
   (`tendsto_nbBlockCount_div_rpow_neg`, `tendsto_nbCoord_neg`)**:
   combining Theorem 2 (ii) (`nbSamplingProb_eq_tsum_epSamplingProb`) with `\label{eq_teo4}` and
   `\label{limit_k_neg}` yields
   $$\frac{K(\alpha, z, n)}{n^{-\alpha/(1-\alpha)}}
     \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1/(1-\alpha)}}{-\alpha},$$
   while falling-factorial moments and Carleman determinacy yield
   $$M_{r+1}(\alpha, z, n) \stackrel{w}{\longrightarrow}
     P_{\alpha (1-\alpha)_{(r)} z / (r+1)!}.$$
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

@[expose] public section

/-! ### 1. Elementary Logarithm & Product Bounds for Tilted Poisson Weights -/

/-- Unnormalized tilted Poisson weight $w_n(m) = \frac{\zeta^m}{m!} (m\sigma)_{(n)}$ for
$m \ge 1$ and $0$ for $m = 0$. -/
noncomputable def negRegimeWeight (σ ζ : ℝ) (n m : ℕ) : ℝ :=
  if 1 ≤ m then (ζ ^ m / (m ! : ℝ)) * (ascPochhammer ℝ n).eval ((m : ℝ) * σ) else 0

lemma negRegimeWeight_def (σ ζ : ℝ) (n m : ℕ) :
    negRegimeWeight σ ζ n m =
      if 1 ≤ m then (ζ ^ m / (m ! : ℝ)) * (ascPochhammer ℝ n).eval ((m : ℝ) * σ) else 0 := rfl

lemma negRegimeWeight_zero (σ ζ : ℝ) (n : ℕ) : negRegimeWeight σ ζ n 0 = 0 := by
  simp [negRegimeWeight]

lemma negRegimeWeight_pos {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 < negRegimeWeight σ ζ n m := by
  rw [negRegimeWeight, ite_eq_left hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : 0 < (m : ℝ) * σ := mul_pos hm_pos hσ
  refine mul_pos (div_pos (pow_pos hζ m) (by positivity)) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

lemma negRegimeWeight_nonneg {σ ζ : ℝ} (hσ : 0 ≤ σ) (hζ : 0 ≤ ζ) (n m : ℕ) :
    0 ≤ negRegimeWeight σ ζ n m := by
  by_cases hm : 1 ≤ m
  · rw [negRegimeWeight, ite_eq_left hm]
    refine mul_nonneg (div_nonneg (pow_nonneg hζ m) (by positivity)) ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by positivity)
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [negRegimeWeight]

/-- Exact representation of `tildeXPMF α z n m` in terms of `negRegimeWeight (-α) (-z) n m`. -/
lemma tildeXPMF_eq_negRegimeWeight_div {α z : ℝ} (hα : α < 0)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    tildeXPMF α z n m =
      (Real.exp z / nbNormalizer α z n) * negRegimeWeight (-α) (-z) n m := by
  by_cases hm : 1 ≤ m
  · rw [tildeXPMF_eq_ascPochhammer hα m n hn, negRegimeWeight, ite_eq_left hm]
    ring
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [tildeXPMF_zero, negRegimeWeight_zero]

lemma hasSum_negRegimeWeight {α z : ℝ} (hα : α < 0) (hz : z < 0) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (negRegimeWeight (-α) (-z) n) (Real.exp (-z) * nbNormalizer α z n) := by
  have hs := (hasSum_tildeXPMF hα hz hn).mul_left (Real.exp (-z) * nbNormalizer α z n)
  rw [mul_one] at hs
  refine hs.congr fun s ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [tildeXPMF_eq_negRegimeWeight_div hα hn m]
  have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_neg hα hz hn).ne'
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-z) * nbNormalizer α z n *
        ((Real.exp z / nbNormalizer α z n) * negRegimeWeight (-α) (-z) n m)
      = (Real.exp (-z) * Real.exp z) * (nbNormalizer α z n / nbNormalizer α z n) *
          negRegimeWeight (-α) (-z) n m := by ring
    _ = negRegimeWeight (-α) (-z) n m := by rw [hexp, div_self hB_ne, one_mul, one_mul]

/-- Consecutive weight ratio for $m \ge 1$:
$$\frac{w_n(m+1)}{w_n(m)} = \frac{\zeta}{m+1}
  \prod_{k=0}^{n-1} \left(1 + \frac{\sigma}{m\sigma + k}\right).$$ -/
lemma negRegimeWeight_succ_div {σ ζ : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    negRegimeWeight σ ζ n (m + 1) / negRegimeWeight σ ζ n m =
      (ζ / ((m : ℝ) + 1)) *
        ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) := by
  have hm1 : 1 ≤ m + 1 := by omega
  rw [negRegimeWeight, ite_eq_left hm1, negRegimeWeight, ite_eq_left hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hp_ne : ∀ k : ℕ, (ascPochhammer ℝ k).eval ((m : ℝ) * σ) ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_ne_zero ih (by positivity)
  have hpoch_div :
      (ascPochhammer ℝ n).eval (((m + 1 : ℕ) : ℝ) * σ) /
          (ascPochhammer ℝ n).eval ((m : ℝ) * σ) =
        ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ,
        mul_div_mul_comm, ih]
      congr 1
      have hden_ne : (m : ℝ) * σ + (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hden_ne]
      ring
  have hζ_ne : ζ ^ m ≠ 0 := pow_ne_zero m hζ.ne'
  have hfac_ne : (m ! : ℝ) ≠ 0 := by positivity
  calc
    (ζ ^ (m + 1) / ((m + 1)! : ℝ)) * (ascPochhammer ℝ n).eval (((m + 1 : ℕ) : ℝ) * σ) /
        ((ζ ^ m / (m ! : ℝ)) * (ascPochhammer ℝ n).eval ((m : ℝ) * σ))
      = ((ζ ^ (m + 1) / ((m + 1)! : ℝ)) / (ζ ^ m / (m ! : ℝ))) *
          ((ascPochhammer ℝ n).eval (((m + 1 : ℕ) : ℝ) * σ) /
            (ascPochhammer ℝ n).eval ((m : ℝ) * σ)) := by ring
    _ = (ζ / ((m : ℝ) + 1)) *
          ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) := by
        rw [hpoch_div, pow_succ, hfac]
        congr 1
        field_simp [hζ_ne, hfac_ne]

/-- Riemann-sum bounds for $\sum_{k=0}^{n-1} \frac{1}{a + k}$ with $a > 0$:
$$\log\frac{a + n}{a} \le \sum_{k=0}^{n-1} \frac{1}{a + k}
  \le \frac{1}{a} + \log\frac{a + n}{a}.$$ -/
lemma sum_inv_add_bounds {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.log ((a + (n : ℝ)) / a) ≤ ∑ k ∈ Finset.range n, (1 / (a + (k : ℝ))) ∧
      ∑ k ∈ Finset.range n, (1 / (a + (k : ℝ))) ≤ 1 / a + Real.log ((a + (n : ℝ)) / a) := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hlog : Real.log ((a + ((n + 1 : ℕ) : ℝ)) / a) =
          Real.log ((a + (n : ℝ)) / a) +
            Real.log (1 + 1 / (a + (n : ℝ))) := by
        have h1 : 0 < (a + (n : ℝ)) / a := by positivity
        have h2 : 0 < 1 + 1 / (a + (n : ℝ)) := by positivity
        rw [← Real.log_mul h1.ne' h2.ne']
        congr 1
        have hne1 : a ≠ 0 := ha.ne'
        have hne2 : a + (n : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne1, hne2]
        ring
      rw [hlog]
      have hstep : Real.log (1 + 1 / (a + (n : ℝ))) ≤ 1 / (a + (n : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left 1 _)
      linarith
  · have haux : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (1 / (a + (k : ℝ))) ≤
          1 / a + Real.log ((a + (m : ℝ)) / a) := by
      intro m
      induction m with
      | zero =>
        simp [div_self ha.ne']
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hlog : Real.log ((a + ((m + 1 : ℕ) : ℝ)) / a) =
            Real.log ((a + (m : ℝ)) / a) -
              Real.log (1 - 1 / (a + ((m + 1 : ℕ) : ℝ))) := by
          have h1 : 0 < (a + (m : ℝ)) / a := by positivity
          have h2 : 0 < 1 - 1 / (a + ((m + 1 : ℕ) : ℝ)) := by
            rw [sub_pos, div_lt_one (by positivity)]
            push_cast
            linarith
          rw [← Real.log_div h1.ne' h2.ne']
          congr 1
          have hne1 : a ≠ 0 := ha.ne'
          have hne2 : a + (m : ℝ) ≠ 0 := by positivity
          have hne3 : a + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub1 : a + ((m + 1 : ℕ) : ℝ) - 1 = a + (m : ℝ) := by push_cast; ring
          rw [one_sub_div hne3, hsub1, div_div_div_eq, mul_comm (a + (m : ℝ)),
            mul_div_mul_right _ _ hne2]
        have hstep : 1 / (a + ((m + 1 : ℕ) : ℝ)) ≤
            -Real.log (1 - 1 / (a + ((m + 1 : ℕ) : ℝ))) := by
          have hlt : 1 / (a + ((m + 1 : ℕ) : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]
            push_cast
            linarith
          have hle := Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)
          linarith
        linarith
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, div_self ha.ne',
        Real.log_one]
      positivity
    | succ m =>
      have hlog_mono :
          Real.log ((a + (m : ℝ)) / a) ≤
            Real.log ((a + ((m + 1 : ℕ) : ℝ)) / a) := by
        refine Real.log_le_log (by positivity) ?_
        gcongr
        linarith
      linarith [haux m]

/-- Sharp upper and lower bounds for $\prod_{k=0}^{n-1} \left(1 + \frac{\sigma}{m\sigma + k}\right)$
with $\sigma > 0$, $m \ge 1$, $n \ge 1$:
$$\left(\frac{(m+1)\sigma + n}{(m+1)\sigma}\right)^\sigma \le
  \prod_{k=0}^{n-1} \left(1 + \frac{\sigma}{m\sigma + k}\right) \le
  e^{1/m} \left(\frac{m\sigma + n}{m\sigma}\right)^\sigma.$$ -/
lemma prod_one_add_div_bounds {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((((m : ℝ) + 1) * σ + (n : ℝ)) / (((m : ℝ) + 1) * σ)) ^ σ ≤
      ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) ∧
    ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) ≤
      Real.exp (1 / (m : ℝ)) * (((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ)) ^ σ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_eq :
      ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) =
        Real.exp (∑ k ∈ Finset.range n, Real.log (1 + σ / ((m : ℝ) * σ + (k : ℝ)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Real.exp_log (by positivity)]
  rw [hprod_eq]
  constructor
  · have hbase_pos : 0 < (((m : ℝ) + 1) * σ + (n : ℝ)) / (((m : ℝ) + 1) * σ) := by positivity
    rw [Real.rpow_def_of_pos hbase_pos, mul_comm _ σ]
    refine Real.exp_le_exp.mpr ?_
    have hlow := (sum_inv_add_bounds (a := ((m : ℝ) + 1) * σ) (by positivity) n).1
    have hstep :
        σ * ∑ k ∈ Finset.range n, (1 / (((m : ℝ) + 1) * σ + (k : ℝ))) ≤
          ∑ k ∈ Finset.range n, Real.log (1 + σ / ((m : ℝ) * σ + (k : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpos : 0 < 1 + σ / ((m : ℝ) * σ + (k : ℝ)) := by positivity
      have hinv : (1 + σ / ((m : ℝ) * σ + (k : ℝ)))⁻¹ =
          ((m : ℝ) * σ + (k : ℝ)) / (((m : ℝ) + 1) * σ + (k : ℝ)) := by
        have h1 : (m : ℝ) * σ + (k : ℝ) ≠ 0 := by positivity
        have h2 : ((m : ℝ) + 1) * σ + (k : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      have hlog := Real.one_sub_inv_le_log_of_pos hpos
      rw [hinv] at hlog
      have hdiff : 1 - ((m : ℝ) * σ + (k : ℝ)) / (((m : ℝ) + 1) * σ + (k : ℝ)) =
          σ * (1 / (((m : ℝ) + 1) * σ + (k : ℝ))) := by
        have h2 : ((m : ℝ) + 1) * σ + (k : ℝ) ≠ 0 := by positivity
        field_simp [h2]
        ring
      linarith
    exact (mul_le_mul_of_nonneg_left hlow hσ.le).trans hstep
  · have hbase_pos : 0 < ((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ) := by positivity
    rw [Real.rpow_def_of_pos hbase_pos, ← Real.exp_add, mul_comm _ σ]
    refine Real.exp_le_exp.mpr ?_
    have hup := (sum_inv_add_bounds (a := (m : ℝ) * σ) (by positivity) n).2
    have hstep :
        ∑ k ∈ Finset.range n, Real.log (1 + σ / ((m : ℝ) * σ + (k : ℝ))) ≤
          σ * ∑ k ∈ Finset.range n, (1 / ((m : ℝ) * σ + (k : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hlog := (Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + σ / ((m : ℝ) * σ + (k : ℝ)))).trans_eq
        (add_sub_cancel_left 1 _)
      linarith [show σ * (1 / ((m : ℝ) * σ + (k : ℝ))) = σ / ((m : ℝ) * σ + (k : ℝ)) by ring]
    have h1m : σ * (1 / ((m : ℝ) * σ)) = 1 / (m : ℝ) := by
      field_simp [hσ.ne', hm_pos.ne']
    have hmul_up := mul_le_mul_of_nonneg_left hup hσ.le
    calc
      ∑ k ∈ Finset.range n, Real.log (1 + σ / (σ * (m : ℝ) + (k : ℝ)))
        = ∑ k ∈ Finset.range n, Real.log (1 + σ / ((m : ℝ) * σ + (k : ℝ))) := by
            simp_rw [mul_comm σ (m : ℝ)]
      _ ≤ σ * ∑ k ∈ Finset.range n, (1 / ((m : ℝ) * σ + (k : ℝ))) := hstep
      _ ≤ σ * (1 / ((m : ℝ) * σ) + Real.log (((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ))) :=
          hmul_up
      _ = 1 / (m : ℝ) + Real.log ((σ * (m : ℝ) + (n : ℝ)) / (σ * (m : ℝ))) * σ := by
          rw [mul_add, h1m, mul_comm σ, mul_comm (m : ℝ) σ]

/-! ### 2. Geometric Tail Decay & Concentration of $\tilde{X}_{\alpha, z, n}$ -/

/-- Auxiliary weak convergence to a point mass `Measure.dirac c` when the probability outside
`{x | |x - c| < ε}` tends to `0` for every `ε > 0`. -/
theorem tendsto_dirac_of_tendsto_measureReal_abs_sub_ge
    {μs : ℕ → ProbabilityMeasure ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (μs n : Measure ℝ).real {x : ℝ | ε ≤ |x - c|})
        atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 ((Measure.dirac c).toProbabilityMeasure)) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  have hlim_val :
      ∫ x : ℝ, F x ∂((Measure.dirac c).toProbabilityMeasure : Measure ℝ) = F c := by
    simp [integral_dirac]
  rw [hlim_val, Metric.tendsto_nhds]
  intro δ hδ
  rcases eq_zero_or_pos L with rfl | hL
  · filter_upwards with n
    have hconst : F = fun _ : ℝ ↦ F c := by
      ext x
      exact dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x c)
    rw [hconst, integral_const, probReal_univ, one_smul, dist_self]
    exact hδ
  · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
    let ε : ℝ := δ / (2 * (L : ℝ))
    have hε : 0 < ε := by positivity
    have hM_nn : 0 ≤ M := le_trans dist_nonneg (hF_bdd c c)
    let B : ℝ := M + 1
    have hB_pos : 0 < B := by positivity
    filter_upwards [(h ε hε).eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * B)))] with
      n hn_tail
    let S : Set ℝ := {x : ℝ | ε ≤ |x - c|}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
    have hF_int : Integrable F (μs n : Measure ℝ) := by
      refine Integrable.of_bound hF_cont.aestronglyMeasurable (M + |F c|)
        (Eventually.of_forall fun x ↦ ?_)
      have hx := hF_bdd x c
      rw [Real.dist_eq] at hx
      rw [Real.norm_eq_abs]
      have htri : |F x| ≤ |F x - F c| + |F c| := by
        simpa using abs_add_le (F x - F c) (F c)
      linarith
    have hFc_int : Integrable (fun _ : ℝ ↦ F c) (μs n : Measure ℝ) := integrable_const (F c)
    have hdiff_eq :
        (∫ x : ℝ, F x ∂(μs n : Measure ℝ)) - F c =
          ∫ x : ℝ, (F x - F c) ∂(μs n : Measure ℝ) := by
      rw [integral_sub hF_int hFc_int, integral_const, probReal_univ, one_smul]
    have hsplit :
        (∫ x : ℝ, (F x - F c) ∂(μs n : Measure ℝ)) =
          (∫ x in S, (F x - F c) ∂(μs n : Measure ℝ)) +
            (∫ x in Sᶜ, (F x - F c) ∂(μs n : Measure ℝ)) :=
      (integral_add_compl hS_meas (hF_int.sub hFc_int)).symm
    have h_on_S :
        |∫ x in S, (F x - F c) ∂(μs n : Measure ℝ)| ≤
          B * (μs n : Measure ℝ).real S := by
      calc
        |∫ x in S, (F x - F c) ∂(μs n : Measure ℝ)|
          ≤ ∫ x in S, |F x - F c| ∂(μs n : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in S, B ∂(μs n : Measure ℝ) := by
            refine setIntegral_mono_on (hF_int.sub hFc_int).abs.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hS_meas fun x _ ↦ ?_
            have hx := hF_bdd x c
            rw [Real.dist_eq] at hx
            dsimp only [B]
            linarith
        _ = B * (μs n : Measure ℝ).real S := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h_on_Sc :
        |∫ x in Sᶜ, (F x - F c) ∂(μs n : Measure ℝ)| ≤ (L : ℝ) * ε := by
      calc
        |∫ x in Sᶜ, (F x - F c) ∂(μs n : Measure ℝ)|
          ≤ ∫ x in Sᶜ, |F x - F c| ∂(μs n : Measure ℝ) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Sᶜ, (L : ℝ) * ε ∂(μs n : Measure ℝ) := by
            refine setIntegral_mono_on (hF_int.sub hFc_int).abs.integrableOn
              (integrableOn_const (hs := measure_ne_top _ _)) hS_meas.compl fun x hx ↦ ?_
            simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hx
            have hlip := hF_lip.dist_le_mul x c
            rw [Real.dist_eq, Real.dist_eq] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left hx.le hL_pos.le)
        _ = ((L : ℝ) * ε) * (μs n : Measure ℝ).real Sᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ((L : ℝ) * ε) * 1 := by
            have hle1 : (μs n : Measure ℝ).real Sᶜ ≤ 1 := by
              calc
                (μs n : Measure ℝ).real Sᶜ ≤ (μs n : Measure ℝ).real univ :=
                  measureReal_mono (subset_univ _) (measure_ne_top _ _)
                _ = 1 := probReal_univ
            exact mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (L : ℝ) * ε := mul_one _
    rw [Real.dist_eq, hdiff_eq, hsplit]
    have htri :
        |(∫ x in S, (F x - F c) ∂(μs n : Measure ℝ)) +
            (∫ x in Sᶜ, (F x - F c) ∂(μs n : Measure ℝ))| ≤
          |∫ x in S, (F x - F c) ∂(μs n : Measure ℝ)| +
            |∫ x in Sᶜ, (F x - F c) ∂(μs n : Measure ℝ)| := abs_add_le _ _
    have hterm1 : B * (μs n : Measure ℝ).real S < δ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hn_tail hB_pos
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have heq : B * (δ / (2 * B)) = δ / 2 := by field_simp [hB_ne]
      linarith
    have hterm2 : (L : ℝ) * ε = δ / 2 := by
      dsimp only [ε]
      have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
      field_simp [hL_ne]
    linarith

/-- Upper geometric tail decay of `tildeXMeasure α z n` above any threshold $c > c_\ast$
where $c_\ast = (\alpha z)^{1/(1-\alpha)} / (-\alpha)$. -/
theorem tendsto_tildeXMeasure_upper_tail {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {c : ℝ} (hc : (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) < c) :
    Tendsto (fun n : ℕ ↦
      (tildeXMeasure α z n).real {m : ℕ | c * (n : ℝ) ^ (-α / (1 - α)) ≤ (m : ℝ)})
      atTop (𝓝 0) := by
  set σ : ℝ := -α
  set ζ : ℝ := -z
  have hσ : 0 < σ := neg_pos.mpr hα
  have hζ : 0 < ζ := neg_pos.mpr hz
  set γ : ℝ := σ / (1 + σ)
  have hγ_eq : -α / (1 - α) = γ := by dsimp only [γ, σ]; ring
  rw [hγ_eq]
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one (by linarith)]
    linarith
  set cstar : ℝ := (σ * ζ) ^ ((1 : ℝ) / (1 + σ)) / σ
  have hcstar_eq : (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) = cstar := by
    dsimp only [cstar, σ, ζ]
    congr 2
    ring
  rw [hcstar_eq] at hc
  have hcstar_pos : 0 < cstar := by positivity
  have hc_pos : 0 < c := lt_trans hcstar_pos hc
  set cmid : ℝ := (cstar + c) / 2
  have hcmid_gt : cstar < cmid := by dsimp only [cmid]; linarith
  have hcmid_lt : cmid < c := by dsimp only [cmid]; linarith
  have hcmid_pos : 0 < cmid := lt_trans hcstar_pos hcmid_gt
  set r : ℝ := (1 + (cstar / cmid) ^ (1 + σ)) / 2
  have hratio_lt1 : (cstar / cmid) ^ (1 + σ) < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one hcmid_pos).mpr hcmid_gt) (by linarith)
  have hr_pos : 0 < r := by
    have : 0 ≤ (cstar / cmid) ^ (1 + σ) := Real.rpow_nonneg (by positivity) _
    dsimp only [r]
    linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith
  have hlim_ratio :
      Tendsto (fun n : ℕ ↦
        Real.exp (1 / (cmid * (n : ℝ) ^ γ)) *
          (ζ / (cmid * (n : ℝ) ^ γ)) *
          ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ)
        atTop (𝓝 ((cstar / cmid) ^ (1 + σ))) := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ γ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow_atTop
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (1 / (cmid * (n : ℝ) ^ γ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / (cmid * (n : ℝ) ^ γ)) atTop (𝓝 0) := by
        have h1 := hinv_zero.const_mul (1 / cmid)
        rw [mul_zero] at h1
        refine h1.congr fun n ↦ ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, one_mul, one_mul, mul_comm]
      have hcomp :
          (fun n : ℕ ↦ Real.exp (1 / (cmid * (n : ℝ) ^ γ))) =
            Real.exp ∘ fun n : ℕ ↦ 1 / (cmid * (n : ℝ) ^ γ) := rfl
      have heq0 : (𝓝 (1 : ℝ)) = 𝓝 (Real.exp 0) := by rw [Real.exp_zero]
      rw [hcomp, heq0]
      exact (Real.continuous_exp.tendsto 0).comp h0
    have hbase_lim :
        Tendsto (fun n : ℕ ↦
          ((n : ℝ) ^ (γ - 1)) *
            ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)))
          atTop (𝓝 (1 / (cmid * σ))) := by
      have hterm : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) ^ (γ - 1)) *
            ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) =
          ((n : ℝ) ^ (γ - 1)) + 1 / (cmid * σ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hny_ne : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos γ).ne'
        have hcm_ne : cmid * σ ≠ 0 := by positivity
        have hsub : (n : ℝ) ^ (γ - 1) * (n : ℝ) = (n : ℝ) ^ γ := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one, div_mul_cancel₀ _ hn_pos.ne']
        calc
          ((n : ℝ) ^ (γ - 1)) *
              ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ))
            = (n : ℝ) ^ (γ - 1) + ((n : ℝ) ^ (γ - 1) * (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ) := by
                field_simp [hny_ne, hcm_ne]
          _ = (n : ℝ) ^ (γ - 1) + 1 / (cmid * σ) := by
                rw [hsub]
                field_simp [hny_ne, hcm_ne]
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp
          tendsto_natCast_atTop_atTop
        refine h1.congr fun n ↦ ?_
        simp only [Function.comp_apply, neg_neg]
      simpa using (h0.add tendsto_const_nhds).congr' (EventuallyEq.symm hterm)
    have hpow_lim :
        Tendsto (fun n : ℕ ↦
          (((n : ℝ) ^ (γ - 1)) *
            ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ))) ^ σ)
          atTop (𝓝 ((1 / (cmid * σ)) ^ σ)) :=
      ((Real.continuousAt_rpow_const _ _
        (Or.inl (by positivity : (1 / (cmid * σ)) ≠ 0))).tendsto).comp hbase_lim
    have hprod_eq : ∀ᶠ n : ℕ in atTop,
        Real.exp (1 / (cmid * (n : ℝ) ^ γ)) *
          (ζ / (cmid * (n : ℝ) ^ γ)) *
          ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ =
        Real.exp (1 / (cmid * (n : ℝ) ^ γ)) * (ζ / cmid) *
          (((n : ℝ) ^ (γ - 1)) *
            ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ))) ^ σ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase_nn :
          0 ≤ (cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ) := by positivity
      rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hbase_nn, ← Real.rpow_mul hn_pos.le]
      have hpow_inv : (n : ℝ) ^ ((γ - 1) * σ) = ((n : ℝ) ^ γ)⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le]
        congr 1
        dsimp only [γ]
        have hne : 1 + σ ≠ 0 := by linarith
        field_simp [hne]
        ring
      rw [hpow_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hconst_eq :
        1 * (ζ / cmid) * (1 / (cmid * σ)) ^ σ = (cstar / cmid) ^ (1 + σ) := by
      have h1 : (cstar / cmid) ^ (1 + σ) =
          (cstar ^ (1 + σ)) / (cmid ^ (1 + σ)) :=
        Real.div_rpow hcstar_pos.le hcmid_pos.le _
      have h2 : cstar ^ (1 + σ) = ζ / (σ ^ σ) := by
        dsimp only [cstar]
        rw [Real.div_rpow (Real.rpow_nonneg (by positivity) _) hσ.le,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 + σ ≠ 0),
          Real.rpow_one]
        have hσ_pow : σ ^ (1 + σ) = σ * σ ^ σ := by
          rw [Real.rpow_add hσ, Real.rpow_one]
        have hσ_ne : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ σ).ne'
        rw [hσ_pow]
        field_simp [hσ_ne]
      have h3 : cmid ^ (1 + σ) = cmid * (cmid ^ σ) := by
        rw [Real.rpow_add hcmid_pos, Real.rpow_one]
      have h4 : (1 / (cmid * σ)) ^ σ = 1 / (cmid ^ σ * σ ^ σ) := by
        rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          Real.mul_rpow hcmid_pos.le hσ.le]
      rw [h1, h2, h3, h4]
      have hcm_ne : cmid ≠ 0 := hcmid_pos.ne'
      have hcms_ne : cmid ^ σ ≠ 0 := (Real.rpow_pos_of_pos hcmid_pos σ).ne'
      have hss_ne : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ σ).ne'
      field_simp [hcm_ne, hcms_ne, hss_ne]
    have hlim := ((hexp_lim.mul_const (ζ / cmid)).mul hpow_lim).congr'
      (EventuallyEq.symm hprod_eq)
    rwa [hconst_eq] at hlim
  have hr_gt : (cstar / cmid) ^ (1 + σ) < r := by
    dsimp only [r]
    linarith
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      2 ≤ (c - cmid) * (n : ℝ) ^ γ ∧
      Real.exp (1 / (cmid * (n : ℝ) ^ γ)) *
        (ζ / (cmid * (n : ℝ) ^ γ)) *
        ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ ≤ r := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hdiff_atTop : Tendsto (fun n : ℕ ↦ (c - cmid) * (n : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < c - cmid) hpow_atTop
    filter_upwards [eventually_ge_atTop 1,
      hdiff_atTop.eventually_ge_atTop 2,
      hlim_ratio.eventually (ge_mem_nhds hr_gt)] with
      n hn1 hdiff2 hrat
    exact ⟨hn1, hdiff2, hrat⟩
  have hgeom_zero :
      Tendsto (fun n : ℕ ↦
        r ^ (⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ - 1) / (1 - r)) atTop (𝓝 0) := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hdiff_atTop : Tendsto (fun n : ℕ ↦ (c - cmid) * (n : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < c - cmid) hpow_atTop
    have hfl_atTop : Tendsto (fun n : ℕ ↦ ⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ - 1) atTop atTop := by
      rw [tendsto_atTop] at hdiff_atTop ⊢
      intro b
      filter_upwards [hdiff_atTop ((b + 2 : ℕ) : ℝ)] with n hn
      have hle : b + 2 ≤ ⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ := Nat.le_floor hn
      omega
    have hr_pow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    simpa [zero_div] using (hr_pow.comp hfl_atTop).div_const (1 - r)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hgeom_zero
  filter_upwards [hev_ratio] with n ⟨hn1, hdiff2, hrat⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m0 : ℕ := ⌈cmid * (n : ℝ) ^ γ⌉₊
  have hm0_ge : cmid * (n : ℝ) ^ γ ≤ (m0 : ℝ) := Nat.le_ceil _
  have hm0_pos : 1 ≤ m0 := Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < cmid * (n : ℝ) ^ γ := by positivity
    intro h0
    rw [h0] at hm0_ge
    simp at hm0_ge
    linarith)
  have hstep_le : ∀ m : ℕ, m0 ≤ m →
      negRegimeWeight σ ζ n (m + 1) ≤ r * negRegimeWeight σ ζ n m := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hm0_pos hm
    have hm_ge : cmid * (n : ℝ) ^ γ ≤ (m : ℝ) := le_trans hm0_ge (Nat.cast_le.mpr hm)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_pos : 0 < negRegimeWeight σ ζ n m := negRegimeWeight_pos hσ hζ n hm1
    rw [← div_le_iff₀ hw_pos, negRegimeWeight_succ_div hσ hζ n hm1]
    have hprod_up := (prod_one_add_div_bounds hσ hm1 n).2
    have h1 : Real.exp (1 / (m : ℝ)) ≤ Real.exp (1 / (cmid * (n : ℝ) ^ γ)) :=
      Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) hm_ge)
    have h2 : ζ / ((m : ℝ) + 1) ≤ ζ / (cmid * (n : ℝ) ^ γ) :=
      div_le_div_of_nonneg_left hζ.le (by positivity) (by linarith)
    have h3 :
        (((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ)) ^ σ ≤
          ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hσ.le
      have hrew1 : ((m : ℝ) * σ + (n : ℝ)) / ((m : ℝ) * σ) = 1 + (n : ℝ) / ((m : ℝ) * σ) := by
        have hne : (m : ℝ) * σ ≠ 0 := by positivity
        field_simp [hne]
      have hrew2 :
          (cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ) =
            1 + (n : ℝ) / (cmid * σ * (n : ℝ) ^ γ) := by
        have hne : cmid * σ * (n : ℝ) ^ γ ≠ 0 := by positivity
        field_simp [hne]
      rw [hrew1, hrew2]
      have hden_le : cmid * σ * (n : ℝ) ^ γ ≤ (m : ℝ) * σ := by
        have hmul_ge := mul_le_mul_of_nonneg_right hm_ge hσ.le
        linarith [show cmid * σ * (n : ℝ) ^ γ = cmid * (n : ℝ) ^ γ * σ by ring]
      exact add_le_add_right (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le) 1
    calc
      (ζ / ((m : ℝ) + 1)) * ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ)))
        ≤ (ζ / (cmid * (n : ℝ) ^ γ)) *
            (Real.exp (1 / (cmid * (n : ℝ) ^ γ)) *
              ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ) := by
          refine mul_le_mul h2 (hprod_up.trans (mul_le_mul h1 h3 (by positivity) (by positivity)))
            (by positivity) (by positivity)
      _ = Real.exp (1 / (cmid * (n : ℝ) ^ γ)) *
            (ζ / (cmid * (n : ℝ) ^ γ)) *
            ((cmid * σ * (n : ℝ) ^ γ + (n : ℝ)) / (cmid * σ * (n : ℝ) ^ γ)) ^ σ := by ring
      _ ≤ r := hrat
  have hgeom_bound : ∀ k : ℕ,
      negRegimeWeight σ ζ n (m0 + k) ≤ r ^ k * negRegimeWeight σ ζ n m0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        negRegimeWeight σ ζ n (m0 + (k + 1))
          = negRegimeWeight σ ζ n ((m0 + k) + 1) := by ring_nf
        _ ≤ r * negRegimeWeight σ ζ n (m0 + k) := hstep_le (m0 + k) (by omega)
        _ ≤ r * (r ^ k * negRegimeWeight σ ζ n m0) :=
            mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (k + 1) * negRegimeWeight σ ζ n m0 := by rw [pow_succ']; ring
  let d : ℕ := ⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ - 1
  have hmeas_eq :
      (tildeXMeasure α z n).real {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)} =
        ∑' m : ℕ,
          {m : ℕ | c * (n : ℝ) ^ γ ≤ (m : ℝ)}.indicator (tildeXPMF α z n) m := by
    rw [measureReal_def, tildeXMeasure_def, Measure.sum_apply _ (MeasurableSet.of_discrete)]
    have hterm : ∀ m : ℕ,
        (ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m)
            {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)} =
          ENNReal.ofReal ({k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}.indicator (tildeXPMF α z n) m) := by
      intro m
      by_cases hm : m ∈ {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
    simp_rw [hterm]
    have hsumm : Summable
        ({k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}.indicator (tildeXPMF α z n)) :=
      (hasSum_tildeXPMF hα hz hn1).summable.indicator _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun m ↦
        indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m)]
  rw [hmeas_eq]
  have hhs_w := hasSum_negRegimeWeight hα hz hn1
  have hB_pos : 0 < Real.exp (-z) * nbNormalizer α z n :=
    mul_pos (Real.exp_pos _) (nbNormalizer_pos_of_neg hα hz hn1)
  have hm0_le_sum : negRegimeWeight σ ζ n m0 ≤ Real.exp (-z) * nbNormalizer α z n := by
    rw [← hhs_w.tsum_eq]
    exact hhs_w.summable.le_tsum m0 fun k _ ↦ negRegimeWeight_nonneg hσ.le hζ.le n k
  have hshift_sum :
      (∑' m : ℕ, {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}.indicator (tildeXPMF α z n) m) ≤
        ∑' k : ℕ, tildeXPMF α z n (m0 + d + k) := by
    have hsub_set :
        {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)} ⊆ Set.range (fun k : ℕ ↦ m0 + d + k) := by
      intro m hm
      simp only [mem_ofPred_eq] at hm
      have hm0_lt : (m0 : ℝ) < cmid * (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hd_le : (d : ℝ) ≤ (c - cmid) * (n : ℝ) ^ γ - 1 := by
        have hfl : (⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ : ℝ) ≤ (c - cmid) * (n : ℝ) ^ γ :=
          Nat.floor_le (by positivity)
        have h1 : 1 ≤ ⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ := Nat.le_floor (by norm_num; linarith)
        dsimp only [d]
        rw [Nat.cast_sub h1, Nat.cast_one]
        linarith
      have hge : m0 + d ≤ m := by
        suffices hcast : ((m0 + d : ℕ) : ℝ) ≤ (m : ℝ) from Nat.cast_le.mp hcast
        push_cast
        linarith
      refine ⟨m - (m0 + d), ?_⟩
      dsimp only [m0, d] at hge ⊢
      omega
    have hsumm_full := (hasSum_tildeXPMF hα hz hn1).summable
    have hsumm_shift : Summable (fun k : ℕ ↦ tildeXPMF α z n (m0 + d + k)) := by
      rw [← _root_.summable_nat_add_iff (m0 + d)] at hsumm_full
      refine hsumm_full.congr fun k ↦ ?_
      ring_nf
    calc
      ∑' m : ℕ, {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}.indicator (tildeXPMF α z n) m
        ≤ ∑' m : ℕ, (Set.range (fun k : ℕ ↦ m0 + d + k)).indicator (tildeXPMF α z n) m := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_)
            (hsumm_full.indicator _) (hsumm_full.indicator _)
          exact indicator_le_indicator_of_subset hsub_set
            (fun k ↦ tildeXPMF_nonneg hα hz hn1 k) m
      _ = ∑' k : ℕ, tildeXPMF α z n (m0 + d + k) := by
          have hinj : Function.Injective (fun k : ℕ ↦ m0 + d + k) :=
            fun a b hab ↦ Nat.add_left_cancel hab
          have hsub_eq :
              (∑' m : ℕ, (Set.range (fun k : ℕ ↦ m0 + d + k)).indicator (tildeXPMF α z n) m) =
                ∑' y : Set.range (fun k : ℕ ↦ m0 + d + k), tildeXPMF α z n y.1 :=
            (tsum_subtype _ _).symm
          rw [hsub_eq]
          exact ((Equiv.ofInjective _ hinj).tsum_eq (fun y ↦ tildeXPMF α z n y.1)).symm
  have hgeom_hs : HasSum (fun k : ℕ ↦ r ^ (d + k)) (r ^ d / (1 - r)) := by
    have h1 := (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (r ^ d)
    rw [← div_eq_mul_inv] at h1
    exact h1.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ (pow_add r d k).symm
  have htail_le :
      (∑' k : ℕ, tildeXPMF α z n (m0 + d + k)) ≤
        (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0 * (r ^ d / (1 - r)) := by
    have hterm_le : ∀ k : ℕ,
        tildeXPMF α z n (m0 + d + k) ≤
          ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0) * r ^ (d + k) := by
      intro k
      rw [tildeXPMF_eq_negRegimeWeight_div hα hn1 (m0 + d + k)]
      have hpref_nn : 0 ≤ Real.exp z / nbNormalizer α z n :=
        div_nonneg (Real.exp_pos z).le (nbNormalizer_pos_of_neg hα hz hn1).le
      have hgb : negRegimeWeight σ ζ n (m0 + (d + k)) ≤ r ^ (d + k) * negRegimeWeight σ ζ n m0 :=
        hgeom_bound (d + k)
      have hassoc : m0 + d + k = m0 + (d + k) := by omega
      rw [hassoc]
      calc
        (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n (m0 + (d + k))
          ≤ (Real.exp z / nbNormalizer α z n) * (r ^ (d + k) * negRegimeWeight σ ζ n m0) :=
            mul_le_mul_of_nonneg_left hgb hpref_nn
        _ = ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0) * r ^ (d + k) := by
            ring
    have hsumm_lhs : Summable (fun k : ℕ ↦ tildeXPMF α z n (m0 + d + k)) := by
      have hsumm_full := (hasSum_tildeXPMF hα hz hn1).summable
      rw [← _root_.summable_nat_add_iff (m0 + d)] at hsumm_full
      refine hsumm_full.congr fun k ↦ ?_
      ring_nf
    have hrhs := hgeom_hs.mul_left ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0)
    rw [← hrhs.tsum_eq]
    exact Summable.tsum_le_tsum hterm_le hsumm_lhs hrhs.summable
  have hcomb :
      (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0 ≤ 1 := by
    have hexp_eq : Real.exp z = (Real.exp (-z))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hexp_eq, div_eq_mul_inv, ← mul_inv, mul_comm _ (negRegimeWeight σ ζ n m0),
      ← div_eq_mul_inv]
    exact (div_le_one hB_pos).mpr hm0_le_sum
  calc
    ∑' m : ℕ, {k : ℕ | c * (n : ℝ) ^ γ ≤ (k : ℝ)}.indicator (tildeXPMF α z n) m
      ≤ ∑' k : ℕ, tildeXPMF α z n (m0 + d + k) := hshift_sum
    _ ≤ (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m0 * (r ^ d / (1 - r)) := htail_le
    _ ≤ 1 * (r ^ d / (1 - r)) :=
        mul_le_mul_of_nonneg_right hcomb (div_nonneg (pow_nonneg hr_pos.le _) (by linarith))
    _ = r ^ (⌊(c - cmid) * (n : ℝ) ^ γ⌋₊ - 1) / (1 - r) := by ring

end

end Papers.arxiv_2111_02731
