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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2111_02731.GeneralizedFactorial
public import Papers.arxiv_2111_02731.PartitionFrequencies
public import Papers.arxiv_2111_02731.ScaledMittagLeffler

/-!
# Ewens–Pitman and Compound Poisson Sampling Models (`arXiv:2111.02731v1`, Sections 1–2)

This module formalizes the three partition-frequency sampling models studied by Dolera and Favaro
(`arXiv:2111.02731v1`, Sections 1–2) together with their exact latent-variable mixture
representations:

1. **Ewens–Pitman sampling model (`epSamplingProb`, `epSamplingMeasure`)**:
   for $(\alpha, \theta)$ in the positive regime $\alpha \in [0, 1),\, \theta > -\alpha$ or the
   negative regime $\alpha < 0,\, \theta = -m\alpha$ ($m \ge 1$), the partition frequency vector
   $(M_{1,n}(\alpha,\theta), \dots, M_{n,n}(\alpha,\theta))$ on `freqVecs n` has PMF
   $$n!\, \frac{\prod_{i=1}^{k-1} (\theta + i\alpha)}{(\theta + 1)_{(n-1)}}
     \prod_{i=1}^n \frac{\left(\frac{(1-\alpha)_{(i-1)}}{i!}\right)^{x_i}}{x_i!},
     \qquad k = \sum_{i=1}^n x_i.$$
2. **Log-series compound Poisson sampling model (`lsCompoundPoissonProb`)**: exact equivalence
with the Ewens sampling model ($\alpha = 0$).
3. **Negative binomial compound Poisson sampling model (`nbSamplingProb`,
`nbSamplingMeasure`)**: for $\alpha \in (0, 1),\, z > 0$ or
   $\alpha < 0,\, z < 0$, and its convergence as $\alpha \to 0$ with $z = \theta / \alpha$ to
   the log-series compound Poisson sampling model.
4. **Integral representation (`nbNormalizer_eq_integral_posStableDensity`)
   and tilted Poisson latent variable (`tildeXPMF`, `tildeXMeasure`)**:
   Favaro, Nipoti & Teh (2015, Eq. 13) and the discrete latent variable $\tilde{X}_{\alpha, z, n}$.
5. **Theorem 2 (`epSamplingProb_eq_integral_nbSamplingProb`,
   `nbSamplingProb_eq_tsum_epSamplingProb`)**: exact randomized-scale and
   randomized-parameter identities linking the Ewens–Pitman and negative binomial compound
   Poisson sampling models in both parameter regimes.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_02731

public section

/-! ### 1. Ewens–Pitman Sampling Model -/

/-- Probability mass function of the Ewens–Pitman sampling model (`main.tex`)
for partition frequency vectors $x = (x_1, \dots, x_n) \in \mathrm{freqVecs}(n)$:
$$p_{\mathrm{EP}}(\alpha, \theta, n; x) =
  \mathbf{1}_{x \in \mathrm{freqVecs}(n)}\, n!\,
  \frac{\prod_{i=1}^{k-1} (\theta + i\alpha)}{(\theta + 1)_{(n-1)}}
  \prod_{i=1}^n \frac{\left(\frac{(1-\alpha)_{(i-1)}}{i!}\right)^{x_i}}{x_i!},
  \qquad k = \sum_{i=1}^n x_i.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def epSamplingProb (α θ : ℝ) (n : ℕ) (x : Fin n → ℕ) : ℝ :=
  if x ∈ freqVecs n then
    (n.factorial : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) * epBlockWeightOne α x /
      (ascPochhammer ℝ (n - 1)).eval (θ + 1)
  else 0

lemma epSamplingProb_def (α θ : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    epSamplingProb α θ n x =
      if x ∈ freqVecs n then
        (n.factorial : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) * epBlockWeightOne α x /
          (ascPochhammer ℝ (n - 1)).eval (θ + 1)
      else 0 := rfl

lemma epSamplingProb_of_not_mem {α θ : ℝ} {n : ℕ} {x : Fin n → ℕ} (hx : x ∉ freqVecs n) :
    epSamplingProb α θ n x = 0 :=
  ite_eq_right hx

lemma blockCount_pos_of_mem_freqVecs {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ freqVecs n) : 1 ≤ blockCount x := by
  by_contra h0
  push Not at h0
  have hbc : blockCount x = 0 := Nat.lt_one_iff.mp h0
  have htot : totalSize x = 0 := by
    rw [totalSize_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hxi : x i = 0 := by
      have hle : x i ≤ blockCount x :=
        Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hxi]
  have htot_n := mem_freqVecs_iff.mp hx
  omega

lemma mul_epAscendingProd_shift {α θ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    θ * epAscendingProd α (θ + α) (k - 1) = epAscendingProd α θ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, epAscendingProd_def, Finset.prod_range_succ', Nat.cast_zero,
    zero_mul, add_zero]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast
  ring

lemma mul_ascPochhammer_shift (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    θ * (ascPochhammer ℝ (n - 1)).eval (θ + 1) = (ascPochhammer ℝ n).eval θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]

/-- Numerator-denominator identity rewriting `epSamplingProb` via $(\theta)_{(n)}$ when
$\theta \ne 0$. -/
lemma epSamplingProb_eq_div_ascPochhammer {α θ : ℝ} (hθ0 : θ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℕ} (hx : x ∈ freqVecs n) :
    epSamplingProb α θ n x =
      (n.factorial : ℝ) * epAscendingProd α θ (blockCount x) * epBlockWeightOne α x /
        (ascPochhammer ℝ n).eval θ := by
  rw [epSamplingProb, ite_eq_left hx]
  have hbc : 1 ≤ blockCount x := blockCount_pos_of_mem_freqVecs hn hx
  rw [← mul_epAscendingProd_shift hbc, ← mul_ascPochhammer_shift θ hn]
  field_simp [hθ0]

private lemma epAscendingProd_pos_of_pos {α θ : ℝ} (hα : 0 ≤ α) (hθ : -α < θ) (k : ℕ) :
    0 < epAscendingProd α (θ + α) k := by
  rw [epAscendingProd_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hi : (0 : ℝ) ≤ (i : ℝ) * α := mul_nonneg (Nat.cast_nonneg i) hα
  linarith

private lemma ascPochhammer_eval_add_one_pos {θ : ℝ} (hθ : -1 < θ) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval (θ + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    exact mul_pos ih (by linarith)

/-- Nonnegativity of `epSamplingProb` in the positive regime
$\alpha \in [0, 1),\, \theta > -\alpha$. -/
theorem epSamplingProb_nonneg_of_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    (n : ℕ) (x : Fin n → ℕ) : 0 ≤ epSamplingProb α θ n x := by
  unfold epSamplingProb
  split_ifs with hx
  · refine div_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) ?_) ?_
    · exact le_of_lt (epAscendingProd_pos_of_pos hα0 hθ _)
    · exact epBlockWeightOne_nonneg_of_le_one (le_of_lt hα1) x
    · exact le_of_lt (ascPochhammer_eval_add_one_pos (by linarith) _)
  · exact le_refl 0

/-- Nonnegativity of `epSamplingProb` in the negative regime $\alpha < 0,\, \theta = -m\alpha$
($m \ge 1$). -/
theorem epSamplingProb_nonneg_of_neg {α : ℝ} (hα : α < 0) {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    0 ≤ epSamplingProb α (-(m : ℝ) * α) n x := by
  unfold epSamplingProb
  split_ifs with hx
  · have hbc : 1 ≤ blockCount x := blockCount_pos_of_mem_freqVecs hn hx
    have hθ_ne : -(m : ℝ) * α ≠ 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hnum_eq :
        (n.factorial : ℝ) * epAscendingProd α (-(m : ℝ) * α + α) (blockCount x - 1) *
            epBlockWeightOne α x =
          ((n.factorial : ℝ) *
              (epAscendingProd α (-(m : ℝ) * α) (blockCount x) * epBlockWeightOne α x)) /
            (-(m : ℝ) * α) := by
      rw [← mul_epAscendingProd_shift hbc]
      field_simp [hθ_ne, hα.ne]
    rw [hnum_eq, div_div]
    have hnum_nonneg :
        0 ≤ (n.factorial : ℝ) *
          (epAscendingProd α (-(m : ℝ) * α) (blockCount x) * epBlockWeightOne α x) :=
      mul_nonneg (by positivity) (epAscendingProd_mul_epBlockWeightOne_nonneg_of_neg hα m x)
    have hden_pos :
        0 < -(m : ℝ) * α * (ascPochhammer ℝ (n - 1)).eval (-(m : ℝ) * α + 1) := by
      have h1 : 0 < -(m : ℝ) * α := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have h2 : 0 < (ascPochhammer ℝ (n - 1)).eval (-(m : ℝ) * α + 1) :=
        ascPochhammer_eval_add_one_pos (by linarith) _
      exact mul_pos h1 h2
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · exact le_refl 0

/-- Normalization of the Ewens–Pitman sampling model:
$\sum_{x \in \mathrm{freqVecs}(n)} p_{\mathrm{EP}}(\alpha, \theta, n; x) = 1$ for all $n \ge 1$
and all $(\alpha, \theta)$ with $(\theta + 1)_{(n-1)} \ne 0$. -/
theorem sum_freqVecs_epSamplingProb {α θ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hden : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0) :
    ∑ x ∈ freqVecs n, epSamplingProb α θ n x = 1 := by
  have hsum_num :
      ∑ x ∈ freqVecs n,
          (n.factorial : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) *
            epBlockWeightOne α x =
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
    have hne_t : ∀ t : ℝ, t ≠ 0 →
        ∑ x ∈ freqVecs n,
            (n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
              epBlockWeightOne α x =
          (ascPochhammer ℝ (n - 1)).eval (t + 1) := by
      intro t ht
      have hmul :
          t * ∑ x ∈ freqVecs n,
              (n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
                epBlockWeightOne α x =
            t * (ascPochhammer ℝ (n - 1)).eval (t + 1) := by
        rw [Finset.mul_sum]
        have hterm :
            ∑ x ∈ freqVecs n,
                t * ((n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
                  epBlockWeightOne α x) =
              (n.factorial : ℝ) * ∑ x ∈ freqVecs n,
                epAscendingProd α t (blockCount x) * epBlockWeightOne α x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hbc := blockCount_pos_of_mem_freqVecs hn hx
          calc t * ((n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
                epBlockWeightOne α x)
            _ = (n.factorial : ℝ) * ((t * epAscendingProd α (t + α) (blockCount x - 1)) *
                  epBlockWeightOne α x) := by ring
            _ = (n.factorial : ℝ) *
                  (epAscendingProd α t (blockCount x) * epBlockWeightOne α x) := by
                rw [mul_epAscendingProd_shift hbc]
        have hn_fac : (n.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [hterm, sum_freqVecs_epAscendingProd_mul_epBlockWeightOne,
          mul_div_cancel₀ _ hn_fac, mul_ascPochhammer_shift t hn]
      exact mul_left_cancel₀ ht hmul
    by_cases hθ0 : θ = 0
    · subst hθ0
      have hcont1 : Continuous (fun t : ℝ ↦
          ∑ x ∈ freqVecs n,
            (n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
              epBlockWeightOne α x) := by
        simp_rw [epAscendingProd_def]
        fun_prop
      have hcont2 : Continuous (fun t : ℝ ↦ (ascPochhammer ℝ (n - 1)).eval (t + 1)) := by
        induction (n - 1) with
        | zero =>
          simp only [ascPochhammer_zero, Polynomial.eval_one]
          exact continuous_const
        | succ m ih =>
          simp_rw [ascPochhammer_succ_eval]
          fun_prop
      have hlim1 : Tendsto (fun t : ℝ ↦
          ∑ x ∈ freqVecs n,
            (n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
              epBlockWeightOne α x)
          (nhdsWithin 0 ({0}ᶜ))
          (nhds (∑ x ∈ freqVecs n,
            (n.factorial : ℝ) * epAscendingProd α (0 + α) (blockCount x - 1) *
              epBlockWeightOne α x)) :=
        hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun t : ℝ ↦ (ascPochhammer ℝ (n - 1)).eval (t + 1))
          (nhdsWithin 0 ({0}ᶜ))
          (nhds ((ascPochhammer ℝ (n - 1)).eval (0 + 1))) :=
        hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev :
          (fun t : ℝ ↦
            ∑ x ∈ freqVecs n,
              (n.factorial : ℝ) * epAscendingProd α (t + α) (blockCount x - 1) *
                epBlockWeightOne α x)
            =ᶠ[nhdsWithin 0 ({0}ᶜ)]
          (fun t : ℝ ↦ (ascPochhammer ℝ (n - 1)).eval (t + 1)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hne_t t ht
      exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
    · exact hne_t θ hθ0
  calc ∑ x ∈ freqVecs n, epSamplingProb α θ n x
    _ = ∑ x ∈ freqVecs n,
          (n.factorial : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) *
            epBlockWeightOne α x / (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [epSamplingProb, ite_eq_left hx]
    _ = (∑ x ∈ freqVecs n,
          (n.factorial : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) *
            epBlockWeightOne α x) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) :=
        (Finset.sum_div _ _ _).symm
    _ = (ascPochhammer ℝ (n - 1)).eval (θ + 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
        rw [hsum_num]
    _ = 1 := div_self hden

/-- Discrete probability measure of the Ewens–Pitman sampling model on `Fin n → ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def epSamplingMeasure (α θ : ℝ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.sum fun x : Fin n → ℕ ↦
    ENNReal.ofReal (epSamplingProb α θ n x) • Measure.dirac x

lemma epSamplingMeasure_def (α θ : ℝ) (n : ℕ) :
    epSamplingMeasure α θ n =
      Measure.sum fun x : Fin n → ℕ ↦
        ENNReal.ofReal (epSamplingProb α θ n x) • Measure.dirac x := rfl

lemma epSamplingMeasure_singleton (α θ : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    epSamplingMeasure α θ n {x} = ENNReal.ofReal (epSamplingProb α θ n x) := by
  classical
  rw [epSamplingMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem isProbabilityMeasure_epSamplingMeasure {α θ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hnonneg : ∀ x : Fin n → ℕ, 0 ≤ epSamplingProb α θ n x)
    (hden : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0) :
    IsProbabilityMeasure (epSamplingMeasure α θ n) where
  measure_univ := by
    rw [epSamplingMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have htsum : ∑' x : Fin n → ℕ, ENNReal.ofReal (epSamplingProb α θ n x) =
        ∑ x ∈ freqVecs n, ENNReal.ofReal (epSamplingProb α θ n x) := by
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [epSamplingProb_of_not_mem hx, ENNReal.ofReal_zero]
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x),
      sum_freqVecs_epSamplingProb hn hden, ENNReal.ofReal_one]

/-! ### 2. Log-Series Compound Poisson Sampling Model -/

/-- Probability mass function of the log-series compound Poisson sampling model
(`main.tex`):
$$p_{\mathrm{LS}}(\theta, n; x) =
  \mathbf{1}_{x \in \mathrm{freqVecs}(n)}\, \frac{n!}{(\theta)_{(n)}}
  \prod_{i=1}^n \frac{\left(\frac{\theta}{i}\right)^{x_i}}{x_i!}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def lsCompoundPoissonProb (θ : ℝ) (n : ℕ) (x : Fin n → ℕ) : ℝ :=
  if x ∈ freqVecs n then
    ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval θ) *
      ∏ i : Fin n, ((θ / ((i.val + 1 : ℕ) : ℝ)) ^ (x i) / ((x i).factorial : ℝ))
  else 0

lemma lsCompoundPoissonProb_def (θ : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    lsCompoundPoissonProb θ n x =
      if x ∈ freqVecs n then
        ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval θ) *
          ∏ i : Fin n, ((θ / ((i.val + 1 : ℕ) : ℝ)) ^ (x i) / ((x i).factorial : ℝ))
      else 0 := rfl

/-- Exact equivalence between the log-series compound Poisson sampling model and the Ewens
sampling model ($\alpha = 0$ in Eq. (1))
for all $\theta > 0$ and $n \ge 1$. -/
theorem lsCompoundPoissonProb_eq_epSamplingProb_zero {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ) :
    lsCompoundPoissonProb θ n x = epSamplingProb 0 θ n x := by
  by_cases hx : x ∈ freqVecs n
  · rw [lsCompoundPoissonProb, ite_eq_left hx,
      epSamplingProb_eq_div_ascPochhammer hθ.ne' hn hx, epAscendingProd_zero,
      epBlockWeightOne_zero, blockCount_def, ← Finset.prod_pow_eq_pow_sum]
    have hprod :
        ∏ i : Fin n, ((θ / ((i.val + 1 : ℕ) : ℝ)) ^ (x i) / ((x i).factorial : ℝ)) =
          (∏ i : Fin n, θ ^ (x i)) *
            ∏ i : Fin n, (1 / ((i.val + 1 : ℕ) : ℝ)) ^ (x i) / ((x i).factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [div_eq_mul_inv (θ : ℝ), one_div, mul_pow]
      ring
    rw [hprod]
    ring
  · rw [lsCompoundPoissonProb, ite_eq_right hx, epSamplingProb_of_not_mem hx]

/-! ### 3. Negative Binomial Compound Poisson Sampling Model -/

/-- Normalizing polynomial $B_n(\alpha, z) = \sum_{j=0}^n \mathscr{C}(n, j; \alpha) z^j$
(equal to $\sum_{j=1}^n \mathscr{C}(n, j; \alpha) z^j$ for $n \ge 1$). -/
@[expose, nolint defsWithUnderscore] noncomputable def nbNormalizer (α z : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * z ^ j

lemma nbNormalizer_def (α z : ℝ) (n : ℕ) :
    nbNormalizer α z n = ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * z ^ j := rfl

lemma nbNormalizer_eq_sum_Icc {α z : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    nbNormalizer α z n = ∑ j ∈ Finset.Icc 1 n, genFactCoeff n j α * z ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold nbNormalizer
  rw [Finset.sum_range_succ', genFactCoeff_succ_zero, zero_mul, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc]
    have hjm := Finset.mem_range.mp hj
    exact ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjm := (Finset.mem_Icc.mp hj).2
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rfl

/-- Positivity of `nbNormalizer α z n` in the positive regime
$\alpha \in (0, 1),\, z > 0,\, n \ge 1$. -/
theorem nbNormalizer_pos_of_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < nbNormalizer α z n := by
  rw [nbNormalizer_eq_sum_Icc hn]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
  · exact mul_nonneg (genFactCoeff_nonneg_of_mem_Ioo n j (le_of_lt hα0) (le_of_lt hα1))
      (pow_nonneg (le_of_lt hz) j)
  · exact mul_pos (genFactCoeff_pos_of_mem_Ioo hα0 hα1 le_rfl hn) (pow_pos hz 1)

/-- Positivity of `nbNormalizer α z n` in the negative regime $\alpha < 0,\, z < 0,\, n \ge 1$. -/
theorem nbNormalizer_pos_of_neg {α z : ℝ} (hα : α < 0) (hz : z < 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < nbNormalizer α z n := by
  rw [nbNormalizer_eq_sum_Icc hn]
  refine Finset.sum_pos' (fun j _ ↦
      genFactCoeff_mul_pow_nonneg_of_neg n j (le_of_lt hα) (le_of_lt hz))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩,
      genFactCoeff_mul_pow_pos_of_neg hα hz le_rfl hn⟩

/-- Probability mass function of the negative binomial compound Poisson sampling model
(`main.tex`):
$$p_{\mathrm{NB}}(\alpha, z, n; x) =
  \mathbf{1}_{x \in \mathrm{freqVecs}(n)}\,
  \frac{n!}{\sum_{j=0}^n \mathscr{C}(n, j; \alpha) z^j}
  \prod_{i=1}^n \frac{\left(\frac{\alpha (1-\alpha)_{(i-1)}}{i!} z\right)^{x_i}}{x_i!}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def nbSamplingProb (α z : ℝ) (n : ℕ) (x : Fin n → ℕ) : ℝ :=
  if x ∈ freqVecs n then
    ((n.factorial : ℝ) / nbNormalizer α z n) * (z ^ (blockCount x) * epBlockWeight α x)
  else 0

lemma nbSamplingProb_def (α z : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    nbSamplingProb α z n x =
      if x ∈ freqVecs n then
        ((n.factorial : ℝ) / nbNormalizer α z n) * (z ^ (blockCount x) * epBlockWeight α x)
      else 0 := rfl

lemma nbSamplingProb_of_not_mem {α z : ℝ} {n : ℕ} {x : Fin n → ℕ} (hx : x ∉ freqVecs n) :
    nbSamplingProb α z n x = 0 :=
  ite_eq_right hx

/-- Nonnegativity of `nbSamplingProb` in the positive regime
$\alpha \in (0, 1),\, z > 0,\, n \ge 1$. -/
theorem nbSamplingProb_nonneg_of_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    0 ≤ nbSamplingProb α z n x := by
  unfold nbSamplingProb
  split_ifs with hx
  · exact mul_nonneg (div_nonneg (by positivity) (le_of_lt (nbNormalizer_pos_of_pos hα0 hα1 hz hn)))
      (mul_nonneg (pow_nonneg (le_of_lt hz) _)
        (epBlockWeight_nonneg_of_mem_Ioo (le_of_lt hα0) (le_of_lt hα1) x))
  · exact le_refl 0

/-- Nonnegativity of `nbSamplingProb` in the negative regime $\alpha < 0,\, z < 0,\, n \ge 1$. -/
theorem nbSamplingProb_nonneg_of_neg {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    0 ≤ nbSamplingProb α z n x := by
  unfold nbSamplingProb
  split_ifs with hx
  · exact mul_nonneg (div_nonneg (by positivity) (le_of_lt (nbNormalizer_pos_of_neg hα hz hn)))
      (mul_epBlockWeight_nonneg_of_neg (le_of_lt hα) (le_of_lt hz) x)
  · exact le_refl 0

lemma sum_freqVecs_pow_mul_epBlockWeight (α z : ℝ) (n : ℕ) :
    ∑ x ∈ freqVecs n, z ^ (blockCount x) * epBlockWeight α x =
      nbNormalizer α z n / (n.factorial : ℝ) := by
  rw [sum_freqVecs_eq_sum_range, nbNormalizer, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (genFactCoeff _ _ _), mul_div_assoc, ← sum_freqVecsWithBlocks_eq_genFactCoeff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hbc : blockCount x = k := (mem_freqVecsWithBlocks_iff.mp hx).2
  rw [hbc]

/-- Normalization of `nbSamplingProb`:
$\sum_{x \in \mathrm{freqVecs}(n)} p_{\mathrm{NB}}(\alpha, z, n; x) = 1$
whenever $B_n(\alpha, z) \ne 0$. -/
theorem sum_freqVecs_nbSamplingProb {α z : ℝ} {n : ℕ} (hB : nbNormalizer α z n ≠ 0) :
    ∑ x ∈ freqVecs n, nbSamplingProb α z n x = 1 := by
  calc ∑ x ∈ freqVecs n, nbSamplingProb α z n x
    _ = ∑ x ∈ freqVecs n,
          ((n.factorial : ℝ) / nbNormalizer α z n) *
            (z ^ (blockCount x) * epBlockWeight α x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [nbSamplingProb, ite_eq_left hx]
    _ = ((n.factorial : ℝ) / nbNormalizer α z n) *
          ∑ x ∈ freqVecs n, z ^ (blockCount x) * epBlockWeight α x := (Finset.mul_sum _ _ _).symm
    _ = ((n.factorial : ℝ) / nbNormalizer α z n) * (nbNormalizer α z n / (n.factorial : ℝ)) := by
        rw [sum_freqVecs_pow_mul_epBlockWeight]
    _ = 1 := by
        have hn_fac : (n.factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hB, hn_fac]

/-- Discrete probability measure of the negative binomial compound Poisson sampling model on
`Fin n → ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nbSamplingMeasure (α z : ℝ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.sum fun x : Fin n → ℕ ↦
    ENNReal.ofReal (nbSamplingProb α z n x) • Measure.dirac x

lemma nbSamplingMeasure_def (α z : ℝ) (n : ℕ) :
    nbSamplingMeasure α z n =
      Measure.sum fun x : Fin n → ℕ ↦
        ENNReal.ofReal (nbSamplingProb α z n x) • Measure.dirac x := rfl

lemma nbSamplingMeasure_singleton (α z : ℝ) (n : ℕ) (x : Fin n → ℕ) :
    nbSamplingMeasure α z n {x} = ENNReal.ofReal (nbSamplingProb α z n x) := by
  classical
  rw [nbSamplingMeasure, Measure.sum_apply _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem isProbabilityMeasure_nbSamplingMeasure {α z : ℝ} {n : ℕ}
    (hnonneg : ∀ x : Fin n → ℕ, 0 ≤ nbSamplingProb α z n x)
    (hB : nbNormalizer α z n ≠ 0) :
    IsProbabilityMeasure (nbSamplingMeasure α z n) where
  measure_univ := by
    rw [nbSamplingMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have htsum : ∑' x : Fin n → ℕ, ENNReal.ofReal (nbSamplingProb α z n x) =
        ∑ x ∈ freqVecs n, ENNReal.ofReal (nbSamplingProb α z n x) := by
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [nbSamplingProb_of_not_mem hx, ENNReal.ofReal_zero]
    rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x),
      sum_freqVecs_nbSamplingProb hB, ENNReal.ofReal_one]

private lemma continuous_epBlockWeightOne {n : ℕ} (x : Fin n → ℕ) :
    Continuous (fun α : ℝ ↦ epBlockWeightOne α x) := by
  simp_rw [epBlockWeightOne_def]
  have hterm (i : Fin n) :
      Continuous (fun α : ℝ ↦
        (((ascPochhammer ℝ i.val).eval (1 - α) / (((i.val + 1).factorial : ℝ))) ^ (x i)) /
          ((x i).factorial : ℝ)) := by
    have hp : Continuous (fun α : ℝ ↦ (ascPochhammer ℝ i.val).eval (1 - α)) := by
      induction i.val with
      | zero =>
        simp only [ascPochhammer_zero, Polynomial.eval_one]
        exact continuous_const
      | succ m ih =>
        simp_rw [ascPochhammer_succ_eval]
        exact ih.mul (by fun_prop)
    exact ((hp.div_const _).pow _).div_const _
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hterm i).mul ih

/-- Convergence of the negative binomial compound Poisson sampling model to the log-series
compound Poisson sampling model as $\alpha \to 0$ with $z = \theta / \alpha$ (`main.tex`,
Section 2.1): for $\theta > 0$ and $n \ge 1$,
$$\lim_{\alpha \to 0,\, \alpha \ne 0} p_{\mathrm{NB}}(\alpha, \theta / \alpha, n; x) =
  p_{\mathrm{LS}}(\theta, n; x).$$ -/
theorem tendsto_nbSamplingProb_zero {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℕ) :
    Tendsto (fun α : ℝ ↦ nbSamplingProb α (θ / α) n x)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (lsCompoundPoissonProb θ n x)) := by
  by_cases hx : x ∈ freqVecs n
  · have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    let numFn : ℝ → ℝ := fun α ↦ θ ^ (blockCount x) * epBlockWeightOne α x
    let denFn : ℝ → ℝ := fun α ↦ ∑ y ∈ freqVecs n, θ ^ (blockCount y) * epBlockWeightOne α y
    have hev :
        (fun α : ℝ ↦ nbSamplingProb α (θ / α) n x) =ᶠ[nhdsWithin 0 ({0}ᶜ)]
          fun α : ℝ ↦ numFn α / denFn α := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hα0 : α ≠ 0 := hα
      rw [nbSamplingProb, ite_eq_left hx]
      have hnum : (θ / α) ^ (blockCount x) * epBlockWeight α x = numFn α := by
        dsimp only [numFn]
        rw [epBlockWeight_eq_pow_mul_epBlockWeightOne, div_pow, div_mul_eq_mul_div,
          ← mul_assoc, mul_comm (θ ^ _), mul_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hα0)]
      have hden : nbNormalizer α (θ / α) n = (n.factorial : ℝ) * denFn α := by
        have hsum := sum_freqVecs_pow_mul_epBlockWeight α (θ / α) n
        rw [eq_div_iff hn_fac, mul_comm _ (n.factorial : ℝ)] at hsum
        conv_lhs => rw [← hsum]
        dsimp only [denFn]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [epBlockWeight_eq_pow_mul_epBlockWeightOne, div_pow, div_mul_eq_mul_div,
          ← mul_assoc, mul_comm (θ ^ _), mul_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hα0)]
      rw [hnum, hden]
      dsimp only [numFn, denFn]
      field_simp [hn_fac]
    have hcont_num : Continuous numFn :=
      continuous_const.mul (continuous_epBlockWeightOne x)
    have hcont_den : Continuous denFn := by
      dsimp only [denFn]
      induction (freqVecs n) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | insert y s hy ih =>
        simp_rw [Finset.sum_insert hy]
        exact (continuous_const.mul (continuous_epBlockWeightOne y)).add ih
    have hden0 : denFn 0 = (ascPochhammer ℝ n).eval θ / (n.factorial : ℝ) := by
      dsimp only [denFn]
      have h0 := sum_freqVecs_epAscendingProd_mul_epBlockWeightOne n 0 θ
      simpa only [epAscendingProd_zero] using h0
    have hden0_ne : denFn 0 ≠ 0 := by
      rw [hden0]
      have hp : 0 < (ascPochhammer ℝ n).eval θ := by
        have h1 := ascPochhammer_eval_add_one_pos (θ := θ - 1) (by linarith) n
        simpa only [sub_add_cancel] using h1
      exact div_ne_zero hp.ne' hn_fac
    have hlim : Tendsto (fun α : ℝ ↦ numFn α / denFn α)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (numFn 0 / denFn 0)) :=
      (hcont_num.continuousAt.div hcont_den.continuousAt hden0_ne).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_eq : numFn 0 / denFn 0 = lsCompoundPoissonProb θ n x := by
      rw [lsCompoundPoissonProb_eq_epSamplingProb_zero hθ hn x,
        epSamplingProb_eq_div_ascPochhammer hθ.ne' hn hx, epAscendingProd_zero, hden0]
      dsimp only [numFn]
      field_simp [hn_fac, (ascPochhammer_eval_add_one_pos (θ := θ - 1) (by linarith) n).ne']
    rw [hlim_eq] at hlim
    exact hlim.congr' hev.symm
  · rw [lsCompoundPoissonProb, ite_eq_right hx]
    have hev : (fun α : ℝ ↦ nbSamplingProb α (θ / α) n x) =ᶠ[nhdsWithin 0 ({0}ᶜ)] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with α _
      exact nbSamplingProb_of_not_mem hx
    exact tendsto_const_nhds.congr' hev.symm

/-! ### 4. Integral Representation and Tilted Poisson Latent Variable -/

private lemma hasDerivAt_exp_neg_rpow_mul_rpow {α p u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ α)) * t ^ p)
      ((-α * (u ^ (α - 1) * u ^ p) + p * u ^ (p - 1)) * Real.exp (-(u ^ α))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ α)))
      (Real.exp (-(u ^ α)) * (-(α * u ^ (α - 1)))) u :=
    ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).neg).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  convert h1.mul h2 using 1
  ring

private lemma iteratedDeriv_exp_neg_rpow_eq_sum {α : ℝ} (n : ℕ) {u : ℝ} (hu : 0 < u) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ α))) u =
      (-1 : ℝ) ^ n * Real.exp (-(u ^ α)) *
        ∑ j ∈ Finset.range (n + 1),
          genFactCoeff n j α * u ^ ((j : ℝ) * α - (n : ℝ)) := by
  induction n generalizing u with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton, genFactCoeff_zero_zero, Nat.cast_zero, zero_mul, sub_self,
      Real.rpow_zero, mul_one]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(t ^ α))) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (-1 : ℝ) ^ n *
          ∑ j ∈ Finset.range (n + 1),
            genFactCoeff n j α * (Real.exp (-(t ^ α)) * t ^ ((j : ℝ) * α - (n : ℝ))) := by
      filter_upwards [eventually_gt_nhds hu] with t ht
      rw [ih ht, mul_assoc, Finset.mul_sum]
      simp_rw [mul_left_comm (Real.exp (-t ^ α))]
    rw [hev.deriv_eq]
    have hderiv_sum :
        HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ n *
            ∑ j ∈ Finset.range (n + 1),
              genFactCoeff n j α * (Real.exp (-(t ^ α)) * t ^ ((j : ℝ) * α - (n : ℝ))))
          ((-1 : ℝ) ^ n *
            ∑ j ∈ Finset.range (n + 1),
              genFactCoeff n j α *
                ((-α * (u ^ (α - 1) * u ^ ((j : ℝ) * α - (n : ℝ))) +
                  ((j : ℝ) * α - (n : ℝ)) * u ^ (((j : ℝ) * α - (n : ℝ)) - 1)) *
                  Real.exp (-(u ^ α)))) u := by
      convert HasDerivAt.const_mul ((-1 : ℝ) ^ n)
        (HasDerivAt.sum (u := Finset.range (n + 1)) fun j _ ↦
          (hasDerivAt_exp_neg_rpow_mul_rpow hu).const_mul (genFactCoeff n j α)) using 1
      ext t
      simp
    rw [hderiv_sum.deriv]
    have hterm_rewrite :
        ∑ j ∈ Finset.range (n + 1),
          genFactCoeff n j α *
            ((-α * (u ^ (α - 1) * u ^ ((j : ℝ) * α - (n : ℝ))) +
              ((j : ℝ) * α - (n : ℝ)) * u ^ (((j : ℝ) * α - (n : ℝ)) - 1)) *
              Real.exp (-(u ^ α))) =
        (-1 : ℝ) * Real.exp (-(u ^ α)) *
          ((∑ j ∈ Finset.range (n + 1),
              (α * genFactCoeff n j α) * u ^ (((j + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ))) +
            (∑ j ∈ Finset.range (n + 1),
              (((n : ℝ) - (j : ℝ) * α) * genFactCoeff n j α) *
                u ^ ((j : ℝ) * α - ((n + 1 : ℕ) : ℝ)))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp1 : u ^ (α - 1) * u ^ ((j : ℝ) * α - (n : ℝ)) =
          u ^ (((j + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hu]
        congr 1
        push_cast
        ring
      have hp2 : u ^ (((j : ℝ) * α - (n : ℝ)) - 1) =
          u ^ ((j : ℝ) * α - ((n + 1 : ℕ) : ℝ)) := by
        congr 1
        push_cast
        ring
      rw [hp1, hp2]
      ring
    rw [hterm_rewrite]
    have hsplit_sums :
        (∑ j ∈ Finset.range (n + 1),
            (α * genFactCoeff n j α) * u ^ (((j + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.range (n + 1),
            (((n : ℝ) - (j : ℝ) * α) * genFactCoeff n j α) *
              u ^ ((j : ℝ) * α - ((n + 1 : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range (n + 2),
          genFactCoeff (n + 1) j α * u ^ ((j : ℝ) * α - ((n + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ']
      simp only [genFactCoeff_succ_zero, Nat.cast_zero, zero_mul, sub_zero, zero_sub]
      have hmid :
          ∑ k ∈ Finset.range n,
              genFactCoeff (n + 1) (k + 1) α * u ^ (((k + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ)) =
            (∑ k ∈ Finset.range n,
                (α * genFactCoeff n k α) * u ^ (((k + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ))) +
              (∑ k ∈ Finset.range n,
                (((n : ℝ) - ((k + 1 : ℕ) : ℝ) * α) * genFactCoeff n (k + 1) α) *
                  u ^ (((k + 1 : ℕ) : ℝ) * α - ((n + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [genFactCoeff_succ_succ]
        ring
      rw [hmid, genFactCoeff_self (n + 1) α, genFactCoeff_self n α, pow_succ']
      cases n with
      | zero => simp
      | succ m =>
        simp only [genFactCoeff_succ_zero, mul_zero, zero_mul, add_zero]
        ring
    rw [hsplit_sums, pow_succ]
    ring

/-- Integral representation of the NB-CPSM normalizing polynomial (`main.tex`, Favaro, Nipoti &
Teh 2015, Eq. 13): for $\alpha \in (0, 1)$, $z > 0$,
and $n \in \mathbb{N}$,
$$\sum_{j=0}^n \mathscr{C}(n, j; \alpha)\, z^j =
  e^z z^{n/\alpha} \int_0^\infty y^n e^{-y z^{1/\alpha}} f_\alpha(y)\, dy.$$ -/
theorem nbNormalizer_eq_integral_posStableDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (n : ℕ) :
    nbNormalizer α z n =
      Real.exp z * z ^ ((n : ℝ) / α) *
        ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y := by
  let u : ℝ := z ^ (1 / α)
  have hu : 0 < u := Real.rpow_pos_of_pos hz _
  have hu_pow_α : u ^ α = z := by
    dsimp only [u]
    rw [← Real.rpow_mul (le_of_lt hz), one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hu_pow_n : u ^ (n : ℝ) = z ^ ((n : ℝ) / α) := by
    dsimp only [u]
    rw [← Real.rpow_mul (le_of_lt hz), one_div_mul_eq_div]
  have hid1 := iteratedDeriv_exp_neg_rpow_eq_sum (α := α) n hu
  have hid2 := iteratedDeriv_exp_neg_rpow_eq_integral_posStableDensity hα0 hα1 hu n
  have heq :
      Real.exp (-(u ^ α)) *
          ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * u ^ ((j : ℝ) * α - (n : ℝ)) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(u * y)) * posStableDensity α y := by
    have hsign : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hmul := congrArg (fun t : ℝ ↦ (-1 : ℝ) ^ n * t) (hid1.symm.trans hid2)
    have hmul' :
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (Real.exp (-(u ^ α)) *
              ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * u ^ ((j : ℝ) * α - (n : ℝ))) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(u * y)) * posStableDensity α y := by
      linear_combination hmul
    rw [hsign, one_mul, one_mul] at hmul'
    exact hmul'
  have hsum_eq :
      ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * u ^ ((j : ℝ) * α - (n : ℝ)) =
        z ^ (-((n : ℝ) / α)) * nbNormalizer α z n := by
    unfold nbNormalizer
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : u ^ ((j : ℝ) * α - (n : ℝ)) = z ^ (-((n : ℝ) / α)) * z ^ j := by
      rw [sub_eq_add_neg, Real.rpow_add hu, mul_comm (j : ℝ) α, Real.rpow_mul (le_of_lt hu),
        hu_pow_α, Real.rpow_natCast, Real.rpow_neg (le_of_lt hu), hu_pow_n,
        Real.rpow_neg (le_of_lt hz), mul_comm]
    rw [hpow]
    ring
  rw [hsum_eq, hu_pow_α] at heq
  calc nbNormalizer α z n
    _ = Real.exp z * z ^ ((n : ℝ) / α) *
          (Real.exp (-z) * (z ^ (-((n : ℝ) / α)) * nbNormalizer α z n)) := by
        rw [Real.exp_neg, Real.rpow_neg (le_of_lt hz)]
        field_simp [Real.exp_ne_zero z, (Real.rpow_pos_of_pos hz ((n : ℝ) / α)).ne']
    _ = Real.exp z * z ^ ((n : ℝ) / α) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ n * Real.exp (-(u * y)) * posStableDensity α y := by
        rw [heq]
    _ = Real.exp z * z ^ ((n : ℝ) / α) *
          ∫ y in Set.Ioi (0 : ℝ),
            y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        dsimp only [u]
        ring_nf

/-- Probability mass function of the tilted Poisson latent random variable
$\tilde{X}_{\alpha, z, n}$ on $\mathbb{N}$ (`main.tex`): for $\alpha < 0$,
$z < 0$, $n \ge 1$, and $m \ge 1$,
$$\mathbb{P}(\tilde{X}_{\alpha, z, n} = m) =
  \frac{1}{\sum_{j=1}^n \mathscr{C}(n, j; \alpha) z^j}\,
  \frac{e^z (-z)^m}{m!}\, \frac{\Gamma(-m\alpha + n)}{\Gamma(-m\alpha)},$$
and $0$ for $m = 0$. -/
@[expose, nolint defsWithUnderscore] noncomputable def tildeXPMF (α z : ℝ) (n m : ℕ) : ℝ :=
  if 1 ≤ m then
    (nbNormalizer α z n)⁻¹ * (Real.exp z * ((-z) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α)))
  else 0

lemma tildeXPMF_def (α z : ℝ) (n m : ℕ) :
    tildeXPMF α z n m =
      if 1 ≤ m then
        (nbNormalizer α z n)⁻¹ * (Real.exp z * ((-z) ^ m / (m.factorial : ℝ)) *
          (Real.Gamma (-(m : ℝ) * α + (n : ℝ)) / Real.Gamma (-(m : ℝ) * α)))
      else 0 := rfl

lemma tildeXPMF_zero (α z : ℝ) (n : ℕ) : tildeXPMF α z n 0 = 0 := by
  simp [tildeXPMF]

lemma gamma_add_nat_div_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + (n : ℝ)) / Real.Gamma s = (ascPochhammer ℝ n).eval s := by
  have hgamma_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [div_eq_iff hgamma_ne]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn : 0 < s + (n : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hsn.ne', ih,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    ring

lemma tildeXPMF_eq_ascPochhammer {α z : ℝ} (hα : α < 0) (m n : ℕ) (hn : 1 ≤ n) :
    tildeXPMF α z n m =
      (nbNormalizer α z n)⁻¹ * (Real.exp z * ((-z) ^ m / (m.factorial : ℝ)) *
        (ascPochhammer ℝ n).eval ((m : ℝ) * (-α))) := by
  by_cases hm : 1 ≤ m
  · rw [tildeXPMF, ite_eq_left hm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs : 0 < -(m : ℝ) * α := by nlinarith
    rw [gamma_add_nat_div_gamma hs n]
    congr 3
    ring_nf
  · have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [tildeXPMF, ascPochhammer_succ_left]

theorem tildeXPMF_nonneg {α z : ℝ} (hα : α < 0) (hz : z < 0) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ tildeXPMF α z n m := by
  rw [tildeXPMF_eq_ascPochhammer hα m n hn]
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt (nbNormalizer_pos_of_neg hα hz hn))) ?_
  have hexp_pow : 0 ≤ Real.exp z * ((-z) ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos z).le (div_nonneg (pow_nonneg (by linarith) m) (by positivity))
  refine mul_nonneg hexp_pow ?_
  have hs : 0 ≤ (m : ℝ) * (-α) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hpoch_nonneg : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval ((m : ℝ) * (-α)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by positivity)
  exact hpoch_nonneg n

theorem hasSum_tildeXPMF {α z : ℝ} (hα : α < 0) (hz : z < 0) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (tildeXPMF α z n) 1 := by
  have hfun : tildeXPMF α z n =
      fun m : ℕ ↦ (nbNormalizer α z n)⁻¹ *
        (Real.exp (-(-z)) * ((-z) ^ m / (m.factorial : ℝ)) *
          (ascPochhammer ℝ n).eval ((m : ℝ) * (-α))) := by
    ext m
    rw [tildeXPMF_eq_ascPochhammer hα m n hn, neg_neg]
  rw [hfun]
  simp only [neg_neg]
  have hs := (hasSum_genFactCoeff_neg_poisson n (-α) (-z)).mul_left (nbNormalizer α z n)⁻¹
  simp only [neg_neg] at hs
  have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_neg hα hz hn).ne'
  have hnorm : (nbNormalizer α z n)⁻¹ * nbNormalizer α z n = 1 := inv_mul_cancel₀ hB_ne
  rwa [← nbNormalizer, hnorm] at hs

/-- Discrete probability measure of the tilted Poisson latent random variable
$\tilde{X}_{\alpha, z, n}$ on $\mathbb{N}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tildeXMeasure (α z : ℝ) (n : ℕ) : Measure ℕ :=
  Measure.sum fun m : ℕ ↦ ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m

lemma tildeXMeasure_def (α z : ℝ) (n : ℕ) :
    tildeXMeasure α z n =
      Measure.sum fun m : ℕ ↦ ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m := rfl

theorem isProbabilityMeasure_tildeXMeasure {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (tildeXMeasure α z n) where
  measure_univ := by
    rw [tildeXMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have hhs := hasSum_tildeXPMF hα hz hn
    rw [← ENNReal.ofReal_tsum_of_nonneg (tildeXPMF_nonneg hα hz hn) hhs.summable,
      hhs.tsum_eq, ENNReal.ofReal_one]

/-! ### 5. Theorem 2: Exact Mixture Identities Between EP-SM and NB-CPSM -/

private lemma integrableOn_rpow_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * z ^ (s - 1)) (Set.Ioi (0 : ℝ)) := by
  have hg := Real.GammaIntegral_convergent hs
  exact hg.congr_fun (fun z _ ↦ by simp [mul_comm]) measurableSet_Ioi

/-- **Theorem 2 (i)** (`main.tex`): for $\alpha \in (0, 1)$, $\theta > -\alpha$,
and $n \ge 1$, the Ewens–Pitman partition frequency vector $(M_{1,n}(\alpha,\theta), \dots,
M_{n,n}(\alpha,\theta))$ has the same distribution as $(M_1(\alpha, \bar{X}_{\alpha,\theta,n}, n),
\dots, M_n(\alpha, \bar{X}_{\alpha,\theta,n}, n))$ where $\bar{X}_{\alpha,\theta,n} \sim
\mathrm{barXMeasure}(\alpha, \theta, n)$. -/
theorem epSamplingProb_eq_integral_nbSamplingProb {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    epSamplingProb α θ n x =
      ∫ z in Set.Ioi (0 : ℝ), nbSamplingProb α z n x * barXPDFReal α θ n z := by
  by_cases hx : x ∈ freqVecs n
  · set k : ℕ := blockCount x
    have hk1 : 1 ≤ k := blockCount_pos_of_mem_freqVecs hn hx
    have hα_ne : α ≠ 0 := hα0.ne'
    have hθ_add_pos : 0 < θ + α := by linarith
    have hθn_pos : 0 < θ + (n : ℝ) := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hs_pos : 0 < θ / α + (k : ℝ) := by
      have h1 : 0 < (θ + α) / α := div_pos hθ_add_pos hα0
      have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    let C : ℝ := ((n.factorial : ℝ) * Real.Gamma (θ + 1) /
        (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
      epBlockWeightOne α x * α ^ k
    have hpt :
        EqOn (fun z : ℝ ↦ nbSamplingProb α z n x * barXPDFReal α θ n z)
          (fun z : ℝ ↦ C * (Real.exp (-z) * z ^ (θ / α + (k : ℝ) - 1)))
          (Set.Ioi (0 : ℝ)) := by
      intro z hz
      dsimp only
      have hz0 : 0 < z := hz
      have hB_pos : 0 < nbNormalizer α z n := nbNormalizer_pos_of_pos hα0 hα1 hz0 hn
      rw [nbNormalizer_eq_integral_posStableDensity hα0 hα1 hz0 n] at hB_pos
      have hI_pos :
          0 < ∫ y in Set.Ioi (0 : ℝ),
            y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y :=
        pos_of_mul_pos_right hB_pos (by positivity)
      unfold nbSamplingProb
      rw [ite_eq_left hx, barXPDFReal_of_pos α θ n hz0,
        nbNormalizer_eq_integral_posStableDensity hα0 hα1 hz0 n,
        epBlockWeight_eq_pow_mul_epBlockWeightOne]
      change (((n.factorial : ℝ) /
            (Real.exp z * z ^ ((n : ℝ) / α) *
              ∫ y in Set.Ioi (0 : ℝ),
                y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y)) *
          (z ^ k * (α ^ k * epBlockWeightOne α x))) *
        ((Real.Gamma (θ + 1) / (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
          z ^ ((θ + (n : ℝ)) / α - 1) *
          ∫ y in Set.Ioi (0 : ℝ),
            y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) =
        C * (Real.exp (-z) * z ^ (θ / α + (k : ℝ) - 1))
      have hz_pow_eq :
          z ^ k * z ^ ((θ + (n : ℝ)) / α - 1) / z ^ ((n : ℝ) / α) =
            z ^ (θ / α + (k : ℝ) - 1) := by
        rw [← Real.rpow_natCast z k, ← Real.rpow_add hz0, ← Real.rpow_sub hz0]
        congr 1
        have hdiv : (θ + (n : ℝ)) / α = θ / α + (n : ℝ) / α := add_div _ _ _
        linarith
      have hI_ne := hI_pos.ne'
      have hexp_ne := Real.exp_ne_zero z
      have hzn_ne := (Real.rpow_pos_of_pos hz0 ((n : ℝ) / α)).ne'
      have hΓ1_ne := (Real.Gamma_pos_of_pos hθn_pos).ne'
      have hΓ2_ne := (Real.Gamma_pos_of_pos (by
        have h1 : 0 < (θ + α) / α := div_pos hθ_add_pos hα0
        have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
        linarith)).ne'
      dsimp only [C]
      rw [Real.exp_neg, ← hz_pow_eq]
      have hI_symm :
          (∫ y in Set.Ioi (0 : ℝ),
            y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y) =
          ∫ y in Set.Ioi (0 : ℝ),
            y ^ n * Real.exp (-(z ^ (1 / α) * y)) * posStableDensity α y := by
        refine setIntegral_congr_fun (E := ℝ)
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun y _ ↦ ?_
        rw [mul_comm y (z ^ (1 / α))]
      rw [hI_symm] at hI_ne ⊢
      field_simp [hI_ne, hexp_ne, hzn_ne, hα_ne, hΓ1_ne, hΓ2_ne]
    rw [setIntegral_congr_fun (E := ℝ)
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hpt,
      integral_const_mul, ← Real.Gamma_eq_integral hs_pos]
    have hgamma_k :
        Real.Gamma (θ / α + (k : ℝ)) =
          (ascPochhammer ℝ (k - 1)).eval (θ / α + 1) * Real.Gamma (θ / α + 1) := by
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hm_eq, Nat.succ_sub_one, Nat.cast_succ]
      have hadd : θ / α + ((m : ℝ) + 1) = (θ / α + 1) + (m : ℝ) := by ring
      have hs_k : 0 < θ / α + 1 := by
        have h1 : 0 < (θ + α) / α := div_pos hθ_add_pos hα0
        have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
        linarith
      have hdiv_g := gamma_add_nat_div_gamma hs_k m
      rw [div_eq_iff (Real.Gamma_pos_of_pos hs_k).ne'] at hdiv_g
      rw [hadd, hdiv_g]
    have hgamma_n :
        Real.Gamma (θ + (n : ℝ)) =
          (ascPochhammer ℝ (n - 1)).eval (θ + 1) * Real.Gamma (θ + 1) := by
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm_eq, Nat.succ_sub_one, Nat.cast_succ]
      have hadd : θ + ((m : ℝ) + 1) = (θ + 1) + (m : ℝ) := by ring
      have hdiv_g := gamma_add_nat_div_gamma (by linarith : 0 < θ + 1) m
      rw [div_eq_iff (Real.Gamma_pos_of_pos (by linarith : 0 < θ + 1)).ne'] at hdiv_g
      rw [hadd, hdiv_g]
    have hα_poch :
        α ^ (k - 1) * (ascPochhammer ℝ (k - 1)).eval (θ / α + 1) =
          epAscendingProd α (θ + α) (k - 1) := by
      rw [epAscendingProd_eq_pow_mul_ascPochhammer hα_ne]
      congr 2
      field_simp [hα_ne]
    rw [epSamplingProb, ite_eq_left hx]
    change (n.factorial : ℝ) * epAscendingProd α (θ + α) (k - 1) * epBlockWeightOne α x /
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) =
      C * Real.Gamma (θ / α + (k : ℝ))
    dsimp only [C]
    rw [hgamma_k, hgamma_n, ← hα_poch]
    have hpow_k : α ^ k = α * α ^ (k - 1) := by
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hm_eq, Nat.succ_sub_one, pow_succ']
    rw [hpow_k]
    have hΓ_θ1_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < θ + 1)).ne'
    have hΓ_θα1_ne := (Real.Gamma_pos_of_pos (by
      have h1 : 0 < (θ + α) / α := div_pos hθ_add_pos hα0
      have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
      linarith)).ne'
    have hpoch_n_ne := (ascPochhammer_eval_add_one_pos (θ := θ) (by linarith) (n - 1)).ne'
    field_simp [hα_ne, hΓ_θ1_ne, hΓ_θα1_ne, hpoch_n_ne]
  · rw [epSamplingProb_of_not_mem hx]
    simp only [nbSamplingProb_of_not_mem hx, zero_mul, integral_zero]

/-- Measure-integral form of **Theorem 2 (i)** (`main.tex`) against `barXMeasure α θ n`. -/
theorem epSamplingProb_eq_lintegral_barXMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    ENNReal.ofReal (epSamplingProb α θ n x) =
      ∫⁻ z, ENNReal.ofReal (nbSamplingProb α z n x) ∂(barXMeasure α θ n) := by
  rw [barXMeasure_eq_withDensity_barXPDFReal hα0 hα1 hθ hn,
    lintegral_withDensity_eq_lintegral_mul _
      (Measurable.ennreal_ofReal (by fun_prop))
      (Measurable.ennreal_ofReal (by
        unfold nbSamplingProb
        split_ifs
        · unfold nbNormalizer
          fun_prop
        · exact measurable_const))]
  simp_rw [Pi.mul_apply]
  have hae :
      (fun z : ℝ ↦ ENNReal.ofReal (barXPDFReal α θ n z) *
          ENNReal.ofReal (nbSamplingProb α z n x)) =ᵐ[volume]
        fun z : ℝ ↦ ENNReal.ofReal (nbSamplingProb α z n x * barXPDFReal α θ n z) := by
    filter_upwards with z
    by_cases hz : 0 < z
    · rw [mul_comm, ← ENNReal.ofReal_mul (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x)]
    · push Not at hz
      simp [barXPDFReal_of_nonpos α θ n hz]
  rw [lintegral_congr_ae hae]
  have hnonneg : ∀ z : ℝ, 0 ≤ nbSamplingProb α z n x * barXPDFReal α θ n z := by
    intro z
    by_cases hz : 0 < z
    · exact mul_nonneg (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x)
        (barXPDFReal_nonneg hα0 hα1 hθ hn z)
    · push Not at hz
      simp [barXPDFReal_of_nonpos α θ n hz]
  have hzero_Iic :
      ∫⁻ z in Set.Iic (0 : ℝ),
        ENNReal.ofReal (nbSamplingProb α z n x * barXPDFReal α θ n z) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic fun z hz ↦ ?_
    simp [barXPDFReal_of_nonpos α θ n hz]
  rw [← lintegral_add_compl _ measurableSet_Iic, hzero_Iic, zero_add, compl_Iic,
    epSamplingProb_eq_integral_nbSamplingProb hα0 hα1 hθ hn x,
    ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ hnonneg)]
  by_cases hx : x ∈ freqVecs n
  · set k : ℕ := blockCount x
    have hk1 : 1 ≤ k := blockCount_pos_of_mem_freqVecs hn hx
    have hα_ne : α ≠ 0 := hα0.ne'
    have hθn_pos : 0 < θ + (n : ℝ) := by
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hs_pos : 0 < θ / α + (k : ℝ) := by
      have h1 : 0 < (θ + α) / α := div_pos (by linarith) hα0
      have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    let C : ℝ := ((n.factorial : ℝ) * Real.Gamma (θ + 1) /
        (α * Real.Gamma (θ + (n : ℝ)) * Real.Gamma (θ / α + 1))) *
      epBlockWeightOne α x * α ^ k
    refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_Ioi hs_pos).const_mul C)
      (fun z hz ↦ ?_) measurableSet_Ioi
    have hz0 : 0 < z := hz
    have hB_pos : 0 < nbNormalizer α z n := nbNormalizer_pos_of_pos hα0 hα1 hz0 hn
    rw [nbNormalizer_eq_integral_posStableDensity hα0 hα1 hz0 n] at hB_pos
    have hI_pos :
        0 < ∫ y in Set.Ioi (0 : ℝ),
          y ^ n * Real.exp (-(y * z ^ (1 / α))) * posStableDensity α y :=
      pos_of_mul_pos_right hB_pos (by positivity)
    unfold nbSamplingProb
    rw [ite_eq_left hx, barXPDFReal_of_pos α θ n hz0,
      nbNormalizer_eq_integral_posStableDensity hα0 hα1 hz0 n,
      epBlockWeight_eq_pow_mul_epBlockWeightOne]
    have hz_pow_eq :
        z ^ k * z ^ ((θ + (n : ℝ)) / α - 1) / z ^ ((n : ℝ) / α) =
          z ^ (θ / α + (k : ℝ) - 1) := by
      rw [← Real.rpow_natCast z k, ← Real.rpow_add hz0, ← Real.rpow_sub hz0]
      congr 1
      have hdiv : (θ + (n : ℝ)) / α = θ / α + (n : ℝ) / α := add_div _ _ _
      linarith
    have hI_ne := hI_pos.ne'
    have hexp_ne := Real.exp_ne_zero z
    have hzn_ne := (Real.rpow_pos_of_pos hz0 ((n : ℝ) / α)).ne'
    have hΓ1_ne := (Real.Gamma_pos_of_pos hθn_pos).ne'
    have hΓ2_ne := (Real.Gamma_pos_of_pos (by
      have h1 : 0 < (θ + α) / α := div_pos (by linarith) hα0
      have h2 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
      linarith)).ne'
    dsimp only [C]
    rw [Real.exp_neg, ← hz_pow_eq]
    field_simp [hI_ne, hexp_ne, hzn_ne, hα_ne, hΓ1_ne, hΓ2_ne]
    dsimp only [k]
    ring_nf
    congr 1
    refine setIntegral_congr_fun (E := ℝ)
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) fun y _ ↦ ?_
    rw [mul_comm y (z ^ α⁻¹)]
  · refine (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ))).congr_fun
      (fun z _ ↦ ?_) measurableSet_Ioi
    simp only [nbSamplingProb_of_not_mem hx, zero_mul]

/-- **Theorem 2 (ii)** (`main.tex`): for $\alpha < 0$, $z < 0$, and $n \ge 1$,
the NB-CPSM partition frequency vector $(M_1(\alpha, z, n), \dots, M_n(\alpha, z, n))$ has the
same distribution as $(M_{1,n}(\alpha, -\tilde{X}_{\alpha, z, n}\alpha), \dots,
M_{n,n}(\alpha, -\tilde{X}_{\alpha, z, n}\alpha))$ where $\tilde{X}_{\alpha, z, n} \sim
\mathrm{tildeXMeasure}(\alpha, z, n)$. -/
theorem hasSum_epSamplingProb_mul_tildeXPMF {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    HasSum (fun m : ℕ ↦ epSamplingProb α (-(m : ℝ) * α) n x * tildeXPMF α z n m)
      (nbSamplingProb α z n x) := by
  by_cases hx : x ∈ freqVecs n
  · set k : ℕ := blockCount x
    have hk1 : 1 ≤ k := blockCount_pos_of_mem_freqVecs hn hx
    have hα_ne : α ≠ 0 := hα.ne
    let prefactor : ℝ := ((n.factorial : ℝ) / nbNormalizer α z n) * epBlockWeight α x
    have hterm_eq :
        (fun m : ℕ ↦ epSamplingProb α (-(m : ℝ) * α) n x * tildeXPMF α z n m) =
          fun m : ℕ ↦ prefactor *
            (Real.exp (-(-z)) * ((-z) ^ m / (m.factorial : ℝ)) *
              (ascPochhammer ℝ k).eval ((m : ℝ) * (-1))) := by
      ext m
      by_cases hm : 1 ≤ m
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hθ_pos : 0 < -(m : ℝ) * α := by nlinarith
        dsimp only [prefactor]
        rw [epSamplingProb_eq_div_ascPochhammer hθ_pos.ne' hn hx,
          tildeXPMF_eq_ascPochhammer hα m n hn,
          epAscendingProd_eq_pow_mul_ascPochhammer hα_ne,
          epBlockWeight_eq_pow_mul_epBlockWeightOne]
        have hdiv_α : -(m : ℝ) * α / α = (m : ℝ) * (-1) := by field_simp [hα_ne]
        have hneg_α : (m : ℝ) * (-α) = -(m : ℝ) * α := by ring
        rw [hdiv_α, hneg_α, neg_neg]
        have hpoch_ne : (ascPochhammer ℝ n).eval (-(m : ℝ) * α) ≠ 0 := by
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          rw [← mul_ascPochhammer_shift (-(m : ℝ) * α) (by omega)]
          exact mul_ne_zero hθ_pos.ne'
            (ascPochhammer_eval_add_one_pos (by linarith) n').ne'
        have hpoch_ne' : (ascPochhammer ℝ n).eval (-((m : ℝ) * α)) ≠ 0 := by
          convert hpoch_ne using 2
          ring
        field_simp [hpoch_ne']
        dsimp only [k]
        ring
      · have hm0 : m = 0 := by omega
        subst hm0
        obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hk_eq]
        simp [tildeXPMF_zero, ascPochhammer_succ_left]
    rw [hterm_eq]
    simp only [neg_neg]
    have hs := (hasSum_genFactCoeff_neg_poisson k (-1) (-z)).mul_left prefactor
    simp only [neg_neg] at hs
    have hsum_z : ∑ j ∈ Finset.range (k + 1), genFactCoeff k j 1 * z ^ j = z ^ k := by
      have hzero_lt : ∀ m j : ℕ, j < m → genFactCoeff m j 1 = 0 := by
        intro m
        induction m with
        | zero => intro j hj; omega
        | succ m ih =>
          intro j hj
          cases j with
          | zero => exact genFactCoeff_succ_zero m 1
          | succ j =>
            rw [genFactCoeff_succ_succ, ih j (by omega), one_mul, zero_add]
            rcases Nat.lt_or_eq_of_le (by omega : j + 1 ≤ m) with hlt | rfl
            · rw [ih (j + 1) hlt, mul_zero]
            · push_cast; ring
      rw [Finset.sum_eq_single k]
      · simp [genFactCoeff_self]
      · intro j hj hjk
        have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
        rw [hzero_lt k j hlt, zero_mul]
      · intro hk_not
        exact False.elim (hk_not (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    rw [hsum_z] at hs
    have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_neg hα hz hn).ne'
    have htarget : prefactor * z ^ k = nbSamplingProb α z n x := by
      unfold nbSamplingProb
      rw [ite_eq_left hx]
      dsimp only [prefactor, k]
      field_simp [hB_ne]
    rwa [htarget] at hs
  · simp only [epSamplingProb_of_not_mem hx, nbSamplingProb_of_not_mem hx, zero_mul]
    exact hasSum_zero

theorem nbSamplingProb_eq_tsum_epSamplingProb {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ) :
    nbSamplingProb α z n x =
      ∑' m : ℕ, epSamplingProb α (-(m : ℝ) * α) n x * tildeXPMF α z n m :=
  (hasSum_epSamplingProb_mul_tildeXPMF hα hz hn x).tsum_eq.symm

end

end Papers.arxiv_2111_02731
