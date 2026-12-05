module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Grassberger, "On Generalized
   Sch\"urmann Entropy Estimators", arXiv:2111.11175 (v1), https://arxiv.org/abs/2111.11175.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11175.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import TauCeti.Algebra.Order.Antidiag.Pi

/-!
# Multinomial Marginals, Entropy Identities, and Estimator Bias and Variance

Multinomial, binomial, two-box trinomial, and Poisson limit distributions for histogram counts,
Shannon entropy identities, expectation and bias decompositions for box-additive entropy
estimators, $L^2$ finiteness and variance decomposition via two-box covariances, and negative bias
of the naive maximum-likelihood entropy estimator for Peter Grassberger,
*On Generalized Schürmann Entropy Estimators* (`arXiv:2111.11175v1`).

## Main declarations

* `multinomialMeasure_real_singleton_eq`: factorial form of the multinomial probability mass
  (Eq. (1)).
* `multinomial_box_marginal_binomial`, `binomial_real_singleton_eq`: one-box binomial marginal law
  and singleton mass (Eq. (2)).
* `multinomial_two_box_marginal_trinomial`: two-box joint marginal trinomial mass for distinct
  boxes (Eq. (5)).
* `poissonMeasure_real_singleton_eq`, `tendsto_binomial_prob_poisson`,
  `tendsto_binomial_real_singleton_poisson`: Poisson singleton mass and binomial-to-Poisson limit
  theorems (Eq. (6)).
* `shannonEntropyBoxes_eq_log_sub`, `shannonEntropyBoxes_eq_pmfShannonEntropyReal`,
  `shannonEntropyBoxes_eq_shannonEntropyReal`: expected-count Shannon entropy formula (Eq. (3))
  and canonical `PaperLib.InformationTheory` bridges.
* `boxExpectation_eq_integral_binomial`, `multinomialExpectation_generalizedBoxEstimator`,
  `multinomialBias_generalizedBoxEstimator`, `multinomialBias_grassbergerEstimator`: single-box
  binomial integral bridge and expectation/bias decompositions (Eqs. (8)–(10)).
* `memLp_generalizedBoxEstimator`, `multinomialVariance_fin`, `multinomialVariance_sum_boxes`,
  `multinomialVariance_generalizedBoxEstimator`: $L^2$ integrability, finite variance, and exact
  variance decomposition into one-box binomial variances and two-box trinomial covariances.
* `multinomialBias_naive_nonpos`, `multinomialBias_naive_neg`: nonpositive and strictly negative
  bias of the naive entropy estimator $\hat{H}_{\mathrm{naive}}$.

## Source correspondence

* Lines 85–183, Equations (1)–(10) in `schuermann.tex`
  (`arXiv:2111.11175v1`).
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2111_11175

private instance {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex NNReal ι) :
    IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure N p) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N p

/-! ### Section 1: Multinomial, Binomial, Trinomial, and Poisson Marginals -/

/-- Factorial-product formula for the real singleton mass of `multinomialMeasure N p`
(Eq. (1)). -/
theorem multinomialMeasure_real_singleton_eq {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (n : ι → ℕ) :
    (TauCeti.Probability.multinomialMeasure N p).real {n} =
      if ∑ i, n i = N then
        (N.factorial : ℝ) * ∏ i, (p.weights i : ℝ) ^ n i / ((n i).factorial : ℝ)
      else 0 := by
  rw [TauCeti.Probability.multinomialMeasure_real_singleton]
  split_ifs with hN
  · rw [Finset.prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc]
  · rfl

/-- The marginal distribution of box `i` under `multinomialMeasure N p` is binomial with
parameters `N` and `p_i` (Eq. (2)). -/
theorem multinomial_box_marginal_binomial {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (i : ι) :
    (TauCeti.Probability.multinomialMeasure N p).map (fun n ↦ n i) =
      Bin(N, p.multinomialCellProbability i) :=
  TauCeti.Probability.map_eval_multinomialMeasure N p i

/-- The real singleton probability that box `i` receives `m` of the `N` points equals the binomial
mass $\binom{N}{m} p_i^m (1 - p_i)^{N - m}$ (Eq. (2)). -/
theorem binomial_real_singleton_eq {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (i : ι) (m : ℕ) :
    ((TauCeti.Probability.multinomialMeasure N p).map (fun n ↦ n i)).real {m} =
      (N.choose m : ℝ) * (p.weights i : ℝ) ^ m * (1 - (p.weights i : ℝ)) ^ (N - m) := by
  rw [multinomial_box_marginal_binomial, binomial_real_singleton,
    StdSimplex.coe_multinomialCellProbability]

private lemma multinomialWeightReal_two_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → NNReal) {i j : ι} (hij : i ≠ j) (n₁ n₂ q : ℕ) (g : ι → ℕ)
    (hg : g ∈ Finset.piAntidiag ((Finset.univ.erase i).erase j) q) :
    TauCeti.Probability.multinomialWeightReal w
        (fun k ↦ g k + (if k = i then n₁ else 0) + (if k = j then n₂ else 0)) =
      (((n₁ + n₂ + q).factorial : ℝ) /
          ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * (q.factorial : ℝ))) *
        (w i : ℝ) ^ n₁ * (w j : ℝ) ^ n₂ *
        ((Nat.multinomial ((Finset.univ.erase i).erase j) g : ℝ) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (w k : ℝ) ^ g k) := by
  set s := (Finset.univ.erase i).erase j
  have hji : j ∉ s := Finset.notMem_erase j _
  have hii : i ∉ Finset.cons j s hji := by simp [s, hij.symm]
  have huniv : Finset.cons i (Finset.cons j s hji) hii = Finset.univ := by
    ext k; by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j <;> simp [s, hki, hkj]
  have hgi : g i = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag (by simp [s]) hg
  have hgj : g j = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag hji hg
  have hsum : ∑ k ∈ s, g k = q := (Finset.mem_piAntidiag.mp hg).1
  set f : ι → ℕ := fun k ↦ g k + (if k = i then n₁ else 0) + (if k = j then n₂ else 0)
  have hfi : f i = n₁ := by simp [f, hgi, hij]
  have hfj : f j = n₂ := by simp [f, hgj, hij.symm]
  have hfs : ∀ k ∈ s, f k = g k := fun k hk ↦ by
    simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  have hf_sum_s : ∑ k ∈ s, f k = q := (Finset.sum_congr rfl hfs).trans hsum
  have hf_sum_js : ∑ k ∈ Finset.cons j s hji, f k = n₂ + q := by
    rw [Finset.sum_cons, hfj, hf_sum_s]
  have hmult : (Nat.multinomial Finset.univ f : ℝ) =
      (((n₁ + n₂ + q).factorial : ℝ) /
        ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * (q.factorial : ℝ))) *
      (Nat.multinomial s g : ℝ) := by
    rw [← huniv, Nat.multinomial_cons, Nat.multinomial_cons, hfi, hfj, hf_sum_js, hf_sum_s,
      Nat.multinomial_congr hfs]
    push_cast
    have hch1 : ((n₁ + (n₂ + q)).choose n₁ : ℝ) =
        ((n₁ + n₂ + q).factorial : ℝ) / ((n₁.factorial : ℝ) * ((n₂ + q).factorial : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ (n₂ + q))
      rw [Nat.add_sub_cancel_left, mul_assoc] at h
      exact_mod_cast (by simpa only [Nat.add_assoc] using h :
        (n₁ + (n₂ + q)).choose n₁ * (n₁.factorial * (n₂ + q).factorial) = (n₁ + n₂ + q).factorial)
    have hch2 : ((n₂ + q).choose n₂ : ℝ) =
        ((n₂ + q).factorial : ℝ) / ((n₂.factorial : ℝ) * (q.factorial : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₂ q)
      rw [Nat.add_sub_cancel_left, mul_assoc] at h
      exact_mod_cast h
    rw [hch1, hch2]; field_simp
  have hprod : (∏ k, (w k : ℝ) ^ f k) =
      (w i : ℝ) ^ n₁ * ((w j : ℝ) ^ n₂ * ∏ k ∈ s, (w k : ℝ) ^ g k) := by
    rw [← huniv, Finset.prod_cons, Finset.prod_cons, hfi, hfj]
    exact congrArg _ ( congrArg _ (Finset.prod_congr rfl fun k hk ↦ by rw [hfs k hk]))
  rw [TauCeti.Probability.multinomialWeightReal_def, hmult, hprod]; ring

/-- For distinct boxes `i ≠ j`, the joint two-box marginal probability mass under
`multinomialMeasure N p` is the trinomial mass `trinomialProb` (Eq. (5)). -/
theorem multinomial_two_box_marginal_trinomial {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) {i j : ι} (hij : i ≠ j) (n₁ n₂ : ℕ) :
    ((TauCeti.Probability.multinomialMeasure N p).map (fun n ↦ (n i, n j))).real {(n₁, n₂)} =
      trinomialProb N n₁ n₂ (p.weights i : ℝ) (p.weights j : ℝ) := by
  classical
  have hmeas : Measurable (fun n : ι → ℕ ↦ (n i, n j)) := by fun_prop
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton (n₁, n₂))]
  have hfin : TauCeti.Probability.multinomialMeasure N p
      ((fun n : ι → ℕ ↦ (n i, n j)) ⁻¹' {(n₁, n₂)}) =
      ∑ k ∈ Finset.piAntidiag Finset.univ N,
        if k i = n₁ ∧ k j = n₂ then TauCeti.Probability.multinomialWeight p.weights k else 0 := by
    rw [TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Measure.dirac_apply' _ (hmeas (measurableSet_singleton _)), Set.indicator, mul_ite]
  rw [hfin, ENNReal.toReal_sum (fun k _ ↦ by split_ifs <;> simp)]
  simp_rw [apply_ite ENNReal.toReal, TauCeti.Probability.multinomialWeight_toReal,
    ENNReal.toReal_zero]
  set s := (Finset.univ.erase i).erase j
  have hji : j ∉ s := Finset.notMem_erase j _
  have hii : i ∉ Finset.cons j s hji := by simp [s, hij.symm]
  have huniv : Finset.cons i (Finset.cons j s hji) hii = Finset.univ := by
    ext k; by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j <;> simp [s, hki, hkj]
  by_cases hle : n₁ + n₂ ≤ N
  · rw [trinomialProb_of_le hle, ← huniv, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    simp only [Finset.sum_map]
    have hmem1 : (n₁, N - n₁) ∈ Finset.antidiagonal N := by
      simp [Finset.mem_antidiagonal, Nat.add_sub_of_le (le_trans (Nat.le_add_right n₁ n₂) hle)]
    rw [Finset.sum_eq_single (n₁, N - n₁)]
    · rw [Finset.piAntidiag_cons, Finset.sum_disjiUnion]
      simp only [Finset.sum_map]
      have hmem2 : (n₂, N - n₁ - n₂) ∈ Finset.antidiagonal (N - n₁) := by
        simp [Finset.mem_antidiagonal, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hle)]
      rw [Finset.sum_eq_single (n₂, N - n₁ - n₂)]
      · have hinner :
            (∑ g ∈ Finset.piAntidiag s (N - n₁ - n₂),
              if ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
                    ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g)) i = n₁ ∧
                  ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
                    ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g)) j = n₂ then
                TauCeti.Probability.multinomialWeightReal p.weights
                  ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
                    ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g))
              else 0) =
            (((N.factorial : ℝ) /
              ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * ((N - n₁ - n₂).factorial : ℝ))) *
              (p.weights i : ℝ) ^ n₁ * (p.weights j : ℝ) ^ n₂) *
            ∑ g ∈ Finset.piAntidiag s (N - n₁ - n₂),
              (Nat.multinomial s g : ℝ) * ∏ k ∈ s, (p.weights k : ℝ) ^ g k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hgi : g i = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag (by simp [s]) hg
          have hgj : g j = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag hji hg
          have hcond :
              ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
                ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g)) i = n₁ ∧
              ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
                ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g)) j = n₂ := by
            simp [addRightEmbedding_apply, hgi, hgj, hij, hij.symm]
          rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim]
          have hfun : ((addRightEmbedding fun k ↦ if k = i then n₁ else 0)
              ((addRightEmbedding fun k ↦ if k = j then n₂ else 0) g)) =
              fun k ↦ g k + (if k = i then n₁ else 0) + (if k = j then n₂ else 0) := by
            ext k; simp [addRightEmbedding_apply, add_right_comm]
          rw [hfun, multinomialWeightReal_two_add p.weights hij n₁ n₂ (N - n₁ - n₂) g hg,
            show n₁ + n₂ + (N - n₁ - n₂) = N by omega]
        rw [hinner, ← Finset.sum_pow_eq_sum_piAntidiag]
        have hs_sum : ∑ k ∈ s, (p.weights k : ℝ) = 1 - (p.weights i : ℝ) - (p.weights j : ℝ) := by
          have htot : ∑ k : ι, (p.weights k : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
          rw [← huniv, Finset.sum_cons, Finset.sum_cons] at htot; linarith
        rw [hs_sum]
      · rintro ⟨a₂, b₂⟩ hab₂ hne₂; refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hgj : g j = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag hji hg
        have ha₂ : a₂ ≠ n₂ := fun h ↦ hne₂ (Prod.ext h (by
          have := Finset.mem_antidiagonal.mp hab₂; omega))
        simp [addRightEmbedding_apply, hgj, hij.symm, ha₂]
      · intro hnot; exact (hnot hmem2).elim
    · rintro ⟨a₁, b₁⟩ hab₁ hne₁; refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hgi : g i = 0 := Finset.eq_zero_of_notMem_of_mem_piAntidiag hii hg
      have ha₁ : a₁ ≠ n₁ := fun h ↦ hne₁ (Prod.ext h (by
        have := Finset.mem_antidiagonal.mp hab₁; omega))
      simp [addRightEmbedding_apply, hgi, ha₁]
    · intro hnot; exact (hnot hmem1).elim
  · rw [trinomialProb_of_gt (Nat.lt_of_not_ge hle)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_sum : ∑ x, k x = N := (Finset.mem_piAntidiag.mp hk).1
    have hij_le : k i + k j ≤ N := by
      rw [← hk_sum, ← huniv, Finset.sum_cons, Finset.sum_cons]; omega
    simp [show ¬ (k i = n₁ ∧ k j = n₂) by omega]

/-- Real singleton mass of the Poisson distribution `Po(z)` written in the paper's order
$\frac{z^n}{n!} e^{-z}$ (Eq. (6)). -/
theorem poissonMeasure_real_singleton_eq (z : ℝ≥0) (n : ℕ) :
    (Po(z)).real {n} = (z : ℝ) ^ n / (n.factorial : ℝ) * Real.exp (-(z : ℝ)) := by
  rw [poissonMeasure_real_singleton]
  ring

/-- Binomial-to-Poisson rare-event limit theorem: when $p_N N \to z$ as $N \to \infty$, the
binomial mass $\binom{N}{n} p_N^n (1 - p_N)^{N - n}$ converges to $\frac{z^n}{n!} e^{-z}$
(Eq. (6)). -/
theorem tendsto_binomial_prob_poisson {p : ℕ → ℝ} {z : ℝ}
    (hz : Tendsto (fun N : ℕ ↦ p N * (N : ℝ)) atTop (𝓝 z)) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.choose n : ℝ) * (p N) ^ n * (1 - p N) ^ (N - n))
      atTop (𝓝 (z ^ n / (n.factorial : ℝ) * Real.exp (-z))) := by
  have hz' : Tendsto (fun N : ℕ ↦ (N : ℝ) * p N) atTop (𝓝 z) := by simpa only [mul_comm] using hz
  convert ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop n hz' using 2; ring

/-- Measure-level Binomial-to-Poisson singleton convergence: for unit-interval probabilities
`p : ℕ → unitInterval` with `(p N : ℝ) * N → z`, `(Bin(N, p N)).real {n} → (Po(z)).real {n}`
(Eq. (6)). -/
theorem tendsto_binomial_real_singleton_poisson {p : ℕ → unitInterval} {z : ℝ≥0}
    (hz : Tendsto (fun N : ℕ ↦ (p N : ℝ) * (N : ℝ)) atTop (𝓝 (z : ℝ))) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (Bin(N, p N)).real {n}) atTop (𝓝 ((Po(z)).real {n})) := by
  simp_rw [binomial_real_singleton, poissonMeasure_real_singleton_eq]
  exact tendsto_binomial_prob_poisson hz n

/-! ### Section 2: Shannon Entropy Identities and Bridges (Eq. (3)) -/

/-- Expected-count representation of Shannon entropy: for $N > 0$ and $z_i = p_i N$,
$H(p) = \ln N - \frac{1}{N} \sum_i z_i \ln z_i$ (Eq. (3)). -/
theorem shannonEntropyBoxes_eq_log_sub {ι : Type*} [Fintype ι]
    (p : StdSimplex NNReal ι) {N : ℕ} (hN : 0 < N) :
    shannonEntropyBoxes p =
      Real.log (N : ℝ) -
        ((N : ℝ))⁻¹ * ∑ i : ι, ((p.weights i : ℝ) * (N : ℝ)) *
          Real.log ((p.weights i : ℝ) * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hterm : ∀ i : ι,
      ((p.weights i : ℝ) * (N : ℝ)) * Real.log ((p.weights i : ℝ) * (N : ℝ)) =
        (N : ℝ) * ((p.weights i : ℝ) * Real.log (p.weights i : ℝ)) +
          ((N : ℝ) * Real.log (N : ℝ)) * (p.weights i : ℝ) := fun i ↦ by
    by_cases hpi : (p.weights i : ℝ) = 0
    · simp [hpi]
    · rw [Real.log_mul hpi hN_ne]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p, mul_one]
  rw [shannonEntropyBoxes_def]; field_simp [hN_ne]; ring

/-- Bridge from `shannonEntropyBoxes` to `InformationTheory.pmfShannonEntropyReal` on the finite
PMF induced by `p`. -/
theorem shannonEntropyBoxes_eq_pmfShannonEntropyReal {ι : Type*} [Fintype ι]
    (p : StdSimplex NNReal ι) :
    shannonEntropyBoxes p =
      pmfShannonEntropyReal
        (PMF.ofFintype (fun i ↦ (p.weights i : ℝ≥0∞))
          (by exact_mod_cast p.total_of_fintype)) := by
  rw [shannonEntropyBoxes_def, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PMF.ofFintype_apply, Real.negMulLog]

/-- Bridge from `shannonEntropyBoxes` to `InformationTheory.shannonEntropyReal` on the measure
induced by `p`. -/
theorem shannonEntropyBoxes_eq_shannonEntropyReal {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : StdSimplex NNReal ι) :
    shannonEntropyBoxes p =
      shannonEntropyReal
        (PMF.ofFintype (fun i ↦ (p.weights i : ℝ≥0∞))
          (by exact_mod_cast p.total_of_fintype)).toMeasure := by
  rw [shannonEntropyReal_toMeasure, shannonEntropyBoxes_eq_pmfShannonEntropyReal]

/-! ### Section 3: Box Expectations and Estimator Bias Decompositions (Eqs. (8)–(10)) -/

/-- When `f 0 = 0`, the single-box sum `boxExpectation N p_i f` over `1 ≤ n ≤ N` equals the
full integral against `Bin(N, p_i)` (Eq. (10)). -/
theorem boxExpectation_eq_integral_binomial {ι : Type*}
    (N : ℕ) (p : StdSimplex NNReal ι) (i : ι) {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    boxExpectation N (p.weights i : ℝ) f =
      ∫ k, f k ∂Bin(N, p.multinomialCellProbability i) := by
  rw [boxExpectation_def, integral_binomial, StdSimplex.coe_multinomialCellProbability]
  have hIic : Finset.Iic N = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [hf0, smul_eq_mul, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integral_box_comp {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (i : ι) (g : ℕ → ℝ) :
    (∫ n, g (n i) ∂TauCeti.Probability.multinomialMeasure N p) =
      ∫ k, g k ∂Bin(N, p.multinomialCellProbability i) := by
  rw [← multinomial_box_marginal_binomial N p i,
    integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

private lemma integral_finset_sum_multinomial {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (N : ℕ) (p : StdSimplex NNReal ι) (f : κ → (ι → ℕ) → ℝ) :
    (∫ n, (∑ j ∈ s, f j n) ∂TauCeti.Probability.multinomialMeasure N p) =
      ∑ j ∈ s, ∫ n, f j n ∂TauCeti.Probability.multinomialMeasure N p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (TauCeti.Probability.integrable_multinomialMeasure _ N p)
      (TauCeti.Probability.integrable_multinomialMeasure _ N p), ih]

/-- Multinomial expectation of a box-dependent generalized estimator $\hat{H}_\Phi$: it reduces to
the sum of single-box binomial expectations `boxExpectation` (Eqs. (8)–(10)). -/
theorem multinomialExpectation_generalizedBoxEstimator {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (Φ : ι → ℕ → ℝ) :
    multinomialExpectation N p (generalizedBoxEstimator N Φ) =
      Real.log (N : ℝ) -
        ((N : ℝ))⁻¹ * ∑ i : ι, boxExpectation N (p.weights i : ℝ) (fun m ↦ (m : ℝ) * Φ i m) := by
  rw [multinomialExpectation_def]
  simp_rw [generalizedBoxEstimator_def]
  rw [integral_sub (integrable_const _)
    (TauCeti.Probability.integrable_multinomialMeasure _ N p),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finset_sum_multinomial Finset.univ N p (fun i n ↦ (n i : ℝ) * Φ i (n i))]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_box_comp N p i (fun m ↦ (m : ℝ) * Φ i m),
    ← boxExpectation_eq_integral_binomial N p i (by simp)]

/-- Multinomial bias of a box-dependent generalized estimator $\hat{H}_\Phi$ expressed as the
sum over boxes of $z_i \ln z_i - \mathbb{E}_{N, p_i}[n \Phi_i(n)]$ (Eq. (9)). -/
theorem multinomialBias_generalizedBoxEstimator {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (p : StdSimplex NNReal ι) (Φ : ι → ℕ → ℝ) :
    multinomialBias N p (generalizedBoxEstimator N Φ) =
      ((N : ℝ))⁻¹ * ∑ i : ι,
        ((p.weights i : ℝ) * (N : ℝ) * Real.log ((p.weights i : ℝ) * (N : ℝ)) -
          boxExpectation N (p.weights i : ℝ) (fun m ↦ (m : ℝ) * Φ i m)) := by
  rw [multinomialBias_def, multinomialExpectation_generalizedBoxEstimator N p Φ,
    shannonEntropyBoxes_eq_log_sub p hN, Finset.sum_sub_distrib]; ring

/-- Multinomial bias of a single-sequence Grassberger estimator $\hat{H}_\phi$ (Eq. (9)). -/
theorem multinomialBias_grassbergerEstimator {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (p : StdSimplex NNReal ι) (φ : ℕ → ℝ) :
    multinomialBias N p (grassbergerEstimator N φ) =
      ((N : ℝ))⁻¹ * ∑ i : ι,
        ((p.weights i : ℝ) * (N : ℝ) * Real.log ((p.weights i : ℝ) * (N : ℝ)) -
          boxExpectation N (p.weights i : ℝ) (fun m ↦ (m : ℝ) * φ m)) := by
  have heq : grassbergerEstimator (ι := ι) N φ = generalizedBoxEstimator N (fun _ ↦ φ) := by
    ext n; rw [grassbergerEstimator_def, generalizedBoxEstimator_def]
  rw [heq, multinomialBias_generalizedBoxEstimator hN p]

/-! ### Section 4: $L^2$ Finiteness and Variance Decomposition -/

private lemma memLp_two_multinomialMeasure {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) :
    MemLp F 2 (TauCeti.Probability.multinomialMeasure N p) := by
  rw [memLp_two_iff_integrable_sq (TauCeti.Probability.integrable_multinomialMeasure F N p).1]
  exact TauCeti.Probability.integrable_multinomialMeasure (fun k ↦ F k ^ 2) N p

/-- Every generalized box estimator $\hat{H}_\Phi$ belongs to $L^2$ under `multinomialMeasure N p`,
since the multinomial law is supported on a finite count simplex. -/
theorem memLp_generalizedBoxEstimator {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (Φ : ι → ℕ → ℝ) :
    MemLp (generalizedBoxEstimator N Φ) 2 (TauCeti.Probability.multinomialMeasure N p) :=
  memLp_two_multinomialMeasure N p (generalizedBoxEstimator N Φ)

/-- Every sample statistic on `(ι → ℕ)` has finite `ℝ≥0∞`-valued variance under
`multinomialMeasure N p`. -/
theorem multinomialVariance_fin {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (F : (ι → ℕ) → ℝ) :
    evariance F (TauCeti.Probability.multinomialMeasure N p) < ∞ :=
  evariance_lt_top (memLp_two_multinomialMeasure N p F)

private lemma integral_two_box_trinomial {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) {i j : ι} (hij : i ≠ j) (g : ℕ × ℕ → ℝ) :
    (∫ n, g (n i, n j) ∂TauCeti.Probability.multinomialMeasure N p) =
      ∑ m ∈ Finset.Iic N ×ˢ Finset.Iic N,
        trinomialProb N m.1 m.2 (p.weights i : ℝ) (p.weights j : ℝ) * g m := by
  classical
  have hmeas : Measurable (fun n : ι → ℕ ↦ (n i, n j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [(integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm]
  set μ₂ := (TauCeti.Probability.multinomialMeasure N p).map (fun n ↦ (n i, n j))
  set S : Finset (ℕ × ℕ) := Finset.Iic N ×ˢ Finset.Iic N
  have hsupp : μ₂ (S : Set (ℕ × ℕ))ᶜ = 0 := by
    rw [Measure.map_apply hmeas (MeasurableSet.compl S.measurableSet),
      TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_sum : ∑ x, k x = N := (Finset.mem_piAntidiag.mp hk).1
    have hki : k i ≤ N :=
      hk_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hkj : k j ≤ N :=
      hk_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [_root_.smul_apply,
      Measure.dirac_apply' _ (hmeas (MeasurableSet.compl S.measurableSet)),
      Set.indicator_of_notMem (by simp [S, hki, hkj]), smul_zero]
  have hres : μ₂.restrict (S : Set (ℕ × ℕ)) = μ₂ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hint_S : IntegrableOn g S μ₂ :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hmeas.aemeasurable).mpr
      (TauCeti.Probability.integrable_multinomialMeasure _ N p) |>.integrableOn
  rw [← hres, MeasureTheory.setIntegral_finset S hint_S]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, multinomial_two_box_marginal_trinomial N p hij m.1 m.2]

/-- Exact variance decomposition of a box-additive statistic $\sum_i f_i(n_i)$ under
`multinomialMeasure N p` into one-box binomial variances and off-diagonal two-box trinomial
covariances (`schuermann.tex` lines 113–125). -/
theorem multinomialVariance_sum_boxes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (f : ι → ℕ → ℝ) :
    multinomialVariance N p (fun n ↦ ∑ i : ι, f i (n i)) =
      (∑ i : ι, Var[f i; Bin(N, p.multinomialCellProbability i)]) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((∑ n₁ ∈ Finset.Iic N, ∑ n₂ ∈ Finset.Iic N,
              trinomialProb N n₁ n₂ (p.weights i : ℝ) (p.weights j : ℝ) *
                (f i n₁ * f j n₂)) -
            (∫ m, f i m ∂Bin(N, p.multinomialCellProbability i)) *
              (∫ m, f j m ∂Bin(N, p.multinomialCellProbability j))) := by
  let μ := TauCeti.Probability.multinomialMeasure N p
  rw [multinomialVariance_def,
    variance_fun_sum (fun i ↦ memLp_two_multinomialMeasure N p (fun n ↦ f i (n i)))]
  have hsplit :
      (∑ i : ι, ∑ j : ι, cov[fun n ↦ f i (n i), fun n ↦ f j (n j); μ]) =
        (∑ i : ι, cov[fun n ↦ f i (n i), fun n ↦ f i (n i); μ]) +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, cov[fun n ↦ f i (n i), fun n ↦ f j (n j); μ] := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm_i : AEMeasurable (fun n : ι → ℕ ↦ f i (n i)) μ :=
      (Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable
    rw [covariance_self hm_i, ← multinomial_box_marginal_binomial N p i]
    exact (variance_map (μ := μ) (Y := fun n : ι → ℕ ↦ n i) (X := f i)
      Measurable.of_discrete.aemeasurable (measurable_pi_apply i).aemeasurable).symm
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [covariance_eq_sub
      (memLp_two_multinomialMeasure N p _) (memLp_two_multinomialMeasure N p _)]
    have hprod_int :
        (∫ n : ι → ℕ, ((fun k : ι → ℕ ↦ f i (k i)) * (fun k : ι → ℕ ↦ f j (k j))) n ∂μ) =
        ∑ n₁ ∈ Finset.Iic N, ∑ n₂ ∈ Finset.Iic N,
          trinomialProb N n₁ n₂ (p.weights i : ℝ) (p.weights j : ℝ) * (f i n₁ * f j n₂) := by
      change (∫ n, (fun m : ℕ × ℕ ↦ f i m.1 * f j m.2) (n i, n j) ∂μ) = _
      rw [integral_two_box_trinomial N p hij (fun m ↦ f i m.1 * f j m.2), Finset.sum_product]
    rw [hprod_int, integral_box_comp N p i (f i), integral_box_comp N p j (f j)]

/-- Variance of `generalizedBoxEstimator N Φ` expressed via `multinomialVariance_sum_boxes` up to
the prefactor $N^{-2}$. -/
theorem multinomialVariance_generalizedBoxEstimator {ι : Type*} [Fintype ι]
    (N : ℕ) (p : StdSimplex NNReal ι) (Φ : ι → ℕ → ℝ) :
    multinomialVariance N p (generalizedBoxEstimator N Φ) =
      ((N : ℝ)⁻¹) ^ 2 *
        multinomialVariance N p (fun n ↦ ∑ i : ι, (n i : ℝ) * Φ i (n i)) := by
  rw [multinomialVariance_def, multinomialVariance_def]
  have heq : generalizedBoxEstimator N Φ =
      fun n ↦ Real.log (N : ℝ) - ((N : ℝ))⁻¹ * ∑ i : ι, (n i : ℝ) * Φ i (n i) := by
    ext n; exact generalizedBoxEstimator_def N Φ n
  rw [heq, variance_const_sub
    (TauCeti.Probability.integrable_multinomialMeasure _ N p).1, variance_const_mul]

/-! ### Section 5: Negative Bias of the Naive Entropy Estimator -/

private lemma integral_cast_binomial (N : ℕ) (q : unitInterval) :
    (∫ k : ℕ, (k : ℝ) ∂Bin(N, q)) = (q : ℝ) * (N : ℝ) :=
  ProbabilityTheory.integral_of_hasLaw_binomial ⟨Measurable.of_discrete.aemeasurable, rfl⟩

private lemma mul_log_expected_le_binomial (N : ℕ) (q : unitInterval) :
    ((q : ℝ) * (N : ℝ)) * Real.log ((q : ℝ) * (N : ℝ)) ≤
      ∫ k : ℕ, (k : ℝ) * Real.log (k : ℝ) ∂Bin(N, q) := by
  have hjensen := Real.convexOn_mul_log.map_integral_le (μ := Bin(N, q))
    (f := fun k : ℕ ↦ (k : ℝ)) Real.continuous_mul_log.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun k : ℕ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg k))
    (integrable_binomial _) (integrable_binomial _)
  simpa only [Function.comp_apply, integral_cast_binomial N q] using hjensen

private lemma mul_log_expected_lt_binomial {N : ℕ} (hN : 2 ≤ N)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ((q : ℝ) * (N : ℝ)) * Real.log ((q : ℝ) * (N : ℝ)) <
      ∫ k : ℕ, (k : ℝ) * Real.log (k : ℝ) ∂Bin(N, q) := by
  have hstrict := Real.strictConvexOn_mul_log.ae_eq_const_or_map_average_lt
    (μ := Bin(N, q)) (f := fun k : ℕ ↦ (k : ℝ)) Real.continuous_mul_log.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun k : ℕ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg k))
    (integrable_binomial _) (integrable_binomial _)
  simp only [average_eq_integral, integral_cast_binomial N q] at hstrict
  rcases hstrict with hconst | hlt
  · exfalso
    have h0_pos : 0 < (Bin(N, q)).real {0} :=
      binomial_real_zero N q ▸ pow_pos (sub_pos.mpr hq1) N
    have hN_pos : 0 < (Bin(N, q)).real {N} := binomial_real_self N q ▸ pow_pos hq0 N
    have h0_ne : Bin(N, q) {0} ≠ 0 := fun h ↦ by simp [Measure.real, h] at h0_pos
    have hN_ne : Bin(N, q) {N} ≠ 0 := fun h ↦ by simp [Measure.real, h] at hN_pos
    have hae := ae_iff.mp hconst
    have h0_eq : (0 : ℝ) = (q : ℝ) * (N : ℝ) := by
      by_contra hne
      exact h0_ne (measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hne)) hae)
    have hN_eq : (N : ℝ) = (q : ℝ) * (N : ℝ) := by
      by_contra hne
      exact hN_ne (measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hne)) hae)
    have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  · exact hlt

/-- The naive (maximum-likelihood) entropy estimator $\hat{H}_{\mathrm{naive}}$ has nonpositive
bias for every $N \ge 1$ and probability distribution $p$ (`schuermann.tex` line 146). -/
theorem multinomialBias_naive_nonpos {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (p : StdSimplex NNReal ι) :
    multinomialBias N p (naiveEntropyEstimator N) ≤ 0 := by
  have hnaive : naiveEntropyEstimator (ι := ι) N =
      generalizedBoxEstimator N (fun _ m ↦ Real.log (m : ℝ)) := by
    ext n; rw [naiveEntropyEstimator_def, generalizedBoxEstimator_def]
  rw [hnaive, multinomialBias_generalizedBoxEstimator (by omega) p]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
  rw [boxExpectation_eq_integral_binomial N p i (by simp), sub_nonpos]
  simpa [StdSimplex.coe_multinomialCellProbability] using
    mul_log_expected_le_binomial N (p.multinomialCellProbability i)

/-- For $N \ge 2$ and any non-degenerate distribution $p$ with $0 < p_i < 1$ for at least one box
$i$, the naive entropy estimator is strictly negatively biased:
$\Delta[\hat{H}_{\mathrm{naive}}] < 0$ (`schuermann.tex` line 146). -/
theorem multinomialBias_naive_neg {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 2 ≤ N) (p : StdSimplex NNReal ι)
    (hp : ∃ i : ι, 0 < (p.weights i : ℝ) ∧ (p.weights i : ℝ) < 1) :
    multinomialBias N p (naiveEntropyEstimator N) < 0 := by
  classical
  rcases hp with ⟨i₀, hi₀_pos, hi₀_lt⟩
  have hnaive : naiveEntropyEstimator (ι := ι) N =
      generalizedBoxEstimator N (fun _ m ↦ Real.log (m : ℝ)) := by
    ext n; rw [naiveEntropyEstimator_def, generalizedBoxEstimator_def]
  rw [hnaive, multinomialBias_generalizedBoxEstimator (by omega) p]
  have hN_inv_pos : (0 : ℝ) < ((N : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  refine mul_neg_of_pos_of_neg hN_inv_pos ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  refine add_neg_of_neg_of_nonpos ?_ (Finset.sum_nonpos fun i _ ↦ ?_)
  · rw [boxExpectation_eq_integral_binomial N p i₀ (by simp), sub_neg]
    simpa only [StdSimplex.coe_multinomialCellProbability] using
      mul_log_expected_lt_binomial hN (q := p.multinomialCellProbability i₀)
        (by rwa [StdSimplex.coe_multinomialCellProbability])
        (by rwa [StdSimplex.coe_multinomialCellProbability])
  · rw [boxExpectation_eq_integral_binomial N p i (by simp), sub_nonpos]
    simpa [StdSimplex.coe_multinomialCellProbability] using
      mul_log_expected_le_binomial N (p.multinomialCellProbability i)

end Papers.arxiv_2111_11175
