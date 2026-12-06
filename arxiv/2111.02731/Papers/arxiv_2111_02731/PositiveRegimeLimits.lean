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

public import Papers.arxiv_2111_02731.PositiveRegimeAsymptotics

import Papers.arxiv_2111_02731.AsymptoticHelpers
import Papers.arxiv_2111_02731.PositiveRegimeDiversity
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Positive-Regime Coordinate Limits & Pitman's $\alpha$-Diversity (`arXiv:2111.02731v1`, Section 2)

This module completes the positive-regime ($\alpha \in (0, 1)$, $z > 0$, $\theta > -\alpha$) weak
limit theorems of Dolera and Favaro (`arXiv:2111.02731v1`, Section 2):

1. **Theorem 1 (i), coordinate counts (`tendsto_nbCoord_pos`)**:
   for $\alpha \in (0, 1)$, $z > 0$, and every $r \in \mathbb{N}$,
   $$M_{r+1}(\alpha, z, n) \stackrel{w}{\longrightarrow}
     P_{\alpha (1-\alpha)_{(r)} z / (r+1)!}$$
   in `ProbabilityMeasure ℝ` as $n \to \infty$.
2. **Kolmogorov distance decomposition (`kolmogorovCdfDist_epBlockCount_div_le`,
   `kolmogorovCdfDist_epBlockCount_div_sml_le`), Theorem 2 (i) block-count mixture
   (`epBlockCount_singleton_eq_integral_barX`), & Theorem 4 (i)
   (`tendsto_epBlockCount_div_rpow_pos`)**:
   Pitman's $\alpha$-diversity weak limit
   $$\frac{K_n(\alpha, \theta)}{n^\alpha} \stackrel{w}{\longrightarrow} S_{\alpha, \theta}$$
   in `ProbabilityMeasure ℝ` as $n \to \infty$, proved following `main.tex` via Theorem 2 (i),
   Eq. (24) (`tendsto_tvDist_nbBlockCount_shifted_poisson`), Eq. (25), and Scheffé $L^1$
   convergence of $d_n(t) / d_n^*(t)$ (`tendsto_integral_abs_sub_dStar`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

public section

/-! ### 1. Theorem 1 (i), Coordinate Counts -/

private lemma ascPochhammer_eval_neg_alpha_ne_zero' {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (ascPochhammer ℝ n).eval (-α) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hpos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (-α + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by linarith)
  exact mul_ne_zero (by linarith) (hpos m).ne'

/-- **Theorem 1 (i), coordinate counts** (`main.tex`): for $\alpha \in (0, 1)$,
$z > 0$, and every $r \in \mathbb{N}$, the $(r+1)$-st partition frequency $M_{r+1}(\alpha, z, n)$
converges weakly in `ProbabilityMeasure ℝ` as $n \to \infty$ to a Poisson distribution with rate
$\lambda_r = \frac{\alpha (1 - \alpha)_{(r)}}{(r + 1)!} z$. -/
theorem tendsto_nbCoord_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
      if hn : r < n then
        (⟨(nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_nbSamplingMeasure
              (nbSamplingProb_nonneg_of_pos hα0 hα1 hz (by omega))
              (nbNormalizer_pos_of_pos hα0 hα1 hz (by omega)).ne') _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨(ProbabilityTheory.poissonMeasure
            (Real.toNNReal (α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z))).map
            (Nat.cast : ℕ → ℝ),
          isProbabilityMeasure_map_of_discrete _ inferInstance _⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨(ProbabilityTheory.poissonMeasure
            (Real.toNNReal (α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z))).map
            (Nat.cast : ℕ → ℝ),
          isProbabilityMeasure_map_of_discrete _ inferInstance _⟩) := by
  have hpoch_all : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (1 - α) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
  have hpoch_r := hpoch_all r
  let lam : ℝ := α * ((ascPochhammer ℝ r).eval (1 - α)) / (((r + 1)! : ℝ)) * z
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  let rlam : ℝ≥0 := Real.toNNReal lam
  have hrlam_coe : (rlam : ℝ) = lam := Real.coe_toNNReal lam hlam_nn
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨(ProbabilityTheory.poissonMeasure rlam).map (Nat.cast : ℕ → ℝ),
      isProbabilityMeasure_map_of_discrete _ inferInstance _⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if hn : r < n then
      ⟨(nbSamplingMeasure α z n).map (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)),
        isProbabilityMeasure_map_of_discrete _
          (isProbabilityMeasure_nbSamplingMeasure
            (nbSamplingProb_nonneg_of_pos hα0 hα1 hz (by omega))
            (nbNormalizer_pos_of_pos hα0 hα1 hz (by omega)).ne') _⟩
    else μ_lim
  change Tendsto μs atTop (𝓝 μ_lim)
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    (isMomentDeterminate_poissonMeasure_map_natCast rlam) ?_ ?_
  · intro k
    refine Eventually.of_forall fun n ↦ ?_
    by_cases hn : r < n
    · simp only [μs, hn, ↓reduceDIte]
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2
        (integrable_nbSamplingMeasure_pos hα0 hα1 hz (by omega) _)
    · simp only [μs, hn, ↓reduceDIte, μ_lim]
      have h := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam (Nat.cast_nonneg k)
      have h1 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (ProbabilityTheory.poissonMeasure rlam) := by
        simpa only [Real.rpow_natCast] using h
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2 h1
  · have hpois_mom : ∀ k : ℕ,
        (∫ x : ℝ, x ^ k ∂(μ_lim : Measure ℝ)) =
          ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * lam ^ j := by
      intro k
      change ∫ x : ℝ, x ^ k ∂((ProbabilityTheory.poissonMeasure rlam).map (Nat.cast : ℕ → ℝ)) = _
      rw [integral_map Measurable.of_discrete.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)]
      have hpt : (fun m : ℕ ↦ (m : ℝ) ^ k) =
          fun m : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
            (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ) := by
        ext m
        have hm := congrArg (Polynomial.eval (m : ℝ))
          (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ k)
        rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hm
        simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
          descPochhammer_eval_eq_descFactorial] at hm
        exact hm
      have hint_term : ∀ j : ℕ, j ≤ k →
          Integrable (fun m : ℕ ↦ (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ))
            (ProbabilityTheory.poissonMeasure rlam) := by
        intro j hj
        have hk_int := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam
          (Nat.cast_nonneg k)
        have hdom : Integrable (fun m : ℕ ↦ (Nat.stirlingSecond k j : ℝ) * (1 + (m : ℝ) ^ k))
            (ProbabilityTheory.poissonMeasure rlam) := by
          have h1 : Integrable (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ) ^ k)
              (ProbabilityTheory.poissonMeasure rlam) := by
            refine (integrable_const (1 : ℝ)).add ?_
            simpa only [Real.rpow_natCast] using hk_int
          exact h1.const_mul (Nat.stirlingSecond k j : ℝ)
        refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : (m.descFactorial j : ℝ) ≤ (m : ℝ) ^ j := by
          exact_mod_cast Nat.descFactorial_le_pow m j
        rcases eq_or_ne m 0 with rfl | hm0
        · cases j with
          | zero => simp
          | succ j =>
            simp only [Nat.descFactorial_succ, zero_tsub, zero_mul, CharP.cast_eq_zero]
            positivity
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
          have h2 : (m : ℝ) ^ j ≤ (m : ℝ) ^ k := pow_le_pow_right₀ hm1 hj
          linarith
      have hsum_int : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ k) →
          Integrable (fun m : ℕ ↦ ∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ))
            (ProbabilityTheory.poissonMeasure rlam) ∧
          (∫ m : ℕ, ∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ)
            ∂ProbabilityTheory.poissonMeasure rlam) =
          ∑ j ∈ s, ∫ m : ℕ, (Nat.stirlingSecond k j : ℝ) * (m.descFactorial j : ℝ)
            ∂ProbabilityTheory.poissonMeasure rlam := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          have hak : a ≤ k := hs a (Finset.mem_insert_self a s)
          have hsk : ∀ j ∈ s, j ≤ k := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
          simp_rw [Finset.sum_insert ha]
          exact ⟨(hint_term a hak).add (ih hsk).1,
            by rw [integral_add (hint_term a hak) (ih hsk).1, (ih hsk).2]⟩
      rw [hpt, (hsum_int (Finset.range (k + 1)) (fun j hj ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hhs := TauCeti.Probability.hasSum_descFactorial_poissonMeasure rlam j
      have hint_desc : Integrable (fun m : ℕ ↦ (m.descFactorial j : ℝ))
          (ProbabilityTheory.poissonMeasure rlam) := by
        have hk_j := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rlam
          (Nat.cast_nonneg j)
        refine hk_j.mono' Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
        exact_mod_cast Nat.descFactorial_le_pow m j
      rw [ProbabilityTheory.poissonMeasure] at hint_desc ⊢
      rw [integral_sum_measure hint_desc]
      have hterm_eq :
          (fun m : ℕ ↦ ∫ x : ℕ, (x.descFactorial j : ℝ)
            ∂(ENNReal.ofReal (Real.exp (-(rlam : ℝ)) * (rlam : ℝ) ^ m / (m ! : ℝ)) •
              Measure.dirac m)) =
          fun m : ℕ ↦ Real.exp (-(rlam : ℝ)) * (rlam : ℝ) ^ m / (m ! : ℝ) *
            (m.descFactorial j : ℝ) := by
        ext m
        rw [integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      simp_rw [hterm_eq]
      rw [hhs.tsum_eq, hrlam_coe]
    have hdesc_lim : ∀ j : ℕ,
        Tendsto (fun n : ℕ ↦
          if hn : r < n then
            ∑ x ∈ freqVecs n,
              ((descPochhammer ℝ j).eval (x ⟨r, hn⟩ : ℝ)) * nbSamplingProb α z n x
          else lam ^ j)
          atTop (𝓝 (lam ^ j)) := by
      intro j
      let d : ℕ := (r + 1) * j
      have hfac := tendsto_descFactorial_mul_ascPochhammer_ratio hα0 hα1 d
      have hnorm_base := tendsto_nbNormalizer_div_exp_mul_ascPochhammer hα0 hα1 hz
      have hshift_sub : Tendsto (fun n : ℕ ↦ n - d) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d, fun n hn ↦ by omega⟩
      have hnorm_sub := hnorm_base.comp hshift_sub
      have hcomb :
          Tendsto (fun n : ℕ ↦
            ((n.descFactorial d : ℝ) *
              ((ascPochhammer ℝ (n - d)).eval (-α) / (ascPochhammer ℝ n).eval (-α))) *
              ((nbNormalizer α z (n - d) /
                  (Real.exp z * (ascPochhammer ℝ (n - d)).eval (-α))) /
                (nbNormalizer α z n / (Real.exp z * (ascPochhammer ℝ n).eval (-α)))) *
              lam ^ j)
            atTop (𝓝 (lam ^ j)) := by
        have hq := hnorm_sub.div hnorm_base (by linarith : -z ≠ 0)
        have hp := (hfac.mul hq).mul_const (lam ^ j)
        have hval : 1 * (-z / -z) * lam ^ j = lam ^ j := by
          field_simp [hz.ne']
        rwa [hval] at hp
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop (d + r + 1)] with n hn
      have hrn : r < n := by omega
      rw [dite_eq_left hrn]
      have hn1 : 1 ≤ n := by omega
      have hnd1 : 1 ≤ n - d := by omega
      have hB_ne : nbNormalizer α z n ≠ 0 := (nbNormalizer_pos_of_pos hα0 hα1 hz hn1).ne'
      have hpoch_n_ne : (ascPochhammer ℝ n).eval (-α) ≠ 0 :=
        ascPochhammer_eval_neg_alpha_ne_zero' hα0 hα1 hn1
      have hpoch_nd_ne : (ascPochhammer ℝ (n - d)).eval (-α) ≠ 0 :=
        ascPochhammer_eval_neg_alpha_ne_zero' hα0 hα1 hnd1
      have hexp_ne : Real.exp z ≠ 0 := Real.exp_ne_zero z
      have hnd_fac_ne : (((n - d)! : ℝ)) ≠ 0 := by positivity
      have hfac_rel : (n ! : ℝ) = ((n - d)! : ℝ) * (n.descFactorial d : ℝ) := by
        have hd_le_n : d ≤ n := by omega
        exact_mod_cast (Nat.factorial_mul_descFactorial hd_le_n).symm
      have hsum_eq :
          (∑ x ∈ freqVecs n,
            ((descPochhammer ℝ j).eval (x ⟨r, hrn⟩ : ℝ)) * nbSamplingProb α z n x) =
          ((n ! : ℝ) / nbNormalizer α z n) *
            ∑ x ∈ freqVecs n,
              ((descPochhammer ℝ j).eval (x ⟨r, hrn⟩ : ℝ)) *
                (z ^ (blockCount x) * epBlockWeight α x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [nbSamplingProb_def, ite_eq_left hx]
        ring
      rw [hsum_eq, sum_freqVecs_descFactorial_mul n ⟨r, hrn⟩ j α z]
      have hd_le : (⟨r, hrn⟩ : Fin n).val + 1 = r + 1 := rfl
      rw [hd_le, ite_eq_left (by omega : d ≤ n), ← nbNormalizer_def, hfac_rel]
      dsimp only [lam, d] at hB_ne hpoch_n_ne hpoch_nd_ne hexp_ne hnd_fac_ne ⊢
      field_simp [hB_ne, hpoch_n_ne, hpoch_nd_ne, hexp_ne, hnd_fac_ne]
    intro k
    rw [hpois_mom k]
    have hsum_lim :
        ∀ s : Finset ℕ,
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ s,
              (Nat.stirlingSecond k j : ℝ) *
                (if hn : r < n then
                  ∑ x ∈ freqVecs n,
                    ((descPochhammer ℝ j).eval (x ⟨r, hn⟩ : ℝ)) * nbSamplingProb α z n x
                else lam ^ j))
            atTop
            (𝓝 (∑ j ∈ s, (Nat.stirlingSecond k j : ℝ) * lam ^ j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hdesc_lim a).const_mul _).add ih
    refine (hsum_lim (Finset.range (k + 1))).congr fun n ↦ ?_
    by_cases hn : r < n
    · simp only [μs, hn, ↓reduceDIte]
      symm
      change (∫ x : ℝ, x ^ k ∂((nbSamplingMeasure α z n).map
        (fun x : Fin n → ℕ ↦ (x ⟨r, hn⟩ : ℝ)))) = _
      have hn1 : 1 ≤ n := by omega
      have : IsProbabilityMeasure (nbSamplingMeasure α z n) :=
        isProbabilityMeasure_nbSamplingMeasure
          (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn1)
          (nbNormalizer_pos_of_pos hα0 hα1 hz hn1).ne'
      have hsupp_sum : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} = 1 := by
        have h1 : ∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} =
            ∑ x ∈ freqVecs n, nbSamplingProb α z n x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
            (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn1 x)]
        rw [h1]
        exact sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_pos hα0 hα1 hz hn1).ne'
      rw [integral_map Measurable.of_discrete.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _),
        integral_eq_sum_of_finset_support (nbSamplingMeasure α z n) (freqVecs n) hsupp_sum]
      have heval_sum :
          (∑ x ∈ freqVecs n, (nbSamplingMeasure α z n).real {x} * (x ⟨r, hn⟩ : ℝ) ^ k) =
          ∑ x ∈ freqVecs n, nbSamplingProb α z n x * (x ⟨r, hn⟩ : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [measureReal_def, nbSamplingMeasure_singleton, ENNReal.toReal_ofReal
          (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn1 x)]
      rw [heval_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hm := congrArg (Polynomial.eval (x ⟨r, hn⟩ : ℝ))
        (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ k)
      rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hm
      simp_rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hm
      rw [hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simp only [μs, hn, ↓reduceDIte]
      exact (hpois_mom k).symm

/-! ### 2. Theorem 4 (i): Pitman's $\alpha$-Diversity via NB-CPSM -/

/-- Three-term Kolmogorov distance triangle inequality (used to derive Eq. (25) in `main.tex`):
for any four measures $\mu, \nu, \rho, \pi$ on $\mathbb{R}$,
$$d_{\mathrm{Kol}}(F_\mu, F_\pi) \le d_{\mathrm{Kol}}(F_\mu, F_\nu)
  + d_{\mathrm{Kol}}(F_\nu, F_\rho) + d_{\mathrm{Kol}}(F_\rho, F_\pi).$$ -/
theorem kolmogorovCdfDist_epBlockCount_div_le (μ ν ρ π : Measure ℝ) :
    ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf μ) (ProbabilityTheory.cdf π) ≤
      ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf μ) (ProbabilityTheory.cdf ν) +
        ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf ν) (ProbabilityTheory.cdf ρ) +
        ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf ρ)
          (ProbabilityTheory.cdf π) := by
  have h1 := ProbabilityTheory.bddAbove_range_abs_cdf_sub μ ν
  have h2 := ProbabilityTheory.bddAbove_range_abs_cdf_sub ν ρ
  have h3 := ProbabilityTheory.bddAbove_range_abs_cdf_sub ρ π
  have h0 := ProbabilityTheory.bddAbove_range_abs_cdf_sub μ π
  rw [ProbabilityTheory.kolmogorovCdfDist_le_iff h0]
  intro x
  have d1 := ProbabilityTheory.abs_sub_le_kolmogorovCdfDist h1 x
  have d2 := ProbabilityTheory.abs_sub_le_kolmogorovCdfDist h2 x
  have d3 := ProbabilityTheory.abs_sub_le_kolmogorovCdfDist h3 x
  have htri1 := abs_sub_le (ProbabilityTheory.cdf μ x) (ProbabilityTheory.cdf ν x)
    (ProbabilityTheory.cdf π x)
  have htri2 := abs_sub_le (ProbabilityTheory.cdf ν x) (ProbabilityTheory.cdf ρ x)
    (ProbabilityTheory.cdf π x)
  linarith

/-- **Equation (25) of `arXiv:2111.02731v1`**: concrete three-term Kolmogorov distance
decomposition between the rescaled Ewens–Pitman block count $K_n(\alpha, \theta) / n^\alpha$,
the $S_{\alpha,\theta}$-mixed NB-CPSM law $K(\alpha, n^\alpha S_{\alpha,\theta}, n) / n^\alpha$,
the $S_{\alpha,\theta}$-mixed shifted Poisson law $(1 + P_{n^\alpha S_{\alpha,\theta}}) / n^\alpha$,
and $S_{\alpha,\theta}$. -/
theorem kolmogorovCdfDist_epBlockCount_div_sml_le (α θ : ℝ) (n : ℕ) :
    ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((epSamplingMeasure α θ n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)))
        (ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ)) ≤
      ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((epSamplingMeasure α θ n).map
              (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)))
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                  (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0)) +
        ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                  (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0))
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (ProbabilityTheory.poissonMeasure
                  (Real.toNNReal (t * (n : ℝ) ^ α))).map
                  (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0)) +
        ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (ProbabilityTheory.poissonMeasure
                  (Real.toNNReal (t * (n : ℝ) ^ α))).map
                  (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0))
          (ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ)) :=
  kolmogorovCdfDist_epBlockCount_div_le _ _ _ _

/-- Block-count mixture corollary of **Theorem 2 (i)** (`epSamplingProb_eq_integral_nbSamplingProb`,
`main.tex` line 462): $K_n(\alpha, \theta) \stackrel{d}{=} K(\alpha, \bar{X}_{\alpha,\theta,n}, n)$.
-/
theorem epBlockCount_singleton_eq_integral_barX {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((epSamplingMeasure α θ n).map blockCount).real {k} =
      ∫ z in Set.Ioi (0 : ℝ),
        ((nbSamplingMeasure α z n).map blockCount).real {k} * barXPDFReal α θ n z := by
  have hpoch_ne : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 := by
    have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
    exact (hpos (n - 1)).ne'
  have hbar_int : Integrable (barXPDFReal α θ n) volume := by
    have hprob := isProbabilityMeasure_barXMeasure hα0 hα1 hθ hn
    have hwd := barXMeasure_eq_withDensity_barXPDFReal hα0 hα1 hθ hn
    have hlt : ∫⁻ z, ENNReal.ofReal (barXPDFReal α θ n z) ∂volume < ⊤ := by
      have huniv : barXMeasure α θ n Set.univ = 1 := measure_univ
      rw [hwd, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
      rw [huniv]
      exact ENNReal.one_lt_top
    refine ⟨(measurable_barXPDFReal α θ n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hlt
    rw [Real.norm_of_nonneg (barXPDFReal_nonneg hα0 hα1 hθ hn z)]
  have hep_lhs : ((epSamplingMeasure α θ n).map blockCount).real {k} =
      ∑ x ∈ freqVecsWithBlocks n k, epSamplingProb α θ n x := by
    have hmap : ((epSamplingMeasure α θ n).map blockCount) {k} =
        epSamplingMeasure α θ n (blockCount ⁻¹' {k}) :=
      Measure.map_apply (measurable_of_countable blockCount) (measurableSet_singleton k)
    rw [Measure.real_def, hmap, epSamplingMeasure_def,
      Measure.sum_apply _ (measurableSet_preimage (measurable_of_countable blockCount)
        (measurableSet_singleton k))]
    have hterm : ∀ x : Fin n → ℕ,
        (ENNReal.ofReal (epSamplingProb α θ n x) • Measure.dirac x) (blockCount ⁻¹' {k}) =
          if x ∈ freqVecsWithBlocks n k then ENNReal.ofReal (epSamplingProb α θ n x) else 0 := by
      intro x
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x
        (measurableSet_preimage (measurable_of_countable blockCount) (measurableSet_singleton k))]
      by_cases hx : x ∈ freqVecs n <;> by_cases hblk : blockCount x = k
      · have hfw : x ∈ freqVecsWithBlocks n k :=
          mem_freqVecsWithBlocks_iff.mpr ⟨mem_freqVecs_iff.mp hx, hblk⟩
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k := fun h ↦ hblk (mem_freqVecsWithBlocks_iff.mp h).2
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk, epSamplingProb_of_not_mem hx]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := freqVecsWithBlocks n k) (fun x hx ↦ ite_eq_right hx)]
    have hsum_ite :
        (∑ x ∈ freqVecsWithBlocks n k,
          if x ∈ freqVecsWithBlocks n k then ENNReal.ofReal (epSamplingProb α θ n x) else 0) =
        ∑ x ∈ freqVecsWithBlocks n k, ENNReal.ofReal (epSamplingProb α θ n x) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
    rw [hsum_ite, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n x), ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun x _ ↦ epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n x
  have hnb_pt : ∀ z ∈ Set.Ioi (0 : ℝ),
      ((nbSamplingMeasure α z n).map blockCount).real {k} =
        ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x := by
    intro z (hz : 0 < z)
    have hmap : ((nbSamplingMeasure α z n).map blockCount) {k} =
        nbSamplingMeasure α z n (blockCount ⁻¹' {k}) :=
      Measure.map_apply (measurable_of_countable blockCount) (measurableSet_singleton k)
    rw [Measure.real_def, hmap, nbSamplingMeasure_def,
      Measure.sum_apply _ (measurableSet_preimage (measurable_of_countable blockCount)
        (measurableSet_singleton k))]
    have hterm : ∀ x : Fin n → ℕ,
        (ENNReal.ofReal (nbSamplingProb α z n x) • Measure.dirac x) (blockCount ⁻¹' {k}) =
          if x ∈ freqVecsWithBlocks n k then ENNReal.ofReal (nbSamplingProb α z n x) else 0 := by
      intro x
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x
        (measurableSet_preimage (measurable_of_countable blockCount) (measurableSet_singleton k))]
      by_cases hx : x ∈ freqVecs n <;> by_cases hblk : blockCount x = k
      · have hfw : x ∈ freqVecsWithBlocks n k :=
          mem_freqVecsWithBlocks_iff.mpr ⟨mem_freqVecs_iff.mp hx, hblk⟩
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k := fun h ↦ hblk (mem_freqVecsWithBlocks_iff.mp h).2
        simp [hfw, hblk]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk, nbSamplingProb_of_not_mem hx]
      · have hfw : x ∉ freqVecsWithBlocks n k :=
          fun h ↦ hx (mem_freqVecs_iff.mpr (mem_freqVecsWithBlocks_iff.mp h).1)
        simp [hfw, hblk]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := freqVecsWithBlocks n k) (fun x hx ↦ ite_eq_right hx)]
    have hsum_ite :
        (∑ x ∈ freqVecsWithBlocks n k,
          if x ∈ freqVecsWithBlocks n k then ENNReal.ofReal (nbSamplingProb α z n x) else 0) =
        ∑ x ∈ freqVecsWithBlocks n k, ENNReal.ofReal (nbSamplingProb α z n x) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
    rw [hsum_ite, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
      nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x), ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun x _ ↦ nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x
  have hint_x : ∀ x ∈ freqVecsWithBlocks n k,
      IntegrableOn (fun z : ℝ ↦ nbSamplingProb α z n x * barXPDFReal α θ n z)
        (Set.Ioi 0) volume := by
    intro x _
    refine hbar_int.integrableOn.mono' ?_ ?_
    · have hm : Measurable (fun z : ℝ ↦ nbSamplingProb α z n x) := by
        simp_rw [nbSamplingProb_def, nbNormalizer_def]
        by_cases hx : x ∈ freqVecs n
        · simp only [hx, ↓reduceIte]
          have h1 : Measurable (fun z : ℝ ↦
              ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * z ^ j) :=
            Finset.measurable_sum _ fun j _ ↦ by fun_prop
          exact (measurable_const.div h1).mul ((measurable_id.pow_const _).mul measurable_const)
        · simp [hx]
      exact (hm.mul (measurable_barXPDFReal α θ n)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hnn := nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn x
      have hle : nbSamplingProb α z n x ≤ 1 := by
        by_cases hx : x ∈ freqVecs n
        · rw [← sum_freqVecs_nbSamplingProb (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne']
          exact Finset.single_le_sum (fun w _ ↦ nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn w) hx
        · rw [nbSamplingProb_of_not_mem hx]; exact zero_le_one
      have hbar_nn := barXPDFReal_nonneg hα0 hα1 hθ hn z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hbar_nn]
      exact mul_le_of_le_one_left hbar_nn hle
  rw [hep_lhs]
  calc
    ∑ x ∈ freqVecsWithBlocks n k, epSamplingProb α θ n x
      = ∑ x ∈ freqVecsWithBlocks n k,
          ∫ z in Set.Ioi (0 : ℝ), nbSamplingProb α z n x * barXPDFReal α θ n z :=
        Finset.sum_congr rfl fun x _ ↦ epSamplingProb_eq_integral_nbSamplingProb hα0 hα1 hθ hn x
    _ = ∫ z in Set.Ioi (0 : ℝ),
          ∑ x ∈ freqVecsWithBlocks n k, nbSamplingProb α z n x * barXPDFReal α θ n z :=
        (integral_finsetSum (freqVecsWithBlocks n k) hint_x).symm
    _ = ∫ z in Set.Ioi (0 : ℝ),
          ((nbSamplingMeasure α z n).map blockCount).real {k} * barXPDFReal α θ n z := by
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
        rw [hnb_pt z hz, Finset.sum_mul]

private lemma tendsto_term3_kolmogorov_poisson_sml {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (ProbabilityTheory.poissonMeasure
                (Real.toNNReal (t * (n : ℝ) ^ α))).map
                (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0))
        (ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ)))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (scaledMittagLefflerMeasure α θ) :=
    isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  let S : ProbabilityMeasure ℝ :=
    ⟨scaledMittagLefflerMeasure α θ, isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩
  have : NullSingletonClass (S : Measure ℝ) := nullSingletonClass_scaledMittagLefflerMeasure α θ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη_ev⟩ :=
    MeasureTheory.ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto
      (μ := S) (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ S) atTop (𝓝 S))
      (by positivity : 0 < ε / 3)
  have hS_small : ∀ c : ℝ,
      (scaledMittagLefflerMeasure α θ).real (Set.Icc (c - η) (c + η)) < ε / 3 := by
    obtain ⟨N₀, h⟩ := eventually_atTop.mp hη_ev
    exact h N₀ le_rfl
  let κ₂ : ℕ → ℝ → Measure ℝ := fun n t ↦
    if 0 < t then
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map
        (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
    else Measure.dirac 0
  let tail : ℕ → ℝ → ℝ := fun n t ↦ (κ₂ n t).real {y : ℝ | η < |y - t|}
  have hk₂_prob : ∀ n : ℕ, ∀ t : ℝ, IsProbabilityMeasure (κ₂ n t) := by
    intro n t
    by_cases ht : 0 < t
    · dsimp only [κ₂]; rw [ite_eq_left ht]
      exact isProbabilityMeasure_map_of_discrete _ inferInstance _
    · dsimp only [κ₂]; rw [ite_eq_right ht]; infer_instance
  have htail_meas : ∀ n : ℕ, Measurable (tail n) := by
    intro n
    have hfun : tail n = fun t : ℝ ↦
        if 0 < t then
          (∑' k : ℕ,
            if η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t| then
              ENNReal.ofReal (Real.exp (-((Real.toNNReal (t * (n : ℝ) ^ α) : ℝ))) *
                (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) ^ k / (k ! : ℝ))
            else 0).toReal
        else if η < |0 - t| then 1 else 0 := by
      ext t
      dsimp only [tail, κ₂]
      by_cases ht : 0 < t
      · rw [ite_eq_left ht, ite_eq_left ht]
        have hS_meas : MeasurableSet {y : ℝ | η < |y - t|} :=
          measurableSet_lt measurable_const (by fun_prop)
        rw [Measure.real_def, Measure.map_apply Measurable.of_discrete hS_meas,
          ProbabilityTheory.poissonMeasure, Measure.sum_apply _ (Measurable.of_discrete hS_meas)]
        congr 1
        refine tsum_congr fun k ↦ ?_
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' k (Measurable.of_discrete hS_meas)]
        by_cases hk : η < |(1 + (k : ℝ)) / (n : ℝ) ^ α - t| <;> simp [hk]
      · rw [ite_eq_right ht, ite_eq_right ht]
        have hS_meas : MeasurableSet {y : ℝ | η < |y - t|} :=
          measurableSet_lt measurable_const (by fun_prop)
        rw [Measure.real_def, Measure.dirac_apply' 0 hS_meas]
        by_cases h0 : η < |t| <;> simp [h0]
    rw [hfun]
    refine Measurable.ite measurableSet_Ioi ?_ ?_
    · refine Measurable.ennreal_toReal (Measurable.tsum fun k ↦ ?_)
      have hset : MeasurableSet {t : ℝ | η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t|} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hto : Measurable (fun t : ℝ ↦ (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ)) :=
        (measurable_id.mul measurable_const).real_toNNReal.coe_nnreal_real
      have hite : (fun t : ℝ ↦
          if η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t| then
            ENNReal.ofReal (Real.exp (-((Real.toNNReal (t * (n : ℝ) ^ α) : ℝ))) *
              (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) ^ k / (k ! : ℝ))
          else 0) = fun t ↦ if t ∈ {t : ℝ | η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t|} then
            ENNReal.ofReal (Real.exp (-((Real.toNNReal (t * (n : ℝ) ^ α) : ℝ))) *
              (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) ^ k / (k ! : ℝ))
          else 0 := rfl
      rw [hite]
      exact Measurable.ite hset
        (Measurable.ennreal_ofReal
          ((((Real.continuous_exp.measurable.comp hto.neg).mul (hto.pow_const k))).div_const _))
        measurable_const
    · have hset : MeasurableSet {t : ℝ | η < |0 - t|} :=
        measurableSet_lt measurable_const (by fun_prop)
      exact Measurable.ite hset measurable_const measurable_const
  have htail_lim :
      Tendsto (fun n : ℕ ↦ ∫ t : ℝ, tail n t ∂(scaledMittagLefflerMeasure α θ)) atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) ∂(scaledMittagLefflerMeasure α θ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ (htail_meas n).aestronglyMeasurable) ?_
      (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun n ↦ ae_of_all _ fun t ↦ ?_
      have := hk₂_prob n t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · filter_upwards [ae_pos_scaledMittagLefflerMeasure α θ] with t (ht : 0 < t)
      have hcheb : ∀ n : ℕ, 1 ≤ n →
          tail n t ≤ (2 * t / (n : ℝ) ^ α + 2 / ((n : ℝ) ^ α) ^ 2) / η ^ 2 := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
        let r : ℝ≥0 := Real.toNNReal (t * (n : ℝ) ^ α)
        have hr_eq : (r : ℝ) = t * (n : ℝ) ^ α :=
          Real.coe_toNNReal _ (mul_nonneg ht.le hna_pos.le)
        let A : Set ℕ := {k : ℕ | η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t|}
        have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
        have hS_meas : MeasurableSet {y : ℝ | η < |y - t|} :=
          measurableSet_lt measurable_const (by fun_prop)
        have htail_A : tail n t = (ProbabilityTheory.poissonMeasure r).real A := by
          dsimp only [tail, κ₂]
          rw [ite_eq_left ht, Measure.real_def, Measure.real_def,
            Measure.map_apply Measurable.of_discrete hS_meas]
          rfl
        have hint_sq :
            Integrable (fun k : ℕ ↦ (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2)
              (ProbabilityTheory.poissonMeasure r) := by
          have h2 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2)
            (by norm_num)
          have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1)
            (by norm_num)
          have h0 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (ProbabilityTheory.poissonMeasure r) :=
            integrable_const 1
          have hkr : Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2)
              (ProbabilityTheory.poissonMeasure r) := by
            have hsub : (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) =
                fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) - (2 * (r : ℝ)) * (k : ℝ) ^ (1 : ℝ) +
                  (r : ℝ) ^ 2 * 1 := by
              ext k; simp only [Real.rpow_two, Real.rpow_one]; ring
            rw [hsub]
            exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)
          exact ((hkr.const_mul 2).add (integrable_const (2 : ℝ))).div_const _
        have hmarkov : η ^ 2 * (ProbabilityTheory.poissonMeasure r).real A ≤
            ∫ k : ℕ, (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2
              ∂(ProbabilityTheory.poissonMeasure r) := by
          calc
            η ^ 2 * (ProbabilityTheory.poissonMeasure r).real A
              = ∫ _ in A, η ^ 2 ∂(ProbabilityTheory.poissonMeasure r) := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ k in A, (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2
                  ∂(ProbabilityTheory.poissonMeasure r) := by
                  refine setIntegral_mono_on integrableOn_const hint_sq.integrableOn hA_meas ?_
                  intro k (hk : η < |((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t|)
                  have hsq1 : η ^ 2 ≤ (((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t) ^ 2 := by
                    simpa [sq_abs] using pow_le_pow_left₀ hη.le hk.le 2
                  have hrew : ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α - t =
                      (((k : ℝ) - (r : ℝ)) + 1) / (n : ℝ) ^ α := by
                    push_cast [hr_eq]
                    field_simp [hna_pos.ne']
                    ring
                  have hsq2 : ((((k : ℝ) - (r : ℝ)) + 1) / (n : ℝ) ^ α) ^ 2 ≤
                      (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2 := by
                    rw [div_pow]
                    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                    nlinarith [sq_nonneg (((k : ℝ) - (r : ℝ)) - 1)]
                  rw [hrew] at hsq1
                  exact hsq1.trans hsq2
            _ ≤ ∫ k : ℕ, (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2
                  ∂(ProbabilityTheory.poissonMeasure r) :=
                  setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ by positivity)
        have hmean : ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.poissonMeasure r) = (r : ℝ) :=
          TauCeti.Probability.integral_natCast_poissonMeasure r
        have hvar : ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂(ProbabilityTheory.poissonMeasure r) =
            (r : ℝ) := by
          have hv := TauCeti.Probability.variance_natCast_poissonMeasure r
          rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
            hmean] at hv
          exact hv
        have hint_val : ∫ k : ℕ, (2 * ((k : ℝ) - (r : ℝ)) ^ 2 + 2) / ((n : ℝ) ^ α) ^ 2
            ∂(ProbabilityTheory.poissonMeasure r) =
            2 * t / (n : ℝ) ^ α + 2 / ((n : ℝ) ^ α) ^ 2 := by
          have hkr : Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2)
              (ProbabilityTheory.poissonMeasure r) := by
            have h2 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2)
              (by norm_num)
            have h1 := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1)
              (by norm_num)
            have h0 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (ProbabilityTheory.poissonMeasure r) :=
              integrable_const 1
            have hsub : (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) =
                fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) - (2 * (r : ℝ)) * (k : ℝ) ^ (1 : ℝ) +
                  (r : ℝ) ^ 2 * 1 := by
              ext k; simp only [Real.rpow_two, Real.rpow_one]; ring
            rw [hsub]
            exact (h2.sub (h1.const_mul _)).add (h0.const_mul _)
          rw [integral_div, integral_add (hkr.const_mul 2) (integrable_const 2),
            integral_const_mul, integral_const, hvar, hr_eq]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          field_simp [hna_pos.ne']
        rw [htail_A]
        rw [hint_val] at hmarkov
        exact (le_div_iff₀' (sq_pos_of_pos hη)).mpr hmarkov
      have hrate_lim :
          Tendsto (fun n : ℕ ↦ (2 * t / (n : ℝ) ^ α + 2 / ((n : ℝ) ^ α) ^ 2) / η ^ 2)
            atTop (𝓝 0) := by
        have hna_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
          (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
        have ht1 : Tendsto (fun n : ℕ ↦ 2 * t / (n : ℝ) ^ α) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hna_top
        have ht2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) ^ α) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hna_top)
        simpa using (ht1.add ht2).div_const (η ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_lim
        (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact hcheb n hn
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let ρ_n : Measure ℝ := (scaledMittagLefflerMeasure α θ).bind (κ₂ n)
  obtain ⟨hρ_prob, hρ_real⟩ := bind_isProbabilityMeasure_and_measureReal_Iic
    (scaledMittagLefflerMeasure α θ) (κ₂ n) (measurable_shiftedPoisson_div_kernel α n) (hk₂_prob n)
  have : IsProbabilityMeasure ρ_n := hρ_prob
  have htail_int : Integrable (tail n) (scaledMittagLefflerMeasure α θ) := by
    refine (integrable_const (1 : ℝ)).mono' (htail_meas n).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have := hk₂_prob n t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have htail_lt : ∫ t : ℝ, tail n t ∂(scaledMittagLefflerMeasure α θ) < ε / 3 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg)] at h1
    exact h1
  have hkol_le : ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf ρ_n)
      (ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ)) ≤
      ∫ t : ℝ, tail n t ∂(scaledMittagLefflerMeasure α θ) + ε / 3 := by
    rw [ProbabilityTheory.kolmogorovCdfDist_le_iff
      (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _)]
    intro x
    have hS_cdf : ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ) x =
        ∫ t : ℝ, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t
          ∂(scaledMittagLefflerMeasure α θ) := by
      rw [ProbabilityTheory.cdf_eq_real _ x, integral_indicator measurableSet_Iic,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hS_icc : (scaledMittagLefflerMeasure α θ).real (Set.Icc (x - η) (x + η)) =
        ∫ t : ℝ, (Set.Icc (x - η) (x + η)).indicator (fun _ ↦ (1 : ℝ)) t
          ∂(scaledMittagLefflerMeasure α θ) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    have hint_k : Integrable (fun t : ℝ ↦ (κ₂ n t).real (Set.Iic x))
        (scaledMittagLefflerMeasure α θ) := by
      refine (integrable_const (1 : ℝ)).mono'
        (Measurable.ennreal_toReal
          ((Measure.measurable_coe measurableSet_Iic).comp
            (measurable_shiftedPoisson_div_kernel α n))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      have := hk₂_prob n t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hint_iic : Integrable (fun t : ℝ ↦ (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t)
        (scaledMittagLefflerMeasure α θ) :=
      (integrable_const 1).indicator measurableSet_Iic
    have hint_icc : Integrable (fun t : ℝ ↦ (Set.Icc (x - η) (x + η)).indicator (fun _ ↦ (1 : ℝ)) t)
        (scaledMittagLefflerMeasure α θ) :=
      (integrable_const 1).indicator measurableSet_Icc
    rw [ProbabilityTheory.cdf_eq_real ρ_n x, hρ_real x, hS_cdf, ← integral_sub hint_k hint_iic]
    calc
      |∫ t : ℝ, ((κ₂ n t).real (Set.Iic x) - (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t)
          ∂(scaledMittagLefflerMeasure α θ)|
        ≤ ∫ t : ℝ, |(κ₂ n t).real (Set.Iic x) - (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t|
            ∂(scaledMittagLefflerMeasure α θ) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun t : ℝ ↦ (κ₂ n t).real (Set.Iic x) - (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t)
      _ ≤ ∫ t : ℝ, (tail n t + (Set.Icc (x - η) (x + η)).indicator (fun _ ↦ (1 : ℝ)) t)
            ∂(scaledMittagLefflerMeasure α θ) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (htail_int.add hint_icc) (ae_of_all _ fun t ↦ ?_)
            dsimp only
            have := hk₂_prob n t
            by_cases ht_icc : t ∈ Set.Icc (x - η) (x + η)
            · rw [Set.indicator_of_mem ht_icc]
              have h1 :
                  |(κ₂ n t).real (Set.Iic x) - (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) t| ≤
                    1 := by
                have hk_le : 0 ≤ (κ₂ n t).real (Set.Iic x) ∧ (κ₂ n t).real (Set.Iic x) ≤ 1 :=
                  ⟨measureReal_nonneg, measureReal_le_one⟩
                by_cases htx : t ∈ Set.Iic x
                · rw [Set.indicator_of_mem htx, abs_le]; constructor <;> linarith
                · rw [Set.indicator_of_notMem htx, sub_zero, abs_of_nonneg hk_le.1]; exact hk_le.2
              exact h1.trans (le_add_of_nonneg_left measureReal_nonneg)
            · rw [Set.indicator_of_notMem ht_icc, add_zero]
              simp only [Set.mem_Icc, not_and, not_le] at ht_icc
              by_cases htl : t < x - η
              · have htx : t ∈ Set.Iic x := by change t ≤ x; linarith
                rw [Set.indicator_of_mem htx,
                  abs_of_nonpos (sub_nonpos.mpr measureReal_le_one), neg_sub]
                have hcompl : 1 - (κ₂ n t).real (Set.Iic x) = (κ₂ n t).real (Set.Ioi x) := by
                  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
                rw [hcompl]
                refine measureReal_mono fun y (hy : x < y) ↦ ?_
                change η < |y - t|
                rw [abs_of_pos (by linarith)]
                linarith
              · have htr : x + η < t := ht_icc (not_lt.mp htl)
                have htx : t ∉ Set.Iic x := by change ¬ t ≤ x; linarith
                rw [Set.indicator_of_notMem htx, sub_zero, abs_of_nonneg measureReal_nonneg]
                refine measureReal_mono fun y (hy : y ≤ x) ↦ ?_
                change η < |y - t|
                rw [abs_of_neg (by linarith)]
                linarith
      _ = ∫ t : ℝ, tail n t ∂(scaledMittagLefflerMeasure α θ) +
            (scaledMittagLefflerMeasure α θ).real (Set.Icc (x - η) (x + η)) := by
            rw [integral_add htail_int hint_icc, hS_icc]
      _ ≤ ∫ t : ℝ, tail n t ∂(scaledMittagLefflerMeasure α θ) + ε / 3 :=
            add_le_add le_rfl (hS_small x).le
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg ((abs_nonneg _).trans
      (ProbabilityTheory.abs_sub_le_kolmogorovCdfDist
        (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _) 0))]
  linarith

/-- **Theorem 4 (i) of `arXiv:2111.02731v1` (`main.tex` lines 447–498, Eqs. (22), (24), (25))**:
Pitman's $\alpha$-diversity weak limit for $\alpha \in (0, 1)$ and $\theta > -\alpha$:
$$\frac{K_n(\alpha, \theta)}{n^\alpha} \stackrel{w}{\longrightarrow} S_{\alpha, \theta}$$
in `ProbabilityMeasure ℝ` as $n \to \infty$, proved via Theorem 2 (i)
(`epBlockCount_singleton_eq_integral_barX`), Eq. (24)
(`tendsto_tvDist_nbBlockCount_shifted_poisson`), Eq. (25)
(`kolmogorovCdfDist_epBlockCount_div_sml_le`), and Scheffé $L^1$ convergence of
$d_n(t) / d_n^*(t)$ (`tendsto_integral_abs_sub_dStar`). -/
theorem tendsto_epBlockCount_div_rpow_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto
      (fun n : ℕ ↦
        (⟨(epSamplingMeasure α θ n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α),
          by
            have : IsProbabilityMeasure (epSamplingMeasure α θ n) := by
              by_cases hn : 1 ≤ n
              · refine isProbabilityMeasure_epSamplingMeasure hn
                  (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n) ?_
                have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
                exact (hpos (n - 1)).ne'
              · have hn0 : n = 0 := by omega
                subst hn0
                refine ⟨by
                  rw [epSamplingMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
                  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
                    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
                  rw [tsum_eq_single (0 : Fin 0 → ℕ)
                    (fun y hy ↦ absurd (Subsingleton.elim y 0) hy)]
                  simp [epSamplingProb, freqVecs_zero, epAscendingProd, epBlockWeightOne,
                    blockCount]⟩
            exact isProbabilityMeasure_map_of_discrete _ inferInstance _⟩ :
          ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨scaledMittagLefflerMeasure α θ,
          isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩) := by
  have : IsProbabilityMeasure (scaledMittagLefflerMeasure α θ) :=
    isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  let S : ProbabilityMeasure ℝ :=
    ⟨scaledMittagLefflerMeasure α θ, isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩
  have : NullSingletonClass (S : Measure ℝ) := nullSingletonClass_scaledMittagLefflerMeasure α θ
  refine (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_kolmogorovCdfDist (μ := S)).mpr ?_
  have h1 := tendsto_kolmogorovCdfDist_ep_nb_mix hα0 hα1 hθ
  have h2 := tendsto_kolmogorovCdfDist_nb_mix_poisson_mix hα0 hα1 hθ
  have h3 := tendsto_term3_kolmogorov_poisson_sml hα0 hα1 hθ
  have hsum : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((epSamplingMeasure α θ n).map
              (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)))
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                  (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0)) +
        ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                  (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0))
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (ProbabilityTheory.poissonMeasure
                  (Real.toNNReal (t * (n : ℝ) ^ α))).map
                  (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0)) +
        ProbabilityTheory.kolmogorovCdfDist
          (ProbabilityTheory.cdf
            ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
              if 0 < t then
                (ProbabilityTheory.poissonMeasure
                  (Real.toNNReal (t * (n : ℝ) ^ α))).map
                  (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
              else Measure.dirac 0))
          (ProbabilityTheory.cdf (scaledMittagLefflerMeasure α θ)))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n ↦
      (abs_nonneg _).trans
        (ProbabilityTheory.abs_sub_le_kolmogorovCdfDist
          (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _) 0)) ?_
  exact Eventually.of_forall fun n ↦ kolmogorovCdfDist_epBlockCount_div_sml_le α θ n

end

end Papers.arxiv_2111_02731
