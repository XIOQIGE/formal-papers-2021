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

/-!
# Positive-Regime Coordinate Limits & Pitman's $\alpha$-Diversity (`arXiv:2111.02731v1`, Section 2)

This module completes the positive-regime ($\alpha \in (0, 1)$, $z > 0$, $\theta > -\alpha$) weak
limit theorems of Dolera and Favaro (`arXiv:2111.02731v1`, Section 2):

1. **Theorem 1 (i), coordinate counts (`tendsto_nbCoord_pos`)**:
   for $\alpha \in (0, 1)$, $z > 0$, and every $r \in \mathbb{N}$,
   $$M_{r+1}(\alpha, z, n) \stackrel{w}{\longrightarrow}
     P_{\alpha (1-\alpha)_{(r)} z / (r+1)!}$$
   in `ProbabilityMeasure ℝ` as $n \to \infty$.
2. **Three-term Kolmogorov distance decomposition (`kolmogorovCdfDist_epBlockCount_div_le`) &
Theorem 3 (i) (`tendsto_epBlockCount_div_rpow_pos`)**:
   Pitman's $\alpha$-diversity weak limit
   $$\frac{K_n(\alpha, \theta)}{n^\alpha} \stackrel{w}{\longrightarrow} S_{\alpha, \theta}$$
   in `ProbabilityMeasure ℝ` as $n \to \infty$.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

@[expose] public section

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

/-! ### 2. Theorem 3 (i): Pitman's $\alpha$-Diversity via NB-CPSM -/

/-- Three-term Kolmogorov distance decomposition (`main.tex`):
for any four finite/probability measures $\mu, \nu, \rho, \pi$ on $\mathbb{R}$,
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

private lemma ascPochhammer_eval_shift_sub_pow (b : ℝ) (s : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      (ascPochhammer ℝ s).eval (b + x) - x ^ s = ∑ j ∈ Finset.range s, c j * x ^ j := by
  induction s with
  | zero =>
    refine ⟨fun _ ↦ 0, fun x ↦ by simp⟩
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun j ↦ (if j < s then (b + (s : ℝ)) * c j else 0) +
        (if 1 ≤ j then c (j - 1) else 0) +
        (if j = s then b + (s : ℝ) else 0), fun x ↦ ?_⟩
    have hstep :
        (ascPochhammer ℝ (s + 1)).eval (b + x) - x ^ (s + 1) =
          (b + (s : ℝ)) * ((ascPochhammer ℝ s).eval (b + x) - x ^ s) +
            x * ((ascPochhammer ℝ s).eval (b + x) - x ^ s) +
            (b + (s : ℝ)) * x ^ s := by
      rw [ascPochhammer_succ_eval, pow_succ]
      ring
    rw [hstep, hc x]
    have h1 :
        ∑ j ∈ Finset.range (s + 1),
            (if j < s then (b + (s : ℝ)) * c j else 0) * x ^ j =
          (b + (s : ℝ)) * (∑ j ∈ Finset.range s, c j * x ^ j) := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl s), zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Finset.mem_range.mp hj)]
      ring
    have h2 :
        ∑ j ∈ Finset.range (s + 1),
            (if 1 ≤ j then c (j - 1) else 0) * x ^ j =
          x * (∑ j ∈ Finset.range s, c j * x ^ j) := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega : ¬ 1 ≤ 0), zero_mul, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_left (by omega : 1 ≤ j + 1), Nat.add_sub_cancel, pow_succ']
      ring
    have h3 :
        ∑ j ∈ Finset.range (s + 1), (if j = s then b + (s : ℝ) else 0) * x ^ j =
          (b + (s : ℝ)) * x ^ s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs
        rw [ite_eq_right hjs, zero_mul]
      · intro hs
        exact False.elim (hs (Finset.mem_range.mpr (Nat.lt_succ_self s)))
    have hsplit :
        ∑ j ∈ Finset.range (s + 1),
            ((if j < s then (b + (s : ℝ)) * c j else 0) +
              (if 1 ≤ j then c (j - 1) else 0) +
              (if j = s then b + (s : ℝ) else 0)) * x ^ j =
          (∑ j ∈ Finset.range (s + 1), (if j < s then (b + (s : ℝ)) * c j else 0) * x ^ j) +
          (∑ j ∈ Finset.range (s + 1), (if 1 ≤ j then c (j - 1) else 0) * x ^ j) +
          (∑ j ∈ Finset.range (s + 1), (if j = s then b + (s : ℝ) else 0) * x ^ j) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3]

private lemma ascPochhammer_eval_add_comm_mul (a : ℝ) (s m : ℕ) :
    (ascPochhammer ℝ s).eval (a + (m : ℝ)) * (ascPochhammer ℝ m).eval a =
      (ascPochhammer ℝ s).eval a * (ascPochhammer ℝ m).eval (a + (s : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hm1 : (ascPochhammer ℝ m).eval (a + (s : ℝ)) * (a + (s : ℝ) + (m : ℝ)) =
        (ascPochhammer ℝ (m + 1)).eval (a + (s : ℝ)) := by
      rw [ascPochhammer_succ_eval]
    calc
      (ascPochhammer ℝ s).eval (a + (m : ℝ)) * (a + (m : ℝ) + (s : ℝ)) *
          (ascPochhammer ℝ m).eval a
        = ((ascPochhammer ℝ s).eval (a + (m : ℝ)) * (ascPochhammer ℝ m).eval a) *
            (a + (s : ℝ) + (m : ℝ)) := by ring
      _ = (ascPochhammer ℝ s).eval a *
            ((ascPochhammer ℝ m).eval (a + (s : ℝ)) * (a + (s : ℝ) + (m : ℝ))) := by
          rw [ih]; ring
      _ = (ascPochhammer ℝ s).eval a * (ascPochhammer ℝ (m + 1)).eval (a + (s : ℝ)) := by
          rw [hm1]
      _ = (ascPochhammer ℝ s).eval a * (a + (s : ℝ)) *
            (ascPochhammer ℝ m).eval (a + ((s + 1 : ℕ) : ℝ)) := by
          rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          simp only [Nat.cast_add, Nat.cast_one]
          ring_nf

/-- **Theorem 3 (i)** (`main.tex`): for $\alpha \in (0, 1)$ and
$\theta > -\alpha$, Pitman's $\alpha$-diversity limit holds:
$$\frac{K_n(\alpha, \theta)}{n^\alpha} \stackrel{w}{\longrightarrow} S_{\alpha, \theta}$$
in `ProbabilityMeasure ℝ` as $n \to \infty$. -/
theorem tendsto_epBlockCount_div_rpow_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (⟨(epSamplingMeasure α θ n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_epSamplingMeasure hn
              (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n)
              (by
                have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
                exact (hpos (n - 1)).ne')) _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨scaledMittagLefflerMeasure α θ,
          isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩ : ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨scaledMittagLefflerMeasure α θ,
          isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩) := by
  have hpoch_θ1 : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
  let μ_lim : ProbabilityMeasure ℝ :=
    ⟨scaledMittagLefflerMeasure α θ,
      isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if hn : 1 ≤ n then
      ⟨(epSamplingMeasure α θ n).map
          (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α),
        isProbabilityMeasure_map_of_discrete _
          (isProbabilityMeasure_epSamplingMeasure hn
            (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n)
            (hpoch_θ1 (n - 1)).ne') _⟩
    else μ_lim
  change Tendsto μs atTop (𝓝 μ_lim)
  refine ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    (isMomentDeterminate_scaledMittagLefflerMeasure hα0 hα1 hθ) ?_ ?_
  · intro k
    refine Eventually.of_forall fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [μs, hn, ↓reduceDIte]
      exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
        Measurable.of_discrete.aemeasurable).2
        (integrable_epSamplingMeasure_pos hα0 hα1 hθ hn _)
    · simp only [μs, hn, ↓reduceDIte, μ_lim]
      exact integrable_pow_scaledMittagLefflerMeasure hα0 hα1 hθ k
  · have hα_ne : α ≠ 0 := hα0.ne'
    have hθα1 : 0 < θ / α + 1 := by
      have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
      linarith
    have hshifted_id : ∀ s n : ℕ, 1 ≤ n →
        (∑ x ∈ freqVecs n,
          ((ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ))) * epSamplingProb α θ n x) =
        (ascPochhammer ℝ s).eval (θ / α + 1) *
          ((Real.Gamma (θ + 1) / Real.Gamma (θ + (s : ℝ) * α + 1)) *
            (Real.Gamma (θ + (s : ℝ) * α + (n : ℝ)) / Real.Gamma (θ + (n : ℝ)))) := by
      intro s n hn
      have hprod_poch : ∀ k : ℕ, 1 ≤ k →
          ((ascPochhammer ℝ s).eval (θ / α + (k : ℝ))) * epAscendingProd α (θ + α) (k - 1) =
            (ascPochhammer ℝ s).eval (θ / α + 1) *
              epAscendingProd α (θ + (s : ℝ) * α + α) (k - 1) := by
        intro k hk1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, epAscendingProd_eq_pow_mul_ascPochhammer hα_ne,
          epAscendingProd_eq_pow_mul_ascPochhammer hα_ne]
        have harg1 : (θ + α) / α = θ / α + 1 := by field_simp [hα_ne]
        have harg2 : (θ + (s : ℝ) * α + α) / α = θ / α + 1 + (s : ℝ) := by
          field_simp [hα_ne]; ring
        rw [harg1, harg2]
        have hadd_assoc : θ / α + ((m + 1 : ℕ) : ℝ) = (θ / α + 1) + (m : ℝ) := by
          push_cast; ring
        rw [hadd_assoc]
        have hpoch_add := ascPochhammer_eval_add_comm_mul (θ / α + 1) s m
        calc
          (ascPochhammer ℝ s).eval ((θ / α + 1) + (m : ℝ)) *
              (α ^ m * (ascPochhammer ℝ m).eval (θ / α + 1))
            = α ^ m * ((ascPochhammer ℝ s).eval ((θ / α + 1) + (m : ℝ)) *
                (ascPochhammer ℝ m).eval (θ / α + 1)) := by ring
          _ = α ^ m * ((ascPochhammer ℝ s).eval (θ / α + 1) *
                (ascPochhammer ℝ m).eval (θ / α + 1 + (s : ℝ))) := by rw [hpoch_add]
          _ = (ascPochhammer ℝ s).eval (θ / α + 1) *
                (α ^ m * (ascPochhammer ℝ m).eval (θ / α + 1 + (s : ℝ))) := by ring
      have hden_ne : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
        (hpoch_θ1 (n - 1)).ne'
      have hsum1 :
          (∑ x ∈ freqVecs n,
            ((ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ))) * epSamplingProb α θ n x) =
          ((ascPochhammer ℝ s).eval (θ / α + 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1)) *
            ∑ x ∈ freqVecs n,
              (n ! : ℝ) * epAscendingProd α (θ + (s : ℝ) * α + α) (blockCount x - 1) *
                epBlockWeightOne α x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hbc := blockCount_pos_of_mem_freqVecs hn hx
        rw [epSamplingProb_def, ite_eq_left hx]
        have hp := hprod_poch (blockCount x) hbc
        calc
          (ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ)) *
              ((n ! : ℝ) * epAscendingProd α (θ + α) (blockCount x - 1) *
                epBlockWeightOne α x / (ascPochhammer ℝ (n - 1)).eval (θ + 1))
            = ((n ! : ℝ) * (((ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ))) *
                epAscendingProd α (θ + α) (blockCount x - 1)) * epBlockWeightOne α x) /
                (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by ring
          _ = ((n ! : ℝ) * ((ascPochhammer ℝ s).eval (θ / α + 1) *
                epAscendingProd α (θ + (s : ℝ) * α + α) (blockCount x - 1)) *
                epBlockWeightOne α x) / (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by rw [hp]
          _ = ((ascPochhammer ℝ s).eval (θ / α + 1) / (ascPochhammer ℝ (n - 1)).eval (θ + 1)) *
                ((n ! : ℝ) * epAscendingProd α (θ + (s : ℝ) * α + α) (blockCount x - 1) *
                  epBlockWeightOne α x) := by ring
      have hden_s_pos : 0 < (ascPochhammer ℝ (n - 1)).eval (θ + (s : ℝ) * α + 1) := by
        have hpos_arg : 0 < θ + (s : ℝ) * α + 1 := by
          have : 0 ≤ (s : ℝ) * α := mul_nonneg (Nat.cast_nonneg s) hα0.le
          linarith
        induction (n - 1) with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
      have hsum2 :
          (∑ x ∈ freqVecs n,
            (n ! : ℝ) * epAscendingProd α (θ + (s : ℝ) * α + α) (blockCount x - 1) *
              epBlockWeightOne α x) =
          (ascPochhammer ℝ (n - 1)).eval (θ + (s : ℝ) * α + 1) := by
        have h1 := sum_freqVecs_epSamplingProb (α := α) (θ := θ + (s : ℝ) * α) hn hden_s_pos.ne'
        have hrew :
            ∑ x ∈ freqVecs n, epSamplingProb α (θ + (s : ℝ) * α) n x =
              (∑ x ∈ freqVecs n,
                (n ! : ℝ) * epAscendingProd α (θ + (s : ℝ) * α + α) (blockCount x - 1) *
                  epBlockWeightOne α x) /
                (ascPochhammer ℝ (n - 1)).eval (θ + (s : ℝ) * α + 1) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [epSamplingProb_def, ite_eq_left hx]
        rw [hrew, div_eq_iff hden_s_pos.ne', one_mul] at h1
        exact h1
      have hgamma_n1 :
          (ascPochhammer ℝ (n - 1)).eval (θ + 1) =
            Real.Gamma (θ + (n : ℝ)) / Real.Gamma (θ + 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Nat.succ_sub_one, Nat.cast_succ,
          show θ + ((m : ℝ) + 1) = (θ + 1) + (m : ℝ) by ring]
        exact (gamma_add_nat_div_gamma (by linarith) m).symm
      have hgamma_n2 :
          (ascPochhammer ℝ (n - 1)).eval (θ + (s : ℝ) * α + 1) =
            Real.Gamma (θ + (s : ℝ) * α + (n : ℝ)) / Real.Gamma (θ + (s : ℝ) * α + 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hpos : 0 < θ + (s : ℝ) * α + 1 := by
          have : 0 ≤ (s : ℝ) * α := mul_nonneg (Nat.cast_nonneg s) hα0.le
          linarith
        rw [Nat.succ_sub_one, Nat.cast_succ,
          show θ + (s : ℝ) * α + ((m : ℝ) + 1) = (θ + (s : ℝ) * α + 1) + (m : ℝ) by ring]
        exact (gamma_add_nat_div_gamma hpos m).symm
      rw [hsum1, hsum2, hgamma_n1, hgamma_n2]
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hΓ1_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < θ + 1)).ne'
      have hΓ2_ne := (Real.Gamma_pos_of_pos (by linarith : 0 < θ + (n : ℝ))).ne'
      have hΓ3_ne : Real.Gamma (θ + (s : ℝ) * α + 1) ≠ 0 := by
        have : 0 ≤ (s : ℝ) * α := mul_nonneg (Nat.cast_nonneg s) hα0.le
        exact (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hΓ1_ne, hΓ2_ne, hΓ3_ne]
    have hshifted_lim : ∀ s : ℕ,
        Tendsto (fun n : ℕ ↦
          if 1 ≤ n then
            (∑ x ∈ freqVecs n,
              ((ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ))) * epSamplingProb α θ n x) /
              ((n : ℝ) ^ α) ^ s
          else ∫ x : ℝ, x ^ s ∂(μ_lim : Measure ℝ))
          atTop (𝓝 (∫ x : ℝ, x ^ s ∂(μ_lim : Measure ℝ))) := by
      intro s
      have hgamma_lim := tendsto_gamma_add_div_gamma_add_mul_rpow (θ + (s : ℝ) * α) θ
      have hmul_lim := hgamma_lim.const_mul (∫ x : ℝ, x ^ s ∂(μ_lim : Measure ℝ))
      rw [mul_one] at hmul_lim
      refine hmul_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ite_eq_left hn, hshifted_id s n hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpoch_s :
          (ascPochhammer ℝ s).eval (θ / α + 1) =
            Real.Gamma (θ / α + (s : ℝ) + 1) / Real.Gamma (θ / α + 1) := by
        rw [show θ / α + (s : ℝ) + 1 = (θ / α + 1) + (s : ℝ) by ring]
        exact (gamma_add_nat_div_gamma hθα1 s).symm
      have hpow_eq : ((n : ℝ) ^ α) ^ s = (n : ℝ) ^ ((θ + (s : ℝ) * α) - θ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ α) s, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
      change (∫ x : ℝ, x ^ s ∂scaledMittagLefflerMeasure α θ) * _ = _
      rw [integral_pow_scaledMittagLefflerMeasure hα0 hα1 hθ s, hpoch_s, hpow_eq]
      ring_nf
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      obtain ⟨c, hc⟩ := ascPochhammer_eval_shift_sub_pow (θ / α) s
      have hlower_lim :
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range s,
              (c j / ((n : ℝ) ^ α) ^ (s - j)) *
                (∫ x : ℝ, x ^ j ∂(μs n : Measure ℝ)))
            atTop (𝓝 0) := by
        have hsum_ind :
            ∀ u : Finset ℕ, (∀ j ∈ u, j < s) →
              Tendsto (fun n : ℕ ↦
                ∑ j ∈ u,
                  (c j / ((n : ℝ) ^ α) ^ (s - j)) *
                    (∫ x : ℝ, x ^ j ∂(μs n : Measure ℝ)))
                atTop (𝓝 0) := by
          intro u
          induction u using Finset.induction_on with
          | empty => intro _; simp
          | insert a u ha ih_u =>
            intro hu
            have has : a < s := hu a (Finset.mem_insert_self a u)
            have hrpow_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ α) ^ (s - a)) atTop atTop :=
              (tendsto_pow_atTop (by omega : s - a ≠ 0)).comp
                ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
            have hc_zero : Tendsto (fun n : ℕ ↦ c a / ((n : ℝ) ^ α) ^ (s - a)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop hrpow_atTop
            have hterm_zero :
                Tendsto (fun n : ℕ ↦
                  (c a / ((n : ℝ) ^ α) ^ (s - a)) * (∫ x : ℝ, x ^ a ∂(μs n : Measure ℝ)))
                  atTop (𝓝 0) := by
              simpa using hc_zero.mul (ih a has)
            simp_rw [Finset.sum_insert ha]
            simpa using hterm_zero.add (ih_u fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
        exact hsum_ind (Finset.range s) fun j hj ↦ Finset.mem_range.mp hj
      have hdiff_lim :
          Tendsto (fun n : ℕ ↦
            (if 1 ≤ n then
              (∑ x ∈ freqVecs n,
                ((ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ))) *
                  epSamplingProb α θ n x) /
                ((n : ℝ) ^ α) ^ s
            else ∫ x : ℝ, x ^ s ∂(μ_lim : Measure ℝ)) -
            ∑ j ∈ Finset.range s,
              (c j / ((n : ℝ) ^ α) ^ (s - j)) *
                (∫ x : ℝ, x ^ j ∂(μs n : Measure ℝ)))
            atTop (𝓝 (∫ x : ℝ, x ^ s ∂(μ_lim : Measure ℝ))) := by
        simpa using (hshifted_lim s).sub hlower_lim
      refine hdiff_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [ite_eq_left hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
      have hna_ne : ((n : ℝ) ^ α) ^ s ≠ 0 := (pow_pos hna_pos s).ne'
      have hmom_eval : ∀ m : ℕ,
          (∫ x : ℝ, x ^ m ∂(μs n : Measure ℝ)) =
            (∑ x ∈ freqVecs n, (blockCount x : ℝ) ^ m * epSamplingProb α θ n x) /
              ((n : ℝ) ^ α) ^ m := by
        intro m
        simp only [μs, hn, ↓reduceDIte]
        change (∫ x : ℝ, x ^ m ∂((epSamplingMeasure α θ n).map
          (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α))) = _
        have : IsProbabilityMeasure (epSamplingMeasure α θ n) :=
          isProbabilityMeasure_epSamplingMeasure hn
            (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n) (hpoch_θ1 (n - 1)).ne'
        have hsupp_sum : ∑ x ∈ freqVecs n, (epSamplingMeasure α θ n).real {x} = 1 := by
          have h1 : ∑ x ∈ freqVecs n, (epSamplingMeasure α θ n).real {x} =
              ∑ x ∈ freqVecs n, epSamplingProb α θ n x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [measureReal_def, epSamplingMeasure_singleton, ENNReal.toReal_ofReal
              (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n x)]
          rw [h1]
          exact sum_freqVecs_epSamplingProb hn (hpoch_θ1 (n - 1)).ne'
        rw [integral_map Measurable.of_discrete.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ m) _),
          integral_eq_sum_of_finset_support (epSamplingMeasure α θ n) (freqVecs n) hsupp_sum]
        have heval_sum :
            (∑ x ∈ freqVecs n, (epSamplingMeasure α θ n).real {x} *
              ((blockCount x : ℝ) / (n : ℝ) ^ α) ^ m) =
            ∑ x ∈ freqVecs n, epSamplingProb α θ n x *
              ((blockCount x : ℝ) / (n : ℝ) ^ α) ^ m := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [measureReal_def, epSamplingMeasure_singleton, ENNReal.toReal_ofReal
            (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n x)]
        rw [heval_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [div_pow]
        ring
      rw [hmom_eval s]
      simp_rw [hmom_eval]
      have hlow_re :
          (∑ j ∈ Finset.range s,
            (c j / ((n : ℝ) ^ α) ^ (s - j)) *
              ((∑ x ∈ freqVecs n, (blockCount x : ℝ) ^ j * epSamplingProb α θ n x) /
                ((n : ℝ) ^ α) ^ j)) =
          (∑ x ∈ freqVecs n,
            (∑ j ∈ Finset.range s, c j * (blockCount x : ℝ) ^ j) * epSamplingProb α θ n x) /
            ((n : ℝ) ^ α) ^ s := by
        have hstep_j :
            (∑ j ∈ Finset.range s,
              (c j / ((n : ℝ) ^ α) ^ (s - j)) *
                ((∑ x ∈ freqVecs n, (blockCount x : ℝ) ^ j * epSamplingProb α θ n x) /
                  ((n : ℝ) ^ α) ^ j)) =
            ∑ j ∈ Finset.range s, ∑ x ∈ freqVecs n,
              (c j * (blockCount x : ℝ) ^ j * epSamplingProb α θ n x) / ((n : ℝ) ^ α) ^ s := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjs : j < s := Finset.mem_range.mp hj
          have hpow_split : ((n : ℝ) ^ α) ^ s =
              ((n : ℝ) ^ α) ^ (s - j) * ((n : ℝ) ^ α) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpow_split]
          have h1_ne : ((n : ℝ) ^ α) ^ (s - j) ≠ 0 := (pow_pos hna_pos _).ne'
          have h2_ne : ((n : ℝ) ^ α) ^ j ≠ 0 := (pow_pos hna_pos _).ne'
          field_simp [h1_ne, h2_ne]
        rw [hstep_j, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_div]
      rw [hlow_re, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrew_x :
          (ascPochhammer ℝ s).eval (θ / α + (blockCount x : ℝ)) -
              ∑ j ∈ Finset.range s, c j * (blockCount x : ℝ) ^ j =
            (blockCount x : ℝ) ^ s := by
        linarith [hc (blockCount x : ℝ)]
      rw [← sub_mul, hrew_x]

end

end Papers.arxiv_2111_02731
