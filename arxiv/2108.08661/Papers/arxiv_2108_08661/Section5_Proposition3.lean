module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section2_Bijection
public import PaperLib.Probability.RandomWalk.CyclicExcursion.NonnegPoissonBridge

/-!
# Linear-Regime Tail Limit for the Maximum of the First Parking Places (Proposition 3)

This module formalizes Section 1 Proposition 3 (``) and the second part
of Section 5 (Eq. `\ref{eq preuve max}`, Eq. `\ref{eq bis preuve max}`) of Etienne Bellin,
*Asymptotic behaviour of the first positions of uniform parking functions* (`arXiv:2108.08661v1`,
`main.tex`):

* `Papers.arxiv_2108_08661.suffixBridgeDistribution`,
  `Papers.arxiv_2108_08661.isProbabilityMeasure_suffixBridgeDistribution`: limiting suffix-bridge
  probability distribution of `S_a^*` on `Fin (a + 1)` (independent of `c`).
* `Papers.arxiv_2108_08661.exists_rv_tendsto_prob_sub_max_ge`: Proposition 3
  (``), constructing for each `a ∈ ℕ` a single integer-valued random
  variable `S_a^*` with `0 ≤ S_a^* ≤ a` almost surely such that
  `P(n - max {π_n(1), …, π_n(k_n)} ≥ a) → E[(1 - c)^{a - S_a*}]` for all `c ∈ (0, 1]` and all
  sequences `k_n / n → c`.

## Main declarations

* `Papers.arxiv_2108_08661.suffixBridgeDistribution`
* `Papers.arxiv_2108_08661.isProbabilityMeasure_suffixBridgeDistribution`
* `Papers.arxiv_2108_08661.exists_rv_tendsto_prob_sub_max_ge`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Proposition ``.
  * Section 5: Eq. (`\ref{eq preuve max}`), Eq. (`\ref{eq bis preuve max}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Asymptotic probability distribution on `Fin (a + 1)` of the excursion suffix height
`S_{n - a}` as `n → ∞`, assigning mass `bridgeLimitCoeff d * excursionSuffixHitProb a d` to
`d : Fin (a + 1)`. -/
noncomputable def suffixBridgeDistribution (a : ℕ) : Measure (Fin (a + 1)) :=
  ∑ d : Fin (a + 1),
    ENNReal.ofReal (bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1) • Measure.dirac d

/-- Definitional unfolding of `Papers.arxiv_2108_08661.suffixBridgeDistribution`. -/
theorem suffixBridgeDistribution_def (a : ℕ) :
    suffixBridgeDistribution a =
      ∑ d : Fin (a + 1),
        ENNReal.ofReal (bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1) • Measure.dirac d :=
  rfl

private lemma suffixBridgeDistribution_apply (a : ℕ) (S : Set (Fin (a + 1))) :
    suffixBridgeDistribution a S =
      ∑ d : Fin (a + 1),
        ENNReal.ofReal (bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1) *
          Measure.dirac d S := by
  dsimp [suffixBridgeDistribution]
  induction (Finset.univ : Finset (Fin (a + 1))) using Finset.induction_on with
  | empty => simp
  | @insert d s hd ih =>
    simp only [Finset.sum_insert hd, add_apply, smul_apply, smul_eq_mul, ih]

private lemma prob_cond_excursion_centeredPoissonWalk_sub_sum_eq_one {n a : ℕ} (ha : a ≤ n) :
    ∑ d : Fin (a + 1),
      ((poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent
          fun i (c : Fin (n + 1) → ℕ) ↦ c i]).real
        {c : Fin (n + 1) → ℕ | centeredPoissonWalk (fun i c ↦ c i) (n - a) c = (d.1 : ℤ)} = 1 := by
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  let μ := (poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent canonX]
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cond_excursionEvent
      (iIndepFun_pi_poissonMeasure n) (hasLaw_pi_poissonMeasure n)
  have hrestrict : ∀ S : Set (Fin (n + 1) → ℕ),
      μ.real S = μ.real (Combinatorics.excursionEvent canonX ∩ S) := fun S ↦ by
    simp only [μ, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm, Set.inter_left_comm,
      Set.inter_self]
  conv_lhs => enter [2, d]; rw [hrestrict]
  rw [← measureReal_biUnion_finset
    (fun d₁ _ d₂ _ hne ↦ Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (Fin.ext (by
      have h1 : centeredPoissonWalk canonX (n - a) c = (d₁.1 : ℤ) := hc₁.2
      have h2 : centeredPoissonWalk canonX (n - a) c = (d₂.1 : ℤ) := hc₂.2
      omega)))
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hunion_eq :
      (⋃ d ∈ (Finset.univ : Finset (Fin (a + 1))),
        (Combinatorics.excursionEvent canonX ∩
          {c | centeredPoissonWalk canonX (n - a) c = (d.1 : ℤ)})) =
      Combinatorics.excursionEvent canonX := by
    ext c
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hexc, _⟩ ↦ hexc, fun hexc ↦ ?_⟩
    have hnn := centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc (Nat.sub_le n a)
    have hle := centeredPoissonWalk_add_le_of_mem_excursionEvent hexc (Nat.sub_le n a)
    let d := (centeredPoissonWalk canonX (n - a) c).toNat
    have hdZ : (d : ℤ) = centeredPoissonWalk canonX (n - a) c := Int.toNat_of_nonneg hnn
    refine ⟨⟨d, by omega⟩, trivial, hexc, hdZ.symm⟩
  rw [hunion_eq, ← Set.inter_univ (Combinatorics.excursionEvent canonX), ← hrestrict Set.univ,
    probReal_univ]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hafg := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsfg := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hafg hsfg hs0 (ha0.trans hafg)

private lemma sum_bridgeLimitCoeff_mul_excursionSuffixHitProb_eq_one (a : ℕ) :
    ∑ d : Fin (a + 1), bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1 = 1 := by
  have hlim : Tendsto
      (fun n : ℕ ↦ ∑ d : Fin (a + 1),
        ((poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent
            fun i (c : Fin (n + 1) → ℕ) ↦ c i]).real
          {c : Fin (n + 1) → ℕ | centeredPoissonWalk (fun i c ↦ c i) (n - a) c = (d.1 : ℤ)})
      atTop (nhds (∑ d : Fin (a + 1), bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1)) :=
    tendsto_finset_sum_nhds Finset.univ fun d _ ↦
      tendsto_prob_cond_excursion_centeredPoissonWalk_sub
        (fun n ↦ iIndepFun_pi_poissonMeasure n) (fun n i ↦ hasLaw_pi_poissonMeasure n i) a d.1
  have hconst : Tendsto
      (fun n : ℕ ↦ ∑ d : Fin (a + 1),
        ((poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent
            fun i (c : Fin (n + 1) → ℕ) ↦ c i]).real
          {c : Fin (n + 1) → ℕ | centeredPoissonWalk (fun i c ↦ c i) (n - a) c = (d.1 : ℤ)})
      atTop (nhds 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop a] with n ha
      exact (prob_cond_excursion_centeredPoissonWalk_sub_sum_eq_one ha).symm)
  exact tendsto_nhds_unique hlim hconst

/-- For every `a : ℕ`, `Papers.arxiv_2108_08661.suffixBridgeDistribution a` is a probability
measure on `Fin (a + 1)`. -/
instance isProbabilityMeasure_suffixBridgeDistribution (a : ℕ) :
    IsProbabilityMeasure (suffixBridgeDistribution a) where
  measure_univ := by
    rw [suffixBridgeDistribution_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    have hnonneg : ∀ d : Fin (a + 1),
        0 ≤ bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1 := fun d ↦
      mul_nonneg (bridgeLimitCoeff_nonneg d.1) (excursionSuffixHitProb_nonneg a d.1)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ hnonneg d),
      sum_bridgeLimitCoeff_mul_excursionSuffixHitProb_eq_one a, ENNReal.ofReal_one]

private lemma descFactorial_mul_factorial_eq {m r : ℕ} (hr : r ≤ m) :
    m.descFactorial r * (m - r).factorial = m.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : m - r = (m - (r + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ, mul_comm (m - r), mul_assoc, hstep, ← Nat.factorial_succ, ← hstep]
    exact ih (Nat.le_of_succ_le hr)

private lemma descFactorial_ratio_eq_prod {n k a d : ℕ} (ha : a ≤ n) (hda : d ≤ a)
    (hk : k ≤ n - a + d) :
    (((n - a + d).descFactorial k : ℝ) * ((n - k).factorial : ℝ) / (n.factorial : ℝ)) =
      ∏ j ∈ Finset.range (a - d), (((n - k - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) := by
  let r := a - d
  have hr_eq : n - r = n - a + d := by omega
  have hkr : k ≤ n - r := by omega
  have hkn : k ≤ n := by omega
  have hrn : r ≤ n := by omega
  have hr_nk : r ≤ n - k := by omega
  have hdesc1 : (n - r).descFactorial k * (n - r - k).factorial = (n - r).factorial :=
    descFactorial_mul_factorial_eq hkr
  have hdesc2 : (n - k).descFactorial r * (n - k - r).factorial = (n - k).factorial :=
    descFactorial_mul_factorial_eq hr_nk
  have hdesc3 : n.descFactorial r * (n - r).factorial = n.factorial :=
    descFactorial_mul_factorial_eq hrn
  have hsub_comm : n - r - k = n - k - r := by omega
  have hnat_eq : (n - r).descFactorial k * (n - k).factorial =
      (n - k).descFactorial r * (n - r).factorial := by
    calc (n - r).descFactorial k * (n - k).factorial
        = (n - r).descFactorial k * ((n - k).descFactorial r * (n - k - r).factorial) := by
            rw [hdesc2]
      _ = ((n - r).descFactorial k * (n - r - k).factorial) * (n - k).descFactorial r := by
            rw [hsub_comm]; ring
      _ = (n - r).factorial * (n - k).descFactorial r := by rw [hdesc1]
      _ = (n - k).descFactorial r * (n - r).factorial := mul_comm _ _
  have hreal_cancel :
      (((n - a + d).descFactorial k : ℝ) * ((n - k).factorial : ℝ)) / (n.factorial : ℝ) =
      ((n - k).descFactorial r : ℝ) / (n.descFactorial r : ℝ) := by
    rw [← hr_eq, ← hdesc3]
    have hcast_num : (((n - r).descFactorial k : ℝ) * ((n - k).factorial : ℝ)) =
        ((n - k).descFactorial r : ℝ) * ((n - r).factorial : ℝ) := by exact_mod_cast hnat_eq
    have hcast_den : ((n.descFactorial r * (n - r).factorial : ℕ) : ℝ) =
        (n.descFactorial r : ℝ) * ((n - r).factorial : ℝ) := Nat.cast_mul _ _
    rw [hcast_num, hcast_den]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - r)).ne')
  have hdesc_prod : ∀ m : ℕ, (m.descFactorial r : ℝ) = ∏ j ∈ Finset.range r, ((m - j : ℕ) : ℝ) := by
    intro m
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
  rw [hreal_cancel, hdesc_prod (n - k), hdesc_prod n, ← Finset.prod_div_distrib]

private lemma tendsto_descFactorial_mul_factorial_div_factorial {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hk_sim : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds c)) (a d : ℕ) (hda : d ≤ a) :
    Tendsto
      (fun n ↦ (((n - a + d).descFactorial (k n) : ℝ) * ((n - k n).factorial : ℝ) /
        (n.factorial : ℝ)))
      atTop (nhds ((1 - c) ^ ((a - d : ℕ) : ℝ))) := by
  let r := a - d
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt1
  · rcases Nat.eq_zero_or_pos r with hr0 | hr1
    · have had : a = d := by omega
      subst had
      simp only [Nat.sub_self, Nat.cast_zero, Real.rpow_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a] with n ha
      have hsub_add : n - a + a = n := Nat.sub_add_cancel ha
      have hfac_eq : (n.descFactorial (k n) * (n - k n).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial_eq (hk n)
      rw [hsub_add, hfac_eq, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')]
    · have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr1
      simp only [sub_self]
      rw [Real.zero_rpow hrpos.ne']
      have h1_sub_0 : Tendsto (fun n ↦ 1 - (k n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk_sim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_sub_0
        (Eventually.of_forall fun n ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
      filter_upwards [eventually_ge_atTop (a + 1)] with n hn
      rcases le_or_gt (k n) (n - a + d) with hkle | hkgt
      · rw [descFactorial_ratio_eq_prod (by omega) hda hkle]
        calc ∏ j ∈ Finset.range r, (((n - k n - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ))
            ≤ ∏ _j ∈ Finset.range r, (1 - (k n : ℝ) / (n : ℝ)) := by
                refine finset_prod_le_prod_real (Finset.range r) _ _
                  (fun j _ ↦ by positivity) fun j hj ↦ ?_
                have hjr : j < r := Finset.mem_range.mp hj
                have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
                have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                rw [div_le_iff₀ hnj_pos, Nat.cast_sub (by omega : j ≤ n - k n),
                  Nat.cast_sub (hk n), Nat.cast_sub (by omega : j ≤ n), sub_mul, one_mul,
                  div_mul_eq_mul_div]
                have hk_le_n : (k n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk n
                have hdiv_le : (k n : ℝ) * ((n : ℝ) - (j : ℝ)) / (n : ℝ) ≤ (k n : ℝ) := by
                  rw [div_le_iff₀ hn_pos]
                  nlinarith [Nat.cast_nonneg (α := ℝ) j]
                linarith
          _ = (1 - (k n : ℝ) / (n : ℝ)) ^ r := by
                rw [Finset.prod_const, Finset.card_range]
          _ ≤ (1 - (k n : ℝ) / (n : ℝ)) ^ 1 :=
                pow_le_pow_of_le_one (by
                  rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
                  exact_mod_cast hk n)
                  (by rw [sub_le_self_iff]; positivity) hr1
          _ = 1 - (k n : ℝ) / (n : ℝ) := pow_one _
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkgt, Nat.cast_zero, zero_mul, zero_div,
          sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast hk n
  · rw [Real.rpow_natCast]
    have h1c : 0 < 1 - c := by linarith
    have hkn_lt : ∀ᶠ n in atTop, k n ≤ n - a + d := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hk_sim ((1 - c) / 2) (half_pos h1c)
      refine eventually_atTop.mpr ⟨max N (Nat.ceil (2 * (a : ℝ) / (1 - c)) + a + 2), fun n hn ↦ ?_⟩
      have hb := hN n (le_of_max_le_left hn)
      rw [Real.dist_eq, abs_lt] at hb
      have hn_ge2 := le_of_max_le_right hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hceil_le : 2 * (a : ℝ) / (1 - c) ≤ (n : ℝ) := by
        have h1 : (Nat.ceil (2 * (a : ℝ) / (1 - c)) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (2 * (a : ℝ) / (1 - c)) ≤ n)
        exact (Nat.le_ceil _).trans h1
      have ha_le : (a : ℝ) ≤ (1 - c) / 2 * (n : ℝ) := by
        rw [div_le_iff₀ h1c] at hceil_le; linarith
      have hkn_le : (k n : ℝ) ≤ (c + (1 - c) / 2) * (n : ℝ) := by
        have hb2 := hb.2
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos] at hb2
        linarith
      have hk_nat : k n ≤ n - a := by
        have : (k n : ℝ) + (a : ℝ) ≤ (n : ℝ) := by linarith
        have : k n + a ≤ n := by exact_mod_cast this
        omega
      omega
    have hterm_lim : ∀ j ∈ Finset.range r,
        Tendsto (fun n ↦ (((n - k n - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)))
          atTop (nhds (1 - c)) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have hj_div0 : Tendsto (fun n : ℕ ↦ (j : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ))
          atTop (nhds (1 - c)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_sim).sub hj_div0
      have hden : Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj_div0
      have hdiv : Tendsto
          ((fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ)) /
            (fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ)))
          atTop (nhds (1 - c)) := by
        simpa [div_one] using hnum.div hden one_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (a + 1), hkn_lt] with n hn hkle
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [Pi.div_apply]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (hk n), Nat.cast_sub (by omega)]
      field_simp [hn_pos.ne']
    have hprod_lim : Tendsto
        (fun n : ℕ ↦ ∏ j ∈ Finset.range r, (((n - k n - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)))
        atTop (nhds ((1 - c) ^ r)) := by
      have h1 := tendsto_finset_prod_nhds (Finset.range r) hterm_lim
      simpa [Finset.prod_const, Finset.card_range] using h1
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (a + 1), hkn_lt] with n hn hkle
    exact (descFactorial_ratio_eq_prod (by omega) hda hkle).symm

/-- Asymptotic linear-regime tail limit for the maximum of the first parking positions: for every
`a ∈ ℕ`, there exists an integer-valued random variable `S_star` on a probability space `(Ω, P)`
satisfying `0 ≤ S_star ≤ a` almost surely such that for every sequence `k : ℕ → ℕ` with
`k n ≤ n` and every `c ∈ (0, 1]` with `k n / n → c`,
`P(n - max {π_n(1), …, π_n(k_n)} ≥ a) → E[(1 - c)^{a - S_star}]`. -/
theorem exists_rv_tendsto_prob_sub_max_ge (a : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S_star : Ω → ℤ), Measurable S_star ∧
      (∀ᵐ ω ∂P, (0 : ℤ) ≤ S_star ω ∧ S_star ω ≤ (a : ℤ)) ∧
      ∀ {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {c : ℝ}, 0 < c → c ≤ 1 →
        Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds c) →
        Tendsto
          (fun n ↦
            if h0 : k n = 0 then (1 : ℝ)
            else (parkingLaw n).real
              {π : Fin n → Fin n |
                (a : ℤ) ≤ (n : ℤ) - ((Finset.univ.sup'
                  (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩)
                  fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℤ)})
          atTop (nhds (∫ ω, (1 - c) ^ ((a : ℝ) - (S_star ω : ℝ)) ∂P)) := by
  let S_star : Fin (a + 1) → ℤ := fun d ↦ (d.1 : ℤ)
  refine ⟨Fin (a + 1), ⊤, suffixBridgeDistribution a,
    isProbabilityMeasure_suffixBridgeDistribution a, S_star, Measurable.of_discrete,
    Filter.Eventually.of_forall fun d ↦ ⟨Int.natCast_nonneg d.1,
      Int.ofNat_le.mpr (Nat.le_of_lt_succ d.2)⟩, ?_⟩
  intro k hk c hc0 hc1 hk_sim
  have hint_eq : ∫ d, (1 - c) ^ ((a : ℝ) - (S_star d : ℝ)) ∂(suffixBridgeDistribution a) =
      ∑ d : Fin (a + 1),
        (bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1) *
          (1 - c) ^ ((a - d.1 : ℕ) : ℝ) := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hnonneg : 0 ≤ bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1 :=
      mul_nonneg (bridgeLimitCoeff_nonneg d.1) (excursionSuffixHitProb_nonneg a d.1)
    have hreal : (suffixBridgeDistribution a).real {d} =
        bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1 := by
      rw [measureReal_def, suffixBridgeDistribution_apply,
        Finset.sum_eq_single d (fun b _ hne ↦ by
          simp [Measure.dirac_apply' _ (measurableSet_singleton d), hne])
          (fun h ↦ absurd (Finset.mem_univ d) h)]
      simp [Measure.dirac_apply' _ (measurableSet_singleton d), ENNReal.toReal_ofReal hnonneg]
    rw [smul_eq_mul, hreal]
    congr 1
    dsimp [S_star]
    rw [Int.cast_natCast, ← Nat.cast_sub (Nat.le_of_lt_succ d.2)]
  rw [hint_eq]
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hk_sim (c / 2) (half_pos hc0)
    refine ⟨max N (Nat.ceil (2 * (B : ℝ) / c) + 1), fun n hn ↦ ?_⟩
    have hb := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, abs_lt] at hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hceil_le : 2 * (B : ℝ) / c ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (2 * (B : ℝ) / c) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * (B : ℝ) / c) ≤ n)
      exact (Nat.le_ceil _).trans h1
    have hB_le : (B : ℝ) ≤ (c / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hc0] at hceil_le; linarith
    have hk_ge : (c / 2) * (n : ℝ) ≤ (k n : ℝ) := by
      have hb1 : c - c / 2 < (k n : ℝ) / (n : ℝ) := by linarith [hb.1]
      rw [lt_div_iff₀ hn_pos] at hb1
      linarith
    exact_mod_cast hB_le.trans hk_ge
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ d : Fin (a + 1),
        ((poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent
            fun i (c : Fin (n + 1) → ℕ) ↦ c i]).real
          {c : Fin (n + 1) → ℕ | centeredPoissonWalk (fun i c ↦ c i) (n - a) c = (d.1 : ℤ)} *
        (((n - a + d.1).descFactorial (k n) : ℝ) * ((n - k n).factorial : ℝ) / (n.factorial : ℝ)))
      atTop (nhds (∑ d : Fin (a + 1),
        (bridgeLimitCoeff d.1 * excursionSuffixHitProb a d.1) *
          (1 - c) ^ ((a - d.1 : ℕ) : ℝ))) :=
    tendsto_finset_sum_nhds Finset.univ fun d _ ↦
      (tendsto_prob_cond_excursion_centeredPoissonWalk_sub
        (fun n ↦ iIndepFun_pi_poissonMeasure n) (fun n i ↦ hasLaw_pi_poissonMeasure n i) a d.1).mul
        (tendsto_descFactorial_mul_factorial_div_factorial hk hc0 hc1 hk_sim a d.1
          (Nat.le_of_lt_succ d.2))
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1), hk_top.eventually_ge_atTop 1]
    with n ha hk1
  have hk0 : k n ≠ 0 := by omega
  simp only [hk0, ↓reduceDIte]
  have hev_lt :
      {π : Fin n → Fin n |
        (a : ℤ) ≤ (n : ℤ) - ((Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
          fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℤ)} =
      {π : Fin n → Fin n | ∀ r : Fin (k n), (π (r.castLE (hk n))).1 < n - a} := by
    ext π
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hle r
      have hr_le : (π (r.castLE (hk n))).1 + 1 ≤
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
            fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1 :=
        Finset.le_sup' (fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1) (Finset.mem_univ r)
      omega
    · intro hall
      have hsup_le : (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
          fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1) ≤ n - a :=
        Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩) _ fun r _ ↦ by
          have := hall r; omega
      omega
  rw [hev_lt, parkingLaw_real_forall_val_lt_eq_walkPrefixSum (hk n) (Nat.sub_le n a)
    (iIndepFun_pi_poissonMeasure n) (fun i ↦ hasLaw_pi_poissonMeasure n i)]
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  let μ := (poissonPiMeasure (n + 1))[|Combinatorics.excursionEvent canonX]
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cond_excursionEvent
      (iIndepFun_pi_poissonMeasure n) (hasLaw_pi_poissonMeasure n)
  have hsupp : μ (Combinatorics.excursionEvent canonX)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]
    have hreal1 : (μ (Combinatorics.excursionEvent canonX)).toReal = 1 := by
      have hres : μ.real Set.univ = μ.real (Combinatorics.excursionEvent canonX ∩ Set.univ) := by
        simp only [μ, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm, Set.inter_left_comm,
          Set.inter_self]
      rwa [probReal_univ, Set.inter_univ, measureReal_def, eq_comm] at hres
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hreal1, ENNReal.ofReal_one]
  have hae : ∀ᵐ c ∂μ,
      (((walkPrefixSum (fun r : Fin (n + 1) ↦ (canonX r c : ℤ) - 1) (n - a) +
        ((n - a : ℕ) : ℤ)).toNat).descFactorial (k n) : ℝ) =
      ∑ d : Fin (a + 1),
        ({c' | centeredPoissonWalk canonX (n - a) c' = (d.1 : ℤ)}.indicator
          (fun _ ↦ ((n - a + d.1).descFactorial (k n) : ℝ))) c := by
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with c hc
    have hexc : c ∈ Combinatorics.excursionEvent canonX := not_not.mp hc
    have hnn := centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc (Nat.sub_le n a)
    have hle := centeredPoissonWalk_add_le_of_mem_excursionEvent hexc (Nat.sub_le n a)
    let d₀ := (centeredPoissonWalk canonX (n - a) c).toNat
    have hd₀Z : (d₀ : ℤ) = centeredPoissonWalk canonX (n - a) c := Int.toNat_of_nonneg hnn
    let idx : Fin (a + 1) := ⟨d₀, by omega⟩
    rw [Finset.sum_eq_single idx]
    · have hwalk_eq : walkPrefixSum (fun r : Fin (n + 1) ↦ (canonX r c : ℤ) - 1) (n - a) =
          centeredPoissonWalk canonX (n - a) c := rfl
      have htoNat : (((d₀ : ℤ) + ((n - a : ℕ) : ℤ)).toNat) = n - a + d₀ := by omega
      simp [idx, hwalk_eq, hd₀Z.symm, htoNat]
    · intro d _ hne
      have hneZ : centeredPoissonWalk canonX (n - a) c ≠ (d.1 : ℤ) := by
        intro heq; apply hne; ext; dsimp [idx]; omega
      simp [hneZ]
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  dsimp only [μ, canonX] at hae
  rw [poissonPiMeasure_def] at hae
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ
    fun d _ ↦ (integrable_const _).indicator MeasurableSet.of_discrete, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, poissonPiMeasure_def]
  ring

end Papers.arxiv_2108_08661
