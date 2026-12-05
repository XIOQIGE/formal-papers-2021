module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.RepeatedExploration

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Finite-Horizon Local Tree Coupling for the Compartment Configuration Model

This module establishes the finite-horizon branching-process quantitative bounds, deterministic
bounded-depth BFS queue explorer `exploreClean`, pure Galton-Watson queue evaluation `treeEvalProb`,
and balanced-fiber local coupling inequalities supporting Proposition 4.10 and Theorem 2.2 of Ivan
Kryven and Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.tendsto_iterate_pgf_of_mem_Ico`
- `Papers.arxiv_2108_04112.gwDescendantMeasure_real_Ico_one_le`
- `Papers.arxiv_2108_04112.exists_finiteHorizon_tree_params`
- `Papers.arxiv_2108_04112.NoInitHitInv`
- `Papers.arxiv_2108_04112.exploreClean`
- `Papers.arxiv_2108_04112.treeEvalProb`
- `Papers.arxiv_2108_04112.infinitePi_real_simQueue_eq_treeEvalProb`
- `Papers.arxiv_2108_04112.treeEvalProb_ext_le`
- `Papers.arxiv_2108_04112.sub_treeEvalProb_ext_le`
- `Papers.arxiv_2108_04112.treeEvalProb_mid_le`
- `Papers.arxiv_2108_04112.one_sub_treeEvalProb_true_le`
- `Papers.arxiv_2108_04112.isMacroBalancedMatching_mono_theta`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.4 ``):
- Finite-horizon local branching approximation supporting Proposition 4.10 and the two-vertex
  covariance bound for Theorem 2.2.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Supercritical PGF Iterate Convergence and Lamperti/Tree Estimates -/

section BranchingBounds

private lemma monotoneOn_pgf_Icc_prob (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MonotoneOn (TauCeti.Probability.pgf id ν) (Set.Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩))
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩))
    fun k ↦ pow_le_pow_left₀ hs₁.1 hle k

private lemma exists_ge_two_pos_of_isSupercriticalOffspring (ν : Measure ℕ)
    [hν : IsSupercriticalOffspring ν] : ∃ j : ℕ, 2 ≤ j ∧ 0 < ν.real {j} := by
  by_contra! hno
  have hzero : ∀ j : ℕ, 2 ≤ j → ν {j} = 0 := fun j hj ↦
    (measureReal_eq_zero_iff (h := measure_ne_top ν _)).mp
      (le_antisymm (hno j hj) measureReal_nonneg)
  have hmean : offspringMean ν = ν.real {1} := by
    rw [offspringMean_def, integral_countable hν.toHasFiniteOffspringMean.integrable_natCast,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [Measure.real, hzero k hk]
  have hle1 : ν.real {1} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith [hν.one_lt_offspringMean]

private lemma pow_strict_convex_one {q lam : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∀ k : ℕ, ((1 - lam) * q + lam) ^ k ≤ (1 - lam) * q ^ k + lam ∧
      (2 ≤ k → ((1 - lam) * q + lam) ^ k < (1 - lam) * q ^ k + lam) := by
  let s := (1 - lam) * q + lam
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by nlinarith
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have hrem : 0 ≤ lam * (1 - lam) * (1 - q) * (1 - q ^ k) :=
      mul_nonneg (mul_nonneg (mul_nonneg hl0.le (by linarith)) (by linarith))
        (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le))
    have halg : s * ((1 - lam) * q ^ k + lam) ≤ (1 - lam) * q ^ (k + 1) + lam := by
      have hid : ((1 - lam) * q ^ (k + 1) + lam) - s * ((1 - lam) * q ^ k + lam) =
          lam * (1 - lam) * (1 - q) * (1 - q ^ k) := by
        dsimp [s]; rw [pow_succ']; ring
      linarith
    have hle : s ^ (k + 1) ≤ (1 - lam) * q ^ (k + 1) + lam := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 hs0).trans halg
    refine ⟨hle, fun hk ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hk with hk2 | hlt
    · have hk1 : k = 1 := by omega
      subst hk1
      have hdiff : ((1 - lam) * q ^ 2 + lam) - s ^ 2 = lam * (1 - lam) * (1 - q) ^ 2 := by
        dsimp [s]; ring
      have hpos : 0 < lam * (1 - lam) * (1 - q) ^ 2 :=
        mul_pos (mul_pos hl0 (by linarith)) (sq_pos_of_pos (by linarith))
      change s ^ 2 < (1 - lam) * q ^ 2 + lam
      linarith
    · have h2 : 2 ≤ k := by omega
      rw [pow_succ']
      have hs_pos : 0 < s := by positivity
      exact (mul_lt_mul_of_pos_left (ih.2 h2) hs_pos).trans_le halg

private lemma pgf_lt_self_of_Ioo_gwExtinctionProb (ν : Measure ℕ)
    [hν : IsSupercriticalOffspring ν] {s : ℝ}
    (hs : s ∈ Set.Ioo (gwExtinctionProb ν) 1) :
    TauCeti.Probability.pgf id ν s < s := by
  let q := gwExtinctionProb ν
  have hq := gwExtinctionProb_mem_Icc ν
  have hq1 : q < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  let lam := (s - q) / (1 - q)
  have hl0 : 0 < lam := div_pos (sub_pos.mpr hs.1) (sub_pos.mpr hq1)
  have hl1 : lam < 1 := (div_lt_one (sub_pos.mpr hq1)).mpr (by linarith [hs.2])
  have hs_eq : s = (1 - lam) * q + lam := by
    dsimp [lam]; field_simp [(sub_pos.mpr hq1).ne']; ring
  obtain ⟨j, hj2, hjpos⟩ := exists_ge_two_pos_of_isSupercriticalOffspring ν
  have hconv := pow_strict_convex_one hq.1 hq1 hl0 hl1
  let f : ℕ → ℝ := fun k ↦ (1 - lam) * q ^ k + lam - s ^ k
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ sub_nonneg.mpr (hs_eq ▸ (hconv k).1)
  have hf_j : 0 < f j := sub_pos.mpr (hs_eq ▸ (hconv j).2 hj2)
  have hInt_s : Integrable (fun k : ℕ ↦ s ^ k) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hq.1, hs.1], hs.2.le⟩)
  have hInt_q : Integrable (fun k : ℕ ↦ q ^ k) ν :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)
  have hInt_f : Integrable f ν :=
    ((hInt_q.const_mul (1 - lam)).add (integrable_const lam)).sub hInt_s
  have hpos_int : 0 < ∫ k : ℕ, f k ∂ν := by
    let g : ℕ → ℝ := Set.indicator {j} (fun _ ↦ f j)
    have hgle : ∀ k : ℕ, g k ≤ f k := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp [g]
      · simp [g, hk, hf_nn k]
    have hg_int : Integrable g ν :=
      (integrable_const (f j)).indicator (measurableSet_singleton j)
    have hg_val : ∫ k : ℕ, g k ∂ν = ν.real {j} * f j := by
      dsimp only [g]
      rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul, mul_comm]
    exact (mul_pos hjpos hf_j).trans_le (hg_val ▸ integral_mono hg_int hInt_f hgle)
  have hint_eq : ∫ k : ℕ, f k ∂ν = s - TauCeti.Probability.pgf id ν s := by
    have hq_id : TauCeti.Probability.pgf id ν q = q := pgf_gwExtinctionProb ν
    have hf_eq : ∀ k : ℕ, f k = ((1 - lam) * q ^ k + lam) - s ^ k := fun _ ↦ rfl
    simp_rw [hf_eq]
    rw [integral_sub (f := fun k : ℕ ↦ (1 - lam) * q ^ k + lam) (g := fun k : ℕ ↦ s ^ k)
        ((hInt_q.const_mul (1 - lam)).add (integrable_const lam)) hInt_s,
      integral_add (f := fun k : ℕ ↦ (1 - lam) * q ^ k) (g := fun _ : ℕ ↦ lam)
        (hInt_q.const_mul (1 - lam)) (integrable_const lam),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hq_pg : (∫ k : ℕ, q ^ k ∂ν) = TauCeti.Probability.pgf id ν q :=
      (TauCeti.Probability.pgf_def id ν q).symm
    have hs_pg : (∫ k : ℕ, s ^ k ∂ν) = TauCeti.Probability.pgf id ν s :=
      (TauCeti.Probability.pgf_def id ν s).symm
    rw [hq_pg, hs_pg, hq_id, ← hs_eq]
  linarith

/-- For any supercritical probability measure `ν` on `ℕ` and `s ∈ [0, 1)`, the PGF iterates
`(pgf id ν)^[h] s` converge to `gwExtinctionProb ν` as `h → ∞`. -/
theorem tendsto_iterate_pgf_of_mem_Ico (ν : Measure ℕ) [hν : IsSupercriticalOffspring ν]
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun h : ℕ ↦ (TauCeti.Probability.pgf id ν)^[h] s) atTop
      (𝓝 (gwExtinctionProb ν)) := by
  let q := gwExtinctionProb ν
  have hq := gwExtinctionProb_mem_Icc ν
  have hiter_mem : ∀ h : ℕ, (TauCeti.Probability.pgf id ν)^[h] s ∈ Set.Icc (0 : ℝ) 1 := fun h ↦ by
    induction h with
    | zero => exact ⟨hs.1, hs.2.le⟩
    | succ h ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(monotoneOn_pgf_Icc_prob ν ⟨le_rfl, zero_le_one⟩ ih ih.1).trans' (by
        rw [TauCeti.Probability.pgf_zero]; exact measureReal_nonneg),
        (monotoneOn_pgf_Icc_prob ν ih ⟨zero_le_one, le_rfl⟩ ih.2).trans (by
          rw [TauCeti.Probability.pgf_one, probReal_univ])⟩
  by_cases hsq : s ≤ q
  · have hbound : ∀ h : ℕ, (TauCeti.Probability.pgf id ν)^[h] 0 ≤
        (TauCeti.Probability.pgf id ν)^[h] s ∧ (TauCeti.Probability.pgf id ν)^[h] s ≤ q := by
      intro h; induction h with
      | zero => exact ⟨hs.1, hsq⟩
      | succ h ih =>
        have h0 := iterate_pgf_zero_mem_Icc ν h
        have hm := hiter_mem h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine ⟨monotoneOn_pgf_Icc_prob ν h0 hm ih.1, ?_⟩
        change TauCeti.Probability.pgf id ν ((TauCeti.Probability.pgf id ν)^[h] s) ≤
          gwExtinctionProb ν
        rw [← pgf_gwExtinctionProb ν]
        exact monotoneOn_pgf_Icc_prob ν hm hq ih.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_iterate_pgf_zero ν)
      tendsto_const_nhds (fun h ↦ (hbound h).1) (fun h ↦ (hbound h).2)
  · have hqs : q < s := not_le.mp hsq
    have hlt_s : ∀ h : ℕ, q ≤ (TauCeti.Probability.pgf id ν)^[h] s ∧
        (TauCeti.Probability.pgf id ν)^[h] s ≤ s := fun h ↦ by
      induction h with
      | zero => exact ⟨hqs.le, le_rfl⟩
      | succ h ih =>
        have hm := hiter_mem h
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · change gwExtinctionProb ν ≤
            TauCeti.Probability.pgf id ν ((TauCeti.Probability.pgf id ν)^[h] s)
          rw [← pgf_gwExtinctionProb ν]
          exact monotoneOn_pgf_Icc_prob ν hq hm ih.1
        · exact (monotoneOn_pgf_Icc_prob ν hm ⟨hs.1, hs.2.le⟩ ih.2).trans
            (pgf_lt_self_of_Ioo_gwExtinctionProb ν ⟨hqs, hs.2⟩).le
    have hanti : Antitone (fun h : ℕ ↦ (TauCeti.Probability.pgf id ν)^[h] s) := by
      refine antitone_nat_of_succ_le fun h ↦ ?_
      induction h with
      | zero => exact (pgf_lt_self_of_Ioo_gwExtinctionProb ν ⟨hqs, hs.2⟩).le
      | succ h ih =>
        rw [show (TauCeti.Probability.pgf id ν)^[h + 1 + 1] s =
            TauCeti.Probability.pgf id ν ((TauCeti.Probability.pgf id ν)^[h + 1] s) from
          Function.iterate_succ_apply' _ _ _]
        nth_rw 2 [Function.iterate_succ_apply']
        exact monotoneOn_pgf_Icc_prob ν (hiter_mem (h + 1)) (hiter_mem h) ih
    have hbdd : BddBelow (Set.range fun h : ℕ ↦ (TauCeti.Probability.pgf id ν)^[h] s) :=
      ⟨q, by rintro _ ⟨h, rfl⟩; exact (hlt_s h).1⟩
    let L := ⨅ h : ℕ, (TauCeti.Probability.pgf id ν)^[h] s
    have htend : Tendsto (fun h : ℕ ↦ (TauCeti.Probability.pgf id ν)^[h] s) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hLq : q ≤ L := le_ciInf fun h ↦ (hlt_s h).1
    have hLs : L ≤ s := ciInf_le hbdd 0
    have hL_fix : TauCeti.Probability.pgf id ν L = L := by
      have hmem : L ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hs.2]⟩
      have hcont : Tendsto
          (fun h : ℕ ↦ TauCeti.Probability.pgf id ν ((TauCeti.Probability.pgf id ν)^[h] s))
          atTop (𝓝 (TauCeti.Probability.pgf id ν L)) :=
        ((continuousOn_pgf_Icc ν) L hmem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
            (Eventually.of_forall fun h ↦
              Set.Icc_subset_Icc (by norm_num) le_rfl (hiter_mem h)))
      have hshift : Tendsto (fun h : ℕ ↦ (TauCeti.Probability.pgf id ν)^[h + 1] s) atTop (𝓝 L) :=
        (tendsto_add_atTop_iff_nat 1).mpr htend
      simp only [Function.iterate_succ_apply'] at hshift
      exact tendsto_nhds_unique hcont hshift
    have hLeq : L = q := by
      by_contra hne
      have hgt : q < L := lt_of_le_of_ne hLq (Ne.symm hne)
      exact (pgf_lt_self_of_Ioo_gwExtinctionProb ν ⟨hgt, hLs.trans_lt hs.2⟩).ne hL_fix
    dsimp only [q] at hLeq
    rwa [← hLeq]

/-- Bound on intermediate generation sizes `(gwDescendantMeasure ν h).real (Set.Ico 1 S)` via PGF
iterates at `1 / 2` and `0`. -/
theorem gwDescendantMeasure_real_Ico_one_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (h S : ℕ) :
    (gwDescendantMeasure ν h).real (Set.Ico 1 S) ≤
      (2 : ℝ) ^ S *
        ((TauCeti.Probability.pgf id ν)^[h] (1 / 2) - (TauCeti.Probability.pgf id ν)^[h] 0) := by
  let μ := gwDescendantMeasure ν h
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum : HasSum (fun k : ℕ ↦ μ.real {k} * (1 / 2 : ℝ) ^ k)
      (TauCeti.Probability.pgf id μ (1 / 2)) :=
    TauCeti.Probability.hasSum_pgf μ (t := 1 / 2) (by norm_num)
  have hsplit : ∑ k ∈ Finset.Ico 1 S, μ.real {k} * (1 / 2 : ℝ) ^ k ≤
      TauCeti.Probability.pgf id μ (1 / 2) - μ.real {0} := by
    have hle_sum : ∑ k ∈ Finset.Ico 1 S ∪ {0}, μ.real {k} * (1 / 2 : ℝ) ^ k ≤
        TauCeti.Probability.pgf id μ (1 / 2) :=
      (hsum.summable.sum_le_tsum (Finset.Ico 1 S ∪ {0}) fun k _ ↦
        mul_nonneg measureReal_nonneg (pow_nonneg (by norm_num) k)).trans_eq hsum.tsum_eq
    have hdisj : Disjoint (Finset.Ico 1 S) {0} := Finset.disjoint_singleton_right.mpr (by simp)
    rw [Finset.sum_union hdisj, Finset.sum_singleton, pow_zero, mul_one] at hle_sum
    linarith
  have hpow_ge : ∀ k ∈ Finset.Ico 1 S, ((2 : ℝ) ^ S)⁻¹ ≤ (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    rw [← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Ico.mp hk).2.le
  have hIco_eq : μ.real (Set.Ico 1 S) = ∑ k ∈ Finset.Ico 1 S, μ.real {k} := by
    rw [show Set.Ico 1 S = ⋃ k ∈ Finset.Ico 1 S, ({k} : Set ℕ) by ext k; simp]
    exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
  have hmul_le : ((2 : ℝ) ^ S)⁻¹ * μ.real (Set.Ico 1 S) ≤
      TauCeti.Probability.pgf id μ (1 / 2) - μ.real {0} := by
    rw [hIco_eq, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hsplit
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hpow_ge k hk) measureReal_nonneg
  dsimp only [μ] at hmul_le ⊢
  rw [pgf_gwDescendantMeasure ν h h12,
    ← iterate_pgf_zero_eq_gwDescendantMeasure_real_zero ν h] at hmul_le
  have h2S : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  calc (gwDescendantMeasure ν h).real (Set.Ico 1 S) =
        (2 : ℝ) ^ S * (((2 : ℝ) ^ S)⁻¹ * (gwDescendantMeasure ν h).real (Set.Ico 1 S)) := by
          field_simp [h2S.ne']
    _ ≤ (2 : ℝ) ^ S *
          ((TauCeti.Probability.pgf id ν)^[h] (1 / 2) -
            (TauCeti.Probability.pgf id ν)^[h] 0) :=
        mul_le_mul_of_nonneg_left hmul_le h2S.le

/-- Union bound on intermediate transition counts: starting from `r` ancestors, the probability
that the generation-`h` population falls in `[1, S)` is at most `r` times the single-ancestor
probability. -/
theorem gwTransitionMeasure_real_Ico_one_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (r h S : ℕ) :
    (gwTransitionMeasure ν r h).real (Set.Ico 1 S) ≤
      (r : ℝ) * (gwDescendantMeasure ν h).real (Set.Ico 1 S) := by
  let ρ := gwDescendantMeasure ν h
  let P : Measure (Fin r → ℕ) := Measure.pi fun _ : Fin r ↦ ρ
  have hmap : P.map (fun x : Fin r → ℕ ↦ ∑ i : Fin r, x i) = gwTransitionMeasure ν r h := by
    dsimp only [P, ρ]
    conv_rhs =>
      rw [gwTransitionMeasure_eq_convolutionPower_gwDescendantMeasure, ← Fintype.card_fin r]
    exact Measure.map_sum_pi_eq_convolutionPower (ι := Fin r) (gwDescendantMeasure ν h)
  have hsub : (fun x : Fin r → ℕ ↦ ∑ i : Fin r, x i) ⁻¹' Set.Ico 1 S ⊆
      ⋃ i : Fin r, (fun x : Fin r → ℕ ↦ x i) ⁻¹' Set.Ico 1 S := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Ico] at hx
    have hex : ∃ i : Fin r, 1 ≤ x i := by
      by_contra! h0
      have hs0 : ∑ i : Fin r, x i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (h0 i)
      omega
    obtain ⟨i, hi⟩ := hex
    exact Set.mem_iUnion.mpr ⟨i, hi, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt hx.2⟩
  rw [← hmap, Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Ico]
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans ?_
  rw [← Measure.real]
  have hbi := measureReal_biUnion_finset_le Finset.univ (μ := P)
    (fun i : Fin r ↦ (fun x : Fin r → ℕ ↦ x i) ⁻¹' Set.Ico 1 S)
  simp only [Finset.mem_univ, Set.iUnion_true] at hbi
  refine hbi.trans_eq ?_
  trans ∑ _i : Fin r, ρ.real (Set.Ico 1 S)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.real, Measure.real, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ico,
      (measurePreserving_eval (fun _ : Fin r ↦ ρ) i).map_eq]
  · simp [ρ]

/-- Exact extinction probability at generation `h` for `lampertiProcess` starting from `r`. -/
theorem infinitePi_real_lampertiProcess_eq_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (r h : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | lampertiProcess ξ r h = 0} =
      ((TauCeti.Probability.pgf id ν)^[h] 0) ^ r := by
  have hmap := infinitePi_map_lampertiProcess ν r h
  have h1 : (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | lampertiProcess ξ r h = 0} =
      (gwTransitionMeasure ν r h).real {0} := by
    rw [Measure.real, Measure.real, ← hmap,
      Measure.map_apply (measurable_lampertiProcess r h) (measurableSet_singleton 0)]
    rfl
  rw [h1, ← TauCeti.Probability.pgf_zero (gwTransitionMeasure ν r h),
    pgf_gwTransitionMeasure ν r h ⟨by norm_num, by norm_num⟩]

private lemma lampertiClock_eq_sum_lampertiProcess (ξ : ℕ → ℕ) (r h : ℕ) :
    lampertiClock ξ r h = ∑ t ∈ Finset.range h, lampertiProcess ξ r t := by
  induction h with
  | zero => simp [lampertiClock_zero]
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih, lampertiClock_succ, lampertiProcess_apply]

/-- Markov tail bound for the total BFS step count `lampertiClock ξ r h` over `h` generations. -/
theorem infinitePi_real_lampertiClock_ge_le (ν : Measure ℕ) [hν : HasFiniteOffspringMean ν]
    (r h M₀ : ℕ) :
    (M₀ : ℝ) * (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | M₀ ≤ lampertiClock ξ r h} ≤
      (r : ℝ) * ∑ t ∈ Finset.range h, (offspringMean ν) ^ t := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hint_t : ∀ t : ℕ, Integrable (fun ξ : ℕ → ℕ ↦ (lampertiProcess ξ r t : ℝ)) P := fun t ↦ by
    have hmean_t := (instHasFiniteOffspringMeanGwTransitionMeasure ν r t).integrable_natCast
    rw [← infinitePi_map_lampertiProcess ν r t] at hmean_t
    exact (integrable_map_measure
      (Measurable.of_discrete (α := ℕ) (β := ℝ)).aestronglyMeasurable
      (measurable_lampertiProcess r t).aemeasurable).mp hmean_t
  have hint_sum : Integrable (fun ξ : ℕ → ℕ ↦ (lampertiClock ξ r h : ℝ)) P := by
    simp_rw [lampertiClock_eq_sum_lampertiProcess, Nat.cast_sum]
    exact integrable_finsetSum _ fun t _ ↦ hint_t t
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ξ ↦ Nat.cast_nonneg (lampertiClock ξ r h)) hint_sum (M₀ : ℝ)
  have hset : {ξ : ℕ → ℕ | (M₀ : ℝ) ≤ (lampertiClock ξ r h : ℝ)} =
      {ξ | M₀ ≤ lampertiClock ξ r h} := by
    ext ξ; simp [Nat.cast_le]
  rw [hset] at hmark
  refine hmark.trans_eq ?_
  simp_rw [lampertiClock_eq_sum_lampertiProcess, Nat.cast_sum]
  rw [integral_finsetSum _ fun t _ ↦ hint_t t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← integral_map (measurable_lampertiProcess r t).aemeasurable
      (Measurable.of_discrete (α := ℕ)).aestronglyMeasurable,
    infinitePi_map_lampertiProcess ν r t, ← offspringMean_def, offspringMean_gwTransitionMeasure]

/-- Given `D` satisfying Theorem 2.2 hypotheses, `q_root ∈ (0, 1)`, and `ε > 0`, produces fixed
horizon parameters `(S, h, M₀, J)` controlling every branching approximation error. -/
theorem exists_finiteHorizon_tree_params {D : Measure ℕ} [IsProbabilityMeasure D]
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    {q_root : ℝ} (hq : q_root ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ S h M₀ J : ℕ, 1 ≤ S ∧ 1 ≤ h ∧ 1 ≤ M₀ ∧ 1 ≤ J ∧
      q_root ^ S < ε / 32 ∧
      twoStageExtinctionProb D -
        TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id (shiftedNatSizeBias D))^[h] 0) <
        ε / 32 ∧
      (∫ r : ℕ, (r : ℝ) ∂D) *
        (gwDescendantMeasure (shiftedNatSizeBias D) h).real (Set.Ico 1 S) < ε / 32 ∧
      (∑ r ∈ Finset.range (J + 1), D.real {r} *
        (Measure.infinitePi fun _ : ℕ ↦ shiftedNatSizeBias D).real
          {ξ | M₀ ≤ lampertiClock ξ r h}) < ε / 32 ∧
      D.real (Set.Ioi J) < ε / 32 ∧
      (M₀ : ℝ) * (shiftedNatSizeBias D).real (Set.Ici J) < ε / 64 := by
  let Z := shiftedNatSizeBias D
  have hsup : IsSupercriticalOffspring Z := isSupercriticalOffspring_shiftedNatSizeBias hmgf hsuper
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  have hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D := (integral_nonneg fun _ ↦ Nat.cast_nonneg _).lt_of_ne'
    fun hz ↦ hsuper.ne' (integral_eq_zero_of_ae (by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _) hInt1).mp hz]
        with r hr; simp [hr]))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_iff.mpr
    (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩)).eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / 32)))
  let S := max S₀ 1
  have hqS : q_root ^ S < ε / 32 := hS₀ S (le_max_left _ _)
  have hpg_0 : Tendsto (fun h : ℕ ↦ (TauCeti.Probability.pgf id Z)^[h] 0) atTop
      (𝓝 (gwExtinctionProb Z)) := tendsto_iterate_pgf_zero Z
  have hpg_12 : Tendsto (fun h : ℕ ↦ (TauCeti.Probability.pgf id Z)^[h] (1 / 2)) atTop
      (𝓝 (gwExtinctionProb Z)) :=
    tendsto_iterate_pgf_of_mem_Ico Z ⟨by norm_num, by norm_num⟩
  have hD_cont : Tendsto (fun h : ℕ ↦ TauCeti.Probability.pgf id D
      ((TauCeti.Probability.pgf id Z)^[h] 0)) atTop (𝓝 (twoStageExtinctionProb D)) := by
    rw [twoStageExtinctionProb_def]
    exact ((continuousOn_pgf_Icc D) (gwExtinctionProb Z)
      (Set.Icc_subset_Icc (by norm_num) le_rfl (gwExtinctionProb_mem_Icc Z))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpg_0
          (Eventually.of_forall fun n ↦
            Set.Icc_subset_Icc (by norm_num) le_rfl (iterate_pgf_zero_mem_Icc Z n)))
  have hIco_tend : Tendsto (fun h : ℕ ↦ (∫ r : ℕ, (r : ℝ) ∂D) *
      (gwDescendantMeasure Z h).real (Set.Ico 1 S)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun h : ℕ ↦ (∫ r : ℕ, (r : ℝ) ∂D) * ((2 : ℝ) ^ S *
        ((TauCeti.Probability.pgf id Z)^[h] (1 / 2) -
          (TauCeti.Probability.pgf id Z)^[h] 0))) atTop (𝓝 0) := by
      simpa using ((hpg_12.sub hpg_0).const_mul ((2 : ℝ) ^ S)).const_mul (∫ r : ℕ, (r : ℝ) ∂D)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun _ ↦ mul_nonneg hμD_pos.le measureReal_nonneg)
      (fun h ↦ mul_le_mul_of_nonneg_left (gwDescendantMeasure_real_Ico_one_le Z h S) hμD_pos.le)
  have hsub_ev : Tendsto (fun h : ℕ ↦ twoStageExtinctionProb D -
      TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id Z)^[h] 0)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := twoStageExtinctionProb D)).sub hD_cont
  have h1_ev : ∀ᶠ h : ℕ in atTop,
      twoStageExtinctionProb D -
        TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id Z)^[h] 0) < ε / 32 :=
    hsub_ev.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 32))
  have h2_ev : ∀ᶠ h : ℕ in atTop,
      (∫ r : ℕ, (r : ℝ) ∂D) * (gwDescendantMeasure Z h).real (Set.Ico 1 S) < ε / 32 :=
    hIco_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 32))
  obtain ⟨h₀, hh₀⟩ := (eventually_ge_atTop 1 |>.and (h1_ev.and h2_ev)).exists_forall_of_atTop
  rcases hh₀ h₀ le_rfl with ⟨hh_ge1, h_ext_gap, h_ico_gap⟩
  let C_h := ∑ t ∈ Finset.range h₀, (offspringMean Z) ^ t
  let M₀ := Nat.ceil (64 * (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) / ε) + 1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.le_add_left 1 _
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by positivity
  have hCh_nn : 0 ≤ C_h := Finset.sum_nonneg fun t _ ↦ pow_nonneg (offspringMean_nonneg Z) t
  have hM₀_bd : (C_h * (∫ r : ℕ, (r : ℝ) ∂D)) / (M₀ : ℝ) < ε / 32 := by
    have hlt : 64 * (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) / ε < (M₀ : ℝ) := by
      dsimp [M₀]; push_cast
      linarith [Nat.le_ceil (64 * (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) / ε)]
    rw [div_lt_iff₀ hM₀_pos]
    have h1 := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < ε / 64)
    have halg : (64 * (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) / ε) * (ε / 64) =
        (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) := by field_simp [hε.ne']
    rw [halg] at h1
    nlinarith [show C_h * (∫ r : ℕ, (r : ℝ) ∂D) < (C_h + 1) * (∫ r : ℕ, (r : ℝ) ∂D) by
      linarith, hμD_pos]
  have htail_Ici : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
      Tendsto (fun n : ℕ ↦ ν.real (Set.Ici n)) atTop (𝓝 0) := fun ν _ ↦ by
    have hanti : Antitone (fun n : ℕ ↦ Set.Ici n) := fun _ _ h ↦ Set.Ici_subset_Ici.mpr h
    have hemp : (⋂ n : ℕ, Set.Ici n) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨x + 1, by omega⟩
    have ht := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ ↦ Set.Ici n)
      (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
    rw [hemp, measure_empty] at ht
    exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht |>.trans_eq (by simp)
  have hJ1 : ∀ᶠ J : ℕ in atTop, D.real (Set.Ioi J) < ε / 32 := by
    filter_upwards [(htail_Ici D).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 32))]
      with J hJ
    exact (measureReal_mono (Set.Ioi_subset_Ici_self) (measure_ne_top D _)).trans_lt hJ
  have hJ2 : ∀ᶠ J : ℕ in atTop, (M₀ : ℝ) * Z.real (Set.Ici J) < ε / 64 :=
    ((htail_Ici Z).const_mul (M₀ : ℝ)).eventually (gt_mem_nhds (by
      simpa using div_pos hε (by norm_num : (0 : ℝ) < 64)))
  obtain ⟨J₀, hJ₀⟩ := (eventually_ge_atTop 1 |>.and (hJ1.and hJ2)).exists_forall_of_atTop
  obtain ⟨hJ_ge1, hDJ, hZJ⟩ := hJ₀ J₀ le_rfl
  have hsum_lam : (∑ r ∈ Finset.range (J₀ + 1), D.real {r} *
      (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h₀}) < ε / 32 := by
    have hterm : ∀ r : ℕ, D.real {r} *
        (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h₀} ≤
        (C_h / (M₀ : ℝ)) * ((r : ℝ) * D.real {r}) := fun r ↦ by
      have h1 := infinitePi_real_lampertiClock_ge_le Z r h₀ M₀
      have h2 : (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h₀} ≤
          (r : ℝ) * C_h / (M₀ : ℝ) := (le_div_iff₀ hM₀_pos).mpr (by linarith)
      calc D.real {r} *
            (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h₀}
          ≤ D.real {r} * ((r : ℝ) * C_h / (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 measureReal_nonneg
        _ = (C_h / (M₀ : ℝ)) * ((r : ℝ) * D.real {r}) := by ring
    have htsum_D : HasSum (fun r : ℕ ↦ (r : ℝ) * D.real {r}) (∫ r : ℕ, (r : ℝ) ∂D) := by
      have hu : (⋃ r : ℕ, ({r} : Set ℕ)) = Set.univ := by ext r; simp
      have h1 := hasSum_integral_iUnion (fun _ ↦ .of_discrete)
        (fun _ _ h ↦ Set.disjoint_singleton.mpr h) (by rw [hu]; exact integrableOn_univ.mpr hInt1)
      rw [hu, Measure.restrict_univ] at h1
      refine h1.congr_fun fun r ↦ ((setIntegral_congr_fun .of_discrete
        (g := fun _ : ℕ ↦ (r : ℝ)) fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk]).trans ?_).symm
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hfin_le : ∑ r ∈ Finset.range (J₀ + 1), (r : ℝ) * D.real {r} ≤
        ∫ r : ℕ, (r : ℝ) ∂D :=
      (htsum_D.summable.sum_le_tsum (Finset.range (J₀ + 1)) fun r _ ↦
        mul_nonneg (Nat.cast_nonneg r) measureReal_nonneg).trans_eq htsum_D.tsum_eq
    calc ∑ r ∈ Finset.range (J₀ + 1), D.real {r} *
          (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h₀}
        ≤ ∑ r ∈ Finset.range (J₀ + 1), (C_h / (M₀ : ℝ)) * ((r : ℝ) * D.real {r}) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (C_h / (M₀ : ℝ)) * ∑ r ∈ Finset.range (J₀ + 1), (r : ℝ) * D.real {r} := by
          rw [← Finset.mul_sum]
      _ ≤ (C_h / (M₀ : ℝ)) * (∫ r : ℕ, (r : ℝ) ∂D) :=
          mul_le_mul_of_nonneg_left hfin_le (div_nonneg hCh_nn hM₀_pos.le)
      _ = (C_h * (∫ r : ℕ, (r : ℝ) ∂D)) / (M₀ : ℝ) := by ring
      _ < ε / 32 := hM₀_bd
  exact ⟨S, h₀, M₀, J₀, le_max_right _ _, hh_ge1, hM₀_ge1, hJ_ge1, hqS, h_ext_gap, h_ico_gap,
    hsum_lam, hDJ, hZJ⟩

end BranchingBounds

/-! ### 2. Clean Bounded-Horizon BFS Queue Explorer and `NoInitHitInv` -/

section CleanExplorer

/-- Clean-attempt closure invariant: `st.V_cur` remains disjoint from `V_init`, and no edge
escapes `st.V_cur` outside active queues `st.Q_cur ∪ st.Q_next`. -/
structure NoInitHitInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (V_init : Finset (CompartmentVertex d k m))
    (st : StubState deg) : Prop where
  V_init_sub : V_init ⊆ st.V_seen
  V_cur_disj : Disjoint st.V_cur V_init
  no_escape : ∀ h : SimpleGraph.HalfEdge deg, h.1 ∈ st.V_cur → σ h ≠ h →
    (σ h).1 ∈ st.V_cur ∨ h ∈ st.Q_cur ∨ h ∈ st.Q_next

theorem NoInitHitInv.nextAttempt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) {st : StubState deg}
    {v : CompartmentVertex d k m} (hv : v ∉ st.V_seen) :
    NoInitHitInv σ st.V_seen (st.nextAttempt v) := by
  rw [StubState.nextAttempt_def]
  exact
    { V_init_sub := Finset.subset_insert _ _
      V_cur_disj := Finset.disjoint_singleton_left.mpr hv
      no_escape := fun h hh _ ↦ .inr (.inl (by simpa using Finset.mem_singleton.mp hh)) }

theorem NoInitHitInv.rolloverGen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {V_init : Finset (CompartmentVertex d k m)}
    {st : StubState deg} (hni : NoInitHitInv σ V_init st) :
    NoInitHitInv σ V_init st.rolloverGen := by
  rw [StubState.rolloverGen_def]; split_ifs with h
  · exact
      { V_init_sub := hni.V_init_sub
        V_cur_disj := hni.V_cur_disj
        no_escape := fun x hx hne ↦ by
          rcases hni.no_escape x hx hne with h1 | h2 | h3
          · exact .inl h1
          · simp [h.1] at h2
          · exact .inr (.inl h3) }
  · exact hni

theorem NoInitHitInv.popQCurStep_fresh {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {V_init : Finset (CompartmentVertex d k m)} {st : StubState deg}
    (hinv : StubInv st) (hni : NoInitHitInv σ V_init st)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hQ : st.Q_cur = h' :: rest) (hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen) :
    NoInitHitInv σ V_init (popQCurStep σ st) := by
  have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
  rw [popQCurStep_def, hQ]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h]
  refine
    { V_init_sub := hni.V_init_sub.trans (Finset.subset_insert _ _)
      V_cur_disj := Finset.disjoint_insert_left.mpr
        ⟨fun hm ↦ hfresh.2 (hni.V_init_sub hm), hni.V_cur_disj⟩
      no_escape := fun x hx hne ↦ by
        simp only [Finset.mem_insert] at hx
        rcases hx with hxu | hx_old
        · by_cases hxσ : x = σ h'
          · subst hxσ; rw [hσ h']
            exact .inl (Finset.mem_insert_of_mem (hinv.Q_cur_in_V_cur h' hh'_mem))
          · exact .inr (.inr (List.mem_append.mpr (.inr
              (mem_vertexHalfEdgesOther.mpr ⟨hxu, hxσ⟩))))
        · rcases hni.no_escape x hx_old hne with h1 | h2 | h3
          · exact .inl (Finset.mem_insert_of_mem h1)
          · rw [hQ, List.mem_cons] at h2
            rcases h2 with rfl | hr
            · exact .inl (Finset.mem_insert_self _ _)
            · exact .inr (.inl hr)
          · exact .inr (.inr (List.mem_append.mpr (.inl h3))) }

/-- If `StubCompInv` and `NoInitHitInv` hold and `st.totalQueue = 0`, then `st.V_cur` equals the
full connected component `componentFinset σ v₀`. -/
theorem componentFinset_eq_V_cur_of_noInitHitInv {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {V_init : Finset (CompartmentVertex d k m)}
    {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hcinv : StubCompInv σ v₀ st) (hni : NoInitHitInv σ V_init st) (hq : st.totalQueue = 0) :
    st.V_cur = componentFinset σ v₀ := by
  have hQc : st.Q_cur = [] :=
    List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
  have hQn : st.Q_next = [] :=
    List.eq_nil_of_length_eq_zero (by rw [StubState.totalQueue_def] at hq; omega)
  refine Finset.Subset.antisymm hcinv.V_cur_sub_comp fun w hw ↦ ?_
  have hclosed : ∀ x y, x ∈ st.V_cur → (toCompartmentGraph σ).Adj x y → y ∈ st.V_cur := by
    intro x y hx hadj
    obtain ⟨h, hne, rfl, hy⟩ := (toCompartmentGraph_adj_of_involutive hσ x y).mp hadj
    rcases hni.no_escape h hx hne with h1 | h2 | h3
    · exact hy ▸ h1
    · simp [hQc] at h2
    · simp [hQn] at h3
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp (mem_componentFinset.mp hw)
  have hwalk : ∀ {u z}, (toCompartmentGraph σ).Walk u z → u ∈ st.V_cur → z ∈ st.V_cur := by
    intro u z q hu
    induction q with
    | nil => exact hu
    | cons _ hl _ ih => exact ih (hclosed _ _ hu ⟨_, hl⟩)
  exact hwalk p hcinv.v₀_mem

/-- Deterministic bounded-horizon BFS queue explorer up to generation `h`, step budget `N`, and
non-root offspring cap `< J`, halting cleanly with `true` when `totalQueue = 0` or generation
`h - 1` completes (`Q_cur = [] ∧ gen + 1 = h`), and with `false` upon collision, `deg - 1 ≥ J`,
or budget exhaustion. -/
def exploreClean {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (h J : ℕ) :
    ℕ → Equiv.Perm (SimpleGraph.HalfEdge deg) → StubState deg → StubState deg × Bool
  | 0, _, st => (st, decide (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h)))
  | N + 1, σ, st =>
    if st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h) then (st, true)
    else
      let st' := stubStep σ st
      match st.rolloverGen.Q_cur with
      | [] => (st', false)
      | h' :: _ =>
        if σ h' ≠ h' ∧ (σ h').1 ∉ st.rolloverGen.V_seen ∧ deg (σ h').1 - 1 < J then
          exploreClean deg h J N σ st'
        else (st', false)

theorem exploreClean_zero {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (h J : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    exploreClean deg h J 0 σ st =
      (st, decide (st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h))) := by rfl

theorem exploreClean_succ {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) (h J N : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    exploreClean deg h J (N + 1) σ st =
      if st.totalQueue = 0 ∨ (st.Q_cur = [] ∧ st.gen + 1 = h) then (st, true)
      else
        let st' := stubStep σ st
        match st.rolloverGen.Q_cur with
        | [] => (st', false)
        | h' :: _ =>
          if σ h' ≠ h' ∧ (σ h').1 ∉ st.rolloverGen.V_seen ∧ deg (σ h').1 - 1 < J then
            exploreClean deg h J N σ st'
          else (st', false) := by rfl

theorem exploreClean_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (h J N : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ)
    {V_init : Finset (CompartmentVertex d k m)} {v₀ : CompartmentVertex d k m}
    {st : StubState deg} (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st)
    (hni : NoInitHitInv σ V_init st) :
    let res := exploreClean deg h J N σ st
    st.A ⊆ res.1.A ∧ st.V_seen ⊆ res.1.V_seen ∧ st.V_cur ⊆ res.1.V_cur ∧
      #(res.1.A \ st.A) ≤ 2 * N ∧ #(res.1.V_seen \ st.V_seen) ≤ N ∧
      #(res.1.V_cur \ st.V_cur) ≤ N ∧ StubInv res.1 ∧
      StubCompInv σ v₀ res.1 ∧ AgreesOn st.A st.f res.1.f ∧ AgreesOn res.1.A res.1.f σ ∧
      (res.2 = true →
        NoInitHitInv σ V_init res.1 ∧
          (res.1.totalQueue = 0 ∨ (res.1.Q_cur = [] ∧ res.1.gen + 1 = h))) := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  induction N generalizing st with
  | zero =>
    rw [exploreClean_zero]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, by simp,
      hinv, hcinv, agreesOn_iff.mpr fun _ _ ↦ rfl, hcinv.agrees,
      fun ht ↦ ⟨hni, by simpa using ht⟩⟩
  | succ N ih =>
    rw [exploreClean_succ]; split_ifs with hterm
    · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, by simp,
        hinv, hcinv, agreesOn_iff.mpr fun _ _ ↦ rfl, hcinv.agrees, fun _ ↦ ⟨hni, hterm⟩⟩
    · have hq_pos : 0 < st.totalQueue := Nat.pos_of_ne_zero fun h0 ↦ hterm (.inl h0)
      have hQr_ne : st.rolloverGen.Q_cur ≠ [] :=
        rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq_pos
      obtain ⟨h', rest, hQr⟩ := List.exists_cons_of_ne_nil hQr_ne
      dsimp only; rw [hQr]; dsimp only
      have hA_st : st.A ⊆ (stubStep σ st).A := by
        rw [stubStep_def]; simpa [StubState.rolloverGen_A] using
          A_subset_popQCurStep σ st.rolloverGen
      have hVs_st : st.V_seen ⊆ (stubStep σ st).V_seen := by
        rw [stubStep_def]; simpa [show st.rolloverGen.V_seen = st.V_seen by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          V_seen_subset_popQCurStep σ st.rolloverGen
      have hVc_st : st.V_cur ⊆ (stubStep σ st).V_cur := by
        rw [stubStep_def]; simpa [show st.rolloverGen.V_cur = st.V_cur by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          V_cur_subset_popQCurStep σ st.rolloverGen
      have hAc_st : #((stubStep σ st).A \ st.A) ≤ 2 := by
        rw [stubStep_def]; simpa [StubState.rolloverGen_A] using
          card_A_sdiff_popQCurStep_le σ st.rolloverGen
      have hVsc_st : #((stubStep σ st).V_seen \ st.V_seen) ≤ 1 := by
        rw [stubStep_def]; simpa [show st.rolloverGen.V_seen = st.V_seen by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          card_V_seen_sdiff_popQCurStep_le σ st.rolloverGen
      have hVcc_st : #((stubStep σ st).V_cur \ st.V_cur) ≤ 1 := by
        rw [stubStep_def]; simpa [show st.rolloverGen.V_cur = st.V_cur by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl] using
          card_V_cur_sdiff_popQCurStep_le σ st.rolloverGen
      have hinv' : StubInv (stubStep σ st) := hinv.stubStep hσ hcinv.agrees
      have hcinv' : StubCompInv σ v₀ (stubStep σ st) := hcinv.stubStep hallow hinv
      have hagr_old' : AgreesOn st.A st.f (stubStep σ st).f :=
        agreesOn_old_stubStep hσ hinv hcinv.agrees
      split_ifs with hfresh
      · have hni' : NoInitHitInv σ V_init (stubStep σ st) := by
          rw [stubStep_def]
          exact hni.rolloverGen.popQCurStep_fresh hσ hinv.rolloverGen hQr ⟨hfresh.1, hfresh.2.1⟩
        obtain ⟨hA, hVs, hVc, hAc, hVsc, hVcc, hinv_f, hcinv_f, hagr_old, hagr_f, hok⟩ :=
          ih hinv' hcinv' hni'
        set res := exploreClean deg h J N σ (stubStep σ st)
        have hsd : ∀ {α : Type} [DecidableEq α] (S T U : Finset α),
            #(S \ U) ≤ #(S \ T) + #(T \ U) := fun S T U ↦
          (Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
            by_cases hm : x ∈ T <;> [exact .inr ⟨hm, hx.2⟩; exact .inl ⟨hx.1, hm⟩]).trans
              (Finset.card_union_le _ _)
        exact ⟨hA_st.trans hA, hVs_st.trans hVs, hVc_st.trans hVc,
          by have := hsd res.1.A (stubStep σ st).A st.A; omega,
          by have := hsd res.1.V_seen (stubStep σ st).V_seen st.V_seen; omega,
          by have := hsd res.1.V_cur (stubStep σ st).V_cur st.V_cur; omega, hinv_f, hcinv_f,
          agreesOn_iff.mpr fun x hx ↦ (agreesOn_iff.mp hagr_old x (hA_st hx)).trans
            (agreesOn_iff.mp hagr_old' x hx), hagr_f, hok⟩
      · exact ⟨hA_st, hVs_st, hVc_st, hAc_st.trans (by omega), hVsc_st.trans (by omega),
          hVcc_st.trans (by omega), hinv', hcinv', hagr_old', hcinv'.agrees,
          fun hf ↦ by simp at hf⟩

private lemma exploreClean_A_subset {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h J N : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ) :
    ∀ {st : StubState deg}, StubInv st → AgreesOn st.A st.f σ →
      st.A ⊆ (exploreClean deg h J N σ st).1.A ∧
        AgreesOn st.A st.f (exploreClean deg h J N σ st).1.f := by
  induction N with
  | zero =>
    intro st _ _; rw [exploreClean_zero]
    exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl⟩
  | succ N ih =>
    intro st hinv hagr
    rw [exploreClean_succ]; split_ifs with hterm
    · exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl⟩
    · have hq_pos : 0 < st.totalQueue := Nat.pos_of_ne_zero fun h0 ↦ hterm (.inl h0)
      obtain ⟨h', rest, hQr⟩ := List.exists_cons_of_ne_nil
        (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq_pos)
      dsimp only; rw [hQr]; dsimp only
      have hA : st.A ⊆ (stubStep σ st).A := by
        rw [stubStep_def]; simpa [StubState.rolloverGen_A] using
          A_subset_popQCurStep σ st.rolloverGen
      have hold : AgreesOn st.A st.f (stubStep σ st).f := agreesOn_old_stubStep hσ hinv hagr
      split_ifs
      · obtain ⟨h1, h2⟩ := ih (hinv.stubStep hσ hagr) (agreesOn_stubStep_of_agreesOn hσ hagr)
        exact ⟨hA.trans h1, agreesOn_iff.mpr fun x hx ↦
          (agreesOn_iff.mp h2 x (hA hx)).trans (agreesOn_iff.mp hold x hx)⟩
      · exact ⟨hA, hold⟩

theorem exploreClean_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (h J N : ℕ) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    (hagr' : AgreesOn (exploreClean deg h J N σ st).1.A
      (exploreClean deg h J N σ st).1.f σ') :
    exploreClean deg h J N σ' st = exploreClean deg h J N σ st := by
  induction N generalizing st with
  | zero => rw [exploreClean_zero, exploreClean_zero]
  | succ N ih =>
    rw [exploreClean_succ, exploreClean_succ]; split_ifs with hterm
    · rfl
    · have hq_pos : 0 < st.totalQueue := Nat.pos_of_ne_zero fun h0 ↦ hterm (.inl h0)
      obtain ⟨h', rest, hQr⟩ := List.exists_cons_of_ne_nil
        (rolloverGen_Q_cur_nonempty_of_totalQueue_pos hq_pos)
      dsimp only; rw [hQr]; dsimp only
      let st' := stubStep σ st
      have hinv' : StubInv st' := hinv.stubStep hσ hagr
      have hagr'_st : AgreesOn st'.A st'.f σ := agreesOn_stubStep_of_agreesOn hσ hagr
      have hh'_mem : h' ∈ st'.A := by
        dsimp only [st']; rw [stubStep_def, popQCurStep_def, hQr]; dsimp only
        split_ifs <;> exact Finset.mem_insert_self _ _
      have hres_eq : (if σ h' ≠ h' ∧ (σ h').1 ∉ st.rolloverGen.V_seen ∧ deg (σ h').1 - 1 < J then
          exploreClean deg h J N σ st' else (st', false)) =
          exploreClean deg h J (N + 1) σ st := by
        rw [exploreClean_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm hterm]
        dsimp only; rw [hQr]
      have hsub_st' : st'.A ⊆ (exploreClean deg h J (N + 1) σ st).1.A ∧
          AgreesOn st'.A st'.f (exploreClean deg h J (N + 1) σ st).1.f := by
        rw [← hres_eq]; split_ifs
        · exact exploreClean_A_subset h J N hσ hinv' hagr'_st
        · exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl⟩
      have hagr_st' : AgreesOn st'.A st'.f σ' := agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp hagr' x (hsub_st'.1 hx)).trans (agreesOn_iff.mp hsub_st'.2 x hx)
      have hσ_eq : σ' h' = σ h' :=
        (agreesOn_iff.mp hagr_st' h' hh'_mem).trans (agreesOn_iff.mp hagr'_st h' hh'_mem).symm
      have hstep_eq : stubStep σ' st = st' :=
        stubStep_congr_of_agreesOn Finset.Subset.rfl hagr'_st hagr_st'
      rw [hσ_eq, hstep_eq]
      split_ifs with hcond
      · rw [← hres_eq, ite_eq_left_iff.mpr fun hm ↦ absurd hcond hm] at hagr'
        exact ih hinv' hagr'_st hagr'
      · rfl

end CleanExplorer

/-! ### 3. Pure Galton-Watson Queue Simulation and Tree Bounds -/

section TreeQueueAndCoupling

/-- Exact finite-horizon queue-state probability under offspring law `ν` up to horizon `h`,
degree truncation `J`, and remaining step budget `N`. -/
noncomputable def treeEvalProb (ν : Measure ℕ) (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, g, q_c, q_n =>
    if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then (if Φ g q_c q_n then 1 else 0) else 0
  | N + 1, g, q_c, q_n =>
    if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then (if Φ g q_c q_n then 1 else 0)
    else
      let g' := if q_c = 0 then g + 1 else g
      let q_c' := if q_c = 0 then q_n else q_c
      let q_n' := if q_c = 0 then 0 else q_n
      ∑ c ∈ Finset.range J, ν.real {c} * treeEvalProb ν h J Φ N g' (q_c' - 1) (q_n' + c)

theorem treeEvalProb_zero (ν : Measure ℕ) (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) (g q_c q_n : ℕ) :
    treeEvalProb ν h J Φ 0 g q_c q_n =
      if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then (if Φ g q_c q_n then 1 else 0) else 0 := by
  rfl

theorem treeEvalProb_succ (ν : Measure ℕ) (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool)
    (N g q_c q_n : ℕ) :
    treeEvalProb ν h J Φ (N + 1) g q_c q_n =
      if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then (if Φ g q_c q_n then 1 else 0)
      else
        let g' := if q_c = 0 then g + 1 else g
        let q_c' := if q_c = 0 then q_n else q_c
        let q_n' := if q_c = 0 then 0 else q_n
        ∑ c ∈ Finset.range J, ν.real {c} * treeEvalProb ν h J Φ N g' (q_c' - 1) (q_n' + c) := by
  rfl

theorem treeEvalProb_nonneg (ν : Measure ℕ) (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool)
    (N g q_c q_n : ℕ) : 0 ≤ treeEvalProb ν h J Φ N g q_c q_n := by
  induction N generalizing g q_c q_n with
  | zero =>
    rw [treeEvalProb_zero]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ht, ↓reduceIte, le_rfl]
  | succ N ih =>
    rw [treeEvalProb_succ]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ht, ↓reduceIte]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg measureReal_nonneg (ih _ _ _)

theorem treeEvalProb_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (h J : ℕ)
    (Φ : ℕ → ℕ → ℕ → Bool) (N g q_c q_n : ℕ) : treeEvalProb ν h J Φ N g q_c q_n ≤ 1 := by
  induction N generalizing g q_c q_n with
  | zero =>
    rw [treeEvalProb_zero]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ht, ↓reduceIte, zero_le_one]
  | succ N ih =>
    rw [treeEvalProb_succ]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ht, ↓reduceIte]
      calc ∑ c ∈ Finset.range J, ν.real {c} * treeEvalProb ν h J Φ N _ _ _
          ≤ ∑ c ∈ Finset.range J, ν.real {c} * 1 :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (ih _ _ _) measureReal_nonneg
        _ = ν.real (⋃ c ∈ Finset.range J, ({c} : Set ℕ)) := by
            simp only [mul_one]
            exact (measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
              (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)).symm
        _ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Additivity of `treeEvalProb` over disjoint terminal predicates. -/
theorem treeEvalProb_add_of_disjoint (ν : Measure ℕ) (h J : ℕ)
    (Φ₁ Φ₂ Φ : ℕ → ℕ → ℕ → Bool)
    (hdisj : ∀ g q_c q_n, ¬ (Φ₁ g q_c q_n = true ∧ Φ₂ g q_c q_n = true))
    (hun : ∀ g q_c q_n, Φ g q_c q_n = (Φ₁ g q_c q_n || Φ₂ g q_c q_n)) :
    ∀ N g q_c q_n,
      treeEvalProb ν h J Φ N g q_c q_n =
        treeEvalProb ν h J Φ₁ N g q_c q_n + treeEvalProb ν h J Φ₂ N g q_c q_n := by
  intro N; induction N with
  | zero =>
    intro g q_c q_n; simp only [treeEvalProb_zero]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte, hun]
      cases h1 : Φ₁ g q_c q_n <;> cases h2 : Φ₂ g q_c q_n
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, zero_add]
      · simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true, add_zero]
      · exact (hdisj g q_c q_n ⟨h1, h2⟩).elim
    · simp only [ht, ↓reduceIte, add_zero]
  | succ N ih =>
    intro g q_c q_n; simp only [treeEvalProb_succ]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte, hun]
      cases h1 : Φ₁ g q_c q_n <;> cases h2 : Φ₂ g q_c q_n
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, zero_add]
      · simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true, add_zero]
      · exact (hdisj g q_c q_n ⟨h1, h2⟩).elim
    · simp only [ht, ↓reduceIte]
      simp_rw [ih, mul_add, Finset.sum_add_distrib]

/-- Pure offspring-sequence BFS queue simulator matching `exploreClean` on `ξ : ℕ → ℕ`. -/
def simQueue (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, g, q_c, q_n, _ => decide (q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)) && Φ g q_c q_n
  | N + 1, g, q_c, q_n, ξ =>
    if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then Φ g q_c q_n
    else
      let g' := if q_c = 0 then g + 1 else g
      let q_c' := if q_c = 0 then q_n else q_c
      let q_n' := if q_c = 0 then 0 else q_n
      decide (ξ 0 < J) && simQueue h J Φ N g' (q_c' - 1) (q_n' + ξ 0) (fun k ↦ ξ (k + 1))

theorem simQueue_zero (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) (g q_c q_n : ℕ) (ξ : ℕ → ℕ) :
    simQueue h J Φ 0 g q_c q_n ξ =
      (decide (q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)) && Φ g q_c q_n) := by rfl

theorem simQueue_succ (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) (N g q_c q_n : ℕ) (ξ : ℕ → ℕ) :
    simQueue h J Φ (N + 1) g q_c q_n ξ =
      if q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h) then Φ g q_c q_n
      else
        let g' := if q_c = 0 then g + 1 else g
        let q_c' := if q_c = 0 then q_n else q_c
        let q_n' := if q_c = 0 then 0 else q_n
        decide (ξ 0 < J) &&
          simQueue h J Φ N g' (q_c' - 1) (q_n' + ξ 0) (fun k ↦ ξ (k + 1)) := by rfl

private lemma measurable_simQueue (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool)
    (N g q_c q_n : ℕ) : Measurable (fun ξ : ℕ → ℕ ↦ simQueue h J Φ N g q_c q_n ξ) := by
  induction N generalizing g q_c q_n with
  | zero => exact measurable_const
  | succ N ih =>
    simp_rw [simQueue_succ]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · simp only [ht, ↓reduceIte]; exact measurable_const
    · simp only [ht, ↓reduceIte]
      have hm0 : Measurable (fun ξ : ℕ → ℕ ↦ decide (ξ 0 < J)) :=
        (measurable_of_countable (fun a ↦ decide (a < J))).comp (measurable_pi_apply 0)
      let g' := if q_c = 0 then g + 1 else g
      let q_c' := if q_c = 0 then q_n else q_c
      let q_n' := if q_c = 0 then 0 else q_n
      have hm_pair : Measurable (fun p : (ℕ → ℕ) × ℕ ↦
          simQueue h J Φ N g' (q_c' - 1) (q_n' + p.2) p.1) :=
        measurable_from_prod_countable_left
          (f := fun p : (ℕ → ℕ) × ℕ ↦ simQueue h J Φ N g' (q_c' - 1) (q_n' + p.2) p.1)
          fun c ↦ ih g' (q_c' - 1) (q_n' + c)
      have hm_shift : Measurable ((fun p : (ℕ → ℕ) × ℕ ↦
            simQueue h J Φ N g' (q_c' - 1) (q_n' + p.2) p.1) ∘
          fun ξ : ℕ → ℕ ↦ ((fun k ↦ ξ (k + 1)), ξ 0)) :=
        hm_pair.comp ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)).prodMk
          (measurable_pi_apply 0))
      exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (hm0.prodMk hm_shift)

/-- Exact equality between the `Measure.infinitePi` probability of `simQueue` and `treeEvalProb`. -/
theorem infinitePi_real_simQueue_eq_treeEvalProb (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h J : ℕ) (Φ : ℕ → ℕ → ℕ → Bool) (N g q_c q_n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | simQueue h J Φ N g q_c q_n ξ = true} =
      treeEvalProb ν h J Φ N g q_c q_n := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ k ↦ k) fun _ ↦ measurable_id
  induction N generalizing g q_c q_n with
  | zero =>
    rw [treeEvalProb_zero]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · by_cases hphi : Φ g q_c q_n = true
      · simp_rw [simQueue_zero, decide_eq_true ht, hphi]
        simp only [ht, ↓reduceIte, Bool.true_and, Set.ofPred_true, probReal_univ]
      · have hpf : Φ g q_c q_n = false := Bool.eq_false_iff.mpr hphi
        simp_rw [simQueue_zero, decide_eq_true ht, hpf]
        simp only [ht, ↓reduceIte, Bool.true_and, Bool.false_eq_true, Set.ofPred_false,
          measureReal_empty]
    · simp_rw [simQueue_zero, decide_eq_false ht]
      simp only [ht, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Set.ofPred_false,
        measureReal_empty]
  | succ N ih =>
    rw [treeEvalProb_succ]
    by_cases ht : q_c + q_n = 0 ∨ (q_c = 0 ∧ g + 1 = h)
    · by_cases hphi : Φ g q_c q_n = true
      · simp_rw [simQueue_succ, ite_eq_left_iff.mpr fun hm ↦ absurd ht hm, hphi]
        simp only [↓reduceIte, Set.ofPred_true, probReal_univ]
      · have hpf : Φ g q_c q_n = false := Bool.eq_false_iff.mpr hphi
        simp_rw [simQueue_succ, ite_eq_left_iff.mpr fun hm ↦ absurd ht hm, hpf]
        simp only [↓reduceIte, Bool.false_eq_true, Set.ofPred_false, measureReal_empty]
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht]
      simp_rw [simQueue_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm ht]
      let g' := if q_c = 0 then g + 1 else g
      let q_c' := if q_c = 0 then q_n else q_c
      let q_n' := if q_c = 0 then 0 else q_n
      have hev : {ξ : ℕ → ℕ | (decide (ξ 0 < J) &&
            simQueue h J Φ N g' (q_c' - 1) (q_n' + ξ 0) (fun k ↦ ξ (k + 1))) = true} =
          ⋃ c ∈ Finset.range J, (fun ξ : ℕ → ℕ ↦ ξ 0) ⁻¹' {c} ∩
            (fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) ⁻¹'
              {η | simQueue h J Φ N g' (q_c' - 1) (q_n' + c) η = true} := by
        ext ξ; simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ξ 0, h1, rfl, h2⟩, fun ⟨c, hc, h0, h2⟩ ↦ ⟨h0 ▸ hc, h0 ▸ h2⟩⟩
      have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint fun c ↦
          (fun ξ : ℕ → ℕ ↦ ξ 0) ⁻¹' {c} ∩
            (fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) ⁻¹'
              {η | simQueue h J Φ N g' (q_c' - 1) (q_n' + c) η = true} :=
        fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ξ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
      have hmS : ∀ c : ℕ, MeasurableSet
          {η : ℕ → ℕ | simQueue h J Φ N g' (q_c' - 1) (q_n' + c) η = true} := fun c ↦
        (measurable_simQueue h J Φ N g' (q_c' - 1) (q_n' + c)) (measurableSet_singleton true)
      rw [hev, measureReal_biUnion_finset hdisj (fun c _ ↦
          ((measurable_pi_apply 0) (measurableSet_singleton c)).inter
            ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)) (hmS c)))
        (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hind_pair : (fun ξ : ℕ → ℕ ↦ ξ 0) ⟂ᵢ[P] (fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) := by
        have h0_eq : (fun ξ : ℕ → ℕ ↦ ξ 0) = (fun f : ({0} : Set ℕ) → ℕ ↦ f ⟨0, rfl⟩) ∘
            fun ξ (i : ({0} : Set ℕ)) ↦ ξ i.1 := rfl
        have hs_eq : (fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) =
            (fun (f : (Set.Ici 1 : Set ℕ) → ℕ) k ↦ f ⟨k + 1, Nat.le_add_left 1 k⟩) ∘
              fun ξ (i : (Set.Ici 1 : Set ℕ)) ↦ ξ i.1 := rfl
        rw [h0_eq, hs_eq]
        exact (hind.indepFun_set {0} (Set.Ici 1) (by simp) fun _ ↦ measurable_pi_apply _).comp
          (measurable_pi_apply _) (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
      have hm_eval : P ((fun ξ : ℕ → ℕ ↦ ξ 0) ⁻¹' {c}) = ν {c} := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton c),
          Measure.infinitePi_map_eval]
      have hm_shift : P ((fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) ⁻¹'
          {η | simQueue h J Φ N g' (q_c' - 1) (q_n' + c) η = true}) =
          P {η | simQueue h J Φ N g' (q_c' - 1) (q_n' + c) η = true} := by
        rw [← Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
            (hmS c),
          show (fun (ξ : ℕ → ℕ) k ↦ ξ (k + 1)) = fun ξ k ↦ ξ (Nat.succ k) from rfl,
          Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]
      rw [Measure.real, hind_pair.measure_inter_preimage_eq_mul {c} _
          (measurableSet_singleton c) (hmS c),
        ENNReal.toReal_mul, hm_eval, hm_shift, ← Measure.real, ← Measure.real, ih]

private lemma simQueue_step_block {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) :
    ∀ (k N g q_n : ℕ) (ξ : ℕ → ℕ), (∀ i < k, ξ i < J) → k ≤ N →
      simQueue h J Φ N g k q_n ξ =
        simQueue h J Φ (N - k) g 0 (q_n + ∑ i ∈ Finset.range k, ξ i) (fun m ↦ ξ (k + m)) := by
  intro k; induction k with
  | zero => intro N g q_n ξ _ _; simp
  | succ k ih =>
    intro N g q_n ξ hξ hle
    have hN : N = (N - 1) + 1 := by omega
    have hnot : ¬ (k + 1 + q_n = 0 ∨ (k + 1 = 0 ∧ g + 1 = h)) := by omega
    conv_lhs => rw [hN, simQueue_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
    dsimp only
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hξ0 : decide (ξ 0 < J) = true := decide_eq_true (hξ 0 (Nat.zero_lt_succ k))
    rw [hξ0, Bool.true_and, ih (N - 1) g (q_n + ξ 0) (fun m ↦ ξ (m + 1))
      (fun i hi ↦ hξ (i + 1) (by omega)) (by omega)]
    congr 1
    · omega
    · rw [Finset.sum_range_succ']; ring
    · funext m; congr 1; omega

private lemma simQueue_lamperti_prefix {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) (ξ : ℕ → ℕ) (r : ℕ) :
    ∀ t : ℕ, 1 ≤ t → t ≤ h → (∀ s < t, 0 < lampertiProcess ξ r s) →
      ∀ N, lampertiClock ξ r t ≤ N → (∀ i < lampertiClock ξ r t, ξ i < J) →
      simQueue h J Φ N 0 r 0 ξ =
        simQueue h J Φ (N - lampertiClock ξ r t) (t - 1) 0 (lampertiProcess ξ r t)
          (fun m ↦ ξ (lampertiClock ξ r t + m)) := by
  intro t ht1; induction t with
  | zero => omega
  | succ t ih =>
    intro hth hpos N hN hξ
    rcases eq_or_lt_of_le ht1 with ht_eq | ht_gt
    · have ht0 : t = 0 := by omega
      subst ht0
      have hclk : lampertiClock ξ r 1 = r := by
        rw [lampertiClock_succ, ← lampertiProcess_apply, lampertiClock_zero,
          lampertiProcess_zero, zero_add]
      have hproc : lampertiProcess ξ r 1 = ∑ i ∈ Finset.range r, ξ i := by
        rw [lampertiProcess_succ, lampertiProcess_zero, lampertiClock_zero]
        simp only [zero_add]
      rw [hclk, hproc]
      simpa using simQueue_step_block Φ r N 0 0 ξ (by simpa [hclk] using hξ)
        (by simpa [hclk] using hN)
    · have hclk_s : lampertiClock ξ r (t + 1) = lampertiClock ξ r t + lampertiProcess ξ r t := by
        rw [lampertiClock_succ, lampertiProcess_apply]
      have hclk_le : lampertiClock ξ r t ≤ lampertiClock ξ r (t + 1) := by omega
      rw [ih (by omega) (by omega) (fun s hs ↦ hpos s (by omega)) N (hclk_le.trans hN)
        (fun i hi ↦ hξ i (hi.trans_le hclk_le))]
      have hpt := hpos t (Nat.lt_succ_self t)
      have hM_eq : N - lampertiClock ξ r t = (N - lampertiClock ξ r t - 1) + 1 := by omega
      have hnot : ¬ (0 + lampertiProcess ξ r t = 0 ∨ (0 = 0 ∧ t - 1 + 1 = h)) := by omega
      rw [hM_eq, simQueue_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot]
      simp only [↓reduceIte, zero_add, Nat.add_zero]
      have hξ0 : decide (ξ (lampertiClock ξ r t) < J) = true := decide_eq_true
        (hξ _ (by rw [hclk_s]; exact Nat.lt_add_of_pos_right hpt))
      rw [hξ0, Bool.true_and, show t - 1 + 1 = t by omega,
        simQueue_step_block Φ (lampertiProcess ξ r t - 1) (N - lampertiClock ξ r t - 1) t
          (ξ (lampertiClock ξ r t)) (fun m ↦ ξ (lampertiClock ξ r t + (m + 1)))
          (fun i hi ↦ hξ _ (by rw [hclk_s]; omega)) (by omega)]
      have hsum_eq : ξ (lampertiClock ξ r t) +
          ∑ i ∈ Finset.range (lampertiProcess ξ r t - 1),
            ξ (lampertiClock ξ r t + (i + 1)) = lampertiProcess ξ r (t + 1) := by
        conv_rhs =>
          rw [lampertiProcess_succ, show lampertiProcess ξ r t =
            (lampertiProcess ξ r t - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.add_zero]; ring
      rw [hsum_eq]
      congr 1
      · rw [hclk_s]; omega
      · funext m; rw [hclk_s]; congr 1; omega

private lemma simQueue_block_false_of_lt {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) :
    ∀ (k g a q_n : ℕ) (η : ℕ → ℕ), k < a → simQueue h J Φ k g a q_n η = false
  | 0, g, a, q_n, _, hk => by
    rw [simQueue_zero, decide_eq_false (by omega), Bool.false_and]
  | k + 1, g, a, q_n, η, hk => by
    rw [simQueue_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm (by omega)]
    dsimp only
    simp only [show a ≠ 0 by omega, ↓reduceIte]
    by_cases hJ : η 0 < J
    · rw [decide_eq_true hJ, Bool.true_and]
      exact @simQueue_block_false_of_lt h J Φ k g (a - 1) (q_n + η 0) (fun m ↦ η (m + 1))
        (by omega)
    · rw [decide_eq_false hJ, Bool.false_and]

private lemma simQueue_block_step {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) :
    ∀ (a k g q_n : ℕ) (η : ℕ → ℕ), a ≤ k → simQueue h J Φ k g a q_n η = true →
      (∀ i < a, η i < J) ∧
        simQueue h J Φ (k - a) g 0 (q_n + ∑ i ∈ Finset.range a, η i) (fun m ↦ η (a + m)) = true
  | 0, k, g, q_n, _, _, ht => ⟨fun _ hi ↦ by omega, by simpa using ht⟩
  | a + 1, k, g, q_n, η, ha, ht => by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, simQueue_succ, ite_eq_right_iff.mpr fun _ ↦ by omega] at ht
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨h0, ha'⟩ :=
      @simQueue_block_step h J Φ a (k - 1) g (q_n + η 0) (fun m ↦ η (m + 1)) (by omega) ht.2
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero => exact ht.1
      | succ i => exact h0 i (by omega)
    · have heq : simQueue h J Φ (k - (a + 1)) g 0 (q_n + ∑ i ∈ Finset.range (a + 1), η i)
          (fun m ↦ η (a + 1 + m)) =
          simQueue h J Φ (k - 1 - a) g 0 (q_n + η 0 + ∑ i ∈ Finset.range a, η (i + 1))
            (fun m ↦ η (a + m + 1)) := by
        congr 1
        · omega
        · rw [Finset.sum_range_succ']; ring
        · funext m; congr 1; omega
      exact heq ▸ ha'

private lemma simQueue_zero_zero {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) (M g : ℕ) (η : ℕ → ℕ) :
    simQueue h J Φ M g 0 0 η = Φ g 0 0 := by
  cases M with
  | zero => rw [simQueue_zero, decide_eq_true (Or.inl rfl), Bool.true_and]
  | succ _ => rw [simQueue_succ, ite_eq_left_iff.mpr fun hm ↦ absurd (Or.inl rfl) hm]

private lemma simQueue_true_last {h J : ℕ} (M q : ℕ) (η : ℕ → ℕ) (h1 : 1 ≤ h) :
    simQueue h J (fun _ _ _ ↦ true) M (h - 1) 0 q η = true := by
  have hterm : 0 + q = 0 ∨ (0 = 0 ∧ (h - 1) + 1 = h) := .inr ⟨rfl, by omega⟩
  cases M with
  | zero => rw [simQueue_zero, decide_eq_true hterm]; rfl
  | succ _ => rw [simQueue_succ, ite_eq_left_iff.mpr fun hm ↦ absurd hterm hm]

private lemma simQueue_lamperti_reached {h J : ℕ} (Φ : ℕ → ℕ → ℕ → Bool) (ξ : ℕ → ℕ)
    (r : ℕ) (h1 : 1 ≤ h) (hr : 1 ≤ r) (N : ℕ) (ht : simQueue h J Φ N 0 r 0 ξ = true) :
    (∃ t₀, 1 ≤ t₀ ∧ t₀ ≤ h ∧ (∀ s < t₀, 0 < lampertiProcess ξ r s) ∧
      lampertiProcess ξ r t₀ = 0 ∧ lampertiClock ξ r t₀ ≤ N ∧
      (∀ i < lampertiClock ξ r t₀, ξ i < J) ∧ Φ (t₀ - 1) 0 0 = true) ∨
    ((∀ s ≤ h, 0 < lampertiProcess ξ r s) ∧ lampertiClock ξ r h ≤ N ∧
      (∀ i < lampertiClock ξ r h, ξ i < J) ∧ Φ (h - 1) 0 (lampertiProcess ξ r h) = true) := by
  have hstep : ∀ t : ℕ, 1 ≤ t → t ≤ h →
      (∃ t₀, 1 ≤ t₀ ∧ t₀ ≤ t ∧ (∀ s < t₀, 0 < lampertiProcess ξ r s) ∧
        lampertiProcess ξ r t₀ = 0 ∧ lampertiClock ξ r t₀ ≤ N ∧
        (∀ i < lampertiClock ξ r t₀, ξ i < J) ∧ Φ (t₀ - 1) 0 0 = true) ∨
      ((∀ s ≤ t, 0 < lampertiProcess ξ r s) ∧ lampertiClock ξ r t ≤ N ∧
        (∀ i < lampertiClock ξ r t, ξ i < J) ∧
        simQueue h J Φ (N - lampertiClock ξ r t) (t - 1) 0 (lampertiProcess ξ r t)
          (fun m ↦ ξ (lampertiClock ξ r t + m)) = true) := by
    intro t ht1; induction t with
    | zero => omega
    | succ t ih =>
      intro hth
      rcases eq_or_lt_of_le ht1 with ht_eq | ht_gt
      · have ht0 : t = 0 := by omega
        subst ht0
        have hrN : r ≤ N := by
          by_contra! hlt
          have hf := @simQueue_block_false_of_lt h J Φ N 0 r 0 ξ hlt
          rw [ht] at hf; simp at hf
        obtain ⟨hξ, hs⟩ := simQueue_block_step Φ r N 0 0 ξ hrN ht
        have hclk1 : lampertiClock ξ r 1 = r := by
          rw [lampertiClock_succ, ← lampertiProcess_apply, lampertiClock_zero,
            lampertiProcess_zero, zero_add]
        have hproc1 : lampertiProcess ξ r 1 = ∑ i ∈ Finset.range r, ξ i := by
          rw [lampertiProcess_succ, lampertiProcess_zero, lampertiClock_zero]
          simp only [zero_add]
        rw [zero_add, ← hproc1] at hs
        have hrN' : lampertiClock ξ r 1 ≤ N := by rw [hclk1]; exact hrN
        have hξ' : ∀ i < lampertiClock ξ r 1, ξ i < J := by simpa [hclk1] using hξ
        have hs' : simQueue h J Φ (N - lampertiClock ξ r 1) 0 0 (lampertiProcess ξ r 1)
            (fun m ↦ ξ (lampertiClock ξ r 1 + m)) = true := by
          simpa [hclk1] using hs
        by_cases hp1 : lampertiProcess ξ r 1 = 0
        · refine .inl ⟨1, le_rfl, le_rfl, fun s hs0 ↦ ?_, hp1, hrN', hξ', ?_⟩
          · have hs0' : s = 0 := by omega
            subst hs0'; rw [lampertiProcess_zero]; omega
          · rw [hp1, simQueue_zero_zero] at hs'; exact hs'
        · refine .inr ⟨fun s hs1 ↦ ?_, hrN', hξ', hs'⟩
          rcases eq_or_lt_of_le hs1 with rfl | hlt1
          · exact Nat.pos_of_ne_zero hp1
          · have hs0 : s = 0 := by omega
            subst hs0; rw [lampertiProcess_zero]; omega
      · rcases ih (by omega) (by omega) with ⟨t₀, ht₀1, ht₀t, hps, hp0, hclk, hξ, hΦ⟩ |
          ⟨hpos_t, hclk_t, hξ_t, hs_t⟩
        · exact .inl ⟨t₀, ht₀1, ht₀t.trans (Nat.le_succ t), hps, hp0, hclk, hξ, hΦ⟩
        · have hp_t : 0 < lampertiProcess ξ r t := hpos_t t le_rfl
          have hM_pos : 0 < N - lampertiClock ξ r t := by
            by_contra! h0
            have hz : N - lampertiClock ξ r t = 0 := by omega
            rw [hz, simQueue_zero, decide_eq_false (by omega), Bool.false_and] at hs_t
            simp at hs_t
          have hM_eq : N - lampertiClock ξ r t = (N - lampertiClock ξ r t - 1) + 1 := by omega
          have hnot : ¬ (0 + lampertiProcess ξ r t = 0 ∨ (0 = 0 ∧ t - 1 + 1 = h)) := by omega
          rw [hM_eq, simQueue_succ, ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot] at hs_t
          simp only [↓reduceIte, zero_add, Nat.add_zero, show t - 1 + 1 = t by omega,
            Bool.and_eq_true, decide_eq_true_eq] at hs_t
          have hclk_s : lampertiClock ξ r (t + 1) =
              lampertiClock ξ r t + lampertiProcess ξ r t := by
            rw [lampertiClock_succ, lampertiProcess_apply]
          have hrem_ge : lampertiProcess ξ r t - 1 ≤ N - lampertiClock ξ r t - 1 := by
            by_contra! hlt
            have hf := @simQueue_block_false_of_lt h J Φ (N - lampertiClock ξ r t - 1) t
              (lampertiProcess ξ r t - 1) (ξ (lampertiClock ξ r t))
              (fun m ↦ ξ (lampertiClock ξ r t + (m + 1))) hlt
            rw [hs_t.2] at hf; simp at hf
          obtain ⟨hξ_b, hs_b⟩ := simQueue_block_step Φ (lampertiProcess ξ r t - 1)
            (N - lampertiClock ξ r t - 1) t (ξ (lampertiClock ξ r t))
            (fun m ↦ ξ (lampertiClock ξ r t + (m + 1))) hrem_ge hs_t.2
          have hclk_le : lampertiClock ξ r (t + 1) ≤ N := by omega
          have hξ_next : ∀ i < lampertiClock ξ r (t + 1), ξ i < J := fun i hi ↦ by
            rw [hclk_s] at hi
            by_cases hi1 : i < lampertiClock ξ r t
            · exact hξ_t i hi1
            · by_cases hi2 : i = lampertiClock ξ r t
              · exact hi2 ▸ hs_t.1
              · have hsub := hξ_b (i - lampertiClock ξ r t - 1) (by omega)
                rwa [show lampertiClock ξ r t + (i - lampertiClock ξ r t - 1 + 1) = i by omega]
                  at hsub
          have hsum_eq : ξ (lampertiClock ξ r t) +
              ∑ i ∈ Finset.range (lampertiProcess ξ r t - 1),
                ξ (lampertiClock ξ r t + (i + 1)) = lampertiProcess ξ r (t + 1) := by
            conv_rhs =>
              rw [lampertiProcess_succ, show lampertiProcess ξ r t =
                (lampertiProcess ξ r t - 1) + 1 by omega, Finset.sum_range_succ']
            simp only [Nat.add_zero]; ring
          have hs_next : simQueue h J Φ (N - lampertiClock ξ r (t + 1)) t 0
              (lampertiProcess ξ r (t + 1))
              (fun m ↦ ξ (lampertiClock ξ r (t + 1) + m)) = true := by
            rw [← hsum_eq]
            have heq : simQueue h J Φ (N - lampertiClock ξ r (t + 1)) t 0
                (ξ (lampertiClock ξ r t) +
                  ∑ i ∈ Finset.range (lampertiProcess ξ r t - 1),
                    ξ (lampertiClock ξ r t + (i + 1)))
                (fun m ↦ ξ (lampertiClock ξ r (t + 1) + m)) =
                simQueue h J Φ (N - lampertiClock ξ r t - 1 - (lampertiProcess ξ r t - 1)) t 0
                  (ξ (lampertiClock ξ r t) +
                    ∑ i ∈ Finset.range (lampertiProcess ξ r t - 1),
                      ξ (lampertiClock ξ r t + (i + 1)))
                  (fun m ↦ ξ (lampertiClock ξ r t + (lampertiProcess ξ r t - 1 + m + 1))) := by
              congr 1
              · rw [hclk_s]; omega
              · funext m; rw [hclk_s]; congr 1; omega
            rw [heq]; exact hs_b
          by_cases hp_next : lampertiProcess ξ r (t + 1) = 0
          · refine .inl ⟨t + 1, by omega, le_rfl, fun s hs ↦ hpos_t s (by omega), hp_next,
              hclk_le, hξ_next, ?_⟩
            rw [hp_next, simQueue_zero_zero] at hs_next
            rwa [Nat.add_sub_cancel]
          · refine .inr ⟨fun s hs ↦ ?_, hclk_le, hξ_next, hs_next⟩
            rcases eq_or_lt_of_le hs with rfl | hlt
            · exact Nat.pos_of_ne_zero hp_next
            · exact hpos_t s (by omega)
  rcases hstep h h1 le_rfl with hL | ⟨hpos, hclk, hξ, hs⟩
  · exact .inl hL
  · refine .inr ⟨hpos, hclk, hξ, ?_⟩
    have hterm : 0 + lampertiProcess ξ r h = 0 ∨ (0 = 0 ∧ h - 1 + 1 = h) := .inr ⟨rfl, by omega⟩
    cases hM : N - lampertiClock ξ r h with
    | zero => rw [hM, simQueue_zero, decide_eq_true hterm, Bool.true_and] at hs; exact hs
    | succ M' =>
      rw [hM, simQueue_succ, ite_eq_left_iff.mpr fun hm ↦ absurd hterm hm] at hs; exact hs

private lemma lampertiProcess_eq_zero_of_le (ξ : ℕ → ℕ) (r : ℕ) :
    ∀ {s t : ℕ}, lampertiProcess ξ r s = 0 → s ≤ t → lampertiProcess ξ r t = 0 := by
  intro s t hs hle; induction hle with
  | refl => exact hs
  | @step k _ ih => rw [Nat.succ_eq_add_one, lampertiProcess_succ, ih, Finset.range_zero,
      Finset.sum_empty]

private lemma lampertiProcess_zero_eq_zero (ξ : ℕ → ℕ) (t : ℕ) : lampertiProcess ξ 0 t = 0 :=
  lampertiProcess_eq_zero_of_le ξ 0 (lampertiProcess_zero ξ 0) (Nat.zero_le t)

private lemma exists_first_lampertiProcess_zero {ξ : ℕ → ℕ} {r h : ℕ} (hr : 1 ≤ r)
    (hz : lampertiProcess ξ r h = 0) :
    ∃ t₀, 1 ≤ t₀ ∧ t₀ ≤ h ∧ (∀ s < t₀, 0 < lampertiProcess ξ r s) ∧ lampertiProcess ξ r t₀ = 0 := by
  have haux : ∀ k ≤ h, (∃ t₀, 1 ≤ t₀ ∧ t₀ ≤ k ∧ (∀ s < t₀, 0 < lampertiProcess ξ r s) ∧
      lampertiProcess ξ r t₀ = 0) ∨ (∀ s ≤ k, 0 < lampertiProcess ξ r s) := by
    intro k; induction k with
    | zero =>
      intro _; refine .inr fun s hs ↦ ?_
      have hs0 : s = 0 := by omega
      subst hs0; rw [lampertiProcess_zero]; omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨t₀, ht₀1, ht₀k, hpos, hp0⟩ | hpos
      · exact .inl ⟨t₀, ht₀1, ht₀k.trans (Nat.le_succ k), hpos, hp0⟩
      · by_cases hpk : lampertiProcess ξ r (k + 1) = 0
        · exact .inl ⟨k + 1, by omega, le_rfl, fun s hs ↦ hpos s (by omega), hpk⟩
        · exact .inr fun s hs ↦ by
            rcases eq_or_lt_of_le hs with rfl | hlt
            · exact Nat.pos_of_ne_zero hpk
            · exact hpos s (by omega)
  rcases haux h le_rfl with hL | hR
  · exact hL
  · exact absurd hz (hR h le_rfl).ne'

private lemma infinitePi_real_bad_prefix_le (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (r h M₀ J : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
        ({ξ | M₀ ≤ lampertiClock ξ r h} ∪ ⋃ i ∈ Finset.range M₀, {ξ | J ≤ ξ i}) ≤
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | M₀ ≤ lampertiClock ξ r h} +
        (M₀ : ℝ) * ν.real (Set.Ici J) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  refine (measureReal_biUnion_finset_le (Finset.range M₀) fun i ↦ {ξ : ℕ → ℕ | J ≤ ξ i}).trans ?_
  refine le_of_eq ?_
  calc ∑ i ∈ Finset.range M₀, P.real {ξ : ℕ → ℕ | J ≤ ξ i}
      = ∑ _i ∈ Finset.range M₀, ν.real (Set.Ici J) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Measure.real, Measure.real,
          ← Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i,
          Measure.map_apply (measurable_pi_apply i) measurableSet_Ici]
        rfl
    _ = (M₀ : ℝ) * ν.real (Set.Ici J) := by simp

/-- Extinction event under `treeEvalProb` is bounded above by the exact `h`-gen extinction prob. -/
theorem treeEvalProb_ext_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (h J M₀ r : ℕ)
    (h1 : 1 ≤ h) :
    treeEvalProb ν h J (fun _ q_c q_n ↦ decide (q_c + q_n = 0)) M₀ 0 r 0 ≤
      ((TauCeti.Probability.pgf id ν)^[h] 0) ^ r := by
  rw [← infinitePi_real_simQueue_eq_treeEvalProb, ← infinitePi_real_lampertiProcess_eq_zero]
  refine measureReal_mono (fun ξ hξ ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hξ ⊢
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact lampertiProcess_zero_eq_zero ξ h
  · rcases simQueue_lamperti_reached _ ξ r h1 hr M₀ hξ with
        ⟨t₀, _, ht₀h, _, ht₀0, _⟩ | ⟨_, _, _, hΦ⟩
    · exact lampertiProcess_eq_zero_of_le ξ r ht₀0 ht₀h
    · simpa using hΦ

/-- Lower tail bound for `treeEvalProb` of extinction vs `((pgf id ν)^[h] 0)^r`. -/
theorem sub_treeEvalProb_ext_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (h J M₀ r : ℕ)
    (_h1 : 1 ≤ h) :
    ((TauCeti.Probability.pgf id ν)^[h] 0) ^ r -
        treeEvalProb ν h J (fun _ q_c q_n ↦ decide (q_c + q_n = 0)) M₀ 0 r 0 ≤
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | M₀ ≤ lampertiClock ξ r h} +
        (M₀ : ℝ) * ν.real (Set.Ici J) := by
  rw [← infinitePi_real_simQueue_eq_treeEvalProb, ← infinitePi_real_lampertiProcess_eq_zero]
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let A : Set (ℕ → ℕ) := {ξ | lampertiProcess ξ r h = 0}
  let B : Set (ℕ → ℕ) :=
    {ξ | simQueue h J (fun _ q_c q_n ↦ decide (q_c + q_n = 0)) M₀ 0 r 0 ξ = true}
  have hsub : A \ B ⊆ {ξ | M₀ ≤ lampertiClock ξ r h} ∪ ⋃ i ∈ Finset.range M₀, {ξ | J ≤ ξ i} := by
    intro ξ ⟨hA, hB⟩
    by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_or,
      not_exists, not_le] at hgood
    apply hB
    rw [Set.mem_ofPred_eq]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [simQueue_zero_zero]; rfl
    · obtain ⟨t₀, ht₀1, ht₀h, hpos, hp0⟩ := exists_first_lampertiProcess_zero hr hA
      have hclk_le : lampertiClock ξ r t₀ ≤ M₀ :=
        (lampertiClock_mono ξ r ht₀h).trans hgood.1.le
      have hξ_J : ∀ i < lampertiClock ξ r t₀, ξ i < J := fun i hi ↦
        hgood.2 i (hi.trans_le hclk_le)
      rw [simQueue_lamperti_prefix _ ξ r t₀ ht₀1 ht₀h hpos M₀ hclk_le hξ_J, hp0, simQueue_zero_zero]
      rfl
  have hPA : P.real A ≤ P.real B + P.real (A \ B) :=
    (measureReal_mono (fun ξ hξ ↦ by
      by_cases hb : ξ ∈ B <;> [exact .inl hb; exact .inr ⟨hξ, hb⟩]) (measure_ne_top P _)).trans
      (measureReal_union_le _ _)
  linarith [(measureReal_mono hsub (measure_ne_top P _)).trans
    (infinitePi_real_bad_prefix_le ν r h M₀ J)]

/-- Intermediate queue event under `treeEvalProb` is bounded by
`r * (gwDescendantMeasure ν h)[1, S)`. -/
theorem treeEvalProb_mid_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (h J M₀ S r : ℕ)
    (h1 : 1 ≤ h) :
    treeEvalProb ν h J (fun _ q_c q_n ↦ decide (1 ≤ q_c + q_n ∧ q_c + q_n < S)) M₀ 0 r 0 ≤
      (r : ℝ) * (gwDescendantMeasure ν h).real (Set.Ico 1 S) := by
  rw [← infinitePi_real_simQueue_eq_treeEvalProb]
  refine le_trans ?_ (gwTransitionMeasure_real_Ico_one_le ν r h S)
  rw [Measure.real, Measure.real, ← infinitePi_map_lampertiProcess ν r h,
    Measure.map_apply (measurable_lampertiProcess r h) measurableSet_Ico]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ξ hξ ↦ ?_)
  rw [Set.mem_ofPred_eq] at hξ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso; rw [simQueue_zero_zero] at hξ; simp at hξ
  · rcases simQueue_lamperti_reached _ ξ r h1 hr M₀ hξ with
        ⟨_, _, _, _, _, _, _, hΦ⟩ | ⟨_, _, _, hΦ⟩
    · simp at hΦ
    · simp only [zero_add, decide_eq_true_eq] at hΦ; exact hΦ

/-- Failure probability of `simQueue`/`treeEvalProb` under `Φ = const true`. -/
theorem one_sub_treeEvalProb_true_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (h J M₀ r : ℕ)
    (h1 : 1 ≤ h) :
    1 - treeEvalProb ν h J (fun _ _ _ ↦ true) M₀ 0 r 0 ≤
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {ξ | M₀ ≤ lampertiClock ξ r h} +
        (M₀ : ℝ) * ν.real (Set.Ici J) := by
  rw [← infinitePi_real_simQueue_eq_treeEvalProb]
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let B : Set (ℕ → ℕ) := {ξ | simQueue h J (fun _ _ _ ↦ true) M₀ 0 r 0 ξ = true}
  have hmB : MeasurableSet B := (measurable_simQueue h J _ M₀ 0 r 0) (measurableSet_singleton true)
  rw [← probReal_compl_eq_one_sub hmB]
  have hsub : Bᶜ ⊆ {ξ | M₀ ≤ lampertiClock ξ r h} ∪ ⋃ i ∈ Finset.range M₀, {ξ | J ≤ ξ i} := by
    intro ξ hBc
    by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_or,
      not_exists, not_le] at hgood
    apply hBc
    rw [Set.mem_ofPred_eq]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [simQueue_zero_zero]
    · have hclk_h : lampertiClock ξ r h ≤ M₀ := hgood.1.le
      have hξ_J : ∀ i < lampertiClock ξ r h, ξ i < J := fun i hi ↦ hgood.2 i (hi.trans_le hclk_h)
      by_cases hpos : ∀ s < h, 0 < lampertiProcess ξ r s
      · rw [simQueue_lamperti_prefix _ ξ r h h1 le_rfl hpos M₀ hclk_h hξ_J]
        exact simQueue_true_last _ _ _ h1
      · push Not at hpos
        obtain ⟨s₁, hs₁, hps₁⟩ := hpos
        have hs₁0 : lampertiProcess ξ r s₁ = 0 := Nat.eq_zero_of_le_zero hps₁
        obtain ⟨t₀, ht₀1, ht₀s, hpos0, hp0⟩ := exists_first_lampertiProcess_zero hr hs₁0
        have ht₀h : t₀ ≤ h := ht₀s.trans hs₁.le
        have hclk_t : lampertiClock ξ r t₀ ≤ M₀ := (lampertiClock_mono ξ r ht₀h).trans hclk_h
        have hξ_t : ∀ i < lampertiClock ξ r t₀, ξ i < J := fun i hi ↦
          hgood.2 i (hi.trans_le hclk_t)
        rw [simQueue_lamperti_prefix _ ξ r t₀ ht₀1 ht₀h hpos0 M₀ hclk_t hξ_t, hp0,
          simQueue_zero_zero]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (infinitePi_real_bad_prefix_le ν r h M₀ J)

/-- Monotonicity of `IsMacroBalancedMatching` in the slack parameter `θ`. -/
theorem isMacroBalancedMatching_mono_theta {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {θ₁ θ₂ : ℝ} (hle : θ₁ ≤ θ₂)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hbal : IsMacroBalancedMatching deg θ₁ σ) :
    IsMacroBalancedMatching deg θ₂ σ := by
  rw [isMacroBalancedMatching_iff] at hbal ⊢
  refine ⟨hbal.1, fun i j hij ↦ le_trans ?_ (hbal.2 i j hij)⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (mul_nonneg (by norm_num) (halfTotalDeg_nonneg deg i))

end TreeQueueAndCoupling

end Papers.arxiv_2108_04112
