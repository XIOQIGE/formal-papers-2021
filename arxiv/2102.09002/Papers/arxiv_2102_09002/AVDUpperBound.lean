module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.Defs
public import Papers.arxiv_2102_09002.ComfortZones
import Papers.arxiv_2102_09002.TailInequalities
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 4 Main Result: `O(ln² n)` Upper Bound for AVD on A Priori Popularity Instances

This module completes Section 4 of Caragiannis, Christodoulou, and Protopapas
(`arXiv:2102.09002`, `main.tex:627-812`):

- **Decomposition of event `A` (`avd_eventA_expected_loss_le_sum`)**: Establishes equation
  `(\ref{eq:THE-sum})` (`main.tex:660-663`) using Lemma 9 (`exists_runnerUp_of_eventA`) and
  mutual independence of candidate in-degrees under `aprioriPopularityMeasure`.
- **Comfort-zone truncation & Lemma 12 application (`avd_expectedAdditiveApprox_le_large_xi`)**:
  Bounds `E[Δ - d_w]` by `O(ln² n)` when `n ≥ 10^6` and `ξ_t ≥ 8200 ln n`.
- **Extreme-popularity regimes (`avd_expectedAdditiveApprox_le_small_xi`)**: Handles
  `μ_t > n - 8200 ln n` and `μ_t < 8200 ln n` via stochastic domination and Chernoff bounds.
- **Theorem 7 (`\label{thm:plurality-with-default}`, `avd_apriori_upper_bound`)**: For all
  `n ≥ 2` and all a priori popularity priors, AVD with a maximum expected in-degree default node
  achieves expected additive approximation `O(ln² n)` (explicitly `≤ 3 * 10^8 * (ln n)²`).
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

public section

/-! ### Independence factorization and event-`A` decomposition (`eq:THE-sum`) -/

/-- Under `aprioriPopularityMeasure p`, the probability that every agent `v` satisfies
`inDegree G v ∈ s v` factors as `∏ v, Bin(|V| - 1, p v).real (s v)`. -/
private theorem apriori_inDegree_iInter_real {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (s : V → Set ℕ) :
    (aprioriPopularityMeasure p).real (⋂ v ∈ (Finset.univ : Finset V),
        (fun G : NominationProfile V ↦ inDegree G v) ⁻¹' s v) =
      ∏ v : V, Bin(Fintype.card V - 1, p v).real (s v) := by
  have hind := iIndepFun_inDegree_apriori p
  have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ (sets := s)
    (fun _ _ ↦ MeasurableSet.of_discrete)
  rw [measureReal_def, hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hlaw := hasLaw_inDegree_apriori p v
  rw [← hlaw.map_eq, measureReal_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

/-- Product factorization of the joint event `{d_t = g, d_i = h, h - 2 ≤ d_j ≤ h, ∀ k, d_k ≤ h}`
for distinct `t, i, j` under `aprioriPopularityMeasure p`. -/
private theorem apriori_event_term_prob {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) {t i j : V} (hit : i ≠ t) (hjt : j ≠ t) (hji : j ≠ i) (h g : ℕ) :
    (aprioriPopularityMeasure p).real
        {G : NominationProfile V | inDegree G t = g ∧ inDegree G i = h ∧
          h - 2 ≤ inDegree G j ∧ inDegree G j ≤ h ∧
          ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h} =
      Bin(Fintype.card V - 1, p t).real {g} *
        Bin(Fintype.card V - 1, p i).real {h} *
        Bin(Fintype.card V - 1, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
        ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
          Bin(Fintype.card V - 1, p k).real {m | m ≤ h} := by
  let s : V → Set ℕ := fun v ↦
    if v = t then {g}
    else if v = i then {h}
    else if v = j then {m | h - 2 ≤ m ∧ m ≤ h}
    else {m | m ≤ h}
  have hset :
      {G : NominationProfile V | inDegree G t = g ∧ inDegree G i = h ∧
        h - 2 ≤ inDegree G j ∧ inDegree G j ≤ h ∧
        ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h} =
      ⋂ v ∈ (Finset.univ : Finset V), (fun G : NominationProfile V ↦ inDegree G v) ⁻¹' s v := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, Set.mem_preimage,
      forall_true_left]
    constructor
    · rintro ⟨hgt, hhi, hj1, hj2, hk⟩ v
      simp only [s]
      split_ifs with hvt hvi hvj
      · subst hvt; exact hgt
      · subst hvi; exact hhi
      · subst hvj; exact ⟨hj1, hj2⟩
      · exact hk v (by simp [hvt, hvi, hvj])
    · intro hall
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [s] using hall t
      · simpa [s, hit] using hall i
      · exact (by simpa [s, hjt, hji] using hall j : h - 2 ≤ inDegree G j ∧ inDegree G j ≤ h).1
      · exact (by simpa [s, hjt, hji] using hall j : h - 2 ≤ inDegree G j ∧ inDegree G j ≤ h).2
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simpa [s, hk.1, hk.2.1, hk.2.2] using hall k
  rw [hset, apriori_inDegree_iInter_real p s]
  set f : V → ℝ := fun v ↦ Bin(Fintype.card V - 1, p v).real (s v)
  have ht_mem : t ∈ (Finset.univ : Finset V) := Finset.mem_univ t
  have hi_mem : i ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hit, Finset.mem_univ i⟩
  have hj_mem : j ∈ (Finset.univ.erase t).erase i :=
    Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ j⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ f ht_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase t) f hi_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase t).erase i) f hj_mem]
  have hft : f t = Bin(Fintype.card V - 1, p t).real {g} := by simp [f, s]
  have hfi : f i = Bin(Fintype.card V - 1, p i).real {h} := by simp [f, s, hit]
  have hfj : f j = Bin(Fintype.card V - 1, p j).real {m | h - 2 ≤ m ∧ m ≤ h} := by
    simp [f, s, hjt, hji]
  have hfrest :
      (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, f k) =
        ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
          Bin(Fintype.card V - 1, p k).real {m | m ≤ h} := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [f, s, hk.1, hk.2.1, hk.2.2]
  rw [hft, hfi, hfj, hfrest]
  ring

/-- Product factorization of the "exactly two non-default nodes exceed `h`" event. -/
private theorem apriori_event_two_gt_prob {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) {t i j : V} (hit : i ≠ t) (hjt : j ≠ t) (hji : j ≠ i) (h : ℕ) :
    (aprioriPopularityMeasure p).real
        {G : NominationProfile V | h < inDegree G i ∧ h < inDegree G j ∧
          ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h} =
      Bin(Fintype.card V - 1, p i).real {m | h < m} *
        Bin(Fintype.card V - 1, p j).real {m | h < m} *
        ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
          Bin(Fintype.card V - 1, p k).real {m | m ≤ h} := by
  let s : V → Set ℕ := fun v ↦
    if v = t then Set.univ
    else if v = i then {m | h < m}
    else if v = j then {m | h < m}
    else {m | m ≤ h}
  have hset :
      {G : NominationProfile V | h < inDegree G i ∧ h < inDegree G j ∧
        ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h} =
      ⋂ v ∈ (Finset.univ : Finset V), (fun G : NominationProfile V ↦ inDegree G v) ⁻¹' s v := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, Set.mem_preimage,
      forall_true_left]
    constructor
    · rintro ⟨hi, hj, hk⟩ v
      simp only [s]
      split_ifs with hvt hvi hvj
      · trivial
      · subst hvi; exact hi
      · subst hvj; exact hj
      · exact hk v (by simp [hvt, hvi, hvj])
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · simpa [s, hit] using hall i
      · simpa [s, hjt, hji] using hall j
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        simpa [s, hk.1, hk.2.1, hk.2.2] using hall k
  rw [hset, apriori_inDegree_iInter_real p s]
  set f : V → ℝ := fun v ↦ Bin(Fintype.card V - 1, p v).real (s v)
  have ht_mem : t ∈ (Finset.univ : Finset V) := Finset.mem_univ t
  have hi_mem : i ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hit, Finset.mem_univ i⟩
  have hj_mem : j ∈ (Finset.univ.erase t).erase i :=
    Finset.mem_erase.mpr ⟨hji, Finset.mem_erase.mpr ⟨hjt, Finset.mem_univ j⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ f ht_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase t) f hi_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase t).erase i) f hj_mem]
  have hft : f t = 1 := by simp [f, s]
  have hfi : f i = Bin(Fintype.card V - 1, p i).real {m | h < m} := by simp [f, s, hit]
  have hfj : f j = Bin(Fintype.card V - 1, p j).real {m | h < m} := by simp [f, s, hjt, hji]
  have hfrest :
      (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, f k) =
        ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
          Bin(Fintype.card V - 1, p k).real {m | m ≤ h} := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [f, s, hk.1, hk.2.1, hk.2.2]
  rw [hft, hfi, hfj, hfrest, one_mul]
  ring

/-- The double sum over ordered pairs `(i, j)` of distinct non-default nodes of the probability
that `i` and `j` are the exact two non-default nodes with degree `> h` is at most `2`
(`main.tex:807-810`). -/
private theorem sum_prob_exactly_two_gt_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (t : V) (h : ℕ) :
    (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
        Bin(Fintype.card V - 1, p i).real {m | h < m} *
          Bin(Fintype.card V - 1, p j).real {m | h < m} *
          ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
            Bin(Fintype.card V - 1, p k).real {m | m ≤ h}) ≤ 2 := by
  set μA : Measure (NominationProfile V) := aprioriPopularityMeasure p
  let F : V → V → Set (NominationProfile V) := fun i j ↦
    {G | h < inDegree G i ∧ h < inDegree G j ∧
      ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h}
  have hsum_eq :
      (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          Bin(Fintype.card V - 1, p i).real {m | h < m} *
            Bin(Fintype.card V - 1, p j).real {m | h < m} *
            ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
              Bin(Fintype.card V - 1, p k).real {m | m ≤ h}) =
        ∫ G, (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          (F i j).indicator (1 : NominationProfile V → ℝ) G) ∂μA := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_indicator_one MeasurableSet.of_discrete]
    have hit : i ≠ t := (Finset.mem_erase.mp hi).1
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact (apriori_event_two_gt_prob p hit hjt hji h).symm
  rw [hsum_eq]
  have hpt : ∀ G : NominationProfile V,
      (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
        (F i j).indicator (1 : NominationProfile V → ℝ) G) ≤ 2 := by
    intro G
    let H : Finset V := (Finset.univ.erase t).filter fun u ↦ h < inDegree G u
    have hmem_H : ∀ i ∈ Finset.univ.erase t, ∀ j ∈ (Finset.univ.erase t).erase i,
        G ∈ F i j → H = {i, j} := by
      intro i hi j hj hG
      ext u
      simp only [H, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hdu⟩
        by_contra hne
        push Not at hne
        have hu' : u ∈ ((Finset.univ.erase t).erase i).erase j := by
          simp [Finset.mem_erase, hu, hne.1, hne.2]
        have hle := hG.2.2 u hu'
        omega
      · rintro (rfl | rfl)
        · exact ⟨hi, hG.1⟩
        · exact ⟨(Finset.mem_erase.mp hj).2, hG.2.1⟩
    by_cases hcard : H.card = 2
    · obtain ⟨a, b, hab, hHab⟩ := Finset.card_eq_two.mp hcard
      have hsub : ∀ i ∈ Finset.univ.erase t, ∀ j ∈ (Finset.univ.erase t).erase i,
          (F i j).indicator (1 : NominationProfile V → ℝ) G ≤
            (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then (1 : ℝ) else 0) := by
        intro i hi j hj
        by_cases hG : G ∈ F i j
        · have heq : ({a, b} : Finset V) = {i, j} := hHab.symm.trans (hmem_H i hi j hj hG)
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have ha_mem : a ∈ ({i, j} : Finset V) := by rw [← heq]; simp
          have hb_mem : b ∈ ({i, j} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          rw [Set.indicator_of_mem hG, Pi.one_apply]
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd rfl hab
          · simp [hab]
          · simp [Ne.symm hab]
          · exact absurd rfl hab
        · rw [Set.indicator_of_notMem hG]
          positivity
      have h1 :
          (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            (F i j).indicator (1 : NominationProfile V → ℝ) G) ≤
          (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            (if i = a ∧ j = b then (1 : ℝ) else 0)) +
          (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            (if i = b ∧ j = a then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j hj ↦ hsub i hi j hj
      have hpair_le : ∀ x y : V,
          (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            (if i = x ∧ j = y then (1 : ℝ) else 0)) ≤ 1 := by
        intro x y
        have hinner : ∀ i : V,
            (∑ j ∈ (Finset.univ.erase t).erase i, (if i = x ∧ j = y then (1 : ℝ) else 0)) ≤
              if i = x then (1 : ℝ) else 0 := by
          intro i
          by_cases hix : i = x
          · subst hix
            simp only [true_and, ite_true]
            rw [Finset.sum_ite_eq' _ y (fun _ ↦ (1 : ℝ))]
            split_ifs <;> norm_num
          · simp [hix]
        calc (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
                (if i = x ∧ j = y then (1 : ℝ) else 0))
            ≤ ∑ i ∈ Finset.univ.erase t, (if i = x then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun i _ ↦ hinner i
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq' _ x (fun _ ↦ (1 : ℝ))]
              split_ifs <;> norm_num
      linarith [h1, hpair_le a b, hpair_le b a]
    · have hzero : ∀ i ∈ Finset.univ.erase t, ∀ j ∈ (Finset.univ.erase t).erase i,
          (F i j).indicator (1 : NominationProfile V → ℝ) G = 0 := by
        intro i hi j hj
        apply Set.indicator_of_notMem
        intro hG
        have hHeq := hmem_H i hi j hj hG
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have h2 : H.card = 2 := by rw [hHeq, Finset.card_pair (Ne.symm hji)]
        exact hcard h2
      have hsum0 : (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          (F i j).indicator (1 : NominationProfile V → ℝ) G) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hzero i hi j hj
      linarith
  calc (∫ G, (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          (F i j).indicator (1 : NominationProfile V → ℝ) G) ∂μA)
      ≤ ∫ _G, (2 : ℝ) ∂μA := integral_mono Integrable.of_finite (integrable_const 2) hpt
    _ = 2 := by simp

/-- Equation `(\ref{eq:THE-sum})` (`main.tex:660-663`): under `aprioriPopularityMeasure p`,
`E[(Δ - d_{avd(t)}) · 1_A]` is bounded by the four-fold binomial probability sum. -/
theorem avd_eventA_expected_loss_le_sum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : V → I) (t : V) :
    (∫ G, (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}.indicator (1 : NominationProfile V → ℝ) G ∂aprioriPopularityMeasure p) ≤
      ∑ h ∈ Finset.Iic (Fintype.card V - 1), ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          ((h - g : ℕ) : ℝ) *
            Bin(Fintype.card V - 1, p t).real {g} *
            Bin(Fintype.card V - 1, p i).real {h} *
            Bin(Fintype.card V - 1, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
            ∏ k ∈ ((Finset.univ.erase t).erase i).erase j,
              Bin(Fintype.card V - 1, p k).real {m | m ≤ h} := by
  set n : ℕ := Fintype.card V - 1
  set μA : Measure (NominationProfile V) := aprioriPopularityMeasure p
  let E : ℕ → ℕ → V → V → Set (NominationProfile V) := fun h g i j ↦
    {G | inDegree G t = g ∧ inDegree G i = h ∧
      h - 2 ≤ inDegree G j ∧ inDegree G j ≤ h ∧
      ∀ k ∈ ((Finset.univ.erase t).erase i).erase j, inDegree G k ≤ h}
  have hpt : ∀ G : NominationProfile V,
      (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}.indicator (1 : NominationProfile V → ℝ) G ≤
      ∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          ((h - g : ℕ) : ℝ) * (E h g i j).indicator (1 : NominationProfile V → ℝ) G := by
    intro G
    have hterm_nn : ∀ h g i j,
        0 ≤ ((h - g : ℕ) : ℝ) * (E h g i j).indicator (1 : NominationProfile V → ℝ) G := by
      intro h g i j
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      by_cases hG : G ∈ E h g i j <;> simp [hG]
    by_cases hA : EventA t G
    · rw [Set.indicator_of_mem hA, Pi.one_apply, mul_one]
      have hA' := (eventA_iff t G).mp hA
      have havd : avd t G = t := avd_eq_default_of_not_exists_beatsAll hA'.1
      rw [additiveApprox_eq_sub, havd]
      obtain ⟨i₀, hi₀t, hi₀deg, hi₀beat⟩ := hA'.2
      obtain ⟨j₀, hj₀i₀, hj₀t, hj₀lo, hj₀hi⟩ := exists_runnerUp_of_eventA hA hi₀deg hi₀beat
      set h₀ : ℕ := maxInDegree G
      set g₀ : ℕ := inDegree G t
      have hh₀_mem : h₀ ∈ Finset.Iic n := Finset.mem_Iic.mpr (maxInDegree_le_card_sub_one G)
      have hg₀_mem : g₀ ∈ Finset.Iic h₀ := Finset.mem_Iic.mpr (inDegree_le_maxInDegree G t)
      have hi₀_mem : i₀ ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hi₀t, Finset.mem_univ i₀⟩
      have hj₀_mem : j₀ ∈ (Finset.univ.erase t).erase i₀ :=
        Finset.mem_erase.mpr ⟨hj₀i₀, Finset.mem_erase.mpr ⟨hj₀t, Finset.mem_univ j₀⟩⟩
      have hG_mem : G ∈ E h₀ g₀ i₀ j₀ :=
        ⟨rfl, hi₀deg, hj₀lo, hj₀hi, fun k _ ↦ inDegree_le_maxInDegree G k⟩
      have hval : ((h₀ - g₀ : ℕ) : ℝ) =
          ((h₀ - g₀ : ℕ) : ℝ) * (E h₀ g₀ i₀ j₀).indicator (1 : NominationProfile V → ℝ) G := by
        simp [hG_mem]
      rw [hval]
      refine le_trans ?_ (Finset.single_le_sum (f := fun h ↦
        ∑ g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          ((h - g : ℕ) : ℝ) * (E h g i j).indicator (1 : NominationProfile V → ℝ) G)
        (fun h _ ↦ Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hterm_nn h g i j) hh₀_mem)
      refine le_trans ?_ (Finset.single_le_sum (f := fun g ↦
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          ((h₀ - g : ℕ) : ℝ) * (E h₀ g i j).indicator (1 : NominationProfile V → ℝ) G)
        (fun g _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn h₀ g i j)
        hg₀_mem)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦
        ∑ j ∈ (Finset.univ.erase t).erase i,
          ((h₀ - g₀ : ℕ) : ℝ) * (E h₀ g₀ i j).indicator (1 : NominationProfile V → ℝ) G)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn h₀ g₀ i j) hi₀_mem)
      exact Finset.single_le_sum (fun j _ ↦ hterm_nn h₀ g₀ i₀ j) hj₀_mem
    · rw [Set.indicator_of_notMem hA, mul_zero]
      exact Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun g _ ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn h g i j
  have hint := integral_mono (μ := μA) Integrable.of_finite Integrable.of_finite hpt
  refine hint.trans_eq ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
  have hit : i ≠ t := (Finset.mem_erase.mp hi).1
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hjt : j ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  rw [apriori_event_term_prob p hit hjt hji h g]
  ring

/-! ### Large-`ξ_t` and small-`ξ_t` regimes (`main.tex:633, 667-812`) -/

/-- Auxiliary numeric bound: for `n ≥ 10^6`, `2 * n^5 * n^(-5.33) ≤ 1`. -/
private theorem two_mul_pow_five_mul_comfortThreshold_le_one {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    2 * ((n : ℝ) ^ 5) * comfortThreshold n ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr : ((10 ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : ((n : ℝ) ^ 5) * comfortThreshold n = ((n : ℝ) ^ (33 / 100 : ℝ))⁻¹ := by
    rw [comfortThreshold_eq, ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_add hn_pos]
    have hexp : ((5 : ℕ) : ℝ) + -(533 / 100 : ℝ) = -(33 / 100 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hn_pos.le]
  rw [mul_assoc, hprod]
  have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (33 / 100 : ℝ) := by
    have hpow : (2 : ℝ) ^ 100 ≤ ((n : ℝ) ^ (33 / 100 : ℝ)) ^ 100 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (33 / 100 : ℝ)) 100, ← Real.rpow_mul hn_pos.le]
      have h33 : (33 / 100 : ℝ) * (100 : ℕ) = (33 : ℕ) := by norm_num
      rw [h33, Real.rpow_natCast]
      have h2_10 : (2 : ℝ) ^ 10 ≤ (10 ^ 6 : ℝ) := by norm_num
      calc (2 : ℝ) ^ 100 = ((2 : ℝ) ^ 10) ^ 10 := by ring
        _ ≤ (10 ^ 6 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h2_10 10
        _ ≤ (10 ^ 6 : ℝ) ^ 33 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ 33 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn : (10 ^ 6 : ℝ) ≤ (n : ℝ)) 33
    exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (Real.rpow_nonneg hn_pos.le _) hpow
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact hge2

/-- Core Section 4 bound in the large-`ξ_t` regime (`n ≥ 10^6`, `ξ_t ≥ 8200 ln n`):
`expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤ 3 * 10^8 * (ln n)²`. -/
private theorem avd_expectedAdditiveApprox_le_large_xi {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (p : V → I) (t : V) (hn : 10 ^ 6 ≤ Fintype.card V - 1)
    (ht : ∀ v : V, p v ≤ p t)
    (hξt : 8200 * Real.log ((Fintype.card V - 1 : ℕ) : ℝ) ≤
      min (((Fintype.card V - 1 : ℕ) : ℝ) * (p t : ℝ))
          (((Fintype.card V - 1 : ℕ) : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p t : ℝ))) :
    expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤
      3 * (10 ^ 8 : ℝ) * (Real.log ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  classical
  set n : ℕ := Fintype.card V - 1
  set μA : Measure (NominationProfile V) := aprioriPopularityMeasure p
  set μt : ℝ := (n : ℝ) * (p t : ℝ)
  set ξt : ℝ := min μt ((n : ℝ) - μt)
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog13 : (13 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 13 ≤ (n : ℝ) := by
      have hnr : ((10 ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc Real.exp 13 = (Real.exp 1) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.7183 : ℝ) ^ 13 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 13
        _ ≤ ((10 ^ 6 : ℕ) : ℝ) := by norm_num
        _ ≤ (n : ℝ) := hnr
    calc (13 : ℝ) = Real.log (Real.exp 13) := (Real.log_exp 13).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 13) hexp
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hξt_pos : 0 < ξt := by linarith
  -- Split `E[Δ - d_w] = E[(Δ - d_w) 1_{Aᶜ}] + E[(Δ - d_w) 1_A]`
  have hsplit : expectedAdditiveApprox μA (avd t) =
      (∫ G, (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}ᶜ.indicator (1 : NominationProfile V → ℝ) G ∂μA) +
      (∫ G, (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}.indicator (1 : NominationProfile V → ℝ) G ∂μA) := by
    rw [expectedAdditiveApprox_eq_integral,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    by_cases hA : EventA t G
    · have hnot : G ∉ {G | EventA t G}ᶜ := fun h ↦ h hA
      simp [hA, hnot]
    · have hmem : G ∈ {G | EventA t G}ᶜ := hA
      simp [hA, hmem]
  have hAc : (∫ G, (additiveApprox (avd t) G : ℝ) *
      {G | EventA t G}ᶜ.indicator (1 : NominationProfile V → ℝ) G ∂μA) ≤ 1 :=
    avd_expected_loss_compl_eventA_le_one μA t
  -- Bound the 4-fold sum by splitting into good and bad tuples
  let term : ℕ → ℕ → V → V → ℝ := fun h g i j ↦
    ((h - g : ℕ) : ℝ) *
      Bin(n, p t).real {g} * Bin(n, p i).real {h} *
      Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
      ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}
  let Good : ℕ → ℕ → V → V → Prop := fun h g i j ↦
    h ∈ comfortZone n (p t) ∧ g ∈ comfortZone n (p t) ∧
      h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j)
  have hterm_nn : ∀ h g i j, 0 ≤ term h g i j := fun h g i j ↦ by
    simp only [term]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      measureReal_nonneg) measureReal_nonneg) (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
  have hbad_le : ∀ h ∈ Finset.Iic n, ∀ g ∈ Finset.Iic h,
      ∀ i ∈ Finset.univ.erase t, ∀ j ∈ (Finset.univ.erase t).erase i,
      ¬ Good h g i j → term h g i j ≤ (n : ℝ) * comfortThreshold n := by
    intro h hh g hg i _ j _ hnot
    simp only [Finset.mem_Iic] at hh hg
    have hprob_le1 : ∀ (q : I) (s : Set ℕ), Bin(n, q).real s ≤ 1 := fun q s ↦
      (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
    have hprod_le1 :
        (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) ≤ 1 := by
      calc (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h})
          ≤ ∏ _k ∈ ((Finset.univ.erase t).erase i).erase j, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun k _ ↦ hprob_le1 (p k) _)
        _ = 1 := Finset.prod_const_one
    have hdiff_le : ((h - g : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (Nat.sub_le h g) hh)
    have hthree :
        Bin(n, p t).real {g} * Bin(n, p i).real {h} *
            Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} ≤ comfortThreshold n := by
      simp only [Good, mem_comfortZone_iff] at hnot
      by_cases h1 : g < comfortLower n (p t)
      · have hgt : Bin(n, p t).real {g} ≤ comfortThreshold n :=
          (measureReal_mono (by
              intro m hm; rw [Set.mem_singleton_iff] at hm; subst hm; exact h1)).trans
            (binomial_real_lt_comfortLower_le n (p t))
        calc Bin(n, p t).real {g} * Bin(n, p i).real {h} *
                Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}
            ≤ comfortThreshold n * 1 * 1 := by
              refine mul_le_mul (mul_le_mul hgt (hprob_le1 _ _) measureReal_nonneg
                (comfortThreshold_nonneg n)) (hprob_le1 _ _) measureReal_nonneg
                (mul_nonneg (comfortThreshold_nonneg n) zero_le_one)
          _ = comfortThreshold n := by ring
      · by_cases h2 : comfortUpper n (p i) < h
        · have hit : Bin(n, p i).real {h} ≤ comfortThreshold n :=
            (measureReal_mono (by
                intro m hm; rw [Set.mem_singleton_iff] at hm; subst hm; exact h2)).trans
              (binomial_real_gt_comfortUpper_le n (p i))
          calc Bin(n, p t).real {g} * Bin(n, p i).real {h} *
                  Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}
              ≤ 1 * comfortThreshold n * 1 := by
                refine mul_le_mul (mul_le_mul (hprob_le1 _ _) hit measureReal_nonneg zero_le_one)
                  (hprob_le1 _ _) measureReal_nonneg
                  (mul_nonneg zero_le_one (comfortThreshold_nonneg n))
            _ = comfortThreshold n := by ring
        · by_cases h3 : comfortUpper n (p j) < h - 2
          · have hjt : Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} ≤ comfortThreshold n :=
              (measureReal_mono (by intro m hm; exact lt_of_lt_of_le h3 hm.1)).trans
                (binomial_real_gt_comfortUpper_le n (p j))
            calc Bin(n, p t).real {g} * Bin(n, p i).real {h} *
                    Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}
                ≤ 1 * 1 * comfortThreshold n := by
                  refine mul_le_mul (mul_le_mul (hprob_le1 _ _) (hprob_le1 _ _)
                    measureReal_nonneg zero_le_one) hjt measureReal_nonneg (by norm_num)
              _ = comfortThreshold n := by ring
          · exfalso
            apply hnot
            push Not at h1 h2 h3
            have hUi_le_Ut : comfortUpper n (p i) ≤ comfortUpper n (p t) :=
              comfortUpper_mono_p n (ht i)
            exact ⟨⟨by omega, by omega⟩, ⟨h1, by omega⟩, h2, h3⟩
    simp only [term]
    calc ((h - g : ℕ) : ℝ) * Bin(n, p t).real {g} * Bin(n, p i).real {h} *
            Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
            (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h})
        = ((h - g : ℕ) : ℝ) *
            (Bin(n, p t).real {g} * Bin(n, p i).real {h} *
              Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}) *
            (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) := by
          ring
      _ ≤ (n : ℝ) * comfortThreshold n * 1 := by
          refine mul_le_mul
            (mul_le_mul hdiff_le hthree
              (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
              hn_pos.le)
            hprod_le1 (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
            (mul_nonneg hn_pos.le (comfortThreshold_nonneg n))
      _ = (n : ℝ) * comfortThreshold n := mul_one _
  have hbad_sum :
      (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          if Good h g i j then (0 : ℝ) else term h g i j) ≤ 1 := by
    have h1 :
        (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
          ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            if Good h g i j then (0 : ℝ) else term h g i j) ≤
        ∑ h ∈ Finset.Iic n, ∑ _g ∈ Finset.Iic h,
          ∑ _i ∈ Finset.univ.erase t, ∑ _j ∈ (Finset.univ.erase t).erase _i,
            ((n : ℝ) * comfortThreshold n) := by
      refine Finset.sum_le_sum fun h hh ↦ Finset.sum_le_sum fun g hg ↦
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      split_ifs with hG
      · exact mul_nonneg hn_pos.le (comfortThreshold_nonneg n)
      · exact hbad_le h hh g hg i hi j hj hG
    have hcard_bound :
        (∑ h ∈ Finset.Iic n, ∑ _g ∈ Finset.Iic h,
          ∑ _i ∈ Finset.univ.erase t, ∑ _j ∈ (Finset.univ.erase t).erase _i,
            ((n : ℝ) * comfortThreshold n)) ≤ 2 * (n : ℝ) ^ 5 * comfortThreshold n := by
      have hcard_i : (Finset.univ.erase t).card = n := by simp [n, Finset.card_erase_of_mem]
      have hinner : ∀ h ∈ Finset.Iic n,
          (∑ _g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t,
            ∑ _j ∈ (Finset.univ.erase t).erase i, ((n : ℝ) * comfortThreshold n)) ≤
          ((n + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * ((n : ℝ) * comfortThreshold n) := by
        intro h hh
        have hh_le : h ≤ n := Finset.mem_Iic.mp hh
        have hstep1 : ∀ i ∈ Finset.univ.erase t,
            (∑ _j ∈ (Finset.univ.erase t).erase i, ((n : ℝ) * comfortThreshold n)) ≤
              (n : ℝ) * ((n : ℝ) * comfortThreshold n) := by
          intro i hi
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, hcard_i]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1))
            (mul_nonneg hn_pos.le (comfortThreshold_nonneg n))
        have hstep2 :
            (∑ i ∈ Finset.univ.erase t,
              ∑ _j ∈ (Finset.univ.erase t).erase i, ((n : ℝ) * comfortThreshold n)) ≤
              (n : ℝ) * ((n : ℝ) * ((n : ℝ) * comfortThreshold n)) := by
          calc (∑ i ∈ Finset.univ.erase t,
                  ∑ _j ∈ (Finset.univ.erase t).erase i, ((n : ℝ) * comfortThreshold n))
              ≤ ∑ _i ∈ Finset.univ.erase t, ((n : ℝ) * ((n : ℝ) * comfortThreshold n)) :=
                Finset.sum_le_sum hstep1
            _ = (n : ℝ) * ((n : ℝ) * ((n : ℝ) * comfortThreshold n)) := by
                rw [Finset.sum_const, hcard_i, nsmul_eq_mul]
        calc (∑ _g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t,
                ∑ _j ∈ (Finset.univ.erase t).erase i, ((n : ℝ) * comfortThreshold n))
            ≤ ∑ _g ∈ Finset.Iic h, ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * comfortThreshold n))) :=
              Finset.sum_le_sum fun _ _ ↦ hstep2
          _ = ((h + 1 : ℕ) : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * comfortThreshold n))) := by
              rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
          _ ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * comfortThreshold n))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hh_le 1))
                (mul_nonneg hn_pos.le (mul_nonneg hn_pos.le
                  (mul_nonneg hn_pos.le (comfortThreshold_nonneg n))))
          _ = ((n + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * ((n : ℝ) * comfortThreshold n) := by ring
      calc (∑ h ∈ Finset.Iic n, ∑ _g ∈ Finset.Iic h,
              ∑ i ∈ Finset.univ.erase t, ∑ _j ∈ (Finset.univ.erase t).erase i,
                ((n : ℝ) * comfortThreshold n))
          ≤ ∑ _h ∈ Finset.Iic n,
              (((n + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) * ((n : ℝ) * comfortThreshold n)) :=
            Finset.sum_le_sum hinner
        _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) *
              ((n : ℝ) * comfortThreshold n)) := by
            rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
        _ ≤ 2 * (n : ℝ) ^ 5 * comfortThreshold n := by
            have hnr : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hsq : (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
              push_cast; nlinarith only [hnr]
            have hct := comfortThreshold_nonneg n
            have hrewrite :
                ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) *
                  ((n : ℝ) * comfortThreshold n)) =
                (((n + 1 : ℕ) : ℝ)) ^ 2 * ((n : ℝ) ^ 3 * comfortThreshold n) := by ring
            rw [hrewrite]
            calc (((n + 1 : ℕ) : ℝ)) ^ 2 * ((n : ℝ) ^ 3 * comfortThreshold n)
                ≤ (2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 3 * comfortThreshold n) :=
                  mul_le_mul_of_nonneg_right hsq (by positivity)
              _ = 2 * (n : ℝ) ^ 5 * comfortThreshold n := by ring
    exact h1.trans (hcard_bound.trans (two_mul_pow_five_mul_comfortThreshold_le_one hn))
  -- Now bound the good terms via Lemma 12 (`binomial_hazard_ratio_le_of_le_upper`)
  set K : ℝ := 264 * Real.exp 1 * Real.sqrt (Real.log (n : ℝ) / ξt)
  have hK_nn : 0 ≤ K := by positivity
  have hinner_good : ∀ h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t)),
      (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
        if h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j) then
          Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
            ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}
        else 0) ≤ 6 * K ^ 2 := by
    intro h hh
    have hh_zone : h ∈ comfortZone n (p t) := (mem_comfortZone_iff).mpr (Finset.mem_Icc.mp hh)
    have hterm_le : ∀ i ∈ Finset.univ.erase t, ∀ j ∈ (Finset.univ.erase t).erase i,
        (if h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j) then
          Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
            ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}
        else 0) ≤
        3 * K ^ 2 *
          (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m} *
            ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) := by
      intro i _ j _
      split_ifs with hij
      · have hi_bound : Bin(n, p i).real {h} ≤ K * Bin(n, p i).real {m | h < m} := by
          have h0 := binomial_hazard_ratio_le_of_le_upper hn (ht i) hξt (ℓ := 0) (by omega)
            hh_zone (le_trans (Nat.sub_le h 2) hij.1)
          simpa using h0
        have hj_bound : Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} ≤
            3 * K * Bin(n, p j).real {m | h < m} := by
          have hsub : {m : ℕ | h - 2 ≤ m ∧ m ≤ h} ⊆ ({h - 2} ∪ {h - 1}) ∪ {h} := by
            intro m hm
            simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at hm ⊢
            omega
          have hsum3 : Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} ≤
              Bin(n, p j).real {h - 2} + Bin(n, p j).real {h - 1} + Bin(n, p j).real {h} := by
            calc Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}
                ≤ Bin(n, p j).real (({h - 2} ∪ {h - 1}) ∪ {h}) := measureReal_mono hsub
              _ ≤ Bin(n, p j).real ({h - 2} ∪ {h - 1}) + Bin(n, p j).real {h} :=
                  measureReal_union_le _ _
              _ ≤ Bin(n, p j).real {h - 2} + Bin(n, p j).real {h - 1} + Bin(n, p j).real {h} :=
                  add_le_add (measureReal_union_le _ _) le_rfl
          have hb0 := binomial_hazard_ratio_le_of_le_upper hn (ht j) hξt (ℓ := 0) (by omega)
            hh_zone hij.2
          have hb1 := binomial_hazard_ratio_le_of_le_upper hn (ht j) hξt (ℓ := 1) (by omega)
            hh_zone hij.2
          have hb2 := binomial_hazard_ratio_le_of_le_upper hn (ht j) hξt (ℓ := 2) (by omega)
            hh_zone hij.2
          simp only [Nat.sub_zero] at hb0
          linarith only [hsum3, hb0, hb1, hb2]
        have hprod_nn :
            0 ≤ ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h} :=
          Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
        have hmul_ij : Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} ≤
            3 * K ^ 2 * (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m}) := by
          calc Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h}
              ≤ (K * Bin(n, p i).real {m | h < m}) * (3 * K * Bin(n, p j).real {m | h < m}) :=
                mul_le_mul hi_bound hj_bound measureReal_nonneg
                  (mul_nonneg hK_nn measureReal_nonneg)
            _ = 3 * K ^ 2 * (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m}) := by ring
        calc Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
                (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h})
            ≤ 3 * K ^ 2 * (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m}) *
                (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) :=
              mul_le_mul_of_nonneg_right hmul_ij hprod_nn
          _ = 3 * K ^ 2 * (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m} *
                (∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h})) := by
              ring
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg measureReal_nonneg
          measureReal_nonneg) (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg))
    calc (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            if h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j) then
              Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
                ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}
            else 0)
        ≤ ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
            3 * K ^ 2 *
              (Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m} *
                ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm_le i hi j hj
      _ = 3 * K ^ 2 *
            (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
              Bin(n, p i).real {m | h < m} * Bin(n, p j).real {m | h < m} *
                ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 3 * K ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_prob_exactly_two_gt_le_two p t h) (by positivity)
      _ = 6 * K ^ 2 := by ring
  -- Bound the comfort-zone width sum `∑_{h ∈ Z_t} ∑_{g ∈ Z_t, g ≤ h} (h - g) P(d_t = g)`
  have hwt := comfortZone_width hn2 (p t) (by linarith : 16 * Real.log (n : ℝ) ≤ ξt)
  set s : ℝ := Real.sqrt (ξt * Real.log (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hξt_pos hlog_pos)
  have hs_sq : s ^ 2 = ξt * Real.log (n : ℝ) := Real.sq_sqrt (mul_nonneg hξt_pos.le hlog_pos.le)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; nlinarith only [hξt, hlog13]
    exact le_of_sq_le_sq (by linarith) hs_pos.le
  have hUL_diff : (comfortUpper n (p t) : ℝ) - (comfortLower n (p t) : ℝ) ≤ 8 * s := by
    linarith only [hwt.1, hwt.2]
  have hgood_sum :
      (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          if Good h g i j then term h g i j else (0 : ℝ)) ≤
        72 * s ^ 2 * (6 * K ^ 2) := by
    have hfactor : ∀ h ∈ Finset.Iic n,
        (∑ g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          if Good h g i j then term h g i j else (0 : ℝ)) ≤
        if h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t)) then
          (8 * s) * (6 * K ^ 2)
        else 0 := by
      intro h _
      by_cases hh : h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t))
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]
        have hh_zone : h ∈ comfortZone n (p t) := (mem_comfortZone_iff).mpr (Finset.mem_Icc.mp hh)
        have hsum_g :
            (∑ g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
              if Good h g i j then term h g i j else (0 : ℝ)) =
            (∑ g ∈ Finset.Iic h,
              (if g ∈ comfortZone n (p t) then ((h - g : ℕ) : ℝ) * Bin(n, p t).real {g} else 0)) *
            (∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
              if h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j) then
                Bin(n, p i).real {h} * Bin(n, p j).real {m | h - 2 ≤ m ∧ m ≤ h} *
                  ∏ k ∈ ((Finset.univ.erase t).erase i).erase j, Bin(n, p k).real {m | m ≤ h}
              else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hg : g ∈ comfortZone n (p t) <;>
            by_cases hij : h ≤ comfortUpper n (p i) ∧ h - 2 ≤ comfortUpper n (p j)
          · have hGood : Good h g i j := ⟨hh_zone, hg, hij.1, hij.2⟩
            simp only [hGood, hg, hij, and_self, ite_true, term, mul_assoc]
          · have hnotGood : ¬ Good h g i j := fun hG ↦ hij ⟨hG.2.2.1, hG.2.2.2⟩
            simp only [hnotGood, hg, hij, ite_true, ite_false, mul_zero]
          · have hnotGood : ¬ Good h g i j := fun hG ↦ hg hG.2.1
            simp only [hnotGood, hg, hij, ite_false, zero_mul]
          · have hnotGood : ¬ Good h g i j := fun hG ↦ hg hG.2.1
            simp only [hnotGood, hg, hij, ite_false, mul_zero]
        rw [hsum_g]
        have hg_bound :
            (∑ g ∈ Finset.Iic h,
              if g ∈ comfortZone n (p t) then ((h - g : ℕ) : ℝ) * Bin(n, p t).real {g} else 0) ≤
              8 * s := by
          have hterm_g : ∀ g ∈ Finset.Iic h,
              (if g ∈ comfortZone n (p t) then ((h - g : ℕ) : ℝ) * Bin(n, p t).real {g} else 0) ≤
                (8 * s) * Bin(n, p t).real {g} := by
            intro g hg
            split_ifs with hgz
            · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
              have hgh : g ≤ h := Finset.mem_Iic.mp hg
              rw [Nat.cast_sub hgh]
              have hh_hi : (h : ℝ) ≤ (comfortUpper n (p t) : ℝ) :=
                Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2
              have hg_lo : (comfortLower n (p t) : ℝ) ≤ (g : ℝ) :=
                Nat.cast_le.mpr ((mem_comfortZone_iff).mp hgz).1
              linarith only [hh_hi, hg_lo, hUL_diff]
            · exact mul_nonneg (by positivity) measureReal_nonneg
          have hprob_sum : (∑ g ∈ Finset.Iic h, Bin(n, p t).real {g}) ≤ 1 := by
            have hdisj : Set.PairwiseDisjoint (Finset.Iic h : Set ℕ)
                (fun g : ℕ ↦ ({g} : Set ℕ)) := fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
            rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          calc (∑ g ∈ Finset.Iic h,
                  if g ∈ comfortZone n (p t) then ((h - g : ℕ) : ℝ) * Bin(n, p t).real {g} else 0)
              ≤ ∑ g ∈ Finset.Iic h, (8 * s) * Bin(n, p t).real {g} := Finset.sum_le_sum hterm_g
            _ = (8 * s) * ∑ g ∈ Finset.Iic h, Bin(n, p t).real {g} := (Finset.mul_sum _ _ _).symm
            _ ≤ (8 * s) * 1 := mul_le_mul_of_nonneg_left hprob_sum (by positivity)
            _ = 8 * s := mul_one _
        exact mul_le_mul hg_bound (hinner_good h hh)
          (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
                (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
            · exact le_rfl)
          (by positivity)
      · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hh]
        have hh_nzone : h ∉ comfortZone n (p t) := by
          rw [mem_comfortZone_iff]; simpa [Finset.mem_Icc] using hh
        have hzero :
            (∑ g ∈ Finset.Iic h, ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
              if Good h g i j then term h g i j else (0 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun i _ ↦
            Finset.sum_eq_zero fun j _ ↦ by simp [Good, hh_nzone]
        rw [hzero]
    have hcard_Z :
        ((Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t))).card : ℝ) ≤ 9 * s := by
      have hLU := comfortLower_le_comfortUpper hn2 (p t)
      rw [Nat.card_Icc]
      have hcast : ((comfortUpper n (p t) + 1 - comfortLower n (p t) : ℕ) : ℝ) =
          (comfortUpper n (p t) : ℝ) - (comfortLower n (p t) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hcast]
      linarith only [hUL_diff, hs_ge1]
    have hsub_Z : Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t)) ⊆ Finset.Iic n := by
      intro h hh
      exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Icc.mp hh).2 (comfortUpper_le n (p t)))
    calc (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
            ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
              if Good h g i j then term h g i j else (0 : ℝ))
        ≤ ∑ h ∈ Finset.Iic n,
            (if h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t)) then
              (8 * s) * (6 * K ^ 2) else 0) := Finset.sum_le_sum hfactor
      _ = ∑ _h ∈ (Finset.Iic n).filter
            (fun h ↦ h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t))),
            ((8 * s) * (6 * K ^ 2)) := (Finset.sum_filter _ _).symm
      _ = ∑ _h ∈ Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t)),
            ((8 * s) * (6 * K ^ 2)) := by
          congr 1; ext h; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hh ↦ hsub_Z hh
      _ = ((Finset.Icc (comfortLower n (p t)) (comfortUpper n (p t))).card : ℝ) *
            ((8 * s) * (6 * K ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * s) * ((8 * s) * (6 * K ^ 2)) := mul_le_mul_of_nonneg_right hcard_Z (by positivity)
      _ = 72 * s ^ 2 * (6 * K ^ 2) := by ring
  -- Combine good and bad sums
  have hsum_split :
      (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i, term h g i j) =
      (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          if Good h g i j then term h g i j else 0) +
      (∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
        ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i,
          if Good h g i j then 0 else term h g i j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hEA := avd_eventA_expected_loss_le_sum p t
  have hprod_K : 72 * s ^ 2 * (6 * K ^ 2) ≤ 25 * (10 ^ 7 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hK2 : K ^ 2 = (264 * Real.exp 1) ^ 2 * (Real.log (n : ℝ) / ξt) := by
      simp only [K]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hξt_pos.le)]
    rw [hs_sq, hK2]
    have hcancel : 72 * (ξt * Real.log (n : ℝ)) * (6 * ((264 * Real.exp 1) ^ 2 *
        (Real.log (n : ℝ) / ξt))) =
        432 * (264 : ℝ) ^ 2 * (Real.exp 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hξt_pos]
      ring
    rw [hcancel]
    have he2 : (Real.exp 1) ^ 2 ≤ (2.7183 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
    have hcoeff : 432 * (264 : ℝ) ^ 2 * (Real.exp 1) ^ 2 ≤ 25 * (10 ^ 7 : ℝ) := by
      nlinarith only [he2]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hlog2_ge : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog13]
  have hEA_bound :
      (∫ G, (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}.indicator (1 : NominationProfile V → ℝ) G ∂μA) ≤
        25 * (10 ^ 7 : ℝ) * (Real.log (n : ℝ)) ^ 2 + 1 := by
    calc (∫ G, (additiveApprox (avd t) G : ℝ) *
            {G | EventA t G}.indicator (1 : NominationProfile V → ℝ) G ∂μA)
        ≤ ∑ h ∈ Finset.Iic n, ∑ g ∈ Finset.Iic h,
            ∑ i ∈ Finset.univ.erase t, ∑ j ∈ (Finset.univ.erase t).erase i, term h g i j := hEA
      _ ≤ 72 * s ^ 2 * (6 * K ^ 2) + 1 := by rw [hsum_split]; linarith only [hgood_sum, hbad_sum]
      _ ≤ 25 * (10 ^ 7 : ℝ) * (Real.log (n : ℝ)) ^ 2 + 1 := by linarith only [hprod_K]
  linarith only [hsplit, hAc, hEA_bound, hlog2_ge]

/-- Small-`ξ_t` regime (`main.tex:633`): for `n ≥ 10^6`, `∀ v, p v ≤ p t`, and `ξ_t < 8200 ln n`,
`expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤ 1 + 9000 ln n`. -/
private theorem avd_expectedAdditiveApprox_le_small_xi {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (p : V → I) (t : V) (hn : 10 ^ 6 ≤ Fintype.card V - 1)
    (ht : ∀ v : V, p v ≤ p t)
    (hξt : min (((Fintype.card V - 1 : ℕ) : ℝ) * (p t : ℝ))
        (((Fintype.card V - 1 : ℕ) : ℝ) - ((Fintype.card V - 1 : ℕ) : ℝ) * (p t : ℝ)) <
      8200 * Real.log ((Fintype.card V - 1 : ℕ) : ℝ)) :
    expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤
      1 + 9000 * Real.log ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  set n : ℕ := Fintype.card V - 1
  set μA : Measure (NominationProfile V) := aprioriPopularityMeasure p
  have hcard : Fintype.card V = n + 1 := by have := Fintype.card_pos (α := V); omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [min_lt_iff] at hξt
  rcases hξt with hlo | hhi
  · -- Case 1: `μ_t < 8200 ln n`
    have hlog_ub : Real.log (n : ℝ) ≤ 13 + (n : ℝ) / (10 ^ 6 : ℝ) := by
      set M : ℝ := (10 ^ 6 : ℝ)
      have hM_pos : 0 < M := by positivity
      have hlogM : Real.log M ≤ 14 := by
        have hexp : M ≤ Real.exp 14 := by
          calc M ≤ (2.7182 : ℝ) ^ 14 := by simp only [M]; norm_num
            _ ≤ (Real.exp 1) ^ 14 :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 14
            _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log M ≤ Real.log (Real.exp 14) := Real.log_le_log hM_pos hexp
          _ = 14 := Real.log_exp 14
      have hsub := Real.log_le_sub_one_of_pos (div_pos hn_pos hM_pos)
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hM_pos)] at hsub
      calc Real.log (n : ℝ) = (Real.log (n : ℝ) - Real.log M) + Real.log M := by ring
        _ ≤ ((n : ℝ) / M - 1) + 14 := add_le_add hsub hlogM
        _ = 13 + (n : ℝ) / M := by ring
    have h8200_le_n : 8200 * Real.log (n : ℝ) ≤ (n : ℝ) := by linarith
    let q : I := ⟨8200 * Real.log (n : ℝ) / (n : ℝ), by positivity,
      (div_le_one hn_pos).mpr h8200_le_n⟩
    have hnq : (n : ℝ) * (q : ℝ) = 8200 * Real.log (n : ℝ) := by
      have hqv : (q : ℝ) = 8200 * Real.log (n : ℝ) / (n : ℝ) := rfl
      rw [hqv]; field_simp [ne_of_gt hn_pos]
    have hpk_le_q : ∀ v : V, p v ≤ q := by
      intro v
      change (p v : ℝ) ≤ 8200 * Real.log (n : ℝ) / (n : ℝ)
      rw [le_div_iff₀ hn_pos]
      have hpvt : (p v : ℝ) ≤ (p t : ℝ) := ht v
      have : (p v : ℝ) * (n : ℝ) ≤ (p t : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hpvt hn_pos.le
      linarith
    have htail_q : Bin(n, q).real {m | 9000 * Real.log (n : ℝ) ≤ (m : ℝ)} ≤ 1 / ((n : ℝ) ^ 26) := by
      have hch := chernoff_upper n q (x := 9000 * Real.log (n : ℝ))
        (by rw [hnq]; linarith) (by rw [hnq]; linarith)
      refine hch.trans ?_
      have hexp26 : Real.exp (-(26 * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 26) := by
        rw [Real.exp_neg,
          show 26 * Real.log (n : ℝ) = ((26 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
      rw [← hexp26]
      apply Real.exp_le_exp.mpr
      rw [hnq]
      have harg : -((9000 * Real.log (n : ℝ) - 8200 * Real.log (n : ℝ)) ^ 2) /
          (3 * (8200 * Real.log (n : ℝ))) = -(640000 / 24600 : ℝ) * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hlog_pos]; ring
      rw [harg]
      nlinarith
    have htail_v : ∀ v : V,
        μA.real {G | 9000 * Real.log (n : ℝ) ≤ (inDegree G v : ℝ)} ≤ 1 / ((n : ℝ) ^ 26) := by
      intro v
      have hlaw := hasLaw_inDegree_apriori p v
      have heq : μA.real {G | 9000 * Real.log (n : ℝ) ≤ (inDegree G v : ℝ)} =
          Bin(n, p v).real {m | 9000 * Real.log (n : ℝ) ≤ (m : ℝ)} := by
        rw [← hlaw.map_eq, measureReal_def, measureReal_def,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        rfl
      rw [heq]
      set c : ℕ := Nat.ceil (9000 * Real.log (n : ℝ))
      have hset : ∀ r : I, Bin(n, r).real {m | 9000 * Real.log (n : ℝ) ≤ (m : ℝ)} =
          Bin(n, r).real {m | c ≤ m} := fun r ↦ by
        congr 1; ext m; simp only [Set.mem_ofPred_eq, c, Nat.ceil_le]
      rw [hset (p v)]
      exact (binomial_tail_ge_mono_p n c (hpk_le_q v)).trans (by rw [← hset q]; exact htail_q)
    set E : Set (NominationProfile V) := {G | 9000 * Real.log (n : ℝ) ≤ (maxInDegree G : ℝ)}
    have hE_sub : E ⊆ ⋃ v ∈ (Finset.univ : Finset V),
        {G | 9000 * Real.log (n : ℝ) ≤ (inDegree G v : ℝ)} := by
      intro G hG
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop,
        true_and] at hG ⊢
      obtain ⟨v, hv⟩ := exists_inDegree_eq_maxInDegree G
      exact ⟨v, hv.symm ▸ hG⟩
    have hE_prob : (n : ℝ) * μA.real E ≤ 1 := by
      have hprob : μA.real E ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) ^ 26)) := by
        calc μA.real E
            ≤ μA.real (⋃ v ∈ (Finset.univ : Finset V),
                {G | 9000 * Real.log (n : ℝ) ≤ (inDegree G v : ℝ)}) :=
              measureReal_mono hE_sub (measure_ne_top μA _)
          _ ≤ ∑ v ∈ (Finset.univ : Finset V),
                μA.real {G | 9000 * Real.log (n : ℝ) ≤ (inDegree G v : ℝ)} :=
              measureReal_biUnion_finset_le Finset.univ _
          _ ≤ ∑ _v ∈ (Finset.univ : Finset V), (1 / ((n : ℝ) ^ 26)) :=
              Finset.sum_le_sum fun v _ ↦ htail_v v
          _ = ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) ^ 26)) := by
              rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      calc (n : ℝ) * μA.real E
          ≤ (n : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) ^ 26))) :=
            mul_le_mul_of_nonneg_left hprob hn_pos.le
        _ = (n : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) ^ 26) := by push_cast; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h2 : (n : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 3 := by
              have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hnr]
              have : (n : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hn_pos.le
              linarith only [this]
            have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 26 := pow_le_pow_right₀ (by linarith) (by norm_num)
            linarith
    have hpt : ∀ G : NominationProfile V,
        (additiveApprox (avd t) G : ℝ) ≤
          9000 * Real.log (n : ℝ) + (n : ℝ) * E.indicator (1 : NominationProfile V → ℝ) G := by
      intro G
      have hle_max : (additiveApprox (avd t) G : ℝ) ≤ (maxInDegree G : ℝ) :=
        Nat.cast_le.mpr (additiveApprox_le_maxInDegree (avd t) G)
      by_cases hG : G ∈ E
      · simp only [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
        have hmax_n : (maxInDegree G : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (maxInDegree_le_card_sub_one G)
        linarith
      · simp only [Set.indicator_of_notMem hG, mul_zero, add_zero]
        simp only [E, Set.mem_ofPred_eq, not_le] at hG
        linarith
    rw [expectedAdditiveApprox_eq_integral]
    have h1 := integral_mono (μ := μA) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add (integrable_const _) (Integrable.const_mul Integrable.of_finite _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_indicator_one MeasurableSet.of_discrete] at h1
    linarith
  · -- Case 2: `n - μ_t < 8200 ln n`
    have hle_const := expectedAdditiveApprox_avd_le_constMech μA t
    rw [expectedAdditiveApprox_eq_sub μA (constMech t)] at hle_const
    simp_rw [constMech_apply] at hle_const
    have hmax_le : (∫ G, (maxInDegree G : ℝ) ∂μA) ≤ (n : ℝ) := by
      calc (∫ G, (maxInDegree G : ℝ) ∂μA)
          ≤ ∫ _G, (n : ℝ) ∂μA :=
            integral_mono Integrable.of_finite (integrable_const _)
              (fun G ↦ Nat.cast_le.mpr (maxInDegree_le_card_sub_one G))
        _ = (n : ℝ) := by simp
    have hμt : (∫ G, (inDegree G t : ℝ) ∂μA) = (n : ℝ) * (p t : ℝ) := by
      rw [integral_inDegree_apriori p t, mul_comm]
    linarith

/-! ### Theorem 7 (`\label{thm:plurality-with-default}`): Main `O(ln² n)` upper bound -/

/-- Explicit non-asymptotic version of Theorem 7 (`\label{thm:plurality-with-default}`,
`main.tex:627-812`): on any a priori popularity instance over a finite nonempty vertex set `V`
with `|V| - 1 ≥ 2`, if `t` maximizes expected in-degree (`∀ v, p v ≤ p t`), then AVD achieves
expected additive approximation at most `3 * 10^8 * (ln (|V| - 1))²`. -/
theorem avd_apriori_expectedAdditiveApprox_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : V → I) (t : V) (hn : 2 ≤ Fintype.card V - 1) (ht : ∀ v : V, p v ≤ p t) :
    expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤
      3 * (10 ^ 8 : ℝ) * (Real.log ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  set n : ℕ := Fintype.card V - 1
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  by_cases hn_big : 10 ^ 6 ≤ n
  · set ξt : ℝ := min ((n : ℝ) * (p t : ℝ)) ((n : ℝ) - (n : ℝ) * (p t : ℝ))
    by_cases hξ : 8200 * Real.log (n : ℝ) ≤ ξt
    · exact avd_expectedAdditiveApprox_le_large_xi p t hn_big ht hξ
    · push Not at hξ
      have hsmall := avd_expectedAdditiveApprox_le_small_xi p t hn_big ht hξ
      have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h1 : Real.exp 1 ≤ (n : ℝ) := by
          have : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
          linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
      nlinarith
  · push Not at hn_big
    have hpt : ∀ G : NominationProfile V, (additiveApprox (avd t) G : ℝ) ≤ (10 ^ 6 : ℝ) := by
      intro G
      have h1 : additiveApprox (avd t) G ≤ n :=
        (additiveApprox_le_maxInDegree (avd t) G).trans (maxInDegree_le_card_sub_one G)
      have h2 : additiveApprox (avd t) G ≤ 10 ^ 6 := by omega
      exact_mod_cast h2
    have hbound : expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤ (10 ^ 6 : ℝ) := by
      rw [expectedAdditiveApprox_eq_integral]
      calc (∫ G, (additiveApprox (avd t) G : ℝ) ∂aprioriPopularityMeasure p)
          ≤ ∫ _G, (10 ^ 6 : ℝ) ∂aprioriPopularityMeasure p :=
            integral_mono Integrable.of_finite (integrable_const _) hpt
        _ = 10 ^ 6 := by simp
    nlinarith

/-- **Theorem 7 (`\label{thm:plurality-with-default}`, `main.tex:627-812`)**:
The AVD mechanism using a node of highest expected in-degree as the default node has expected
additive approximation `O(ln² n)` on a priori popularity instances. -/
theorem avd_apriori_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (p : Fin (n + 1) → I) (t : Fin (n + 1)),
        (∀ v : Fin (n + 1),
          (∫ G, (inDegree G v : ℝ) ∂aprioriPopularityMeasure p) ≤
            (∫ G, (inDegree G t : ℝ) ∂aprioriPopularityMeasure p)) →
        expectedAdditiveApprox (aprioriPopularityMeasure p) (avd t) ≤
          C * (Real.log (n : ℝ)) ^ 2 := by
  refine ⟨3 * 10 ^ 8, by norm_num, fun n hn p t ht ↦ ?_⟩
  have hpt : ∀ v : Fin (n + 1), p v ≤ p t := by
    intro v
    have hv := ht v
    rw [integral_inDegree_apriori p v, integral_inDegree_apriori p t] at hv
    simp only [Fintype.card_fin, add_tsub_cancel_right] at hv
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    change (p v : ℝ) ≤ (p t : ℝ)
    exact le_of_mul_le_mul_right hv hn_pos
  have h := avd_apriori_expectedAdditiveApprox_le p t (by simp [hn]) hpt
  simpa using h

end

end Papers.arxiv_2102_09002
