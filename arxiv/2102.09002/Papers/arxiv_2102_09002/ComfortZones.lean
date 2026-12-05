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
public import Papers.arxiv_2102_09002.TailInequalities
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 4 Auxiliary Machinery: Event `A`, Comfort Zones, and Technical Lemmas

This module formalizes the structural and probabilistic lemmas of Section 4 of Caragiannis,
Christodoulou, and Protopapas (`arXiv:2102.09002`, `main.tex:635-798`):

- **Event `A` (`EventA`)** and **Lemma 8 (`\label{lem:d-star-minus-d_t-leq-1}`)**: Outside event
  `A`, the additive approximation of `avd t` is at most `1` pointwise, so
  `E[(Δ - d_w) 1_{Aᶜ}] ≤ 1`.
- **Lemma 9 (`\label{lem:bound-apx-event-A}`)**: Under event `A`, every maximum-degree non-default
  node `i` beating `t` admits a runner-up `j ∉ {i, t}` with `h - 2 ≤ d_j ≤ h`.
- **Comfort zones (`comfortLower`, `comfortUpper`, `comfortZone`)** and **Lemma 10
  (`\label{lem:zone-width}`)**: `U_k ≤ μ_k + 4 √(ξ_k ln n)` and `L_k ≥ μ_k - 4 √(ξ_k ln n)`
  whenever `ξ_k ≥ 16 ln n`.
- **Lemma 11 (`\label{lem:mu-xi-ratio}`)**: Counterexamples to the literal disjunctive phrasing
  and omitted `max ξ ≥ 8200 ln n` side condition (`main.tex:701-705`), together with the sharp
  repaired theorem under conjunctive almost-intersection and `max ξ ≥ 8200 ln n`.
- **Lemma 12 (`\label{lem:technical}`)**: Point-mass vs. strict upper-tail hazard bound
  `Pr[d_k = h - ℓ] ≤ 264 e √(ln n / ξ_t) Pr[d_k > h]`.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

public section

/-! ### Event `A`, Lemma 8, and Lemma 9 -/

/-- Event `A` from Section 4 (`main.tex:635`): no node beats every other node, and some
non-default node of maximum in-degree beats the default node `t`. -/
def EventA {V : Type*} [Fintype V] [Nonempty V] (t : V) (G : NominationProfile V) : Prop :=
  (¬ ∃ w : V, BeatsAll t G w) ∧
    ∃ i : V, i ≠ t ∧ inDegree G i = maxInDegree G ∧ Beats t G i t

/-- Semantic characterization of `EventA`. -/
theorem eventA_iff {V : Type*} [Fintype V] [Nonempty V] (t : V) (G : NominationProfile V) :
    EventA t G ↔
      (¬ ∃ w : V, BeatsAll t G w) ∧
        ∃ i : V, i ≠ t ∧ inDegree G i = maxInDegree G ∧ Beats t G i t := by
  unfold EventA; rfl

/-- Pointwise form of Lemma 8 (`\label{lem:d-star-minus-d_t-leq-1}`, `main.tex:636-646`):
whenever event `A` fails, the additive approximation `Δ(G) - d_{avd(t)(G)}(G)` is at most `1`. -/
theorem additiveApprox_avd_le_one_of_not_eventA {V : Type*} [Fintype V] [Nonempty V]
    (t : V) (G : NominationProfile V) (hA : ¬ EventA t G) :
    additiveApprox (avd t) G ≤ 1 := by
  classical
  rw [additiveApprox_eq_sub]
  obtain ⟨i, hi⟩ := exists_inDegree_eq_maxInDegree G
  by_cases hex : ∃ w : V, BeatsAll t G w
  · obtain ⟨w, hw⟩ := hex
    rw [avd_eq_of_beatsAll hw]
    by_cases hiw : i = w
    · rw [← hi, hiw, Nat.sub_self]; exact Nat.zero_le 1
    · have hbeat : Beats t G w i := (beatsAll_iff t G w).mp hw i hiw
      rw [beats_iff] at hbeat
      have hw_ge : inDegreeOn G (Finset.univ \ {w, i, t}) w ≤ inDegree G w :=
        inDegreeOn_le_inDegree G _ w
      by_cases hwt : w = t
      · subst hwt
        have hset : (Finset.univ \ ({w, i, w} : Finset V)) = (Finset.univ.erase i).erase w := by
          ext u; simp [and_comm]
        rw [hset] at hbeat hw_ge
        have hi_le : inDegree G i ≤ inDegreeOn G ((Finset.univ.erase i).erase w) i + 1 := by
          rw [inDegree_eq_inDegreeOn_erase]
          exact inDegreeOn_le_inDegreeOn_erase_add_one G (Finset.univ.erase i) w i
        omega
      · have hset : (Finset.univ \ ({w, i, t} : Finset V)) =
            ((Finset.univ.erase i).erase w).erase t := by
          ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase, true_and, and_true, not_or]; tauto
        rw [hset] at hbeat hw_ge
        have hi_le : inDegree G i ≤
            inDegreeOn G (((Finset.univ.erase i).erase w).erase t) i + 2 := by
          rw [inDegree_eq_inDegreeOn_erase]
          have h1 := inDegreeOn_le_inDegreeOn_erase_add_one G (Finset.univ.erase i) w i
          have h2 := inDegreeOn_le_inDegreeOn_erase_add_one G ((Finset.univ.erase i).erase w) t i
          omega
        omega
  · rw [avd_eq_default_of_not_exists_beatsAll hex]
    by_cases hit : i = t
    · rw [← hi, hit, Nat.sub_self]; exact Nat.zero_le 1
    · have hnotbeat : ¬ Beats t G i t := fun hb ↦ hA ((eventA_iff t G).mpr ⟨hex, ⟨i, hit, hi, hb⟩⟩)
      rw [beats_iff, not_lt] at hnotbeat
      have hset : (Finset.univ \ ({i, t, t} : Finset V)) = (Finset.univ.erase i).erase t := by
        ext u; simp [and_comm]
      rw [hset] at hnotbeat
      have ht_ge : inDegreeOn G ((Finset.univ.erase i).erase t) t ≤ inDegree G t :=
        inDegreeOn_le_inDegree G _ t
      have hi_le : inDegree G i ≤ inDegreeOn G ((Finset.univ.erase i).erase t) i + 1 := by
        rw [inDegree_eq_inDegreeOn_erase]
        exact inDegreeOn_le_inDegreeOn_erase_add_one G (Finset.univ.erase i) t i
      omega

/-- **Lemma 8 (`\label{lem:d-star-minus-d_t-leq-1}`, `main.tex:636-646`)**:
For any probability measure `P` over nomination profiles,
`E[(Δ(G) - d_{avd(t)(G)}(G)) · 1_{Aᶜ}] ≤ 1`. -/
theorem avd_expected_loss_compl_eventA_le_one {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) [IsProbabilityMeasure P] (t : V) :
    (∫ G, (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}ᶜ.indicator (1 : NominationProfile V → ℝ) G ∂P) ≤ 1 := by
  have hpt : ∀ G : NominationProfile V,
      (additiveApprox (avd t) G : ℝ) *
        {G | EventA t G}ᶜ.indicator (1 : NominationProfile V → ℝ) G ≤ 1 := fun G ↦ by
    by_cases hA : EventA t G
    · have hnot : G ∉ {G | EventA t G}ᶜ := fun h ↦ h hA
      simp only [Set.indicator_of_notMem hnot, mul_zero, zero_le_one]
    · have hmem : G ∈ {G | EventA t G}ᶜ := hA
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact_mod_cast additiveApprox_avd_le_one_of_not_eventA t G hA
  calc (∫ G, (additiveApprox (avd t) G : ℝ) *
          {G | EventA t G}ᶜ.indicator (1 : NominationProfile V → ℝ) G ∂P)
      ≤ ∫ _G, (1 : ℝ) ∂P := integral_mono Integrable.of_finite (integrable_const 1) hpt
    _ = 1 := by simp

/-- **Lemma 9 (`\label{lem:bound-apx-event-A}`, `main.tex:650-656`)**:
If event `A` holds and `i` has maximum in-degree `h` and beats `t` (which automatically forces
`i ≠ t`), then there exists a node `j ∉ {i, t}` whose in-degree lies in `{h - 2, h - 1, h}`. -/
theorem exists_runnerUp_of_eventA {V : Type*} [Fintype V] [Nonempty V]
    {t i : V} {G : NominationProfile V} (hA : EventA t G)
    (hi : inDegree G i = maxInDegree G) (hbeat : Beats t G i t) :
    ∃ j : V, j ≠ i ∧ j ≠ t ∧ maxInDegree G - 2 ≤ inDegree G j ∧
      inDegree G j ≤ maxInDegree G := by
  classical
  have hnotAll : ¬ BeatsAll t G i := fun hall ↦ ((eventA_iff t G).mp hA).1 ⟨i, hall⟩
  rw [beatsAll_iff] at hnotAll
  push Not at hnotAll
  obtain ⟨j, hji, hnotbeat⟩ := hnotAll
  have hjt : j ≠ t := fun heq ↦ hnotbeat (heq ▸ hbeat)
  rw [beats_iff, not_lt] at hnotbeat
  have hset : (Finset.univ \ ({i, j, t} : Finset V)) =
      ((Finset.univ.erase i).erase j).erase t := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, true_and, and_true, not_or]; tauto
  rw [hset] at hnotbeat
  have hj_ge : inDegreeOn G (((Finset.univ.erase i).erase j).erase t) j ≤ inDegree G j :=
    inDegreeOn_le_inDegree G _ j
  have hi_le : inDegree G i ≤
      inDegreeOn G (((Finset.univ.erase i).erase j).erase t) i + 2 := by
    rw [inDegree_eq_inDegreeOn_erase]
    have h1 := inDegreeOn_le_inDegreeOn_erase_add_one G (Finset.univ.erase i) j i
    have h2 := inDegreeOn_le_inDegreeOn_erase_add_one G ((Finset.univ.erase i).erase j) t i
    omega
  refine ⟨j, hji, hjt, ?_, inDegree_le_maxInDegree G j⟩
  omega

/-! ### Comfort zones and monotonicity (`main.tex:665`) -/

/-- The threshold `n^(-5.33)` defining comfort zone boundaries (`main.tex:665`). -/
noncomputable def comfortThreshold (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(533 / 100 : ℝ))

/-- Semantic formula for `comfortThreshold`. -/
theorem comfortThreshold_eq (n : ℕ) :
    comfortThreshold n = (n : ℝ) ^ (-(533 / 100 : ℝ)) := by
  unfold comfortThreshold; rfl

/-- `comfortThreshold n` is always nonnegative. -/
theorem comfortThreshold_nonneg (n : ℕ) : 0 ≤ comfortThreshold n := by
  rw [comfortThreshold_eq]
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Lower boundary `L_k` of the comfort zone `Z_k` (`main.tex:665`): the highest integer `c ≤ n`
with `Pr[Bin(n, p) < c] ≤ n^(-5.33)`. -/
noncomputable def comfortLower (n : ℕ) (p : I) : ℕ := by
  classical
  exact ((Finset.Iic n).filter fun c ↦
    Bin(n, p).real {m | m < c} ≤ comfortThreshold n).sup id

/-- Upper boundary `U_k` of the comfort zone `Z_k` (`main.tex:665`): the lowest integer `c ≤ n`
with `Pr[Bin(n, p) > c] ≤ n^(-5.33)`. -/
noncomputable def comfortUpper (n : ℕ) (p : I) : ℕ := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, p).real {m | c < m} ≤ comfortThreshold n
  exact if h : S.Nonempty then S.min' h else n

/-- The comfort zone `Z_k = {L_k, ..., U_k}` (`main.tex:665`). -/
noncomputable def comfortZone (n : ℕ) (p : I) : Set ℕ :=
  Set.Icc (comfortLower n p) (comfortUpper n p)

/-- Membership characterization for `comfortZone`. -/
theorem mem_comfortZone_iff {n : ℕ} {p : I} {m : ℕ} :
    m ∈ comfortZone n p ↔ comfortLower n p ≤ m ∧ m ≤ comfortUpper n p := by
  unfold comfortZone; rfl

private theorem binomial_real_gt_n_eq_zero (n : ℕ) (p : I) :
    Bin(n, p).real {m | n < m} = 0 := by
  classical
  rw [binomial_real_setOf_eq_sum]
  have hf : (Finset.Iic n).filter (fun m : ℕ ↦ n < m) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]; omega
  rw [hf, Finset.sum_empty]

/-- `comfortLower n p ≤ n`. -/
theorem comfortLower_le (n : ℕ) (p : I) : comfortLower n p ≤ n := by
  classical
  unfold comfortLower
  refine Finset.sup_le fun c hc ↦ ?_
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hc).1

/-- `comfortUpper n p ≤ n`. -/
theorem comfortUpper_le (n : ℕ) (p : I) : comfortUpper n p ≤ n := by
  classical
  unfold comfortUpper
  dsimp only
  split_ifs with h
  · exact Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact le_rfl

/-- Defining tail bound at `comfortLower`: `Pr[Bin(n, p) < L] ≤ n^(-5.33)`. -/
theorem binomial_real_lt_comfortLower_le (n : ℕ) (p : I) :
    Bin(n, p).real {m | m < comfortLower n p} ≤ comfortThreshold n := by
  classical
  let S : Finset ℕ := (Finset.Iic n).filter fun c ↦
    Bin(n, p).real {m | m < c} ≤ comfortThreshold n
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Iic, Nat.zero_le, true_and]
    have hemp : {m : ℕ | m < 0} = ∅ := by ext m; simp
    rw [hemp, measureReal_empty]
    exact comfortThreshold_nonneg n
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmem : S.sup id ∈ S := by
    have heq : S.sup id = S.max' hS := by
      apply le_antisymm
      · exact Finset.sup_le fun c hc ↦ Finset.le_max' S c hc
      · exact Finset.le_sup (f := id) (Finset.max'_mem S hS)
    rw [heq]
    exact Finset.max'_mem S hS
  have hspec := (Finset.mem_filter.mp hmem).2
  simpa only [comfortLower, S] using hspec

/-- Lower-bound optimality of `comfortLower`: any `c ≤ n` with `Pr[B < c] ≤ n^(-5.33)` satisfies
`c ≤ comfortLower n p`. -/
theorem le_comfortLower_of_tail_le {n c : ℕ} {p : I} (hc : c ≤ n)
    (htail : Bin(n, p).real {m | m < c} ≤ comfortThreshold n) :
    c ≤ comfortLower n p := by
  classical
  unfold comfortLower
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hc, htail⟩)

/-- Defining tail bound at `comfortUpper`: `Pr[Bin(n, p) > U] ≤ n^(-5.33)`. -/
theorem binomial_real_gt_comfortUpper_le (n : ℕ) (p : I) :
    Bin(n, p).real {m | comfortUpper n p < m} ≤ comfortThreshold n := by
  classical
  let S : Finset ℕ := (Finset.Iic n).filter fun c ↦
    Bin(n, p).real {m | c < m} ≤ comfortThreshold n
  have hnS : n ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Iic, le_rfl, true_and,
      binomial_real_gt_n_eq_zero]
    exact comfortThreshold_nonneg n
  have hS : S.Nonempty := ⟨n, hnS⟩
  have hU : comfortUpper n p = S.min' hS := by
    unfold comfortUpper
    exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hU]
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- Upper-bound optimality of `comfortUpper`: any `c ≤ n` with `Pr[B > c] ≤ n^(-5.33)` satisfies
`comfortUpper n p ≤ c`. -/
theorem comfortUpper_le_of_tail_le {n c : ℕ} {p : I} (hc : c ≤ n)
    (htail : Bin(n, p).real {m | c < m} ≤ comfortThreshold n) :
    comfortUpper n p ≤ c := by
  classical
  let S : Finset ℕ := (Finset.Iic n).filter fun c ↦
    Bin(n, p).real {m | c < m} ≤ comfortThreshold n
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hc, htail⟩
  have hS : S.Nonempty := ⟨c, hcS⟩
  have hU : comfortUpper n p = S.min' hS := by
    unfold comfortUpper
    exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hU]
  exact Finset.min'_le S c hcS

/-- For `n ≥ 2`, `comfortLower n p ≤ comfortUpper n p` for every `p : I`. -/
theorem comfortLower_le_comfortUpper {n : ℕ} (hn : 2 ≤ n) (p : I) :
    comfortLower n p ≤ comfortUpper n p := by
  by_contra hlt
  push Not at hlt
  have hunion : Set.univ ⊆ {m : ℕ | m < comfortLower n p} ∪ {m : ℕ | comfortUpper n p < m} := by
    intro m _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have h1 : (1 : ℝ) ≤ 2 * comfortThreshold n := by
    calc (1 : ℝ) = Bin(n, p).real Set.univ := probReal_univ.symm
      _ ≤ Bin(n, p).real ({m : ℕ | m < comfortLower n p} ∪ {m : ℕ | comfortUpper n p < m}) :=
          measureReal_mono hunion
      _ ≤ Bin(n, p).real {m : ℕ | m < comfortLower n p} +
            Bin(n, p).real {m : ℕ | comfortUpper n p < m} := measureReal_union_le _ _
      _ ≤ comfortThreshold n + comfortThreshold n :=
          add_le_add (binomial_real_lt_comfortLower_le n p) (binomial_real_gt_comfortUpper_le n p)
      _ = 2 * comfortThreshold n := by ring
  have hthr : comfortThreshold n ≤ 1 / 4 := by
    rw [comfortThreshold_eq]
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1' : (n : ℝ) ^ (-(533 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2' : (n : ℝ) ^ (-(2 : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
      rw [show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        one_div, sq]
    rw [h2'] at h1'
    have h3' : 1 / ((n : ℝ) ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1'.trans h3'
  linarith

/-- Stochastic-dominance monotonicity of `comfortLower` in `p`. -/
theorem comfortLower_mono_p (n : ℕ) {p q : I} (hpq : p ≤ q) :
    comfortLower n p ≤ comfortLower n q := by
  refine le_comfortLower_of_tail_le (comfortLower_le n p) ?_
  exact (binomial_tail_lt_anti_p n (comfortLower n p) hpq).trans
    (binomial_real_lt_comfortLower_le n p)

/-- Stochastic-dominance monotonicity of `comfortUpper` in `p`. -/
theorem comfortUpper_mono_p (n : ℕ) {p q : I} (hpq : p ≤ q) :
    comfortUpper n p ≤ comfortUpper n q := by
  refine comfortUpper_le_of_tail_le (comfortUpper_le n q) ?_
  exact (binomial_tail_gt_mono_p n (comfortUpper n q) hpq).trans
    (binomial_real_gt_comfortUpper_le n q)

/-! ### Lemma 10: Comfort zone width (`\label{lem:zone-width}`) -/

/-- Helper: `Real.exp (-((533 / 100 : ℝ) * Real.log n)) = comfortThreshold n` for `n ≥ 1`. -/
private theorem exp_neg_533_log_eq_comfortThreshold {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(533 / 100 : ℝ) * Real.log (n : ℝ)) = comfortThreshold n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [comfortThreshold_eq, Real.rpow_def_of_pos hn_pos, mul_comm]

/-- **Lemma 10 (`\label{lem:zone-width}`, `main.tex:675-699`)**:
For `n ≥ 2` and any `p : I` with `μ = n * p` and `ξ = min μ (n - μ) ≥ 16 ln n`,
the comfort zone boundaries satisfy `U ≤ μ + 4 √(ξ ln n)` and `L ≥ μ - 4 √(ξ ln n)`. -/
theorem comfortZone_width {n : ℕ} (hn : 2 ≤ n) (p : I)
    (hξ : 16 * Real.log (n : ℝ) ≤ min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ))) :
    (comfortUpper n p : ℝ) ≤
        (n : ℝ) * (p : ℝ) +
          4 * Real.sqrt (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)) *
            Real.log (n : ℝ)) ∧
      (n : ℝ) * (p : ℝ) -
          4 * Real.sqrt (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)) *
            Real.log (n : ℝ)) ≤
        (comfortLower n p : ℝ) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  set ξ : ℝ := min μ ((n : ℝ) - μ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hξ_pos : 0 < ξ := by linarith
  have hξ_le_μ : ξ ≤ μ := min_le_left _ _
  have hξ_le_nμ : ξ ≤ (n : ℝ) - μ := min_le_right _ _
  have hμ_pos : 0 < μ := lt_of_lt_of_le hξ_pos hξ_le_μ
  have hnμ_pos : 0 < (n : ℝ) - μ := lt_of_lt_of_le hξ_pos hξ_le_nμ
  set w : ℝ := 4 * Real.sqrt (ξ * Real.log (n : ℝ))
  have hw_sq : w ^ 2 = 16 * ξ * Real.log (n : ℝ) := by
    simp only [w]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hξ_pos.le hlog_pos.le)]
    ring
  have hw_le_ξ : w ≤ ξ := by
    have hsq : w ^ 2 ≤ ξ ^ 2 := by rw [hw_sq]; nlinarith
    exact le_of_sq_le_sq hsq hξ_pos.le
  have hw_nn : 0 ≤ w := by positivity
  have hthr_eq : Real.exp (-(533 / 100 : ℝ) * Real.log (n : ℝ)) = comfortThreshold n :=
    exp_neg_533_log_eq_comfortThreshold (by omega)
  constructor
  · -- Upper bound: `U ≤ μ + w`
    set c₀ : ℕ := Nat.floor (μ + w)
    have hc₀_le : (c₀ : ℝ) ≤ μ + w := Nat.floor_le (by linarith)
    by_cases hc₀_gt : n < c₀
    · have hU : (comfortUpper n p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (comfortUpper_le n p)
      have hnc : (n : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr (le_of_lt hc₀_gt)
      linarith
    · push Not at hc₀_gt
      have htail_c₀ : Bin(n, p).real {m | c₀ < m} ≤ comfortThreshold n := by
        have hsub : {m : ℕ | c₀ < m} ⊆ {m : ℕ | μ + w ≤ (m : ℝ)} := by
          intro m hm
          simp only [Set.mem_ofPred_eq] at hm ⊢
          have hlt : μ + w < (c₀ : ℝ) + 1 := Nat.lt_floor_add_one (μ + w)
          have hle : (c₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hmono : Bin(n, p).real {m | c₀ < m} ≤ Bin(n, p).real {m | μ + w ≤ (m : ℝ)} :=
          measureReal_mono hsub
        have hchern : Bin(n, p).real {m | μ + w ≤ (m : ℝ)} ≤ comfortThreshold n := by
          by_cases hhalf : (n : ℝ) / 2 ≤ μ
          · have hok := chernoff_okamoto_upper n p hhalf (x := μ + w) (by linarith)
            refine hok.trans ?_
            rw [← hthr_eq]
            apply Real.exp_le_exp.mpr
            have hξ_eq : ξ = (n : ℝ) - μ := min_eq_right (by linarith)
            have hnum : -((μ + w - μ) ^ 2 * (n : ℝ)) / (2 * μ * ((n : ℝ) - μ)) =
                -(8 * (n : ℝ) / μ) * Real.log (n : ℝ) := by
              have hdiff : μ + w - μ = w := by ring
              rw [hdiff, hw_sq, hξ_eq]
              field_simp [ne_of_gt hμ_pos, ne_of_gt hnμ_pos]
              ring
            rw [hnum]
            have hμ_le_n : μ ≤ (n : ℝ) := by linarith
            have hratio : (8 : ℝ) ≤ 8 * (n : ℝ) / μ := by
              rw [le_div_iff₀ hμ_pos]; nlinarith
            nlinarith
          · push Not at hhalf
            have hξ_eq : ξ = μ := min_eq_left (by linarith)
            have hx2 : μ + w ≤ 2 * μ := by linarith
            have hch := chernoff_upper n p (x := μ + w) (by linarith) hx2
            refine hch.trans ?_
            rw [← hthr_eq]
            apply Real.exp_le_exp.mpr
            have hnum : -((μ + w - μ) ^ 2) / (3 * μ) = -(16 / 3 : ℝ) * Real.log (n : ℝ) := by
              have hdiff : μ + w - μ = w := by ring
              rw [hdiff, hw_sq, hξ_eq]
              field_simp [ne_of_gt hμ_pos]
            rw [hnum]
            nlinarith
        exact hmono.trans hchern
      have hU_le : (comfortUpper n p : ℝ) ≤ (c₀ : ℝ) :=
        Nat.cast_le.mpr (comfortUpper_le_of_tail_le hc₀_gt htail_c₀)
      linarith
  · -- Lower bound: `μ - w ≤ L`
    set c₁ : ℕ := Nat.ceil (μ - w)
    have hμw_nn : 0 ≤ μ - w := by linarith
    have hμw_le : μ - w ≤ (c₁ : ℝ) := Nat.le_ceil (μ - w)
    have hc₁_le_n : c₁ ≤ n := Nat.ceil_le.mpr (by linarith)
    have htail_c₁ : Bin(n, p).real {m | m < c₁} ≤ comfortThreshold n := by
      have hsub : {m : ℕ | m < c₁} ⊆ {m : ℕ | (m : ℝ) ≤ μ - w} := by
        intro m hm
        simp only [Set.mem_ofPred_eq] at hm ⊢
        exact le_of_lt (Nat.lt_ceil.mp hm)
      have hmono : Bin(n, p).real {m | m < c₁} ≤ Bin(n, p).real {m | (m : ℝ) ≤ μ - w} :=
        measureReal_mono hsub
      have hchern : Bin(n, p).real {m | (m : ℝ) ≤ μ - w} ≤ comfortThreshold n := by
        by_cases hhalf : μ ≤ (n : ℝ) / 2
        · have hok := chernoff_okamoto_lower n p hhalf (x := μ - w) (by linarith)
          refine hok.trans ?_
          rw [← hthr_eq]
          apply Real.exp_le_exp.mpr
          have hξ_eq : ξ = μ := min_eq_left (by linarith)
          have hnum : -((μ - (μ - w)) ^ 2 * (n : ℝ)) / (2 * μ * ((n : ℝ) - μ)) =
              -(8 * (n : ℝ) / ((n : ℝ) - μ)) * Real.log (n : ℝ) := by
            have hdiff : μ - (μ - w) = w := by ring
            rw [hdiff, hw_sq, hξ_eq]
            field_simp [ne_of_gt hμ_pos, ne_of_gt hnμ_pos]
            ring
          rw [hnum]
          have hratio : (8 : ℝ) ≤ 8 * (n : ℝ) / ((n : ℝ) - μ) := by
            rw [le_div_iff₀ hnμ_pos]; nlinarith
          nlinarith
        · push Not at hhalf
          have hξ_eq : ξ = (n : ℝ) - μ := min_eq_right (by linarith)
          have hx2 : 2 * μ - (n : ℝ) ≤ μ - w := by linarith
          have hch := chernoff_lower n p (x := μ - w) hx2 (by linarith)
          refine hch.trans ?_
          rw [← hthr_eq]
          apply Real.exp_le_exp.mpr
          have hnum : -((μ - (μ - w)) ^ 2) / (3 * ((n : ℝ) - μ)) =
              -(16 / 3 : ℝ) * Real.log (n : ℝ) := by
            have hdiff : μ - (μ - w) = w := by ring
            rw [hdiff, hw_sq, hξ_eq]
            field_simp [ne_of_gt hnμ_pos]
          rw [hnum]
          nlinarith
      exact hmono.trans hchern
    have hc₁_le_L : (c₁ : ℝ) ≤ (comfortLower n p : ℝ) :=
      Nat.cast_le.mpr (le_comfortLower_of_tail_le hc₁_le_n htail_c₁)
    linarith

/-! ### Lemma 11: Almost-intersecting comfort zones (`\label{lem:mu-xi-ratio}`) -/

/-- Repaired conjunctive "almost intersect" relation for comfort zones (`main.tex:701`):
`L_q ≤ U_p + 2` AND `L_p ≤ U_q + 2`. -/
def AlmostIntersect (n : ℕ) (p q : I) : Prop :=
  comfortLower n q ≤ comfortUpper n p + 2 ∧ comfortLower n p ≤ comfortUpper n q + 2

/-- Semantic characterization of `AlmostIntersect`. -/
theorem almostIntersect_iff {n : ℕ} {p q : I} :
    AlmostIntersect n p q ↔
      comfortLower n q ≤ comfortUpper n p + 2 ∧ comfortLower n p ≤ comfortUpper n q + 2 := by
  unfold AlmostIntersect; rfl

/-- Literal disjunctive "almost intersect" definition from `main.tex:701` (`L_q - U_p ≤ 2` OR
`L_p - U_q ≤ 2`), recorded to state the counterexample `mu_xi_ratio_disj_counterexample`. -/
def AlmostIntersectDisj (n : ℕ) (p q : I) : Prop :=
  comfortLower n q ≤ comfortUpper n p + 2 ∨ comfortLower n p ≤ comfortUpper n q + 2

/-- Semantic characterization of `AlmostIntersectDisj`. -/
theorem almostIntersectDisj_iff {n : ℕ} {p q : I} :
    AlmostIntersectDisj n p q ↔
      comfortLower n q ≤ comfortUpper n p + 2 ∨ comfortLower n p ≤ comfortUpper n q + 2 := by
  unfold AlmostIntersectDisj; rfl

/-- Counterexample to the literal disjunctive definition of "almost intersect" in
Lemma 11 (`main.tex:701-705`): even for `n = 10^6` and with both `ξ_p, ξ_q ≥ 8200 ln n`, taking
`p = 1/4` and `q = 1/2` satisfies `L_p ≤ U_q + 2` (so `AlmostIntersectDisj` holds), yet
`μ_q = n / 2 > (4 / 3) (n / 4) = (4 / 3) μ_p`. -/
theorem mu_xi_ratio_disj_counterexample :
    ∃ (n : ℕ) (p q : I),
      10 ^ 6 ≤ n ∧
      8200 * Real.log (n : ℝ) ≤ min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)) ∧
      8200 * Real.log (n : ℝ) ≤ min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)) ∧
      AlmostIntersectDisj n p q ∧
      ¬ ((n : ℝ) * (q : ℝ) ≤ (4 / 3 : ℝ) * ((n : ℝ) * (p : ℝ))) := by
  let p : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : I := halfI
  have hlog : Real.log ((10 ^ 6 : ℕ) : ℝ) ≤ 14 := by
    have hexp : ((10 ^ 6 : ℕ) : ℝ) ≤ Real.exp 14 := by
      calc ((10 ^ 6 : ℕ) : ℝ) ≤ (2.7182 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 14
        _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log ((10 ^ 6 : ℕ) : ℝ) ≤ Real.log (Real.exp 14) :=
          Real.log_le_log (by norm_num) hexp
      _ = 14 := Real.log_exp 14
  have hcast : ((10 ^ 6 : ℕ) : ℝ) = 1000000 := by norm_num
  refine ⟨10 ^ 6, p, q, le_rfl, ?_, ?_, ?_, ?_⟩
  · have hp : (p : ℝ) = 1 / 4 := rfl
    rw [hp, hcast]
    rw [hcast] at hlog
    refine le_min ?_ ?_ <;> linarith
  · have hq : (q : ℝ) = 1 / 2 := coe_halfI
    rw [hq, hcast]
    rw [hcast] at hlog
    refine le_min ?_ ?_ <;> linarith
  · rw [almostIntersectDisj_iff]
    right
    have hpq : p ≤ q := by
      change (p : ℝ) ≤ (q : ℝ)
      rw [show (q : ℝ) = 1 / 2 from coe_halfI]
      change (1 / 4 : ℝ) ≤ 1 / 2
      norm_num
    have h1 : comfortLower (10 ^ 6) p ≤ comfortUpper (10 ^ 6) p :=
      comfortLower_le_comfortUpper (by norm_num) p
    have h2 : comfortUpper (10 ^ 6) p ≤ comfortUpper (10 ^ 6) q :=
      comfortUpper_mono_p (10 ^ 6) hpq
    omega
  · rw [show (q : ℝ) = 1 / 2 from coe_halfI, show (p : ℝ) = 1 / 4 from rfl, hcast]
    norm_num

/-- Counterexample to Lemma 11 (`main.tex:701-705`) when neither agent satisfies
`ξ ≥ 8200 ln n`: for every `n ≥ 2`, taking `p = 0` and `q = 1 / n^7` yields `Z_p = Z_q = {0}`
(so `AlmostIntersect n p q` holds), yet `μ_q = n^(-6) > 0 = (4 / 3) μ_p`. -/
theorem mu_xi_ratio_small_xi_counterexample {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p q : I),
      AlmostIntersect n p q ∧
      ¬ ((n : ℝ) * (q : ℝ) ≤ (4 / 3 : ℝ) * ((n : ℝ) * (p : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let p : I := ⟨0, le_rfl, zero_le_one⟩
  have hq0 : 0 ≤ (1 : ℝ) / ((n : ℝ) ^ 7) := by positivity
  have hq1 : (1 : ℝ) / ((n : ℝ) ^ 7) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact one_le_pow₀ this
  let q : I := ⟨1 / ((n : ℝ) ^ 7), hq0, hq1⟩
  have hUp : comfortUpper n p = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine comfortUpper_le_of_tail_le (Nat.zero_le n) ?_
    classical
    rw [binomial_real_setOf_eq_sum]
    have hzero : ∀ m ∈ (Finset.Iic n).filter (fun m : ℕ ↦ 0 < m),
        (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) = 0 := by
      intro m hm
      have hm0 : m ≠ 0 := by
        have := (Finset.mem_filter.mp hm).2; omega
      simp [p, zero_pow hm0]
    rw [Finset.sum_eq_zero hzero]
    exact comfortThreshold_nonneg n
  have hUq : comfortUpper n q = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine comfortUpper_le_of_tail_le (Nat.zero_le n) ?_
    have hcompl : {m : ℕ | 0 < m} = ({0} : Set ℕ)ᶜ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]; omega
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, binomial_real_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
    have hbern : 1 - (n : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ n := by
      have h := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.2.2]) n
      simpa [sub_eq_add_neg, mul_neg] using h
    have hnq : (n : ℝ) * (q : ℝ) = 1 / ((n : ℝ) ^ 6) := by
      have hqv : (q : ℝ) = 1 / ((n : ℝ) ^ 7) := rfl
      rw [hqv]
      field_simp [ne_of_gt hn_pos]
    have hpow_cmp : 1 / ((n : ℝ) ^ 6) ≤ comfortThreshold n := by
      rw [comfortThreshold_eq]
      have h1 : 1 / ((n : ℝ) ^ 6) = (n : ℝ) ^ (-(6 : ℝ)) := by
        rw [show -(6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
          show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast, one_div]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hLp : comfortLower n p = 0 :=
    Nat.eq_zero_of_le_zero ((comfortLower_le_comfortUpper hn p).trans hUp.le)
  have hLq : comfortLower n q = 0 :=
    Nat.eq_zero_of_le_zero ((comfortLower_le_comfortUpper hn q).trans hUq.le)
  refine ⟨p, q, ?_, ?_⟩
  · rw [almostIntersect_iff, hLp, hUp, hLq, hUq]; omega
  · rw [show (p : ℝ) = 0 from rfl, show (q : ℝ) = 1 / ((n : ℝ) ^ 7) from rfl, mul_zero,
      mul_zero, not_le]
    positivity

/-- Auxiliary step for Lemma 11: if `n ≥ 3`, `Z_p` and `Z_q` almost intersect (`AlmostIntersect`),
and `max ξ_p ξ_q ≥ 8200 ln n`, then `min ξ_p ξ_q ≥ 16 ln n`. -/
private theorem min_xi_ge_sixteen_log_of_almostIntersect {n : ℕ} (hn : 3 ≤ n) {p q : I}
    (hint : AlmostIntersect n p q)
    (hmax : 8200 * Real.log (n : ℝ) ≤
      max (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
          (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)))) :
    16 * Real.log (n : ℝ) ≤
      min (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
          (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ))) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  suffices hsym : ∀ a b : I, AlmostIntersect n a b →
      8200 * Real.log (n : ℝ) ≤ min ((n : ℝ) * (b : ℝ)) ((n : ℝ) - (n : ℝ) * (b : ℝ)) →
      16 * Real.log (n : ℝ) ≤ min ((n : ℝ) * (a : ℝ)) ((n : ℝ) - (n : ℝ) * (a : ℝ)) by
    rcases le_max_iff.mp hmax with hp | hq
    · refine le_min (by linarith) (hsym q p ?_ hp)
      rw [almostIntersect_iff] at hint ⊢; exact ⟨hint.2, hint.1⟩
    · refine le_min (hsym p q hint hq) (by linarith)
  intro a b hab hb
  set μa : ℝ := (n : ℝ) * (a : ℝ)
  set μb : ℝ := (n : ℝ) * (b : ℝ)
  set ξb : ℝ := min μb ((n : ℝ) - μb)
  have hξb_le_half : ξb ≤ (n : ℝ) / 2 := by
    have h1 : ξb ≤ μb := min_le_left _ _
    have h2 : ξb ≤ (n : ℝ) - μb := min_le_right _ _
    linarith
  have h16_le_n : 16 * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by linarith
  have hwb := comfortZone_width hn2 b (by linarith : 16 * Real.log (n : ℝ) ≤ ξb)
  have h4sq_b : 4 * Real.sqrt (ξb * Real.log (n : ℝ)) ≤ ξb / 2 := by
    have hsq : (4 * Real.sqrt (ξb * Real.log (n : ℝ))) ^ 2 ≤ (ξb / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
      nlinarith only [hb, hlog1]
    exact le_of_sq_le_sq hsq (by linarith)
  have hLb_ge : 4100 * Real.log (n : ℝ) ≤ (comfortLower n b : ℝ) := by
    have hξb_le_μb : ξb ≤ μb := min_le_left _ _
    linarith [hwb.2]
  have hUb_le : (comfortUpper n b : ℝ) ≤ (n : ℝ) - 4100 * Real.log (n : ℝ) := by
    have hξb_le_nμb : ξb ≤ (n : ℝ) - μb := min_le_right _ _
    linarith [hwb.1]
  rw [almostIntersect_iff] at hab
  refine le_min ?_ ?_
  · by_contra hlt
    push Not at hlt
    let q0 : I := ⟨16 * Real.log (n : ℝ) / (n : ℝ), by positivity,
      (div_le_one hn_pos).mpr (by linarith)⟩
    have haq : a ≤ q0 := by
      change (a : ℝ) ≤ 16 * Real.log (n : ℝ) / (n : ℝ)
      rw [le_div_iff₀ hn_pos]; linarith
    have hμq0 : (n : ℝ) * (q0 : ℝ) = 16 * Real.log (n : ℝ) := by
      have hqv : (q0 : ℝ) = 16 * Real.log (n : ℝ) / (n : ℝ) := rfl
      rw [hqv]; field_simp [ne_of_gt hn_pos]
    have hξq0 :
        min ((n : ℝ) * (q0 : ℝ)) ((n : ℝ) - (n : ℝ) * (q0 : ℝ)) = 16 * Real.log (n : ℝ) := by
      rw [hμq0]; exact min_eq_left (by linarith)
    have hwq0 := (comfortZone_width hn2 q0 (by rw [hξq0])).1
    rw [hξq0, hμq0] at hwq0
    have hsq16 : Real.sqrt (16 * Real.log (n : ℝ) * Real.log (n : ℝ)) = 4 * Real.log (n : ℝ) := by
      rw [show 16 * Real.log (n : ℝ) * Real.log (n : ℝ) = (4 * Real.log (n : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hsq16] at hwq0
    have hUa_le : (comfortUpper n a : ℝ) ≤ 32 * Real.log (n : ℝ) := by
      have hm : (comfortUpper n a : ℝ) ≤ (comfortUpper n q0 : ℝ) :=
        Nat.cast_le.mpr (comfortUpper_mono_p n haq)
      linarith
    have hhab1 : (comfortLower n b : ℝ) ≤ (comfortUpper n a : ℝ) + 2 := by exact_mod_cast hab.1
    linarith
  · by_contra hlt
    push Not at hlt
    let q1 : I := ⟨((n : ℝ) - 16 * Real.log (n : ℝ)) / (n : ℝ),
      div_nonneg (by linarith) hn_pos.le, (div_le_one hn_pos).mpr (by linarith)⟩
    have hqa : q1 ≤ a := by
      change ((n : ℝ) - 16 * Real.log (n : ℝ)) / (n : ℝ) ≤ (a : ℝ)
      rw [div_le_iff₀ hn_pos]; linarith
    have hμq1 : (n : ℝ) * (q1 : ℝ) = (n : ℝ) - 16 * Real.log (n : ℝ) := by
      have hqv : (q1 : ℝ) = ((n : ℝ) - 16 * Real.log (n : ℝ)) / (n : ℝ) := rfl
      rw [hqv]; field_simp [ne_of_gt hn_pos]
    have hξq1 :
        min ((n : ℝ) * (q1 : ℝ)) ((n : ℝ) - (n : ℝ) * (q1 : ℝ)) = 16 * Real.log (n : ℝ) := by
      rw [hμq1]; simp only [sub_sub_cancel]; exact min_eq_right (by linarith)
    have hwq1 := (comfortZone_width hn2 q1 (by rw [hξq1])).2
    rw [hξq1, hμq1] at hwq1
    have hsq16 : Real.sqrt (16 * Real.log (n : ℝ) * Real.log (n : ℝ)) = 4 * Real.log (n : ℝ) := by
      rw [show 16 * Real.log (n : ℝ) * Real.log (n : ℝ) = (4 * Real.log (n : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hsq16] at hwq1
    have hLa_ge : (n : ℝ) - 32 * Real.log (n : ℝ) ≤ (comfortLower n a : ℝ) := by
      have hm : (comfortLower n q1 : ℝ) ≤ (comfortLower n a : ℝ) :=
        Nat.cast_le.mpr (comfortLower_mono_p n hqa)
      linarith
    have hhab2 : (comfortLower n a : ℝ) ≤ (comfortUpper n b : ℝ) + 2 := by exact_mod_cast hab.2
    linarith

/-- Sharp ratio estimate for almost-intersecting comfort zones: when `n ≥ 3`,
`AlmostIntersect n p q`, and `max ξ_p ξ_q ≥ 8200 ln n`, we have
`|μ_q - μ_p| ≤ (1 / 10) max ξ_p ξ_q`, hence `(9 / 10) max ξ_p ξ_q ≤ min ξ_p ξ_q`. -/
theorem comfortZone_almostIntersect_sharp_ratio {n : ℕ} (hn : 3 ≤ n) {p q : I}
    (hint : AlmostIntersect n p q)
    (hmax : 8200 * Real.log (n : ℝ) ≤
      max (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
          (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)))) :
    |(n : ℝ) * (q : ℝ) - (n : ℝ) * (p : ℝ)| ≤
        (1 / 10 : ℝ) *
          max (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
              (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ))) ∧
      (9 / 10 : ℝ) *
          max (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
              (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ))) ≤
        min (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
            (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ))) := by
  have hn2 : 2 ≤ n := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  set μp : ℝ := (n : ℝ) * (p : ℝ)
  set μq : ℝ := (n : ℝ) * (q : ℝ)
  set ξp : ℝ := min μp ((n : ℝ) - μp)
  set ξq : ℝ := min μq ((n : ℝ) - μq)
  set ξM : ℝ := max ξp ξq
  have hmin16 := min_xi_ge_sixteen_log_of_almostIntersect hn hint hmax
  have hwp := comfortZone_width hn2 p ((le_min_iff.mp hmin16).1)
  have hwq := comfortZone_width hn2 q ((le_min_iff.mp hmin16).2)
  rw [almostIntersect_iff] at hint
  have h1 : (comfortLower n q : ℝ) ≤ (comfortUpper n p : ℝ) + 2 := by exact_mod_cast hint.1
  have h2 : (comfortLower n p : ℝ) ≤ (comfortUpper n q : ℝ) + 2 := by exact_mod_cast hint.2
  have hsqp : Real.sqrt (ξp * Real.log (n : ℝ)) ≤ Real.sqrt (ξM * Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hsqq : Real.sqrt (ξq * Real.log (n : ℝ)) ≤ Real.sqrt (ξM * Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have h8sq : 8 * Real.sqrt (ξM * Real.log (n : ℝ)) ≤ (9 / 100 : ℝ) * ξM := by
    have hsq : (8 * Real.sqrt (ξM * Real.log (n : ℝ))) ^ 2 ≤ ((9 / 100 : ℝ) * ξM) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
      nlinarith only [hmax, hlog1]
    exact le_of_sq_le_sq hsq (by linarith)
  have hdiff : |μq - μp| ≤ (1 / 10 : ℝ) * ξM := by
    rw [abs_le]
    constructor <;> linarith [hwp.1, hwp.2, hwq.1, hwq.2]
  have hlip : |ξq - ξp| ≤ |μq - μp| := by
    have hle1 : ξq - ξp ≤ |μq - μp| := by
      have : μq - μp ≤ |μq - μp| := le_abs_self _
      have : -(μq - μp) ≤ |μq - μp| := neg_le_abs _
      simp only [ξp, ξq, min_def]
      split_ifs <;> linarith
    have hle2 : -(ξq - ξp) ≤ |μq - μp| := by
      have : μq - μp ≤ |μq - μp| := le_abs_self _
      have : -(μq - μp) ≤ |μq - μp| := neg_le_abs _
      simp only [ξp, ξq, min_def]
      split_ifs <;> linarith
    exact abs_le.mpr ⟨by linarith, hle1⟩
  refine ⟨hdiff, ?_⟩
  have hmax_sub_min : ξM - min ξp ξq = |ξq - ξp| := by
    simp only [ξM, max_def, min_def]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  linarith [hlip.trans hdiff]

/-- **Lemma 11 (`\label{lem:mu-xi-ratio}`, sharp repaired statement, `main.tex:703-721`)**:
If `n ≥ 3`, the comfort zones `Z_p` and `Z_q` almost intersect (`AlmostIntersect n p q`), and
`max ξ_p ξ_q ≥ 8200 ln n`, then
`(3 / 4) μ_p ≤ μ_q ≤ (4 / 3) μ_p` and `(16 / 25) ξ_p ≤ ξ_q ≤ (25 / 16) ξ_p`. -/
theorem comfortZone_almostIntersect_mu_xi_ratio {n : ℕ} (hn : 3 ≤ n) {p q : I}
    (hint : AlmostIntersect n p q)
    (hmax : 8200 * Real.log (n : ℝ) ≤
      max (min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)))
          (min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)))) :
    ((3 / 4 : ℝ) * ((n : ℝ) * (p : ℝ)) ≤ (n : ℝ) * (q : ℝ) ∧
        (n : ℝ) * (q : ℝ) ≤ (4 / 3 : ℝ) * ((n : ℝ) * (p : ℝ))) ∧
      ((16 / 25 : ℝ) * min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ)) ≤
          min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)) ∧
        min ((n : ℝ) * (q : ℝ)) ((n : ℝ) - (n : ℝ) * (q : ℝ)) ≤
          (25 / 16 : ℝ) * min ((n : ℝ) * (p : ℝ)) ((n : ℝ) - (n : ℝ) * (p : ℝ))) := by
  set μp : ℝ := (n : ℝ) * (p : ℝ)
  set μq : ℝ := (n : ℝ) * (q : ℝ)
  set ξp : ℝ := min μp ((n : ℝ) - μp)
  set ξq : ℝ := min μq ((n : ℝ) - μq)
  have hsharp := comfortZone_almostIntersect_sharp_ratio hn hint hmax
  have hdiff : |μq - μp| ≤ (1 / 10 : ℝ) * max ξp ξq := hsharp.1
  have hmin : (9 / 10 : ℝ) * max ξp ξq ≤ min ξp ξq := hsharp.2
  have hξp_nn : 0 ≤ ξp := le_min (mul_nonneg (Nat.cast_nonneg n) p.2.1)
    (by have := p.2.2; nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hξq_nn : 0 ≤ ξq := le_min (mul_nonneg (Nat.cast_nonneg n) q.2.1)
    (by have := q.2.2; nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hξp_le_μp : ξp ≤ μp := min_le_left _ _
  have hξq_le_μq : ξq ≤ μq := min_le_left _ _
  have hmax_le_max : max ξp ξq ≤ max μp μq := max_le_max hξp_le_μp hξq_le_μq
  have habs := abs_le.mp hdiff
  have hξM_le : max ξp ξq ≤ (10 / 9 : ℝ) * min ξp ξq := by linarith
  have hξp_le_M : ξp ≤ max ξp ξq := le_max_left _ _
  have hξq_le_M : ξq ≤ max ξp ξq := le_max_right _ _
  have hm_le_ξp : min ξp ξq ≤ ξp := min_le_left _ _
  have hm_le_ξq : min ξp ξq ≤ ξq := min_le_right _ _
  constructor
  · constructor
    · have : μp - μq ≤ (1 / 10 : ℝ) * max μp μq := by linarith
      rcases le_total μp μq with h | h
      · linarith
      · rw [max_eq_left h] at this; linarith
    · have : μq - μp ≤ (1 / 10 : ℝ) * max μp μq := by linarith
      rcases le_total μp μq with h | h
      · rw [max_eq_right h] at this; linarith
      · linarith
  · constructor <;> linarith

/-! ### Lemma 12: Point-mass vs. upper-tail hazard bound (`\label{lem:technical}`) -/

/-- Adjacent binomial singleton identity:
`Pr[B = k] * ((n - k) * p) = Pr[B = k + 1] * ((k + 1) * (1 - p))`. -/
private theorem binomial_singleton_step (n k : ℕ) (hk : k < n) (p : I) :
    Bin(n, p).real {k} * (((n - k : ℕ) : ℝ) * (p : ℝ)) =
      Bin(n, p).real {k + 1} * (((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by
  rw [binomial_real_singleton, binomial_real_singleton]
  have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have h1 := Nat.choose_succ_right_eq n k
      linarith
    exact_mod_cast hnat
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, pow_succ, pow_succ]
  calc (n.choose k : ℝ) * (p : ℝ) ^ k * ((1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ))) *
          (((n - (k + 1) + 1 : ℕ) : ℝ) * (p : ℝ))
      = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) *
          ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ))) := by
        rw [← hsub]; ring
    _ = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          ((p : ℝ) ^ k * (p : ℝ) * (1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ))) := by
        rw [hch]
    _ = (n.choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)) *
          (((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) := by ring

/-- Exponential point-mass ratio bound (`eq:exp-bound`, `main.tex:736-742`):
for `0 < p < 1` and `x ≤ y ≤ n`,
`Pr[B = x] ≤ exp((y - μ)(y - x)/μ + (y - μ + 1)(y - x)/(n - y + 1)) * Pr[B = y]`. -/
private theorem binomial_singleton_ratio_le_exp {n x y : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hxy : x ≤ y) (hyn : y ≤ n) :
    Bin(n, p).real {x} ≤
      Real.exp (((y : ℝ) - (n : ℝ) * (p : ℝ)) * ((y : ℝ) - (x : ℝ)) / ((n : ℝ) * (p : ℝ)) +
        ((y : ℝ) - (n : ℝ) * (p : ℝ) + 1) * ((y : ℝ) - (x : ℝ)) / ((n : ℝ) - (y : ℝ) + 1)) *
      Bin(n, p).real {y} := by
  by_cases h0 : n = 0
  · subst h0
    have hy0 : y = 0 := Nat.eq_zero_of_le_zero hyn
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero (hxy.trans hyn)
    subst hy0; subst hx0
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hμ_pos : 0 < μ := mul_pos hn_pos hp0
  have hnμ_pos : 0 < (n : ℝ) - μ := by
    have : (n : ℝ) - μ = (n : ℝ) * (1 - (p : ℝ)) := by simp only [μ]; ring
    rw [this]; exact mul_pos hn_pos (sub_pos.mpr hp1)
  have hny1_pos : 0 < (n : ℝ) - (y : ℝ) + 1 := by
    have : (y : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hyn
    linarith
  set B : ℝ := Real.exp (((y : ℝ) - μ) / μ + ((y : ℝ) - μ + 1) / ((n : ℝ) - (y : ℝ) + 1))
  have hstep : ∀ k : ℕ, k < y → Bin(n, p).real {k} ≤ B * Bin(n, p).real {k + 1} := by
    intro k hky
    have hkn : k < n := lt_of_lt_of_le hky hyn
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < ((n - k : ℕ) : ℝ) * (p : ℝ) := mul_pos hnk_pos hp0
    have hid := binomial_singleton_step n k hkn p
    have heq : Bin(n, p).real {k} =
        ((((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) / (((n - k : ℕ) : ℝ) * (p : ℝ))) *
          Bin(n, p).real {k + 1} := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hden_pos)]
      linarith
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hfac1 : ((k + 1 : ℕ) : ℝ) / μ ≤ Real.exp (((y : ℝ) - μ) / μ) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hky
      calc ((k + 1 : ℕ) : ℝ) / μ ≤ (y : ℝ) / μ := div_le_div_of_nonneg_right hk1_le hμ_pos.le
        _ = 1 + ((y : ℝ) - μ) / μ := by field_simp [ne_of_gt hμ_pos]; ring
        _ ≤ Real.exp (((y : ℝ) - μ) / μ) := by linarith [Real.add_one_le_exp (((y : ℝ) - μ) / μ)]
    have hfac2 : ((n : ℝ) - μ) / ((n - k : ℕ) : ℝ) ≤
        Real.exp (((y : ℝ) - μ + 1) / ((n : ℝ) - (y : ℝ) + 1)) := by
      have hnk_ge : (n : ℝ) - (y : ℝ) + 1 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkn)]
        have : ((k + 1 : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hky
        push_cast at this; linarith
      calc ((n : ℝ) - μ) / ((n - k : ℕ) : ℝ)
          ≤ ((n : ℝ) - μ) / ((n : ℝ) - (y : ℝ) + 1) :=
            div_le_div_of_nonneg_left hnμ_pos.le hny1_pos hnk_ge
        _ = 1 + ((y : ℝ) - 1 - μ) / ((n : ℝ) - (y : ℝ) + 1) := by
            field_simp [ne_of_gt hny1_pos]; ring
        _ ≤ Real.exp (((y : ℝ) - 1 - μ) / ((n : ℝ) - (y : ℝ) + 1)) := by
            linarith [Real.add_one_le_exp (((y : ℝ) - 1 - μ) / ((n : ℝ) - (y : ℝ) + 1))]
        _ ≤ Real.exp (((y : ℝ) - μ + 1) / ((n : ℝ) - (y : ℝ) + 1)) := by
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right (by linarith) hny1_pos.le
    have hprod_eq :
        (((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))) / (((n - k : ℕ) : ℝ) * (p : ℝ)) =
          (((k + 1 : ℕ) : ℝ) / μ) * (((n : ℝ) - μ) / ((n - k : ℕ) : ℝ)) := by
      simp only [μ]
      field_simp [ne_of_gt hn_pos, ne_of_gt hp0, ne_of_gt hnk_pos]
    rw [hprod_eq]
    calc (((k + 1 : ℕ) : ℝ) / μ) * (((n : ℝ) - μ) / ((n - k : ℕ) : ℝ))
        ≤ Real.exp (((y : ℝ) - μ) / μ) *
            Real.exp (((y : ℝ) - μ + 1) / ((n : ℝ) - (y : ℝ) + 1)) :=
          mul_le_mul hfac1 hfac2 (by positivity) (Real.exp_pos _).le
      _ = B := (Real.exp_add _ _).symm
  have hind : ∀ d : ℕ, d ≤ y → Bin(n, p).real {y - d} ≤ B ^ d * Bin(n, p).real {y} := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdy
      have hlt : y - (d + 1) < y := by omega
      have hsucc : (y - (d + 1)) + 1 = y - d := by omega
      calc Bin(n, p).real {y - (d + 1)}
          ≤ B * Bin(n, p).real {(y - (d + 1)) + 1} := hstep (y - (d + 1)) hlt
        _ = B * Bin(n, p).real {y - d} := by rw [hsucc]
        _ ≤ B * (B ^ d * Bin(n, p).real {y}) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ = B ^ (d + 1) * Bin(n, p).real {y} := by rw [pow_succ']; ring
  have hres := hind (y - x) (Nat.sub_le y x)
  rw [Nat.sub_sub_self hxy] at hres
  refine hres.trans_eq ?_
  congr 1
  simp only [B]
  rw [← Real.exp_nat_mul]
  congr 1
  rw [Nat.cast_sub hxy]
  ring

/-- Helper: `13 ≤ Real.log (10^6)`. -/
private theorem thirteen_le_log_million {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    (13 : ℝ) ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 13 ≤ (n : ℝ) := by
    have hnr : ((10 ^ 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc Real.exp 13 = (Real.exp 1) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.7183 : ℝ) ^ 13 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 13
      _ ≤ ((10 ^ 6 : ℕ) : ℝ) := by norm_num
      _ ≤ (n : ℝ) := hnr
  calc (13 : ℝ) = Real.log (Real.exp 13) := (Real.log_exp 13).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 13) hexp

/-- Extended form of **Lemma 12 (`\label{lem:technical}`, `main.tex:725-798`)** requiring only
`h - 2 ≤ comfortUpper n p_k` (so it covers boundary values `h ∈ {L_k, L_k + 1}` as well as
`h - 2 ∈ Z_k`): for `n ≥ 10^6`, `p_k ≤ p_t`, `ξ_t ≥ 8200 ln n`, `ℓ ≤ 2`, `h ∈ Z_t`, and
`h - 2 ≤ U_k`,
`Pr[Bin(n, p_k) = h - ℓ] ≤ 264 e √(ln n / ξ_t) Pr[Bin(n, p_k) > h]`. -/
theorem binomial_hazard_ratio_le_of_le_upper {n h ℓ : ℕ} {p_t p_k : I}
    (hn : 10 ^ 6 ≤ n) (hpk : p_k ≤ p_t)
    (hξt : 8200 * Real.log (n : ℝ) ≤
      min ((n : ℝ) * (p_t : ℝ)) ((n : ℝ) - (n : ℝ) * (p_t : ℝ)))
    (hℓ : ℓ ≤ 2) (hh_t : h ∈ comfortZone n p_t) (hh_k : h - 2 ≤ comfortUpper n p_k) :
    Bin(n, p_k).real {h - ℓ} ≤
      264 * Real.exp 1 *
        Real.sqrt (Real.log (n : ℝ) /
          min ((n : ℝ) * (p_t : ℝ)) ((n : ℝ) - (n : ℝ) * (p_t : ℝ))) *
      Bin(n, p_k).real {m | h < m} := by
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog13 : (13 : ℝ) ≤ Real.log (n : ℝ) := thirteen_le_log_million hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set μt : ℝ := (n : ℝ) * (p_t : ℝ)
  set μk : ℝ := (n : ℝ) * (p_k : ℝ)
  set ξt : ℝ := min μt ((n : ℝ) - μt)
  set ξk : ℝ := min μk ((n : ℝ) - μk)
  have hξt_pos : 0 < ξt := by linarith
  rw [mem_comfortZone_iff] at hh_t
  -- Establish `AlmostIntersect n p_k p_t`
  have hLt_le_Uk : comfortLower n p_t ≤ comfortUpper n p_k + 2 := by omega
  have hLk_le_Ut : comfortLower n p_k ≤ comfortUpper n p_t + 2 := by
    have h1 : comfortLower n p_k ≤ comfortLower n p_t := comfortLower_mono_p n hpk
    have h2 : comfortLower n p_t ≤ comfortUpper n p_t := comfortLower_le_comfortUpper hn2 p_t
    omega
  have hint : AlmostIntersect n p_k p_t := (almostIntersect_iff).mpr ⟨hLt_le_Uk, hLk_le_Ut⟩
  have hsharp := comfortZone_almostIntersect_sharp_ratio hn3 hint (hξt.trans (le_max_right _ _))
  have hξk_ge : (9 / 10 : ℝ) * ξt ≤ ξk := by
    have h1 : ξt ≤ max ξk ξt := le_max_right _ _
    have h2 : min ξk ξt ≤ ξk := min_le_left _ _
    linarith [hsharp.2]
  have hξk_le : ξk ≤ (10 / 9 : ℝ) * ξt := by
    have h1 : ξk ≤ max ξk ξt := le_max_left _ _
    have h2 : min ξk ξt ≤ ξt := min_le_right _ _
    linarith [hsharp.2]
  have hξk_pos : 0 < ξk := by linarith
  have hξk_le_μk : ξk ≤ μk := min_le_left _ _
  have hξk_le_nμk : ξk ≤ (n : ℝ) - μk := min_le_right _ _
  have hpk_pos : 0 < (p_k : ℝ) := by
    have : 0 < μk := lt_of_lt_of_le hξk_pos hξk_le_μk
    exact pos_of_mul_pos_right this hn_pos.le
  have hpk_lt1 : (p_k : ℝ) < 1 := by
    have : 0 < (n : ℝ) * (1 - (p_k : ℝ)) := by
      have : (n : ℝ) * (1 - (p_k : ℝ)) = (n : ℝ) - μk := by simp only [μk]; ring
      linarith
    linarith [pos_of_mul_pos_right this hn_pos.le]
  have hwt := comfortZone_width hn2 p_t (by linarith : 16 * Real.log (n : ℝ) ≤ ξt)
  have hwk := comfortZone_width hn2 p_k (by linarith : 16 * Real.log (n : ℝ) ≤ ξk)
  set s : ℝ := Real.sqrt (ξt * Real.log (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hξt_pos hlog_pos)
  have hs_sq : s ^ 2 = ξt * Real.log (n : ℝ) := Real.sq_sqrt (mul_nonneg hξt_pos.le hlog_pos.le)
  have hs_ge : (1170 : ℝ) ≤ s := by
    have hsq : (1170 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith
    exact le_of_sq_le_sq hsq hs_pos.le
  have hs_le_ξt : s ≤ ξt / 90 := by
    have hsq : s ^ 2 ≤ (ξt / 90) ^ 2 := by rw [hs_sq]; nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  -- Show `h ≥ 2` so `h - ℓ` has no `ℕ` underflow
  have hh_ge_2 : 2 ≤ h := by
    have hLt_r : ξt - 4 * s ≤ (comfortLower n p_t : ℝ) := by
      have : ξt ≤ μt := min_le_left _ _
      linarith [hwt.2]
    have hhr : (2 : ℝ) ≤ (h : ℝ) := by
      have : (comfortLower n p_t : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh_t.1
      linarith
    exact_mod_cast hhr
  -- Set window width `r = ⌈(1 / 264) √(ξt / log n)⌉₊`
  set r : ℕ := Nat.ceil ((1 / 264 : ℝ) * Real.sqrt (ξt / Real.log (n : ℝ)))
  have hr_ge : (1 / 264 : ℝ) * Real.sqrt (ξt / Real.log (n : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < (1 / 264 : ℝ) * Real.sqrt (ξt / Real.log (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact_mod_cast this
  have hsqrt_div_eq : Real.sqrt (ξt / Real.log (n : ℝ)) = ξt / s := by
    rw [Real.sqrt_div hξt_pos.le]
    have hs_mul : s = Real.sqrt ξt * Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_mul hξt_pos.le (Real.log (n : ℝ))
    rw [hs_mul]
    have hsqξ : Real.sqrt ξt * Real.sqrt ξt = ξt := Real.mul_self_sqrt hξt_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hξt_pos), ne_of_gt (Real.sqrt_pos.mpr hlog_pos)]
    nlinarith [hsqξ]
  have hr_ub : (r : ℝ) ≤ ξt / (264 * s) + 1 := by
    rw [hsqrt_div_eq] at hr_lt
    have heq : (1 / 264 : ℝ) * (ξt / s) = ξt / (264 * s) := by ring
    linarith only [hr_lt, heq]
  have hξt_div_264s : ξt / (264 * s) ≤ ξt / 300000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hs_ge, hξt_pos]
  -- Show `h + r ≤ n` and `n - y + 1 ≥ (9/10) ξt` for all `y ∈ [h + 1, h + r]`
  have hhr_le_n : h + r ≤ n := by
    have hUt_le : (comfortUpper n p_t : ℝ) ≤ (n : ℝ) - ξt + 4 * s := by
      have h1 : ξt ≤ (n : ℝ) - μt := min_le_right _ _
      linarith only [hwt.1, h1]
    have hh_le : (h : ℝ) ≤ (comfortUpper n p_t : ℝ) := Nat.cast_le.mpr hh_t.2
    have hsum : (h : ℝ) + (r : ℝ) ≤ (n : ℝ) := by
      linarith only [hh_le, hUt_le, hs_le_ξt, hr_ub, hξt_div_264s, hξt, hlog13]
    exact_mod_cast hsum
  -- Key upper bound `h - μk ≤ (44 / 10) * s + 2`
  have h4sqk : 4 * Real.sqrt (ξk * Real.log (n : ℝ)) ≤ (44 / 10 : ℝ) * s := by
    have hsq : (4 * Real.sqrt (ξk * Real.log (n : ℝ))) ^ 2 ≤ ((44 / 10 : ℝ) * s) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hξk_pos.le hlog_pos.le), hs_sq]
      nlinarith only [hξk_le, hlog_pos, hξt_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hh_sub_μk : (h : ℝ) - μk ≤ (44 / 10 : ℝ) * s + 2 := by
    have h1 : ((h - 2 : ℕ) : ℝ) ≤ (comfortUpper n p_k : ℝ) := Nat.cast_le.mpr hh_k
    rw [Nat.cast_sub hh_ge_2] at h1
    push_cast at h1
    linarith only [hwk.1, h4sqk, h1]
  -- Pointwise bound: for every `y ∈ Icc (h + 1) (h + r)`, `Pr[B = h - ℓ] ≤ e * Pr[B = y]`
  have hpoint : ∀ y ∈ Finset.Icc (h + 1) (h + r),
      Bin(n, p_k).real {h - ℓ} ≤ Real.exp 1 * Bin(n, p_k).real {y} := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    have hxy : h - ℓ ≤ y := by omega
    have hyn : y ≤ n := le_trans hy.2 hhr_le_n
    have hratio := binomial_singleton_ratio_le_exp hpk_pos hpk_lt1 hxy hyn
    refine hratio.trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg
    have hny1_ge : (9 / 10 : ℝ) * ξt ≤ (n : ℝ) - (y : ℝ) + 1 := by
      have hUt_le : (comfortUpper n p_t : ℝ) ≤ (n : ℝ) - ξt + 4 * s := by
        have h1 : ξt ≤ (n : ℝ) - μt := min_le_right _ _
        linarith only [hwt.1, h1]
      have hy_le : (y : ℝ) ≤ (h : ℝ) + (r : ℝ) := by exact_mod_cast hy.2
      have hh_le : (h : ℝ) ≤ (comfortUpper n p_t : ℝ) := Nat.cast_le.mpr hh_t.2
      linarith only [hUt_le, hy_le, hh_le, hs_le_ξt, hr_ub, hξt_div_264s, hξt, hlog13]
    have hμk_ge : (9 / 10 : ℝ) * ξt ≤ μk := le_trans hξk_ge hξk_le_μk
    have hyx_pos : 0 ≤ (y : ℝ) - ((h - ℓ : ℕ) : ℝ) := by
      have : ((h - ℓ : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hxy
      linarith only [this]
    have hyx_ub : (y : ℝ) - ((h - ℓ : ℕ) : ℝ) ≤ ξt / (264 * s) + 3 := by
      have hy_le : (y : ℝ) ≤ (h : ℝ) + (r : ℝ) := by exact_mod_cast hy.2
      have hhl : ((h - ℓ : ℕ) : ℝ) = (h : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      have hℓr : (ℓ : ℝ) ≤ 2 := by exact_mod_cast hℓ
      linarith only [hy_le, hhl, hℓr, hr_ub]
    have hyμ_ub : (y : ℝ) - μk + 1 ≤ (44 / 10 : ℝ) * s + ξt / (264 * s) + 4 := by
      have hy_le : (y : ℝ) ≤ (h : ℝ) + (r : ℝ) := by exact_mod_cast hy.2
      linarith only [hy_le, hh_sub_μk, hr_ub]
    by_cases hneg : (y : ℝ) - μk + 1 ≤ 0
    · have ht1 : ((y : ℝ) - μk) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) / μk ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hneg]) hyx_pos)
          (by linarith only [hμk_ge, hξt_pos])
      have ht2 :
          ((y : ℝ) - μk + 1) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) / ((n : ℝ) - (y : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hyx_pos)
          (by linarith only [hny1_ge, hξt_pos])
      linarith only [ht1, ht2]
    · push Not at hneg
      have hprod_ub :
          ((y : ℝ) - μk + 1) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) ≤ (1 / 5 : ℝ) * ξt := by
        set u : ℝ := ξt / (264 * s)
        have hu_nn : 0 ≤ u := by positivity
        have hsu : s * u = ξt / 264 := by
          simp only [u]; field_simp [ne_of_gt hs_pos]
        have hu2 : u ^ 2 ≤ ξt / (264 ^ 2 * 13) := by
          have hu2_eq : u ^ 2 = ξt / (264 ^ 2 * Real.log (n : ℝ)) := by
            simp only [u]
            rw [div_pow, mul_pow, hs_sq]
            field_simp [ne_of_gt hξt_pos, ne_of_gt hlog_pos]
          rw [hu2_eq]
          exact div_le_div_of_nonneg_left hξt_pos.le (by positivity) (by nlinarith only [hlog13])
        calc ((y : ℝ) - μk + 1) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ))
            ≤ ((44 / 10 : ℝ) * s + u + 4) * (u + 3) :=
              mul_le_mul hyμ_ub hyx_ub hyx_pos (by positivity)
          _ = (44 / 10 : ℝ) * (s * u) + u ^ 2 + (132 / 10 : ℝ) * s + 7 * u + 12 := by ring
          _ ≤ (44 / 10 : ℝ) * (ξt / 264) + ξt / (264 ^ 2 * 13) +
                (132 / 10 : ℝ) * (ξt / 90) + 7 * (ξt / 300000) + 12 := by
              linarith only [hsu, hu2, hs_le_ξt, hξt_div_264s]
          _ ≤ (1 / 5 : ℝ) * ξt := by linarith only [hξt, hlog13]
      have ht1 : ((y : ℝ) - μk) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) / μk ≤ 2 / 9 := by
        have hnum : ((y : ℝ) - μk) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) ≤ (1 / 5 : ℝ) * ξt := by
          nlinarith only [hprod_ub, hyx_pos]
        rw [div_le_iff₀ (by linarith only [hμk_ge, hξt_pos])]
        linarith only [hnum, hμk_ge]
      have ht2 :
          ((y : ℝ) - μk + 1) * ((y : ℝ) - ((h - ℓ : ℕ) : ℝ)) / ((n : ℝ) - (y : ℝ) + 1) ≤ 2 / 9 := by
        rw [div_le_iff₀ (by linarith only [hny1_ge, hξt_pos])]
        linarith only [hprod_ub, hny1_ge]
      linarith only [ht1, ht2]
  -- Sum the pointwise bound over `y ∈ Finset.Icc (h + 1) (h + r)`
  have hsum_le : (r : ℝ) * Bin(n, p_k).real {h - ℓ} ≤
      Real.exp 1 * Bin(n, p_k).real {m | h < m} := by
    have hcard : (Finset.Icc (h + 1) (h + r)).card = r := by rw [Nat.card_Icc]; omega
    have h1 : (r : ℝ) * Bin(n, p_k).real {h - ℓ} ≤
        ∑ y ∈ Finset.Icc (h + 1) (h + r), Real.exp 1 * Bin(n, p_k).real {y} := by
      calc (r : ℝ) * Bin(n, p_k).real {h - ℓ}
          = ∑ _y ∈ Finset.Icc (h + 1) (h + r), Bin(n, p_k).real {h - ℓ} := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Finset.Icc (h + 1) (h + r), Real.exp 1 * Bin(n, p_k).real {y} :=
            Finset.sum_le_sum hpoint
    have hsum_sing : (∑ y ∈ Finset.Icc (h + 1) (h + r), Bin(n, p_k).real {y}) ≤
        Bin(n, p_k).real {m | h < m} := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (h + 1) (h + r) : Set ℕ)
          (fun y : ℕ ↦ ({y} : Set ℕ)) := fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
      rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      refine measureReal_mono fun m hm ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff] at hm
      obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hm
      simp only [Set.mem_ofPred_eq]; omega
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_sing (Real.exp_pos 1).le)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hinv_r : 1 / (r : ℝ) ≤ 264 * Real.sqrt (Real.log (n : ℝ) / ξt) := by
    have hsq_inv : 1 / Real.sqrt (ξt / Real.log (n : ℝ)) = Real.sqrt (Real.log (n : ℝ) / ξt) := by
      rw [Real.sqrt_div hξt_pos.le, Real.sqrt_div hlog_pos.le, one_div_div]
    rw [← hsq_inv]
    have hpos : 0 < (1 / 264 : ℝ) * Real.sqrt (ξt / Real.log (n : ℝ)) := by positivity
    calc 1 / (r : ℝ) ≤ 1 / ((1 / 264 : ℝ) * Real.sqrt (ξt / Real.log (n : ℝ))) :=
          one_div_le_one_div_of_le hpos hr_ge
      _ = 264 * (1 / Real.sqrt (ξt / Real.log (n : ℝ))) := by ring
  calc Bin(n, p_k).real {h - ℓ}
      = (1 / (r : ℝ)) * ((r : ℝ) * Bin(n, p_k).real {h - ℓ}) := by
        field_simp [ne_of_gt hr_pos_r]
    _ ≤ (1 / (r : ℝ)) * (Real.exp 1 * Bin(n, p_k).real {m | h < m}) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (264 * Real.sqrt (Real.log (n : ℝ) / ξt)) *
          (Real.exp 1 * Bin(n, p_k).real {m | h < m}) :=
        mul_le_mul_of_nonneg_right hinv_r (by positivity)
    _ = 264 * Real.exp 1 * Real.sqrt (Real.log (n : ℝ) / ξt) *
          Bin(n, p_k).real {m | h < m} := by ring

/-- **Lemma 12 (`\label{lem:technical}`, `main.tex:725-798`)**:
For `n ≥ 10^6`, `p_k ≤ p_t`, `ξ_t ≥ 8200 ln n`, `ℓ ∈ {0, 1, 2}`, `h ∈ Z_t`, and `h - 2 ∈ Z_k`,
`Pr[Bin(n, p_k) = h - ℓ] ≤ 264 e √(ln n / ξ_t) Pr[Bin(n, p_k) > h]`. -/
theorem binomial_hazard_ratio_le {n h ℓ : ℕ} {p_t p_k : I}
    (hn : 10 ^ 6 ≤ n) (hpk : p_k ≤ p_t)
    (hξt : 8200 * Real.log (n : ℝ) ≤
      min ((n : ℝ) * (p_t : ℝ)) ((n : ℝ) - (n : ℝ) * (p_t : ℝ)))
    (hℓ : ℓ ≤ 2) (hh_t : h ∈ comfortZone n p_t) (hh_k : h - 2 ∈ comfortZone n p_k) :
    Bin(n, p_k).real {h - ℓ} ≤
      264 * Real.exp 1 *
        Real.sqrt (Real.log (n : ℝ) /
          min ((n : ℝ) * (p_t : ℝ)) ((n : ℝ) - (n : ℝ) * (p_t : ℝ))) *
      Bin(n, p_k).real {m | h < m} :=
  binomial_hazard_ratio_le_of_le_upper hn hpk hξt hℓ hh_t ((mem_comfortZone_iff).mp hh_k).2

end

end Papers.arxiv_2102_09002
