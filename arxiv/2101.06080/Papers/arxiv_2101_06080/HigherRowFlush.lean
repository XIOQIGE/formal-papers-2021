module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06080.Disappearance
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
import TauCeti.Probability.Independence.InfinitePi

/-!
# Higher-Row Disappearance and the Canonical Flushing Set

Higher-row disappearance (`ae_exists_rowCount_eq_zero`) and the canonical conull flushing event
`flushingSet` for A. M. Vershik and N. V. Tsilevich, *Ergodicity and totality of partitions
associated with the RSK correspondence* (`arXiv:2101.06080`), proved entirely under standard Lean
axioms via:

1. A deterministic row-count bound iterated across rows `0, ..., r - 1` together with a telescoping
   bound on the bumped-word difference `W_r(ℓ, x, t)`.
2. Kolmogorov's maximal inequality on finite i.i.d. product spaces, applied conditionally on the
   non-smaller-letter pattern `τ : Fin t → Option (Fin k)`.
3. The Berry–Esseen central limit bound (`sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le`)
   paired with Hewitt–Savage 0–1 triviality (`exchangeableSigma_trivial_of_infinitePi`).

## Main declarations

* `Papers.«arxiv-2101.06080».ae_exists_rowCount_eq_zero`:
  For `hp : IsMonotoneProbVec p`, every row `r : ℕ`, every letter `ℓ : Fin k` with `r < ℓ.val`,
  and every `q : ℕ`, almost surely `∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0`.
* `Papers.«arxiv-2101.06080».flushingSet`:
  Canonical measurable conull event on which every letter `ℓ` with `r < ℓ.val` disappears from
  row `r` infinitely often and every letter occurs infinitely often.
* `Papers.«arxiv-2101.06080».measurableSet_flushingSet`,
  `Papers.«arxiv-2101.06080».bernoulliMeasure_flushingSet_compl`:
  Measurability and conullity of `flushingSet k` under `bernoulliMeasure p`.

## Source correspondence

* Section 4.2 (supporting induction across all rows in Lemmas 3 and 4):
  `ae_exists_rowCount_eq_zero`, `flushingSet`, `measurableSet_flushingSet`,
  `bernoulliMeasure_flushingSet_compl`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory ProbabilityTheory Filter

/-! ### Deterministic first-row and iterated higher-row bounds -/

private lemma firstRowCount_step_int_le {k : ℕ} {j : Fin k} (hj : 0 < j.val)
    (w : List (Fin k)) (a : Fin k) (hpos : 0 < firstRowCount j w) :
    (firstRowCount j (w ++ [a]) : ℤ) - (firstRowCount j w : ℤ) ≤
      (if a = j then (1 : ℤ) else 0) -
        (if a = ⟨j.val - 1, by omega⟩ then (1 : ℤ) else 0) := by
  set pred : Fin k := ⟨j.val - 1, by omega⟩
  have hpred_lt : pred < j := Fin.lt_def.mpr (show j.val - 1 < j.val by omega)
  rcases lt_trichotomy a j with haj | rfl | hja
  · by_cases hlo : prevMax j ((rskP w).getD 0 []) ≤ a
    · rw [firstRowCount_append_singleton_of_mem_Ico hpos hlo haj]
      simp only [ne_of_lt haj, ↓reduceIte]; split_ifs <;> omega
    · rw [firstRowCount_append_singleton_of_lt_or_gt hpos (Or.inr (not_le.mp hlo))]
      have hne_p : a ≠ pred := fun heq ↦ hlo (heq ▸ prevMax_le_pred hj _)
      simp only [ne_of_lt haj, hne_p, ↓reduceIte]; omega
  · rw [firstRowCount_append_singleton_of_eq hpos]
    simp only [↓reduceIte, (ne_of_lt hpred_lt).symm]; omega
  · rw [firstRowCount_append_singleton_of_lt_or_gt hpos (Or.inl hja)]
    simp only [ne_of_gt hja, ne_of_gt (lt_trans hpred_lt hja), ↓reduceIte]; omega

private lemma exists_prefix_firstRowCount_le {k : ℕ} {j : Fin k} (hj : 0 < j.val)
    (w : List (Fin k)) :
    ∃ s ≤ w.length,
      (firstRowCount j w : ℤ) ≤
        ((w.count j : ℤ) - (w.count ⟨j.val - 1, by omega⟩ : ℤ)) -
          (((w.take s).count j : ℤ) - ((w.take s).count ⟨j.val - 1, by omega⟩ : ℤ)) := by
  set pred : Fin k := ⟨j.val - 1, by omega⟩
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | append_singleton u a ih =>
    by_cases h0 : firstRowCount j u = 0
    · rw [firstRowCount_append_singleton_of_zero h0 a]
      by_cases haj : a = j
      · subst haj; refine ⟨u.length, by simp, ?_⟩
        have hne : a ≠ pred := ne_of_gt (Fin.lt_def.mpr (show a.val - 1 < a.val by omega))
        rw [List.take_left, List.count_append, List.count_append, List.count_singleton_self,
          List.count_singleton]
        simp only [beq_eq_false_iff_ne.mpr hne, ↓reduceIte, Bool.false_eq_true]; omega
      · exact ⟨(u ++ [a]).length, le_rfl, by rw [List.take_length]; simp [haj]⟩
    · rcases ih with ⟨s, hs, hle⟩
      refine ⟨s, by rw [List.length_append]; omega, ?_⟩
      have hstep := firstRowCount_step_int_le hj u a (Nat.pos_of_ne_zero h0)
      have hc1 : ((u ++ [a]).count j : ℤ) = (u.count j : ℤ) + if a = j then 1 else 0 := by
        rw [List.count_append, List.count_singleton]; by_cases h : a = j <;> simp [h]
      have hc2 : ((u ++ [a]).count pred : ℤ) = (u.count pred : ℤ) + if a = pred then 1 else 0 := by
        rw [List.count_append, List.count_singleton]; by_cases h : a = pred <;> simp [h]
      rw [List.take_append_of_le_length hs, hc1, hc2]; omega

private lemma exists_initSeg_eq_take_bumpedWords {α : Type*} [LinearOrder α] (r : ℕ)
    (x : ℕ → α) (t : ℕ) :
    ∀ m ≤ (bumpedWords r (initSeg x t)).length,
      ∃ s ≤ t, bumpedWords r (initSeg x s) = (bumpedWords r (initSeg x t)).take m := by
  induction t with
  | zero =>
    intro m hm; simp only [initSeg_zero, bumpedWords_nil, List.length_nil] at hm
    obtain rfl : m = 0 := by omega
    exact ⟨0, le_rfl, by simp⟩
  | succ t ih =>
    intro m hm; rw [initSeg_succ] at hm ⊢
    rcases bumpedWords_append_singleton_step r (initSeg x t) (x t) with heq | ⟨y, hy⟩
    · rw [heq] at hm ⊢; rcases ih m hm with ⟨s, hst, hs⟩; exact ⟨s, Nat.le_succ_of_le hst, hs⟩
    · rw [hy] at hm ⊢
      by_cases hm_le : m ≤ (bumpedWords r (initSeg x t)).length
      · rcases ih m hm_le with ⟨s, hst, hs⟩
        exact ⟨s, Nat.le_succ_of_le hst, by rw [List.take_append_of_le_length hm_le, hs]⟩
      · have hm_eq : m = (bumpedWords r (initSeg x t) ++ [y]).length := by
          rw [List.length_append, List.length_singleton] at hm ⊢; omega
        exact ⟨t + 1, le_rfl, by rw [initSeg_succ, hy, hm_eq, List.take_length]⟩

private def lowProbSum {k : ℕ} (p : Fin k → ℝ) (ℓ : Fin k) : ℝ :=
  ∑ j : Fin ℓ.val, p ⟨j.val, lt_trans j.isLt ℓ.isLt⟩

private lemma lowProbSum_pos {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) : 0 < lowProbSum p ℓ :=
  lt_of_lt_of_le (hp.pos ⟨0, lt_trans hℓ ℓ.isLt⟩)
    (Finset.single_le_sum (f := fun j : Fin ℓ.val ↦ p ⟨j.val, lt_trans j.isLt ℓ.isLt⟩)
      (fun _ _ ↦ hp.nonneg _) (Finset.mem_univ (⟨0, hℓ⟩ : Fin ℓ.val)))

private noncomputable def condProb {k : ℕ} (p : Fin k → ℝ) (ℓ : Fin k) (j : Fin ℓ.val) : ℝ :=
  p ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ / lowProbSum p ℓ

private lemma condProb_nonneg {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (j : Fin ℓ.val) : 0 ≤ condProb p ℓ j :=
  div_nonneg (hp.nonneg _) (lowProbSum_pos hp hℓ).le

private lemma condProb_pos {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (j : Fin ℓ.val) : 0 < condProb p ℓ j :=
  div_pos (hp.pos _) (lowProbSum_pos hp hℓ)

private lemma sum_condProb_eq_one {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) : ∑ j : Fin ℓ.val, condProb p ℓ j = 1 := by
  simp only [condProb, ← Finset.sum_div, lowProbSum]; exact div_self (lowProbSum_pos hp hℓ).ne'

private lemma condProb_le_one {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (j : Fin ℓ.val) : condProb p ℓ j ≤ 1 := by
  rw [← sum_condProb_eq_one hp hℓ]
  exact Finset.single_le_sum (fun i _ ↦ condProb_nonneg hp hℓ i) (Finset.mem_univ j)

private lemma condProb_antitone {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) : Antitone (condProb p ℓ) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (hp.antitone (Fin.le_def.mpr hab)) (lowProbSum_pos hp hℓ).le

private def lowCount {k : ℕ} (ℓ : Fin k) (w : List (Fin k)) : ℕ :=
  ∑ j : Fin ℓ.val, w.count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩

private lemma lowCount_le_length {k : ℕ} (ℓ : Fin k) (w : List (Fin k)) :
    lowCount ℓ w ≤ w.length := by
  induction w with
  | nil => simp [lowCount]
  | cons a rest ih =>
    simp only [lowCount, List.count_cons, Finset.sum_add_distrib, List.length_cons]
    refine Nat.add_le_add ih ?_
    by_cases hal : a.val < ℓ.val
    · have hEq : ∀ j : Fin ℓ.val, (if a == ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ then 1 else 0) =
          if j = ⟨a.val, hal⟩ then 1 else 0 := fun j ↦ by
        by_cases h : j = ⟨a.val, hal⟩
        · subst h; simp
        · have hne : a ≠ ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ := fun heq ↦
            h (Fin.ext (by simpa using congrArg Fin.val heq.symm))
          simp [h, beq_eq_false_iff_ne.mpr hne]
      simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        have hne : a ≠ ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp only at this; omega
        simp [beq_eq_false_iff_ne.mpr hne]]
      exact Nat.zero_le 1

private lemma lowCount_initSeg_mono {k : ℕ} (ℓ : Fin k) (x : ℕ → Fin k) {s t : ℕ} (hst : s ≤ t) :
    lowCount ℓ (initSeg x s) ≤ lowCount ℓ (initSeg x t) := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    refine le_trans ih ?_
    simp only [lowCount, initSeg_succ, List.count_append]
    exact Finset.sum_le_sum fun j _ ↦ Nat.le_add_right _ _

private lemma lowCount_initSeg_eq_sum_ite {k : ℕ} (ℓ : Fin k) (x : ℕ → Fin k) (t : ℕ) :
    (lowCount ℓ (initSeg x t) : ℝ) =
      ∑ i ∈ Finset.range t, if x i < ℓ then (1 : ℝ) else 0 := by
  induction t with
  | zero => simp [lowCount]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [lowCount, initSeg_succ, List.count_append, Finset.sum_add_distrib, Nat.cast_add]
    congr 1
    by_cases hlt : x t < ℓ
    · have hterm : ∀ j : Fin ℓ.val,
          ((([x t] : List (Fin k)).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩) : ℝ) =
            if j = ⟨(x t).val, hlt⟩ then 1 else 0 := fun j ↦ by
        by_cases hj : j = ⟨(x t).val, hlt⟩
        · subst hj; simp
        · have hne : x t ≠ ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ := fun heq ↦
            hj (Fin.ext (by simpa using congrArg Fin.val heq.symm))
          simp [hj, List.count_singleton, beq_eq_false_iff_ne.mpr hne]
      simp only [Nat.cast_sum, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlt]
    · have hterm : ∀ j : Fin ℓ.val,
          ((([x t] : List (Fin k)).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩) : ℝ) = 0 := fun j ↦ by
        have hne : x t ≠ ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ := fun heq ↦
          hlt (Fin.lt_def.mpr ((congrArg Fin.val heq) ▸ j.isLt))
        simp [List.count_singleton, beq_eq_false_iff_ne.mpr hne]
      simp [hterm, hlt]

private lemma count_initSeg_eq_sum_ite {k : ℕ} (ℓ : Fin k) (x : ℕ → Fin k) (t : ℕ) :
    ((initSeg x t).count ℓ : ℝ) = ∑ i ∈ Finset.range t, if x i = ℓ then (1 : ℝ) else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, initSeg_succ, List.count_append, Nat.cast_add,
      List.count_singleton]
    by_cases h : x t = ℓ <;> simp [h]

private noncomputable def devMax {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (x : ℕ → Fin k) (t : ℕ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ fun j : Fin ℓ.val ↦
    (Finset.range (t + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩ fun s ↦
      |((initSeg x s).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
        condProb p ℓ j * (lowCount ℓ (initSeg x s) : ℝ)|

private lemma abs_sub_condProb_le_devMax {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (x : ℕ → Fin k) {s t : ℕ} (hst : s ≤ t) (j : Fin ℓ.val) :
    |((initSeg x s).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
      condProb p ℓ j * (lowCount ℓ (initSeg x s) : ℝ)| ≤ devMax p hℓ x t :=
  le_trans (Finset.le_sup' (f := fun u ↦
      |((initSeg x u).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
        condProb p ℓ j * (lowCount ℓ (initSeg x u) : ℝ)|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hst)))
    (Finset.le_sup' (f := fun i : Fin ℓ.val ↦
      (Finset.range (t + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩ fun u ↦
        |((initSeg x u).count ⟨i.val, lt_trans i.isLt ℓ.isLt⟩ : ℝ) -
          condProb p ℓ i * (lowCount ℓ (initSeg x u) : ℝ)|) (Finset.mem_univ j))

private lemma devMax_nonneg {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (x : ℕ → Fin k) (t : ℕ) : 0 ≤ devMax p hℓ x t :=
  le_trans (abs_nonneg _) (abs_sub_condProb_le_devMax p hℓ x (Nat.zero_le t) ⟨0, hℓ⟩)

private lemma devMax_mono {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (x : ℕ → Fin k) {s t : ℕ} (hst : s ≤ t) : devMax p hℓ x s ≤ devMax p hℓ x t := by
  rw [devMax]
  refine Finset.sup'_le _ _ fun j _ ↦ Finset.sup'_le _ _ fun u hu ↦
    abs_sub_condProb_le_devMax p hℓ x (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hu)) hst) j

private lemma diff_count_le_four_mul_devMax {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (x : ℕ → Fin k) {s t : ℕ} (hst : s ≤ t)
    {j : Fin ℓ.val} (hj : 0 < j.val) :
    (((initSeg x t).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
      ((initSeg x t).count ⟨j.val - 1, by omega⟩ : ℝ)) -
    (((initSeg x s).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
      ((initSeg x s).count ⟨j.val - 1, by omega⟩ : ℝ)) ≤ 4 * devMax p hℓ x t := by
  set j' : Fin ℓ.val := ⟨j.val - 1, by omega⟩
  have h1 := abs_le.mp (abs_sub_condProb_le_devMax p hℓ x (le_refl t) j)
  have h2 := abs_le.mp (abs_sub_condProb_le_devMax p hℓ x (le_refl t) j')
  have h3 := abs_le.mp (abs_sub_condProb_le_devMax p hℓ x hst j)
  have h4 := abs_le.mp (abs_sub_condProb_le_devMax p hℓ x hst j')
  have hq : condProb p ℓ j ≤ condProb p ℓ j' :=
    condProb_antitone hp hℓ (Fin.le_def.mpr (show j.val - 1 ≤ j.val by omega))
  have hL : (lowCount ℓ (initSeg x s) : ℝ) ≤ (lowCount ℓ (initSeg x t) : ℝ) := by
    exact_mod_cast lowCount_initSeg_mono ℓ x hst
  have hdrift : (condProb p ℓ j - condProb p ℓ j') *
      ((lowCount ℓ (initSeg x t) : ℝ) - (lowCount ℓ (initSeg x s) : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr hL)
  linarith

private lemma rowCount_le_const_mul_devMax {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (x : ℕ → Fin k) :
    ∀ m : ℕ, ∀ j : Fin ℓ.val, m < j.val → ∀ t : ℕ,
      (rowCount m ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ (initSeg x t) : ℝ) ≤
        (4 * (3 : ℝ) ^ m) * devMax p hℓ x t := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hmj t
    set jf : Fin k := ⟨j.val, lt_trans j.isLt ℓ.isLt⟩
    set j' : Fin ℓ.val := ⟨j.val - 1, by omega⟩
    set jf' : Fin k := ⟨j.val - 1, by omega⟩
    rw [rowCount_eq_firstRowCount_bumpedWords]
    rcases exists_prefix_firstRowCount_le (show 0 < jf.val by simp [jf]; omega)
      (bumpedWords m (initSeg x t)) with ⟨a, ha, hbound⟩
    rcases exists_initSeg_eq_take_bumpedWords m x t a ha with ⟨s, hst, hs⟩
    rw [← hs] at hbound
    have hboundR : (firstRowCount jf (bumpedWords m (initSeg x t)) : ℝ) ≤
        (((bumpedWords m (initSeg x t)).count jf : ℝ) -
          ((bumpedWords m (initSeg x t)).count jf' : ℝ)) -
        (((bumpedWords m (initSeg x s)).count jf : ℝ) -
          ((bumpedWords m (initSeg x s)).count jf' : ℝ)) := by exact_mod_cast hbound
    have hcast : ∀ (u : List (Fin k)) (c : Fin k), ((bumpedWords m u).count c : ℝ) =
        (u.count c : ℝ) - ∑ i ∈ Finset.range m, (rowCount i c u : ℝ) := fun u c ↦ by
      have hR : ((bumpedWords m u).count c : ℝ) +
          ∑ i ∈ Finset.range m, (rowCount i c u : ℝ) = (u.count c : ℝ) := by
        exact_mod_cast count_bumpedWords_add_sum_rowCount m c u
      linarith
    rw [hcast (initSeg x t) jf, hcast (initSeg x t) jf',
      hcast (initSeg x s) jf, hcast (initSeg x s) jf'] at hboundR
    have hdiff := diff_count_le_four_mul_devMax hp hℓ x hst (show 0 < j.val by omega)
    have hnn1 : 0 ≤ ∑ i ∈ Finset.range m, (rowCount i jf (initSeg x t) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ Finset.range m, (rowCount i jf' (initSeg x s) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_t' : ∑ i ∈ Finset.range m, (rowCount i jf' (initSeg x t) : ℝ) ≤
        (∑ i ∈ Finset.range m, 4 * (3 : ℝ) ^ i) * devMax p hℓ x t := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        ih i (Finset.mem_range.mp hi) j' (by simp [j']; have := Finset.mem_range.mp hi; omega) t
    have hsum_s : ∑ i ∈ Finset.range m, (rowCount i jf (initSeg x s) : ℝ) ≤
        (∑ i ∈ Finset.range m, 4 * (3 : ℝ) ^ i) * devMax p hℓ x t := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ le_trans
        (ih i (Finset.mem_range.mp hi) j (lt_trans (Finset.mem_range.mp hi) hmj) s)
        (mul_le_mul_of_nonneg_left (devMax_mono p hℓ x hst) (by positivity))
    have hgeom : 4 + 2 * (∑ i ∈ Finset.range m, 4 * (3 : ℝ) ^ i) = 4 * (3 : ℝ) ^ m := by
      clear * -; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hcomb : (firstRowCount jf (bumpedWords m (initSeg x t)) : ℝ) ≤
        (4 + 2 * (∑ i ∈ Finset.range m, 4 * (3 : ℝ) ^ i)) * devMax p hℓ x t := by linarith
    rwa [hgeom] at hcomb

private lemma sum_rowCount_pred_le {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} {r : ℕ} (hrℓ : r < ℓ.val) (x : ℕ → Fin k) (t : ℕ) :
    ∑ i ∈ Finset.range r, (rowCount i ⟨ℓ.val - 1, by omega⟩ (initSeg x t) : ℝ) ≤
      (2 * ((3 : ℝ) ^ r - 1)) * devMax p (by omega : 0 < ℓ.val) x t := by
  have hℓ : 0 < ℓ.val := by omega
  have hle : ∑ i ∈ Finset.range r, (rowCount i ⟨ℓ.val - 1, by omega⟩ (initSeg x t) : ℝ) ≤
      (∑ i ∈ Finset.range r, 4 * (3 : ℝ) ^ i) * devMax p hℓ x t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      rowCount_le_const_mul_devMax hp hℓ x i ⟨ℓ.val - 1, by omega⟩
        (by dsimp; have := Finset.mem_range.mp hi; omega) t
  have hgeom : ∑ i ∈ Finset.range r, 4 * (3 : ℝ) ^ i = 2 * ((3 : ℝ) ^ r - 1) := by
    clear * -; induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rwa [hgeom] at hle

private lemma rowCount_add_bumpedDiff_telescope {k : ℕ} {ℓ : Fin k} (hℓ : 0 < ℓ.val) (r : ℕ)
    (x : ℕ → Fin k) {q t : ℕ} (hqt : q ≤ t)
    (hpos : ∀ s ∈ Finset.Icc q t, 0 < rowCount r ℓ (initSeg x s)) :
    (rowCount r ℓ (initSeg x t) : ℤ) +
        (((bumpedWords r (initSeg x t)).count ⟨ℓ.val - 1, by omega⟩ : ℤ) -
          ((bumpedWords r (initSeg x t)).count ℓ : ℤ)) ≤
      (rowCount r ℓ (initSeg x q) : ℤ) +
        (((bumpedWords r (initSeg x q)).count ⟨ℓ.val - 1, by omega⟩ : ℤ) -
          ((bumpedWords r (initSeg x q)).count ℓ : ℤ)) := by
  set pred : Fin k := ⟨ℓ.val - 1, by omega⟩
  induction t, hqt using Nat.le_induction with
  | base => exact le_rfl
  | succ t hqt ih =>
    have ih' := ih fun s hs ↦ hpos s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩)
    have hpos_t : 0 < rowCount r ℓ (initSeg x t) :=
      hpos t (Finset.mem_Icc.mpr ⟨hqt, Nat.le_succ t⟩)
    rw [rowCount_eq_firstRowCount_bumpedWords] at ih' hpos_t ⊢; rw [initSeg_succ]
    rcases bumpedWords_append_singleton_step r (initSeg x t) (x t) with heq | ⟨y, hy⟩
    · rw [heq]; exact ih'
    · rw [hy]
      have hstep := firstRowCount_step_int_le hℓ (bumpedWords r (initSeg x t)) y hpos_t
      have hc1 : (((bumpedWords r (initSeg x t) ++ [y]).count ℓ) : ℤ) =
          ((bumpedWords r (initSeg x t)).count ℓ : ℤ) + if y = ℓ then 1 else 0 := by
        rw [List.count_append, List.count_singleton]; by_cases h : y = ℓ <;> simp [h]
      have hc2 : (((bumpedWords r (initSeg x t) ++ [y]).count pred) : ℤ) =
          ((bumpedWords r (initSeg x t)).count pred : ℤ) + if y = pred then 1 else 0 := by
        rw [List.count_append, List.count_singleton]; by_cases h : y = pred <;> simp [h]
      rw [hc1, hc2]; linarith

private lemma driftScore_le_t {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (r : ℕ) (x : ℕ → Fin k) (t : ℕ) :
    condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
      ((initSeg x t).count ℓ : ℝ) - (2 * (3 : ℝ) ^ r - 1) * devMax p hℓ x t ≤ (t : ℝ) := by
  have hlow : (lowCount ℓ (initSeg x t) : ℝ) ≤ (t : ℝ) := by
    have h := lowCount_le_length ℓ (initSeg x t); rw [length_initSeg] at h; exact_mod_cast h
  have hprod : condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) ≤ (t : ℝ) :=
    (mul_le_mul (condProb_le_one hp hℓ _) hlow (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  linarith [mul_nonneg (show 0 ≤ 2 * (3 : ℝ) ^ r - 1 by linarith) (devMax_nonneg p hℓ x t),
    Nat.cast_nonneg (α := ℝ) ((initSeg x t).count ℓ)]

private lemma exists_rowCount_eq_zero_of_unbounded {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {ℓ : Fin k} {r : ℕ} (hrℓ : r < ℓ.val) {x : ℕ → Fin k}
    (hunb : ∀ K : ℕ, ∃ t : ℕ,
      (K : ℝ) ≤ condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
        ((initSeg x t).count ℓ : ℝ) -
        (2 * (3 : ℝ) ^ r - 1) * devMax p (by omega : 0 < ℓ.val) x t)
    (q : ℕ) : ∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0 := by
  have hℓ : 0 < ℓ.val := by omega
  set pred : Fin k := ⟨ℓ.val - 1, by omega⟩
  set pred' : Fin ℓ.val := ⟨ℓ.val - 1, by omega⟩
  by_contra hno; push Not at hno
  set C0 : ℤ := (rowCount r ℓ (initSeg x q) : ℤ) +
    (((bumpedWords r (initSeg x q)).count pred : ℤ) - ((bumpedWords r (initSeg x q)).count ℓ : ℤ))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, max (q : ℝ) ((C0 : ℝ) + 1) ≤ (K : ℝ) := exists_nat_ge _
  rcases hunb K with ⟨t, ht⟩
  have ht_ge_q : q ≤ t := by
    by_contra hlt; push Not at hlt; have hqtR : (t : ℝ) < (q : ℝ) := by exact_mod_cast hlt
    linarith [driftScore_le_t hp hℓ r x t, le_max_left (q : ℝ) ((C0 : ℝ) + 1)]
  have htel := rowCount_add_bumpedDiff_telescope hℓ r x ht_ge_q
    (fun s hs ↦ Nat.pos_of_ne_zero (hno s (Finset.mem_Icc.mp hs).1))
  have hWr_le : (((bumpedWords r (initSeg x t)).count pred : ℝ) -
      ((bumpedWords r (initSeg x t)).count ℓ : ℝ)) ≤ (C0 : ℝ) := by
    have : (0 : ℤ) ≤ (rowCount r ℓ (initSeg x t) : ℤ) := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (((bumpedWords r (initSeg x t)).count pred : ℤ) -
      ((bumpedWords r (initSeg x t)).count ℓ : ℤ)) ≤ C0)
  have hc_pred : ((bumpedWords r (initSeg x t)).count pred : ℝ) = ((initSeg x t).count pred : ℝ) -
      ∑ i ∈ Finset.range r, (rowCount i pred (initSeg x t) : ℝ) := by
    have h : ((bumpedWords r (initSeg x t)).count pred : ℝ) +
        ∑ i ∈ Finset.range r, (rowCount i pred (initSeg x t) : ℝ) =
        ((initSeg x t).count pred : ℝ) := by
      exact_mod_cast count_bumpedWords_add_sum_rowCount r pred (initSeg x t)
    linarith
  have hc_ℓ : ((bumpedWords r (initSeg x t)).count ℓ : ℝ) ≤ ((initSeg x t).count ℓ : ℝ) := by
    have h := count_bumpedWords_add_sum_rowCount r ℓ (initSeg x t)
    exact_mod_cast (by omega : (bumpedWords r (initSeg x t)).count ℓ ≤ (initSeg x t).count ℓ)
  have hsum_le := sum_rowCount_pred_le hp hrℓ x t
  have hdev_pred := (abs_le.mp (abs_sub_condProb_le_devMax p hℓ x (le_refl t) pred')).1
  linarith [le_max_right (q : ℝ) ((C0 : ℝ) + 1)]

/-! ### Kolmogorov's maximal inequality on finite i.i.d. product spaces -/

private def qWeight {m L : ℕ} (q : Fin m → ℝ) (u : Fin L → Fin m) : ℝ := ∏ i : Fin L, q (u i)

private lemma qWeight_nonneg {m L : ℕ} {q : Fin m → ℝ} (hq : ∀ c, 0 ≤ q c)
    (u : Fin L → Fin m) : 0 ≤ qWeight q u := Finset.prod_nonneg fun i _ ↦ hq (u i)

private lemma sum_qWeight_eq_one {m L : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ c, q c = 1) :
    ∑ u : Fin L → Fin m, qWeight q u = 1 := by
  simp only [qWeight]; rw [← Fintype.prod_sum]; simp [hq_sum]

private def splitFinEquiv {m r L : ℕ} (hrL : r ≤ L) :
    ((Fin r → Fin m) × (Fin (L - r) → Fin m)) ≃ (Fin L → Fin m) where
  toFun p i := if h : i.val < r then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - r, by omega⟩
  invFun u := (fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hrL⟩, fun j ↦ u ⟨r + j.val, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j; dsimp only; have h : ¬ r + j.val < r := by omega
      simp only [h, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega))
  right_inv u := by
    funext i; dsimp only; split_ifs with h
    · rfl
    · exact congrArg u (Fin.ext (by dsimp; omega))

private lemma qWeight_splitFinEquiv {m r L : ℕ} (hrL : r ≤ L) (q : Fin m → ℝ)
    (u₁ : Fin r → Fin m) (u₂ : Fin (L - r) → Fin m) :
    qWeight q (splitFinEquiv hrL (u₁, u₂)) = qWeight q u₁ * qWeight q u₂ := by
  simp only [qWeight]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L ↦ i.val < r)]
  congr 1
  · refine (Finset.prod_bij (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hrL⟩ : Fin L))
      (fun i _ ↦ by simp [i.isLt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by simp [splitFinEquiv, i.isLt])).symm
  · refine (Finset.prod_bij (fun j _ ↦ (⟨r + j.val, by omega⟩ : Fin L))
      (fun j _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi ↦ ⟨⟨i.val - r, by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
      (fun j _ ↦ by
        have h : ¬ r + j.val < r := by omega
        simp only [splitFinEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte]
        exact congrArg (fun x ↦ q (u₂ x)) (Fin.ext (by dsimp; omega)))).symm

private lemma sum_q_mul_centered_eq_zero {m : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ c, q c = 1)
    (j : Fin m) : ∑ c : Fin m, q c * ((if c = j then (1 : ℝ) else 0) - q j) = 0 := by
  have h1 : ∑ c : Fin m, q c * (if c = j then (1 : ℝ) else 0) = q j := by
    have hEq : ∀ c : Fin m, q c * (if c = j then (1 : ℝ) else 0) = if c = j then q c else 0 :=
      fun c ↦ by split_ifs <;> ring
    simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, h1, sub_self]

private lemma sum_qWeight_mul_coord {m L : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ c, q c = 1)
    (g : Fin m → ℝ) (i : Fin L) :
    ∑ u : Fin L → Fin m, qWeight q u * g (u i) = ∑ c : Fin m, q c * g c := by
  let f : Fin L → Fin m → ℝ := fun a c ↦ if a = i then q c * g c else q c
  have hprod : ∀ u : Fin L → Fin m, qWeight q u * g (u i) = ∏ a : Fin L, f a (u a) := fun u ↦ by
    have hrest : ∏ a ∈ Finset.univ.erase i, f a (u a) = ∏ a ∈ Finset.univ.erase i, q (u a) :=
      Finset.prod_congr rfl fun a ha ↦ by simp [f, (Finset.mem_erase.mp ha).1]
    rw [qWeight, ← Finset.mul_prod_erase Finset.univ (fun a ↦ q (u a)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ f a (u a)) (Finset.mem_univ i), hrest]
    simp only [f, ↓reduceIte]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_eq_one fun a ha ↦ by simp [f, (Finset.mem_erase.mp ha).1, hq_sum], mul_one]
  simp [f]

private lemma sum_qWeight_mul_two_coords {m L : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ c, q c = 1)
    (g : Fin m → ℝ) {i₁ i₂ : Fin L} (hne : i₁ ≠ i₂) :
    ∑ u : Fin L → Fin m, qWeight q u * (g (u i₁) * g (u i₂)) =
      (∑ c : Fin m, q c * g c) * (∑ c : Fin m, q c * g c) := by
  let f : Fin L → Fin m → ℝ := fun a c ↦
    if a = i₁ then q c * g c else if a = i₂ then q c * g c else q c
  have hprod : ∀ u : Fin L → Fin m,
      qWeight q u * (g (u i₁) * g (u i₂)) = ∏ a : Fin L, f a (u a) := fun u ↦ by
    have hrest : ∏ a ∈ (Finset.univ.erase i₁).erase i₂, f a (u a) =
        ∏ a ∈ (Finset.univ.erase i₁).erase i₂, q (u a) :=
      Finset.prod_congr rfl fun a ha ↦ by
        simp [f, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1]
    rw [qWeight,
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ q (u a)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun a ↦ q (u a))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
      ← Finset.mul_prod_erase Finset.univ (fun a ↦ f a (u a)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun a ↦ f a (u a))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩), hrest]
    simp only [f, ↓reduceIte, hne.symm]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
    Finset.prod_eq_one fun a ha ↦ by
      simp [f, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1,
        hq_sum], mul_one]
  simp [f, hne.symm]

private def partialDev {m L : ℕ} (q : Fin m → ℝ) (j : Fin m) (r : ℕ) (u : Fin L → Fin m) : ℝ :=
  ∑ i : Fin L, if i.val < r then (if u i = j then (1 : ℝ) else 0) - q j else 0

private lemma kolmogorov_max_ineq_fin {m L : ℕ} {q : Fin m → ℝ}
    (hq_nn : ∀ c, 0 ≤ q c) (hq_sum : ∑ c, q c = 1) (j : Fin m) {lam : ℝ} (hlam : 0 < lam) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin L → Fin m ↦ ∃ r ≤ L, lam ≤ |partialDev q j r u|),
      qWeight q u ≤ (L : ℝ) * q j / lam ^ 2 := by
  let g : Fin m → ℝ := fun c ↦ (if c = j then (1 : ℝ) else 0) - q j
  have hg_mean : ∑ c : Fin m, q c * g c = 0 := sum_q_mul_centered_eq_zero hq_sum j
  let A : Finset (Fin L → Fin m) :=
    Finset.univ.filter fun u ↦ ∃ r ≤ L, lam ≤ |partialDev q j r u|
  let Ar : ℕ → Finset (Fin L → Fin m) := fun r ↦
    Finset.univ.filter fun u ↦ (∀ a < r, |partialDev q j a u| < lam) ∧ lam ≤ |partialDev q j r u|
  have hA_eq : A = (Finset.range (L + 1)).biUnion Ar := by
    ext u; simp only [A, Ar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    refine ⟨fun ⟨r, hrL, hge⟩ ↦ ?_, fun ⟨r, hr, _, hge⟩ ↦ ⟨r, Nat.le_of_lt_succ hr, hge⟩⟩
    have hex : ∃ n : ℕ, lam ≤ |partialDev q j n u| := ⟨r, hge⟩
    exact ⟨Nat.find hex, Nat.lt_succ_of_le (le_trans (Nat.find_min' hex hge) hrL),
      fun a ha ↦ lt_of_not_ge (Nat.find_min hex ha), Nat.find_spec hex⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (L + 1) : Set ℕ) Ar := by
    intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hu₁ hu₂
    have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h2.1 r₁ hlt, h1.2]
    · linarith [h1.1 r₂ hgt, h2.2]
  have hAr_bound : ∀ r ∈ Finset.range (L + 1),
      lam ^ 2 * ∑ u ∈ Ar r, qWeight q u ≤ ∑ u ∈ Ar r, qWeight q u * (partialDev q j L u) ^ 2 := by
    intro r hr
    have hrL : r ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    let tailDev : (Fin L → Fin m) → ℝ := fun u ↦ ∑ i : Fin L, if ¬ i.val < r then g (u i) else 0
    have hsplit_dev : ∀ u : Fin L → Fin m, partialDev q j L u = partialDev q j r u + tailDev u :=
      fun u ↦ by
        simp only [partialDev, tailDev, g, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [i.isLt, ↓reduceIte]; split_ifs <;> ring
    have hcross : ∑ u ∈ Ar r, qWeight q u * (partialDev q j r u * tailDev u) = 0 := by
      let Ar1 : Finset (Fin r → Fin m) :=
        Finset.univ.filter fun u₁ ↦
          (∀ a < r, |∑ i : Fin r, if i.val < a then g (u₁ i) else 0| < lam) ∧
          lam ≤ |∑ i : Fin r, g (u₁ i)|
      have hp_eq : ∀ (u₁ : Fin r → Fin m) (u₂ : Fin (L - r) → Fin m) (a : ℕ) (_ : a ≤ r),
          partialDev q j a (splitFinEquiv hrL (u₁, u₂)) =
            ∑ i : Fin r, if i.val < a then g (u₁ i) else 0 := fun u₁ u₂ a har ↦ by
        simp only [partialDev, g]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L ↦ i.val < r)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ i.val < r),
            (if i.val < a then (if splitFinEquiv hrL (u₁, u₂) i = j then (1 : ℝ) else 0) - q j
              else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; simp [show ¬ i.val < a by omega]
        rw [hzero, add_zero]
        refine (Finset.sum_bij (fun i _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hrL⟩ : Fin L))
          (fun i _ ↦ by simp [i.isLt])
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ ↦ by simp [splitFinEquiv, i.isLt])).symm
      have ht_eq : ∀ (u₁ : Fin r → Fin m) (u₂ : Fin (L - r) → Fin m),
          tailDev (splitFinEquiv hrL (u₁, u₂)) = ∑ i : Fin (L - r), g (u₂ i) := fun u₁ u₂ ↦ by
        simp only [tailDev]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L ↦ i.val < r),
          Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2], zero_add]
        refine (Finset.sum_bij (fun i _ ↦ (⟨r + i.val, by omega⟩ : Fin L))
          (fun i _ ↦ by simp)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi ↦ ⟨⟨i.val - r, by have := (Finset.mem_filter.mp hi).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
          (fun i _ ↦ by
            have h : ¬ r + i.val < r := by omega
            simp only [splitFinEquiv, Equiv.coe_fn_mk, h, ↓reduceDIte, not_false_eq_true,
              ↓reduceIte]
            congr 2; apply Fin.ext; dsimp only; omega)).symm
      have hAr_map : Ar r = (Ar1 ×ˢ (Finset.univ : Finset (Fin (L - r) → Fin m))).map
          (splitFinEquiv hrL).toEmbedding := by
        ext u; simp only [Ar, Ar1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_product, Equiv.toEmbedding_apply, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(splitFinEquiv hrL).symm u, ⟨fun a ha ↦ ?_, ?_⟩,
            (splitFinEquiv hrL).apply_symm_apply u⟩
          · have heq := hp_eq ((splitFinEquiv hrL).symm u).1 ((splitFinEquiv hrL).symm u).2 a ha.le
            rw [(splitFinEquiv hrL).apply_symm_apply u] at heq; rw [← heq]; exact h1 a ha
          · have heq := hp_eq ((splitFinEquiv hrL).symm u).1 ((splitFinEquiv hrL).symm u).2 r le_rfl
            rw [(splitFinEquiv hrL).apply_symm_apply u] at heq
            simp only [Fin.isLt, ↓reduceIte] at heq; rw [← heq]; exact h2
        · rintro ⟨⟨u₁, u₂⟩, ⟨h1, h2⟩, rfl⟩
          refine ⟨fun a ha ↦ by rw [hp_eq u₁ u₂ a ha.le]; exact h1 a ha, ?_⟩
          rw [hp_eq u₁ u₂ r le_rfl]; simpa only [Fin.isLt, ↓reduceIte] using h2
      rw [hAr_map, Finset.sum_map, Finset.sum_product]
      refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
      have hfactor : ∑ u₂ : Fin (L - r) → Fin m,
          qWeight q (splitFinEquiv hrL (u₁, u₂)) *
            (partialDev q j r (splitFinEquiv hrL (u₁, u₂)) *
              tailDev (splitFinEquiv hrL (u₁, u₂))) =
          (qWeight q u₁ * ∑ i : Fin r, g (u₁ i)) *
            ∑ u₂ : Fin (L - r) → Fin m, qWeight q u₂ * ∑ i : Fin (L - r), g (u₂ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [qWeight_splitFinEquiv hrL, hp_eq u₁ u₂ r le_rfl, ht_eq u₁ u₂]
        simp only [Fin.isLt, ↓reduceIte]; ring
      simp only [Equiv.toEmbedding_apply]; rw [hfactor]
      have htail_zero : ∑ u₂ : Fin (L - r) → Fin m,
          qWeight q u₂ * ∑ i : Fin (L - r), g (u₂ i) = 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [sum_qWeight_mul_coord hq_sum g i, hg_mean]
      rw [htail_zero, mul_zero]
    have hsq_ge : ∀ u ∈ Ar r,
        qWeight q u * lam ^ 2 + 2 * (qWeight q u * (partialDev q j r u * tailDev u)) ≤
          qWeight q u * (partialDev q j L u) ^ 2 := fun u hu ↦ by
      have hsq : lam ^ 2 ≤ (partialDev q j r u) ^ 2 := by
        rw [← sq_abs (partialDev q j r u)]
        exact sq_le_sq' (by linarith [abs_nonneg (partialDev q j r u)])
          (Finset.mem_filter.mp hu).2.2
      have hqw := qWeight_nonneg hq_nn u
      rw [hsplit_dev u]; nlinarith [sq_nonneg (tailDev u)]
    calc
      lam ^ 2 * ∑ u ∈ Ar r, qWeight q u
          = ∑ u ∈ Ar r, (qWeight q u * lam ^ 2 +
              2 * (qWeight q u * (partialDev q j r u * tailDev u))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u ∈ Ar r, qWeight q u * (partialDev q j L u) ^ 2 := Finset.sum_le_sum hsq_ge
  have hvar : ∑ u : Fin L → Fin m, qWeight q u * (partialDev q j L u) ^ 2 ≤ (L : ℝ) * q j := by
    have hpd : ∀ u : Fin L → Fin m, partialDev q j L u = ∑ i : Fin L, g (u i) := fun u ↦
      Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
    simp_rw [hpd, sq, Finset.sum_mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    calc
      ∑ i₁ : Fin L, ∑ u : Fin L → Fin m, ∑ i₂ : Fin L, qWeight q u * (g (u i₁) * g (u i₂))
          = ∑ i₁ : Fin L, ∑ i₂ : Fin L, ∑ u : Fin L → Fin m,
              qWeight q u * (g (u i₁) * g (u i₂)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₁ : Fin L, ∑ u : Fin L → Fin m, qWeight q u * (g (u i₁) * g (u i₁)) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_eq_single i₁
              (fun i₂ _ hne ↦ by
                rw [sum_qWeight_mul_two_coords hq_sum g hne.symm, hg_mean, mul_zero])
              (fun h ↦ absurd (Finset.mem_univ i₁) h)
      _ ≤ ∑ _i₁ : Fin L, q j := by
            refine Finset.sum_le_sum fun i₁ _ ↦ ?_
            rw [sum_qWeight_mul_coord hq_sum (fun c ↦ g c * g c) i₁]
            have hexp : ∀ c : Fin m, q c * (g c * g c) =
                (if c = j then q c * (1 - 2 * q j) else 0) + q c * (q j) ^ 2 := fun c ↦ by
              by_cases h : c = j
              · subst h; simp only [g, ↓reduceIte]; ring
              · simp only [g, h, ↓reduceIte]; ring
            simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte, ← Finset.sum_mul, hq_sum, one_mul]
            nlinarith [hq_nn j]
      _ = (L : ℝ) * q j := by simp
  rw [le_div_iff₀ (sq_pos_of_pos hlam), mul_comm]
  calc
    lam ^ 2 * ∑ u ∈ A, qWeight q u
        = ∑ r ∈ Finset.range (L + 1), lam ^ 2 * ∑ u ∈ Ar r, qWeight q u := by
          rw [hA_eq, Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ ∑ r ∈ Finset.range (L + 1), ∑ u ∈ Ar r, qWeight q u * (partialDev q j L u) ^ 2 :=
          Finset.sum_le_sum hAr_bound
    _ = ∑ u ∈ A, qWeight q u * (partialDev q j L u) ^ 2 := by rw [hA_eq, Finset.sum_biUnion hdisj]
    _ ≤ ∑ u : Fin L → Fin m, qWeight q u * (partialDev q j L u) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ mul_nonneg (qWeight_nonneg hq_nn u) (sq_nonneg _)
    _ ≤ (L : ℝ) * q j := hvar

/-! ### Conditional deviation bound given the non-smaller-letter pattern -/

private noncomputable def letterStepVal {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (a : Fin k) : ℝ :=
  condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (if a < ℓ then (1 : ℝ) else 0) -
    (if a = ℓ then (1 : ℝ) else 0)

private lemma sum_letterStepVal_eq {k : ℕ} (p : Fin k → ℝ) {ℓ : Fin k} (hℓ : 0 < ℓ.val)
    (x : ℕ → Fin k) (t : ℕ) :
    ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i) =
      condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
        ((initSeg x t).count ℓ : ℝ) := by
  simp only [letterStepVal, Finset.sum_sub_distrib, ← Finset.mul_sum, lowCount_initSeg_eq_sum_ite,
    count_initSeg_eq_sum_ite]

private lemma card_fin_filter_lt (L r : ℕ) (hr : r ≤ L) :
    (Finset.univ.filter (fun a : Fin L ↦ a.val < r)).card = r := by
  have hbij : Finset.univ.filter (fun a : Fin L ↦ a.val < r) =
      (Finset.range r).attach.image
        (fun x ↦ (⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin L)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun h ↦ ⟨a.val, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by simpa [← hEq] using hx⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma cond_devMax_prob_ge_half {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) {t : ℕ} (ht : 1 ≤ t) (B : ℝ) :
    (1 / 2 : ℝ) *
      (bernoulliMeasure p).real
        {x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} ≤
      (bernoulliMeasure p).real
        ({x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} ∩
          {x | devMax p hℓ x t ≤ √(2 * (t : ℝ))}) := by
  let S_good : Finset (Fin t → Fin k) :=
    Finset.univ.filter fun w ↦ B * √(t : ℝ) ≤ ∑ i : Fin t, letterStepVal p hℓ (w i)
  let S_bound : Finset (Fin t → Fin k) :=
    Finset.univ.filter fun w ↦
      ∀ j : Fin ℓ.val, ∀ s ≤ t,
        |(((List.ofFn w).take s).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
          condProb p ℓ j * (lowCount ℓ ((List.ofFn w).take s) : ℝ)| ≤ √(2 * (t : ℝ))
  have hG_eq : {x : ℕ → Fin k | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} =
      {x | (fun i : Fin t ↦ x i) ∈ S_good} := by
    ext x
    simp only [S_good, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ letterStepVal p hℓ (x i))]
  have hH_eq : {x : ℕ → Fin k | devMax p hℓ x t ≤ √(2 * (t : ℝ))} =
      {x | (fun i : Fin t ↦ x i) ∈ S_bound} := by
    ext x
    have htake : ∀ s ≤ t, (List.ofFn (fun i : Fin t ↦ x i)).take s = initSeg x s := fun s hst ↦
      List.ext_getElem (by simp [Nat.min_eq_left hst]) fun i _ _ ↦ by simp [initSeg_def]
    simp only [S_bound, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, devMax]
    constructor
    · intro h j s hst
      rw [htake s hst]
      exact abs_sub_condProb_le_devMax p hℓ x hst j |>.trans h
    · intro h
      refine Finset.sup'_le _ _ fun j _ ↦ Finset.sup'_le _ _ fun s hs ↦ ?_
      have hst : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      rw [← htake s hst]; exact h j s hst
  have hGH_eq :
      ({x : ℕ → Fin k | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} ∩
        {x | devMax p hℓ x t ≤ √(2 * (t : ℝ))}) =
      {x | (fun i : Fin t ↦ x i) ∈ S_good ∩ S_bound} := by
    rw [hG_eq, hH_eq]; ext x; simp
  rw [hGH_eq, hG_eq, bernoulliMeasure_prefix_real_eq_sum hp S_good,
    bernoulliMeasure_prefix_real_eq_sum hp (S_good ∩ S_bound)]
  let sig : (Fin t → Fin k) → (Fin t → Option (Fin k)) :=
    fun w i ↦ if w i < ℓ then none else some (w i)
  let Tset : Finset (Fin t → Option (Fin k)) := S_good.image sig
  have hmaps1 : ∀ w ∈ S_good, sig w ∈ Tset := fun w hw ↦ Finset.mem_image_of_mem sig hw
  have hmaps2 : ∀ w ∈ S_good ∩ S_bound, sig w ∈ Tset := fun w hw ↦
    Finset.mem_image_of_mem sig (Finset.mem_inter.mp hw).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps1, ← Finset.sum_fiberwise_of_maps_to hmaps2,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun τ hτ ↦ ?_
  rcases Finset.mem_image.mp hτ with ⟨w0, hw0_good, hw0_sig⟩
  let I : Finset (Fin t) := Finset.univ.filter fun i ↦ τ i = none
  set L : ℕ := I.card
  let eIso : Fin L ≃o I := I.orderIsoOfFin rfl
  let e : Fin L → Fin t := fun m ↦ (eIso m).val
  have he_mem : ∀ m : Fin L, e m ∈ I := fun m ↦ (eIso m).2
  have he_mono : StrictMono e := fun _ _ h ↦ eIso.strictMono h
  let Wτ : ℝ := (lowProbSum p ℓ) ^ L * ∏ i ∈ Iᶜ, p ((τ i).getD ℓ)
  have hWτ_nn : 0 ≤ Wτ :=
    mul_nonneg (pow_nonneg (lowProbSum_pos hp hℓ).le L)
      (Finset.prod_nonneg fun i _ ↦ hp.nonneg _)
  let mkWord : (Fin L → Fin ℓ.val) → (Fin t → Fin k) := fun u i ↦
    if hi : i ∈ I then ⟨(u (eIso.symm ⟨i, hi⟩)).val, lt_trans (u _).isLt ℓ.isLt⟩
    else (τ i).getD ℓ
  have hmk_at_e : ∀ (u : Fin L → Fin ℓ.val) (m : Fin L),
      mkWord u (e m) = ⟨(u m).val, lt_trans (u m).isLt ℓ.isLt⟩ := fun u m ↦ by
    simp only [mkWord, he_mem m, ↓reduceDIte]
    have hsym : eIso.symm ⟨e m, he_mem m⟩ = m := eIso.symm_apply_apply m
    simp [hsym]
  have hmk_sig : ∀ u : Fin L → Fin ℓ.val, sig (mkWord u) = τ := by
    intro u; funext i
    by_cases hi : i ∈ I
    · have hτi : τ i = none := (Finset.mem_filter.mp hi).2
      have hlt : mkWord u i < ℓ := by simp only [mkWord, hi, ↓reduceDIte]; exact (u _).isLt
      simp [sig, hlt, hτi]
    · have hne : τ i ≠ none := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hτ0 : sig w0 i = τ i := congrFun hw0_sig i
      cases hτi : τ i with
      | none => exact absurd hτi hne
      | some c =>
        have hnotlt : ¬ c < ℓ := by
          simp only [sig] at hτ0; split_ifs at hτ0 with hlt
          · rw [hτi] at hτ0; simp at hτ0
          · rw [hτi] at hτ0; exact (Option.some.inj hτ0) ▸ hlt
        simp [sig, mkWord, hi, hτi, hnotlt]
  have hmk_good : ∀ u : Fin L → Fin ℓ.val, mkWord u ∈ S_good := by
    intro u
    have hval_eq : ∀ i : Fin t, letterStepVal p hℓ (mkWord u i) = letterStepVal p hℓ (w0 i) := by
      intro i
      have hs : sig (mkWord u) i = sig w0 i := by rw [hmk_sig u, hw0_sig]
      simp only [sig] at hs
      by_cases h1 : mkWord u i < ℓ
      · by_cases h2 : w0 i < ℓ
        · simp [letterStepVal, h1, h2, ne_of_lt h1, ne_of_lt h2]
        · simp [h1, h2] at hs
      · by_cases h2 : w0 i < ℓ
        · simp [h1, h2] at hs
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hs; rw [hs]
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hw0_good ⊢
    simpa [hval_eq] using hw0_good
  have hmk_weight : ∀ u : Fin L → Fin ℓ.val,
      wordWeight p (mkWord u) = Wτ * qWeight (condProb p ℓ) u := by
    intro u
    rw [wordWeight_def, ← Finset.prod_mul_prod_compl I (fun i ↦ p (mkWord u i))]
    have hprod_I : ∏ i ∈ I, p (mkWord u i) =
        (lowProbSum p ℓ) ^ L * qWeight (condProb p ℓ) u := by
      have hbij : ∏ i ∈ I, p (mkWord u i) = ∏ m : Fin L, p (mkWord u (e m)) :=
        (Finset.prod_bij (fun m _ ↦ e m) (fun m _ ↦ he_mem m)
          (fun _ _ _ _ h ↦ he_mono.injective h)
          (fun i hi ↦ ⟨eIso.symm ⟨i, hi⟩, Finset.mem_univ _,
            congrArg Subtype.val (eIso.apply_symm_apply ⟨i, hi⟩)⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hbij, qWeight, show (lowProbSum p ℓ) ^ L = ∏ _m : Fin L, lowProbSum p ℓ by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [hmk_at_e u m, condProb, mul_div_cancel₀ _ (lowProbSum_pos hp hℓ).ne']
    have hprod_Ic : ∏ i ∈ Iᶜ, p (mkWord u i) = ∏ i ∈ Iᶜ, p ((τ i).getD ℓ) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [mkWord, Finset.mem_compl.mp hi]
    rw [hprod_I, hprod_Ic]; ring
  have hmk_inj : Function.Injective mkWord := fun u₁ u₂ hEq ↦ by
    funext m
    have h := congrFun hEq (e m); rw [hmk_at_e u₁ m, hmk_at_e u₂ m] at h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hmk_surj : ∀ w, sig w = τ → ∃ u : Fin L → Fin ℓ.val, mkWord u = w := by
    intro w hw
    have hw_lt : ∀ m : Fin L, (w (e m)).val < ℓ.val := fun m ↦ by
      have h0 : sig w (e m) = none := by rw [hw]; exact (Finset.mem_filter.mp (he_mem m)).2
      simp only [sig] at h0; split_ifs at h0 with hlt; exact hlt
    refine ⟨fun m ↦ ⟨(w (e m)).val, hw_lt m⟩, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ I
    · have heq : e (eIso.symm ⟨i, hi⟩) = i := congrArg Subtype.val (eIso.apply_symm_apply ⟨i, hi⟩)
      have hval : (mkWord (fun m ↦ ⟨(w (e m)).val, hw_lt m⟩) (e (eIso.symm ⟨i, hi⟩))).val =
          (w (e (eIso.symm ⟨i, hi⟩))).val :=
        congrArg Fin.val (hmk_at_e (fun m ↦ ⟨(w (e m)).val, hw_lt m⟩) (eIso.symm ⟨i, hi⟩))
      rw [heq] at hval; exact Fin.ext hval
    · have hne : τ i ≠ none := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hsi : sig w i = τ i := congrFun hw i
      simp only [mkWord, hi, ↓reduceDIte]
      simp only [sig] at hsi; split_ifs at hsi with hlt
      · exact absurd hsi.symm hne
      · rw [← hsi]; rfl
  have hfiber_good : ∑ w ∈ S_good.filter (fun w ↦ sig w = τ), wordWeight p w = Wτ := by
    have hbij : ∑ w ∈ S_good.filter (fun w ↦ sig w = τ), wordWeight p w =
        ∑ u : Fin L → Fin ℓ.val, wordWeight p (mkWord u) :=
      (Finset.sum_bij (fun u _ ↦ mkWord u)
        (fun u _ ↦ Finset.mem_filter.mpr ⟨hmk_good u, hmk_sig u⟩)
        (fun _ _ _ _ h ↦ hmk_inj h)
        (fun w hw ↦ by
          rcases hmk_surj w (Finset.mem_filter.mp hw).2 with ⟨u, rfl⟩
          exact ⟨u, Finset.mem_univ u, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij]
    simp_rw [hmk_weight, ← Finset.mul_sum,
      sum_qWeight_eq_one (sum_condProb_eq_one hp hℓ), mul_one]
  let Ubad : Finset (Fin L → Fin ℓ.val) :=
    Finset.univ.filter fun u ↦
      ∃ j : Fin ℓ.val, ∃ r ≤ L, √(2 * (t : ℝ)) ≤ |partialDev (condProb p ℓ) j r u|
  have hmk_bound : ∀ u ∈ Ubadᶜ, mkWord u ∈ S_bound := by
    intro u hu
    have hnot : ∀ j : Fin ℓ.val, ∀ r ≤ L,
        |partialDev (condProb p ℓ) j r u| < √(2 * (t : ℝ)) := by
      have h := Finset.mem_compl.mp hu
      simp only [Ubad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_le] at h
      exact h
    simp only [S_bound, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j s hst
    let F : Finset (Fin L) := Finset.univ.filter fun a ↦ (e a).val < s
    set r : ℕ := F.card
    have hrL : r ≤ L := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin L)
    have hm_iff : ∀ m : Fin L, (e m).val < s ↔ m.val < r := fun m ↦ ⟨fun hm ↦ by
      have hsub : Finset.univ.filter (fun a : Fin L ↦ a.val < m.val + 1) ⊆ F := fun a ha ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt_of_le_of_lt
          (he_mono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp ha).2))) hm⟩
      have hle := Finset.card_le_card hsub
      rwa [card_fin_filter_lt L (m.val + 1) m.isLt] at hle,
      fun hmr ↦ by
      by_contra hge
      have hsub : F ⊆ Finset.univ.filter (fun a : Fin L ↦ a.val < m.val) := fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hma
        exact hge (lt_of_le_of_lt (he_mono.monotone (Fin.le_def.mpr (by omega)))
          (Finset.mem_filter.mp ha).2)
      have hle := Finset.card_le_card hsub
      rw [card_fin_filter_lt L m.val m.isLt.le] at hle
      exact absurd hmr (not_lt_of_ge hle)⟩
    have hcount_take : ∀ a : Fin ℓ.val,
        (((List.ofFn (mkWord u)).take s).count ⟨a.val, lt_trans a.isLt ℓ.isLt⟩ : ℝ) =
          ∑ m : Fin L, if m.val < r then if u m = a then (1 : ℝ) else 0 else 0 := by
      intro a
      let af : Fin k := ⟨a.val, lt_trans a.isLt ℓ.isLt⟩
      have hlist : ((List.ofFn (mkWord u)).take s).count af =
          (Finset.univ.filter fun m : Fin L ↦ m.val < r ∧ u m = a).card := by
        have h1 : (List.ofFn (mkWord u)).take s =
            List.ofFn (fun i : Fin s ↦ mkWord u ⟨i.val, lt_of_lt_of_le i.isLt hst⟩) :=
          List.ext_getElem (by simp [Nat.min_eq_left hst]) fun _ _ _ ↦ by simp
        rw [h1, List.count_ofFn]
        refine (Finset.card_bij
          (fun m hm ↦ (⟨(e m).val, (hm_iff m).mpr (Finset.mem_filter.mp hm).2.1⟩ : Fin s))
          (fun m hm ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            have heq : (⟨(e m).val, lt_of_lt_of_le ((hm_iff m).mpr hm.1) hst⟩ : Fin t) = e m :=
              Fin.ext rfl
            rw [heq, hmk_at_e u m, hm.2])
          (fun _ _ _ _ h ↦ he_mono.injective (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hiI : (⟨i.val, lt_of_lt_of_le i.isLt hst⟩ : Fin t) ∈ I := by
              have hlt : mkWord u ⟨i.val, lt_of_lt_of_le i.isLt hst⟩ < ℓ := by rw [hi]; exact a.isLt
              have hsn : sig (mkWord u) ⟨i.val, lt_of_lt_of_le i.isLt hst⟩ = none := by
                simp [sig, hlt]
              rw [hmk_sig u] at hsn
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsn⟩
            let m : Fin L := eIso.symm ⟨⟨i.val, lt_of_lt_of_le i.isLt hst⟩, hiI⟩
            have hem : e m = ⟨i.val, lt_of_lt_of_le i.isLt hst⟩ :=
              congrArg Subtype.val (eIso.apply_symm_apply _)
            refine ⟨m, Finset.mem_filter.mpr
              ⟨Finset.mem_univ m, (hm_iff m).mp (by rw [hem]; exact i.isLt), ?_⟩,
              Fin.ext (by simp [hem])⟩
            rw [← hem, hmk_at_e u m] at hi
            exact Fin.ext (by simpa [af] using congrArg Fin.val hi))).symm
      rw [hlist, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        by_cases hm : m.val < r <;> by_cases hua : u m = a <;> simp [hm, hua]
    have hlow_take : (lowCount ℓ ((List.ofFn (mkWord u)).take s) : ℝ) =
        ∑ m : Fin L, if m.val < r then (1 : ℝ) else 0 := by
      simp only [lowCount, Nat.cast_sum, hcount_take]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m.val < r <;> simp [hm]
    have hdev_eq :
        (((List.ofFn (mkWord u)).take s).count ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) -
          condProb p ℓ j * (lowCount ℓ ((List.ofFn (mkWord u)).take s) : ℝ) =
        partialDev (condProb p ℓ) j r u := by
      rw [hcount_take j, hlow_take, Finset.mul_sum, ← Finset.sum_sub_distrib, partialDev]
      exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m.val < r <;> simp [hm]
    rw [hdev_eq]; exact (hnot j r hrL).le
  have hUbad_le : ∑ u ∈ Ubad, qWeight (condProb p ℓ) u ≤ (1 / 2 : ℝ) := by
    have hlam : 0 < √(2 * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    let Bj : Fin ℓ.val → Finset (Fin L → Fin ℓ.val) := fun j ↦
      Finset.univ.filter fun u ↦ ∃ r ≤ L, √(2 * (t : ℝ)) ≤ |partialDev (condProb p ℓ) j r u|
    have hsub : Ubad ⊆ Finset.univ.biUnion Bj := fun u hu ↦ by
      rcases (Finset.mem_filter.mp hu).2 with ⟨j, r, hr, hge⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, r, hr, hge⟩⟩
    have hbiUnion : ∀ s : Finset (Fin ℓ.val),
        ∑ u ∈ s.biUnion Bj, qWeight (condProb p ℓ) u ≤
          ∑ j ∈ s, ∑ u ∈ Bj j, qWeight (condProb p ℓ) u := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hj]
        have hu := Finset.sum_union_inter (s₁ := Bj j) (s₂ := s.biUnion Bj)
          (f := qWeight (condProb p ℓ))
        have hnn : 0 ≤ ∑ u ∈ Bj j ∩ s.biUnion Bj, qWeight (condProb p ℓ) u :=
          Finset.sum_nonneg fun u _ ↦ qWeight_nonneg (condProb_nonneg hp hℓ) u
        linarith
    calc
      ∑ u ∈ Ubad, qWeight (condProb p ℓ) u
          ≤ ∑ u ∈ Finset.univ.biUnion Bj, qWeight (condProb p ℓ) u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
              qWeight_nonneg (condProb_nonneg hp hℓ) u
      _ ≤ ∑ j : Fin ℓ.val, ∑ u ∈ Bj j, qWeight (condProb p ℓ) u := hbiUnion Finset.univ
      _ ≤ ∑ j : Fin ℓ.val, (L : ℝ) * condProb p ℓ j / (√(2 * (t : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              kolmogorov_max_ineq_fin (condProb_nonneg hp hℓ) (sum_condProb_eq_one hp hℓ) j hlam
      _ = (L : ℝ) / (2 * (t : ℝ)) := by
            rw [Real.sq_sqrt (by positivity), ← Finset.sum_div, ← Finset.mul_sum,
              sum_condProb_eq_one hp hℓ, mul_one]
      _ ≤ (1 / 2 : ℝ) := by
            have hLt : (L : ℝ) ≤ (t : ℝ) := by
              exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin t) : L ≤ t)
            have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hUgood_ge : (1 / 2 : ℝ) ≤ ∑ u ∈ Ubadᶜ, qWeight (condProb p ℓ) u := by
    have h1 := sum_qWeight_eq_one (L := L) (sum_condProb_eq_one hp hℓ)
    rw [← Finset.sum_add_sum_compl Ubad (qWeight (condProb p ℓ))] at h1; linarith
  have hfiber_both : Wτ * ∑ u ∈ Ubadᶜ, qWeight (condProb p ℓ) u ≤
      ∑ w ∈ (S_good ∩ S_bound).filter (fun w ↦ sig w = τ), wordWeight p w := by
    have hmap_sub : Ubadᶜ.map ⟨mkWord, hmk_inj⟩ ⊆
        (S_good ∩ S_bound).filter (fun w ↦ sig w = τ) := fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hmk_good u, hmk_bound u hu⟩, hmk_sig u⟩
    calc
      Wτ * ∑ u ∈ Ubadᶜ, qWeight (condProb p ℓ) u
          = ∑ w ∈ Ubadᶜ.map ⟨mkWord, hmk_inj⟩, wordWeight p w := by
            rw [Finset.sum_map, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ (hmk_weight u).symm
      _ ≤ ∑ w ∈ (S_good ∩ S_bound).filter (fun w ↦ sig w = τ), wordWeight p w :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun w _ _ ↦ wordWeight_nonneg hp w
  rw [hfiber_good]; linarith [mul_le_mul_of_nonneg_left hUgood_ge hWτ_nn]

/-! ### Berry–Esseen, exchangeability, and higher-row disappearance -/

private lemma integral_bernoulliMeasure_eval {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    (i : ℕ) (f : Fin k → ℝ) :
    ∫ x, f (x i) ∂bernoulliMeasure p = ∑ a : Fin k, p a * f a := by
  have : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  have hmp : MeasurePreserving (Function.eval i) (bernoulliMeasure p)
      (bernoulliSingleMeasure p) := by
    rw [bernoulliMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) i
  have h1 : ∫ x, f (x i) ∂bernoulliMeasure p = ∫ a, f a ∂bernoulliSingleMeasure p := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable]
  rw [h1, MeasureTheory.integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Measure.real, bernoulliSingleMeasure_singleton, ENNReal.toReal_ofReal (hp.nonneg a),
      smul_eq_mul]

private lemma eventually_bernoulliMeasure_real_good_ge {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {ℓ : Fin k} (hℓ : 0 < ℓ.val) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ (bernoulliMeasure p).real
        {x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} := by
  have : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulliMeasure hp
  let P := bernoulliMeasure p
  let g : Fin k → ℝ := letterStepVal p hℓ
  let X : ℕ → (ℕ → Fin k) → ℝ := fun i x ↦ g (x i)
  have hmeas_g : Measurable g := measurable_of_finite g
  have hind : iIndepFun X P := by
    have hev : iIndepFun (fun i (x : ℕ → Fin k) ↦ x i) P := by
      rw [show P = Measure.infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) from
        bernoulliMeasure_def p]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    exact hev.comp (fun _ ↦ g) (fun _ ↦ hmeas_g)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦ by
    have hmp : ∀ n, MeasurePreserving (Function.eval n) P (bernoulliSingleMeasure p) := fun n ↦ by
      rw [show P = Measure.infinitePi (fun _ : ℕ ↦ bernoulliSingleMeasure p) from
        bernoulliMeasure_def p]
      exact measurePreserving_eval_infinitePi _ n
    exact ({ aemeasurable_fst := (measurable_pi_apply j).aemeasurable
             aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
             map_eq := by rw [(hmp j).map_eq, (hmp 0).map_eq] } :
      IdentDistrib (Function.eval j) (Function.eval 0) P P).comp hmeas_g
  have hg_bdd : ∀ a : Fin k, |g a| ≤ 1 := fun a ↦ by
    simp only [g, letterStepVal]
    by_cases h1 : a < ℓ
    · simp only [h1, ne_of_lt h1, ↓reduceIte, mul_one, sub_zero,
        abs_of_nonneg (condProb_nonneg hp hℓ _)]
      exact condProb_le_one hp hℓ _
    · by_cases h2 : a = ℓ <;> simp [h1, h2]
  have hint3 : Integrable (fun x ↦ |X 0 x| ^ 3) P :=
    (integrable_const (1 : ℝ)).mono'
      ((continuous_abs.pow 3).measurable.comp
        (hmeas_g.comp (measurable_pi_apply 0))).aestronglyMeasurable
      (ae_of_all P fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact pow_le_one₀ (abs_nonneg _) (hg_bdd (x 0)))
  have hmean_nn : 0 ≤ P[X 0] := by
    have hmean_eq : ∫ x, X 0 x ∂P = p ⟨ℓ.val - 1, by omega⟩ - p ℓ := by
      rw [integral_bernoulliMeasure_eval hp 0 g]
      simp only [g, letterStepVal, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin k, p a * (condProb p ℓ ⟨ℓ.val - 1, by omega⟩ *
          if a < ℓ then (1 : ℝ) else 0) = p ⟨ℓ.val - 1, by omega⟩ := by
        have hrew : ∑ a : Fin k, p a * (condProb p ℓ ⟨ℓ.val - 1, by omega⟩ *
            if a < ℓ then (1 : ℝ) else 0) =
            condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * ∑ a : Fin k, if a < ℓ then p a else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have hlow : ∑ a : Fin k, (if a < ℓ then p a else 0) = lowProbSum p ℓ := by
          rw [← Finset.sum_filter (p := fun a : Fin k ↦ a < ℓ), lowProbSum]
          symm
          refine Finset.sum_bij (fun j _ ↦ (⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : Fin k))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.lt_def.mpr (show (⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : Fin k).val < ℓ.val from
                j.isLt)⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun a ha ↦ ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hrew, hlow, condProb, div_mul_cancel₀ _ (lowProbSum_pos hp hℓ).ne']
      have h2 : ∑ a : Fin k, p a * (if a = ℓ then (1 : ℝ) else 0) = p ℓ := by
        have hEq : ∀ a : Fin k, p a * (if a = ℓ then (1 : ℝ) else 0) = if a = ℓ then p a else 0 :=
          fun a ↦ by split_ifs <;> ring
        simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
    rw [hmean_eq]
    linarith [hp.antitone (Fin.le_def.mpr
      (show (⟨ℓ.val - 1, by omega⟩ : Fin k).val ≤ ℓ.val by dsimp; omega))]
  have hvar_pos : 0 < Var[X 0; P] := by
    rw [variance_eq_integral
        (show AEMeasurable (X 0) P from (hmeas_g.comp (measurable_pi_apply 0)).aemeasurable),
      integral_bernoulliMeasure_eval hp 0 (fun a ↦ (g a - P[X 0]) ^ 2)]
    set a0 : Fin k := ⟨0, lt_trans hℓ ℓ.isLt⟩
    have ha0_lt : a0 < ℓ := Fin.lt_def.mpr hℓ
    have ha0_ne : a0 ≠ ℓ := ne_of_lt ha0_lt
    have hpair : p a0 * (g a0 - P[X 0]) ^ 2 + p ℓ * (g ℓ - P[X 0]) ^ 2 ≤
        ∑ a : Fin k, p a * (g a - P[X 0]) ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun a : Fin k ↦ p a * (g a - P[X 0]) ^ 2)
        (Finset.subset_univ ({a0, ℓ} : Finset (Fin k)))
        (fun a _ _ ↦ mul_nonneg (hp.nonneg a) (sq_nonneg _))
      rwa [Finset.sum_pair ha0_ne] at hsum
    have hne : g a0 ≠ g ℓ := by
      have hg0 : g a0 = condProb p ℓ ⟨ℓ.val - 1, by omega⟩ := by
        simp [g, letterStepVal, ha0_lt, ha0_ne]
      have hgℓ : g ℓ = -1 := by simp [g, letterStepVal]
      rw [hg0, hgℓ]; linarith [condProb_pos hp hℓ ⟨ℓ.val - 1, by omega⟩]
    have hpos_pair : 0 < p a0 * (g a0 - P[X 0]) ^ 2 + p ℓ * (g ℓ - P[X 0]) ^ 2 := by
      by_cases hc : g a0 = P[X 0]
      · have hne2 : g ℓ - P[X 0] ≠ 0 := fun h ↦ hne (hc.trans (sub_eq_zero.mp h).symm)
        linarith [mul_nonneg (hp.nonneg a0) (sq_nonneg (g a0 - P[X 0])),
          mul_pos (hp.pos ℓ) (sq_pos_of_ne_zero hne2)]
      · linarith [mul_pos (hp.pos a0) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)),
          mul_nonneg (hp.nonneg ℓ) (sq_nonneg (g ℓ - P[X 0]))]
    exact lt_of_lt_of_le hpos_pair hpair
  set σ : ℝ := √Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  set c : ℝ := B / σ
  set δ : ℝ := (1 - cdf (gaussianReal 0 1) c) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 (v := 1) (by norm_num) c]
  set C_BE : ℝ := 27 * (∫ x, |X 0 x - P[X 0]| ^ 3 ∂P) / σ ^ 3
  have hev_small : ∀ᶠ t : ℕ in atTop, C_BE / √(t : ℝ) ≤ δ :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (ge_mem_nhds hδ_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [hev_small, eventually_ge_atTop 1] with t ht_small ht1
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar_pos ht1
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |P.real {ω | (σ * √(t : ℝ))⁻¹ * ∑ j ∈ Finset.range t, (X j ω - P[X 0]) ≤ y} -
        cdf (gaussianReal 0 1) y|) := ⟨2, by
    rintro _ ⟨y, rfl⟩; rw [abs_le]
    set sy : Set (ℕ → Fin k) :=
      {ω | (σ * √(t : ℝ))⁻¹ * ∑ j ∈ Finset.range t, (X j ω - P[X 0]) ≤ y}
    have hle1 : P.real sy ≤ 1 :=
      (measureReal_mono (Set.subset_univ sy)).trans_eq (by simp [Measure.real])
    constructor <;> linarith [measureReal_nonneg (μ := P) (s := sy), hle1,
      cdf_nonneg (gaussianReal 0 1) y, cdf_le_one (gaussianReal 0 1) y]⟩
  have hbe_c : |P.real {ω | (σ * √(t : ℝ))⁻¹ * ∑ j ∈ Finset.range t, (X j ω - P[X 0]) ≤ c} -
      cdf (gaussianReal 0 1) c| ≤ C_BE / √(t : ℝ) := by
    simpa [C_BE, σ, div_div] using (le_csSup hbdd ⟨c, rfl⟩).trans hbe
  have hsub : {x : ℕ → Fin k | ∑ i ∈ Finset.range t, X i x < B * √(t : ℝ)} ⊆
      {x : ℕ → Fin k | (σ * √(t : ℝ))⁻¹ * ∑ j ∈ Finset.range t, (X j x - P[X 0]) ≤ c} := by
    intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
    have hden_pos : 0 < σ * √(t : ℝ) :=
      mul_pos hσ_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t)))
    rw [inv_mul_le_iff₀ hden_pos]
    have hsum_le : ∑ j ∈ Finset.range t, (X j x - P[X 0]) ≤ ∑ j ∈ Finset.range t, X j x :=
      Finset.sum_le_sum fun _ _ ↦ by linarith
    have hc_eq : σ * √(t : ℝ) * c = B * √(t : ℝ) := by simp only [c]; field_simp [hσ_pos.ne']
    linarith
  have hmeas_lt : MeasurableSet {x : ℕ → Fin k | ∑ i ∈ Finset.range t, X i x < B * √(t : ℝ)} :=
    measurableSet_lt (Finset.measurable_sum (Finset.range t) fun i _ ↦
      hmeas_g.comp (measurable_pi_apply i)) measurable_const
  have hcompl_real : P.real {x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, X i x} =
      1 - P.real {x | ∑ i ∈ Finset.range t, X i x < B * √(t : ℝ)} := by
    rw [show {x : ℕ → Fin k | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, X i x} =
      {x : ℕ → Fin k | ∑ i ∈ Finset.range t, X i x < B * √(t : ℝ)}ᶜ by ext x; simp [not_lt],
      probReal_compl_eq_one_sub hmeas_lt]
  have hδ_def : δ = (1 - cdf (gaussianReal 0 1) c) / 2 := rfl
  change δ ≤ P.real {x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, X i x}
  linarith [(abs_le.mp hbe_c).2, measureReal_mono (μ := P) hsub]

private lemma measurable_devMax {k : ℕ} (p : Fin k → ℝ) (hp : IsMonotoneProbVec p)
    {ℓ : Fin k} (hℓ : 0 < ℓ.val) (t : ℕ) : Measurable (fun x : ℕ → Fin k ↦ devMax p hℓ x t) := by
  let g : (Fin t → Fin k) → ℝ := fun w ↦
    devMax p hℓ (fun i ↦ if h : i < t then w ⟨i, h⟩ else ⟨0, hp.pos_k⟩) t
  rw [show (fun x : ℕ → Fin k ↦ devMax p hℓ x t) = g ∘ (fun x (i : Fin t) ↦ x i.val) from
    funext fun x ↦ by
      simp only [Function.comp_apply, g, devMax]
      refine Finset.sup'_congr _ rfl fun j _ ↦ Finset.sup'_congr _ rfl fun s hs ↦ ?_
      rw [show initSeg (fun i ↦ if h : i < t then x i else ⟨0, hp.pos_k⟩) s = initSeg x s from
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp [lt_of_lt_of_le (by simpa using hi) (Nat.le_of_lt_succ (Finset.mem_range.mp hs))]]]
  exact (measurable_of_finite g).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)

private lemma measurableSet_exchangeable_unbounded {k : ℕ} (p : Fin k → ℝ)
    (hp : IsMonotoneProbVec p) {ℓ : Fin k} (hℓ : 0 < ℓ.val) (r : ℕ) :
    MeasurableSet[TauCeti.Probability.exchangeableSigma (Fin k)]
      {x : ℕ → Fin k | ∀ K : ℕ, ∃ t : ℕ,
        (K : ℝ) ≤ condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
          ((initSeg x t).count ℓ : ℝ) - (2 * (3 : ℝ) ^ r - 1) * devMax p hℓ x t} := by
  let f : ℕ → (ℕ → Fin k) → ℝ := fun t x ↦
    condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
      ((initSeg x t).count ℓ : ℝ) - (2 * (3 : ℝ) ^ r - 1) * devMax p hℓ x t
  let E : Set (ℕ → Fin k) := {x | ∀ K : ℕ, ∃ t : ℕ, (K : ℝ) ≤ f t x}
  have hmeas_f : ∀ t : ℕ, Measurable (f t) := fun t ↦ by
    have h1 : Measurable (fun x : ℕ → Fin k ↦ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)) :=
      Finset.measurable_sum (Finset.range t) fun i _ ↦
        (measurable_of_finite (letterStepVal p hℓ)).comp (measurable_pi_apply i)
    rw [show f t = fun x ↦ (∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)) -
        (2 * (3 : ℝ) ^ r - 1) * devMax p hℓ x t from
      funext fun x ↦ by dsimp only [f]; rw [sum_letterStepVal_eq]]
    exact h1.sub (measurable_const.mul (measurable_devMax p hp hℓ t))
  have hmeas_E : MeasurableSet E := by
    rw [show E = ⋂ K : ℕ, ⋃ t : ℕ, {x | (K : ℝ) ≤ f t x} by ext x; simp [E]]
    exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun t ↦
      measurableSet_le measurable_const (hmeas_f t)
  refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex hmeas_E ?_
  have hinv_sub : ∀ (π : Equiv.Perm ℕ), (MulAction.fixedBy ℕ π)ᶜ.Finite →
      ∀ x ∈ E, TauCeti.Probability.permReindex π x ∈ E := by
    intro π hπ x hx K
    set S : Finset ℕ := hπ.toFinset
    set n : ℕ := S.sup id + 1
    have hfix : ∀ i ≥ n, π i = i := fun i hi ↦ by
      by_contra hne
      have himem : i ∈ S := hπ.mem_toFinset.mpr fun hfix_i ↦ hne hfix_i
      have := Finset.le_sup (f := id) himem; simp only [id_eq] at this; omega
    have hperm_lt : ∀ i < n, π i < n := fun i hi ↦ by
      by_contra hge
      have : π i = i := π.injective (hfix (π i) (not_lt.mp hge)); omega
    have hseg_perm : ∀ t ≥ n, (initSeg (TauCeti.Probability.permReindex π x) t).Perm
        (initSeg x t) := fun t ht ↦ by
      have hπ_lt : ∀ i < t, π i < t := fun i hi ↦ by
        by_cases hin : i < n
        · exact lt_of_lt_of_le (hperm_lt i hin) ht
        · rw [hfix i (not_lt.mp hin)]; exact hi
      have hπinv_lt : ∀ j < t, π.symm j < t := fun j hj ↦ by
        by_cases hjn : j < n
        · by_contra hge
          have h1 := hfix (π.symm j) (le_trans ht (not_lt.mp hge))
          rw [Equiv.apply_symm_apply] at h1; omega
        · have : π.symm j = j :=
            π.injective (by rw [Equiv.apply_symm_apply, hfix j (not_lt.mp hjn)])
          omega
      rw [List.perm_iff_count]; intro a; simp only [initSeg_def, List.count_ofFn]
      refine Finset.card_bij (fun i _ ↦ (⟨π i.val, hπ_lt i.val i.isLt⟩ : Fin t))
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa [TauCeti.Probability.permReindex_apply] using hi)
        (fun _ _ _ _ h ↦ Fin.ext (π.injective (congrArg Fin.val h)))
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨π.symm j.val, hπinv_lt j.val j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (Equiv.apply_symm_apply π j.val)⟩
          simpa [TauCeti.Probability.permReindex_apply, Equiv.apply_symm_apply] using hj)
    have hdev_le : ∀ t ≥ n, devMax p hℓ (TauCeti.Probability.permReindex π x) t ≤
        devMax p hℓ x t + (n : ℝ) := fun t ht ↦ by
      rw [devMax]
      refine Finset.sup'_le _ _ fun j _ ↦ Finset.sup'_le _ _ fun s hs ↦ ?_
      have hst : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      by_cases hsn : n ≤ s
      · have hp_s := hseg_perm s hsn
        have hlow_eq : lowCount ℓ (initSeg (TauCeti.Probability.permReindex π x) s) =
            lowCount ℓ (initSeg x s) := Finset.sum_congr rfl fun _ _ ↦ hp_s.count_eq _
        rw [hp_s.count_eq _, hlow_eq]; linarith [abs_sub_condProb_le_devMax p hℓ x hst j]
      · have hc_le : ((initSeg (TauCeti.Probability.permReindex π x) s).count
            ⟨j.val, lt_trans j.isLt ℓ.isLt⟩ : ℝ) ≤ (s : ℝ) := by
          have := List.count_le_length (l := initSeg (TauCeti.Probability.permReindex π x) s)
            (a := ⟨j.val, lt_trans j.isLt ℓ.isLt⟩)
          rw [length_initSeg] at this; exact_mod_cast this
        have hlow_le : condProb p ℓ j *
            (lowCount ℓ (initSeg (TauCeti.Probability.permReindex π x) s) : ℝ) ≤ (s : ℝ) := by
          have h1 : (lowCount ℓ (initSeg (TauCeti.Probability.permReindex π x) s) : ℝ) ≤
              (s : ℝ) := by
            have := lowCount_le_length ℓ (initSeg (TauCeti.Probability.permReindex π x) s)
            rw [length_initSeg] at this; exact_mod_cast this
          exact (mul_le_mul (condProb_le_one hp hℓ j) h1 (Nat.cast_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        have hsnR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_le.mp hsn).le
        rw [abs_le]
        constructor <;> linarith [devMax_nonneg p hℓ x t,
          Nat.cast_nonneg (α := ℝ) ((initSeg (TauCeti.Probability.permReindex π x) s).count
            ⟨j.val, lt_trans j.isLt ℓ.isLt⟩),
          mul_nonneg (condProb_nonneg hp hℓ j) (Nat.cast_nonneg (α := ℝ)
            (lowCount ℓ (initSeg (TauCeti.Probability.permReindex π x) s)))]
    obtain ⟨K', hK'⟩ : ∃ K' : ℕ, max (n : ℝ) ((K : ℝ) + (2 * (3 : ℝ) ^ r - 1) * (n : ℝ)) ≤
        (K' : ℝ) := exists_nat_ge _
    rcases hx K' with ⟨t, ht⟩
    have ht_ge : n ≤ t := by
      by_contra hlt; push Not at hlt
      have htnR : (t : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      linarith [driftScore_le_t hp hℓ r x t,
        le_max_left (n : ℝ) ((K : ℝ) + (2 * (3 : ℝ) ^ r - 1) * (n : ℝ))]
    refine ⟨t, ?_⟩
    have hp_t := hseg_perm t ht_ge
    have hlow_eq : lowCount ℓ (initSeg (TauCeti.Probability.permReindex π x) t) =
        lowCount ℓ (initSeg x t) := Finset.sum_congr rfl fun _ _ ↦ hp_t.count_eq _
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    dsimp only [f] at ht ⊢; rw [hp_t.count_eq ℓ, hlow_eq]
    nlinarith [hdev_le t ht_ge,
      le_max_right (n : ℝ) ((K : ℝ) + (2 * (3 : ℝ) ^ r - 1) * (n : ℝ))]
  intro π hπ; ext x; simp only [Set.mem_preimage]
  refine ⟨fun hx ↦ ?_, hinv_sub π hπ x⟩
  have hπinv : (MulAction.fixedBy ℕ π⁻¹)ᶜ.Finite := by
    rw [show (MulAction.fixedBy ℕ π⁻¹)ᶜ = (MulAction.fixedBy ℕ π)ᶜ by
      ext i; simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def]
      exact ⟨fun h h1 ↦ h (by conv_lhs => rw [← h1]; exact Equiv.symm_apply_apply π i),
        fun h h1 ↦ h (by conv_lhs => rw [← h1]; exact Equiv.apply_symm_apply π i)⟩]
    exact hπ
  have h2 := hinv_sub π⁻¹ hπinv (TauCeti.Probability.permReindex π x) hx
  rwa [show TauCeti.Probability.permReindex π⁻¹ (TauCeti.Probability.permReindex π x) = x from
    funext fun i ↦ by simp [TauCeti.Probability.permReindex_apply]] at h2

/-- **Higher-row disappearance theorem**: For a monotone probability vector `p` on `Fin k`, every
row `r : ℕ`, every letter `ℓ : Fin k` with `r < ℓ.val`, and every starting index `q : ℕ`, almost
surely there exists `N ≥ q` such that `ℓ` disappears from row `r` of `P([x]_N)`. -/
theorem ae_exists_rowCount_eq_zero {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {r : ℕ} {ℓ : Fin k} (hrℓ : r < ℓ.val) (q : ℕ) :
    ∀ᵐ x ∂bernoulliMeasure p, ∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0 := by
  have hℓ : 0 < ℓ.val := by omega
  have : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulliMeasure hp
  let E : Set (ℕ → Fin k) :=
    {x | ∀ K : ℕ, ∃ t : ℕ,
      (K : ℝ) ≤ condProb p ℓ ⟨ℓ.val - 1, by omega⟩ * (lowCount ℓ (initSeg x t) : ℝ) -
        ((initSeg x t).count ℓ : ℝ) - (2 * (3 : ℝ) ^ r - 1) * devMax p hℓ x t}
  have hE_exch : MeasurableSet[TauCeti.Probability.exchangeableSigma (Fin k)] E :=
    measurableSet_exchangeable_unbounded p hp hℓ r
  let B : ℝ := (2 * (3 : ℝ) ^ r - 1) * √2 + 1
  rcases eventually_bernoulliMeasure_real_good_ge hp hℓ B with ⟨δ, hδ_pos, hev⟩
  rcases eventually_atTop.mp hev with ⟨T0, hT0⟩
  let GH : ℕ → Set (ℕ → Fin k) := fun t ↦
    {x | B * √(t : ℝ) ≤ ∑ i ∈ Finset.range t, letterStepVal p hℓ (x i)} ∩
      {x | devMax p hℓ x t ≤ √(2 * (t : ℝ))}
  have hGH_meas : ∀ t : ℕ, MeasurableSet (GH t) := fun t ↦
    (measurableSet_le measurable_const
      (Finset.measurable_sum (Finset.range t) fun i _ ↦
        (measurable_of_finite (letterStepVal p hℓ)).comp (measurable_pi_apply i))).inter
    (measurableSet_le (measurable_devMax p hp hℓ t) measurable_const)
  let U : ℕ → Set (ℕ → Fin k) := fun N ↦ ⋃ t : ℕ, ⋃ (_ : N ≤ t), GH t
  have hU_meas : ∀ N, MeasurableSet (U N) := fun N ↦
    MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ hGH_meas t
  have hU_anti : Antitone U := fun _ _ hN _ hx ↦ by
    simp only [U, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨t, ht, hx⟩; exact ⟨t, le_trans hN ht, hx⟩
  have hU_sub_E : (⋂ N : ℕ, U N) ⊆ E := fun x hx K ↦ by
    have hxK := Set.mem_iInter.mp hx (K * K)
    simp only [U, Set.mem_iUnion] at hxK
    rcases hxK with ⟨t, ht, hx1, hx2⟩
    refine ⟨t, ?_⟩
    simp only [Set.mem_ofPred_eq] at hx1 hx2
    rw [sum_letterStepVal_eq] at hx1
    have hsqrt_mul : √(2 * (t : ℝ)) = √2 * √(t : ℝ) := Real.sqrt_mul (by norm_num) (t : ℝ)
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hK_le : (K : ℝ) ≤ √(t : ℝ) := by
      have hsq : (K : ℝ) ^ 2 ≤ (t : ℝ) := by
        have : ((K * K : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        simpa [sq] using this
      exact (Real.sqrt_sq (Nat.cast_nonneg K)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    rw [hsqrt_mul] at hx2; nlinarith
  have hU_ge : ∀ N : ℕ, ENNReal.ofReal (δ / 2) ≤ bernoulliMeasure p (U N) := fun N ↦ by
    set t := max N (max T0 1)
    have hsub : GH t ⊆ U N := fun _ hx ↦
      Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨le_max_left _ _, hx⟩⟩
    have hreal : δ / 2 ≤ (bernoulliMeasure p).real (GH t) := by
      have h1 := cond_devMax_prob_ge_half hp hℓ (t := t)
        (le_trans (le_max_right T0 1) (le_max_right N (max T0 1))) B
      have h2 := hT0 t (le_trans (le_max_left T0 1) (le_max_right N (max T0 1)))
      linarith
    calc
      ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal ((bernoulliMeasure p).real (GH t)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = bernoulliMeasure p (GH t) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ bernoulliMeasure p (U N) := measure_mono hsub
  have hE_pos : 0 < bernoulliMeasure p E := by
    have hiInf : bernoulliMeasure p (⋂ N : ℕ, U N) = ⨅ N : ℕ, bernoulliMeasure p (U N) := by
      rw [measure_iInter_eq_iInf_measure_iInter_le (fun N ↦ (hU_meas N).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      congr 1; funext N
      rw [show (⋂ j ≤ N, U j) = U N by
        ext x; simp only [Set.mem_iInter]
        exact ⟨fun h ↦ h N le_rfl, fun hx j hj ↦ hU_anti hj hx⟩]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith))
      ((hiInf.symm ▸ le_iInf hU_ge).trans (measure_mono hU_sub_E))
  let Pprob : ProbabilityMeasure (Fin k) :=
    ⟨bernoulliSingleMeasure p, isProbabilityMeasure_bernoulliSingleMeasure hp⟩
  have hzero_one : bernoulliMeasure p E = 0 ∨ bernoulliMeasure p E = 1 := by
    rw [bernoulliMeasure_def]
    exact TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi Pprob hE_exch
  have hE_compl : bernoulliMeasure p Eᶜ = 0 := by
    rw [prob_compl_eq_one_sub (TauCeti.Probability.exchangeableSigma_le _ hE_exch),
      hzero_one.resolve_left hE_pos.ne', tsub_self]
  have hae_E : ∀ᵐ x ∂bernoulliMeasure p, x ∈ E := by
    rw [ae_iff]; simpa [Set.compl_def] using hE_compl
  filter_upwards [hae_E] with x hx
  exact exists_rowCount_eq_zero_of_unbounded hp hrℓ hx q

/-! ### The canonical conull flushing set `flushingSet` -/

/-- Canonical flushing set `Ω_flush` on `ℕ → Fin k`: infinite words for which every letter
`ℓ` with `r < ℓ.val` disappears from row `r` of `P([x]_N)` after every index `q`, and every
letter `a : Fin k` occurs after every index `q`. -/
def flushingSet (k : ℕ) : Set (ℕ → Fin k) :=
  {x | (∀ r < k, ∀ ℓ : Fin k, r < ℓ.val → ∀ q, ∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0) ∧
    (∀ a : Fin k, ∀ q, ∃ N ≥ q, x N = a)}

/-- Membership characterization for `flushingSet k`. -/
@[simp]
lemma mem_flushingSet_iff {k : ℕ} {x : ℕ → Fin k} :
    x ∈ flushingSet k ↔
      (∀ r < k, ∀ ℓ : Fin k, r < ℓ.val → ∀ q, ∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0) ∧
      (∀ a : Fin k, ∀ q, ∃ N ≥ q, x N = a) := Iff.rfl

/-- Measurability of `flushingSet k`. -/
theorem measurableSet_flushingSet (k : ℕ) : MeasurableSet (flushingSet k) := by
  have hmeas_rc : ∀ (r : ℕ) (ℓ : Fin k) (N : ℕ),
      MeasurableSet {x : ℕ → Fin k | rowCount r ℓ (initSeg x N) = 0} := fun r ℓ N ↦ by
    let g : (Fin N → Fin k) → ℕ := fun w ↦ rowCount r ℓ (List.ofFn w)
    rw [show {x : ℕ → Fin k | rowCount r ℓ (initSeg x N) = 0} =
      (g ∘ fun x (i : Fin N) ↦ x i) ⁻¹' {0} by ext x; simp [g, initSeg_def]]
    exact ((measurable_of_finite g).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)) (measurableSet_singleton 0)
  rw [show flushingSet k =
      (⋂ r : ℕ, ⋂ (_ : r < k), ⋂ ℓ : Fin k, ⋂ (_ : r < ℓ.val), ⋂ q : ℕ,
        ⋃ N : ℕ, ⋃ (_ : q ≤ N), {x : ℕ → Fin k | rowCount r ℓ (initSeg x N) = 0}) ∩
      (⋂ a : Fin k, ⋂ q : ℕ, ⋃ N : ℕ, ⋃ (_ : q ≤ N), {x : ℕ → Fin k | x N = a}) by
    ext x; simp [flushingSet]]
  refine (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iUnion fun _ ↦ hmeas_rc r ℓ N).inter
    (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun _ ↦
        show MeasurableSet ((fun x : ℕ → Fin k ↦ x N) ⁻¹' {a}) from
          measurable_pi_apply N (measurableSet_singleton a))

private lemma ae_exists_letter_eq {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    (a : Fin k) (q : ℕ) : ∀ᵐ x ∂bernoulliMeasure p, ∃ N ≥ q, x N = a := by
  have : IsProbabilityMeasure (bernoulliSingleMeasure p) :=
    isProbabilityMeasure_bernoulliSingleMeasure hp
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulliMeasure hp
  rw [ae_iff]; set Bad : Set (ℕ → Fin k) := {x | ¬ ∃ N ≥ q, x N = a}
  have hr0 : 0 ≤ 1 - p a := by linarith [hp.le_one a]
  have hr1 : 1 - p a < 1 := by linarith [hp.pos a]
  have hle_pow : ∀ t : ℕ, bernoulliMeasure p Bad ≤ ENNReal.ofReal ((1 - p a) ^ t) := fun t ↦ by
    have hsub : Bad ⊆ (Finset.Ico q (q + t) : Set ℕ).pi (fun _ ↦ ({a} : Set (Fin k))ᶜ) := by
      intro x hx i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi
      exact fun hEq ↦ hx ⟨i, hi.1, hEq⟩
    calc
      bernoulliMeasure p Bad
          ≤ bernoulliMeasure p
              ((Finset.Ico q (q + t) : Set ℕ).pi (fun _ ↦ ({a} : Set (Fin k))ᶜ)) :=
            measure_mono hsub
      _ = ∏ _i ∈ Finset.Ico q (q + t), bernoulliSingleMeasure p ({a}ᶜ) := by
            rw [bernoulliMeasure_def]
            exact Measure.infinitePi_pi (fun _ : ℕ ↦ bernoulliSingleMeasure p)
              fun _ _ ↦ (measurableSet_singleton a).compl
      _ = ENNReal.ofReal ((1 - p a) ^ t) := by
            have hc : bernoulliSingleMeasure p ({a}ᶜ) = ENNReal.ofReal (1 - p a) := by
              rw [prob_compl_eq_one_sub (measurableSet_singleton a),
                bernoulliSingleMeasure_singleton, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_sub 1 (hp.nonneg a)]
            simp [hc, ENNReal.ofReal_pow hr0]
  have htend : Tendsto (fun t : ℕ ↦ ENNReal.ofReal ((1 - p a) ^ t)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  exact le_antisymm (ge_of_tendsto' htend hle_pow) bot_le

/-- The canonical flushing set `flushingSet k` has full Bernoulli measure (`bernoulliMeasure p`
assigns measure `0` to its complement). -/
theorem bernoulliMeasure_flushingSet_compl {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    bernoulliMeasure p (flushingSet k)ᶜ = 0 := by
  have hae1 : ∀ᵐ x ∂bernoulliMeasure p,
      ∀ r < k, ∀ ℓ : Fin k, r < ℓ.val → ∀ q, ∃ N ≥ q, rowCount r ℓ (initSeg x N) = 0 := by
    rw [ae_all_iff]; intro r; by_cases hr : r < k
    · simp only [hr, true_implies]; rw [ae_all_iff]; intro ℓ; by_cases hrℓ : r < ℓ.val
      · simp only [hrℓ, true_implies]; rw [ae_all_iff]; exact ae_exists_rowCount_eq_zero hp hrℓ
      · simp [hrℓ]
    · simp [hr]
  have hae2 : ∀ᵐ x ∂bernoulliMeasure p, ∀ a : Fin k, ∀ q, ∃ N ≥ q, x N = a := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; exact ae_exists_letter_eq hp a
  have hae : ∀ᵐ x ∂bernoulliMeasure p, x ∈ flushingSet k := by
    filter_upwards [hae1, hae2] with x hx1 hx2; exact ⟨hx1, hx2⟩
  rw [ae_iff] at hae; simpa [Set.compl_def] using hae

end Papers.arxiv_2101_06080
