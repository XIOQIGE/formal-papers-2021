module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11813.Definitions

import PaperLib.NumberTheory.Discrepancy.Sequence
import PaperLib.NumberTheory.Equidistribution.Discrepancy
import Mathlib.Algebra.Order.Chebyshev

/-!
# Equidistribution, Small Scales, and Parameter Monotonicity for Weak Pair Correlations

This module formalizes the core structural theorems relating weak Poissonian pair correlations
($\beta$-PPC) to equidistribution modulo $1$, small-scale sufficiency for $\beta < 1$, and
monotonicity in the scaling exponent $\beta \in [0, 1]$:

1. **Equivalence of $0$-PPC and equidistribution modulo $1$**:
   `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_isEquidistributedModOne` proves that a real
   sequence has $0$-PPC if and only if it is equidistributed modulo $1$.
2. **Large-scale PPC implies equidistribution**:
   `Papers.arxiv_2112_11813.limsup_localCountSqIntegral_one_le`,
   `Papers.arxiv_2112_11813.isEquidistributedModOne_of_tendsto_pairCorr_ge`, and
   `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasPPC` establish that convergence
   $R_2(1; s, N) \to 2s$ for all $s \ge s_0$ (for some $s_0 > 0$), and in particular classical
   PPC, implies equidistribution modulo $1$.
3. **Small-scale sufficiency for $0 \le \beta < 1$**:
   `Papers.arxiv_2112_11813.hasBetaPPC_of_small_scales` proves that if $0 \le \beta < 1$ and
   $R_2(\beta; s, N) \to 2s$ for all $0 < s < s_0$ (for some $s_0 > 0$), then the sequence has
   $\beta$-PPC.
4. **Monotonicity in the parameter $\beta$**:
   `Papers.arxiv_2112_11813.hasBetaPPC_of_lt` proves that $\beta$-PPC implies $\alpha$-PPC
   whenever $0 \le \alpha < \beta \le 1$, and
   `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasBetaPPC` deduces equidistribution
   modulo $1$ from $\beta$-PPC for every $0 \le \beta \le 1$.

## Main declarations

- **Counting and local-integral lower bounds**:
  `Papers.arxiv_2112_11813.div_card_near_point_sq_le_pairCorr_add`,
  `Papers.arxiv_2112_11813.integral_localCountFun_Icc_zero_ge`,
  `Papers.arxiv_2112_11813.integral_localCountFun_Icc_one_ge`,
  `Papers.arxiv_2112_11813.split_cauchy_schwarz_localCountSqIntegral`.
- **Equidistribution and $0$-PPC**:
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_isEquidistributedModOne`.
- **Large-scale PPC and equidistribution**:
  `Papers.arxiv_2112_11813.limsup_localCountSqIntegral_one_le`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_tendsto_pairCorr_ge`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasPPC`.
- **Small-scale sufficiency and parameter monotonicity**:
  `Papers.arxiv_2112_11813.hasBetaPPC_of_small_scales`,
  `Papers.arxiv_2112_11813.hasBetaPPC_of_lt`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasBetaPPC`.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`):

- Section 1.1 and Section 3:
  `Papers.arxiv_2112_11813.div_card_near_point_sq_le_pairCorr_add`,
  `Papers.arxiv_2112_11813.integral_localCountFun_Icc_zero_ge`,
  `Papers.arxiv_2112_11813.integral_localCountFun_Icc_one_ge`,
  `Papers.arxiv_2112_11813.split_cauchy_schwarz_localCountSqIntegral`,
  `Papers.arxiv_2112_11813.hasBetaPPC_zero_iff_isEquidistributedModOne`.
- Remark after Section 3:
  `Papers.arxiv_2112_11813.limsup_localCountSqIntegral_one_le`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_tendsto_pairCorr_ge`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasPPC`.
- Section 1.1 and Section 4: `Papers.arxiv_2112_11813.hasBetaPPC_of_small_scales`.
- Section 1.1 and Section 6:
  `Papers.arxiv_2112_11813.hasBetaPPC_of_lt`,
  `Papers.arxiv_2112_11813.isEquidistributedModOne_of_hasBetaPPC`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_11813

/-! ### Uniform discrepancy bounds on intervals and torus balls -/

private lemma abs_div_card_Ico_sub_le_discrepancy (x : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) / (N : ℝ) - (b - a)| ≤
      NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)) N := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun j _ ↦ Int.fract (x j)
  let ax : Fin 1 → ℝ := fun _ ↦ a
  let by_ : Fin 1 → ℝ := fun _ ↦ b
  have hax : ax ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ ha, fun _ ↦ hab.trans hb⟩
  have hby : by_ ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ ha.trans hab, fun _ ↦ hb⟩
  have hvol : MeasureTheory.volume.real (NumberTheory.Discrepancy.axisBox ax by_) = b - a := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hab)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  have hbound :=
    NumberTheory.Discrepancy.abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy
      ω hN hax hby (fun _ ↦ hab)
  rw [hvol] at hbound
  have hfilt : ((Finset.Icc 1 N).filter fun j ↦
        ω j ∈ NumberTheory.Discrepancy.axisBox ax by_) =
      (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < b :=
    Finset.filter_congr fun n _ ↦ by
      simp [ω, ax, by_, NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]
  simpa only [hfilt] using hbound

private lemma abs_div_card_Icc_sub_le_discrepancy (x : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) - (b - a)| ≤
      NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)) N := by
  set D := NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)) N
  have hIco := abs_div_card_Ico_sub_le_discrepancy x ha hab hb hN
  have hlo : (b - a) - D ≤ (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) := by
    have hcard : (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
        rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.le⟩)) (Nat.cast_nonneg N)
    linarith [(abs_le.mp hIco).1]
  have hhi : (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) ≤ (b - a) + D := by
    rcases eq_or_lt_of_le hb with rfl | hb_lt
    · have hfilt : ((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ 1) =
          (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1 :=
        Finset.filter_congr fun n _ ↦ ⟨fun h ↦ ⟨h.1, Int.fract_lt_one _⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩
      rw [hfilt]; linarith [(abs_le.mp hIco).2]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set b' := min 1 (b + ε)
      have hb_lt' : b < b' := lt_min hb_lt (by linarith)
      have hcard : (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b).card : ℝ) / (N : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (x n) ∧ Int.fract (x n) < b').card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
          rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.trans_lt hb_lt'⟩))
          (Nat.cast_nonneg N)
      have hIco' := abs_div_card_Ico_sub_le_discrepancy x ha (hab.trans hb_lt'.le)
        (min_le_left _ _) hN
      linarith [(abs_le.mp hIco').2, min_le_right (1 : ℝ) (b + ε)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma distInt_sub_le_iff_cases {u c₀ r : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hc0 : 0 ≤ c₀) (hc1 : c₀ < 1) (hr : r ≤ 1 / 2) :
    Real.distInt (u - c₀) ≤ r ↔
      |u - c₀| ≤ r ∨ |u - c₀ - 1| ≤ r ∨ |u - c₀ + 1| ≤ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (u - c₀)
    rw [hk] at h
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hne.1 with hklt | hkgt
      · have hk_le : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
        linarith [(abs_le.mp h).2]
      · have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        linarith [(abs_le.mp h).1]
    rcases hk_cases with rfl | rfl | rfl
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa [sub_neg_eq_add] using h))
  · rcases h with h0 | h1 | hm1
    · exact (Real.distInt_le_abs _).trans h0
    · exact (Real.distInt_le_abs_sub_int (u - c₀) 1).trans (by simpa only [Int.cast_one] using h1)
    · exact (Real.distInt_le_abs_sub_int (u - c₀) (-1)).trans
        (by simpa only [Int.cast_neg, Int.cast_one, sub_neg_eq_add] using hm1)

private lemma abs_div_card_torusBall_sub_le (x : ℕ → ℝ) (c : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    |(((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - c) ≤ r).card : ℝ) / (N : ℝ) -
        2 * r| ≤
      2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun j (_ : Fin 1) ↦ Int.fract (x j)) N := by
  set D := NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)) N
  have hD0 : 0 ≤ D := NumberTheory.Discrepancy.seqExtremeDiscrepancy_nonneg _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have hfilt : ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - c) ≤ 1 / 2) =
        Finset.Icc 1 N := Finset.filter_eq_self.mpr fun n _ ↦ Real.distInt_le_half _
    rw [hfilt, Nat.card_Icc, show N + 1 - 1 = N by omega, div_self hNpos.ne']
    norm_num; linarith
  · set c₀ := Int.fract c
    have hc0 : 0 ≤ c₀ := Int.fract_nonneg c
    have hc1 : c₀ < 1 := Int.fract_lt_one c
    have hmem_iff (n : ℕ) : Real.distInt (x n - c) ≤ r ↔
        |Int.fract (x n) - c₀| ≤ r ∨ |Int.fract (x n) - c₀ - 1| ≤ r ∨
          |Int.fract (x n) - c₀ + 1| ≤ r := by
      rw [distInt_sub_eq_fract]
      exact distInt_sub_le_iff_cases (Int.fract_nonneg _) (Int.fract_lt_one _) hc0 hc1 hr
    by_cases h1 : c₀ < r
    · have hfilt : ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - c) ≤ r) =
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c₀ + r) ∪
          ((Finset.Icc 1 N).filter fun n ↦
            1 + c₀ - r ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨hn, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hu0 := Int.fract_nonneg (x n); have hu1 := Int.fract_lt_one (x n)
          rw [hmem_iff] at hmem
          rcases hmem with h0 | h1' | hm1
          · exact Or.inl ⟨hn, hu0, by linarith [(abs_le.mp h0).2]⟩
          · exact Or.inr ⟨hn, by linarith [(abs_le.mp h1').1], hu1⟩
          · exfalso; linarith [(abs_le.mp hm1).2]
        · rcases h with ⟨hn, _, hu_hi⟩ | ⟨hn, hu_lo, hu1⟩
          · exact ⟨hn, (hmem_iff n).mpr (Or.inl (abs_le.mpr
              ⟨by linarith [Int.fract_nonneg (x n)], by linarith⟩))⟩
          · exact ⟨hn, (hmem_iff n).mpr (Or.inr (Or.inl (abs_le.mpr
              ⟨by linarith, by linarith⟩)))⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c₀ + r)
          ((Finset.Icc 1 N).filter fun n ↦ 1 + c₀ - r ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) :=
        Finset.disjoint_filter.mpr fun _ _ hA hB ↦ by linarith [hA.2, hB.1]
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]
      have hA := abs_div_card_Icc_sub_le_discrepancy x (a := 0) (b := c₀ + r)
        le_rfl (by linarith) (by linarith) hN
      have hB := abs_div_card_Ico_sub_le_discrepancy x (a := 1 + c₀ - r) (b := 1)
        (by linarith) (by linarith) le_rfl hN
      rw [abs_le] at hA hB ⊢; exact ⟨by linarith, by linarith⟩
    · push Not at h1
      by_cases h2 : c₀ < 1 - r
      · have hfilt : ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - c) ≤ r) =
            (Finset.Icc 1 N).filter fun n ↦
              c₀ - r ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c₀ + r := by
          ext n; simp only [Finset.mem_filter]
          refine and_congr_right fun _ ↦ ?_
          have hu0 := Int.fract_nonneg (x n); have hu1 := Int.fract_lt_one (x n)
          rw [hmem_iff]
          refine ⟨fun hmem ↦ ?_, fun ⟨hlo, hhi⟩ ↦ Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
          rcases hmem with h0 | h1' | hm1
          · exact ⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩
          · exfalso; linarith [(abs_le.mp h1').1]
          · exfalso; linarith [(abs_le.mp hm1).2]
        rw [hfilt]
        have hA := abs_div_card_Icc_sub_le_discrepancy x (a := c₀ - r) (b := c₀ + r)
          (by linarith) (by linarith) (by linarith) hN
        rw [show c₀ + r - (c₀ - r) = 2 * r by ring] at hA
        exact hA.trans (by linarith)
      · push Not at h2
        have hfilt : ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - c) ≤ r) =
            ((Finset.Icc 1 N).filter fun n ↦
              0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c₀ - 1 + r) ∪
            ((Finset.Icc 1 N).filter fun n ↦ c₀ - r ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_union]
          refine ⟨fun ⟨hn, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
          · have hu0 := Int.fract_nonneg (x n); have hu1 := Int.fract_lt_one (x n)
            rw [hmem_iff] at hmem
            rcases hmem with h0 | h1' | hm1
            · exact Or.inr ⟨hn, by linarith [(abs_le.mp h0).1], hu1⟩
            · exfalso; linarith [(abs_le.mp h1').1]
            · exact Or.inl ⟨hn, hu0, by linarith [(abs_le.mp hm1).2]⟩
          · rcases h with ⟨hn, hu0, hu_hi⟩ | ⟨hn, hu_lo, hu1⟩
            · exact ⟨hn, (hmem_iff n).mpr (Or.inr (Or.inr (abs_le.mpr
                ⟨by linarith, by linarith⟩)))⟩
            · exact ⟨hn, (hmem_iff n).mpr (Or.inl (abs_le.mpr
                ⟨by linarith, by linarith⟩))⟩
        have hdisj : Disjoint
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ c₀ - 1 + r)
            ((Finset.Icc 1 N).filter fun n ↦ c₀ - r ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) :=
          Finset.disjoint_filter.mpr fun _ _ hA hB ↦ by linarith [hA.2, hB.1]
        rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]
        have hA := abs_div_card_Icc_sub_le_discrepancy x (a := 0) (b := c₀ - 1 + r)
          le_rfl (by linarith) (by linarith) hN
        have hB := abs_div_card_Ico_sub_le_discrepancy x (a := c₀ - r) (b := 1)
          (by linarith) (by linarith) le_rfl hN
        rw [abs_le] at hA hB ⊢; exact ⟨by linarith, by linarith⟩

/-! ### Counting, subinterval integral, and Cauchy–Schwarz lower bounds -/

private lemma distInt_sub_le_add (a b t : ℝ) :
    Real.distInt (a - b) ≤ Real.distInt (a - t) + Real.distInt (b - t) := by
  obtain ⟨m₁, hm₁⟩ := Real.exists_int_distInt_eq (a - t)
  obtain ⟨m₂, hm₂⟩ := Real.exists_int_distInt_eq (b - t)
  rw [hm₁, hm₂]
  have hsub : a - b - ((m₁ - m₂ : ℤ) : ℝ) = (a - t - m₁) - (b - t - m₂) := by push_cast; ring
  calc Real.distInt (a - b)
      ≤ |a - b - ((m₁ - m₂ : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int (a - b) (m₁ - m₂)
    _ = |(a - t - m₁) - (b - t - m₂)| := by rw [hsub]
    _ ≤ |a - t - m₁| + |b - t - m₂| := abs_sub _ _

/-- Counting bound relating the normalized hit count in $B(t, s / (2 N^\beta))$ to the pair
correlation function $R_2(\beta; s, N)$:
$(N^{-1} \#\{1 \le n \le N : \|x_n - t\| \le s / (2 N^\beta)\})^2 \le
R_2(\beta; s, N) / N^\beta + 1 / N$. -/
theorem div_card_near_point_sq_le_pairCorr_add (x : ℕ → ℝ) (β t s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((((Finset.Icc 1 N).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ)) ^ 2 ≤
      pairCorr x β s N / (N : ℝ) ^ β + 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  set A : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    Real.distInt (x n - t) ≤ s / (2 * (N : ℝ) ^ β)
  have hA_le : (A.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
  have hsub : A.offDiag ⊆ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β) := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    have hp1 := Finset.mem_filter.mp hp.1
    have hp2 := Finset.mem_filter.mp hp.2.1
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp1.1, hp2.1⟩, hp.2.2, (distInt_sub_le_add (x p.1) (x p.2) t).trans ?_⟩
    linarith [hp1.2, hp2.2, show s / (2 * (N : ℝ) ^ β) + s / (2 * (N : ℝ) ^ β) =
      s / (N : ℝ) ^ β by ring]
  have hoff_card : (A.card : ℝ) * (A.card : ℝ) - (A.card : ℝ) ≤
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card : ℝ) := by
    have hle : A.offDiag.card ≤ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card :=
      Finset.card_le_card hsub
    have hoff_eq : A.offDiag.card = A.card * A.card - A.card := Finset.offDiag_card A
    have hcast : ((A.card * A.card - A.card : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr (hoff_eq ▸ hle)
    rw [Nat.cast_sub (Nat.le_mul_self A.card), Nat.cast_mul] at hcast
    exact hcast
  have hpair : pairCorr x β s N / (N : ℝ) ^ β =
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card : ℝ) /
      ((N : ℝ) * (N : ℝ)) := by
    rw [pairCorr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), div_div,
      ← Real.rpow_add hNpos, show 2 - β + β = (2 : ℝ) by ring, Real.rpow_two, sq]
  rw [hpair, div_pow, sq, sq]
  have h1 : ((A.card : ℝ) * (A.card : ℝ) - (A.card : ℝ)) / ((N : ℝ) * (N : ℝ)) ≤
      ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card : ℝ) /
      ((N : ℝ) * (N : ℝ)) := div_le_div_of_nonneg_right hoff_card (by positivity)
  have h2 : (A.card : ℝ) / ((N : ℝ) * (N : ℝ)) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith
  rw [sub_div] at h1; linarith

private lemma volume_real_Ioc_inter_torusBall {a b u r : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hr0 : 0 ≤ r) (hu_lo : a + r ≤ u) (hu_hi : u ≤ b - r) :
    2 * r ≤ MeasureTheory.volume.real (Set.Ioc a b ∩ torusBall u r) := by
  have hr_half : r ≤ 1 / 2 := by linarith
  have hsub : torusBall u r ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc a b ∩ torusBall u r := by
    intro t ⟨htB, ht0, ht1⟩
    refine ⟨?_, htB⟩
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (t - u)
    have hdist : |t - u - k| ≤ r := hk ▸ (mem_torusBall.mp htB).2
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hklt | hkgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
        linarith [(abs_le.mp hdist).2]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
        linarith [(abs_le.mp hdist).1]
    rw [hk0, Int.cast_zero, sub_zero] at hdist
    exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  have hae1 : (torusBall u r ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[MeasureTheory.volume]
      torusBall u r := by
    have h := (.rfl : torusBall u r =ᵐ[MeasureTheory.volume] _).inter
      (MeasureTheory.Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))
    rwa [Set.inter_eq_left.mpr (fun _ ht ↦ (mem_torusBall.mp ht).1)] at h
  have hae2 : (Set.Ioc a b ∩ torusBall u r : Set ℝ) =ᵐ[MeasureTheory.volume]
      Set.Icc a b ∩ torusBall u r :=
    MeasureTheory.Ioc_ae_eq_Icc.inter (.rfl : torusBall u r =ᵐ[MeasureTheory.volume] _)
  have hfin : MeasureTheory.volume (Set.Icc a b ∩ torusBall u r) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (MeasureTheory.measure_mono Set.inter_subset_left)
  calc 2 * r = MeasureTheory.volume.real (torusBall u r) :=
        (volume_real_torusBall_of_le_half u hr0 hr_half).symm
    _ = MeasureTheory.volume.real (torusBall u r ∩ Set.Ioo (0 : ℝ) 1) :=
        (MeasureTheory.measureReal_congr hae1).symm
    _ ≤ MeasureTheory.volume.real (Set.Icc a b ∩ torusBall u r) :=
        MeasureTheory.measureReal_mono hsub hfin
    _ = MeasureTheory.volume.real (Set.Ioc a b ∩ torusBall u r) :=
        (MeasureTheory.measureReal_congr hae2).symm

private lemma integral_localCountFun_eq_sum_volume (x : ℕ → ℝ) (β s : ℝ) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in a..b, localCountFun x β t s N) =
      (∑ n ∈ Finset.Icc 1 N, MeasureTheory.volume.real
        (Set.Ioc a b ∩ torusBall (Int.fract (x n)) (s / (2 * (N : ℝ) ^ β)))) /
      (N : ℝ) ^ (1 - β) := by
  classical
  set r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hfun : ∀ t ∈ Set.uIcc a b, localCountFun x β t s N =
      (∑ n ∈ Finset.Icc 1 N, (torusBall (Int.fract (x n)) r).indicator (fun _ ↦ (1 : ℝ)) t) /
        (N : ℝ) ^ (1 - β) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    rw [localCountFun_eq_sum x β t s hN]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Set.indicator_apply, mem_torusBall]
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
    simp only [ht01, true_and, Real.distInt_sub_comm, distInt_sub_eq_fract, Int.fract_fract, r]
  have hint_ind (n : ℕ) :
      IntervalIntegrable ((torusBall (Int.fract (x n)) r).indicator (fun _ ↦ (1 : ℝ)))
        MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp)
      (measurable_const.indicator (measurableSet_torusBall _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun n _ ↦ hint_ind n)]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator (measurableSet_torusBall _ _),
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_localCountFun_Ioc_ge_interior (x : ℕ → ℝ) (β : ℝ) {a b s : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun n ↦
        a + s / (2 * (N : ℝ) ^ β) ≤ Int.fract (x n) ∧
        Int.fract (x n) ≤ b - s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) ≤
      (1 / s) * ∫ t in a..b, localCountFun x β t s N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  set r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hr0 : 0 ≤ r := by positivity
  let S_int := (Finset.Icc 1 N).filter fun n ↦ a + r ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ b - r
  have hsum_ge : (S_int.card : ℝ) * (2 * r) ≤
      ∑ n ∈ Finset.Icc 1 N,
        MeasureTheory.volume.real (Set.Ioc a b ∩ torusBall (Int.fract (x n)) r) := by
    calc (S_int.card : ℝ) * (2 * r)
        = ∑ _n ∈ S_int, (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S_int,
            MeasureTheory.volume.real (Set.Ioc a b ∩ torusBall (Int.fract (x n)) r) :=
          Finset.sum_le_sum fun n hn ↦
            volume_real_Ioc_inter_torusBall ha0 hb1 hr0 (Finset.mem_filter.mp hn).2.1
              (Finset.mem_filter.mp hn).2.2
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            MeasureTheory.volume.real (Set.Ioc a b ∩ torusBall (Int.fract (x n)) r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ MeasureTheory.measureReal_nonneg
  have hpow : (N : ℝ) ^ (1 - β) * (N : ℝ) ^ β = (N : ℝ) := by
    rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  rw [integral_localCountFun_eq_sum_volume x β s ha0 hab hb1 hN]
  have hcoeff : (1 / s) * ((S_int.card : ℝ) * (2 * r) / (N : ℝ) ^ (1 - β)) =
      (S_int.card : ℝ) / (N : ℝ) := by
    calc (1 / s) * ((S_int.card : ℝ) * (2 * r) / (N : ℝ) ^ (1 - β))
        = (S_int.card : ℝ) * s / (s * ((N : ℝ) ^ (1 - β) * (N : ℝ) ^ β)) := by
          simp only [r]; ring
      _ = (S_int.card : ℝ) * s / (s * (N : ℝ)) := by rw [hpow]
      _ = (S_int.card : ℝ) / (N : ℝ) := by field_simp [hs.ne', hNpos.ne']
  rw [← hcoeff]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsum_ge (Real.rpow_pos_of_pos hNpos _).le) (by positivity)

/-- Subinterval lower bound on $[0, a]$ for the local count integral $\int_0^a F_\beta(t, s, N)\,dt$
in terms of the empirical proportion in $[0, a)$ and boundary hit counts near $0$ and $a$. -/
theorem integral_localCountFun_Icc_zero_ge (x : ℕ → ℝ) (β : ℝ) {a s : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distInt (x n - 0) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distInt (x n - a) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) ≤
      (1 / s) * ∫ t in (0 : ℝ)..a, localCountFun x β t s N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hint_ge := integral_localCountFun_Ioc_ge_interior x β le_rfl ha0.le ha1.le hs hN
  let S_int := (Finset.Icc 1 N).filter fun n ↦ 0 + r ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ a - r
  have hcover : ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a) ⊆
      S_int ∪ ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - 0) ≤ r) ∪
        ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - a) ≤ r) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    simp only [Finset.mem_union, Finset.mem_filter, S_int, zero_add]
    by_cases hlo : Int.fract (x n) < r
    · exact Or.inl (Or.inr ⟨hn.1, by
        rw [sub_zero, ← Real.distInt_fract]
        exact (Real.distInt_le_abs _).trans (by rw [abs_of_nonneg hn.2.1]; exact hlo.le)⟩)
    · by_cases hhi : a - r < Int.fract (x n)
      · exact Or.inr ⟨hn.1, by
          rw [distInt_sub_eq_fract, show Int.fract (x n) - Int.fract a =
            Int.fract (x n) - a by rw [Int.fract_eq_self.mpr ⟨ha0.le, ha1⟩]]
          exact (Real.distInt_le_abs _).trans (abs_le.mpr ⟨by linarith, by linarith [hn.2.2]⟩)⟩
      · exact Or.inl (Or.inl ⟨hn.1, not_lt.mp hlo, not_lt.mp hhi⟩)
  have hcard : (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) ≤
      (S_int.card : ℝ) +
        (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - 0) ≤ r).card : ℝ) +
        (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - a) ≤ r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiv := div_le_div_of_nonneg_right hcard hNpos.le
  rw [add_div, add_div] at hdiv
  linarith

/-- Subinterval lower bound on $[a, 1]$ for the local count integral $\int_a^1 F_\beta(t, s, N)\,dt$
in terms of the empirical proportion in $[a, 1)$ and boundary hit counts near $a$ and $0$. -/
theorem integral_localCountFun_Icc_one_ge (x : ℕ → ℝ) (β : ℝ) {a s : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distInt (x n - a) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distInt (x n - 0) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) ≤
      (1 / s) * ∫ t in a..(1 : ℝ), localCountFun x β t s N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := s / (2 * (N : ℝ) ^ β)
  have hint_ge := integral_localCountFun_Ioc_ge_interior x β ha0.le ha1.le le_rfl hs hN
  let S_int := (Finset.Icc 1 N).filter fun n ↦ a + r ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ 1 - r
  have hcover : ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) ⊆
      S_int ∪ ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - a) ≤ r) ∪
        ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - 0) ≤ r) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    simp only [Finset.mem_union, Finset.mem_filter, S_int]
    by_cases hlo : Int.fract (x n) < a + r
    · exact Or.inl (Or.inr ⟨hn.1, by
        rw [distInt_sub_eq_fract, show Int.fract (x n) - Int.fract a =
          Int.fract (x n) - a by rw [Int.fract_eq_self.mpr ⟨ha0.le, ha1⟩]]
        exact (Real.distInt_le_abs _).trans (abs_le.mpr ⟨by linarith [hn.2.1], by linarith⟩)⟩)
    · by_cases hhi : 1 - r < Int.fract (x n)
      · exact Or.inr ⟨hn.1, by
          rw [sub_zero, ← Real.distInt_fract]
          have h1 : Real.distInt (Int.fract (x n)) ≤ |Int.fract (x n) - (1 : ℤ)| :=
            Real.distInt_le_abs_sub_int (Int.fract (x n)) 1
          exact h1.trans (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith [hn.2.2]⟩)⟩
      · exact Or.inl (Or.inl ⟨hn.1, not_lt.mp hlo, not_lt.mp hhi⟩)
  have hcard : (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) ≤
      (S_int.card : ℝ) +
        (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - a) ≤ r).card : ℝ) +
        (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - 0) ≤ r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdiv := div_le_div_of_nonneg_right hcard hNpos.le
  rw [add_div, add_div] at hdiv
  linarith

private lemma sq_intervalIntegral_div_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf1 : IntervalIntegrable f MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) MeasureTheory.volume a b) :
    (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, (f t) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := (∫ t in a..b, f t) / (b - a)
  have hvar : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (f t - c) ^ 2) = fun t ↦ (f t) ^ 2 + (-(2 * c) * f t + c ^ 2) := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add hf2 ((hf1.const_mul _).add intervalIntegrable_const),
    intervalIntegral.integral_add (hf1.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hvar
  have hsimp : -(2 * c) * (∫ t in a..b, f t) + (b - a) * c ^ 2 =
      -((∫ t in a..b, f t) ^ 2 / (b - a)) := by
    simp only [c]; field_simp [hba.ne']; ring
  linarith

/-- Split Cauchy–Schwarz lower bound for $I_\beta(s, N)$ across $[0, a]$ and $[a, 1]$ for
$0 < a < 1$. -/
theorem split_cauchy_schwarz_localCountSqIntegral (x : ℕ → ℝ) (β s : ℝ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    (∫ t in (0 : ℝ)..a, localCountFun x β t s N) ^ 2 / a +
      (∫ t in a..(1 : ℝ), localCountFun x β t s N) ^ 2 / (1 - a) ≤
      localCountSqIntegral x β s N := by
  have h1 := sq_intervalIntegral_div_le ha0 (intervalIntegrable_localCountFun x β s N 0 a)
    (intervalIntegrable_localCountFun_sq x β s N 0 a)
  rw [sub_zero] at h1
  have h2 := sq_intervalIntegral_div_le ha1 (intervalIntegrable_localCountFun x β s N a 1)
    (intervalIntegrable_localCountFun_sq x β s N a 1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_localCountFun_sq x β s N 0 a)
    (intervalIntegrable_localCountFun_sq x β s N a 1)
  rw [localCountSqIntegral_def, ← hsplit]
  linarith

/-! ### Subsequence extraction for non-equidistributed sequences -/

private lemma exists_subseq_Ico_zero_tendsto_ne (x : ℕ → ℝ)
    (hx : ¬ Real.IsEquidistributedModOne x) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ b ≠ a ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun k ↦ (((Finset.Icc 1 (φ k)).filter fun n ↦
          0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (φ k : ℝ))
          Filter.atTop (nhds b) := by
  have hnot_all : ¬ ∀ a : ℝ, 0 < a → a < 1 →
      Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds a) := by
    intro hall
    apply hx
    rw [Real.isEquidistributedModOne_iff_Ico]
    intro a b ha hab hb
    have hzero1 : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hself : ((Finset.Icc 1 N).filter fun n ↦
          0 ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) = Finset.Icc 1 N :=
        Finset.filter_eq_self.mpr fun n _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [hself, Nat.card_Icc, show N + 1 - 1 = N by omega, div_self hNpos.ne']
    have hIco_zero (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
        Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
          0 ≤ Int.fract (x n) ∧ Int.fract (x n) < c).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds c) := by
      rcases eq_or_lt_of_le hc1 with rfl | hclt
      · exact hzero1
      · exact hall c hc0 hclt
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa only [sub_zero] using hIco_zero b hab hb
    · have hsub := (hIco_zero b (ha_pos.trans hab) hb).sub (hIco_zero a ha_pos (hab.le.trans hb))
      refine hsub.congr fun N ↦ ?_
      rw [← sub_div]; congr 1
      have hdisj : Disjoint
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a)
          ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < b) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1.2 h2.1
      have hunion :
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a) ∪
          ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < b) =
          (Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < b := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim (fun ⟨hn, h0, hlt⟩ ↦ ⟨hn, h0, hlt.trans hab⟩)
            (fun ⟨hn, hle, hlt⟩ ↦ ⟨hn, ha.trans hle, hlt⟩), fun ⟨hn, h0, hlt⟩ ↦ ?_⟩
        rcases lt_or_ge (Int.fract (x n)) a with hlt' | hge'
        · exact Or.inl ⟨hn, h0, hlt'⟩
        · exact Or.inr ⟨hn, hge', hlt⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have hcast : (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) =
          (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (x n) ∧ Int.fract (x n) < b).card : ℝ) := by exact_mod_cast hcard
      linarith
  push Not at hnot_all
  obtain ⟨a, ha0, ha1, hnot_lim⟩ := hnot_all
  let f : ℕ → ℝ := fun N ↦ (((Finset.Icc 1 N).filter fun n ↦
    0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ)
  have hf_mem (N : ℕ) : f N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [f]
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot_lim
  have hfreq' : ∃ᶠ N in Filter.atTop, δ ≤ |f N - a| :=
    Filter.frequently_atTop.mpr fun N₀ ↦ by
      obtain ⟨N, hN, hge⟩ := hfreq N₀
      exact ⟨N, hN, by simpa only [Real.dist_eq] using hge⟩
  obtain ⟨ψ, hψ_mono, hψ_far⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨b, hb_mem, χ, hχ_mono, hlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := f ∘ ψ) (fun k ↦ hf_mem (ψ k))
  have hb_ne : b ≠ a := by
    intro hba
    have hlim' : Filter.Tendsto (fun k ↦ f (ψ (χ k))) Filter.atTop (nhds a) := hba ▸ hlim
    have habs : Filter.Tendsto (fun k ↦ |f (ψ (χ k)) - a|) Filter.atTop (nhds 0) := by
      simpa only [sub_self, abs_zero] using (hlim'.sub (tendsto_const_nhds (x := a))).abs
    have hle : δ ≤ 0 := ge_of_tendsto habs (Filter.Eventually.of_forall fun k ↦ hψ_far (χ k))
    linarith
  exact ⟨a, b, ha0, ha1, hb_mem.1, hb_mem.2, hb_ne, ψ ∘ χ, hψ_mono.comp hχ_mono, hlim⟩

private lemma exists_eps_split_ratio_gt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hba : b ≠ a) :
    ∃ ε : ℝ, 0 < ε ∧ 1 < (max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a) := by
  let g : ℝ → ℝ := fun ε ↦ (max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun ε : ℝ ↦ max (b - ε) 0 := (continuous_const.sub continuous_id).max
      continuous_const
    have h2 : Continuous fun ε : ℝ ↦ max (1 - b - ε) 0 := (continuous_const.sub continuous_id).max
      continuous_const
    exact ((h1.pow 2).div_const a).add ((h2.pow 2).div_const (1 - a))
  have hg0 : 1 < g 0 := by
    have ha_ne : a ≠ 0 := ha0.ne'
    have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
    have h1a_ne : 1 - a ≠ 0 := h1a_pos.ne'
    have hid : b ^ 2 / a + (1 - b) ^ 2 / (1 - a) - 1 = (b - a) ^ 2 / (a * (1 - a)) := by
      field_simp [ha_ne, h1a_ne]; ring
    have hpos : 0 < (b - a) ^ 2 / (a * (1 - a)) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hba)) (mul_pos ha0 h1a_pos)
    simp only [g, sub_zero, max_eq_left hb0, max_eq_left (sub_nonneg.mpr hb1)]
    linarith
  have hmem : Set.Ioi (1 : ℝ) ∈ nhds (g 0) := isOpen_Ioi.mem_nhds hg0
  have hev : ∀ᶠ ε in nhds (0 : ℝ), 1 < g ε := hg_cont.continuousAt.preimage_mem_nhds hmem
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith

private lemma localCountSqIntegral_lower_of_near_point_small (x : ℕ → ℝ) (β : ℝ)
    {a b s ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N)
    (hfreq_lo : b - ε / 3 < (((Finset.Icc 1 N).filter fun n ↦
      0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ))
    (hfreq_hi : (((Finset.Icc 1 N).filter fun n ↦
      0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ) < b + ε / 3)
    (h0 : (((Finset.Icc 1 N).filter fun n ↦
      Real.distInt (x n - 0) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) < ε / 3)
    (ha : (((Finset.Icc 1 N).filter fun n ↦
      Real.distInt (x n - a) ≤ s / (2 * (N : ℝ) ^ β)).card : ℝ) / (N : ℝ) < ε / 3) :
    s ^ 2 * ((max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a)) ≤
      localCountSqIntegral x β s N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcomp : (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (N : ℝ) +
      (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1).card : ℝ) / (N : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add]
    have hdisj : Disjoint
        ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a)
        ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le.mpr h1.2 h2.1
    have hunion :
        ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a) ∪
        ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < 1) =
        Finset.Icc 1 N := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hn ↦ ?_⟩
      rcases lt_or_ge (Int.fract (x n)) a with hlt | hge
      · exact Or.inl ⟨hn, Int.fract_nonneg _, hlt⟩
      · exact Or.inr ⟨hn, hge, Int.fract_lt_one _⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc,
      show N + 1 - 1 = N by omega, div_self hNpos.ne']
  have hI0_ge := integral_localCountFun_Icc_zero_ge x β ha0 ha1 hs hN
  have hI1_ge := integral_localCountFun_Icc_one_ge x β ha0 ha1 hs hN
  have hI0_nn : 0 ≤ ∫ t in (0 : ℝ)..a, localCountFun x β t s N :=
    intervalIntegral.integral_nonneg ha0.le fun _ _ ↦ localCountFun_nonneg _ _ _ _ _
  have hI1_nn : 0 ≤ ∫ t in a..(1 : ℝ), localCountFun x β t s N :=
    intervalIntegral.integral_nonneg ha1.le fun _ _ ↦ localCountFun_nonneg _ _ _ _ _
  have hI0_lo : s * max (b - ε) 0 ≤ ∫ t in (0 : ℝ)..a, localCountFun x β t s N := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
    refine max_le ?_ hI0_nn
    have hmul := mul_le_mul_of_nonneg_left (show b - ε ≤ (1 / s) *
      ∫ t in (0 : ℝ)..a, localCountFun x β t s N by linarith) hs.le
    rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at hmul
  have hI1_lo : s * max (1 - b - ε) 0 ≤ ∫ t in a..(1 : ℝ), localCountFun x β t s N := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
    refine max_le ?_ hI1_nn
    have hmul := mul_le_mul_of_nonneg_left (show 1 - b - ε ≤ (1 / s) *
      ∫ t in a..(1 : ℝ), localCountFun x β t s N by linarith) hs.le
    rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at hmul
  have hsq0 : (s * max (b - ε) 0) ^ 2 ≤ (∫ t in (0 : ℝ)..a, localCountFun x β t s N) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hs.le (le_max_right _ _)) hI0_lo 2
  have hsq1 : (s * max (1 - b - ε) 0) ^ 2 ≤ (∫ t in a..(1 : ℝ), localCountFun x β t s N) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hs.le (le_max_right _ _)) hI1_lo 2
  have hcs := split_cauchy_schwarz_localCountSqIntegral x β s ha0 ha1 N
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  calc s ^ 2 * ((max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a))
      = (s * max (b - ε) 0) ^ 2 / a + (s * max (1 - b - ε) 0) ^ 2 / (1 - a) := by ring
    _ ≤ (∫ t in (0 : ℝ)..a, localCountFun x β t s N) ^ 2 / a +
          (∫ t in a..(1 : ℝ), localCountFun x β t s N) ^ 2 / (1 - a) :=
        add_le_add (div_le_div_of_nonneg_right hsq0 ha0.le) (div_le_div_of_nonneg_right hsq1 h1a.le)
    _ ≤ localCountSqIntegral x β s N := hcs

/-! ### Theorem 1: Equivalence of $0$-PPC and equidistribution modulo $1$ -/

private lemma hasBetaPPC_zero_of_isEquidistributedModOne {x : ℕ → ℝ}
    (hx : Real.IsEquidistributedModOne x) : HasBetaPPC x 0 := by
  classical
  rw [hasBetaPPC_zero_iff]
  intro s hs0 hs_half
  have hD_lim : Filter.Tendsto
      (NumberTheory.Discrepancy.seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract (x j)))
      Filter.atTop (nhds 0) :=
    (NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy _).mp
      ((NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff x).mpr hx)
  have herr_lim : Filter.Tendsto
      (fun N : ℕ ↦ 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun j (_ : Fin 1) ↦ Int.fract (x j)) N + 1 / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      (hD_lim.const_mul 2).add tendsto_one_div_atTop_nhds_zero_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, pairCorr_eq_sum x 0 s hN]
  have hpow0 : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have hpow2 : (N : ℝ) ^ (2 - (0 : ℝ)) = (N : ℝ) * (N : ℝ) := by
    rw [sub_zero, Real.rpow_two, sq]
  rw [hpow0, div_one, hpow2]
  let cnt (k : ℕ) : ℝ :=
    (((Finset.Icc 1 N).filter fun ℓ ↦ Real.distInt (x ℓ - x k) ≤ s).card : ℝ)
  have hsum_eq :
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
        if Real.distInt (x p.1 - x p.2) ≤ s then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 1 N, (cnt k - 1) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    set Bk : Finset ℕ := (Finset.Icc 1 N).filter fun ℓ ↦ Real.distInt (x ℓ - x k) ≤ s
    have hk_mem : k ∈ Bk := Finset.mem_filter.mpr ⟨hk,
      by rw [sub_self, Real.distInt_zero]; exact hs0.le⟩
    have hcard_erase : (Bk.erase k).card + 1 = Bk.card := Finset.card_erase_add_one hk_mem
    have hsum_k : (∑ ℓ ∈ Finset.Icc 1 N,
        if k ≠ ℓ then (if Real.distInt (x k - x ℓ) ≤ s then (1 : ℝ) else 0) else 0) =
        ((Bk.erase k).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have herase : Bk.erase k =
          (Finset.Icc 1 N).filter fun ℓ ↦ k ≠ ℓ ∧ Real.distInt (x k - x ℓ) ≤ s := by
        ext ℓ
        simp only [Bk, Finset.mem_erase, Finset.mem_filter,
          Real.distInt_sub_comm (x ℓ) (x k), ne_comm]
        tauto
      rw [herase, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        by_cases h1 : k ≠ ℓ <;> by_cases h2 : Real.distInt (x k - x ℓ) ≤ s <;> simp [h1, h2]
    rw [hsum_k]
    have hcast : ((Bk.erase k).card : ℝ) + 1 = (Bk.card : ℝ) := by exact_mod_cast hcard_erase
    dsimp only [cnt]; linarith
  rw [hsum_eq]
  have h2s : 2 * s = (∑ _k ∈ Finset.Icc 1 N, (2 * s)) / (N : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hNpos.ne']
  have hrewrite :
      (∑ k ∈ Finset.Icc 1 N, (cnt k - 1)) / ((N : ℝ) * (N : ℝ)) - 2 * s =
      (∑ k ∈ Finset.Icc 1 N, (cnt k / (N : ℝ) - 2 * s - 1 / (N : ℝ))) / (N : ℝ) := by
    conv_lhs => rw [h2s]
    rw [← div_div, Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewrite, abs_div, abs_of_pos hNpos]
  calc |∑ k ∈ Finset.Icc 1 N, (cnt k / (N : ℝ) - 2 * s - 1 / (N : ℝ))| / (N : ℝ)
      ≤ (∑ k ∈ Finset.Icc 1 N, |cnt k / (N : ℝ) - 2 * s - 1 / (N : ℝ)|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
    _ ≤ (∑ _k ∈ Finset.Icc 1 N,
          (2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
            (fun j (_ : Fin 1) ↦ Int.fract (x j)) N + 1 / (N : ℝ))) / (N : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hNpos.le
        have habs_inv : |(1 : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := abs_of_nonneg (by positivity)
        have hball := abs_div_card_torusBall_sub_le x (x k) hs0.le hs_half hN
        calc |cnt k / (N : ℝ) - 2 * s - 1 / (N : ℝ)|
            ≤ |cnt k / (N : ℝ) - 2 * s| + |1 / (N : ℝ)| := abs_sub _ _
          _ ≤ 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
                (fun j (_ : Fin 1) ↦ Int.fract (x j)) N + 1 / (N : ℝ) := by
              rw [habs_inv]; dsimp only [cnt]; linarith
    _ = 2 * NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j (_ : Fin 1) ↦ Int.fract (x j)) N + 1 / (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hNpos.ne']

private lemma isEquidistributedModOne_of_hasBetaPPC_zero {x : ℕ → ℝ} (hx : HasBetaPPC x 0) :
    Real.IsEquidistributedModOne x := by
  by_contra hnot
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hba, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_Ico_zero_tendsto_ne x hnot
  obtain ⟨ε, hε_pos, hratio⟩ := exists_eps_split_ratio_gt_one ha0 ha1 hb0 hb1 hba
  set s : ℝ := min (1 / 4) ((ε / 3) ^ 2 / 4)
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_half : s < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have h2s_lt : 2 * s < (ε / 3) ^ 2 := by
    have hle : s ≤ (ε / 3) ^ 2 / 4 := min_le_right _ _
    have hsq : 0 < (ε / 3) ^ 2 := by positivity
    linarith
  have hpair_lim : Filter.Tendsto (fun k ↦ pairCorr x 0 s (φ k) + 1 / (φ k : ℝ))
      Filter.atTop (nhds (2 * s)) := by
    have h1 : Filter.Tendsto (fun k ↦ pairCorr x 0 s (φ k)) Filter.atTop (nhds (2 * s)) :=
      ((hasBetaPPC_zero_iff x).mp hx s hs0 hs_half.le).comp hφ_mono.tendsto_atTop
    have h2 : Filter.Tendsto (fun k ↦ (1 : ℝ) / (φ k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa only [add_zero] using h1.add h2
  have hI_lim : Filter.Tendsto (fun k ↦ localCountSqIntegral x 0 s (φ k))
      Filter.atTop (nhds (s ^ 2)) :=
    ((hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half x).mp hx s hs0 hs_half).comp
      hφ_mono.tendsto_atTop
  have hev_N : ∀ᶠ k in Filter.atTop, 1 ≤ φ k :=
    hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hev_pair : ∀ᶠ k in Filter.atTop, pairCorr x 0 s (φ k) + 1 / (φ k : ℝ) < (ε / 3) ^ 2 :=
    hpair_lim.eventually (isOpen_Iio.mem_nhds h2s_lt)
  have hev_freq : ∀ᶠ k in Filter.atTop,
      b - ε / 3 < (((Finset.Icc 1 (φ k)).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (φ k : ℝ) ∧
      (((Finset.Icc 1 (φ k)).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (φ k : ℝ) < b + ε / 3 :=
    (hφ_lim.eventually (isOpen_Ioi.mem_nhds (show b - ε / 3 < b by linarith))).and
      (hφ_lim.eventually (isOpen_Iio.mem_nhds (show b < b + ε / 3 by linarith)))
  have hnear_lt (t : ℝ) {k : ℕ} (hk1 : 1 ≤ φ k)
      (hpk : pairCorr x 0 s (φ k) + 1 / (φ k : ℝ) < (ε / 3) ^ 2) :
      (((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (0 : ℝ))).card : ℝ) / (φ k : ℝ) <
      ε / 3 := by
    have hsq := div_card_near_point_sq_le_pairCorr_add x 0 t s hk1
    have hsq_lt : ((((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (0 : ℝ))).card : ℝ) / (φ k : ℝ)) ^ 2 <
        (ε / 3) ^ 2 := by
      have hr : pairCorr x 0 s (φ k) / (φ k : ℝ) ^ (0 : ℝ) + 1 / (φ k : ℝ) =
          pairCorr x 0 s (φ k) + 1 / (φ k : ℝ) := by rw [Real.rpow_zero, div_one]
      exact (hr ▸ hsq).trans_lt hpk
    have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (0 : ℝ))).card : ℝ) / (φ k : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hev_I : ∀ᶠ k in Filter.atTop,
      s ^ 2 * ((max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a)) ≤
        localCountSqIntegral x 0 s (φ k) := by
    filter_upwards [hev_N, hev_pair, hev_freq] with k hk1 hpk ⟨hflo, hfhi⟩
    exact localCountSqIntegral_lower_of_near_point_small x 0 ha0 ha1 hs0 hk1 hflo hfhi
      (hnear_lt 0 hk1 hpk) (hnear_lt a hk1 hpk)
  have hlim_le : s ^ 2 * ((max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a)) ≤ s ^ 2 :=
    ge_of_tendsto hI_lim hev_I
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs0
  nlinarith

/-- Equivalence of $0$-PPC and equidistribution modulo $1$: a sequence $x : \mathbb{N} \to
\mathbb{R}$ has $0$-PPC if and only if it is equidistributed modulo $1$. -/
theorem hasBetaPPC_zero_iff_isEquidistributedModOne (x : ℕ → ℝ) :
    HasBetaPPC x 0 ↔ Real.IsEquidistributedModOne x :=
  ⟨isEquidistributedModOne_of_hasBetaPPC_zero, hasBetaPPC_zero_of_isEquidistributedModOne⟩

/-! ### Large-scale PPC upper bound and equidistribution (Remark after Theorem 1) -/

private lemma two_mul_sum_range_succ (M : ℕ) :
    2 * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) = (M : ℝ) * ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma integral_pairCorr_le_mul (x : ℕ → ℝ) (β : ℝ) {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    (∫ σ in a..b, pairCorr x β σ N) ≤ (b - a) * pairCorr x β b N := by
  rw [show (b - a) * pairCorr x β b N = ∫ _ in a..b, pairCorr x β b N by
    rw [intervalIntegral.integral_const, smul_eq_mul]]
  exact intervalIntegral.integral_mono_on hab (monotone_pairCorr x β N).intervalIntegrable
    intervalIntegrable_const fun _ hσ ↦ pairCorr_mono_s x β hσ.2 N

/-- Upper bound on the limit superior of $I_1(s, N)$ when $R_2(1; \sigma, N) \to 2\sigma$ for all
$\sigma \ge s_0$: for every $s \ge s_0$,
$\limsup_{N \to \infty} I_1(s, N) \le s^2 + s + s_0^2$. -/
theorem limsup_localCountSqIntegral_one_le (x : ℕ → ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hx : ∀ s : ℝ, s₀ ≤ s →
      Filter.Tendsto (fun N ↦ pairCorr x 1 s N) Filter.atTop (nhds (2 * s)))
    {s : ℝ} (hs : s₀ ≤ s) :
    Filter.limsup (fun N ↦ (localCountSqIntegral x 1 s N : EReal)) Filter.atTop ≤
      ((s ^ 2 + s + s₀ ^ 2 : ℝ) : EReal) := by
  rw [Filter.limsup_le_iff]
  intro y hy
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · have hy_bot : y ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe _) hy)
    set r : ℝ := y.toReal
    have hy_eq : y = (r : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
    rw [hy_eq] at hy ⊢
    have hr_gt : s ^ 2 + s + s₀ ^ 2 < r := EReal.coe_lt_coe_iff.mp hy
    set ε : ℝ := r - (s ^ 2 + s + s₀ ^ 2)
    have hε : 0 < ε := sub_pos.mpr hr_gt
    have hev_eq : ∀ᶠ N : ℕ in Filter.atTop,
        localCountSqIntegral x 1 s N = (∫ σ in (0 : ℝ)..s, pairCorr x 1 σ N) + s := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * s)
      filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with N hN
      have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hNs : s / (N : ℝ) ^ (1 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_one, div_le_div_iff₀ hNpos two_pos]
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
        linarith
      have heq := localCountSqIntegral_eq_integral_pairCorr_add x 1 (hs₀.le.trans hs) hN1 hNs
      simpa only [sub_self, Real.rpow_zero, div_one] using heq
    have hfirst_lim : Filter.Tendsto (fun N ↦ s₀ * pairCorr x 1 s₀ N) Filter.atTop
        (nhds (2 * s₀ ^ 2)) := by
      simpa only [show s₀ * (2 * s₀) = 2 * s₀ ^ 2 by ring] using (hx s₀ le_rfl).const_mul s₀
    have hev_first : ∀ᶠ N in Filter.atTop,
        (∫ σ in (0 : ℝ)..s₀, pairCorr x 1 σ N) < 2 * s₀ ^ 2 + ε / 3 := by
      filter_upwards [hfirst_lim.eventually (isOpen_Iio.mem_nhds
        (show 2 * s₀ ^ 2 < 2 * s₀ ^ 2 + ε / 3 by linarith))] with N hN
      have hle := integral_pairCorr_le_mul x 1 hs₀.le N
      rw [sub_zero] at hle; exact hle.trans_lt hN
    have hev_second : ∀ᶠ N in Filter.atTop,
        (∫ σ in s₀..s, pairCorr x 1 σ N) < (s ^ 2 - s₀ ^ 2) + 2 * ε / 3 := by
      rcases eq_or_lt_of_le hs with rfl | hs_lt
      · exact Filter.Eventually.of_forall fun N ↦ by
          rw [intervalIntegral.integral_same]; linarith
      · set d : ℝ := s - s₀
        have hd : 0 < d := sub_pos.mpr hs_lt
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (3 * d ^ 2 / ε)
        let M : ℕ := max 1 M₀
        have hM1 : 1 ≤ M := le_max_left 1 M₀
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
        have hM_lt : d ^ 2 / (M : ℝ) < ε / 3 := by
          have hgt : 3 * d ^ 2 / ε < (M : ℝ) :=
            hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀)
          rw [div_lt_iff₀ hε] at hgt
          rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 3)]; linarith
        let p : ℕ → ℝ := fun j ↦ s₀ + (j : ℝ) * d / (M : ℝ)
        have hp_mono (j : ℕ) : p j ≤ p (j + 1) := by
          simp only [p]; gcongr; linarith
        have hp_diff (j : ℕ) : p (j + 1) - p j = d / (M : ℝ) := by
          simp only [p]; push_cast; ring
        have hsum_lim : Filter.Tendsto
            (fun N ↦ (d / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x 1 (p (j + 1)) N)
            Filter.atTop (nhds ((s ^ 2 - s₀ ^ 2) + d ^ 2 / (M : ℝ))) := by
          have hterm := tendsto_finsetSum (Finset.range M) fun j _ ↦
            hx (p (j + 1)) (by
              have hnn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * d / (M : ℝ) := by positivity
              simp only [p]; linarith)
          have hval : (d / (M : ℝ)) * ∑ j ∈ Finset.range M, 2 * p (j + 1) =
              (s ^ 2 - s₀ ^ 2) + d ^ 2 / (M : ℝ) := by
            have hconst : (M : ℝ) * (2 * s₀) = ∑ _j ∈ Finset.range M, (2 * s₀) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have h1 : ∑ j ∈ Finset.range M, 2 * p (j + 1) =
                (M : ℝ) * (2 * s₀) + (d / (M : ℝ)) * (2 * ∑ j ∈ Finset.range M, ((j : ℝ) + 1)) := by
              rw [hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [p]; push_cast; ring
            rw [h1, two_mul_sum_range_succ]
            simp only [d]; field_simp [hMpos.ne']; ring
          simpa only [hval] using hterm.const_mul (d / (M : ℝ))
        filter_upwards [hsum_lim.eventually (isOpen_Iio.mem_nhds
          (show (s ^ 2 - s₀ ^ 2) + d ^ 2 / (M : ℝ) < (s ^ 2 - s₀ ^ 2) + 2 * ε / 3 by linarith))]
          with N hN
        have hsplit : (∑ j ∈ Finset.range M, ∫ σ in p j..p (j + 1), pairCorr x 1 σ N) =
            ∫ σ in s₀..s, pairCorr x 1 σ N := by
          rw [← show p 0 = s₀ by simp [p],
            ← show p M = s by simp only [p, d]; field_simp [hMpos.ne']; ring]
          exact intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦
            (monotone_pairCorr x 1 N).intervalIntegrable
        have hle : (∫ σ in s₀..s, pairCorr x 1 σ N) ≤
            (d / (M : ℝ)) * ∑ j ∈ Finset.range M, pairCorr x 1 (p (j + 1)) N := by
          rw [← hsplit, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            hp_diff j ▸ integral_pairCorr_le_mul x 1 (hp_mono j) N
        exact hle.trans_lt hN
    filter_upwards [hev_eq, hev_first, hev_second] with N heq h1 h2
    rw [EReal.coe_lt_coe_iff, heq]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((monotone_pairCorr x 1 N).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := s₀))
      ((monotone_pairCorr x 1 N).intervalIntegrable (μ := MeasureTheory.volume) (a := s₀) (b := s))
    linarith

/-- If $R_2(1; s, N) \to 2s$ for all $s \ge s_0$ (for some $s_0 > 0$), then the sequence is
equidistributed modulo $1$. -/
theorem isEquidistributedModOne_of_tendsto_pairCorr_ge (x : ℕ → ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hx : ∀ s : ℝ, s₀ ≤ s →
      Filter.Tendsto (fun N ↦ pairCorr x 1 s N) Filter.atTop (nhds (2 * s))) :
    Real.IsEquidistributedModOne x := by
  by_contra hnot
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hba, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_Ico_zero_tendsto_ne x hnot
  obtain ⟨ε, hε_pos, hratio⟩ := exists_eps_split_ratio_gt_one ha0 ha1 hb0 hb1 hba
  set R : ℝ := (max (b - ε) 0) ^ 2 / a + (max (1 - b - ε) 0) ^ 2 / (1 - a)
  set δ : ℝ := R - 1
  have hδ : 0 < δ := sub_pos.mpr hratio
  set s : ℝ := max (max s₀ 1) ((1 + s₀ ^ 2) / δ + 1)
  have hs_ge_s₀ : s₀ ≤ s := (le_max_left s₀ 1).trans (le_max_left _ _)
  have hs_ge_one : 1 ≤ s := (le_max_right s₀ 1).trans (le_max_left _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  have hs_big : s ^ 2 + s + s₀ ^ 2 < s ^ 2 * R := by
    have hgt : (1 + s₀ ^ 2) / δ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmul : 1 + s₀ ^ 2 < δ * s := by
      have := (div_lt_iff₀ hδ).mp hgt; linarith
    have hmul2 : s * (1 + s₀ ^ 2) < δ * s ^ 2 := by nlinarith
    have hs0_le : s₀ ^ 2 ≤ s * s₀ ^ 2 := by nlinarith [sq_nonneg s₀]
    have hR_eq : R = 1 + δ := by simp only [δ]; ring
    rw [hR_eq]; nlinarith
  have hlimsup := limsup_localCountSqIntegral_one_le x hs₀ hx hs_ge_s₀
  have hev_upper : ∀ᶠ N in Filter.atTop, localCountSqIntegral x 1 s N < s ^ 2 * R := by
    have hlt : ((s ^ 2 + s + s₀ ^ 2 : ℝ) : EReal) < ((s ^ 2 * R : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr hs_big
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt hlt)] with N hN
    exact EReal.coe_lt_coe_iff.mp hN
  have hnear_lim : Filter.Tendsto
      (fun k ↦ pairCorr x 1 s (φ k) / (φ k : ℝ) + 1 / (φ k : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k ↦ (1 : ℝ) / (φ k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hpc : Filter.Tendsto (fun k ↦ pairCorr x 1 s (φ k)) Filter.atTop (nhds (2 * s)) :=
      (hx s hs_ge_s₀).comp hφ_mono.tendsto_atTop
    have h1 : Filter.Tendsto (fun k ↦ pairCorr x 1 s (φ k) * (1 / (φ k : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hpc.mul hinv
    have h1' : Filter.Tendsto (fun k ↦ pairCorr x 1 s (φ k) / (φ k : ℝ))
        Filter.atTop (nhds 0) := h1.congr fun k ↦ by ring
    simpa only [add_zero] using h1'.add hinv
  have hev_N : ∀ᶠ k in Filter.atTop, 1 ≤ φ k :=
    hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hev_pair : ∀ᶠ k in Filter.atTop,
      pairCorr x 1 s (φ k) / (φ k : ℝ) + 1 / (φ k : ℝ) < (ε / 3) ^ 2 :=
    hnear_lim.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < (ε / 3) ^ 2 by positivity))
  have hev_freq : ∀ᶠ k in Filter.atTop,
      b - ε / 3 < (((Finset.Icc 1 (φ k)).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (φ k : ℝ) ∧
      (((Finset.Icc 1 (φ k)).filter fun n ↦
        0 ≤ Int.fract (x n) ∧ Int.fract (x n) < a).card : ℝ) / (φ k : ℝ) < b + ε / 3 :=
    (hφ_lim.eventually (isOpen_Ioi.mem_nhds (show b - ε / 3 < b by linarith))).and
      (hφ_lim.eventually (isOpen_Iio.mem_nhds (show b < b + ε / 3 by linarith)))
  have hev_up_sub : ∀ᶠ k in Filter.atTop, localCountSqIntegral x 1 s (φ k) < s ^ 2 * R :=
    hφ_mono.tendsto_atTop.eventually hev_upper
  have hnear_lt (t : ℝ) {k : ℕ} (hk1 : 1 ≤ φ k)
      (hpk : pairCorr x 1 s (φ k) / (φ k : ℝ) + 1 / (φ k : ℝ) < (ε / 3) ^ 2) :
      (((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (1 : ℝ))).card : ℝ) / (φ k : ℝ) <
      ε / 3 := by
    have hsq := div_card_near_point_sq_le_pairCorr_add x 1 t s hk1
    have hsq_lt : ((((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (1 : ℝ))).card : ℝ) / (φ k : ℝ)) ^ 2 <
        (ε / 3) ^ 2 := by
      have hr : pairCorr x 1 s (φ k) / (φ k : ℝ) ^ (1 : ℝ) + 1 / (φ k : ℝ) =
          pairCorr x 1 s (φ k) / (φ k : ℝ) + 1 / (φ k : ℝ) := by rw [Real.rpow_one]
      exact (hr ▸ hsq).trans_lt hpk
    have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 (φ k)).filter fun n ↦
        Real.distInt (x n - t) ≤ s / (2 * (φ k : ℝ) ^ (1 : ℝ))).card : ℝ) / (φ k : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hcontra : ∀ᶠ k : ℕ in Filter.atTop, False := by
    filter_upwards [hev_N, hev_pair, hev_freq, hev_up_sub] with k hk1 hpk ⟨hflo, hfhi⟩ hup
    have hlo := localCountSqIntegral_lower_of_near_point_small x 1 ha0 ha1 hs_pos hk1 hflo hfhi
      (hnear_lt 0 hk1 hpk) (hnear_lt a hk1 hpk)
    linarith
  exact hcontra.exists.choose_spec

/-- Every sequence with classical Poissonian pair correlations (`HasPPC`) is equidistributed
modulo $1$. -/
theorem isEquidistributedModOne_of_hasPPC (x : ℕ → ℝ) (hx : HasPPC x) :
    Real.IsEquidistributedModOne x :=
  isEquidistributedModOne_of_tendsto_pairCorr_ge x zero_lt_one fun s hs ↦
    (hasPPC_iff x).mp hx s (lt_of_lt_of_le zero_lt_one hs)

/-! ### Covering and Cauchy–Schwarz master inequality for $I_\alpha(s, N)$ -/

private lemma localCountSqIntegral_le_covering (x : ℕ → ℝ) (α β : ℝ) {s u : ℝ} (hu : 0 < u)
    {M N : ℕ} (hN : 1 ≤ N)
    (hcov : s / (2 * (N : ℝ) ^ α) ≤ (2 * (M : ℝ) + 1) * (u / (2 * (N : ℝ) ^ β))) :
    localCountSqIntegral x α s N ≤
      ((2 * (M : ℝ) + 1) / (N : ℝ) ^ (β - α)) ^ 2 * localCountSqIntegral x β u N := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hNβ : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  set R : ℝ := s / (2 * (N : ℝ) ^ α)
  set r : ℝ := u / (2 * (N : ℝ) ^ β)
  have hr : 0 < r := div_pos hu (by positivity)
  set I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hI_card : (I.card : ℝ) = 2 * (M : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnat : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [hnat]; push_cast; ring
  have hpt (t : ℝ) : (localCountFun x α t s N) ^ 2 ≤
      ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
        ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 := by
    have hsub : ((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - t) ≤ R) ⊆
        I.biUnion fun ℓ ↦ (Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + (ℓ : ℝ) * (2 * r))) ≤ r := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hmem : Int.fract (x n) ∈ torusBall t R :=
        (fract_mem_torusBall_iff (x n) t R).mpr hn.2
      have hmem' := torusBall_subset_iUnion_shift hr hcov hmem
      rw [Set.mem_iUnion₂] at hmem'
      obtain ⟨ℓ, hℓ, hball⟩ := hmem'
      exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr
        ⟨hn.1, (fract_mem_torusBall_iff (x n) _ r).mp hball⟩⟩
    have hcard : (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - t) ≤ R).card : ℝ) ≤
        ∑ ℓ ∈ I, (((Finset.Icc 1 N).filter fun n ↦
          Real.distInt (x n - (t + (ℓ : ℝ) * (2 * r))) ≤ r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hF_le : localCountFun x α t s N ≤
        (1 / (N : ℝ) ^ (β - α)) * ∑ ℓ ∈ I, localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N := by
      rw [localCountFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have hsum_eq : (∑ ℓ ∈ I, localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) =
          (∑ ℓ ∈ I, (((Finset.Icc 1 N).filter fun n ↦
            Real.distInt (x n - (t + (ℓ : ℝ) * (2 * r))) ≤ r).card : ℝ)) /
          (N : ℝ) ^ (1 - β) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [localCountFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [hsum_eq]
      have hpow : (N : ℝ) ^ (β - α) * (N : ℝ) ^ (1 - β) = (N : ℝ) ^ (1 - α) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc (((Finset.Icc 1 N).filter fun n ↦ Real.distInt (x n - t) ≤ R).card : ℝ) /
              (N : ℝ) ^ (1 - α)
          ≤ (∑ ℓ ∈ I, (((Finset.Icc 1 N).filter fun n ↦
              Real.distInt (x n - (t + (ℓ : ℝ) * (2 * r))) ≤ r).card : ℝ)) /
            (N : ℝ) ^ (1 - α) :=
            div_le_div_of_nonneg_right hcard (Real.rpow_pos_of_pos hNpos _).le
        _ = (1 / (N : ℝ) ^ (β - α)) *
              ((∑ ℓ ∈ I, (((Finset.Icc 1 N).filter fun n ↦
                Real.distInt (x n - (t + (ℓ : ℝ) * (2 * r))) ≤ r).card : ℝ)) /
              (N : ℝ) ^ (1 - β)) := by
            rw [← hpow]; ring
    have hsq := pow_le_pow_left₀ (localCountFun_nonneg x α t s N) hF_le 2
    have hcs : (∑ ℓ ∈ I, localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 ≤
        (I.card : ℝ) * ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [mul_pow] at hsq
    rw [hI_card] at hcs
    calc (localCountFun x α t s N) ^ 2
        ≤ (1 / (N : ℝ) ^ (β - α)) ^ 2 *
            (∑ ℓ ∈ I, localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 := hsq
      _ ≤ (1 / (N : ℝ) ^ (β - α)) ^ 2 *
            ((2 * (M : ℝ) + 1) * ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
            ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 := by ring
  have hint_shift (ℓ : ℤ) : IntervalIntegrable
      (fun t ↦ (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2) MeasureTheory.volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_localCountFun_sq x β u N (0 + (ℓ : ℝ) * (2 * r))
        (1 + (ℓ : ℝ) * (2 * r))).comp_add_right ((ℓ : ℝ) * (2 * r))
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2)
      MeasureTheory.volume 0 1 := by
    have h := IntervalIntegrable.sum I fun ℓ _ ↦ hint_shift ℓ
    have hfun : (∑ ℓ ∈ I, fun t ↦ (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2) =
        fun t ↦ ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 := by
      ext t; exact Finset.sum_apply t I _
    rwa [hfun] at h
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
        ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2)
      MeasureTheory.volume 0 1 :=
    hint_sum.const_mul _
  rw [localCountSqIntegral_def]
  calc (∫ t in (0 : ℝ)..1, (localCountFun x α t s N) ^ 2)
      ≤ ∫ t in (0 : ℝ)..1, ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
          ∑ ℓ ∈ I, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 :=
        intervalIntegral.integral_mono zero_le_one (intervalIntegrable_localCountFun_sq x α s N 0 1)
          hint_rhs hpt
    _ = ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
          ∑ ℓ ∈ I, ∫ t in (0 : ℝ)..1, (localCountFun x β (t + (ℓ : ℝ) * (2 * r)) u N) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun ℓ _ ↦ hint_shift ℓ]
    _ = ((2 * (M : ℝ) + 1) / ((N : ℝ) ^ (β - α)) ^ 2) *
          ((I.card : ℝ) * localCountSqIntegral x β u N) := by
        simp_rw [integral_localCountFun_shift_sq_eq, Finset.sum_const, nsmul_eq_mul]
    _ = ((2 * (M : ℝ) + 1) / (N : ℝ) ^ (β - α)) ^ 2 * localCountSqIntegral x β u N := by
        rw [hI_card]; ring

private lemma eventually_sq_le_localCountSqIntegral (x : ℕ → ℝ) {β s : ℝ}
    (hβ0 : 0 ≤ β) (hs0 : 0 < s) (hβ0_s : β = 0 → s ≤ 1) :
    ∀ᶠ N : ℕ in Filter.atTop, s ^ 2 ≤ localCountSqIntegral x β s N := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact sq_le_localCountSqIntegral x 0 hs0.le hN (by simpa only [Real.rpow_zero] using hβ0_s rfl)
  · have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually_ge_atTop s] with N hN hsN
    exact sq_le_localCountSqIntegral x β hs0.le hN hsN

private lemma tendsto_localCountSqIntegral_of_eventually_upper (x : ℕ → ℝ) {β s : ℝ}
    (hβ0 : 0 ≤ β) (hs0 : 0 < s) (hβ0_s : β = 0 → s ≤ 1)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, localCountSqIntegral x β s N < s ^ 2 + ε) :
    Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop (nhds (s ^ 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_sq_le_localCountSqIntegral x hβ0 hs0 hβ0_s).and (hup ε hε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hN₀ N hN
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### Theorem 2: Small-scale sufficiency for $0 \le \beta < 1$ -/

/-- Small-scale sufficiency for weak Poissonian pair correlations: if $0 \le \beta < 1$ and there
exists $s_0 > 0$ such that $R_2(\beta; s, N) \to 2s$ for all $0 < s < s_0$, then the sequence has
$\beta$-PPC. -/
theorem hasBetaPPC_of_small_scales (x : ℕ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      Filter.Tendsto (fun N ↦ pairCorr x β s N) Filter.atTop (nhds (2 * s))) :
    HasBetaPPC x β := by
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := hs₀
  set s₁ : ℝ := min s₀ (1 / 2)
  have hs₁_pos : 0 < s₁ := lt_min hs₀_pos (by norm_num)
  have hI_small : ∀ σ : ℝ, 0 < σ → σ < s₁ →
      Filter.Tendsto (fun N ↦ localCountSqIntegral x β σ N) Filter.atTop (nhds (σ ^ 2)) := by
    have h13 := (integral_equivalence_tfae x hβ0 hβ1.le (s₀ := s₁)
      (fun _ ↦ min_le_right s₀ (1 / 2))).out 1 3
    have hres := h13.mp fun σ hσ0 hσ1 ↦ hs₀ σ hσ0 (hσ1.trans_le (min_le_left _ _))
    simpa only [hβ1, ↓reduceIte] using hres
  have hmain (s : ℝ) (hs0 : 0 < s) (hβ0_s : β = 0 → s ≤ 1) :
      Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N) Filter.atTop (nhds (s ^ 2)) := by
    refine tendsto_localCountSqIntegral_of_eventually_upper x hβ0 hs0 hβ0_s fun ε hε ↦ ?_
    have hratio_lim : Filter.Tendsto
        (fun M : ℕ ↦ ((2 * (M : ℝ) + 1) / (2 * (M : ℝ))) ^ 2 * s ^ 2)
        Filter.atTop (nhds (s ^ 2)) := by
      have h1 : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) + (1 / 2) * (1 / (M : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
      have h2 : Filter.Tendsto (fun M : ℕ ↦ ((1 : ℝ) + (1 / 2) * (1 / (M : ℝ))) ^ 2 * s ^ 2)
          Filter.atTop (nhds (s ^ 2)) := by
        simpa only [one_pow, one_mul] using (h1.pow 2).mul_const (s ^ 2)
      refine h2.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ ?_)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      congr 1; congr 1; field_simp [hMpos.ne']
    have hsmall_M : ∀ᶠ M : ℕ in Filter.atTop, s / (2 * (M : ℝ)) < s₁ := by
      have htend : Filter.Tendsto (fun M : ℕ ↦ (s / 2) * (1 / (M : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (s / 2)
      filter_upwards [htend.eventually (isOpen_Iio.mem_nhds hs₁_pos)] with M hM
      simpa only [show (s / 2) * (1 / (M : ℝ)) = s / (2 * (M : ℝ)) by ring] using hM
    obtain ⟨M, hM1, hM_small, hM_lt⟩ :=
      ((Filter.eventually_ge_atTop 1).and (hsmall_M.and
        (hratio_lim.eventually (isOpen_Iio.mem_nhds
          (show s ^ 2 < s ^ 2 + ε by linarith))))).exists
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    set u : ℝ := s / (2 * (M : ℝ))
    have hu0 : 0 < u := div_pos hs0 (by positivity)
    have hlim_u : Filter.Tendsto (fun N ↦ (2 * (M : ℝ) + 1) ^ 2 * localCountSqIntegral x β u N)
        Filter.atTop (nhds (((2 * (M : ℝ) + 1) / (2 * (M : ℝ))) ^ 2 * s ^ 2)) := by
      have h := (hI_small u hu0 hM_small).const_mul ((2 * (M : ℝ) + 1) ^ 2)
      rwa [show (2 * (M : ℝ) + 1) ^ 2 * u ^ 2 =
        ((2 * (M : ℝ) + 1) / (2 * (M : ℝ))) ^ 2 * s ^ 2 by simp only [u]; ring] at h
    filter_upwards [Filter.eventually_ge_atTop 1,
      hlim_u.eventually (isOpen_Iio.mem_nhds hM_lt)] with N hN hN_lt
    have hNβ : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) β
    have hcov : s / (2 * (N : ℝ) ^ β) ≤ (2 * (M : ℝ) + 1) * (u / (2 * (N : ℝ) ^ β)) := by
      rw [show (2 * (M : ℝ) + 1) * (u / (2 * (N : ℝ) ^ β)) =
        ((2 * (M : ℝ) + 1) / (2 * (M : ℝ))) * (s / (2 * (N : ℝ) ^ β)) by simp only [u]; ring]
      exact le_mul_of_one_le_left (by positivity)
        ((one_le_div (by positivity)).mpr (by linarith))
    have hle := localCountSqIntegral_le_covering x β β hu0 hN hcov
    rw [sub_self, Real.rpow_zero, div_one] at hle
    exact hle.trans_lt hN_lt
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact (hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half x).mpr
      fun s hs0 hs_half ↦ hmain s hs0 (fun _ ↦ hs_half.le.trans (by norm_num))
  · rw [hasBetaPPC_iff_tendsto_localCountSqIntegral x hβ_pos hβ1.le]
    simpa only [hβ1, ↓reduceIte] using fun s hs0 ↦ hmain s hs0 (fun h ↦ absurd h hβ_pos.ne')

/-! ### Theorem 4: Monotonicity of $\beta$-PPC in the parameter $\beta$ -/

private lemma tendsto_two_mul_ceil_add_one_div_rpow {γ : ℝ} (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun N : ℕ ↦ (2 * ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ) + 1) / (N : ℝ) ^ γ)
      Filter.atTop (nhds (1 / c)) := by
  have hrpow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hup : Filter.Tendsto (fun N : ℕ ↦ 1 / c + 3 / (N : ℝ) ^ γ)
      Filter.atTop (nhds (1 / c)) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ γ)⁻¹) Filter.atTop (nhds 0) :=
      hrpow.inv_tendsto_atTop
    have h3 : Filter.Tendsto (fun N : ℕ ↦ 3 * ((N : ℝ) ^ γ)⁻¹) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hinv.const_mul 3
    have h3' : Filter.Tendsto (fun N : ℕ ↦ 3 / (N : ℝ) ^ γ) Filter.atTop (nhds 0) :=
      h3.congr fun N ↦ (div_eq_mul_inv 3 _).symm
    simpa only [add_zero] using tendsto_const_nhds.add h3'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNγ : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) γ
    have hceil_ge : (N : ℝ) ^ γ / (2 * c) ≤ ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    rw [div_le_div_iff₀ hc hNγ]
    have h2 : (N : ℝ) ^ γ / c ≤ 2 * ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil_ge (by norm_num : (0 : ℝ) ≤ 2)
      rwa [show 2 * ((N : ℝ) ^ γ / (2 * c)) = (N : ℝ) ^ γ / c by ring] at this
    have h3 : (N : ℝ) ^ γ ≤ c * (2 * ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNγ : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) γ
    have hceil_lt : ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ) < (N : ℝ) ^ γ / (2 * c) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ hNγ, add_mul, div_mul_cancel₀ _ hNγ.ne']
    have h2 : 2 * ((⌈(N : ℝ) ^ γ / (2 * c)⌉₊ : ℕ) : ℝ) + 1 ≤ (1 / c) * (N : ℝ) ^ γ + 3 := by
      have : 2 * ((N : ℝ) ^ γ / (2 * c)) = (1 / c) * (N : ℝ) ^ γ := by ring
      linarith
    exact h2

/-- Parameter monotonicity for weak Poissonian pair correlations: whenever $0 \le \alpha < \beta
\le 1$, if a sequence has $\beta$-PPC then it also has $\alpha$-PPC. -/
theorem hasBetaPPC_of_lt (x : ℕ → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hx : HasBetaPPC x β) : HasBetaPPC x α := by
  have hβ_pos : 0 < β := hα.trans_lt hαβ
  have hα1 : α < 1 := hαβ.trans_le hβ
  have hγ : 0 < β - α := sub_pos.mpr hαβ
  have hIβ := (hasBetaPPC_iff_tendsto_localCountSqIntegral x hβ_pos hβ).mp hx
  have hmain (s : ℝ) (hs0 : 0 < s) (hα0_s : α = 0 → s ≤ 1) :
      Filter.Tendsto (fun N ↦ localCountSqIntegral x α s N) Filter.atTop (nhds (s ^ 2)) := by
    refine tendsto_localCountSqIntegral_of_eventually_upper x hα hs0 hα0_s fun ε hε ↦ ?_
    rcases lt_or_eq_of_le hβ with hβ_lt | rfl
    · have hIβ_s : Filter.Tendsto (fun N ↦ localCountSqIntegral x β s N)
          Filter.atTop (nhds (s ^ 2)) := by
        simpa only [hβ_lt, ↓reduceIte] using hIβ s hs0
      let M : ℕ → ℕ := fun N ↦ ⌈(N : ℝ) ^ (β - α) / (2 * (1 : ℝ))⌉₊
      have hcoeff := (tendsto_two_mul_ceil_add_one_div_rpow hγ zero_lt_one).pow 2
      have hrhs_lim : Filter.Tendsto
          (fun N ↦ ((2 * (M N : ℝ) + 1) / (N : ℝ) ^ (β - α)) ^ 2 *
            localCountSqIntegral x β s N)
          Filter.atTop (nhds (s ^ 2)) := by
        simpa only [div_one, one_pow, one_mul] using hcoeff.mul hIβ_s
      filter_upwards [Filter.eventually_ge_atTop 1,
        hrhs_lim.eventually (isOpen_Iio.mem_nhds (show s ^ 2 < s ^ 2 + ε by linarith))]
        with N hN hN_lt
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
      have hNβ : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
      have hpow : (N : ℝ) ^ (β - α) * (N : ℝ) ^ α = (N : ℝ) ^ β := by
        rw [← Real.rpow_add hNpos, sub_add_cancel]
      have hcov : s / (2 * (N : ℝ) ^ α) ≤ (2 * (M N : ℝ) + 1) * (s / (2 * (N : ℝ) ^ β)) := by
        have hM_ge : (N : ℝ) ^ (β - α) ≤ 2 * (M N : ℝ) + 1 := by
          have hceil : (N : ℝ) ^ (β - α) / (2 * (1 : ℝ)) ≤ (M N : ℝ) := Nat.le_ceil _
          linarith
        calc s / (2 * (N : ℝ) ^ α)
            = (N : ℝ) ^ (β - α) * (s / (2 * (N : ℝ) ^ β)) := by
              rw [← hpow]; field_simp [hNα.ne', (Real.rpow_pos_of_pos hNpos (β - α)).ne']
          _ ≤ (2 * (M N : ℝ) + 1) * (s / (2 * (N : ℝ) ^ β)) :=
              mul_le_mul_of_nonneg_right hM_ge (by positivity)
      exact (localCountSqIntegral_le_covering x α β hs0 hN hcov).trans_lt hN_lt
    · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * s / ε)
      let K : ℕ := max 1 K₀
      have hK1 : 1 ≤ K := le_max_left 1 K₀
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hsK_lt : s / (K : ℝ) < ε / 2 := by
        have hgt : 2 * s / ε < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_right 1 K₀)
        rw [div_lt_iff₀ hε] at hgt
        rw [div_lt_div_iff₀ hKpos two_pos]; linarith
      have hI1_sK : Filter.Tendsto (fun N ↦ localCountSqIntegral x 1 (s * (K : ℝ)) N)
          Filter.atTop (nhds ((s * (K : ℝ)) ^ 2 + s * (K : ℝ))) := by
        simpa only [lt_irrefl, ↓reduceIte] using hIβ (s * (K : ℝ)) (mul_pos hs0 hKpos)
      let M : ℕ → ℕ := fun N ↦ ⌈(N : ℝ) ^ (1 - α) / (2 * (K : ℝ))⌉₊
      have hcoeff := (tendsto_two_mul_ceil_add_one_div_rpow hγ hKpos).pow 2
      have hrhs_lim : Filter.Tendsto
          (fun N ↦ ((2 * (M N : ℝ) + 1) / (N : ℝ) ^ (1 - α)) ^ 2 *
            localCountSqIntegral x 1 (s * (K : ℝ)) N)
          Filter.atTop (nhds (s ^ 2 + s / (K : ℝ))) := by
        have h := hcoeff.mul hI1_sK
        rwa [show (1 / (K : ℝ)) ^ 2 * ((s * (K : ℝ)) ^ 2 + s * (K : ℝ)) =
          s ^ 2 + s / (K : ℝ) by field_simp [hKpos.ne']] at h
      filter_upwards [Filter.eventually_ge_atTop 1,
        hrhs_lim.eventually (isOpen_Iio.mem_nhds
          (show s ^ 2 + s / (K : ℝ) < s ^ 2 + ε by linarith))] with N hN hN_lt
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
      have hpow : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α = (N : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add hNpos, sub_add_cancel]
      have hcov : s / (2 * (N : ℝ) ^ α) ≤
          (2 * (M N : ℝ) + 1) * (s * (K : ℝ) / (2 * (N : ℝ) ^ (1 : ℝ))) := by
        have hM_ge : (N : ℝ) ^ (1 - α) / (K : ℝ) ≤ 2 * (M N : ℝ) + 1 := by
          have := Nat.le_ceil ((N : ℝ) ^ (1 - α) / (2 * (K : ℝ)))
          have h2 : 2 * ((N : ℝ) ^ (1 - α) / (2 * (K : ℝ))) = (N : ℝ) ^ (1 - α) / (K : ℝ) := by
            ring
          linarith
        calc s / (2 * (N : ℝ) ^ α)
            = ((N : ℝ) ^ (1 - α) / (K : ℝ)) * (s * (K : ℝ) / (2 * (N : ℝ) ^ (1 : ℝ))) := by
              rw [← hpow]; field_simp [hNα.ne', hKpos.ne', (Real.rpow_pos_of_pos hNpos (1 - α)).ne']
          _ ≤ (2 * (M N : ℝ) + 1) * (s * (K : ℝ) / (2 * (N : ℝ) ^ (1 : ℝ))) :=
              mul_le_mul_of_nonneg_right hM_ge (by positivity)
      exact (localCountSqIntegral_le_covering x α 1 (mul_pos hs0 hKpos) hN hcov).trans_lt hN_lt
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact (hasBetaPPC_zero_iff_tendsto_localCountSqIntegral_lt_half x).mpr
      fun s hs0 hs_half ↦ hmain s hs0 (fun _ ↦ hs_half.le.trans (by norm_num))
  · rw [hasBetaPPC_iff_tendsto_localCountSqIntegral x hα_pos hα1.le]
    simpa only [hα1, ↓reduceIte] using fun s hs0 ↦ hmain s hs0 (fun h ↦ absurd h hα_pos.ne')

/-- Every sequence with $\beta$-PPC for some $0 \le \beta \le 1$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_of_hasBetaPPC (x : ℕ → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx : HasBetaPPC x β) : Real.IsEquidistributedModOne x := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact (hasBetaPPC_zero_iff_isEquidistributedModOne x).mp hx
  · exact (hasBetaPPC_zero_iff_isEquidistributedModOne x).mp
      (hasBetaPPC_of_lt x le_rfl hβ_pos hβ1 hx)

end Papers.arxiv_2112_11813
