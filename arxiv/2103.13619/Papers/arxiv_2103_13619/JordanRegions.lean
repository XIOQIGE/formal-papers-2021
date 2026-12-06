module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Papers.arxiv_2103_13619.RegionAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Balanced-Word Asymptotics for Jordan Measurable Regions

This module proves the $o(n^3)$ asymptotic formula of Corollary 3 for general Jordan measurable
subsets $W \subseteq [0, 1) \times [0, 1]$, via dyadic interior and exterior approximations by
finite unions of rectangles from `Papers.arxiv_2103_13619.RegionAsymptotics`:

* `Papers.arxiv_2103_13619.IsJordanMeasurable`: Lebesgue Jordan measurability criterion
  (`Bornology.IsBounded W ∧ MeasureTheory.volume (frontier W) = 0`).
* `Papers.arxiv_2103_13619.card_balancedWordsInRegion_jordan_isLittleO`:
  `#(balancedWordsInRegion n W) = (volume W).toReal / π^2 * n^3 + o(n^3)` as `n → ∞`.

## Main declarations

- `Papers.arxiv_2103_13619.IsJordanMeasurable`
- `Papers.arxiv_2103_13619.isJordanMeasurable_def`
- `Papers.arxiv_2103_13619.card_balancedWordsInRegion_jordan_isLittleO`

## Source correspondence

- `BalancedWords4.tex`, Section 1, Corollary 3 (lines 144–153):
  `Papers.arxiv_2103_13619.IsJordanMeasurable` and
  `Papers.arxiv_2103_13619.card_balancedWordsInRegion_jordan_isLittleO`.

## Formalization Notes

See `Papers/arxiv_2103_13619/RegionErrata.lean` and `README.md#formalization-notes` for the
counterexample showing that the $O(n^2 (\log n)^{15/2})$ remainder stated in Corollary 3 does not
extend to general compact Jordan measurable sets of area zero.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_13619

section JordanRegionAsymptotics

/-- A bounded subset `W : Set (ℝ × ℝ)` whose topological frontier has Lebesgue measure zero
(Lebesgue's criterion for Jordan measurability in `ℝ × ℝ`). -/
@[expose, nolint defsWithUnderscore] def IsJordanMeasurable (W : Set (ℝ × ℝ)) : Prop :=
  Bornology.IsBounded W ∧ MeasureTheory.volume (frontier W) = 0

/-- Definitional characterization of `Papers.arxiv_2103_13619.IsJordanMeasurable`. -/
theorem isJordanMeasurable_def (W : Set (ℝ × ℝ)) :
    IsJordanMeasurable W ↔ Bornology.IsBounded W ∧ MeasureTheory.volume (frontier W) = 0 :=
  Iff.rfl

private noncomputable def dyadicSquare (k : ℕ) (g : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((g.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ×ˢ
    Set.Ico ((g.2 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))

private lemma dyadicSquare_subset_unit {k : ℕ} {g : ℕ × ℕ}
    (hg : g ∈ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)) :
    dyadicSquare k g ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  rcases Finset.mem_product.mp hg with ⟨hg1, hg2⟩
  rw [Finset.mem_range] at hg1 hg2
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have h1 : (((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one h2k).mpr (by exact_mod_cast hg1)
  have h2 : (((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one h2k).mpr (by exact_mod_cast hg2)
  exact ⟨⟨le_trans (by positivity) hx1, hx2.trans_le h1⟩,
    ⟨le_trans (by positivity) hy1, hy2.trans_le h2⟩⟩

private lemma dyadicSquare_succ_subset_div2 (k : ℕ) (g : ℕ × ℕ) :
    dyadicSquare (k + 1) g ⊆ dyadicSquare k (g.1 / 2, g.2 / 2) := by
  have hIco : ∀ a : ℕ, Set.Ico ((a : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))
        (((a + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) ⊆
      Set.Ico (((a / 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
        ((((a / 2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) := fun a x hx ↦ by
    have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have h2k1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast [pow_succ']; rfl
    have hlo : 2 * (a / 2) ≤ a := by omega
    have hhi : a + 1 ≤ 2 * (a / 2 + 1) := by omega
    have hloR : ((a / 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (a : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [h2k1, div_le_div_iff₀ h2k (by positivity)]
      exact_mod_cast (by nlinarith [Nat.pos_of_ne_zero (by positivity : 2 ^ k ≠ 0)] :
        (a / 2) * (2 * 2 ^ k) ≤ a * 2 ^ k)
    have hhiR : ((a + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        ((a / 2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [h2k1, div_le_div_iff₀ (by positivity) h2k]
      exact_mod_cast (Nat.mul_le_mul_right (2 ^ k) hhi).trans_eq (by ring)
    exact ⟨hloR.trans hx.1, hx.2.trans_le hhiR⟩
  exact Set.prod_mono (hIco g.1) (hIco g.2)

private lemma mem_dyadicSquare_of_mem_unit (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    ∃ g ∈ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k), p ∈ dyadicSquare k g := by
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  refine ⟨(⌊p.1 * ((2 ^ k : ℕ) : ℝ)⌋₊, ⌊p.2 * ((2 ^ k : ℕ) : ℝ)⌋₊),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Nat.floor_lt (mul_nonneg hp.1.1 h2k.le)).mpr (by nlinarith [hp.1.2])
  · exact (Nat.floor_lt (mul_nonneg hp.2.1 h2k.le)).mpr (by nlinarith [hp.2.2])
  · rw [div_le_iff₀ h2k]; exact Nat.floor_le (mul_nonneg hp.1.1 h2k.le)
  · rw [lt_div_iff₀ h2k]; push_cast; exact Nat.lt_floor_add_one _
  · rw [div_le_iff₀ h2k]; exact Nat.floor_le (mul_nonneg hp.2.1 h2k.le)
  · rw [lt_div_iff₀ h2k]; push_cast; exact Nat.lt_floor_add_one _

private lemma dist_le_inv_two_pow_of_mem_closure_dyadicSquare {k : ℕ} {g : ℕ × ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ dyadicSquare k g) (hq : q ∈ closure (dyadicSquare k g)) :
    dist q p ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  let B : Set (ℝ × ℝ) :=
    Set.Icc ((g.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ×ˢ
      Set.Icc ((g.2 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
  have hsub : dyadicSquare k g ⊆ B :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  have hB_closed : IsClosed B := isClosed_Icc.prod isClosed_Icc
  have hqB : q ∈ B := closure_minimal hsub hB_closed hq
  have hpB : p ∈ B := hsub hp
  have hlen1 : (((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) -
      ((g.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) = 1 / ((2 ^ k : ℕ) : ℝ) := by
    push_cast; field_simp [h2k.ne']; ring
  have hlen2 : (((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) -
      ((g.2 : ℝ) / ((2 ^ k : ℕ) : ℝ)) = 1 / ((2 ^ k : ℕ) : ℝ) := by
    push_cast; field_simp [h2k.ne']; ring
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  exact ⟨⟨by linarith [hqB.1.1, hpB.1.2, hlen1], by linarith [hqB.1.2, hpB.1.1, hlen1]⟩,
    ⟨by linarith [hqB.2.1, hpB.2.2, hlen2], by linarith [hqB.2.2, hpB.2.1, hlen2]⟩⟩

/-- **Corollary 3 (repaired Jordan-measurable asymptotic, `BalancedWords4.tex:145-149`)**:
for any Jordan measurable subset `W ⊆ [0, 1) × [0, 1]`,
`#(balancedWordsInRegion n W) = (volume W).toReal / π^2 * n^3 + o(n^3)` as `n → ∞`. -/
theorem card_balancedWordsInRegion_jordan_isLittleO {W : Set (ℝ × ℝ)}
    (hW : W ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (hjm : IsJordanMeasurable W) :
    (fun n : ℕ ↦ ((balancedWordsInRegion n W).card : ℝ) -
        (MeasureTheory.volume W).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  classical
  let Q : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  let W₀ : Set (ℝ × ℝ) := W ∩ Q
  have hQ_sub : Q ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono Subset.rfl Set.Ico_subset_Icc_self
  have hWdiff_sub : W \ W₀ ⊆ Set.Ico (0 : ℝ) 1 ×ˢ ({1} : Set ℝ) := by
    rintro ⟨x, y⟩ ⟨hpW, hpnot⟩
    rcases hW hpW with ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    by_contra hy1
    exact hpnot ⟨hpW, hx, hy.1, lt_of_le_of_ne hy.2 (by simpa using hy1)⟩
  have hline_vol : MeasureTheory.volume (Set.Ico (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hW_vol_eq : MeasureTheory.volume W₀ = MeasureTheory.volume W := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hsub : W ⊆ W₀ ∪ (W \ W₀) := fun p hp ↦ by
      by_cases hq : p ∈ Q
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr ⟨hp, fun h ↦ hq h.2⟩
    have hnull : MeasureTheory.volume (W \ W₀) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hWdiff_sub).trans hline_vol.le)
    calc MeasureTheory.volume W ≤ MeasureTheory.volume (W₀ ∪ (W \ W₀)) := measure_mono hsub
      _ ≤ MeasureTheory.volume W₀ + MeasureTheory.volume (W \ W₀) := measure_union_le _ _
      _ = MeasureTheory.volume W₀ := by rw [hnull, add_zero]
  have hvol_int : MeasureTheory.volume (interior W ∩ Q) = MeasureTheory.volume W := by
    have hclo_eq : MeasureTheory.volume (closure W) = MeasureTheory.volume (interior W) := by
      refine le_antisymm ?_ (measure_mono interior_subset_closure)
      have hsub : closure W ⊆ interior W ∪ frontier W := fun p hp ↦ by
        by_cases hi : p ∈ interior W
        · exact Or.inl hi
        · exact Or.inr ⟨hp, hi⟩
      calc MeasureTheory.volume (closure W)
          ≤ MeasureTheory.volume (interior W ∪ frontier W) := measure_mono hsub
        _ ≤ MeasureTheory.volume (interior W) + MeasureTheory.volume (frontier W) :=
            measure_union_le _ _
        _ = MeasureTheory.volume (interior W) := by rw [hjm.2, add_zero]
    have hW_int : MeasureTheory.volume (interior W) = MeasureTheory.volume W :=
      le_antisymm (measure_mono interior_subset)
        ((measure_mono subset_closure).trans hclo_eq.le)
    refine le_antisymm ((measure_mono Set.inter_subset_left).trans hW_int.le) ?_
    have hsub : interior W ⊆ (interior W ∩ Q) ∪ (Set.Ico (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) := by
      rintro ⟨x, y⟩ hp
      by_cases hq : (x, y) ∈ Q
      · exact Or.inl ⟨hp, hq⟩
      · have hxy := hW (interior_subset hp)
        refine Or.inr ⟨hxy.1, ?_⟩
        by_contra hy1
        exact hq ⟨hxy.1, hxy.2.1, lt_of_le_of_ne hxy.2.2 (by simpa using hy1)⟩
    calc MeasureTheory.volume W = MeasureTheory.volume (interior W) := hW_int.symm
      _ ≤ MeasureTheory.volume ((interior W ∩ Q) ∪ (Set.Ico (0 : ℝ) 1 ×ˢ ({1} : Set ℝ))) :=
          measure_mono hsub
      _ ≤ MeasureTheory.volume (interior W ∩ Q) +
            MeasureTheory.volume (Set.Ico (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) := measure_union_le _ _
      _ = MeasureTheory.volume (interior W ∩ Q) := by rw [hline_vol, add_zero]
  have hvol_clo : MeasureTheory.volume (closure W) = MeasureTheory.volume W := by
    have hsub : closure W ⊆ interior W ∪ frontier W := fun p hp ↦ by
      by_cases hi : p ∈ interior W
      · exact Or.inl hi
      · exact Or.inr ⟨hp, hi⟩
    refine le_antisymm ?_ (measure_mono subset_closure)
    calc MeasureTheory.volume (closure W)
        ≤ MeasureTheory.volume (interior W) + MeasureTheory.volume (frontier W) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = MeasureTheory.volume (interior W) := by rw [hjm.2, add_zero]
      _ ≤ MeasureTheory.volume W := measure_mono interior_subset
  let idx : ℕ → Finset (ℕ × ℕ) := fun k ↦ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)
  let inIdx : ℕ → Finset (ℕ × ℕ) := fun k ↦
    (idx k).filter fun g ↦ closure (dyadicSquare k g) ⊆ interior W
  let outIdx : ℕ → Finset (ℕ × ℕ) := fun k ↦
    (idx k).filter fun g ↦ (dyadicSquare k g ∩ W₀).Nonempty
  let I_set : ℕ → Set (ℝ × ℝ) := fun k ↦ ⋃ g ∈ inIdx k, dyadicSquare k g
  let O_set : ℕ → Set (ℝ × ℝ) := fun k ↦ ⋃ g ∈ outIdx k, dyadicSquare k g
  have hI_sub_W0 : ∀ k, I_set k ⊆ W₀ := fun k p hp ↦ by
    rcases Set.mem_iUnion₂.mp hp with ⟨g, hg, hpg⟩
    rcases Finset.mem_filter.mp hg with ⟨hgidx, hclo⟩
    exact ⟨interior_subset (hclo (subset_closure hpg)), dyadicSquare_subset_unit hgidx hpg⟩
  have hW0_sub_O : ∀ k, W₀ ⊆ O_set k := fun k p hp ↦ by
    obtain ⟨g, hg, hpg⟩ := mem_dyadicSquare_of_mem_unit k hp.2
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hg, ⟨p, hpg, hp⟩⟩) hpg
  have hI_mono : Monotone I_set := by
    refine monotone_nat_of_le_succ fun k p hp ↦ ?_
    rcases Set.mem_iUnion₂.mp hp with ⟨g, hg, hpg⟩
    rcases Finset.mem_filter.mp hg with ⟨_, hclo⟩
    obtain ⟨g', hg', hpg'⟩ := mem_dyadicSquare_of_mem_unit (k + 1)
      (dyadicSquare_subset_unit (Finset.mem_filter.mp hg).1 hpg)
    have hsub_sq : dyadicSquare (k + 1) g' ⊆ dyadicSquare k g := by
      have hp_both := Set.mem_inter hpg (dyadicSquare_succ_subset_div2 k g' hpg')
      have hdiv_eq : (g'.1 / 2, g'.2 / 2) = g := by
        have hdisj : ∀ a b : ℕ, a ≠ b →
            Disjoint
              (Set.Ico ((a : ℝ) / ((2 ^ k : ℕ) : ℝ))
                (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
              (Set.Ico ((b : ℝ) / ((2 ^ k : ℕ) : ℝ))
                (((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by
          intro a b hab
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hle : (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤
                ((b : ℝ) / ((2 ^ k : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2k.le
            linarith [hx1.2, hx2.1]
          · have hle : (((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤
                ((a : ℝ) / ((2 ^ k : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2k.le
            linarith [hx1.1, hx2.2]
        have hx := Set.mem_inter hp_both.1 hp_both.2
        have hg1 : g'.1 / 2 = g.1 := by
          by_contra hne
          exact (Set.disjoint_left.mp (hdisj _ _ hne)) hx.2.1 hx.1.1
        have hg2 : g'.2 / 2 = g.2 := by
          by_contra hne
          exact (Set.disjoint_left.mp (hdisj _ _ hne)) hx.2.2 hx.1.2
        exact Prod.ext hg1 hg2
      rw [← hdiv_eq]
      exact dyadicSquare_succ_subset_div2 k g'
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨hg', (closure_mono hsub_sq).trans hclo⟩) hpg'
  have hI_iUnion : (⋃ k : ℕ, I_set k) = interior W ∩ Q := by
    refine subset_antisymm (Set.iUnion_subset fun k p hp ↦ ?_) fun p ⟨hp_int, hpQ⟩ ↦ ?_
    · rcases Set.mem_iUnion₂.mp hp with ⟨g, hg, hpg⟩
      rcases Finset.mem_filter.mp hg with ⟨hgidx, hclo⟩
      exact ⟨hclo (subset_closure hpg), dyadicSquare_subset_unit hgidx hpg⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
      have hinv_lt : 1 / ((2 ^ k : ℕ) : ℝ) < r := by
        simpa [one_div, inv_pow] using hk
      obtain ⟨g, hg, hpg⟩ := mem_dyadicSquare_of_mem_unit k hpQ
      have hclo_sub : closure (dyadicSquare k g) ⊆ interior W := fun q hq ↦
        hball (lt_of_le_of_lt (dist_le_inv_two_pow_of_mem_closure_dyadicSquare hpg hq) hinv_lt)
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_biUnion (Finset.mem_filter.mpr ⟨hg, hclo_sub⟩) hpg⟩
  have hO_anti : Antitone O_set := by
    refine antitone_nat_of_succ_le fun k p hp ↦ ?_
    rcases Set.mem_iUnion₂.mp hp with ⟨g', hg', hpg'⟩
    rcases Finset.mem_filter.mp hg' with ⟨hg'idx, ⟨q₀, hq₀_sq, hq₀_W⟩⟩
    rcases Finset.mem_product.mp hg'idx with ⟨hg'1, hg'2⟩
    rw [Finset.mem_range] at hg'1 hg'2
    have hdiv_idx : (g'.1 / 2, g'.2 / 2) ∈ idx k :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hsub := dyadicSquare_succ_subset_div2 k g'
    exact Set.mem_biUnion
      (Finset.mem_filter.mpr ⟨hdiv_idx, ⟨q₀, hsub hq₀_sq, hq₀_W⟩⟩) (hsub hpg')
  have hO_iInter : (⋂ k : ℕ, O_set k) ⊆ closure W := fun p hp ↦ by
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    have hinv_lt : 1 / ((2 ^ k : ℕ) : ℝ) < r := by
      simpa [one_div, inv_pow] using hk
    rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hp k) with ⟨g, hg, hpg⟩
    rcases (Finset.mem_filter.mp hg).2 with ⟨q₀, hq₀_sq, hq₀_W⟩
    refine ⟨q₀, hq₀_W.1, ?_⟩
    exact lt_of_le_of_lt
      (dist_le_inv_two_pow_of_mem_closure_dyadicSquare hq₀_sq (subset_closure hpg)) hinv_lt
  have hQ_vol1 : MeasureTheory.volume Q = 1 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico]
    simp
  have hW_fin : MeasureTheory.volume W ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono hW).trans <| by
      have hbox_vol : MeasureTheory.volume (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
        simp
      exact hbox_vol.le)
  have htend_I : Filter.Tendsto (fun k ↦ (MeasureTheory.volume (I_set k)).toReal)
      Filter.atTop (nhds (MeasureTheory.volume W).toReal) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := MeasureTheory.volume) hI_mono
    rw [hI_iUnion, hvol_int] at h1
    exact (ENNReal.continuousAt_toReal hW_fin).tendsto.comp h1
  have hO_meas : ∀ k, MeasurableSet (O_set k) := fun k ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico.prod measurableSet_Ico
  have hO0_fin : MeasureTheory.volume (O_set 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by rw [hQ_vol1]; exact ENNReal.one_ne_top) (measure_mono ?_)
    exact Set.iUnion₂_subset fun g hg ↦ dyadicSquare_subset_unit (Finset.mem_filter.mp hg).1
  have htend_O_top : Filter.Tendsto (fun k ↦ MeasureTheory.volume (O_set k))
      Filter.atTop (nhds (MeasureTheory.volume (⋂ k, O_set k))) :=
    MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hO_meas k).nullMeasurableSet) hO_anti
      ⟨0, hO0_fin⟩
  have hInter_eq : MeasureTheory.volume (⋂ k, O_set k) = MeasureTheory.volume W := by
    refine le_antisymm ((measure_mono hO_iInter).trans hvol_clo.le) ?_
    rw [← hW_vol_eq]
    exact measure_mono (Set.subset_iInter hW0_sub_O)
  have htend_O : Filter.Tendsto (fun k ↦ (MeasureTheory.volume (O_set k)).toReal)
      Filter.atTop (nhds (MeasureTheory.volume W).toReal) := by
    rw [hInter_eq] at htend_O_top
    exact (ENNReal.continuousAt_toReal hW_fin).tendsto.comp htend_O_top
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ : 0 < ε * Real.pi ^ 2 / 4 := by positivity
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp (htend_I.eventually (Metric.ball_mem_nhds _ hδ))
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (htend_O.eventually (Metric.ball_mem_nhds _ hδ))
  let k : ℕ := max k₁ k₂
  have hIk_vol : (MeasureTheory.volume W).toReal - (MeasureTheory.volume (I_set k)).toReal <
      ε * Real.pi ^ 2 / 4 := by
    have hd := hk₁ k (le_max_left _ _)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
  have hOk_vol : (MeasureTheory.volume (O_set k)).toReal - (MeasureTheory.volume W).toReal <
      ε * Real.pi ^ 2 / 4 := by
    have hd := hk₂ k (le_max_right _ _)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
  have hI_rect := card_balancedWordsInRegion_biUnion_rect_sub_isBigO (inIdx k)
    (fun g ↦ (g.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (fun g ↦ ((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    (fun g ↦ (g.2 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (fun g ↦ ((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    (Set.iUnion₂_subset fun g hg p hp ↦
      hQ_sub (dyadicSquare_subset_unit (Finset.mem_filter.mp hg).1 hp))
  have hO_rect := card_balancedWordsInRegion_biUnion_rect_sub_isBigO (outIdx k)
    (fun g ↦ (g.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (fun g ↦ ((g.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    (fun g ↦ (g.2 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (fun g ↦ ((g.2 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    (Set.iUnion₂_subset fun g hg p hp ↦
      hQ_sub (dyadicSquare_subset_unit (Finset.mem_filter.mp hg).1 hp))
  have hrpow_o :
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
    have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ))
        =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 15 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp_tendsto
        tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ_pos
    have htend_inv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹)
        Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg n)]
    filter_upwards [Filter.eventually_ge_atTop 2, hlog_o.bound zero_lt_one,
      htend_inv.eventually (gt_mem_nhds hδ_pos)] with n hn hln hinv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hln
    have hpow : (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)
          ≤ ((n : ℝ) ^ (1 / 15 : ℝ)) ^ (15 / 2 : ℝ) :=
            Real.rpow_le_rpow hlog_nn hln (by norm_num)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrt_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hnorm1 : ‖(n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)‖ =
        (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
      Real.norm_of_nonneg (by positivity)
    have hnorm2 : ‖(n : ℝ) ^ 3‖ = (n : ℝ) ^ 3 := Real.norm_of_nonneg (by positivity)
    rw [hnorm1, hnorm2]
    have hsqrt_mul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hinv_le : 1 ≤ δ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hlt : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ < δ := by simpa using hinv
      exact (inv_lt_iff_one_lt_mul₀ hsqrt_pos).mp hlt |>.le
    calc (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)
        ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (δ * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = δ * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by ring
      _ = δ * (n : ℝ) ^ 3 := by rw [hsqrt_mul]; ring
  have hI_o : (fun n : ℕ ↦ ((balancedWordsInRegion n (I_set k)).card : ℝ) -
        (MeasureTheory.volume (I_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := hI_rect.trans_isLittleO hrpow_o
  have hO_o : (fun n : ℕ ↦ ((balancedWordsInRegion n (O_set k)).card : ℝ) -
        (MeasureTheory.volume (O_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := hO_rect.trans_isLittleO hrpow_o
  have hlin_o : (fun n : ℕ ↦ ((n : ℝ) + 1)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ_pos
    have htend_inv2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ)⁻¹) ^ 2)
          Filter.atTop (nhds (2 * (0 : ℝ) ^ 2)) :=
        (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).pow 2).const_mul 2
      rw [show (2 : ℝ) * (0 : ℝ) ^ 2 = 0 by norm_num] at h
      exact h.congr fun n ↦ by simp [div_eq_mul_inv, inv_pow]
    filter_upwards [Filter.eventually_ge_atTop 1, htend_inv2.eventually (gt_mem_nhds hδ_pos)]
      with n hn hbd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : 2 / (n : ℝ) ^ 2 < δ := hbd
    have h3 : (2 : ℝ) ≤ δ * (n : ℝ) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp h2 |>.le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (n : ℝ) + 1 ≤ 2 * (n : ℝ) := h1
      _ ≤ (δ * (n : ℝ) ^ 2) * (n : ℝ) := by gcongr
      _ = δ * (n : ℝ) ^ 3 := by ring
  filter_upwards [(Asymptotics.isLittleO_iff.mp hI_o) (by positivity : 0 < ε / 4),
    (Asymptotics.isLittleO_iff.mp hO_o) (by positivity : 0 < ε / 4),
    (Asymptotics.isLittleO_iff.mp hlin_o) (by positivity : 0 < ε / 4)]
    with n hIn hOn hlin
  have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hcard_lo : ((balancedWordsInRegion n (I_set k)).card : ℝ) ≤
      ((balancedWordsInRegion n W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (balancedWordsInRegion_mono fun p hp ↦ (hI_sub_W0 k hp).1)
  have hcard_hi : ((balancedWordsInRegion n W).card : ℝ) ≤
      ((balancedWordsInRegion n (O_set k)).card : ℝ) + ((n : ℝ) + 1) := by
    have hcard_W0 : (balancedWordsInRegion n W₀).card ≤ (balancedWordsInRegion n (O_set k)).card :=
      Finset.card_le_card (balancedWordsInRegion_mono (hW0_sub_O k))
    have hcard_diff : (balancedWordsInRegion n (W \ W₀)).card ≤ n + 1 :=
      (Finset.card_le_card (balancedWordsInRegion_mono hWdiff_sub)).trans
        (card_balancedWordsInRegion_horizontal_le n ⟨zero_le_one, le_rfl⟩)
    have hunion_card : (balancedWordsInRegion n W).card ≤
        (balancedWordsInRegion n W₀).card + (balancedWordsInRegion n (W \ W₀)).card := by
      have heq : balancedWordsInRegion n W =
          balancedWordsInRegion n W₀ ∪ balancedWordsInRegion n (W \ W₀) := by
        rw [← balancedWordsInRegion_union]
        congr 1; ext p
        exact ⟨fun hp ↦ by by_cases h : p ∈ W₀ <;> [exact Or.inl h; exact Or.inr ⟨hp, h⟩],
          fun h ↦ h.elim And.left And.left⟩
      rw [heq]; exact Finset.card_union_le _ _
    have : ((balancedWordsInRegion n W).card : ℝ) ≤
        ((balancedWordsInRegion n (O_set k)).card : ℝ) + ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hunion_card.trans (Nat.add_le_add hcard_W0 hcard_diff)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hIn' : |((balancedWordsInRegion n (I_set k)).card : ℝ) -
      (MeasureTheory.volume (I_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3| ≤
      (ε / 4) * (n : ℝ) ^ 3 := by
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)] using hIn
  have hOn' : |((balancedWordsInRegion n (O_set k)).card : ℝ) -
      (MeasureTheory.volume (O_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3| ≤
      (ε / 4) * (n : ℝ) ^ 3 := by
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)] using hOn
  have hlin' : (n : ℝ) + 1 ≤ (ε / 4) * (n : ℝ) ^ 3 := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)] using hlin
  have hvol_diff1 :
      ((MeasureTheory.volume W).toReal - (MeasureTheory.volume (I_set k)).toReal) / Real.pi ^ 2 *
          (n : ℝ) ^ 3 ≤ (ε / 4) * (n : ℝ) ^ 3 := by
    have hdiv : ((MeasureTheory.volume W).toReal - (MeasureTheory.volume (I_set k)).toReal) /
        Real.pi ^ 2 ≤ ε / 4 := (div_le_iff₀ hpi2_pos).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hvol_diff2 :
      ((MeasureTheory.volume (O_set k)).toReal - (MeasureTheory.volume W).toReal) / Real.pi ^ 2 *
          (n : ℝ) ^ 3 ≤ (ε / 4) * (n : ℝ) ^ 3 := by
    have hdiv : ((MeasureTheory.volume (O_set k)).toReal - (MeasureTheory.volume W).toReal) /
        Real.pi ^ 2 ≤ ε / 4 := (div_le_iff₀ hpi2_pos).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hI_lo := (abs_le.mp hIn').1
  have hO_hi := (abs_le.mp hOn').2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3), abs_le]
  constructor
  · have hmul : (MeasureTheory.volume W).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3 -
        (MeasureTheory.volume (I_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3 =
        ((MeasureTheory.volume W).toReal - (MeasureTheory.volume (I_set k)).toReal) /
          Real.pi ^ 2 * (n : ℝ) ^ 3 := by ring
    linarith
  · have hmul : (MeasureTheory.volume (O_set k)).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3 -
        (MeasureTheory.volume W).toReal / Real.pi ^ 2 * (n : ℝ) ^ 3 =
        ((MeasureTheory.volume (O_set k)).toReal - (MeasureTheory.volume W).toReal) /
          Real.pi ^ 2 * (n : ℝ) ^ 3 := by ring
    linarith

end JordanRegionAsymptotics

end Papers.arxiv_2103_13619
