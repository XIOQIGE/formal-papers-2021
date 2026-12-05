module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.TwoQueryErrorDist

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Query Gap Concentration Bound (Section 3.1, Lemma 3 Item 1)

This module proves the gap concentration constant and bound from Lemma 3 Item 1 of Blocki, Cheng,
Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable
Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryGapConst`: Gap concentration factor `c(ε) = 4 ln(1 / ε)`.
* `Papers.arxiv_2111_01060.two_lt_twoQueryGapConst`,
  `Papers.arxiv_2111_01060.one_lt_twoQueryGapConst`: Lower bounds `c(ε) > 2 > 1` for
  `0 < ε ≤ 1 / 2`.
* `Papers.arxiv_2111_01060.twoQueryDelPMF_prob_delPreimage_gap_gt_le`:
  For `k₁ < k₂ < m`, `Pr[|D| ≤ m ∧ d' > c(ε) d] ≤ ε`.

## Source correspondence

* Lemma 3, Item 1 (`\label{lem:distribution}`, `2querylb.tex:43-60`) ↔
  `twoQueryGapConst`, `twoQueryDelPMF_prob_delPreimage_gap_gt_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

private theorem card_inter_add_compl_inter {α : Type*} [DecidableEq α] [Fintype α]
    (D S : Finset α) :
    (D ∩ S).card + (Dᶜ ∩ S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto

private theorem card_fin_filter_eq {N : ℕ} {P : ℕ → Prop} [DecidablePred P] {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < N) (hiff : ∀ x, x ∈ s ↔ P x) :
    (Finset.univ.filter fun j : Fin N ↦ P j.1).card = s.card := by
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ (hiff j.1).mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, hs x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x).mp hx⟩, rfl⟩)

private theorem card_Ioo_fin_eq {N : ℕ} (a b : Fin N) :
    (Finset.Ioo a b).card = b.1 - a.1 - 1 := by
  calc
    (Finset.Ioo a b).card = (Finset.Ioo a.1 b.1).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun _ hj ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hj).1, (Finset.mem_Ioo.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_Ioo.mp hx).2 b.2⟩,
          Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hx).1, (Finset.mem_Ioo.mp hx).2⟩, rfl⟩)
    _ = b.1 - a.1 - 1 := Nat.card_Ioo a.1 b.1

private theorem indepDelWeight_eq_prod {N : ℕ} (p : Fin N → ℝ) (D : Finset (Fin N)) :
    indepDelWeight p D = ∏ j : Fin N, if j ∈ D then p j else 1 - p j := by
  classical
  let w (j : Fin N) (b : Bool) : ℝ := if decide (j ∈ D) = b then 1 else 0
  have hprod : ∀ D' : Finset (Fin N),
      (∏ j : Fin N, w j (decide (j ∈ D'))) = if D' = D then 1 else 0 := fun D' ↦ by
    by_cases hD : D' = D
    · subst hD; simp [w]
    · simp only [hD, ↓reduceIte]
      have hex : ∃ j : Fin N, decide (j ∈ D) ≠ decide (j ∈ D') := by
        by_contra hall; push Not at hall; apply hD; ext j
        simpa using congrArg (· = true) (hall j).symm
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hj₀])
  have hs := sum_indepDelWeight_mul_prod p w
  simp only [hprod, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hs
  rw [hs]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ D <;> simp [w, hj]

private theorem continuous_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_finset_prod_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_indepDelWeight_const (N : ℕ) (D : Finset (Fin N)) :
    Continuous (fun β : ℝ ↦ indepDelWeight (fun _ ↦ β) D) := by
  simp_rw [indepDelWeight_eq_prod]
  exact continuous_finset_prod_local Finset.univ fun j _ ↦ by
    by_cases hj : j ∈ D <;> simp only [hj, ↓reduceIte]
    · exact continuous_id
    · exact continuous_const.sub continuous_id

private theorem card_stop_filter_le_one {N : ℕ} (D : Finset (Fin N)) (k : ℕ)
    {P : Fin N → Prop} [DecidablePred P]
    (hP : ∀ m, P m → m ∉ D ∧ (Dᶜ ∩ Finset.Iio m).card = k) :
    (Finset.univ.filter P).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  obtain ⟨hm1_not, hcard1⟩ := hP m₁ (Finset.mem_filter.mp hm₁).2
  obtain ⟨hm2_not, hcard2⟩ := hP m₂ (Finset.mem_filter.mp hm₂).2
  by_contra hne
  have hlt_sub : ∀ {a b : Fin N}, a < b → a ∉ D →
      (Dᶜ ∩ Finset.Iio a).card < (Dᶜ ∩ Finset.Iio b).card := fun hab ha_not ↦
    Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_Iio.mpr ((Finset.mem_Iio.mp (Finset.mem_inter.mp hx).2).trans hab)⟩).mpr
        ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ha_not, Finset.mem_Iio.mpr hab⟩,
          fun h ↦ (Finset.mem_Iio.mp (Finset.mem_inter.mp h).2).ne rfl⟩)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hlt_sub hlt hm1_not; omega
  · have := hlt_sub hlt hm2_not; omega

/-! ### Lemma 3, Item 1: gap concentration -/

/-- Gap concentration constant `c(ε) = 4 * Real.log (1 / ε)`. -/
noncomputable def twoQueryGapConst (ε : ℝ) : ℝ :=
  4 * Real.log (1 / ε)

theorem twoQueryGapConst_def (ε : ℝ) :
    twoQueryGapConst ε = 4 * Real.log (1 / ε) := by
  rfl

theorem two_lt_twoQueryGapConst {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    2 < twoQueryGapConst ε := by
  have hinv : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hlog : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinv
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  dsimp only [twoQueryGapConst]; linarith

theorem one_lt_twoQueryGapConst {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 < twoQueryGapConst ε :=
  (by norm_num : (1 : ℝ) < 2).trans (two_lt_twoQueryGapConst hε0 hε1)

private theorem prob_delPreimage_gap_gt_fixed_beta {m : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {k₁ k₂ : Fin m} (hk : k₁ < k₂) (e₂ : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1 / 4) :
    (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
      if hD : (D₁ ∪ twoQueryPrefixSet m e₂).card ≤ m then
        if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
            (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₂.1, by omega⟩).1 -
              (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
        then 1 else 0
      else 0) ≤ ε := by
  classical
  let d : ℕ := k₂.1 - k₁.1
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  let c : ℝ := twoQueryGapConst ε
  have hc2 : 2 < c := two_lt_twoQueryGapConst hε0 hε1
  let r : ℕ := Nat.floor (c * (d : ℝ))
  have hr_ge2 : 2 ≤ r := Nat.le_floor (by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    push_cast; nlinarith only [hc2, hd1])
  have hr_lt : c * (d : ℝ) - 1 < (r : ℝ) := by
    have h := Nat.lt_floor_add_one (c * (d : ℝ)); linarith
  have hr_le : (r : ℝ) ≤ c * (d : ℝ) := Nat.floor_le (by positivity)
  have hd_le_r : d ≤ r := by
    by_contra hgt_d
    have h1 : (r : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hgt_d
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hcd_lt : 2 * (d : ℝ) < c * (d : ℝ) := mul_lt_mul_of_pos_right hc2 (by positivity)
    linarith
  have hβ_le1 : β ≤ 1 := by linarith
  let P_stop (p₁ : Fin (2 * m)) (D₁ : Finset (Fin (2 * m))) : Prop :=
    p₁ ∉ D₁ ∧ e₂ ≤ p₁.1 ∧ ((D₁ ∪ twoQueryPrefixSet m e₂) ∩ Finset.Iio p₁).card + k₁.1 = p₁.1
  let S_gap (p₁ : Fin (2 * m)) : Finset (Fin (2 * m)) :=
    Finset.univ.filter fun j : Fin (2 * m) ↦ p₁.1 < j.1 ∧ j.1 ≤ p₁.1 + r
  have hS_card : ∀ p₁ : Fin (2 * m), p₁.1 + r < 2 * m → (S_gap p₁).card = r := fun p₁ hp ↦
    (card_fin_filter_eq (fun x hx ↦ by rw [Finset.mem_Ioc] at hx; omega)
      (fun _ ↦ Finset.mem_Ioc)).trans (by simp)
  have hdom : ∀ D₁ : Finset (Fin (2 * m)),
      (if hD : (D₁ ∪ twoQueryPrefixSet m e₂).card ≤ m then
        if c * (d : ℝ) <
            (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₂.1, by omega⟩).1 -
              (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
        then (1 : ℝ) else 0 else 0) ≤
        ∑ p₁ : Fin (2 * m), if p₁.1 + r < 2 * m then
          (if P_stop p₁ D₁ then 1 else 0) *
            (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0)
        else 0 := by
    intro D₁
    split_ifs with hD hgt
    · let D := D₁ ∪ twoQueryPrefixSet m e₂
      have hD_card : D.card ≤ m := hD
      let k₁' : Fin (2 * m - D.card) := ⟨k₁.1, by have := k₁.2; omega⟩
      let k₂' : Fin (2 * m - D.card) := ⟨k₂.1, by have := k₂.2; omega⟩
      let p₁ := delPreimage D k₁'
      let p₂ := delPreimage D k₂'
      have hr_lt_gap : r < p₂.1 - p₁.1 := by exact_mod_cast (lt_of_le_of_lt hr_le hgt)
      have hp_bound : p₁.1 + r < 2 * m := by have hp2_lt : p₂.1 < 2 * m := p₂.2; omega
      have hp1_eq := (delPreimage_eq_iff D k₁' p₁).mp rfl
      have he₂_le : e₂ ≤ p₁.1 := by
        by_contra hnot
        exact hp1_eq.1 (Finset.mem_union_right D₁ (mem_twoQueryPrefixSet_iff.mpr (by omega)))
      have hP : P_stop p₁ D₁ := ⟨fun h ↦ hp1_eq.1 (Finset.mem_union_left _ h), he₂_le,
        by have := hp1_eq.2; dsimp only [D, k₁'] at this; omega⟩
      have hcompl_le : (Dᶜ ∩ S_gap p₁).card ≤ d - 1 := by
        have hsub : Dᶜ ∩ S_gap p₁ ⊆ (Finset.Ioo k₁' k₂').image (delPreimage D) := by
          intro j hj; rw [Finset.mem_inter, Finset.mem_compl, Finset.mem_filter] at hj
          obtain ⟨idx, hidx⟩ := exists_delPreimage_of_notMem D hj.1
          have h1 : p₁ < j := hj.2.2.1
          have h2 : j < p₂ := by change j.1 < p₂.1; have := hj.2.2.2; omega
          rw [← hidx] at h1 h2
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_Ioo.mpr
            ⟨(delPreimage_strictMono D).lt_iff_lt.mp h1,
             (delPreimage_strictMono D).lt_iff_lt.mp h2⟩, hidx⟩
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans_eq (card_Ioo_fin_eq k₁' k₂'))
      have hD_inter : D ∩ S_gap p₁ = D₁ ∩ S_gap p₁ := by
        ext j; simp only [D, Finset.mem_inter, Finset.mem_union, mem_twoQueryPrefixSet_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, S_gap]
        exact ⟨fun ⟨h, h1, h2⟩ ↦ h.elim (fun hd ↦ ⟨hd, h1, h2⟩) (fun he ↦ by omega),
          fun ⟨hd, h1, h2⟩ ↦ ⟨Or.inl hd, h1, h2⟩⟩
      have hpart_gap := card_inter_add_compl_inter D (S_gap p₁)
      rw [hS_card p₁ hp_bound, hD_inter] at hpart_gap
      have hgap_ge : (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) := by
        have hnat : r - (d - 1) ≤ (D₁ ∩ S_gap p₁).card := by omega
        have hcast : (r : ℝ) - (d : ℝ) + 1 = ((r - (d - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : d - 1 ≤ r), Nat.cast_sub hd_pos, Nat.cast_one]; ring
        rw [hcast]; exact_mod_cast hnat
      have hterm1 : (1 : ℝ) ≤ (if p₁.1 + r < 2 * m then
          (if P_stop p₁ D₁ then 1 else 0) *
            (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0) else 0) := by
        simp [hp_bound, hP, hgap_ge]
      refine hterm1.trans (Finset.single_le_sum (f := fun p ↦ if p.1 + r < 2 * m then
        (if P_stop p D₁ then (1 : ℝ) else 0) *
          (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p).card : ℝ) then 1 else 0) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ p₁))
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hhoeff_gap : ∀ p₁ : Fin (2 * m), p₁.1 + r < 2 * m →
      (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0) ≤ ε := fun p₁ hp_b ↦ by
    have hS_ne : (S_gap p₁).Nonempty := ⟨⟨p₁.1 + 1, by omega⟩, by
      simp only [S_gap, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
    let t : ℝ := (1 - β) * (r : ℝ) - ((d : ℝ) - 1)
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hmargin : c / 8 * (r : ℝ) ≤ t ^ 2 := by
      by_cases hd1 : d = 1
      · have ht_eq : t = (1 - β) * (r : ℝ) := by dsimp only [t]; rw [hd1]; norm_num
        have h1β : (9 : ℝ) / 16 ≤ (1 - β) ^ 2 := by nlinarith only [hβ1]
        have hr_ge_c : c ≤ (3 : ℝ) / 2 * (r : ℝ) := by
          by_cases hc3 : c ≤ 3
          · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
            linarith
          · have hfloor : c - 1 < (r : ℝ) := by
              have h1 := hr_lt; rw [hd1, Nat.cast_one, mul_one] at h1; exact h1
            linarith
        rw [ht_eq, mul_pow]
        nlinarith only [h1β, hr_ge_c, hr_nn, sq_nonneg (r : ℝ)]
      · have hd2 : 2 ≤ d := by omega
        have hc83 : 8 / 3 < c := by
          have hinv : 2 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
          have hlog : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinv
          have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
          dsimp only [c, twoQueryGapConst]; linarith
        have hcd2 : 2 * c - 1 < (r : ℝ) := by
          have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
          nlinarith only [hc2, hr_lt, hd2R]
        have hd_sub : (d : ℝ) - 1 < (r : ℝ) / c := by
          rw [lt_div_iff₀ (by linarith)]; nlinarith only [hc2, hr_lt]
        have hc_inv : (r : ℝ) / c ≤ 3 / 8 * (r : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hc83, hr_nn]
        have h34 : 3 / 4 * (r : ℝ) ≤ (1 - β) * (r : ℝ) := by nlinarith only [hβ1, hr_nn]
        have ht_ge : 3 / 8 * (r : ℝ) ≤ t := by dsimp only [t]; linarith
        have ht_sq : (3 / 8 * (r : ℝ)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
        have hc_r : c ≤ 8 / 13 * (r : ℝ) := by linarith
        nlinarith only [hc_r, ht_sq, hr_nn]
    have ht_nn : 0 ≤ t := by
      dsimp only [t]
      have hd_sub : (d : ℝ) - 1 < (r : ℝ) / c := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith only [hc2, hr_lt]
      have h1βc : 1 ≤ (1 - β) * c := by nlinarith only [hc2, hβ1]
      have hc_inv : (r : ℝ) / c ≤ (1 - β) * (r : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [h1βc, hr_nn]
      linarith
    have hhoeff := indepDelPMF_card_inter_ge_le_exp (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ_le1)
      hS_ne (q := β) (t := t) (fun _ _ ↦ le_rfl) ht_nn
    rw [show β * ((S_gap p₁).card : ℝ) + t = (r : ℝ) - (d : ℝ) + 1 by
      rw [hS_card p₁ hp_b]; dsimp only [t]; ring] at hhoeff
    have hexp_le : Real.exp (-2 * t ^ 2 / ((S_gap p₁).card : ℝ)) ≤ ε := by
      rw [hS_card p₁ hp_b]
      have harg : -2 * t ^ 2 / (r : ℝ) ≤ Real.log ε := by
        have hlog_neg : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv, neg_neg]
        have hc_eq : c / 4 = Real.log (1 / ε) := by dsimp only [c, twoQueryGapConst]; ring
        rw [hlog_neg, ← hc_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]; linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hε0)
    have hsum_eq : (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0) =
        ∑ D₁ : Finset (Fin (2 * m)), if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then
          (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ_le1) D₁).toReal else 0 := by
      refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
      simp only [indepDelPMF_toReal]; split_ifs <;> ring
    rw [hsum_eq]; exact hhoeff.trans hexp_le
  have hfactor : ∀ p₁ : Fin (2 * m), p₁.1 + r < 2 * m →
      (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        ((if P_stop p₁ D₁ then (1 : ℝ) else 0) *
          (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0))) ≤
      (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if P_stop p₁ D₁ then 1 else 0) * ε := fun p₁ hp_b ↦ by
    let g₁ (A : Finset (Fin (2 * m))) : ℝ := if p₁ ∉ A ∧ e₂ ≤ p₁.1 ∧
      ((A ∪ (twoQueryPrefixSet m e₂ ∩ Finset.Iic p₁)) ∩ Finset.Iio p₁).card + k₁.1 = p₁.1
      then 1 else 0
    let g₂ (B : Finset (Fin (2 * m))) : ℝ :=
      if (r : ℝ) - (d : ℝ) + 1 ≤ ((B ∩ S_gap p₁).card : ℝ) then 1 else 0
    have hg1 : ∀ D₁ : Finset (Fin (2 * m)),
        g₁ (D₁ ∩ Finset.Iic p₁) = if P_stop p₁ D₁ then 1 else 0 := fun D₁ ↦ by
      have hinter : ((D₁ ∩ Finset.Iic p₁ ∪ twoQueryPrefixSet m e₂ ∩ Finset.Iic p₁) ∩
          Finset.Iio p₁) = (D₁ ∪ twoQueryPrefixSet m e₂) ∩ Finset.Iio p₁ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Iic, Finset.mem_Iio]
        exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.elim (fun ha ↦ Or.inl ha.1) (fun hb ↦ Or.inr hb.1), hlt⟩,
          fun ⟨h, hlt⟩ ↦
            ⟨h.elim (fun ha ↦ Or.inl ⟨ha, hlt.le⟩) (fun hb ↦ Or.inr ⟨hb, hlt.le⟩), hlt⟩⟩
      dsimp only [g₁, P_stop]; simp only [Finset.mem_inter, Finset.mem_Iic, le_rfl, and_true]
      rw [hinter]
    have hg2 : ∀ D₁ : Finset (Fin (2 * m)),
        g₂ (D₁ ∩ (Finset.Iic p₁)ᶜ) =
          if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0 := fun D₁ ↦ by
      have hinter : (D₁ ∩ (Finset.Iic p₁)ᶜ) ∩ S_gap p₁ = D₁ ∩ S_gap p₁ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_Iic, Finset.mem_filter,
          Finset.mem_univ, true_and, S_gap]
        exact ⟨fun ⟨⟨hd, _⟩, h1, h2⟩ ↦ ⟨hd, h1, h2⟩,
          fun ⟨hd, h1, h2⟩ ↦ ⟨⟨hd, not_le.mpr h1⟩, h1, h2⟩⟩
      dsimp only [g₂]; rw [hinter]
    have hrew_prod : (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        ((if P_stop p₁ D₁ then (1 : ℝ) else 0) *
          (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0))) =
        ∑ D₁ : Finset (Fin (2 * m)),
          (indepDelPMF (fun _ ↦ β) (fun _ ↦ hβ0) (fun _ ↦ hβ_le1) D₁).toReal *
            (g₁ (D₁ ∩ Finset.Iic p₁) * g₂ (D₁ ∩ (Finset.Iic p₁)ᶜ)) :=
      Finset.sum_congr rfl fun D₁ _ ↦ by rw [indepDelPMF_toReal, hg1, hg2]
    rw [hrew_prod, expect_indepDelPMF_inter_compl_mul]
    simp_rw [indepDelPMF_toReal, hg1, hg2]
    exact mul_le_mul_of_nonneg_left (hhoeff_gap p₁ hp_b) (Finset.sum_nonneg fun D₁ _ ↦
      mul_nonneg (indepDelWeight_nonneg (fun _ ↦ hβ0) (fun _ ↦ hβ_le1) D₁)
        (by split_ifs <;> norm_num))
  have huniq : ∀ D₁ : Finset (Fin (2 * m)),
      (∑ p₁ : Fin (2 * m),
        if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then (1 : ℝ) else 0) else 0) ≤ 1 := fun D₁ ↦ by
    let D := D₁ ∪ twoQueryPrefixSet m e₂
    have hle1 := card_stop_filter_le_one D k₁.1
      (P := fun p₁ : Fin (2 * m) ↦ p₁.1 + r < 2 * m ∧ P_stop p₁ D₁) fun p hp ↦ by
        have hp_not : p ∉ D := fun h ↦ (Finset.mem_union.mp h).elim hp.2.1
          (fun hP ↦ by rw [mem_twoQueryPrefixSet_iff] at hP; have := hp.2.2.1; omega)
        have hpart := card_inter_add_compl_inter D (Finset.Iio p)
        rw [Fin.card_Iio] at hpart
        refine ⟨hp_not, ?_⟩
        dsimp only [D] at hpart ⊢
        have := hp.2.2.2; omega
    calc
      (∑ p₁ : Fin (2 * m),
          if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then (1 : ℝ) else 0) else 0)
        = ((Finset.univ.filter fun p₁ : Fin (2 * m) ↦
            p₁.1 + r < 2 * m ∧ P_stop p₁ D₁).card : ℝ) := by
          rw [Finset.card_filter]; push_cast
          exact Finset.sum_congr rfl fun p₁ _ ↦ by
            by_cases h1 : p₁.1 + r < 2 * m <;> by_cases h2 : P_stop p₁ D₁ <;> simp [h1, h2]
      _ ≤ 1 := by exact_mod_cast hle1
  calc
    (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
        if hD : (D₁ ∪ twoQueryPrefixSet m e₂).card ≤ m then
          if c * (d : ℝ) <
              (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₂.1, by omega⟩).1 -
                (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
          then 1 else 0 else 0)
      ≤ ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          ∑ p₁ : Fin (2 * m), if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then (1 : ℝ) else 0) *
            (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0) else 0 :=
        Finset.sum_le_sum fun D₁ _ ↦ mul_le_mul_of_nonneg_left (hdom D₁)
          (indepDelWeight_nonneg (fun _ ↦ hβ0) (fun _ ↦ hβ_le1) D₁)
    _ = ∑ p₁ : Fin (2 * m), ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then (1 : ℝ) else 0) *
            (if (r : ℝ) - (d : ℝ) + 1 ≤ ((D₁ ∩ S_gap p₁).card : ℝ) then 1 else 0) else 0 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ p₁ : Fin (2 * m), (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then 1 else 0) else 0) * ε :=
        Finset.sum_le_sum fun p₁ _ ↦ by
          by_cases hp_b : p₁.1 + r < 2 * m
          · simp only [hp_b, ↓reduceIte]; exact hfactor p₁ hp_b
          · simp [hp_b]
    _ = (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          ∑ p₁ : Fin (2 * m), if p₁.1 + r < 2 * m then (if P_stop p₁ D₁ then (1 : ℝ) else 0)
            else 0) * ε := by
        rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun D₁ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ * 1) * ε :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun D₁ _ ↦
          mul_le_mul_of_nonneg_left (huniq D₁)
            (indepDelWeight_nonneg (fun _ ↦ hβ0) (fun _ ↦ hβ_le1) D₁)) hε0.le
    _ = ε := by simp [sum_indepDelWeight]

/-- **Lemma 3, Item 1** (`lem:distribution`, `2querylb.tex:46, 51-60`):
With `c = 4 * Real.log (1 / ε)`, for `0 < δ ≤ 1`, `0 < ε ≤ 1 / 2`, and `k₁ < k₂ < m`, the
probability that `|D| ≤ m` and `d' > c * d` is at most `ε`. -/
theorem twoQueryDelPMF_prob_delPreimage_gap_gt_le {m : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {k₁ k₂ : Fin m} (hk : k₁ < k₂) :
    (∑ D : Finset (Fin (2 * m)),
      if hD : D.card ≤ m then
        if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
            (((delPreimage D ⟨k₂.1, by omega⟩).1 -
              (delPreimage D ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ) then
          (twoQueryDelPMF m hδ0.le hδ1 D).toReal else 0 else 0) ≤ ε := by
  classical
  have hrew : (∑ D : Finset (Fin (2 * m)), if hD : D.card ≤ m then
        if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
            (((delPreimage D ⟨k₂.1, by omega⟩).1 -
              (delPreimage D ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ) then
          (twoQueryDelPMF m hδ0.le hδ1 D).toReal else 0 else 0) =
      ∑ D : Finset (Fin (2 * m)), (twoQueryDelPMF m hδ0.le hδ1 D).toReal *
        (if hD : D.card ≤ m then if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
            (((delPreimage D ⟨k₂.1, by omega⟩).1 -
              (delPreimage D ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ) then 1 else 0 else 0) :=
    Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  rw [hrew, expect_twoQueryDelPMF]
  let N₂ := Nat.floor (δ * (m : ℝ) / 4) + 1
  have hab : δ / 8 < δ / 4 := by linarith
  have hstep1 : ∀ e₂ : Fin N₂,
      (∑ D₁ : Finset (Fin (2 * m)), (twoQueryStep1PMF m hδ0.le hδ1 D₁).toReal *
        (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
          if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
              (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩).1 -
                (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
          then 1 else 0 else 0)) ≤ ε := fun e₂ ↦ by
    simp_rw [twoQueryStep1PMF_toReal]
    rw [expect_uniformRateDelWeight_eq_integral Finset.univ hab]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hint_f : IntervalIntegrable (fun β : ℝ ↦
        ∑ D₁ : Finset (Fin (2 * m)), indepDelWeight (fun _ ↦ β) D₁ *
          (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
            if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
                (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩).1 -
                  (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
            then 1 else 0 else 0)) MeasureTheory.volume (δ / 8) (δ / 4) :=
      Continuous.intervalIntegrable (continuous_finset_sum_local Finset.univ fun D₁ _ ↦
        (continuous_indepDelWeight_const _ D₁).mul continuous_const) _ _
    have hint_le := intervalIntegral.integral_mono_on hab.le hint_f
      (continuous_const.intervalIntegrable _ _) fun β hβ ↦
      prob_delPreimage_gap_gt_fixed_beta hε0 hε1 hk e₂.1 (by linarith [hβ.1]) (by linarith [hβ.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    calc
      (δ / 4 - δ / 8)⁻¹ * ∫ β in (δ / 8)..(δ / 4), _
        ≤ (δ / 4 - δ / 8)⁻¹ * ((δ / 4 - δ / 8) * ε) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr hab).le)
      _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
  calc
    ((N₂ : ℝ))⁻¹ * (∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)),
        (twoQueryStep1PMF m hδ0.le hδ1 D₁).toReal *
          (if hD : (D₁ ∪ twoQueryPrefixSet m e₂.1).card ≤ m then
            if twoQueryGapConst ε * ((k₂.1 - k₁.1 : ℕ) : ℝ) <
                (((delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₂.1, by omega⟩).1 -
                  (delPreimage (D₁ ∪ twoQueryPrefixSet m e₂.1) ⟨k₁.1, by omega⟩).1 : ℕ) : ℝ)
            then 1 else 0 else 0))
      ≤ ((N₂ : ℝ))⁻¹ * ∑ _e₂ : Fin N₂, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₂ _ ↦ hstep1 e₂) (by positivity)
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end Papers.arxiv_2111_01060
