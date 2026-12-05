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

public import Papers.arxiv_2111_01060.DeletionMap
public import Papers.arxiv_2111_01060.ProbBounds

import all Papers.arxiv_2111_01060.DeletionMap

/-!
# Two-Query Deletion Distribution and Total Error Bounds (Section 3.1, Proposition 4)

This module defines the two-query deletion distribution `twoQueryDelPMF` and proves Proposition 4
from Section 3.1 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for
Locally Decodable and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`),
under standard Lean axioms:

1. **Two-Query Deletion Distribution** (`twoQueryDelPMF`): Step 1 deletes each coordinate in
   `Fin (2 * m)` independently with uniform rate `β ~ U[δ / 8, δ / 4]`; Step 2 independently
   deletes a uniform prefix of length `e₂ ∈ {0, ..., ⌊δ m / 4⌋}`.
2. **Proposition 4** (`twoQueryDelPMF_prob_inter_m_gt_le`, `twoQueryDelPMF_prob_card_gt_le`,
   `badDelProb_twoQueryDelPMF_le`): Exponential tail bounds
   $\Pr[|D \cap [m]| > \delta m] \le \exp(-\delta^2 m / 2)$ and
   $\Pr[|D| > m] \le \exp(-m / 16)$.

## Main declarations

* `Papers.arxiv_2111_01060.twoQueryPrefixSet`, `Papers.arxiv_2111_01060.twoQueryStep1PMF`,
  `Papers.arxiv_2111_01060.twoQueryStep2PMF`, `Papers.arxiv_2111_01060.twoQueryDelPMF`:
  Components and combined 2-query deletion distribution on `Fin (2 * m)`.
* `Papers.arxiv_2111_01060.expect_twoQueryDelPMF`: Expectation decomposition over Step 1 and
  Step 2.
* `Papers.arxiv_2111_01060.twoQueryDelPMF_prob_inter_m_gt_le`,
  `Papers.arxiv_2111_01060.twoQueryDelPMF_prob_card_gt_le`,
  `Papers.arxiv_2111_01060.badDelProb_twoQueryDelPMF_le`,
  `Papers.arxiv_2111_01060.badDelProb_twoQueryDelPMF_le_of_ge`: Total bad-deletion bounds.

## Source correspondence

* Two-query error distribution (`2querylb.tex:6-13`) ↔ `twoQueryStep1PMF`, `twoQueryStep2PMF`,
  `twoQueryDelPMF`.
* Proposition 4 (`\label{prop:total-error-bound-2query}`, `2querylb.tex:17-35`) ↔
  `twoQueryDelPMF_prob_inter_m_gt_le`, `twoQueryDelPMF_prob_card_gt_le`,
  `badDelProb_twoQueryDelPMF_le`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

private theorem card_fin_filter_eq {N : ℕ} {P : ℕ → Prop} [DecidablePred P] {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < N) (hiff : ∀ x, x ∈ s ↔ P x) :
    (Finset.univ.filter fun j : Fin N ↦ P j.1).card = s.card := by
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ (hiff j.1).mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, hs x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x).mp hx⟩, rfl⟩)

/-! ### Two-query deletion distribution -/

/-- Prefix deletion set `{0, ..., e₂ - 1} ⊆ Fin (2 * m)`. -/
def twoQueryPrefixSet (m e₂ : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < e₂

@[simp]
theorem mem_twoQueryPrefixSet_iff {m e₂ : ℕ} {j : Fin (2 * m)} :
    j ∈ twoQueryPrefixSet m e₂ ↔ j.1 < e₂ := by
  simp [twoQueryPrefixSet]

theorem card_twoQueryPrefixSet_le (m e₂ : ℕ) :
    (twoQueryPrefixSet m e₂).card ≤ e₂ := by
  calc
    (twoQueryPrefixSet m e₂).card
      ≤ (Finset.range e₂).card := Finset.card_le_card_of_injOn Fin.val
        (fun j hj ↦ Finset.mem_range.mpr (mem_twoQueryPrefixSet_iff.mp hj))
        (fun _ _ _ _ h ↦ Fin.ext h)
    _ = e₂ := Finset.card_range e₂

/-- Step 1 of the 2-query deletion process: pick `β ~ U[δ / 8, δ / 4]` and delete each bit
in `Fin (2 * m)` independently with probability `β`. -/
noncomputable def twoQueryStep1PMF (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF (Finset (Fin (2 * m))) :=
  uniformRateDelPMF Finset.univ (a := δ / 8) (b := δ / 4)
    (by linarith) (by linarith) (by linarith)

@[simp]
theorem twoQueryStep1PMF_toReal (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (D : Finset (Fin (2 * m))) :
    (twoQueryStep1PMF m hδ0 hδ1 D).toReal =
      uniformRateDelWeight Finset.univ (δ / 8) (δ / 4) D := by
  simp [twoQueryStep1PMF]

/-- Step 2 of the 2-query deletion process: pick `e₂ ∈ {0, ..., ⌊δ m / 4⌋}` uniformly at random
and delete the first `e₂` coordinates. -/
noncomputable def twoQueryStep2PMF (m : ℕ) (δ : ℝ) : PMF (Finset (Fin (2 * m))) :=
  (uniformFintype (Fin (Nat.floor (δ * (m : ℝ) / 4) + 1))).map
    fun e₂ ↦ twoQueryPrefixSet m e₂.1

/-- Combined 2-query deletion distribution on `Fin (2 * m)`: union of `twoQueryStep1PMF` and
`twoQueryStep2PMF`. -/
noncomputable def twoQueryDelPMF (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF (Finset (Fin (2 * m))) :=
  pmfUnion (twoQueryStep1PMF m hδ0 hδ1) (twoQueryStep2PMF m δ)

theorem twoQueryDelPMF_def (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    twoQueryDelPMF m hδ0 hδ1 = pmfUnion (twoQueryStep1PMF m hδ0 hδ1) (twoQueryStep2PMF m δ) := by
  rfl

theorem inIndepDelHull_twoQueryStep1PMF (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    InIndepDelHull (fun _ : Fin (2 * m) ↦ δ / 4) (twoQueryStep1PMF m hδ0 hδ1) := by
  refine (InIndepDelHull.uniformRate Finset.univ (a := δ / 8) (b := δ / 4)
    (by linarith) (by linarith) (by linarith)).mono fun j ↦ ?_
  simp

theorem expect_twoQueryDelPMF (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : Finset (Fin (2 * m)) → ℝ) :
    (∑ D : Finset (Fin (2 * m)), (twoQueryDelPMF m hδ0 hδ1 D).toReal * f D) =
      (((Nat.floor (δ * (m : ℝ) / 4) + 1 : ℕ) : ℝ))⁻¹ *
        ∑ e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1),
          ∑ D₁ : Finset (Fin (2 * m)),
            (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal * f (D₁ ∪ twoQueryPrefixSet m e₂.1) := by
  classical
  rw [twoQueryDelPMF, expect_pmfUnion]
  let N₂ := Nat.floor (δ * (m : ℝ) / 4) + 1
  have hinner : ∀ D₁ : Finset (Fin (2 * m)),
      (∑ D₂ : Finset (Fin (2 * m)), (twoQueryStep2PMF m δ D₂).toReal * f (D₁ ∪ D₂)) =
        ((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂, f (D₁ ∪ twoQueryPrefixSet m e₂.1) := fun D₁ ↦ by
    dsimp only [twoQueryStep2PMF]
    have hpt : ∀ D₂ : Finset (Fin (2 * m)),
        ((uniformFintype (Fin N₂)).map (fun e₂ ↦ twoQueryPrefixSet m e₂.1) D₂).toReal =
          ((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂, if twoQueryPrefixSet m e₂.1 = D₂ then (1 : ℝ) else 0 := by
      intro D₂
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun e₂ _ ↦ by
          split_ifs <;> [exact (uniformFintype _).apply_ne_top e₂; exact ENNReal.zero_ne_top]),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      by_cases h : D₂ = twoQueryPrefixSet m e₂.1
      · simp [h, ENNReal.toReal_inv]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun D₂ _ ↦ by rw [hpt D₂]]
    have hpull : (∑ D₂ : Finset (Fin (2 * m)), (((N₂ : ℝ))⁻¹ *
        ∑ e₂ : Fin N₂, if twoQueryPrefixSet m e₂.1 = D₂ then (1 : ℝ) else 0) * f (D₁ ∪ D₂)) =
        ((N₂ : ℝ))⁻¹ * ∑ D₂ : Finset (Fin (2 * m)), ∑ e₂ : Fin N₂,
          (if twoQueryPrefixSet m e₂.1 = D₂ then (1 : ℝ) else 0) * f (D₁ ∪ D₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
    rw [hpull, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [Finset.sum_eq_single (twoQueryPrefixSet m e₂.1)
      (fun D₂ _ hne ↦ by simp [hne.symm]) (fun hn ↦ (hn (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hinner]
  have h1 : ∀ D₁ : Finset (Fin (2 * m)),
      (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal *
          (((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂, f (D₁ ∪ twoQueryPrefixSet m e₂.1)) =
        ((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂,
          (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal * f (D₁ ∪ twoQueryPrefixSet m e₂.1) :=
    fun D₁ ↦ by rw [mul_left_comm, Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-! ### Proposition 4: total error bounds -/

private theorem twoQueryPrefixSet_card_real_le {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (e₂ : Fin (Nat.floor (δ * (m : ℝ) / 4) + 1)) :
    ((twoQueryPrefixSet m e₂.1).card : ℝ) ≤ δ * (m : ℝ) / 4 := by
  have h1 : ((twoQueryPrefixSet m e₂.1).card : ℝ) ≤ (e₂.1 : ℝ) := by
    exact_mod_cast card_twoQueryPrefixSet_le m e₂.1
  have h2 : (e₂.1 : ℝ) ≤ (Nat.floor (δ * (m : ℝ) / 4) : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp e₂.2
  exact h1.trans (h2.trans (Nat.floor_le (by positivity)))

/-- **Proposition 4, Item 1** (`prop:total-error-bound-2query`, `2querylb.tex:20`):
`Pr[|D ∩ [m]| > δ m] ≤ exp(-δ² m / 2)`. -/
theorem twoQueryDelPMF_prob_inter_m_gt_le (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∑ D : Finset (Fin (2 * m)),
      if δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
        (twoQueryDelPMF m hδ0 hδ1 D).toReal
      else 0) ≤ Real.exp (-δ ^ 2 * (m : ℝ) / 2) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty (Fin (2 * 0)) := ⟨fun j ↦ Nat.not_lt_zero _ j.2⟩
    have hzero : ∀ D : Finset (Fin (2 * 0)),
        (if δ * ((0 : ℕ) : ℝ) < ((D.filter fun j : Fin (2 * 0) ↦ j.1 < 0).card : ℝ) then
          (twoQueryDelPMF 0 hδ0 hδ1 D).toReal else 0) = 0 := fun D ↦ by
      rw [Finset.eq_empty_of_isEmpty D]; simp
    simp_rw [hzero, Finset.sum_const_zero]; positivity
  let S : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < m
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S, hm_pos]⟩
  have hS_card : S.card = m :=
    (card_fin_filter_eq (fun _ hx ↦ by rw [Finset.mem_range] at hx; omega)
      (fun _ ↦ Finset.mem_range)).trans (Finset.card_range m)
  have hrew : (∑ D : Finset (Fin (2 * m)),
      if δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
        (twoQueryDelPMF m hδ0 hδ1 D).toReal else 0) =
      ∑ D : Finset (Fin (2 * m)), (twoQueryDelPMF m hδ0 hδ1 D).toReal *
        if δ * (m : ℝ) < ((D ∩ S).card : ℝ) then 1 else 0 := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    have hfilt : (D.filter fun j : Fin (2 * m) ↦ j.1 < m) = D ∩ S := by ext j; simp [S]
    rw [hfilt]; split_ifs <;> ring
  rw [hrew, expect_twoQueryDelPMF]
  let N₂ := Nat.floor (δ * (m : ℝ) / 4) + 1
  have hstep1 : ∀ e₂ : Fin N₂,
      (∑ D₁ : Finset (Fin (2 * m)), (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal *
        if δ * (m : ℝ) < (((D₁ ∪ twoQueryPrefixSet m e₂.1) ∩ S).card : ℝ) then 1 else 0) ≤
        Real.exp (-δ ^ 2 * (m : ℝ) / 2) := fun e₂ ↦ by
    have he₂_le := twoQueryPrefixSet_card_real_le hδ0 e₂
    have hhoeff := (inIndepDelHull_twoQueryStep1PMF m hδ0 hδ1).card_inter_ge_le_exp
      hS_ne (q := δ / 4) (t := δ * (m : ℝ) / 2) (fun _ _ ↦ le_rfl) (by positivity)
    have hexp_eq : Real.exp (-2 * (δ * (m : ℝ) / 2) ^ 2 / (S.card : ℝ)) =
        Real.exp (-δ ^ 2 * (m : ℝ) / 2) := by
      rw [hS_card]; congr 1; have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [hexp_eq] at hhoeff
    refine le_trans (Finset.sum_le_sum fun D₁ _ ↦ ?_) hhoeff
    split_ifs with hgt hge
    · rw [mul_one]
    · exfalso
      have hsub : ((D₁ ∪ twoQueryPrefixSet m e₂.1) ∩ S).card ≤
          (D₁ ∩ S).card + (twoQueryPrefixSet m e₂.1).card := by
        rw [Finset.union_inter_distrib_right]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_left) _)
      have hsubR : (((D₁ ∪ twoQueryPrefixSet m e₂.1) ∩ S).card : ℝ) ≤
          ((D₁ ∩ S).card : ℝ) + ((twoQueryPrefixSet m e₂.1).card : ℝ) := by exact_mod_cast hsub
      rw [hS_card] at hge; linarith
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · rw [mul_zero]
  calc
    ((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)),
        (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal *
          (if δ * (m : ℝ) < (((D₁ ∪ twoQueryPrefixSet m e₂.1) ∩ S).card : ℝ) then 1 else 0)
      ≤ ((N₂ : ℝ))⁻¹ * ∑ _e₂ : Fin N₂, Real.exp (-δ ^ 2 * (m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₂ _ ↦ hstep1 e₂) (by positivity)
    _ = Real.exp (-δ ^ 2 * (m : ℝ) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Proposition 4, Item 2** (`prop:total-error-bound-2query`, `2querylb.tex:21`):
`Pr[|D| > m] ≤ exp(-m / 16)`. -/
theorem twoQueryDelPMF_prob_card_gt_le (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∑ D : Finset (Fin (2 * m)),
      if m < D.card then (twoQueryDelPMF m hδ0 hδ1 D).toReal else 0) ≤
      Real.exp (-(m : ℝ) / 16) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : IsEmpty (Fin (2 * 0)) := ⟨fun j ↦ Nat.not_lt_zero _ j.2⟩
    have hzero : ∀ D : Finset (Fin (2 * 0)),
        (if 0 < D.card then (twoQueryDelPMF 0 hδ0 hδ1 D).toReal else 0) = 0 := fun D ↦ by
      rw [Finset.eq_empty_of_isEmpty D]; simp
    simp_rw [hzero, Finset.sum_const_zero]; positivity
  let S : Finset (Fin (2 * m)) := Finset.univ
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hS_card : S.card = 2 * m := by simp [S]
  have hrew : (∑ D : Finset (Fin (2 * m)),
      if m < D.card then (twoQueryDelPMF m hδ0 hδ1 D).toReal else 0) =
      ∑ D : Finset (Fin (2 * m)), (twoQueryDelPMF m hδ0 hδ1 D).toReal *
        (if m < D.card then 1 else 0) :=
    Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
  rw [hrew, expect_twoQueryDelPMF]
  let N₂ := Nat.floor (δ * (m : ℝ) / 4) + 1
  have hstep1 : ∀ e₂ : Fin N₂,
      (∑ D₁ : Finset (Fin (2 * m)), (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal *
        if m < (D₁ ∪ twoQueryPrefixSet m e₂.1).card then 1 else 0) ≤
        Real.exp (-(m : ℝ) / 16) := fun e₂ ↦ by
    have he₂_le := twoQueryPrefixSet_card_real_le hδ0 e₂
    have hhoeff := (inIndepDelHull_twoQueryStep1PMF m hδ0 hδ1).card_inter_ge_le_exp
      hS_ne (q := δ / 4) (t := (m : ℝ) / 4) (fun _ _ ↦ le_rfl) (by positivity)
    have hexp_eq : Real.exp (-2 * ((m : ℝ) / 4) ^ 2 / (S.card : ℝ)) =
        Real.exp (-(m : ℝ) / 16) := by
      rw [hS_card]; congr 1; have hm_ne : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm_ne]; ring
    rw [hexp_eq] at hhoeff
    refine le_trans (Finset.sum_le_sum fun D₁ _ ↦ ?_) hhoeff
    split_ifs with hgt hge
    · rw [mul_one]
    · exfalso
      have hsubR : ((D₁ ∪ twoQueryPrefixSet m e₂.1).card : ℝ) ≤
          (D₁.card : ℝ) + ((twoQueryPrefixSet m e₂.1).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hgtR : (m : ℝ) < ((D₁ ∪ twoQueryPrefixSet m e₂.1).card : ℝ) := by exact_mod_cast hgt
      simp only [Finset.inter_univ, S, hS_card, Nat.cast_mul, Nat.cast_ofNat] at hge
      have hδm : δ * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg m) hδ1
      nlinarith
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
    · rw [mul_zero]
  calc
    ((N₂ : ℝ))⁻¹ * ∑ e₂ : Fin N₂, ∑ D₁ : Finset (Fin (2 * m)),
        (twoQueryStep1PMF m hδ0 hδ1 D₁).toReal *
          (if m < (D₁ ∪ twoQueryPrefixSet m e₂.1).card then 1 else 0)
      ≤ ((N₂ : ℝ))⁻¹ * ∑ _e₂ : Fin N₂, Real.exp (-(m : ℝ) / 16) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₂ _ ↦ hstep1 e₂) (by positivity)
    _ = Real.exp (-(m : ℝ) / 16) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Combined bad-deletion probability bound for `twoQueryDelPMF`. -/
theorem badDelProb_twoQueryDelPMF_le (m : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    badDelProb m δ (twoQueryDelPMF m hδ0 hδ1) ≤
      Real.exp (-δ ^ 2 * (m : ℝ) / 2) + Real.exp (-(m : ℝ) / 16) := by
  classical
  have h1 := twoQueryDelPMF_prob_inter_m_gt_le m hδ0 hδ1
  have h2 := twoQueryDelPMF_prob_card_gt_le m hδ0 hδ1
  have hbad_eq : badDelProb m δ (twoQueryDelPMF m hδ0 hδ1) =
      ∑ D : Finset (Fin (2 * m)),
        if IsGoodDelSet m δ D then 0 else (twoQueryDelPMF m hδ0 hδ1 D).toReal := by
    change (∑ D : Finset (Fin (2 * m)),
      if IsGoodDelSet m δ D then 0 else (twoQueryDelPMF m hδ0 hδ1 D).toReal) = _
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    split_ifs <;> rfl
  have hsplit : badDelProb m δ (twoQueryDelPMF m hδ0 hδ1) ≤
      (∑ D : Finset (Fin (2 * m)),
        if δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) then
          (twoQueryDelPMF m hδ0 hδ1 D).toReal else 0) +
      (∑ D : Finset (Fin (2 * m)),
        if m < D.card then (twoQueryDelPMF m hδ0 hδ1 D).toReal else 0) := by
    rw [hbad_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have hnn : 0 ≤ (twoQueryDelPMF m hδ0 hδ1 D).toReal := ENNReal.toReal_nonneg
    by_cases hgood : IsGoodDelSet m δ D
    · simp only [hgood, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hgood, ↓reduceIte]
      have hbad : m < D.card ∨
          δ * (m : ℝ) < ((D.filter fun j : Fin (2 * m) ↦ j.1 < m).card : ℝ) := by
        by_contra hnot; push Not at hnot; exact hgood ⟨hnot.1, hnot.2⟩
      rcases hbad with hm | hδm
      · simp only [hm, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hδm, ↓reduceIte]; split_ifs <;> linarith
  linarith

/-- Explicit codeword-length threshold guaranteeing `badDelProb m δ (twoQueryDelPMF m _ _) ≤ η`. -/
noncomputable def twoQueryBadProbThresh (δ η : ℝ) : ℕ :=
  max (Nat.ceil (2 * Real.log (2 / η) / δ ^ 2)) (Nat.ceil (16 * Real.log (2 / η)))

theorem twoQueryBadProbThresh_def (δ η : ℝ) :
    twoQueryBadProbThresh δ η =
      max (Nat.ceil (2 * Real.log (2 / η) / δ ^ 2)) (Nat.ceil (16 * Real.log (2 / η))) := by
  rfl

theorem twoQueryBadProbThresh_anti {δ η₁ η₂ : ℝ} (hη1 : 0 < η₁) (hη : η₁ ≤ η₂) :
    twoQueryBadProbThresh δ η₂ ≤ twoQueryBadProbThresh δ η₁ := by
  have hη2 : 0 < η₂ := lt_of_lt_of_le hη1 hη
  have hlog : Real.log (2 / η₂) ≤ Real.log (2 / η₁) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hη1 hη)
  rw [twoQueryBadProbThresh_def, twoQueryBadProbThresh_def]
  refine max_le_max (Nat.ceil_mono ?_) (Nat.ceil_mono (by linarith))
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)

theorem badDelProb_twoQueryDelPMF_le_of_ge {m : ℕ} {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hm : twoQueryBadProbThresh δ η ≤ m) :
    badDelProb m δ (twoQueryDelPMF m hδ0.le hδ1) ≤ η := by
  by_cases hη2 : 2 ≤ η
  · have h1 : Real.exp (-δ ^ 2 * (m : ℝ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hpos : (0 : ℝ) ≤ δ ^ 2 * (m : ℝ) := mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg m)
        linarith)
    have h2 : Real.exp (-(m : ℝ) / 16) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by norm_num))
    linarith [badDelProb_twoQueryDelPMF_le m hδ0.le hδ1]
  · have h1 : 2 * Real.log (2 / η) / δ ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hm)
    have h2 : 16 * Real.log (2 / η) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
    have hlog_eq : -Real.log (2 / η) = Real.log (η / 2) := by
      rw [Real.log_div (by norm_num) hη.ne', Real.log_div hη.ne' (by norm_num)]; ring
    have hexp1 : Real.exp (-δ ^ 2 * (m : ℝ) / 2) ≤ η / 2 := by
      have hm1 : 2 * Real.log (2 / η) ≤ δ ^ 2 * (m : ℝ) := by
        rwa [div_le_iff₀ hδsq, mul_comm (m : ℝ) (δ ^ 2)] at h1
      exact (Real.exp_le_exp.mpr (by rw [← hlog_eq]; linarith)).trans_eq
        (Real.exp_log (by positivity))
    have hexp2 : Real.exp (-(m : ℝ) / 16) ≤ η / 2 :=
      (Real.exp_le_exp.mpr (by rw [← hlog_eq]; linarith)).trans_eq (Real.exp_log (by positivity))
    linarith [badDelProb_twoQueryDelPMF_le m hδ0.le hδ1]

end Papers.arxiv_2111_01060
