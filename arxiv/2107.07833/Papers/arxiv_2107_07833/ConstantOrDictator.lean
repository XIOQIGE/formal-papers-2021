module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2107_07833.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant or Dictator Dichotomy for $\varepsilon$-Disjoint Coset Families

Formalization of Section 2.6 of Yuval Filmus's paper on nearly linear Boolean functions on $S_n$,
showing that the coset sum of an $\varepsilon$-disjoint coset family is close either to $0$ (with
error $O(\delta)$) or to a dictator (with error $O(\varepsilon/\delta)$) for every
$\delta \ge \sqrt{\varepsilon}$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.lem_constant_or_dictator`: dichotomy showing that for any
  $(L, \varepsilon)$-disjoint coset family $\mathcal{C}$ and $\delta \ge \sqrt{\varepsilon}$,
  either `cosetSum 𝒞` is $O(\delta)$-close to $0$ in $L_0$ and $L_2$, or there exists a dictator
  $H$ such that `cosetSum 𝒞` is $O(\varepsilon / \delta)$-close to $H$ in $L_0$ and $L_2$.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 2.6 (`\label{sec:constant-or-dictator}`, Lemma `\label{lem:constant-or-dictator}`,
    lines 649–696): `lem_constant_or_dictator`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Private Combinatorial and Moment Helpers -/

section Helpers

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ 1)

private theorem symProb_cosetSum_ne_zero_le {n : ℕ} [NeZero n]
    (𝒞 : Finset (Fin n × Fin n)) :
    symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) ≤ (𝒞.card : ℝ) / (n : ℝ) := by
  rw [← symExpect_cosetSum 𝒞, symProb_def]
  refine symExpect_mono fun π ↦ ?_
  by_cases h : cosetSum 𝒞 π = 0
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [cosetSum_eq_natCast_card_filter] at h ⊢
    have hpos : 0 < (𝒞.filter fun p ↦ π p.1 = p.2).card :=
      Nat.pos_of_ne_zero (by exact_mod_cast h)
    exact_mod_cast hpos

private theorem cosetSum_sub_of_subset {n : ℕ} {𝒞 ℒ : Finset (Fin n × Fin n)} (hℒ : ℒ ⊆ 𝒞)
    (π : Equiv.Perm (Fin n)) :
    cosetSum 𝒞 π - cosetSum ℒ π = cosetSum (𝒞 \ ℒ) π := by
  simp only [cosetSum_apply]
  have hsum := Finset.sum_sdiff hℒ (f := fun p : Fin n × Fin n ↦ permCoord p.1 p.2 π)
  linarith

private theorem nonDisjointCosetPairs_mono {n : ℕ} {𝒜 ℬ : Finset (Fin n × Fin n)}
    (h : 𝒜 ⊆ ℬ) : nonDisjointCosetPairs 𝒜 ⊆ nonDisjointCosetPairs ℬ := by
  intro s hs
  obtain ⟨h2, hπ⟩ := mem_nonDisjointCosetPairs_iff.mp hs
  exact mem_nonDisjointCosetPairs_iff.mpr ⟨Finset.powersetCard_mono h h2, hπ⟩

private theorem two_mul_card_nonDisjointCosetPairs_le_sq {n : ℕ}
    (𝒞 : Finset (Fin n × Fin n)) :
    2 * (nonDisjointCosetPairs 𝒞).card ≤ 𝒞.card * 𝒞.card := by
  rw [two_mul_card_nonDisjointCosetPairs]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product 𝒞 𝒞)

private theorem div_mul_sub_one_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    x / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * x / (n : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hden2 : 0 < (n : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hquad : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by nlinarith
  nlinarith

private theorem two_mul_pairs_div_le {n : ℕ} (hn : 2 ≤ n) {𝒞 : Finset (Fin n × Fin n)} {C : ℝ}
    (hC : ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ C * (n : ℝ) ^ 2) :
    (2 * ((nonDisjointCosetPairs 𝒞).card : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 * C := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (div_mul_sub_one_le hn (by positivity)).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
  linarith

private theorem sq_le_of_sqrt_le {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : Real.sqrt ε ≤ δ) : ε ≤ δ ^ 2 := by
  calc
    ε = Real.sqrt ε ^ 2 := (Real.sq_sqrt hε).symm
    _ ≤ δ ^ 2 := by nlinarith [Real.sqrt_nonneg ε]

private theorem card_nonDisjoint_ordered_eq_sum {n : ℕ} (𝒞 𝒟 : Finset (Fin n × Fin n)) :
    ((𝒞 ×ˢ 𝒟).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2).card =
      ∑ p ∈ 𝒞, (𝒟.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card := by
  simp only [Finset.card_filter, Finset.sum_product]

private theorem nonDisjointCosetPairs_eq_empty_of_eq_one {n : ℕ} (hn : n = 1)
    (𝒞 : Finset (Fin n × Fin n)) : nonDisjointCosetPairs 𝒞 = ∅ := by
  subst hn
  ext s
  simp only [Finset.notMem_empty, iff_false]
  intro hs
  obtain ⟨h2, _⟩ := mem_nonDisjointCosetPairs_iff.mp hs
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp h2
  obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨_, _, h1, _⟩ := pair_mem_nonDisjointCosetPairs_iff.mp hs
  exact h1 (Subsingleton.elim p.1 q.1)

private theorem nonDisjointCosetPairs_row_eq_empty {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (i₀ : Fin n) : nonDisjointCosetPairs (𝒞.filter fun p ↦ p.1 = i₀) = ∅ := by
  ext s
  simp only [Finset.notMem_empty, iff_false]
  intro hs
  obtain ⟨h2, _⟩ := mem_nonDisjointCosetPairs_iff.mp hs
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp h2
  obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hp, hq, h1, _⟩ := pair_mem_nonDisjointCosetPairs_iff.mp hs
  exact h1 ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

private theorem nonDisjointCosetPairs_col_eq_empty {n : ℕ} (𝒞 : Finset (Fin n × Fin n))
    (j₀ : Fin n) : nonDisjointCosetPairs (𝒞.filter fun p ↦ p.2 = j₀) = ∅ := by
  ext s
  simp only [Finset.notMem_empty, iff_false]
  intro hs
  obtain ⟨h2, _⟩ := mem_nonDisjointCosetPairs_iff.mp hs
  obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp h2
  obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨hp, hq, _, h2'⟩ := pair_mem_nonDisjointCosetPairs_iff.mp hs
  exact h2' ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

private theorem card_row_disjoint_le_one {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) (i₀ : Fin n)
    {p : Fin n × Fin n} (hp : p ∈ 𝒞 \ 𝒞.filter fun q ↦ q.1 = i₀) :
    ((𝒞.filter fun q ↦ q.1 = i₀).filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card ≤ 1 := by
  obtain ⟨hp𝒞, hpnot⟩ := Finset.mem_sdiff.mp hp
  have hp1 : p.1 ≠ i₀ := fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hp𝒞, h⟩)
  have hsub : ((𝒞.filter fun q ↦ q.1 = i₀).filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)) ⊆
      {(i₀, p.2)} := by
    intro q hq
    obtain ⟨hqL, hnot⟩ := Finset.mem_filter.mp hq
    have hq1 : q.1 = i₀ := (Finset.mem_filter.mp hqL).2
    have hq2 : q.2 = p.2 := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact absurd ((not_ne_iff.mp h1).trans hq1) hp1
      · exact (not_ne_iff.mp h2).symm
    exact Finset.mem_singleton.mpr (Prod.ext hq1 hq2)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private theorem card_col_disjoint_le_one {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) (j₀ : Fin n)
    {p : Fin n × Fin n} (hp : p ∈ 𝒞 \ 𝒞.filter fun q ↦ q.2 = j₀) :
    ((𝒞.filter fun q ↦ q.2 = j₀).filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card ≤ 1 := by
  obtain ⟨hp𝒞, hpnot⟩ := Finset.mem_sdiff.mp hp
  have hp2 : p.2 ≠ j₀ := fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hp𝒞, h⟩)
  have hsub : ((𝒞.filter fun q ↦ q.2 = j₀).filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)) ⊆
      {(p.1, j₀)} := by
    intro q hq
    obtain ⟨hqL, hnot⟩ := Finset.mem_filter.mp hq
    have hq2 : q.2 = j₀ := (Finset.mem_filter.mp hqL).2
    have hq1 : q.1 = p.1 := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact (not_ne_iff.mp h1).symm
      · exact absurd ((not_ne_iff.mp h2).trans hq2) hp2
    exact Finset.mem_singleton.mpr (Prod.ext hq1 hq2)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private theorem card_sdiff_mul_sub_one_le_card_nonDisjointCosetPairs {n : ℕ}
    {𝒞 ℒ : Finset (Fin n × Fin n)} (hℒ : ℒ ⊆ 𝒞)
    (hline : ∀ p ∈ 𝒞 \ ℒ, (ℒ.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card ≤ 1) :
    (𝒞 \ ℒ).card * (ℒ.card - 1) ≤ (nonDisjointCosetPairs 𝒞).card := by
  let S := ((𝒞 \ ℒ) ×ˢ ℒ).filter fun pq ↦ pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2
  have hle_P : S.card ≤ (nonDisjointCosetPairs 𝒞).card := by
    refine Finset.card_le_card_of_injOn (fun pq ↦ ({pq.1, pq.2} : Finset (Fin n × Fin n))) ?_ ?_
    · intro pq hpq
      obtain ⟨hprod, h1, h2⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hprod
      exact pair_mem_nonDisjointCosetPairs_iff.mpr
        ⟨(Finset.mem_sdiff.mp hp).1, hℒ hq, h1, h2⟩
    · intro pq₁ hpq₁ pq₂ hpq₂ heq
      obtain ⟨hp₁, hq₁⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpq₁).1
      obtain ⟨hp₂, hq₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpq₂).1
      have hp₁_not : pq₁.1 ∉ ℒ := (Finset.mem_sdiff.mp hp₁).2
      have hp₂_not : pq₂.1 ∉ ℒ := (Finset.mem_sdiff.mp hp₂).2
      dsimp only at heq
      have hmem1 : pq₁.1 ∈ ({pq₂.1, pq₂.2} : Finset (Fin n × Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have h1 : pq₁.1 = pq₂.1 := by
        rcases Finset.mem_insert.mp hmem1 with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h ▸ hq₂) hp₁_not
      have hmem2 : pq₁.2 ∈ ({pq₂.1, pq₂.2} : Finset (Fin n × Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h2 : pq₁.2 = pq₂.2 := by
        rcases Finset.mem_insert.mp hmem2 with h | h
        · exact absurd (h ▸ hq₁) hp₂_not
        · exact Finset.mem_singleton.mp h
      exact Prod.ext h1 h2
  have hge_S : (𝒞 \ ℒ).card * (ℒ.card - 1) ≤ S.card := by
    rw [show S.card = ∑ p ∈ 𝒞 \ ℒ, (ℒ.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card from
      card_nonDisjoint_ordered_eq_sum (𝒞 \ ℒ) ℒ]
    have hterm : ∀ p ∈ 𝒞 \ ℒ,
        ℒ.card - 1 ≤ (ℒ.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card := by
      intro p hp
      have hadd := card_filter_add_card_filter_not ℒ (fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2)
      have h1 := hline p hp
      omega
    calc
      (𝒞 \ ℒ).card * (ℒ.card - 1) = ∑ _p ∈ 𝒞 \ ℒ, (ℒ.card - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ 𝒞 \ ℒ, (ℒ.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card :=
        Finset.sum_le_sum hterm
  exact hge_S.trans hle_P

private theorem card_le_of_no_heavy_line {n : ℕ} {L ε δ : ℝ} {𝒞 : Finset (Fin n × Fin n)}
    (h𝒞 : IsEpsDisjointCosetFamily L ε 𝒞) (hεδ : Real.sqrt ε ≤ δ) (hδ : 0 < δ) (hn : 0 < n)
    (hrow : ∀ i : Fin n, ((𝒞.filter fun p ↦ p.1 = i).card : ℝ) < 2 * Real.sqrt L * δ * (n : ℝ))
    (hcol : ∀ j : Fin n, ((𝒞.filter fun p ↦ p.2 = j).card : ℝ) < 2 * Real.sqrt L * δ * (n : ℝ)) :
    (𝒞.card : ℝ) ≤ 8 * Real.sqrt L * δ * (n : ℝ) := by
  obtain ⟨hL, hε, _, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞
  set K₀ : ℝ := 2 * Real.sqrt L
  have hK₀_pos : 0 < K₀ := by positivity
  have hK₀_sq : K₀ ^ 2 = 4 * L := by dsimp [K₀]; rw [mul_pow, Real.sq_sqrt hL.le]; ring
  have hterm : ∀ p ∈ 𝒞,
      (𝒞.card : ℝ) - 2 * K₀ * δ * (n : ℝ) ≤
        ((𝒞.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card : ℝ) := by
    intro p _
    have hsub : (𝒞.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)) ⊆
        (𝒞.filter fun q ↦ q.1 = p.1) ∪ (𝒞.filter fun q ↦ q.2 = p.2) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
      rcases not_and_or.mp hq.2 with h1 | h2
      · exact Or.inl ⟨hq.1, (not_ne_iff.mp h1).symm⟩
      · exact Or.inr ⟨hq.1, (not_ne_iff.mp h2).symm⟩
    have hcompl_nat : (𝒞.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card ≤
        (𝒞.filter fun q ↦ q.1 = p.1).card + (𝒞.filter fun q ↦ q.2 = p.2).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hadd_nat := card_filter_add_card_filter_not 𝒞 (fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    have hcompl : ((𝒞.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card : ℝ) ≤
        ((𝒞.filter fun q ↦ q.1 = p.1).card : ℝ) + ((𝒞.filter fun q ↦ q.2 = p.2).card : ℝ) := by
      exact_mod_cast hcompl_nat
    have hadd : ((𝒞.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card : ℝ) +
        ((𝒞.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card : ℝ) = (𝒞.card : ℝ) := by
      exact_mod_cast hadd_nat
    linarith [hrow p.1, hcol p.2]
  have hlow : (𝒞.card : ℝ) * ((𝒞.card : ℝ) - 2 * K₀ * δ * (n : ℝ)) ≤
      2 * ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have heq : (∑ p ∈ 𝒞, ((𝒞.filter fun q ↦ p.1 ≠ q.1 ∧ p.2 ≠ q.2).card : ℝ)) =
        2 * ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
      rw [← Nat.cast_sum, ← card_nonDisjoint_ordered_eq_sum 𝒞 𝒞,
        ← two_mul_card_nonDisjointCosetPairs 𝒞]
      push_cast; rfl
    linarith
  have hε_le : ε ≤ δ ^ 2 := sq_le_of_sqrt_le hε hεδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhigh : 2 * ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ 2 * L * δ ^ 2 * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 2 * L * (n : ℝ) ^ 2 by positivity)
    linarith
  by_contra hgt
  push Not at hgt
  have hprod : 8 * K₀ ^ 2 * δ ^ 2 * (n : ℝ) ^ 2 <
      (𝒞.card : ℝ) * ((𝒞.card : ℝ) - 2 * K₀ * δ * (n : ℝ)) := by
    have h1 : 0 < 2 * K₀ * δ * (n : ℝ) := by positivity
    nlinarith
  have hpos : 0 < L * δ ^ 2 * (n : ℝ) ^ 2 := by positivity
  rw [hK₀_sq] at hprod
  linarith

private theorem dictator_branch_of_heavy_line {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {L ε δ K : ℝ} {𝒞 ℒ : Finset (Fin n × Fin n)}
    (h𝒞 : IsEpsDisjointCosetFamily L ε 𝒞) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hδ_low : 1 / (Real.sqrt L * (n : ℝ)) ≤ δ) (hK : Real.sqrt L + 4 * L ≤ K)
    (hℒ_sub : ℒ ⊆ 𝒞) (hℒ_empty : nonDisjointCosetPairs ℒ = ∅)
    (hℒ_heavy : 2 * Real.sqrt L * δ * (n : ℝ) ≤ (ℒ.card : ℝ))
    (hline : ∀ p ∈ 𝒞 \ ℒ, (ℒ.filter fun q ↦ ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)).card ≤ 1) :
    ∃ H : Equiv.Perm (Fin n) → ℝ,
      IsPermDictator H ∧
      symProb (fun π ↦ cosetSum 𝒞 π ≠ H π) ≤ K * (ε / δ) ∧
      symExpect (fun π ↦ (cosetSum 𝒞 π - H π) ^ 2) ≤ K * (ε / δ) := by
  obtain ⟨hL, hε, _, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrtL_dn : 1 ≤ Real.sqrt L * δ * (n : ℝ) := by
    have h1 := (div_le_iff₀ (mul_pos hsqrtL_pos hn_pos)).mp hδ_low
    linarith
  have hℒ_ge_one_nat : 1 ≤ ℒ.card := by
    have : (1 : ℝ) ≤ (ℒ.card : ℝ) := by linarith
    exact_mod_cast this
  have hP_low : ((𝒞 \ ℒ).card : ℝ) * (Real.sqrt L * δ * (n : ℝ)) ≤
      ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
    have hnat : ((𝒞 \ ℒ).card : ℝ) * ((ℒ.card : ℝ) - 1) ≤
        ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
      have hcast : (((𝒞 \ ℒ).card * (ℒ.card - 1) : ℕ) : ℝ) ≤
          ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
        exact_mod_cast card_sdiff_mul_sub_one_le_card_nonDisjointCosetPairs hℒ_sub hline
      rw [Nat.cast_mul, Nat.cast_sub hℒ_ge_one_nat, Nat.cast_one] at hcast
      exact hcast
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans hnat
  have hsdiff_div : ((𝒞 \ ℒ).card : ℝ) / (n : ℝ) ≤ Real.sqrt L * (ε / δ) := by
    have hden_pos : 0 < Real.sqrt L * δ * (n : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    have hstep : ((𝒞 \ ℒ).card : ℝ) * (Real.sqrt L * δ * (n : ℝ)) ≤
        Real.sqrt L * (ε / δ) * (n : ℝ) * (Real.sqrt L * δ * (n : ℝ)) := by
      calc
        ((𝒞 \ ℒ).card : ℝ) * (Real.sqrt L * δ * (n : ℝ)) ≤ L * ε * (n : ℝ) ^ 2 :=
          hP_low.trans hpairs
        _ = (Real.sqrt L * Real.sqrt L) * ε * (n : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hL.le]
        _ = Real.sqrt L * (ε / δ) * (n : ℝ) * (Real.sqrt L * δ * (n : ℝ)) := by
          have hδ_ne : δ ≠ 0 := hδ_pos.ne'
          field_simp [hδ_ne]
    exact le_of_mul_le_mul_right hstep hden_pos
  have hε_le_div : ε ≤ ε / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith
  have hdiv_nn : 0 ≤ ε / δ := div_nonneg hε hδ_pos.le
  refine ⟨cosetSum ℒ, isPermDictator_cosetSum_of_nonDisjointCosetPairs_eq_empty hℒ_empty, ?_, ?_⟩
  · have hprob_eq : (fun π ↦ cosetSum 𝒞 π ≠ cosetSum ℒ π) =
        (fun π ↦ cosetSum (𝒞 \ ℒ) π ≠ 0) := by
      ext π; rw [← cosetSum_sub_of_subset hℒ_sub π, sub_ne_zero]
    rw [hprob_eq]
    have h1 := (symProb_cosetSum_ne_zero_le (𝒞 \ ℒ)).trans hsdiff_div
    nlinarith
  · have hexp_eq : (fun π ↦ (cosetSum 𝒞 π - cosetSum ℒ π) ^ 2) =
        (fun π ↦ cosetSum (𝒞 \ ℒ) π ^ 2) := by
      ext π; rw [cosetSum_sub_of_subset hℒ_sub π]
    rw [hexp_eq, symExpect_cosetSum_sq hn (𝒞 \ ℒ)]
    have hP_sdiff : ((nonDisjointCosetPairs (𝒞 \ ℒ)).card : ℝ) ≤ L * ε * (n : ℝ) ^ 2 := by
      have hle : ((nonDisjointCosetPairs (𝒞 \ ℒ)).card : ℝ) ≤
          ((nonDisjointCosetPairs 𝒞).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (nonDisjointCosetPairs_mono Finset.sdiff_subset)
      exact hle.trans hpairs
    have hsec := two_mul_pairs_div_le hn hP_sdiff
    nlinarith

end Helpers

/-! ### Main Constant-or-Dictator Dichotomy -/

/-- For every $L > 0$, there exists $K > 0$ such that for any $(L, \varepsilon)$-disjoint coset
family $\mathcal{C} \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$ ($n \ge 1$) and any
$\delta \ge \sqrt{\varepsilon}$, either `cosetSum 𝒞` is $K \delta$-close to $0$ in both $L_0$ and
$L_2$, or there exists a permutation dictator $H$ such that `cosetSum 𝒞` is
$K (\varepsilon / \delta)$-close to $H$ in both $L_0$ and $L_2$. -/
theorem lem_constant_or_dictator (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (ε δ : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L ε 𝒞 →
        Real.sqrt ε ≤ δ →
        (symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) ≤ K * δ ∧
          symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) ≤ K * δ) ∨
        (∃ H : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator H ∧
          symProb (fun π ↦ cosetSum 𝒞 π ≠ H π) ≤ K * (ε / δ) ∧
          symExpect (fun π ↦ (cosetSum 𝒞 π - H π) ^ 2) ≤ K * (ε / δ)) := by
  let K : ℝ := 1 + 8 * Real.sqrt L + 4 * L + 2 * L ^ 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, fun n _ ε δ 𝒞 h𝒞 hεδ ↦ ?_⟩
  obtain ⟨_, hε, hcard, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞
  have hδ_nn : 0 ≤ δ := (Real.sqrt_nonneg ε).trans hεδ
  have hKdiv_nn : 0 ≤ K * (ε / δ) := mul_nonneg hK_pos.le (div_nonneg hε hδ_nn)
  have htriv_dict : nonDisjointCosetPairs 𝒞 = ∅ →
      ∃ H : Equiv.Perm (Fin n) → ℝ,
        IsPermDictator H ∧
        symProb (fun π ↦ cosetSum 𝒞 π ≠ H π) ≤ K * (ε / δ) ∧
        symExpect (fun π ↦ (cosetSum 𝒞 π - H π) ^ 2) ≤ K * (ε / δ) := fun hempty ↦ by
    refine ⟨cosetSum 𝒞, isPermDictator_cosetSum_of_nonDisjointCosetPairs_eq_empty hempty, ?_, ?_⟩
    · simpa [symProb_false] using hKdiv_nn
    · simpa [symExpect_const] using hKdiv_nn
  by_cases hn1 : n = 1
  · exact Or.inr (htriv_dict (nonDisjointCosetPairs_eq_empty_of_eq_one hn1 𝒞))
  have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases hδ1 : 1 ≤ δ
  · refine Or.inl ⟨?_, ?_⟩
    · have h1 : symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) ≤ 1 := symProb_le_one _
      have hK1 : 1 ≤ K := by dsimp [K]; nlinarith [Real.sqrt_nonneg L]
      nlinarith
    · rw [symExpect_cosetSum_sq hn2 𝒞]
      have hfirst : (𝒞.card : ℝ) / (n : ℝ) ≤ L := (div_le_iff₀ hn_pos).mpr hcard
      have hP_le : ((nonDisjointCosetPairs 𝒞).card : ℝ) ≤ (L ^ 2 / 2) * (n : ℝ) ^ 2 := by
        have hnat : (2 * ((nonDisjointCosetPairs 𝒞).card : ℝ)) ≤ (𝒞.card : ℝ) * (𝒞.card : ℝ) := by
          exact_mod_cast two_mul_card_nonDisjointCosetPairs_le_sq 𝒞
        nlinarith [Nat.cast_nonneg (α := ℝ) 𝒞.card]
      have hsec := two_mul_pairs_div_le hn2 hP_le
      have hKL : L + 2 * L ^ 2 ≤ K := by dsimp [K]; nlinarith [Real.sqrt_nonneg L]
      nlinarith
  push Not at hδ1
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hε_le : ε ≤ δ ^ 2 := sq_le_of_sqrt_le hε hεδ
  by_cases hδ_small : δ < 1 / (Real.sqrt L * (n : ℝ))
  · refine Or.inr (htriv_dict ?_)
    have hprod_lt : Real.sqrt L * (n : ℝ) * δ < 1 := by
      have h1 := (lt_div_iff₀ (mul_pos hsqrtL_pos hn_pos)).mp hδ_small
      linarith
    have hsq_lt : L * δ ^ 2 * (n : ℝ) ^ 2 < 1 := by
      have h1 : (Real.sqrt L * (n : ℝ) * δ) ^ 2 < 1 := by
        have hnn : 0 ≤ Real.sqrt L * (n : ℝ) * δ := by positivity
        nlinarith
      have h2 : (Real.sqrt L * (n : ℝ) * δ) ^ 2 = L * δ ^ 2 * (n : ℝ) ^ 2 := by
        have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
        nlinarith [mul_pow (Real.sqrt L) ((n : ℝ) * δ) 2]
      linarith
    have hP_lt : ((nonDisjointCosetPairs 𝒞).card : ℝ) < 1 := by
      have h1 := mul_le_mul_of_nonneg_left hε_le (show 0 ≤ L * (n : ℝ) ^ 2 by positivity)
      linarith
    have hP_zero : (nonDisjointCosetPairs 𝒞).card = 0 := by
      have : (nonDisjointCosetPairs 𝒞).card < 1 := by exact_mod_cast hP_lt
      omega
    exact Finset.card_eq_zero.mp hP_zero
  push Not at hδ_small
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_small
  by_cases hnoheavy :
      (∀ i : Fin n, ((𝒞.filter fun p ↦ p.1 = i).card : ℝ) < 2 * Real.sqrt L * δ * (n : ℝ)) ∧
      (∀ j : Fin n, ((𝒞.filter fun p ↦ p.2 = j).card : ℝ) < 2 * Real.sqrt L * δ * (n : ℝ))
  · have h𝒞_le : (𝒞.card : ℝ) ≤ 8 * Real.sqrt L * δ * (n : ℝ) :=
      card_le_of_no_heavy_line h𝒞 hεδ hδ_pos (NeZero.pos n) hnoheavy.1 hnoheavy.2
    have hfirst : (𝒞.card : ℝ) / (n : ℝ) ≤ 8 * Real.sqrt L * δ :=
      (div_le_iff₀ hn_pos).mpr h𝒞_le
    refine Or.inl ⟨?_, ?_⟩
    · have h1 := (symProb_cosetSum_ne_zero_le 𝒞).trans hfirst
      have hK8 : 8 * Real.sqrt L ≤ K := by dsimp [K]; nlinarith
      nlinarith
    · rw [symExpect_cosetSum_sq hn2 𝒞]
      have hsec := two_mul_pairs_div_le hn2 hpairs
      have hε_le_δ : ε ≤ δ := by nlinarith
      have hK84 : 8 * Real.sqrt L + 4 * L ≤ K := by dsimp [K]; nlinarith
      nlinarith
  · refine Or.inr ?_
    have hK_heavy : Real.sqrt L + 4 * L ≤ K := by dsimp [K]; nlinarith [Real.sqrt_nonneg L]
    rw [not_and_or] at hnoheavy
    push Not at hnoheavy
    rcases hnoheavy with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
    · exact dictator_branch_of_heavy_line hn2 h𝒞 hδ_pos hδ1 hδ_small hK_heavy
        (Finset.filter_subset _ _) (nonDisjointCosetPairs_row_eq_empty 𝒞 i₀) hi₀
        (fun _ hp ↦ card_row_disjoint_le_one 𝒞 i₀ hp)
    · exact dictator_branch_of_heavy_line hn2 h𝒞 hδ_pos hδ1 hδ_small hK_heavy
        (Finset.filter_subset _ _) (nonDisjointCosetPairs_col_eq_empty 𝒞 j₀) hj₀
        (fun _ hp ↦ card_col_disjoint_le_one 𝒞 j₀ hp)

end Papers.arxiv_2107_07833
