/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pedicini Allowable Digit Sets and Greedy / Lazy Real-Base Expansions

This module formalizes Section 7.1 ("Real base expansions over general digit sets") of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`, `Charlier-Cisternino-Dajani.tex`), developing
Pedicini's allowable digit set condition, the greedy and lazy $(\beta, \Delta)$-transformations and
expansions, the dual digit set $\widetilde{\Delta}$, the conjugacy
$L_{\beta, \widetilde{\Delta}} \circ \phi_{\beta, \Delta} =
\phi_{\beta, \Delta} \circ T_{\beta, \Delta}$, and the golden-ratio worked examples.

## Main declarations

1. **Digit set bounds and Pedicini's allowable digit sets**:
   `Papers.«arxiv-2102.08627».digitMax`, `Papers.«arxiv-2102.08627».digitBound`,
   `Papers.«arxiv-2102.08627».IsAllowableDigitSet`,
   `Papers.«arxiv-2102.08627».isAllowableDigitSet_iff_orderEmbOfFin`,
   `Papers.«arxiv-2102.08627».isAllowableDigitSet_of_le_two`.
2. **Dual digit set $\widetilde{\Delta}$ and conjugacy map $\phi_{\beta, \Delta}$**:
   `Papers.«arxiv-2102.08627».dualDigitSet`,
   `Papers.«arxiv-2102.08627».isAllowableDigitSet_dualDigitSet`,
   `Papers.«arxiv-2102.08627».dualDigitSet_dualDigitSet`, `Papers.«arxiv-2102.08627».digitConjMap`,
   `Papers.«arxiv-2102.08627».digitConjHomeomorph`.
3. **Greedy $(\beta, \Delta)$-transformation and expansion**:
   `Papers.«arxiv-2102.08627».greedySetDigit`, `Papers.«arxiv-2102.08627».greedyDigitMap`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_piecewise`,
   `Papers.«arxiv-2102.08627».mapsTo_greedyDigitMap_Ico`,
   `Papers.«arxiv-2102.08627».IsDigitRepresentation`,
   `Papers.«arxiv-2102.08627».greedyDigitSeq`, `Papers.«arxiv-2102.08627».hasSum_greedyDigitSeq`,
   `Papers.«arxiv-2102.08627».IsGreedyDigitExpansion`,
   `Papers.«arxiv-2102.08627».isGreedyDigitExpansion_iff_eq_greedyDigitSeq`.
4. **Lazy $(\beta, \Delta)$-transformation, expansion, and conjugacy**:
   `Papers.«arxiv-2102.08627».lazySetDigit`, `Papers.«arxiv-2102.08627».lazyDigitMap`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_piecewise_zero`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_piecewise`,
   `Papers.«arxiv-2102.08627».mapsTo_lazyDigitMap_Ioc`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_conj_greedyDigitMap`,
   `Papers.«arxiv-2102.08627».lazyDigitSeq`,
   `Papers.«arxiv-2102.08627».hasSum_lazyDigitSeq`,
   `Papers.«arxiv-2102.08627».IsLazyDigitExpansion`,
   `Papers.«arxiv-2102.08627».isLazyDigitExpansion_iff_eq_lazyDigitSeq`.
5. **Worked examples and witnesses**:
   `Papers.«arxiv-2102.08627».goldenGreedyDigitSet`,
   `Papers.«arxiv-2102.08627».isAllowableDigitSet_goldenGreedyDigitSet`,
   `Papers.«arxiv-2102.08627».greedyDigitMap_goldenGreedyDigitSet_branches`,
   `Papers.«arxiv-2102.08627».goldenLazyDigitSet`,
   `Papers.«arxiv-2102.08627».dualDigitSet_goldenGreedyDigitSet`,
   `Papers.«arxiv-2102.08627».isAllowableDigitSet_goldenLazyDigitSet`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_goldenLazyDigitSet_branches`,
   `Papers.«arxiv-2102.08627».lazyDigitMap_goldenLazyDigitSet_conj`,
   `Papers.«arxiv-2102.08627».exists_isAllowableDigitSet`,
   `Papers.«arxiv-2102.08627».not_isAllowableDigitSet_zero_two_three`,
   `Papers.«arxiv-2102.08627».exists_not_isAllowableDigitSet`.

## Source correspondence

Anchored to `Charlier-Cisternino-Dajani.tex` (Section 7.1,
lines 1596–1732):
* Pedicini's allowable digit set condition (Eq. (10)):
  `Papers.«arxiv-2102.08627».IsAllowableDigitSet`,
  `Papers.«arxiv-2102.08627».isAllowableDigitSet_iff_orderEmbOfFin`.
* Greedy $(\beta, \Delta)$-expansion and $T_{\beta, \Delta}$:
  `Papers.«arxiv-2102.08627».greedyDigitMap`,
  `Papers.«arxiv-2102.08627».greedyDigitMap_piecewise`, `Papers.«arxiv-2102.08627».greedyDigitSeq`,
  `Papers.«arxiv-2102.08627».isGreedyDigitExpansion_iff_eq_greedyDigitSeq`.
* Lazy $(\beta, \Delta)$-expansion and $L_{\beta, \Delta}$:
  `Papers.«arxiv-2102.08627».lazyDigitMap`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_piecewise_zero`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_piecewise`,
  `Papers.«arxiv-2102.08627».lazyDigitSeq`,
  `Papers.«arxiv-2102.08627».isLazyDigitExpansion_iff_eq_lazyDigitSeq`.
* Dual digit set $\widetilde{\Delta}$ and conjugacy $\phi_{\beta, \Delta}$:
  `Papers.«arxiv-2102.08627».dualDigitSet`,
  `Papers.«arxiv-2102.08627».isAllowableDigitSet_dualDigitSet`,
  `Papers.«arxiv-2102.08627».digitConjHomeomorph`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_conj_greedyDigitMap`.
* Example 39: `Papers.«arxiv-2102.08627».goldenGreedyDigitSet`,
  `Papers.«arxiv-2102.08627».isAllowableDigitSet_goldenGreedyDigitSet`,
  `Papers.«arxiv-2102.08627».greedyDigitMap_goldenGreedyDigitSet_branches`.
* Example 40: `Papers.«arxiv-2102.08627».goldenLazyDigitSet`,
  `Papers.«arxiv-2102.08627».dualDigitSet_goldenGreedyDigitSet`,
  `Papers.«arxiv-2102.08627».isAllowableDigitSet_goldenLazyDigitSet`,
  `Papers.«arxiv-2102.08627».lazyDigitMap_goldenLazyDigitSet_branches`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Set
open scoped BigOperators

section DigitSetBounds

/-- Maximum digit $d_m$ of a finite real digit set `Δ`, defaulting to `0` when `Δ` is empty. -/
noncomputable def digitMax (Δ : Finset ℝ) : ℝ :=
  if h : Δ.Nonempty then Δ.max' h else 0

lemma digitMax_def (Δ : Finset ℝ) :
    digitMax Δ = if h : Δ.Nonempty then Δ.max' h else 0 := rfl

@[simp, grind =] lemma digitMax_of_nonempty {Δ : Finset ℝ} (h : Δ.Nonempty) :
    digitMax Δ = Δ.max' h := by simp [digitMax, h]

@[simp] lemma digitMax_empty : digitMax (∅ : Finset ℝ) = 0 := by simp [digitMax]

lemma digitMax_mem {Δ : Finset ℝ} (h : Δ.Nonempty) : digitMax Δ ∈ Δ := by
  rw [digitMax_of_nonempty h]; exact Δ.max'_mem h

lemma le_digitMax {Δ : Finset ℝ} {d : ℝ} (hd : d ∈ Δ) : d ≤ digitMax Δ := by
  have h : Δ.Nonempty := ⟨d, hd⟩
  rw [digitMax_of_nonempty h]; exact Δ.le_max' d hd

lemma digitMax_nonneg_of_zero_mem {Δ : Finset ℝ} (h0 : 0 ∈ Δ) : 0 ≤ digitMax Δ :=
  le_digitMax h0

/-- Upper endpoint $d_m / (\beta - 1)$ of the domain of the greedy and lazy
$(\beta, \Delta)$-transformations. -/
noncomputable def digitBound (β : ℝ) (Δ : Finset ℝ) : ℝ := digitMax Δ / (β - 1)

lemma digitBound_def (β : ℝ) (Δ : Finset ℝ) : digitBound β Δ = digitMax Δ / (β - 1) := rfl

lemma digitBound_pos {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) (hmax : 0 < digitMax Δ) :
    0 < digitBound β Δ := div_pos hmax (sub_pos.mpr hβ)

lemma beta_sub_one_mul_digitBound {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) :
    (β - 1) * digitBound β Δ = digitMax Δ := by
  rw [digitBound_def]; exact mul_div_cancel₀ _ (sub_pos.mpr hβ).ne'

lemma beta_mul_digitBound {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) :
    β * digitBound β Δ = digitBound β Δ + digitMax Δ := by
  linarith [beta_sub_one_mul_digitBound (Δ := Δ) hβ]

lemma digitBound_sub_digitMax_div {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) :
    digitBound β Δ - digitMax Δ / β = digitBound β Δ / β := by
  have hβpos := zero_lt_one.trans hβ
  have hmul := beta_mul_digitBound (Δ := Δ) hβ
  field_simp [hβpos.ne']; linarith

lemma digitMax_div_lt_digitBound {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) (hmax : 0 < digitMax Δ) :
    digitMax Δ / β < digitBound β Δ := by
  have hdiff := digitBound_sub_digitMax_div (Δ := Δ) hβ
  have hpos : 0 < digitBound β Δ / β := div_pos (digitBound_pos hβ hmax) (zero_lt_one.trans hβ)
  linarith

/-- Pedicini's allowable digit set condition: `1 < β`, `Δ` is a finite set of nonnegative real
numbers containing `0` and at least one positive digit, and every gap between consecutive elements
of `Δ` is at most $d_m / (\beta - 1)$. -/
def IsAllowableDigitSet (β : ℝ) (Δ : Finset ℝ) : Prop :=
  1 < β ∧ ∃ h : Δ.Nonempty, Δ.min' h = 0 ∧ 0 < Δ.max' h ∧
    ∀ a ∈ Δ, ∀ b ∈ Δ, a < b → (∀ c ∈ Δ, ¬ (a < c ∧ c < b)) →
      b - a ≤ Δ.max' h / (β - 1)

lemma isAllowableDigitSet_def (β : ℝ) (Δ : Finset ℝ) :
    IsAllowableDigitSet β Δ =
      (1 < β ∧ ∃ h : Δ.Nonempty, Δ.min' h = 0 ∧ 0 < Δ.max' h ∧
        ∀ a ∈ Δ, ∀ b ∈ Δ, a < b → (∀ c ∈ Δ, ¬ (a < c ∧ c < b)) →
          b - a ≤ Δ.max' h / (β - 1)) := rfl

@[simp, grind =] lemma isAllowableDigitSet_iff {β : ℝ} {Δ : Finset ℝ} :
    IsAllowableDigitSet β Δ ↔
      1 < β ∧ ∃ h : Δ.Nonempty, Δ.min' h = 0 ∧ 0 < Δ.max' h ∧
        ∀ a ∈ Δ, ∀ b ∈ Δ, a < b → (∀ c ∈ Δ, ¬ (a < c ∧ c < b)) →
          b - a ≤ Δ.max' h / (β - 1) := .rfl

namespace IsAllowableDigitSet

lemma one_lt {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : 1 < β := h.1
lemma pos {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : 0 < β := zero_lt_one.trans h.1
lemma nonempty {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : Δ.Nonempty := h.2.choose
lemma min'_eq_zero {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) :
    Δ.min' h.nonempty = 0 := h.2.choose_spec.1
lemma zero_mem {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : 0 ∈ Δ := by
  rw [← h.min'_eq_zero]; exact Δ.min'_mem h.nonempty
lemma nonneg {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) {d : ℝ} (hd : d ∈ Δ) :
    0 ≤ d := by rw [← h.min'_eq_zero]; exact Δ.min'_le d hd
lemma digitMax_pos {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : 0 < digitMax Δ := by
  rw [digitMax_of_nonempty h.nonempty]; exact h.2.choose_spec.2.1
lemma digitBound_pos {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) :
    0 < digitBound β Δ := Papers.arxiv_2102_08627.digitBound_pos h.one_lt h.digitMax_pos

lemma two_le_card {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) : 2 ≤ Δ.card := by
  have hsub : ({0, digitMax Δ} : Finset ℝ) ⊆ Δ := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.zero_mem
    · exact digitMax_mem h.nonempty
  calc 2 = ({0, digitMax Δ} : Finset ℝ).card := (Finset.card_pair h.digitMax_pos.ne).symm
    _ ≤ Δ.card := Finset.card_le_card hsub

lemma gap_le {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {a b : ℝ} (ha : a ∈ Δ) (hb : b ∈ Δ) (hab : a < b) (hgap : ∀ c ∈ Δ, ¬ (a < c ∧ c < b)) :
    b - a ≤ digitBound β Δ := by
  rw [digitBound_def, digitMax_of_nonempty h.nonempty]
  exact h.2.choose_spec.2.2 a ha b hb hab hgap

end IsAllowableDigitSet

/-- Equivalence between `IsAllowableDigitSet` and the sorted-enumeration formulation
$0 = d_0 < d_1 < \dots < d_m$ with $m \ge 1$ and $\max_k (d_{k+1} - d_k) \le d_m / (\beta - 1)$. -/
theorem isAllowableDigitSet_iff_orderEmbOfFin {β : ℝ} {Δ : Finset ℝ} :
    IsAllowableDigitSet β Δ ↔
      1 < β ∧ ∃ hc : 2 ≤ Δ.card,
        let d := Δ.orderEmbOfFin rfl
        d ⟨0, by omega⟩ = 0 ∧
        ∀ k : ℕ, (hk : k + 1 < Δ.card) →
          d ⟨k + 1, hk⟩ - d ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
            d ⟨Δ.card - 1, by omega⟩ / (β - 1) := by
  constructor
  · intro h
    have hc : 2 ≤ Δ.card := h.two_le_card
    refine ⟨h.one_lt, hc, ?_, ?_⟩
    · rw [Finset.orderEmbOfFin_zero rfl (by omega)]; exact h.min'_eq_zero
    · intro k hk
      set d := Δ.orderEmbOfFin rfl
      rw [Finset.orderEmbOfFin_last rfl (by omega)]
      refine h.2.choose_spec.2.2 (d ⟨k, Nat.lt_of_succ_lt hk⟩) (Δ.orderEmbOfFin_mem rfl _)
        (d ⟨k + 1, hk⟩) (Δ.orderEmbOfFin_mem rfl _)
        (d.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))) fun c hc_mem ⟨hca, hcb⟩ ↦ ?_
      obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin Δ rfl).symm.subset hc_mem
      have hkj : k < j.1 := Fin.mk_lt_mk.mp (d.strictMono.lt_iff_lt.mp hca)
      have hjk : j.1 < k + 1 := Fin.mk_lt_mk.mp (d.strictMono.lt_iff_lt.mp hcb)
      omega
  · rintro ⟨hβ, hc, h0, hgap⟩
    have hne : Δ.Nonempty := Finset.card_pos.mp (by omega)
    set d := Δ.orderEmbOfFin rfl
    have hmin : Δ.min' hne = 0 := by
      rw [← Finset.orderEmbOfFin_zero rfl (by omega)]; exact h0
    have hlast : d ⟨Δ.card - 1, by omega⟩ = Δ.max' hne :=
      Finset.orderEmbOfFin_last rfl (by omega)
    have hmax_pos : 0 < Δ.max' hne := by
      rw [← hlast, ← h0]; exact d.strictMono (Fin.mk_lt_mk.mpr (by omega))
    refine ⟨hβ, hne, hmin, hmax_pos, fun a ha b hb hab hbetween ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin Δ rfl).symm.subset ha
    obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin Δ rfl).symm.subset hb
    have hij : i.1 < j.1 := Fin.mk_lt_mk.mp (d.strictMono.lt_iff_lt.mp hab)
    have hstep : j.1 = i.1 + 1 := by
      by_contra hne_step
      have hlt : i.1 + 1 < j.1 := by omega
      refine hbetween (d ⟨i.1 + 1, hlt.trans j.2⟩) (Δ.orderEmbOfFin_mem rfl _)
        ⟨d.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)),
          d.strictMono (Fin.mk_lt_mk.mpr hlt)⟩
    have hi_succ : i.1 + 1 < Δ.card := hstep ▸ j.2
    rw [show j = ⟨i.1 + 1, hi_succ⟩ from Fin.ext hstep, ← hlast]
    exact hgap i.1 hi_succ

/-- Any finite real set with minimum `0` and strictly positive maximum is automatically an
allowable digit set for any base `β ∈ (1, 2]`. -/
lemma isAllowableDigitSet_of_le_two {β : ℝ} {Δ : Finset ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d) (hmax : 0 < digitMax Δ) :
    IsAllowableDigitSet β Δ := by
  have hne : Δ.Nonempty := ⟨0, h0⟩
  have hmin : Δ.min' hne = 0 :=
    le_antisymm (Δ.min'_le 0 h0) (Finset.le_min' Δ hne _ fun d hd ↦ hnn d hd)
  have hmax' : 0 < Δ.max' hne := by rwa [← digitMax_of_nonempty hne]
  refine ⟨hβ1, hne, hmin, hmax', fun a ha b hb _ _ ↦ ?_⟩
  have hba : b - a ≤ Δ.max' hne := by linarith [Δ.le_max' b hb, hnn a ha]
  have hdiv : Δ.max' hne ≤ Δ.max' hne / (β - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr hβ1)]; nlinarith [hmax']
  exact hba.trans hdiv

end DigitSetBounds

section DualAndConjugacy

/-- Dual digit set $\widetilde{\Delta} = \{d_m - d \mid d \in \Delta\}$. -/
noncomputable def dualDigitSet (Δ : Finset ℝ) : Finset ℝ :=
  Δ.image fun d ↦ digitMax Δ - d

lemma dualDigitSet_def (Δ : Finset ℝ) :
    dualDigitSet Δ = Δ.image fun d ↦ digitMax Δ - d := rfl

@[simp, grind =] lemma mem_dualDigitSet {Δ : Finset ℝ} {x : ℝ} :
    x ∈ dualDigitSet Δ ↔ ∃ d ∈ Δ, digitMax Δ - d = x := Finset.mem_image

lemma digitMax_sub_mem_dualDigitSet {Δ : Finset ℝ} {d : ℝ} (hd : d ∈ Δ) :
    digitMax Δ - d ∈ dualDigitSet Δ := mem_dualDigitSet.mpr ⟨d, hd, rfl⟩

lemma dualDigitSet_nonempty {Δ : Finset ℝ} (h : Δ.Nonempty) : (dualDigitSet Δ).Nonempty :=
  h.image _

lemma card_dualDigitSet (Δ : Finset ℝ) : (dualDigitSet Δ).card = Δ.card :=
  Finset.card_image_of_injective Δ fun _ _ h ↦ sub_right_inj.mp h

lemma zero_mem_dualDigitSet {Δ : Finset ℝ} (h : Δ.Nonempty) : 0 ∈ dualDigitSet Δ := by
  simpa [sub_self] using digitMax_sub_mem_dualDigitSet (digitMax_mem h)

lemma nonneg_of_mem_dualDigitSet {Δ : Finset ℝ} {x : ℝ} (hx : x ∈ dualDigitSet Δ) : 0 ≤ x := by
  obtain ⟨d, hd, rfl⟩ := mem_dualDigitSet.mp hx; exact sub_nonneg.mpr (le_digitMax hd)

lemma min'_dualDigitSet {Δ : Finset ℝ} (h : Δ.Nonempty) :
    (dualDigitSet Δ).min' (dualDigitSet_nonempty h) = 0 :=
  le_antisymm (Finset.min'_le _ 0 (zero_mem_dualDigitSet h))
    (Finset.le_min' _ _ _ fun _ hx ↦ nonneg_of_mem_dualDigitSet hx)

lemma digitMax_dualDigitSet {Δ : Finset ℝ} (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d) :
    digitMax (dualDigitSet Δ) = digitMax Δ := by
  have hne' := dualDigitSet_nonempty ⟨0, h0⟩
  rw [digitMax_of_nonempty hne']
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ ?_)
  · obtain ⟨d, hd, rfl⟩ := mem_dualDigitSet.mp hx; linarith [hnn d hd]
  · simpa [sub_zero] using digitMax_sub_mem_dualDigitSet h0

lemma digitBound_dualDigitSet {β : ℝ} {Δ : Finset ℝ} (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d) :
    digitBound β (dualDigitSet Δ) = digitBound β Δ := by
  rw [digitBound_def, digitBound_def, digitMax_dualDigitSet h0 hnn]

@[simp] lemma dualDigitSet_dualDigitSet {Δ : Finset ℝ} (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d) :
    dualDigitSet (dualDigitSet Δ) = Δ := by
  ext x; simp only [mem_dualDigitSet, digitMax_dualDigitSet h0 hnn]
  exact ⟨fun ⟨y, ⟨d, hd, hyd⟩, hyx⟩ ↦ by subst hyd hyx; simpa [sub_sub_cancel] using hd,
    fun hx ↦ ⟨digitMax Δ - x, ⟨x, hx, rfl⟩, sub_sub_cancel _ x⟩⟩

/-- If $\Delta$ is an allowable digit set for $\beta$, then so is its dual $\widetilde{\Delta}$. -/
theorem isAllowableDigitSet_dualDigitSet {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) :
    IsAllowableDigitSet β (dualDigitSet Δ) := by
  have hne' := dualDigitSet_nonempty h.nonempty
  have hmax_eq : digitMax (dualDigitSet Δ) = digitMax Δ :=
    digitMax_dualDigitSet h.zero_mem fun _ hd ↦ h.nonneg hd
  have hmax' : 0 < (dualDigitSet Δ).max' hne' := by
    rw [← digitMax_of_nonempty hne', hmax_eq]; exact h.digitMax_pos
  refine ⟨h.one_lt, hne', min'_dualDigitSet h.nonempty, hmax', fun a' ha' b' hb' hab' hgap' ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := mem_dualDigitSet.mp ha'
  obtain ⟨a, ha, rfl⟩ := mem_dualDigitSet.mp hb'
  have hle : b - a ≤ digitBound β Δ := h.gap_le ha hb (by linarith) fun c hc ⟨hac, hcb⟩ ↦
    hgap' (digitMax Δ - c) (digitMax_sub_mem_dualDigitSet hc) ⟨by linarith, by linarith⟩
  rw [← digitMax_of_nonempty hne', hmax_eq]; rw [digitBound_def] at hle; linarith

/-- Sorted enumeration of $\widetilde{\Delta}$ reverses the sorted enumeration of $\Delta$. -/
theorem dualDigitSet_orderEmbOfFin {Δ : Finset ℝ}
    (k : Fin (dualDigitSet Δ).card) :
    (dualDigitSet Δ).orderEmbOfFin rfl k =
      digitMax Δ - Δ.orderEmbOfFin rfl
        ⟨Δ.card - 1 - k.1, by have hk : k.1 < Δ.card := (card_dualDigitSet Δ) ▸ k.2; omega⟩ := by
  let g : Fin (dualDigitSet Δ).card → ℝ := fun i ↦
    digitMax Δ - Δ.orderEmbOfFin rfl
      ⟨Δ.card - 1 - i.1, by have hi : i.1 < Δ.card := (card_dualDigitSet Δ) ▸ i.2; omega⟩
  have hg_mono : StrictMono g := fun i j hij ↦ by
    have hi : i.1 < Δ.card := (card_dualDigitSet Δ) ▸ i.2
    have hj : j.1 < Δ.card := (card_dualDigitSet Δ) ▸ j.2
    exact sub_lt_sub_left ((Δ.orderEmbOfFin rfl).strictMono
      (Fin.mk_lt_mk.mpr (by omega))) (digitMax Δ)
  have hfun : g = (dualDigitSet Δ).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun i ↦ digitMax_sub_mem_dualDigitSet (Δ.orderEmbOfFin_mem rfl _)) hg_mono
  exact (congrFun hfun k).symm

/-- Conjugacy map $\phi_{\beta, \Delta}(x) = d_m / (\beta - 1) - x$. -/
noncomputable def digitConjMap (β : ℝ) (Δ : Finset ℝ) (x : ℝ) : ℝ := digitBound β Δ - x

lemma digitConjMap_def (β : ℝ) (Δ : Finset ℝ) :
    digitConjMap β Δ = fun x ↦ digitBound β Δ - x := rfl

@[simp, grind =] lemma digitConjMap_apply (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    digitConjMap β Δ x = digitBound β Δ - x := rfl

lemma digitConjMap_involutive (β : ℝ) (Δ : Finset ℝ) :
    Function.Involutive (digitConjMap β Δ) := fun x ↦ by simp [digitConjMap_apply]

lemma digitConjMap_dualDigitSet (β : ℝ) {Δ : Finset ℝ} (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d) :
    digitConjMap β (dualDigitSet Δ) = digitConjMap β Δ := by
  ext x; simp [digitConjMap_apply, digitBound_dualDigitSet h0 hnn]

lemma continuous_digitConjMap (β : ℝ) (Δ : Finset ℝ) : Continuous (digitConjMap β Δ) :=
  continuous_const.sub continuous_id

lemma mapsTo_digitConjMap_Ico (β : ℝ) (Δ : Finset ℝ) :
    MapsTo (digitConjMap β Δ) (Ico 0 (digitBound β Δ)) (Ioc 0 (digitBound β Δ)) := fun _ hx ↦
  ⟨sub_pos.mpr hx.2, sub_le_self _ hx.1⟩

lemma mapsTo_digitConjMap_Ioc (β : ℝ) (Δ : Finset ℝ) :
    MapsTo (digitConjMap β Δ) (Ioc 0 (digitBound β Δ)) (Ico 0 (digitBound β Δ)) := fun _ hx ↦
  ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hx.1⟩

lemma bijOn_digitConjMap (β : ℝ) (Δ : Finset ℝ) :
    BijOn (digitConjMap β Δ) (Ico 0 (digitBound β Δ)) (Ioc 0 (digitBound β Δ)) :=
  ⟨mapsTo_digitConjMap_Ico β Δ, fun _ _ _ _ h ↦ by simp only [digitConjMap_apply] at h; linarith,
    fun y hy ↦ ⟨digitConjMap β Δ y, mapsTo_digitConjMap_Ioc β Δ hy, digitConjMap_involutive β Δ y⟩⟩

/-- The map $\phi_{\beta, \Delta}$ as a homeomorphism $[0, d_m / (\beta - 1)) \simeq_t
(0, d_m / (\beta - 1)]$. -/
noncomputable def digitConjHomeomorph (β : ℝ) (Δ : Finset ℝ) :
    Ico 0 (digitBound β Δ) ≃ₜ Ioc 0 (digitBound β Δ) where
  toFun x := ⟨digitConjMap β Δ x, mapsTo_digitConjMap_Ico β Δ x.2⟩
  invFun y := ⟨digitConjMap β Δ y, mapsTo_digitConjMap_Ioc β Δ y.2⟩
  left_inv x := Subtype.ext (digitConjMap_involutive β Δ x)
  right_inv y := Subtype.ext (digitConjMap_involutive β Δ y)
  continuous_toFun := ((continuous_digitConjMap β Δ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_digitConjMap β Δ).comp continuous_subtype_val).subtype_mk _

@[simp, grind =] lemma digitConjHomeomorph_apply (β : ℝ) (Δ : Finset ℝ)
    (x : Ico 0 (digitBound β Δ)) : (digitConjHomeomorph β Δ x : ℝ) = digitConjMap β Δ x := rfl

@[simp, grind =] lemma digitConjHomeomorph_symm_apply (β : ℝ) (Δ : Finset ℝ)
    (y : Ioc 0 (digitBound β Δ)) :
    ((digitConjHomeomorph β Δ).symm y : ℝ) = digitConjMap β Δ y := rfl

end DualAndConjugacy

section GreedyDigitExpansion

/-- Greatest digit $d \in \Delta$ satisfying $d / \beta \le x$, defaulting to `0` when no such
digit exists. -/
noncomputable def greedySetDigit (β : ℝ) (Δ : Finset ℝ) (x : ℝ) : ℝ :=
  let s := Δ.filter fun d ↦ d / β ≤ x
  if h : s.Nonempty then s.max' h else 0

lemma greedySetDigit_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    greedySetDigit β Δ x =
      if h : (Δ.filter fun d ↦ d / β ≤ x).Nonempty then
        (Δ.filter fun d ↦ d / β ≤ x).max' h
      else 0 := rfl

private lemma greedy_filter_nonempty {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (h0 : 0 ∈ Δ) (hx : 0 ≤ x) :
    (Δ.filter fun d ↦ d / β ≤ x).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, by simpa using hx⟩⟩

lemma greedySetDigit_mem {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (h0 : 0 ∈ Δ) (hx : 0 ≤ x) :
    greedySetDigit β Δ x ∈ Δ := by
  have hs := greedy_filter_nonempty (β := β) h0 hx
  simp only [greedySetDigit_def, hs, dite_true]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).1

lemma greedySetDigit_div_le {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (h0 : 0 ∈ Δ) (hx : 0 ≤ x) :
    greedySetDigit β Δ x / β ≤ x := by
  have hs := greedy_filter_nonempty (β := β) h0 hx
  simp only [greedySetDigit_def, hs, dite_true]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2

lemma le_greedySetDigit {β : ℝ} {Δ : Finset ℝ} {x d : ℝ} (hd : d ∈ Δ) (hdx : d / β ≤ x) :
    d ≤ greedySetDigit β Δ x := by
  have hs : (Δ.filter fun e ↦ e / β ≤ x).Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hd, hdx⟩⟩
  simp only [greedySetDigit_def, hs, dite_true]
  exact Finset.le_max' _ d (Finset.mem_filter.mpr ⟨hd, hdx⟩)

/-- Universal characterization of `greedySetDigit` as the greatest element of `Δ` with
$d / \beta \le x$. -/
theorem greedySetDigit_eq_iff {β : ℝ} {Δ : Finset ℝ} {x d : ℝ} (h0 : 0 ∈ Δ) (hx : 0 ≤ x) :
    greedySetDigit β Δ x = d ↔ d ∈ Δ ∧ d / β ≤ x ∧ ∀ e ∈ Δ, e / β ≤ x → e ≤ d :=
  ⟨by
      rintro rfl
      exact ⟨greedySetDigit_mem h0 hx, greedySetDigit_div_le h0 hx, fun _ ↦ le_greedySetDigit⟩,
    fun ⟨hd, hdx, hmax⟩ ↦ le_antisymm
      (hmax _ (greedySetDigit_mem h0 hx) (greedySetDigit_div_le h0 hx))
      (le_greedySetDigit hd hdx)⟩

lemma greedySetDigit_eq_of_Ico {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 0 < β)
    {k : ℕ} (hk : k + 1 < Δ.card)
    (hx : x ∈ Ico (Δ.orderEmbOfFin rfl ⟨k, Nat.lt_of_succ_lt hk⟩ / β)
      (Δ.orderEmbOfFin rfl ⟨k + 1, hk⟩ / β)) :
    greedySetDigit β Δ x = Δ.orderEmbOfFin rfl ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  set u := Δ.orderEmbOfFin rfl
  have hs : (Δ.filter fun e ↦ e / β ≤ x).Nonempty :=
    ⟨u ⟨k, Nat.lt_of_succ_lt hk⟩, Finset.mem_filter.mpr ⟨Δ.orderEmbOfFin_mem rfl _, hx.1⟩⟩
  simp only [greedySetDigit_def, hs, dite_true]
  refine le_antisymm (Finset.max'_le _ _ _ fun e he ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Δ.orderEmbOfFin_mem rfl _, hx.1⟩))
  obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin Δ rfl).symm.subset (Finset.mem_filter.mp he).1
  have hj : j.1 < k + 1 := Fin.mk_lt_mk.mp (u.strictMono.lt_iff_lt.mp
    ((div_lt_div_iff_of_pos_right hβ).mp ((Finset.mem_filter.mp he).2.trans_lt hx.2)))
  exact u.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hj))

lemma greedySetDigit_eq_digitMax_of_le {β : ℝ} {Δ : Finset ℝ} {x : ℝ}
    (h : Δ.Nonempty) (hx : digitMax Δ / β ≤ x) : greedySetDigit β Δ x = digitMax Δ := by
  have hs : (Δ.filter fun e ↦ e / β ≤ x).Nonempty :=
    ⟨digitMax Δ, Finset.mem_filter.mpr ⟨digitMax_mem h, hx⟩⟩
  simp only [greedySetDigit_def, hs, dite_true]
  exact le_antisymm (Finset.max'_le _ _ _ fun e he ↦ le_digitMax (Finset.mem_filter.mp he).1)
    (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨digitMax_mem h, hx⟩))

/-- Greedy $(\beta, \Delta)$-transformation $T_{\beta, \Delta}(x) = \beta x - d$, where $d$ is the
greatest digit in $\Delta$ with $d / \beta \le x$. -/
noncomputable def greedyDigitMap (β : ℝ) (Δ : Finset ℝ) (x : ℝ) : ℝ :=
  β * x - greedySetDigit β Δ x

lemma greedyDigitMap_def (β : ℝ) (Δ : Finset ℝ) :
    greedyDigitMap β Δ = fun x ↦ β * x - greedySetDigit β Δ x := rfl

@[simp, grind =] lemma greedyDigitMap_apply (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    greedyDigitMap β Δ x = β * x - greedySetDigit β Δ x := rfl

lemma greedyDigitMap_zero {β : ℝ} {Δ : Finset ℝ} (hβ : 0 < β) (h0 : 0 ∈ Δ) :
    greedyDigitMap β Δ 0 = 0 := by
  have hd0 : greedySetDigit β Δ 0 = 0 := by
    rw [greedySetDigit_eq_iff h0 le_rfl]
    exact ⟨h0, by simp, fun e _ hed ↦ by linarith [(div_le_iff₀ hβ).mp hed]⟩
  simp [greedyDigitMap_apply, hd0]

/-- Piecewise formula for $T_{\beta, \Delta}$ on $[d_k / \beta, d_{k+1} / \beta)$. -/
theorem greedyDigitMap_piecewise {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 0 < β)
    {k : ℕ} (hk : k + 1 < Δ.card)
    (hx : x ∈ Ico (Δ.orderEmbOfFin rfl ⟨k, Nat.lt_of_succ_lt hk⟩ / β)
      (Δ.orderEmbOfFin rfl ⟨k + 1, hk⟩ / β)) :
    greedyDigitMap β Δ x = β * x - Δ.orderEmbOfFin rfl ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [greedyDigitMap_apply, greedySetDigit_eq_of_Ico hβ hk hx]

/-- Top-branch formula for $T_{\beta, \Delta}$ on $[d_m / \beta, d_m / (\beta - 1))$. -/
theorem greedyDigitMap_piecewise_last {β : ℝ} {Δ : Finset ℝ} {x : ℝ}
    (h : Δ.Nonempty) (hx : digitMax Δ / β ≤ x) :
    greedyDigitMap β Δ x = β * x - digitMax Δ := by
  rw [greedyDigitMap_apply, greedySetDigit_eq_digitMax_of_le h hx]

/-- When $\Delta$ is allowable for $\beta$, $T_{\beta, \Delta}$ maps $[0, d_m / (\beta - 1))$
into itself. -/
theorem greedyDigitMap_mem_Ico {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) :
    greedyDigitMap β Δ x ∈ Ico 0 (digitBound β Δ) := by
  rw [mem_Ico] at hx ⊢; rw [greedyDigitMap_apply]
  set d := greedySetDigit β Δ x
  have hd_mem : d ∈ Δ := greedySetDigit_mem h.zero_mem hx.1
  refine ⟨sub_nonneg.mpr ((div_le_iff₀' h.pos).mp (greedySetDigit_div_le h.zero_mem hx.1)), ?_⟩
  by_cases htop : d = digitMax Δ
  · rw [htop]
    linarith [mul_lt_mul_of_pos_left hx.2 h.pos, beta_mul_digitBound (Δ := Δ) h.one_lt]
  · let s := Δ.filter fun e ↦ d < e
    have hs : s.Nonempty := ⟨digitMax Δ, Finset.mem_filter.mpr
      ⟨digitMax_mem h.nonempty, lt_of_le_of_ne (le_digitMax hd_mem) htop⟩⟩
    set d' := s.min' hs
    have hd'_mem := (Finset.mem_filter.mp (Finset.min'_mem s hs)).1
    have hdd' := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hdiff := h.gap_le hd_mem hd'_mem hdd' fun c hc ⟨hdc, hcd'⟩ ↦
      by linarith [Finset.min'_le s c (Finset.mem_filter.mpr ⟨hc, hdc⟩)]
    have hxd' : x < d' / β := by
      by_contra hnot; push Not at hnot; linarith [le_greedySetDigit hd'_mem hnot]
    linarith [(lt_div_iff₀' h.pos).mp hxd']

lemma mapsTo_greedyDigitMap_Ico {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) :
    MapsTo (greedyDigitMap β Δ) (Ico 0 (digitBound β Δ)) (Ico 0 (digitBound β Δ)) :=
  fun _ hx ↦ greedyDigitMap_mem_Ico h hx

lemma greedyDigitMap_iterate_mem_Ico {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) (n : ℕ) :
    (greedyDigitMap β Δ)^[n] x ∈ Ico 0 (digitBound β Δ) :=
  (mapsTo_greedyDigitMap_Ico h).iterate n hx

/-- A $(\beta, \Delta)$-representation of $x$ is a sequence $a : \mathbb{N} \to \mathbb{R}$ taking
values in $\Delta$ such that $\sum_{n=0}^\infty a_n / \beta^{n+1} = x$. -/
def IsDigitRepresentation (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, a n ∈ Δ) ∧ HasSum (fun n : ℕ ↦ a n / β ^ (n + 1)) x

lemma isDigitRepresentation_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) :
    IsDigitRepresentation β Δ x a =
      ((∀ n : ℕ, a n ∈ Δ) ∧ HasSum (fun n : ℕ ↦ a n / β ^ (n + 1)) x) := rfl

@[simp, grind =] lemma isDigitRepresentation_iff {β : ℝ} {Δ : Finset ℝ} {x : ℝ} {a : ℕ → ℝ} :
    IsDigitRepresentation β Δ x a ↔
      (∀ n : ℕ, a n ∈ Δ) ∧ HasSum (fun n : ℕ ↦ a n / β ^ (n + 1)) x := .rfl

/-- Dynamical sequence of greedy digits $a_n = \mathrm{greedySetDigit}(\beta, \Delta,
T_{\beta, \Delta}^n(x))$. -/
noncomputable def greedyDigitSeq (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  greedySetDigit β Δ ((greedyDigitMap β Δ)^[n] x)

lemma greedyDigitSeq_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    greedyDigitSeq β Δ x = fun n ↦ greedySetDigit β Δ ((greedyDigitMap β Δ)^[n] x) := rfl

@[simp, grind =] lemma greedyDigitSeq_apply (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (n : ℕ) :
    greedyDigitSeq β Δ x n = greedySetDigit β Δ ((greedyDigitMap β Δ)^[n] x) := rfl

lemma greedyDigitSeq_mem {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) (n : ℕ) :
    greedyDigitSeq β Δ x n ∈ Δ :=
  greedySetDigit_mem h.zero_mem (greedyDigitMap_iterate_mem_Ico h hx n).1

/-- Remainder identity for the greedy $(\beta, \Delta)$-transformation:
$T_{\beta, \Delta}^N(x) / \beta^N = x - \sum_{n=0}^{N-1} a_n / \beta^{n+1}$. -/
theorem greedyDigitMap_iterate_eq_sub_sum {β : ℝ} {Δ : Finset ℝ} (hβ : 0 < β) (x : ℝ) (N : ℕ) :
    (greedyDigitMap β Δ)^[N] x / β ^ N =
      x - ∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', greedyDigitMap_apply, Finset.sum_range_succ,
      greedyDigitSeq_apply]
    have hpowN : β ^ N ≠ 0 := (pow_pos hβ N).ne'
    calc (β * (greedyDigitMap β Δ)^[N] x -
            greedySetDigit β Δ ((greedyDigitMap β Δ)^[N] x)) / β ^ (N + 1)
        = (greedyDigitMap β Δ)^[N] x / β ^ N -
            greedySetDigit β Δ ((greedyDigitMap β Δ)^[N] x) / β ^ (N + 1) := by
          rw [pow_succ']; field_simp [hβ.ne', hpowN]
      _ = x - (∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1) +
            greedySetDigit β Δ ((greedyDigitMap β Δ)^[N] x) / β ^ (N + 1)) := by
          rw [ih]; ring

private lemma tendsto_partial_sum_of_remainder {β M x : ℝ} {a : ℕ → ℝ} (hβ : 1 < β)
    (hrem : ∀ N : ℕ, 0 ≤ x - ∑ n ∈ Finset.range N, a n / β ^ (n + 1) ∧
      x - ∑ n ∈ Finset.range N, a n / β ^ (n + 1) ≤ M / β ^ N)
    (hann : ∀ n : ℕ, 0 ≤ a n) :
    HasSum (fun n : ℕ ↦ a n / β ^ (n + 1)) x := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ div_nonneg (hann n) (pow_nonneg hβpos.le _))
    x).mpr ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt₀ hβ)
  have hm : Filter.Tendsto (fun N : ℕ ↦ M / β ^ N) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow] using hpow.const_mul M
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (x : ℝ)) Filter.atTop (nhds x) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.sub hm) h0
    (fun N ↦ by linarith [(hrem N).2]) (fun N ↦ by linarith [(hrem N).1])

/-- For every allowable digit set and $x \in [0, d_m / (\beta - 1))$, the greedy digit sequence
is a $(\beta, \Delta)$-representation of $x$. -/
theorem hasSum_greedyDigitSeq {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) :
    HasSum (fun n : ℕ ↦ greedyDigitSeq β Δ x n / β ^ (n + 1)) x := by
  refine tendsto_partial_sum_of_remainder h.one_lt (M := digitBound β Δ) (fun N ↦ ?_)
    (fun n ↦ h.nonneg (greedyDigitSeq_mem h hx n))
  rw [← greedyDigitMap_iterate_eq_sub_sum h.pos x N]
  have hmem := greedyDigitMap_iterate_mem_Ico h hx N
  exact ⟨div_nonneg hmem.1 (pow_pos h.pos N).le,
    div_le_div_of_nonneg_right hmem.2.le (pow_pos h.pos N).le⟩

lemma isDigitRepresentation_greedyDigitSeq {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) :
    IsDigitRepresentation β Δ x (greedyDigitSeq β Δ x) :=
  ⟨greedyDigitSeq_mem h hx, hasSum_greedyDigitSeq h hx⟩

/-- Recursive partial-sum characterization of the greedy $(\beta, \Delta)$-expansion of $x$. -/
def IsGreedyDigitExpansion (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, a N ∈ Δ ∧
    (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) ≤ x ∧
    ∀ d ∈ Δ, (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) ≤ x → d ≤ a N

lemma isGreedyDigitExpansion_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) :
    IsGreedyDigitExpansion β Δ x a =
      (∀ N : ℕ, a N ∈ Δ ∧
        (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) ≤ x ∧
        ∀ d ∈ Δ, (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) ≤ x → d ≤ a N) :=
  rfl

@[simp, grind =] lemma isGreedyDigitExpansion_iff {β : ℝ} {Δ : Finset ℝ} {x : ℝ} {a : ℕ → ℝ} :
    IsGreedyDigitExpansion β Δ x a ↔
      ∀ N : ℕ, a N ∈ Δ ∧
        (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) ≤ x ∧
        ∀ d ∈ Δ, (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) ≤ x → d ≤ a N :=
  .rfl

/-- For an allowable digit set and $x \in [0, d_m / (\beta - 1))$, a sequence satisfies the
recursive greedy partial-sum definition if and only if it equals `greedyDigitSeq β Δ x`. -/
theorem isGreedyDigitExpansion_iff_eq_greedyDigitSeq {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) (a : ℕ → ℝ) :
    IsGreedyDigitExpansion β Δ x a ↔ a = greedyDigitSeq β Δ x := by
  have hstep : ∀ (N : ℕ) (d : ℝ),
      (∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1)) + d / β ^ (N + 1) ≤ x ↔
        d / β ≤ (greedyDigitMap β Δ)^[N] x := fun N d ↦ by
    have hrem := greedyDigitMap_iterate_eq_sub_sum (Δ := Δ) h.pos x N
    calc (∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1)) + d / β ^ (N + 1) ≤ x
        ↔ d / β ^ (N + 1) ≤ x - ∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1) :=
          ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
      _ ↔ (d / β) / β ^ N ≤ (greedyDigitMap β Δ)^[N] x / β ^ N := by
          rw [hrem, div_div, mul_comm β (β ^ N), ← pow_succ]
      _ ↔ d / β ≤ (greedyDigitMap β Δ)^[N] x := div_le_div_iff_of_pos_right (pow_pos h.pos N)
  refine ⟨fun ha ↦ funext fun N ↦ ?_, fun ha N ↦ ?_⟩
  · induction N using Nat.strong_induction_on with
    | ind N ih =>
      have hsum : ∑ n ∈ Finset.range N, a n / β ^ (n + 1) =
          ∑ n ∈ Finset.range N, greedyDigitSeq β Δ x n / β ^ (n + 1) :=
        Finset.sum_congr rfl fun n hn ↦ by rw [ih n (Finset.mem_range.mp hn)]
      obtain ⟨ha_mem, ha_le, ha_max⟩ := ha N
      rw [hsum, hstep N] at ha_le
      have hmem_it := (greedyDigitMap_iterate_mem_Ico h hx N).1
      exact ((greedySetDigit_eq_iff h.zero_mem hmem_it).mpr
        ⟨ha_mem, ha_le, fun d hd hdx ↦ ha_max d hd (by rw [hsum, hstep N]; exact hdx)⟩).symm
  · subst ha
    have hmem_it := (greedyDigitMap_iterate_mem_Ico h hx N).1
    obtain ⟨h1, h2, h3⟩ := (greedySetDigit_eq_iff h.zero_mem hmem_it).mp rfl
    exact ⟨h1, (hstep N _).mpr h2, fun d hd hdx ↦ h3 d hd ((hstep N d).mp hdx)⟩

end GreedyDigitExpansion

section LazyDigitExpansion

/-- Least digit $d \in \Delta$ satisfying $x \le (d + d_m / (\beta - 1)) / \beta$, defaulting to
`0` when no such digit exists. -/
noncomputable def lazySetDigit (β : ℝ) (Δ : Finset ℝ) (x : ℝ) : ℝ :=
  let s := Δ.filter fun d ↦ x ≤ (d + digitBound β Δ) / β
  if h : s.Nonempty then s.min' h else 0

lemma lazySetDigit_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    lazySetDigit β Δ x =
      if h : (Δ.filter fun d ↦ x ≤ (d + digitBound β Δ) / β).Nonempty then
        (Δ.filter fun d ↦ x ≤ (d + digitBound β Δ) / β).min' h
      else 0 := rfl

private lemma lazy_filter_nonempty {β : ℝ} {Δ : Finset ℝ} {x : ℝ}
    (h : Δ.Nonempty) (hβ : 1 < β) (hx : x ≤ digitBound β Δ) :
    (Δ.filter fun d ↦ x ≤ (d + digitBound β Δ) / β).Nonempty := by
  refine ⟨digitMax Δ, Finset.mem_filter.mpr ⟨digitMax_mem h, ?_⟩⟩
  have hβpos := zero_lt_one.trans hβ
  rw [le_div_iff₀' hβpos, add_comm (digitMax Δ) (digitBound β Δ), ← beta_mul_digitBound hβ]
  exact mul_le_mul_of_nonneg_left hx hβpos.le

lemma lazySetDigit_mem {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (h : Δ.Nonempty) (hβ : 1 < β)
    (hx : x ≤ digitBound β Δ) : lazySetDigit β Δ x ∈ Δ := by
  have hs := lazy_filter_nonempty h hβ hx
  simp only [lazySetDigit_def, hs, dite_true]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1

lemma le_lazySetDigit_add_div {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (h : Δ.Nonempty) (hβ : 1 < β)
    (hx : x ≤ digitBound β Δ) : x ≤ (lazySetDigit β Δ x + digitBound β Δ) / β := by
  have hs := lazy_filter_nonempty h hβ hx
  simp only [lazySetDigit_def, hs, dite_true]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2

lemma lazySetDigit_le {β : ℝ} {Δ : Finset ℝ} {x d : ℝ} (hd : d ∈ Δ)
    (hxd : x ≤ (d + digitBound β Δ) / β) : lazySetDigit β Δ x ≤ d := by
  have hs : (Δ.filter fun e ↦ x ≤ (e + digitBound β Δ) / β).Nonempty :=
    ⟨d, Finset.mem_filter.mpr ⟨hd, hxd⟩⟩
  simp only [lazySetDigit_def, hs, dite_true]
  exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hd, hxd⟩)

/-- Universal characterization of `lazySetDigit` as the least element of `Δ` with
$x \le (d + d_m / (\beta - 1)) / \beta$. -/
theorem lazySetDigit_eq_iff {β : ℝ} {Δ : Finset ℝ} {x d : ℝ} (h : Δ.Nonempty) (hβ : 1 < β)
    (hx : x ≤ digitBound β Δ) :
    lazySetDigit β Δ x = d ↔
      d ∈ Δ ∧ x ≤ (d + digitBound β Δ) / β ∧
        ∀ e ∈ Δ, x ≤ (e + digitBound β Δ) / β → d ≤ e :=
  ⟨by
      rintro rfl
      exact ⟨lazySetDigit_mem h hβ hx, le_lazySetDigit_add_div h hβ hx, fun _ ↦ lazySetDigit_le⟩,
    fun ⟨hd, hxd, hmin⟩ ↦ le_antisymm (lazySetDigit_le hd hxd)
      (hmin _ (lazySetDigit_mem h hβ hx) (le_lazySetDigit_add_div h hβ hx))⟩

lemma hasSum_tail_digitMax_eq {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) :
    HasSum (fun k : ℕ ↦ digitMax Δ / β ^ (k + 2)) (digitBound β Δ / β) := by
  have hβpos := zero_lt_one.trans hβ
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt₀ hβ)).mul_left (digitMax Δ / β ^ 2)
  have hval : digitMax Δ / β ^ 2 * (1 - β⁻¹)⁻¹ = digitBound β Δ / β := by
    rw [digitBound_def]; field_simp [hβpos.ne', (sub_pos.mpr hβ).ne']
  rw [hval] at hgeom
  exact hgeom.congr_fun fun k ↦ by rw [pow_add, inv_pow]; ring

lemma tsum_tail_digitMax_shift {β : ℝ} {Δ : Finset ℝ} (hβ : 1 < β) (N : ℕ) :
    ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) = digitBound β Δ / β ^ (N + 1) := by
  have hsum : HasSum (fun n : ℕ ↦ digitMax Δ / β ^ (N + n + 2)) (digitBound β Δ / β / β ^ N) :=
    ((hasSum_tail_digitMax_eq (Δ := Δ) hβ).div_const (β ^ N)).congr_fun fun n ↦ by
      rw [div_div, show N + n + 2 = (n + 2) + N by omega, pow_add]
  rw [hsum.tsum_eq, div_div, mul_comm β (β ^ N), ← pow_succ]

lemma lazySetDigit_eq_zero_of_Ioc {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 1 < β)
    (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d)
    (hx : x ∈ Ioc 0 (digitBound β Δ - digitMax Δ / β)) : lazySetDigit β Δ x = 0 := by
  have hle : x ≤ digitBound β Δ :=
    hx.2.trans (sub_le_self _ (div_nonneg (digitMax_nonneg_of_zero_mem h0)
      (zero_lt_one.trans hβ).le))
  rw [lazySetDigit_eq_iff ⟨0, h0⟩ hβ hle]
  refine ⟨h0, ?_, fun e he _ ↦ hnn e he⟩
  have h2 := hx.2; rw [digitBound_sub_digitMax_div hβ] at h2; simpa using h2

lemma lazySetDigit_eq_of_Ioc {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 1 < β) (hne : Δ.Nonempty)
    {k : ℕ} (hk : k + 1 < Δ.card)
    (hx : x ∈ Ioc
      (digitBound β Δ - (digitMax Δ - Δ.orderEmbOfFin rfl ⟨k, Nat.lt_of_succ_lt hk⟩) / β)
      (digitBound β Δ - (digitMax Δ - Δ.orderEmbOfFin rfl ⟨k + 1, hk⟩) / β)) :
    lazySetDigit β Δ x = Δ.orderEmbOfFin rfl ⟨k + 1, hk⟩ := by
  set u := Δ.orderEmbOfFin rfl
  have hβpos := zero_lt_one.trans hβ
  have hend : ∀ a : ℝ, digitBound β Δ - (digitMax Δ - a) / β = (a + digitBound β Δ) / β :=
    fun a ↦ by
      have hdiff := digitBound_sub_digitMax_div (Δ := Δ) hβ
      field_simp [hβpos.ne'] at hdiff ⊢; linarith
  rw [hend, hend] at hx
  have hle : x ≤ digitBound β Δ := by
    have h1 := (le_div_iff₀ hβpos).mp hx.2
    have hmem := le_digitMax (Δ.orderEmbOfFin_mem rfl ⟨k + 1, hk⟩)
    nlinarith [beta_mul_digitBound (Δ := Δ) hβ]
  rw [lazySetDigit_eq_iff hne hβ hle]
  refine ⟨Δ.orderEmbOfFin_mem rfl _, hx.2, fun e he hxe ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin Δ rfl).symm.subset he
  have hlt : u ⟨k, Nat.lt_of_succ_lt hk⟩ < u j := by
    have hmul := (div_lt_div_iff_of_pos_right hβpos).mp (hx.1.trans_le hxe)
    linarith
  exact u.strictMono.monotone (Fin.mk_le_mk.mpr (Fin.mk_lt_mk.mp (u.strictMono.lt_iff_lt.mp hlt)))

/-- Lazy $(\beta, \Delta)$-transformation $L_{\beta, \Delta}(x) = \beta x - d$, where $d$ is the
least digit in $\Delta$ with $x \le (d + d_m / (\beta - 1)) / \beta$. -/
noncomputable def lazyDigitMap (β : ℝ) (Δ : Finset ℝ) (x : ℝ) : ℝ :=
  β * x - lazySetDigit β Δ x

lemma lazyDigitMap_def (β : ℝ) (Δ : Finset ℝ) :
    lazyDigitMap β Δ = fun x ↦ β * x - lazySetDigit β Δ x := rfl

@[simp, grind =] lemma lazyDigitMap_apply (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    lazyDigitMap β Δ x = β * x - lazySetDigit β Δ x := rfl

/-- Zero-branch formula for $L_{\beta, \Delta}$ on $(0, d_m / (\beta - 1) - d_m / \beta]$. -/
theorem lazyDigitMap_piecewise_zero {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 1 < β)
    (h0 : 0 ∈ Δ) (hnn : ∀ d ∈ Δ, 0 ≤ d)
    (hx : x ∈ Ioc 0 (digitBound β Δ - digitMax Δ / β)) : lazyDigitMap β Δ x = β * x := by
  rw [lazyDigitMap_apply, lazySetDigit_eq_zero_of_Ioc hβ h0 hnn hx, sub_zero]

/-- Positive-branch formula for $L_{\beta, \Delta}$ on
$(d_m / (\beta - 1) - (d_m - d_{k-1}) / \beta, d_m / (\beta - 1) - (d_m - d_k) / \beta]$. -/
theorem lazyDigitMap_piecewise {β : ℝ} {Δ : Finset ℝ} {x : ℝ} (hβ : 1 < β) (hne : Δ.Nonempty)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Δ.card)
    (hx : x ∈ Ioc
      (digitBound β Δ - (digitMax Δ - Δ.orderEmbOfFin rfl ⟨k - 1, by omega⟩) / β)
      (digitBound β Δ - (digitMax Δ - Δ.orderEmbOfFin rfl ⟨k, hk⟩) / β)) :
    lazyDigitMap β Δ x = β * x - Δ.orderEmbOfFin rfl ⟨k, hk⟩ := by
  have hk_succ : (k - 1) + 1 < Δ.card := by omega
  have h1 : (⟨k - 1, Nat.lt_of_succ_lt hk_succ⟩ : Fin Δ.card) = ⟨k - 1, by omega⟩ := rfl
  have h2 : (⟨(k - 1) + 1, hk_succ⟩ : Fin Δ.card) = ⟨k, hk⟩ := Fin.ext (Nat.sub_add_cancel hk0)
  rw [← h1, ← h2] at hx
  rw [lazyDigitMap_apply, lazySetDigit_eq_of_Ioc hβ hne hk_succ hx, h2]

/-- When $\Delta$ is allowable for $\beta$, $L_{\beta, \Delta}$ maps $(0, d_m / (\beta - 1)]$
into itself. -/
theorem lazyDigitMap_mem_Ioc {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) :
    lazyDigitMap β Δ x ∈ Ioc 0 (digitBound β Δ) := by
  rw [mem_Ioc] at hx ⊢; rw [lazyDigitMap_apply]
  set d := lazySetDigit β Δ x
  have hd_mem := lazySetDigit_mem h.nonempty h.one_lt hx.2
  refine ⟨?_, ?_⟩
  · by_cases hzero : d = 0
    · rw [hzero, sub_zero]; exact mul_pos h.pos hx.1
    · let s := Δ.filter fun e ↦ e < d
      have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨h.zero_mem, lt_of_le_of_ne (h.nonneg hd_mem) (Ne.symm hzero)⟩⟩
      set d' := s.max' hs
      have hd'_mem := (Finset.mem_filter.mp (Finset.max'_mem s hs)).1
      have hd'd := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      have hdiff := h.gap_le hd'_mem hd_mem hd'd fun c hc ⟨hd'c, hcd⟩ ↦
        by linarith [Finset.le_max' s c (Finset.mem_filter.mpr ⟨hc, hcd⟩)]
      have hd'x : (d' + digitBound β Δ) / β < x := by
        by_contra hnot; push Not at hnot; linarith [lazySetDigit_le hd'_mem hnot]
      linarith [(div_lt_iff₀' h.pos).mp hd'x]
  · linarith [(le_div_iff₀' h.pos).mp (le_lazySetDigit_add_div h.nonempty h.one_lt hx.2)]

lemma mapsTo_lazyDigitMap_Ioc {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ) :
    MapsTo (lazyDigitMap β Δ) (Ioc 0 (digitBound β Δ)) (Ioc 0 (digitBound β Δ)) :=
  fun _ hx ↦ lazyDigitMap_mem_Ioc h hx

lemma lazyDigitMap_iterate_mem_Ioc {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) (n : ℕ) :
    (lazyDigitMap β Δ)^[n] x ∈ Ioc 0 (digitBound β Δ) :=
  (mapsTo_lazyDigitMap_Ioc h).iterate n hx

private lemma digit_greedy_iff_lazy_dual {β : ℝ} {Δ : Finset ℝ} {x d : ℝ} (hβ : 1 < β) :
    d / β ≤ x ↔ digitConjMap β Δ x ≤ ((digitMax Δ - d) + digitBound β Δ) / β := by
  have hβpos := zero_lt_one.trans hβ
  have hbm := beta_mul_digitBound (Δ := Δ) hβ
  rw [digitConjMap_apply, div_le_iff₀ hβpos, le_div_iff₀ hβpos]
  exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩

/-- Digit-level Galois duality: the lazy digit of $\phi_{\beta, \Delta}(x)$ in $\widetilde{\Delta}$
equals $d_m$ minus the greedy digit of $x$ in $\Delta$. -/
theorem lazySetDigit_dualDigitSet_digitConjMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) :
    lazySetDigit β (dualDigitSet Δ) (digitConjMap β Δ x) =
      digitMax Δ - greedySetDigit β Δ x := by
  have hy : digitConjMap β Δ x ≤ digitBound β (dualDigitSet Δ) := by
    rw [digitBound_dualDigitSet h.zero_mem fun _ hd ↦ h.nonneg hd]
    exact (mapsTo_digitConjMap_Ico β Δ hx).2
  rw [lazySetDigit_eq_iff (dualDigitSet_nonempty h.nonempty) h.one_lt hy]
  refine ⟨digitMax_sub_mem_dualDigitSet (greedySetDigit_mem h.zero_mem hx.1), ?_, ?_⟩
  · rw [digitBound_dualDigitSet h.zero_mem fun _ hd ↦ h.nonneg hd]
    exact (digit_greedy_iff_lazy_dual h.one_lt).mp (greedySetDigit_div_le h.zero_mem hx.1)
  · intro e he hex
    obtain ⟨d, hd, rfl⟩ := mem_dualDigitSet.mp he
    rw [digitBound_dualDigitSet h.zero_mem fun _ hm ↦ h.nonneg hm] at hex
    exact sub_le_sub_left (le_greedySetDigit hd ((digit_greedy_iff_lazy_dual h.one_lt).mpr hex)) _

/-- Pointwise conjugacy $L_{\beta, \widetilde{\Delta}}(\phi_{\beta, \Delta}(x)) =
\phi_{\beta, \Delta}(T_{\beta, \Delta}(x))$ on $[0, d_m / (\beta - 1))$. -/
theorem lazyDigitMap_conj_greedyDigitMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) :
    lazyDigitMap β (dualDigitSet Δ) (digitConjMap β Δ x) =
      digitConjMap β Δ (greedyDigitMap β Δ x) := by
  rw [lazyDigitMap_apply, lazySetDigit_dualDigitSet_digitConjMap h hx, digitConjMap_apply,
    digitConjMap_apply, greedyDigitMap_apply]
  linarith [beta_mul_digitBound (Δ := Δ) h.one_lt]

/-- Set-restriction form of the conjugacy
$L_{\beta, \widetilde{\Delta}} \circ \phi_{\beta, \Delta} =
\phi_{\beta, \Delta} \circ T_{\beta, \Delta}$ on $[0, d_m / (\beta - 1))$. -/
theorem eqOn_lazyDigitMap_comp_digitConjMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) :
    EqOn (lazyDigitMap β (dualDigitSet Δ) ∘ digitConjMap β Δ)
      (digitConjMap β Δ ∘ greedyDigitMap β Δ) (Ico 0 (digitBound β Δ)) :=
  fun _ hx ↦ lazyDigitMap_conj_greedyDigitMap h hx

/-- Dual conjugacy $T_{\beta, \widetilde{\Delta}}(\phi_{\beta, \Delta}(y)) =
\phi_{\beta, \Delta}(L_{\beta, \Delta}(y))$ on $(0, d_m / (\beta - 1)]$. -/
theorem greedyDigitMap_conj_lazyDigitMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {y : ℝ} (hy : y ∈ Ioc 0 (digitBound β Δ)) :
    greedyDigitMap β (dualDigitSet Δ) (digitConjMap β Δ y) =
      digitConjMap β Δ (lazyDigitMap β Δ y) := by
  have hx : digitConjMap β Δ y ∈ Ico 0 (digitBound β (dualDigitSet Δ)) := by
    rw [digitBound_dualDigitSet h.zero_mem fun _ hd ↦ h.nonneg hd]
    exact mapsTo_digitConjMap_Ioc β Δ hy
  have hconj := lazyDigitMap_conj_greedyDigitMap (isAllowableDigitSet_dualDigitSet h) hx
  rw [dualDigitSet_dualDigitSet h.zero_mem fun _ hd ↦ h.nonneg hd,
    digitConjMap_dualDigitSet β h.zero_mem fun _ hd ↦ h.nonneg hd,
    digitConjMap_involutive β Δ y] at hconj
  simpa [digitConjMap_involutive β Δ] using (congrArg (digitConjMap β Δ) hconj).symm

/-- Iterated conjugacy $L_{\beta, \widetilde{\Delta}}^n(\phi_{\beta, \Delta}(x)) =
\phi_{\beta, \Delta}(T_{\beta, \Delta}^n(x))$ for all $n \in \mathbb{N}$. -/
theorem lazyDigitMap_iterate_conj_greedyDigitMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) (n : ℕ) :
    (lazyDigitMap β (dualDigitSet Δ))^[n] (digitConjMap β Δ x) =
      digitConjMap β Δ ((greedyDigitMap β Δ)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      lazyDigitMap_conj_greedyDigitMap h (greedyDigitMap_iterate_mem_Ico h hx n)]

/-- Dynamical sequence of lazy digits $a_n = \mathrm{lazySetDigit}(\beta, \Delta,
L_{\beta, \Delta}^n(x))$. -/
noncomputable def lazyDigitSeq (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  lazySetDigit β Δ ((lazyDigitMap β Δ)^[n] x)

lemma lazyDigitSeq_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) :
    lazyDigitSeq β Δ x = fun n ↦ lazySetDigit β Δ ((lazyDigitMap β Δ)^[n] x) := rfl

@[simp, grind =] lemma lazyDigitSeq_apply (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (n : ℕ) :
    lazyDigitSeq β Δ x n = lazySetDigit β Δ ((lazyDigitMap β Δ)^[n] x) := rfl

lemma lazyDigitSeq_mem {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) (n : ℕ) : lazyDigitSeq β Δ x n ∈ Δ :=
  lazySetDigit_mem h.nonempty h.one_lt (lazyDigitMap_iterate_mem_Ioc h hx n).2

/-- Digit-wise conjugacy relating the lazy expansion of $\phi_{\beta, \Delta}(x)$ over
$\widetilde{\Delta}$ to the greedy expansion of $x$ over $\Delta$. -/
theorem lazyDigitSeq_dualDigitSet_digitConjMap {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ico 0 (digitBound β Δ)) (n : ℕ) :
    lazyDigitSeq β (dualDigitSet Δ) (digitConjMap β Δ x) n =
      digitMax Δ - greedyDigitSeq β Δ x n := by
  rw [lazyDigitSeq_apply, lazyDigitMap_iterate_conj_greedyDigitMap h hx n]
  exact lazySetDigit_dualDigitSet_digitConjMap h (greedyDigitMap_iterate_mem_Ico h hx n)

/-- Remainder identity for the lazy $(\beta, \Delta)$-transformation:
$L_{\beta, \Delta}^N(x) / \beta^N = x - \sum_{n=0}^{N-1} a_n / \beta^{n+1}$. -/
theorem lazyDigitMap_iterate_eq_sub_sum {β : ℝ} {Δ : Finset ℝ} (hβ : 0 < β) (x : ℝ) (N : ℕ) :
    (lazyDigitMap β Δ)^[N] x / β ^ N =
      x - ∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', lazyDigitMap_apply, Finset.sum_range_succ, lazyDigitSeq_apply]
    have hpowN : β ^ N ≠ 0 := (pow_pos hβ N).ne'
    calc (β * (lazyDigitMap β Δ)^[N] x -
            lazySetDigit β Δ ((lazyDigitMap β Δ)^[N] x)) / β ^ (N + 1)
        = (lazyDigitMap β Δ)^[N] x / β ^ N -
            lazySetDigit β Δ ((lazyDigitMap β Δ)^[N] x) / β ^ (N + 1) := by
          rw [pow_succ']; field_simp [hβ.ne', hpowN]
      _ = x - (∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1) +
            lazySetDigit β Δ ((lazyDigitMap β Δ)^[N] x) / β ^ (N + 1)) := by
          rw [ih]; ring

/-- For every allowable digit set and $x \in (0, d_m / (\beta - 1)]$, the lazy digit sequence is
a $(\beta, \Delta)$-representation of $x$. -/
theorem hasSum_lazyDigitSeq {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) :
    HasSum (fun n : ℕ ↦ lazyDigitSeq β Δ x n / β ^ (n + 1)) x := by
  refine tendsto_partial_sum_of_remainder h.one_lt (M := digitBound β Δ) (fun N ↦ ?_)
    (fun n ↦ h.nonneg (lazyDigitSeq_mem h hx n))
  rw [← lazyDigitMap_iterate_eq_sub_sum h.pos x N]
  have hmem := lazyDigitMap_iterate_mem_Ioc h hx N
  exact ⟨div_nonneg hmem.1.le (pow_pos h.pos N).le,
    div_le_div_of_nonneg_right hmem.2 (pow_pos h.pos N).le⟩

lemma isDigitRepresentation_lazyDigitSeq {β : ℝ} {Δ : Finset ℝ} (h : IsAllowableDigitSet β Δ)
    {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) :
    IsDigitRepresentation β Δ x (lazyDigitSeq β Δ x) :=
  ⟨lazyDigitSeq_mem h hx, hasSum_lazyDigitSeq h hx⟩

/-- Recursive partial-sum characterization of the lazy $(\beta, \Delta)$-expansion of $x$. -/
def IsLazyDigitExpansion (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, a N ∈ Δ ∧
    x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) +
      ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) ∧
    ∀ d ∈ Δ,
      x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) +
        ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) → a N ≤ d

lemma isLazyDigitExpansion_def (β : ℝ) (Δ : Finset ℝ) (x : ℝ) (a : ℕ → ℝ) :
    IsLazyDigitExpansion β Δ x a =
      (∀ N : ℕ, a N ∈ Δ ∧
        x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) +
          ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) ∧
        ∀ d ∈ Δ,
          x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) +
            ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) → a N ≤ d) := rfl

@[simp, grind =] lemma isLazyDigitExpansion_iff {β : ℝ} {Δ : Finset ℝ} {x : ℝ} {a : ℕ → ℝ} :
    IsLazyDigitExpansion β Δ x a ↔
      ∀ N : ℕ, a N ∈ Δ ∧
        x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + a N / β ^ (N + 1) +
          ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) ∧
        ∀ d ∈ Δ,
          x ≤ (∑ n ∈ Finset.range N, a n / β ^ (n + 1)) + d / β ^ (N + 1) +
            ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) → a N ≤ d := .rfl

/-- For an allowable digit set and $x \in (0, d_m / (\beta - 1)]$, a sequence satisfies the
recursive lazy partial-sum definition if and only if it equals `lazyDigitSeq β Δ x`. -/
theorem isLazyDigitExpansion_iff_eq_lazyDigitSeq {β : ℝ} {Δ : Finset ℝ}
    (h : IsAllowableDigitSet β Δ) {x : ℝ} (hx : x ∈ Ioc 0 (digitBound β Δ)) (a : ℕ → ℝ) :
    IsLazyDigitExpansion β Δ x a ↔ a = lazyDigitSeq β Δ x := by
  have hstep : ∀ (N : ℕ) (d : ℝ),
      x ≤ (∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1)) + d / β ^ (N + 1) +
        ∑' n : ℕ, digitMax Δ / β ^ (N + n + 2) ↔
        (lazyDigitMap β Δ)^[N] x ≤ (d + digitBound β Δ) / β := fun N d ↦ by
    have hrem := lazyDigitMap_iterate_eq_sub_sum (Δ := Δ) h.pos x N
    rw [tsum_tail_digitMax_shift (Δ := Δ) h.one_lt N]
    calc x ≤ (∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1)) + d / β ^ (N + 1) +
          digitBound β Δ / β ^ (N + 1)
        ↔ x - ∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1) ≤
            d / β ^ (N + 1) + digitBound β Δ / β ^ (N + 1) :=
          ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
      _ ↔ (lazyDigitMap β Δ)^[N] x / β ^ N ≤ ((d + digitBound β Δ) / β) / β ^ N := by
          rw [hrem, div_div, mul_comm β (β ^ N), ← pow_succ, add_div]
      _ ↔ (lazyDigitMap β Δ)^[N] x ≤ (d + digitBound β Δ) / β :=
          div_le_div_iff_of_pos_right (pow_pos h.pos N)
  refine ⟨fun ha ↦ funext fun N ↦ ?_, fun ha N ↦ ?_⟩
  · induction N using Nat.strong_induction_on with
    | ind N ih =>
      have hsum : ∑ n ∈ Finset.range N, a n / β ^ (n + 1) =
          ∑ n ∈ Finset.range N, lazyDigitSeq β Δ x n / β ^ (n + 1) :=
        Finset.sum_congr rfl fun n hn ↦ by rw [ih n (Finset.mem_range.mp hn)]
      obtain ⟨ha_mem, ha_ge, ha_min⟩ := ha N
      rw [hsum, hstep N] at ha_ge
      have hmem_it := (lazyDigitMap_iterate_mem_Ioc h hx N).2
      exact ((lazySetDigit_eq_iff h.nonempty h.one_lt hmem_it).mpr
        ⟨ha_mem, ha_ge, fun d hd hxd ↦ ha_min d hd (by rw [hsum, hstep N]; exact hxd)⟩).symm
  · subst ha
    obtain ⟨h1, h2, h3⟩ := (lazySetDigit_eq_iff h.nonempty h.one_lt
      (lazyDigitMap_iterate_mem_Ioc h hx N).2).mp rfl
    exact ⟨h1, (hstep N _).mpr h2, fun d hd hxd ↦ h3 d hd ((hstep N d).mp hxd)⟩

end LazyDigitExpansion

section WorkedExamplesAndWitnesses

private lemma greedySetDigit_eq_of_lt {β : ℝ} {Δ : Finset ℝ} {x d : ℝ}
    (h0 : 0 ∈ Δ) (hx : 0 ≤ x) (hd : d ∈ Δ) (hdx : d / β ≤ x)
    (hnext : ∀ e ∈ Δ, d < e → x < e / β) : greedySetDigit β Δ x = d :=
  (greedySetDigit_eq_iff h0 hx).mpr ⟨hd, hdx, fun e he hex ↦
    le_of_not_gt fun hde ↦ (hnext e he hde).not_ge hex⟩

private lemma lazySetDigit_eq_of_lt {β : ℝ} {Δ : Finset ℝ} {x d : ℝ}
    (hne : Δ.Nonempty) (hβ : 1 < β) (hx : x ≤ digitBound β Δ)
    (hd : d ∈ Δ) (hxd : x ≤ (d + digitBound β Δ) / β)
    (hprev : ∀ e ∈ Δ, e < d → (e + digitBound β Δ) / β < x) : lazySetDigit β Δ x = d :=
  (lazySetDigit_eq_iff hne hβ hx).mpr ⟨hd, hxd, fun e he hxe ↦
    le_of_not_gt fun hed ↦ (hprev e he hed).not_ge hxe⟩

private lemma one_div_goldenRatio_eq : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
  have hsq := Real.goldenRatio_sq
  rw [div_eq_iff Real.goldenRatio_ne_zero]; linarith

private lemma one_div_goldenRatio_sub_one :
    1 / (Real.goldenRatio - 1) = Real.goldenRatio := by
  have hsq := Real.goldenRatio_sq
  rw [div_eq_iff (sub_pos.mpr Real.one_lt_goldenRatio).ne']; linarith

/-- Golden-ratio greedy digit set $\{0, 1, \varphi + 1 / \varphi, \varphi^2\}$. -/
noncomputable def goldenGreedyDigitSet : Finset ℝ :=
  {0, 1, Real.goldenRatio + 1 / Real.goldenRatio, Real.goldenRatio ^ 2}

lemma goldenGreedyDigitSet_def :
    goldenGreedyDigitSet =
      {0, 1, Real.goldenRatio + 1 / Real.goldenRatio, Real.goldenRatio ^ 2} := rfl

lemma digitMax_goldenGreedyDigitSet : digitMax goldenGreedyDigitSet = Real.goldenRatio ^ 2 := by
  have hne : goldenGreedyDigitSet.Nonempty := ⟨0, by simp [goldenGreedyDigitSet_def]⟩
  rw [digitMax_of_nonempty hne]
  refine le_antisymm (Finset.max'_le _ _ _ fun d hd ↦ ?_)
    (Finset.le_max' _ _ (by simp [goldenGreedyDigitSet_def]))
  simp only [goldenGreedyDigitSet_def, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two, one_div_goldenRatio_eq,
      Real.goldenRatio_sq]

/-- The digit set $\{0, 1, \varphi + 1 / \varphi, \varphi^2\}$ is allowable for $\varphi$. -/
theorem isAllowableDigitSet_goldenGreedyDigitSet :
    IsAllowableDigitSet Real.goldenRatio goldenGreedyDigitSet := by
  refine isAllowableDigitSet_of_le_two Real.one_lt_goldenRatio Real.goldenRatio_lt_two.le
    (by simp [goldenGreedyDigitSet_def]) (fun d hd ↦ ?_) ?_
  · simp only [goldenGreedyDigitSet_def, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      nlinarith [Real.one_lt_goldenRatio, one_div_goldenRatio_eq]
  · rw [digitMax_goldenGreedyDigitSet]; exact pow_pos Real.goldenRatio_pos 2

/-- Piecewise branches of $T_{\varphi, \Delta}$ on
$\Delta = \{0, 1, \varphi + 1 / \varphi, \varphi^2\}$. -/
theorem greedyDigitMap_goldenGreedyDigitSet_branches {x : ℝ} :
    (x ∈ Ico 0 (1 / Real.goldenRatio) →
      greedyDigitMap Real.goldenRatio goldenGreedyDigitSet x = Real.goldenRatio * x) ∧
    (x ∈ Ico (1 / Real.goldenRatio) (1 + 1 / Real.goldenRatio ^ 2) →
      greedyDigitMap Real.goldenRatio goldenGreedyDigitSet x = Real.goldenRatio * x - 1) ∧
    (x ∈ Ico (1 + 1 / Real.goldenRatio ^ 2) Real.goldenRatio →
      greedyDigitMap Real.goldenRatio goldenGreedyDigitSet x =
        Real.goldenRatio * x - (Real.goldenRatio + 1 / Real.goldenRatio)) ∧
    (x ∈ Ico Real.goldenRatio (Real.goldenRatio ^ 2 / (Real.goldenRatio - 1)) →
      greedyDigitMap Real.goldenRatio goldenGreedyDigitSet x =
        Real.goldenRatio * x - Real.goldenRatio ^ 2) := by
  have hφ := Real.goldenRatio_pos
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have h12 : (1 : ℝ) < Real.goldenRatio + 1 / Real.goldenRatio := by
    linarith [Real.one_lt_goldenRatio, div_pos one_pos hφ]
  have h23 : Real.goldenRatio + 1 / Real.goldenRatio < Real.goldenRatio ^ 2 := by
    linarith [Real.goldenRatio_lt_two, one_div_goldenRatio_eq, Real.goldenRatio_sq]
  have hsum_div : (Real.goldenRatio + 1 / Real.goldenRatio) / Real.goldenRatio =
      1 + 1 / Real.goldenRatio ^ 2 := by field_simp [hφ.ne']
  have hsq_div : Real.goldenRatio ^ 2 / Real.goldenRatio = Real.goldenRatio := by
    field_simp [hφ.ne']
  have he : ∀ e ∈ goldenGreedyDigitSet,
      e = 0 ∨ e = 1 ∨ e = Real.goldenRatio + 1 / Real.goldenRatio ∨ e = Real.goldenRatio ^ 2 := by
    intro e he; simpa [goldenGreedyDigitSet_def] using he
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [greedyDigitMap_apply, greedySetDigit_eq_of_lt (d := 0)
      (by simp [goldenGreedyDigitSet_def]) hx.1
      (by simp [goldenGreedyDigitSet_def]) (by simpa using hx.1) fun e hmem hlt ↦ ?_]
    · ring
    · rcases he e hmem with rfl | rfl | rfl | rfl
      · linarith
      · exact hx.2
      · exact hx.2.trans ((div_lt_div_iff_of_pos_right hφ).mpr h12)
      · exact hx.2.trans ((div_lt_div_iff_of_pos_right hφ).mpr (h12.trans h23))
  · rw [greedyDigitMap_apply, greedySetDigit_eq_of_lt (d := 1)
      (by simp [goldenGreedyDigitSet_def])
      ((div_nonneg zero_le_one hφ.le).trans hx.1) (by simp [goldenGreedyDigitSet_def]) hx.1
      fun e hmem hlt ↦ ?_]
    rcases he e hmem with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · exact hsum_div ▸ hx.2
    · exact (hsum_div ▸ hx.2).trans ((div_lt_div_iff_of_pos_right hφ).mpr h23)
  · have hx0 : 0 ≤ x := by
      have hp : 0 ≤ 1 + 1 / Real.goldenRatio ^ 2 := by positivity
      exact hp.trans hx.1
    rw [greedyDigitMap_apply, greedySetDigit_eq_of_lt
      (d := Real.goldenRatio + 1 / Real.goldenRatio)
      (by simp [goldenGreedyDigitSet_def]) hx0
      (by simp [goldenGreedyDigitSet_def]) (hsum_div ▸ hx.1) fun e hmem hlt ↦ ?_]
    rcases he e hmem with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · exact hsq_div.symm ▸ (show x < Real.goldenRatio by exact hx.2)
  · rw [greedyDigitMap_piecewise_last ⟨0, by simp [goldenGreedyDigitSet_def]⟩,
      digitMax_goldenGreedyDigitSet]
    rw [digitMax_goldenGreedyDigitSet, hsq_div]; exact hx.1

/-- Dual golden-ratio lazy digit set $\{0, 1 - 1 / \varphi, \varphi, \varphi^2\}$. -/
noncomputable def goldenLazyDigitSet : Finset ℝ :=
  {0, 1 - 1 / Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2}

lemma goldenLazyDigitSet_def :
    goldenLazyDigitSet =
      {0, 1 - 1 / Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2} := rfl

/-- The dual of `{0, 1, φ + 1 / φ, φ ^ 2}` is `{0, 1 - 1 / φ, φ, φ ^ 2}`. -/
theorem dualDigitSet_goldenGreedyDigitSet :
    dualDigitSet goldenGreedyDigitSet = goldenLazyDigitSet := by
  have hmax := digitMax_goldenGreedyDigitSet
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  ext x
  rw [mem_dualDigitSet, hmax]
  simp only [goldenGreedyDigitSet_def, goldenLazyDigitSet_def, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨d, rfl | rfl | rfl | rfl, rfl⟩
    · right; right; right; linarith
    · right; right; left; linarith
    · right; left; linarith
    · left; linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Real.goldenRatio ^ 2, Or.inr (Or.inr (Or.inr rfl)), sub_self _⟩
    · exact ⟨Real.goldenRatio + 1 / Real.goldenRatio, Or.inr (Or.inr (Or.inl rfl)), by linarith⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by linarith⟩
    · exact ⟨0, Or.inl rfl, sub_zero _⟩

/-- The dual digit set $\widetilde{\Delta} = \{0, 1 - 1 / \varphi, \varphi, \varphi^2\}$ is
allowable for $\varphi$. -/
theorem isAllowableDigitSet_goldenLazyDigitSet :
    IsAllowableDigitSet Real.goldenRatio goldenLazyDigitSet := by
  rw [← dualDigitSet_goldenGreedyDigitSet]
  exact isAllowableDigitSet_dualDigitSet isAllowableDigitSet_goldenGreedyDigitSet

private lemma digitMax_goldenLazyDigitSet : digitMax goldenLazyDigitSet = Real.goldenRatio ^ 2 := by
  rw [← dualDigitSet_goldenGreedyDigitSet, digitMax_dualDigitSet
    (by simp [goldenGreedyDigitSet_def])
    (fun _ hd ↦ isAllowableDigitSet_goldenGreedyDigitSet.nonneg hd),
    digitMax_goldenGreedyDigitSet]

/-- Piecewise branches of $L_{\varphi, \widetilde{\Delta}}$ on
$\widetilde{\Delta} = \{0, 1 - 1 / \varphi, \varphi, \varphi^2\}$. -/
theorem lazyDigitMap_goldenLazyDigitSet_branches {x : ℝ} :
    (x ∈ Ioc 0 (Real.goldenRatio / (Real.goldenRatio - 1)) →
      lazyDigitMap Real.goldenRatio goldenLazyDigitSet x = Real.goldenRatio * x) ∧
    (x ∈ Ioc (Real.goldenRatio / (Real.goldenRatio - 1))
        ((Real.goldenRatio + 3) / Real.goldenRatio) →
      lazyDigitMap Real.goldenRatio goldenLazyDigitSet x =
        Real.goldenRatio * x - (1 - 1 / Real.goldenRatio)) ∧
    (x ∈ Ioc ((Real.goldenRatio + 3) / Real.goldenRatio)
        ((2 * Real.goldenRatio - 1) / (Real.goldenRatio - 1)) →
      lazyDigitMap Real.goldenRatio goldenLazyDigitSet x =
        Real.goldenRatio * x - Real.goldenRatio) ∧
    (x ∈ Ioc ((2 * Real.goldenRatio - 1) / (Real.goldenRatio - 1))
        (Real.goldenRatio ^ 2 / (Real.goldenRatio - 1)) →
      lazyDigitMap Real.goldenRatio goldenLazyDigitSet x =
        Real.goldenRatio * x - Real.goldenRatio ^ 2) := by
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  have hinv := one_div_goldenRatio_eq
  have hinv1 := one_div_goldenRatio_sub_one
  have hB : digitBound Real.goldenRatio goldenLazyDigitSet =
      Real.goldenRatio ^ 2 / (Real.goldenRatio - 1) := by
    rw [digitBound_def, digitMax_goldenLazyDigitSet]
  have hB_lin : digitBound Real.goldenRatio goldenLazyDigitSet = 2 * Real.goldenRatio + 1 := by
    rw [hB, div_eq_mul_inv, ← one_div, hinv1]; nlinarith [hsq]
  have h_lin : ∀ a b : ℝ,
      (a + digitBound Real.goldenRatio goldenLazyDigitSet) / Real.goldenRatio = b ↔
        a + (2 * Real.goldenRatio + 1) = b * Real.goldenRatio := fun a b ↦ by
    rw [hB_lin, div_eq_iff hφ.ne']
  have he0 : (0 + digitBound Real.goldenRatio goldenLazyDigitSet) / Real.goldenRatio =
      Real.goldenRatio / (Real.goldenRatio - 1) := by
    rw [h_lin, div_mul_eq_mul_div, div_eq_mul_inv, ← one_div, hinv1]; nlinarith [hsq]
  have he1 : ((1 - 1 / Real.goldenRatio) + digitBound Real.goldenRatio goldenLazyDigitSet) /
      Real.goldenRatio = (Real.goldenRatio + 3) / Real.goldenRatio := by
    rw [h_lin, div_mul_cancel₀ _ hφ.ne']; linarith [hinv]
  have he2 : (Real.goldenRatio + digitBound Real.goldenRatio goldenLazyDigitSet) /
      Real.goldenRatio = (2 * Real.goldenRatio - 1) / (Real.goldenRatio - 1) := by
    rw [h_lin, div_mul_eq_mul_div, div_eq_mul_inv, ← one_div, hinv1]; nlinarith [hsq]
  have he3 : (Real.goldenRatio ^ 2 + digitBound Real.goldenRatio goldenLazyDigitSet) /
      Real.goldenRatio = Real.goldenRatio ^ 2 / (Real.goldenRatio - 1) := by
    rw [h_lin, ← hB, hB_lin]; nlinarith [hsq]
  have h01 : (0 : ℝ) < 1 - 1 / Real.goldenRatio := by linarith [Real.goldenRatio_lt_two, hinv]
  have h12 : 1 - 1 / Real.goldenRatio < Real.goldenRatio := by
    linarith [Real.one_lt_goldenRatio, hinv]
  have h23 : Real.goldenRatio < Real.goldenRatio ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
  have hne : goldenLazyDigitSet.Nonempty := ⟨0, by simp [goldenLazyDigitSet_def]⟩
  have he : ∀ e ∈ goldenLazyDigitSet,
      e = 0 ∨ e = 1 - 1 / Real.goldenRatio ∨ e = Real.goldenRatio ∨ e = Real.goldenRatio ^ 2 := by
    intro e he; simpa [goldenLazyDigitSet_def] using he
  have hle_B : ∀ a : ℝ, a ≤ Real.goldenRatio ^ 2 →
      (a + digitBound Real.goldenRatio goldenLazyDigitSet) / Real.goldenRatio ≤
        digitBound Real.goldenRatio goldenLazyDigitSet := fun a ha ↦ by
    rw [hB, ← he3]
    exact div_le_div_of_nonneg_right (by linarith) hφ.le
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [lazyDigitMap_piecewise_zero Real.one_lt_goldenRatio (by simp [goldenLazyDigitSet_def])
      (fun _ hd ↦ isAllowableDigitSet_goldenLazyDigitSet.nonneg hd)]
    rw [digitBound_sub_digitMax_div Real.one_lt_goldenRatio, ← zero_add (digitBound _ _), he0]
    exact hx
  · rw [lazyDigitMap_apply, lazySetDigit_eq_of_lt (d := 1 - 1 / Real.goldenRatio)
      hne Real.one_lt_goldenRatio (hx.2.trans (he1 ▸ hle_B _ (h12.trans h23).le))
      (by simp [goldenLazyDigitSet_def]) (he1 ▸ hx.2) fun e hmem hlt ↦ ?_]
    rcases he e hmem with rfl | rfl | rfl | rfl
    · exact he0 ▸ hx.1
    · linarith
    · linarith
    · linarith [h12.trans h23]
  · rw [lazyDigitMap_apply, lazySetDigit_eq_of_lt (d := Real.goldenRatio)
      hne Real.one_lt_goldenRatio (hx.2.trans (he2 ▸ hle_B _ h23.le))
      (by simp [goldenLazyDigitSet_def]) (he2 ▸ hx.2) fun e hmem hlt ↦ ?_]
    rcases he e hmem with rfl | rfl | rfl | rfl
    · exact (he1 ▸ hx.1).trans' (div_lt_div_of_pos_right (by linarith) hφ)
    · exact he1 ▸ hx.1
    · linarith
    · linarith
  · rw [lazyDigitMap_apply, lazySetDigit_eq_of_lt (d := Real.goldenRatio ^ 2)
      hne Real.one_lt_goldenRatio (hB ▸ hx.2)
      (by simp [goldenLazyDigitSet_def]) (he3 ▸ hx.2) fun e hmem hlt ↦ ?_]
    rcases he e hmem with rfl | rfl | rfl | rfl
    · exact (he2 ▸ hx.1).trans' (div_lt_div_of_pos_right (by linarith) hφ)
    · exact (he2 ▸ hx.1).trans' (div_lt_div_of_pos_right (by linarith) hφ)
    · exact he2 ▸ hx.1
    · linarith

/-- Conjugacy specialization for the golden-ratio greedy and lazy digit-set transformations. -/
theorem lazyDigitMap_goldenLazyDigitSet_conj {x : ℝ}
    (hx : x ∈ Ico 0 (Real.goldenRatio ^ 2 / (Real.goldenRatio - 1))) :
    lazyDigitMap Real.goldenRatio goldenLazyDigitSet
        (digitConjMap Real.goldenRatio goldenGreedyDigitSet x) =
      digitConjMap Real.goldenRatio goldenGreedyDigitSet
        (greedyDigitMap Real.goldenRatio goldenGreedyDigitSet x) := by
  rw [← dualDigitSet_goldenGreedyDigitSet]
  refine lazyDigitMap_conj_greedyDigitMap isAllowableDigitSet_goldenGreedyDigitSet ?_
  simpa [digitBound_def, digitMax_goldenGreedyDigitSet] using hx

/-- Positive base-2 witness: $\{0, 1\}$ is an allowable digit set for $\beta = 2$. -/
theorem isAllowableDigitSet_zero_one : IsAllowableDigitSet 2 ({0, 1} : Finset ℝ) := by
  refine isAllowableDigitSet_of_le_two one_lt_two le_rfl (by simp) (fun d hd ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
  · rw [digitMax_of_nonempty ⟨0, by simp⟩]
    exact lt_of_lt_of_le zero_lt_one (Finset.le_max' _ 1 (by simp))

/-- Symmetric digit-set witness: $\widetilde{\{0, 1\}} = \{0, 1\}$. -/
theorem dualDigitSet_zero_one : dualDigitSet ({0, 1} : Finset ℝ) = {0, 1} := by
  have hmax : digitMax ({0, 1} : Finset ℝ) = 1 := by
    rw [digitMax_of_nonempty ⟨0, by simp⟩]
    refine le_antisymm (Finset.max'_le _ _ _ fun d hd ↦ ?_) (Finset.le_max' _ 1 (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
  ext x; rw [mem_dualDigitSet, hmax]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨d, hd, h⟩ ↦ by rcases hd with rfl | rfl <;> [right; left] <;> linarith,
    fun hx ↦ ?_⟩
  rcases hx with rfl | rfl
  · exact ⟨1, Or.inr rfl, by norm_num⟩
  · exact ⟨0, Or.inl rfl, by norm_num⟩

/-- Non-vacuity witness on nontrivial real base and finite real digit set. -/
theorem exists_isAllowableDigitSet : ∃ (β : ℝ) (Δ : Finset ℝ), IsAllowableDigitSet β Δ :=
  ⟨2, {0, 1}, isAllowableDigitSet_zero_one⟩

/-- Gap-sharpness counterexample: $\{0, 2\}$ is not allowable for $\beta = 3$ since
$2 - 0 = 2 > 2 / (3 - 1) = 1$. -/
theorem not_isAllowableDigitSet_zero_two_three :
    ¬ IsAllowableDigitSet 3 ({0, 2} : Finset ℝ) := fun h ↦ by
  have hgap : (2 : ℝ) - 0 ≤ digitBound 3 ({0, 2} : Finset ℝ) :=
    h.gap_le (by simp) (by simp) (by norm_num) fun c hc ⟨hc0, hc2⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> linarith
  have hmax : digitMax ({0, 2} : Finset ℝ) = 2 := by
    rw [digitMax_of_nonempty ⟨0, by simp⟩]
    refine le_antisymm (Finset.max'_le _ _ _ fun d hd ↦ ?_) (Finset.le_max' _ 2 (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
  rw [digitBound_def, hmax] at hgap; norm_num at hgap

/-- Sharpness witness for Pedicini's condition: when $\beta = 3$ and $\Delta = \{0, 2\}$, the
greedy map fails invariance on $[0, d_m / (\beta - 1)) = [0, 1)$ at $x = 1 / 2$. -/
theorem greedyDigitMap_zero_two_three_not_mem_Ico :
    greedyDigitMap 3 ({0, 2} : Finset ℝ) (1 / 2) = 3 / 2 := by
  have hd : greedySetDigit 3 ({0, 2} : Finset ℝ) (1 / 2) = 0 := by
    rw [greedySetDigit_eq_iff (by simp) (by norm_num)]
    refine ⟨by simp, by norm_num, fun e he hex ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact le_rfl
    · norm_num at hex
  rw [greedyDigitMap_apply, hd]; norm_num

/-- Non-tautology witness: there exist $\beta > 1$ and finite digit sets $\Delta$ containing
$0$ with positive maximum that fail Pedicini's allowable digit set condition. -/
theorem exists_not_isAllowableDigitSet :
    ∃ (β : ℝ) (Δ : Finset ℝ), 1 < β ∧ 0 ∈ Δ ∧ ¬ IsAllowableDigitSet β Δ :=
  ⟨3, {0, 2}, by norm_num, by simp, not_isAllowableDigitSet_zero_two_three⟩

end WorkedExamplesAndWitnesses

end Papers.arxiv_2102_08627
