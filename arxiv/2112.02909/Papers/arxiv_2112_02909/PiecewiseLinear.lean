module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Bottlegraphs
public import Papers.arxiv_2112_02909.Defs
public import Papers.arxiv_2112_02909.PropTilings
public import PaperLib.Combinatorics.OrderedGraph.AlmostPerfectTiling
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2112_02909.Properties
import Papers.arxiv_2112_02909.Tightness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Proportional Tiling Thresholds, Endpoint Limits, and Concluding Corollaries

This module formalizes the remaining results of Sections 13 and 14 of Andrea Freschi and Andrew
Treglown (*Dirac-type results for tilings and coverings in ordered graphs*, `arXiv:2112.02909`),
all proved under standard Lean axioms:

1. **Piecewise-linear formulas and continuity**
   (`orderedPropTilingThreshold_orderedCompleteMultipartite_piece`,
   `orderedPropTilingThreshold_orderedCompleteMultipartite_tail`, `pwlinear_coincides_at_pred`,
   `orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup'`,
   `continuousOn_orderedPropTilingThreshold_orderedCompleteMultipartite`).
2. **Piece-count counterexamples and sharp characterization** (`strictJumpCount`,
   `counterexample_pwlinear_piece_count_122`, `counterexample_pwlinear_piece_count_11`,
   `affinePieceCount`, `affinePieceCount_eq_strictJumpCount_or_succ`,
   `exists_piecewise_affine_partition_orderedCompleteMultipartite`).
3. **Endpoint limits of `χ_cr^*(x, H)`** (`tendsto_orderedPropTilingThreshold_zero`,
   `tendsto_orderedPropCriticalChromaticNumber_zero`,
   `tendsto_orderedPropCriticalChromaticNumber_one_left`,
   `tendsto_orderedPropCriticalChromaticNumber_one_Iic`).
4. **Conditional corollaries of `SimpleGraph.OrderedShokoufandehZhaoConjecture`**
   (`almostPerfectOrderedTilingConst_le_of_orderedShokoufandehZhao`,
   `exists_constant_uncovered_of_orderedShokoufandehZhao`).

## Main declarations

- `orderedPropTilingThreshold_orderedCompleteMultipartite_piece`,
  `orderedPropTilingThreshold_orderedCompleteMultipartite_tail`, `pwlinear_coincides_at_pred`,
  `orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup'`,
  `continuousOn_orderedPropTilingThreshold_orderedCompleteMultipartite`.
- `strictJumpCount`, `strictJumpCount_def`, `affinePieceCount`, `affinePieceCount_def`,
  `affinePieceCount_eq_strictJumpCount_or_succ`, `counterexample_pwlinear_piece_count_122`,
  `counterexample_pwlinear_piece_count_11`,
  `exists_piecewise_affine_partition_orderedCompleteMultipartite`.
- `tendsto_orderedPropTilingThreshold_zero`, `tendsto_orderedPropCriticalChromaticNumber_zero`,
  `tendsto_orderedPropCriticalChromaticNumber_one_left`,
  `tendsto_orderedPropCriticalChromaticNumber_one_Iic`.
- `almostPerfectOrderedTilingConst_le_of_orderedShokoufandehZhao`,
  `exists_constant_uncovered_of_orderedShokoufandehZhao`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- Proposition 13.3 (`\label{pwlinear}`, lines 2151–2217) and Footnote 5 (line 2158).
- Proposition 13.4 (lines 2221–2243): endpoint limits as `x → 1` and `x → 0`.
- Section 14 (`\label{sec:conc}`, lines 2261–2269): conditional consequences of
  `SimpleGraph.OrderedShokoufandehZhaoConjecture`.

## Formalization Notes

Line 2160 of `main.tex` states that `f(x, H)` has `r'` affine pieces where `r'` counts strict
inequalities in `ℓ_1 ≤ ⋯ ≤ ℓ_r`. Because the `t = r - 1` branch coincides with the tail formula
(`pwlinear_coincides_at_pred`), `ℓ = ![1, 2, 2]` has `strictJumpCount ℓ = 1` yet `2` pieces
(`counterexample_pwlinear_piece_count_122`) and `ℓ = ![1, 1]` has `strictJumpCount ℓ = 0` yet `1`
piece (`counterexample_pwlinear_piece_count_11`). The exact count is `affinePieceCount ℓ`, equal
to `r'` when `ℓ_{r-1} < ℓ_r` and `r' + 1` when `ℓ_{r-1} = ℓ_r`
(`affinePieceCount_eq_strictJumpCount_or_succ`,
`exists_piecewise_affine_partition_orderedCompleteMultipartite`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_02909

open Filter Finset SimpleGraph Topology

section PiecewiseHelpers

private lemma le_of_forall_nat_ge_add_div {A B C : ℝ} (N₀ : ℕ)
    (h : ∀ N : ℕ, N₀ ≤ N → A ≤ B + C / (N : ℝ)) : A ≤ B := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set N : ℕ := max N₀ (⌈C / ε⌉₊ + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hlt : C / ε < (N : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hdiv : C / (N : ℝ) < ε := by rwa [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hε]
  exact (h N (le_max_left _ _)).trans_lt (by linarith)

private lemma card_filter_val_lt {r t : ℕ} (ht : t ≤ r) :
    #(univ.filter fun i : Fin r ↦ i.1 < t) = t := by
  have himg : (univ : Finset (Fin t)).image (fun j : Fin t ↦ (⟨j.1, by omega⟩ : Fin r)) =
      univ.filter (fun i : Fin r ↦ i.1 < t) := by
    ext i; simp only [mem_image, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← himg, card_image_of_injective univ
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)), card_univ, Fintype.card_fin]

private lemma filter_val_lt_succ {r t : ℕ} (ht : t < r) :
    univ.filter (fun i : Fin r ↦ i.1 < t + 1) =
      insert ⟨t, ht⟩ (univ.filter (fun i : Fin r ↦ i.1 < t)) := by
  ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega

private lemma filter_val_lt_one {r : ℕ} (hr : 1 ≤ r) :
    univ.filter (fun i : Fin r ↦ i.1 < 1) = {⟨0, hr⟩} := by
  ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega

private lemma filter_val_lt_self (r : ℕ) : univ.filter (fun i : Fin r ↦ i.1 < r) = univ :=
  filter_true_of_mem fun i _ ↦ i.isLt

private noncomputable def pwCutoff {r : ℕ} (ℓ : Fin r → ℕ) (t : ℕ) : ℝ :=
  if ht : 0 < t ∧ t ≤ r then
    (t : ℝ) * (ℓ ⟨t - 1, by omega⟩ : ℝ) - ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ)
  else 0

private lemma pwCutoff_of_mem {r : ℕ} (ℓ : Fin r → ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) :
    pwCutoff ℓ t = (t : ℝ) * (ℓ ⟨t - 1, by omega⟩ : ℝ) -
      ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ) := by
  dsimp only [pwCutoff]; split_ifs with h; · rfl
  exfalso; omega

private lemma pwCutoff_one {r : ℕ} (hr : 1 ≤ r) (ℓ : Fin r → ℕ) : pwCutoff ℓ 1 = 0 := by
  rw [pwCutoff_of_mem ℓ le_rfl hr, filter_val_lt_one hr, sum_singleton]; simp

private lemma pwCutoff_succ_sub {r : ℕ} (ℓ : Fin r → ℕ) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < r) :
    pwCutoff ℓ (t + 1) - pwCutoff ℓ t =
      (t : ℝ) * ((ℓ ⟨t, ht⟩ : ℝ) - (ℓ ⟨t - 1, by omega⟩ : ℝ)) := by
  rw [pwCutoff_of_mem ℓ (by omega) (by omega), pwCutoff_of_mem ℓ ht1 ht.le,
    filter_val_lt_succ ht, sum_insert (by simp)]
  push_cast; ring

private lemma pwCutoff_mono {r : ℕ} {ℓ : Fin r → ℕ} (hmono : Monotone ℓ) {t₁ t₂ : ℕ}
    (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) (ht2 : t₂ ≤ r) : pwCutoff ℓ t₁ ≤ pwCutoff ℓ t₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := pwCutoff_succ_sub ℓ (ht1.trans hm) (Nat.lt_of_succ_le ht2)
    have hge : (ℓ ⟨m - 1, by omega⟩ : ℝ) ≤ (ℓ ⟨m, by omega⟩ : ℝ) := by
      exact_mod_cast hmono (show (⟨m - 1, by omega⟩ : Fin r) ≤ (⟨m, by omega⟩ : Fin r) by
        rw [Fin.le_def]; dsimp; omega)
    linarith [ih (by omega), mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hge)]

private lemma pwCutoff_nonneg {r : ℕ} (hr : 1 ≤ r) {ℓ : Fin r → ℕ} (hmono : Monotone ℓ)
    {t : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) : 0 ≤ pwCutoff ℓ t :=
  (pwCutoff_one hr ℓ).symm.trans_le (pwCutoff_mono hmono le_rfl ht1 htr)

private noncomputable def pwPieceVal {r : ℕ} (ℓ : Fin r → ℕ) (t : ℕ) (x : ℝ) : ℝ :=
  1 - ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) +
    x * ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ)) / ((∑ i : Fin r, ℓ i : ℝ) * (t : ℝ))

private lemma pwPieceVal_succ_sub {r : ℕ} {ℓ : Fin r → ℕ} (hpos : ∀ i, 0 < ℓ i) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t < r) (x : ℝ) :
    pwPieceVal ℓ (t + 1) x - pwPieceVal ℓ t x =
      ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) - x * pwCutoff ℓ (t + 1)) /
        ((∑ i : Fin r, ℓ i : ℝ) * (t : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
  have hh_pos : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (hpos ⟨0, by omega⟩)
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  rw [pwPieceVal, pwPieceVal, pwCutoff_of_mem ℓ (by omega) (by omega), filter_val_lt_succ ht,
    sum_insert (by simp), show (⟨t + 1 - 1, by omega⟩ : Fin r) = ⟨t, ht⟩ from rfl]
  field_simp [hh_pos.ne', ht_pos.ne', ht1_pos.ne']; push_cast; ring

private def cliqueTailMultipartite (t m q : ℕ) : SimpleGraph (Fin (t * m + q)) where
  Adj u v := u ≠ v ∧ (u.1 < t * m → v.1 < t * m → u.1 / m ≠ v.1 / m)
  symm.symm _ _ h := ⟨h.1.symm, fun hv hu hEq ↦ h.2 hu hv hEq.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelCliqueTailMultipartiteAdj (t m q : ℕ) :
    DecidableRel (cliqueTailMultipartite t m q).Adj :=
  fun _ _ ↦ by dsimp only [cliqueTailMultipartite]; exact inferInstance

private lemma minDegree_cliqueTailMultipartite {t m q : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (cliqueTailMultipartite t m q).minDegree = t * m + q - m := by
  let G := cliqueTailMultipartite t m q
  have htm : m ≤ t * m := Nat.le_mul_of_pos_left m ht
  have hn_pos : 0 < t * m + q := by omega
  have : Nonempty (Fin (t * m + q)) := ⟨⟨0, hn_pos⟩⟩
  have hdeg_first : ∀ u : Fin (t * m + q), u.1 < t * m → G.degree u = t * m + q - m := fun u hu ↦ by
    set k : ℕ := u.1 / m
    have hk : k < t := Nat.div_lt_of_lt_mul (mul_comm t m ▸ hu)
    let partSet : Finset (Fin (t * m + q)) := (univ : Finset (Fin m)).image fun j : Fin m ↦
      ⟨k * m + j.1, by have := Nat.mul_le_mul_right m hk; have := j.isLt; nlinarith⟩
    have hcompl : (G.neighborFinset u)ᶜ = partSet := by
      ext v; simp only [mem_compl, G.mem_neighborFinset, partSet, mem_image, mem_univ, true_and]
      change ¬ (u ≠ v ∧ (u.1 < t * m → v.1 < t * m → u.1 / m ≠ v.1 / m)) ↔ _
      refine ⟨fun hnot ↦ ?_, fun ⟨j, hj⟩ ⟨_, hdiv⟩ ↦ ?_⟩
      · by_cases hv : v.1 < t * m
        · have hdiv : k = v.1 / m := by
            dsimp only [k]; by_cases huv : u = v; · subst huv; rfl
            exact not_ne_iff.mp fun hne ↦ hnot ⟨huv, fun _ _ ↦ hne⟩
          exact ⟨⟨v.1 % m, Nat.mod_lt _ hm⟩,
            Fin.ext (by dsimp only; rw [hdiv, mul_comm (v.1 / m) m, Nat.div_add_mod])⟩
        · exact (hnot ⟨fun hEq ↦ hv (hEq ▸ hu), fun _ hv' ↦ (hv hv').elim⟩).elim
      · subst hj
        have hlt : k * m + j.1 < t * m := by
          have := Nat.mul_le_mul_right m hk; have := j.isLt; nlinarith
        have hval : (k * m + j.1) / m = k := by
          rw [mul_comm k m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
        exact hdiv hu hlt hval.symm
    have hcard_part : #partSet = m := by
      rw [card_image_of_injective _ (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp only at this; omega)), card_univ, Fintype.card_fin]
    have htot := card_add_card_compl (G.neighborFinset u)
    rw [G.card_neighborFinset_eq_degree u, hcompl, hcard_part, Fintype.card_fin] at htot; omega
  refine le_antisymm ((G.minDegree_le_degree ⟨0, hn_pos⟩).trans_eq
    (hdeg_first ⟨0, hn_pos⟩ (by positivity))) ?_
  obtain ⟨u, hu_min⟩ := G.exists_minimal_degree_vertex; rw [hu_min]
  by_cases hu : u.1 < t * m
  · exact (hdeg_first u hu).ge
  · have hsub : univ.erase u ⊆ G.neighborFinset u := fun v hv ↦
      (G.mem_neighborFinset u v).mpr ⟨(mem_erase.mp hv).1.symm, fun hu' _ ↦ (hu hu').elim⟩
    calc t * m + q - m ≤ t * m + q - 1 := by omega
      _ = #(univ.erase u) := by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
      _ ≤ G.degree u := by rw [← G.card_neighborFinset_eq_degree u]; exact card_le_card hsub

private lemma card_inter_head_cliqueTailMultipartite_le {r t m q : ℕ} {ℓ : Fin r → ℕ}
    (hpos : ∀ i, 0 < ℓ i) (ht : t < r) {S : Finset (Fin (t * m + q))}
    (hS : (orderedCompleteMultipartite ℓ).SpansOrderedCopy (cliqueTailMultipartite t m q)
      (S : Set (Fin (t * m + q)))) :
    #(S ∩ univ.filter (fun v : Fin (t * m + q) ↦ v.1 < t * m)) ≤
      ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), ℓ i := by
  rcases spansOrderedCopy_iff.mp hS with ⟨f, hf⟩
  let S_t : ℕ := ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), ℓ i
  let w : Fin (t + 1) → Fin (∑ i : Fin r, ℓ i) :=
    fun j ↦ intervalSigmaEquiv ℓ ⟨⟨j.1, by omega⟩, ⟨0, hpos _⟩⟩
  have hw_part : ∀ j : Fin (t + 1), intervalPart ℓ (w j) = ⟨j.1, by omega⟩ :=
    fun j ↦ intervalPart_intervalSigmaEquiv ℓ _
  have hw_le_last : ∀ j : Fin (t + 1), w j ≤ w (Fin.last t) := fun j ↦ by
    rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
    · exact le_rfl
    · exact (lt_of_mem_intervalBlock ℓ (show (⟨j.1, by omega⟩ : Fin r) < ⟨t, ht⟩ by
          rw [Fin.lt_def]; exact hlt) ((mem_intervalBlock ℓ _ _).mpr (hw_part j))
        ((mem_intervalBlock ℓ _ _).mpr (hw_part (Fin.last t)))).le
  have hw_last_val : (w (Fin.last t)).1 = S_t := by
    rw [intervalSigmaEquiv_apply_val, add_zero, intervalPrefixSum_def]
    exact sum_congr (by ext i; simp [Fin.lt_def]) fun _ _ ↦ rfl
  have hfw_ge : t * m ≤ (f (w (Fin.last t))).1 := by
    by_contra hlt; push Not at hlt
    have hj_lt : ∀ j : Fin (t + 1), (f (w j)).1 < t * m := fun j ↦
      (Fin.le_def.mp (f.monotone (hw_le_last j))).trans_lt hlt
    let partIdx : Fin (t + 1) → Fin t := fun j ↦
      ⟨(f (w j)).1 / m, Nat.div_lt_of_lt_mul (mul_comm t m ▸ hj_lt j)⟩
    obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt partIdx (by simp)
    have hadj_H : (orderedCompleteMultipartite ℓ).Adj (w j₁) (w j₂) := by
      rw [orderedCompleteMultipartite_adj, hw_part, hw_part]
      exact fun hEq ↦ hj_ne (Fin.ext (by simpa using congrArg Fin.val hEq))
    exact (f.map_adj hadj_H).2 (hj_lt j₁) (hj_lt j₂) (congrArg Fin.val hj_eq)
  have hsub : S ∩ univ.filter (fun v : Fin (t * m + q) ↦ v.1 < t * m) ⊆
      (univ.filter (fun u : Fin (∑ i : Fin r, ℓ i) ↦ u.1 < S_t)).image f := fun v hv ↦ by
    rcases mem_inter.mp hv with ⟨hvS, hvU⟩
    rcases (hf ▸ mem_coe.mpr hvS : v ∈ Set.range f) with ⟨u, rfl⟩
    have hfu_lt : (f u).1 < (f (w (Fin.last t))).1 := ((mem_filter.mp hvU).2).trans_le hfw_ge
    have hu_lt : u < w (Fin.last t) := by
      by_contra hge; push Not at hge
      exact absurd (Fin.le_def.mp (f.monotone hge)) (not_le.mpr hfu_lt)
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hw_last_val ▸ hu_lt⟩, rfl⟩
  exact (card_le_card hsub).trans_eq ((card_image_of_injective _ f.injective).trans
    (card_filter_val_lt (sum_le_sum_of_subset fun _ _ ↦ mem_univ _)))

end PiecewiseHelpers

section PiecewiseFormulas

/-- Intermediate-piece formula for the proportional ordered tiling threshold of a monotone complete
`r`-partite ordered graph `orderedCompleteMultipartite ℓ` when `(1 - x) / x * h` lies in the `t`-th
cutoff interval (`1 ≤ t ≤ r - 1`). -/
theorem orderedPropTilingThreshold_orderedCompleteMultipartite_piece {r : ℕ} (hr : 2 ≤ r)
    {ℓ : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ℓ i) (hmono : Monotone ℓ)
    {t : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r - 1) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hlow : (t : ℝ) * (ℓ ⟨t - 1, by omega⟩ : ℝ) -
        (∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ)) ≤
      (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ))
    (hhigh : (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ) <
      ((t + 1 : ℕ) : ℝ) * (ℓ ⟨t, by omega⟩ : ℝ) -
        (∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t + 1), (ℓ i : ℝ))) :
    orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x =
      1 - ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) +
          x * ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ)) /
        ((∑ i : Fin r, ℓ i : ℝ) * (t : ℝ)) := by
  classical
  let H := orderedCompleteMultipartite ℓ
  let h : ℕ := ∑ i : Fin r, ℓ i
  set S_t : ℕ := ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), ℓ i
  have ht_lt : t < r := by omega
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
  have hh1 : 1 ≤ h := lt_of_lt_of_le (hpos ⟨0, by omega⟩)
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hχ : 2 ≤ H.intervalChromaticNumber := by
    rw [intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos]; exact hr
  have hSt_cast : (∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), (ℓ i : ℝ)) = (S_t : ℝ) := by
    simp [S_t]
  have hh_cast : (∑ i : Fin r, (ℓ i : ℝ)) = (h : ℝ) := by simp [h]
  rw [hSt_cast, hh_cast] at hlow ⊢; rw [hh_cast] at hhigh
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp only [sub_self, zero_div, zero_mul] at hlow
    have hi_le : ∀ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), ℓ i ≤ ℓ ⟨t - 1, by omega⟩ :=
      fun i hi ↦ hmono (show i ≤ ⟨t - 1, by omega⟩ by
        rw [Fin.le_def]; have := (mem_filter.mp hi).2; dsimp; omega)
    have hsum_eq : S_t = t * ℓ ⟨t - 1, by omega⟩ := le_antisymm
      ((sum_le_sum hi_le).trans_eq (by rw [sum_const, card_filter_val_lt ht_lt.le, smul_eq_mul]))
      (by exact_mod_cast (show (t : ℝ) * (ℓ ⟨t - 1, by omega⟩ : ℝ) ≤ (S_t : ℝ) by linarith))
    have hall_eq : ∀ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), ℓ i = ℓ ⟨t - 1, by omega⟩ :=
      (sum_eq_sum_iff_of_le hi_le).mp
        (hsum_eq.trans (by rw [sum_const, card_filter_val_lt ht_lt.le, smul_eq_mul]))
    have h0_eq : ℓ ⟨0, by omega⟩ = ℓ ⟨t - 1, by omega⟩ :=
      hall_eq ⟨0, by omega⟩ (mem_filter.mpr ⟨mem_univ _, ht1⟩)
    have : NeZero r := ⟨by omega⟩
    rw [orderedPropTilingThreshold_one,
      (orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min hr hpos
        (fun i ↦ hmono (Fin.zero_le i))).1, hh_cast]
    have hSt_r : (S_t : ℝ) = (t : ℝ) * (ℓ ⟨0, by omega⟩ : ℝ) := by
      rw [h0_eq]; exact_mod_cast hsum_eq
    rw [hSt_r]; field_simp [hh_pos.ne', ht_pos.ne']; ring
  · have hhigh' : (1 - x) / x * (h : ℝ) < (t : ℝ) * (ℓ ⟨t, ht_lt⟩ : ℝ) - (S_t : ℝ) := by
      rw [filter_val_lt_succ ht_lt, sum_insert (by simp), hSt_cast] at hhigh
      push_cast at hhigh; linarith
    set A : ℝ := ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) / (t : ℝ)
    have hA_ge : (ℓ ⟨t - 1, by omega⟩ : ℝ) ≤ A := by
      dsimp only [A]; rw [le_div_iff₀ ht_pos]; linarith
    have hA_lt : A < (ℓ ⟨t, ht_lt⟩ : ℝ) := by dsimp only [A]; rw [div_lt_iff₀ ht_pos]; linarith
    have hA_ge1 : (1 : ℝ) ≤ A :=
      (by exact_mod_cast hpos ⟨t - 1, by omega⟩ : (1 : ℝ) ≤ _).trans hA_ge
    have hSt_lt_h : S_t < h := by
      have hsp := (sum_filter_add_sum_filter_not univ (fun i : Fin r ↦ i.1 < t) ℓ).symm
      have hrem : 0 < ∑ i ∈ univ.filter (fun i : Fin r ↦ ¬ i.1 < t), ℓ i :=
        lt_of_lt_of_le (hpos ⟨t, ht_lt⟩)
          (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, by simp⟩))
      change h = S_t + _ at hsp; omega
    apply le_antisymm
    · refine le_of_forall_nat_ge_add_div 2 (C := x / (h : ℝ)) fun N hN2 ↦ ?_
      have hN1 : 0 < N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      set m : ℕ := ⌊(N : ℝ) * A⌋₊
      have hNlt_le_m : N * ℓ ⟨t - 1, by omega⟩ ≤ m :=
        Nat.le_floor <| (Nat.cast_mul N _).trans_le (mul_le_mul_of_nonneg_left hA_ge hN_pos.le)
      have hm_le_Nlt : m ≤ N * ℓ ⟨t, ht_lt⟩ := (Nat.cast_lt.mp <|
        (Nat.floor_le (by positivity)).trans_lt
          ((mul_lt_mul_of_pos_left hA_lt hN_pos).trans_eq (Nat.cast_mul _ _).symm)).le
      have hm1 : 1 ≤ m := (Nat.mul_pos hN1 (hpos _)).trans_le hNlt_le_m
      let H'_sizes : Fin r → ℕ := fun i ↦ if i.1 < t then m else N * ℓ i
      have hH'_pos : ∀ i : Fin r, 0 < H'_sizes i := fun i ↦ by
        dsimp only [H'_sizes]; split_ifs; exacts [hm1, Nat.mul_pos hN1 (hpos i)]
      have hH'_zero : H'_sizes ⟨0, by omega⟩ = m := by
        dsimp only [H'_sizes]; split_ifs with h0; · rfl
        omega
      have hH'_min : ∀ i : Fin r, H'_sizes ⟨0, by omega⟩ ≤ H'_sizes i := fun i ↦ by
        rw [hH'_zero]; dsimp only [H'_sizes]; split_ifs with hi
        · exact le_rfl
        · exact hm_le_Nlt.trans (Nat.mul_le_mul_left N
            (hmono (show (⟨t, ht_lt⟩ : Fin r) ≤ i by rw [Fin.le_def]; dsimp; omega)))
      have hsz_ge : ∀ j : Fin r,
          N * #(univ.filter fun u : Fin h ↦ intervalPart ℓ u = j) ≤ H'_sizes j := fun j ↦ by
        have hcard : #(univ.filter fun u : Fin h ↦ intervalPart ℓ u = j) = ℓ j := by
          rw [show (univ.filter fun u : Fin h ↦ intervalPart ℓ u = j) = intervalBlock ℓ j from
            by ext u; simp only [mem_filter, mem_univ, true_and]
               exact (mem_intervalBlock ℓ j u).symm, card_intervalBlock]
        rw [hcard]; dsimp only [H'_sizes]; split_ifs with hj
        · exact (Nat.mul_le_mul_left N
            (hmono (show j ≤ ⟨t - 1, by omega⟩ by rw [Fin.le_def]; dsimp; omega))).trans hNlt_le_m
        · exact le_rfl
      obtain ⟨ℳ, hℳ_til, hℳ_card⟩ :=
        exists_orderedTiling_orderedCompleteMultipartite_of_isIntervalColoring
          (isMonotoneIntervalColoring_intervalPart ℓ) N hsz_ge
      have hsum_H' : ∑ i : Fin r, H'_sizes i = t * m + N * (h - S_t) := by
        rw [← sum_filter_add_sum_filter_not univ (fun i : Fin r ↦ i.1 < t) H'_sizes]
        have h1 : ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < t), H'_sizes i = t * m := by
          rw [sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦
              (hnot (mem_filter.mp hi).2).elim),
            sum_const, card_filter_val_lt ht_lt.le, smul_eq_mul]
        have h2 : ∑ i ∈ univ.filter (fun i : Fin r ↦ ¬ i.1 < t), H'_sizes i = N * (h - S_t) := by
          rw [sum_congr rfl (fun i hi ↦ ite_eq_right_iff.mpr fun hlt ↦
              ((mem_filter.mp hi).2 hlt).elim), ← mul_sum]
          have hsp := sum_filter_add_sum_filter_not univ (fun i : Fin r ↦ i.1 < t) ℓ
          change S_t + _ = h at hsp
          rw [show ∑ i ∈ univ.filter (fun i : Fin r ↦ ¬ i.1 < t), ℓ i = h - S_t by omega]
        rw [h1, h2]
      have hsum_H'_le : (∑ i : Fin r, (H'_sizes i : ℝ)) ≤ (N : ℝ) * (h : ℝ) / x := by
        have htm_le : (t : ℝ) * (m : ℝ) ≤ (N : ℝ) * ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) :=
          (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ht_pos.le).trans_eq
            (by dsimp only [A]; field_simp [ht_pos.ne'])
        have hcast : (∑ i : Fin r, (H'_sizes i : ℝ)) =
            (t : ℝ) * (m : ℝ) + (N : ℝ) * ((h : ℝ) - (S_t : ℝ)) := by
          rw [← Nat.cast_sum, hsum_H', Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub hSt_lt_h.le]
        have hid : (N : ℝ) * ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) +
            (N : ℝ) * ((h : ℝ) - (S_t : ℝ)) = (N : ℝ) * (h : ℝ) / x := by field_simp [hx0.ne']; ring
        linarith
      have htil_H' : H.HasPropOrderedTiling (orderedCompleteMultipartite H'_sizes) x := by
        refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
        rw [Fintype.card_fin, hℳ_card, Nat.cast_mul, Nat.cast_sum]
        change x * ∑ i : Fin r, (H'_sizes i : ℝ) ≤ (N : ℝ) * (h : ℝ)
        have hx_id : x * ((N : ℝ) * (h : ℝ) / x) = (N : ℝ) * (h : ℝ) := by field_simp [hx0.ne']
        linarith [mul_le_mul_of_nonneg_left hsum_H'_le hx0.le]
      have hχ' : 2 ≤ (orderedCompleteMultipartite H'_sizes).intervalChromaticNumber := by
        rw [intervalChromaticNumber_orderedCompleteMultipartite_of_pos hH'_pos]; exact hr
      have hle := orderedPropTilingThreshold_le_of_hasPropOrderedTiling hχ hχ' hx0 hx1 htil_H'
      rw [(orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min hr hH'_pos
        hH'_min).1, hH'_zero] at hle
      have hsum_pos : (0 : ℝ) < (∑ i : Fin r, (H'_sizes i : ℝ)) := by
        rw [← Nat.cast_sum, hsum_H']; exact_mod_cast (by positivity : 0 < t * m + N * (h - S_t))
      have hinv : 1 - 1 / ((∑ i : Fin r, (H'_sizes i : ℝ)) / (m : ℝ)) =
          1 - (m : ℝ) / (∑ i : Fin r, (H'_sizes i : ℝ)) := by field_simp [hsum_pos.ne']
      rw [hinv] at hle
      have hm_gt : (N : ℝ) * A - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      have hNA_pos : 0 < (N : ℝ) * A - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        nlinarith
      have hdiv_ge := (div_le_div_of_nonneg_left hNA_pos.le hsum_pos hsum_H'_le).trans
        (div_le_div_of_nonneg_right hm_gt.le hsum_pos.le)
      have halg : ((N : ℝ) * A - 1) / ((N : ℝ) * (h : ℝ) / x) =
          ((1 - x) * (h : ℝ) + x * (S_t : ℝ)) / ((h : ℝ) * (t : ℝ)) -
            (x / (h : ℝ)) / (N : ℝ) := by
        dsimp only [A]; field_simp [hx0.ne', hN_pos.ne', hh_pos.ne', ht_pos.ne']
      linarith
    · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨n₀, hn₀⟩ := ordered_komlos_threshold H hχ hx0 hx_lt1 (half_pos hη)
      suffices hle_half : 1 - ((1 - x) * (h : ℝ) + x * (S_t : ℝ)) / ((h : ℝ) * (t : ℝ)) ≤
          orderedPropTilingThreshold H x + η / 2 by linarith
      refine le_of_forall_nat_ge_add_div (max n₀ (r + 2)) (C := 2 * x / (h : ℝ)) fun N hN_max ↦ ?_
      have hN_r2 : r + 2 ≤ N := (le_max_right n₀ (r + 2)).trans hN_max
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let m_ceil : ℕ := ⌈(N : ℝ) * A⌉₊ + 1
      let q_last : ℕ := N * (h - S_t) - t
      have hN_rem_gt : t < N * (h - S_t) := by
        have := Nat.mul_le_mul_left N (show 1 ≤ h - S_t by omega); omega
      let n : ℕ := t * m_ceil + q_last
      have hn_simp : n = t * ⌈(N : ℝ) * A⌉₊ + N * (h - S_t) := by
        dsimp only [n, m_ceil, q_last]; rw [Nat.mul_add, mul_one]; omega
      have hn_ge_n₀ : n₀ ≤ n := by
        have := (le_max_left n₀ (r + 2)).trans hN_max
        have := Nat.le_mul_of_pos_right N (show 0 < h - S_t by omega); omega
      have hn_ge_Nhx : (N : ℝ) * (h : ℝ) / x ≤ (n : ℝ) := by
        have ht_ceil : (N : ℝ) * ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) ≤
            (t : ℝ) * (⌈(N : ℝ) * A⌉₊ : ℝ) :=
          (by dsimp only [A]; field_simp [ht_pos.ne'] :
            (N : ℝ) * ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) = (t : ℝ) * ((N : ℝ) * A)).le.trans
            (mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht_pos.le)
        have hn_r : (n : ℝ) = (t : ℝ) * (⌈(N : ℝ) * A⌉₊ : ℝ) + (N : ℝ) * ((h : ℝ) - (S_t : ℝ)) := by
          rw [hn_simp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hSt_lt_h.le]
        have hid : (N : ℝ) * ((1 - x) / x * (h : ℝ) + (S_t : ℝ)) +
            (N : ℝ) * ((h : ℝ) - (S_t : ℝ)) = (N : ℝ) * (h : ℝ) / x := by field_simp [hx0.ne']; ring
        linarith
      let G := cliqueTailMultipartite t m_ceil q_last
      have hnot_til : ¬ H.HasPropOrderedTiling G x := by
        rintro ⟨ℳ, hℳ, hcov⟩; rw [Fintype.card_fin] at hcov
        have hNh_le : (N : ℝ) * (h : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := by
          have hx_id : x * ((N : ℝ) * (h : ℝ) / x) = (N : ℝ) * (h : ℝ) := by field_simp [hx0.ne']
          linarith [mul_le_mul_of_nonneg_left hn_ge_Nhx hx0.le]
        have hN_le_M : N ≤ #ℳ := by
          have hbi := hℳ.card_biUnion; rw [Fintype.card_fin] at hbi
          exact Nat.le_of_mul_le_mul_right (by exact_mod_cast
            (show (N : ℝ) * (h : ℝ) ≤ (#ℳ : ℝ) * (h : ℝ) by
              have : (#(ℳ.biUnion id) : ℝ) = (#ℳ : ℝ) * (h : ℝ) := by exact_mod_cast hbi
              linarith)) hh1
        obtain ⟨ℳ', hℳ'_sub, hℳ'_card⟩ := exists_subset_card_eq hN_le_M
        have hℳ'_til : H.IsOrderedTiling G ℳ' :=
          isOrderedTiling_iff.mpr ⟨(isOrderedTiling_iff.mp hℳ).1.subset hℳ'_sub,
            fun S hS ↦ (isOrderedTiling_iff.mp hℳ).2 S (hℳ'_sub hS)⟩
        let U : Finset (Fin n) := univ.filter fun v : Fin n ↦ v.1 < t * m_ceil
        let W : Finset (Fin n) := ℳ'.biUnion id
        have hW_card : #W = N * h := by
          have hbi := hℳ'_til.card_biUnion; rw [Fintype.card_fin, hℳ'_card] at hbi; exact hbi
        have hWU_le : #(W ∩ U) ≤ N * S_t := by
          have hbi_inter : W ∩ U = ℳ'.biUnion (fun S ↦ S ∩ U) := by
            ext v; simp only [W, mem_inter, mem_biUnion, id_eq]
            exact ⟨fun ⟨⟨S, hS, hvS⟩, hvU⟩ ↦ ⟨S, hS, hvS, hvU⟩,
              fun ⟨S, hS, hvS, hvU⟩ ↦ ⟨⟨S, hS, hvS⟩, hvU⟩⟩
          rw [hbi_inter]
          exact card_biUnion_le.trans ((sum_le_sum fun S hS ↦
            card_inter_head_cliqueTailMultipartite_le hpos ht_lt
              ((isOrderedTiling_iff.mp hℳ'_til).2 S hS)).trans_eq
            (by rw [sum_const, hℳ'_card, smul_eq_mul]))
        have hWcompl_le : #(W \ U) ≤ q_last :=
          (card_le_card fun v hv ↦ mem_compl.mpr (mem_sdiff.mp hv).2).trans_eq
            (by rw [card_compl, Fintype.card_fin, card_filter_val_lt (Nat.le_add_right _ _)]
                dsimp only [n]; omega)
        have hW_split : #W = #(W ∩ U) + #(W \ U) := (card_inter_add_card_sdiff W U).symm
        have hsum_q : N * S_t + q_last = N * h - t := by
          dsimp only [q_last]
          have : N * S_t + N * (h - S_t) = N * h := by rw [← Nat.mul_add]; congr 1; omega
          omega
        omega
      have hdeg_lt : (G.minDegree : ℝ) < (orderedPropTilingThreshold H x + η / 2) * (n : ℝ) :=
        not_le.mp fun hge ↦ hnot_til (hn₀ n hn_ge_n₀ G hge)
      have hdeg_G : G.minDegree = n - m_ceil :=
        minDegree_cliqueTailMultipartite ht1 (Nat.le_add_left 1 _)
      have hmc_le_n : m_ceil ≤ n :=
        (Nat.le_mul_of_pos_left m_ceil ht1).trans (Nat.le_add_right _ _)
      have hNhx_pos : 0 < (N : ℝ) * (h : ℝ) / x := by positivity
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := hNhx_pos.trans_le hn_ge_Nhx
      have hdiv_lt : 1 - (m_ceil : ℝ) / (n : ℝ) < orderedPropTilingThreshold H x + η / 2 := by
        have hdeg_eq : (G.minDegree : ℝ) / (n : ℝ) = 1 - (m_ceil : ℝ) / (n : ℝ) := by
          rw [hdeg_G, Nat.cast_sub hmc_le_n]; field_simp [hn_pos_r.ne']
        rwa [← hdeg_eq, div_lt_iff₀ hn_pos_r]
      have hmc_lt : (m_ceil : ℝ) < (N : ℝ) * A + 2 := by
        dsimp only [m_ceil]; push_cast
        linarith [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) * A by positivity)]
      have hdiv_le := (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNhx_pos hn_ge_Nhx).trans
        (div_le_div_of_nonneg_right hmc_lt.le hNhx_pos.le)
      have halg : ((N : ℝ) * A + 2) / ((N : ℝ) * (h : ℝ) / x) =
          ((1 - x) * (h : ℝ) + x * (S_t : ℝ)) / ((h : ℝ) * (t : ℝ)) +
            (2 * x / (h : ℝ)) / (N : ℝ) := by
        dsimp only [A]; field_simp [hx0.ne', hN_pos.ne', hh_pos.ne', ht_pos.ne']
      linarith

/-- Small-proportion tail formula for the proportional ordered tiling threshold of a monotone
complete `r`-partite ordered graph `orderedCompleteMultipartite ℓ` when
`r * ℓ_{r-1} - h ≤ (1 - x) / x * h`. -/
theorem orderedPropTilingThreshold_orderedCompleteMultipartite_tail {r : ℕ} (hr : 2 ≤ r)
    {ℓ : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ℓ i) (hmono : Monotone ℓ)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (htail : (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) - (∑ i : Fin r, ℓ i : ℝ) ≤
      (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ)) :
    orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x =
      1 - ((∑ i : Fin r, ℓ i : ℝ) - x * (ℓ ⟨r - 1, by omega⟩ : ℝ)) /
        ((∑ i : Fin r, ℓ i : ℝ) * ((r : ℝ) - 1)) := by
  let H := orderedCompleteMultipartite ℓ
  let h : ℕ := ∑ i : Fin r, ℓ i
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hχ_eq := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  have hχ : 2 ≤ H.intervalChromaticNumber := by rw [hχ_eq]; exact hr
  have hi_le : ∀ i : Fin r, ℓ i ≤ ℓ ⟨r - 1, by omega⟩ := fun i ↦
    hmono (show i ≤ ⟨r - 1, by omega⟩ by rw [Fin.le_def]; have := i.isLt; dsimp; omega)
  have hsup : univ.sup ℓ = ℓ ⟨r - 1, by omega⟩ := le_antisymm (Finset.sup_le fun i _ ↦ hi_le i)
    (Finset.le_sup (f := ℓ) (mem_univ (⟨r - 1, by omega⟩ : Fin r)))
  have hh_cast : (∑ i : Fin r, (ℓ i : ℝ)) = (h : ℝ) := by simp [h]
  rw [hh_cast] at htail ⊢
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · simp only [sub_self, zero_div, zero_mul] at htail
    have hsum_eq : h = r * ℓ ⟨r - 1, by omega⟩ := le_antisymm
      ((sum_le_sum fun i _ ↦ hi_le i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
      (by exact_mod_cast (show (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) ≤ (h : ℝ) by linarith))
    have hall_eq : ∀ i ∈ (univ : Finset (Fin r)), ℓ i = ℓ ⟨r - 1, by omega⟩ :=
      (sum_eq_sum_iff_of_le fun i _ ↦ hi_le i).mp
        (hsum_eq.trans (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
    have h0_eq : ℓ ⟨0, by omega⟩ = ℓ ⟨r - 1, by omega⟩ := hall_eq _ (mem_univ _)
    have : NeZero r := ⟨by omega⟩
    rw [orderedPropTilingThreshold_one,
      (orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min hr hpos
        (fun i ↦ hmono (Fin.zero_le i))).1, h0_eq, hh_cast]
    have hh_r : (h : ℝ) = (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) := by exact_mod_cast hsum_eq
    have hlr_pos : (0 : ℝ) < (ℓ ⟨r - 1, by omega⟩ : ℝ) := by exact_mod_cast hpos ⟨r - 1, by omega⟩
    rw [hh_r]; field_simp [hlr_pos.ne', hr1_pos.ne', (by linarith : (r : ℝ) ≠ 0)]
  · have hcut_eq : linearThresholdCutoff H = (h : ℝ) / ((r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ)) := by
      rw [linearThresholdCutoff_def, hχ_eq, maxMaxClassSize_orderedCompleteMultipartite hpos,
        maxMinClassSize_orderedCompleteMultipartite hpos, hsup]
      congr 1; ring
    have hxcut : x ≤ linearThresholdCutoff H := by
      rw [hcut_eq]
      have hlr_pos : (0 : ℝ) < (ℓ ⟨r - 1, by omega⟩ : ℝ) := by exact_mod_cast hpos ⟨r - 1, by omega⟩
      rw [le_div_iff₀ (mul_pos (by linarith : (0 : ℝ) < (r : ℝ)) hlr_pos)]
      have h1 : (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) ≤ (h : ℝ) / x := by
        have hid : (1 - x) / x * (h : ℝ) = (h : ℝ) / x - (h : ℝ) := by field_simp [hx0.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
      have hx_id : x * ((h : ℝ) / x) = (h : ℝ) := by field_simp [hx0.ne']
      linarith
    rw [orderedPropTilingThreshold_eq_linear_of_le_cutoff hχ hx0 hxcut hx_lt1, hχ_eq,
      maxMinClassSize_orderedCompleteMultipartite hpos, hsup]

/-- Algebraic coincidence between the `t = r - 1` affine piece and the tail formula for all
`x : ℝ`. -/
theorem pwlinear_coincides_at_pred {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin r → ℕ) (x : ℝ) :
    1 - ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) +
        x * ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < r - 1), (ℓ i : ℝ)) /
      ((∑ i : Fin r, ℓ i : ℝ) * ((r - 1 : ℕ) : ℝ)) =
    1 - ((∑ i : Fin r, ℓ i : ℝ) - x * (ℓ ⟨r - 1, by omega⟩ : ℝ)) /
      ((∑ i : Fin r, ℓ i : ℝ) * ((r : ℝ) - 1)) := by
  have herase : univ.filter (fun i : Fin r ↦ i.1 < r - 1) = univ.erase ⟨r - 1, by omega⟩ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
    have := i.isLt; omega
  have hsum : ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < r - 1), (ℓ i : ℝ) =
      (∑ i : Fin r, (ℓ i : ℝ)) - (ℓ ⟨r - 1, by omega⟩ : ℝ) := by
    rw [herase]
    linarith [add_sum_erase univ (fun i : Fin r ↦ (ℓ i : ℝ)) (mem_univ ⟨r - 1, by omega⟩)]
  rw [hsum, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; congr 1; ring

private lemma pwPieceVal_le_of_cutoff_le {r : ℕ} {ℓ : Fin r → ℕ} (hpos : ∀ i, 0 < ℓ i)
    (hmono : Monotone ℓ) {x : ℝ} (hx0 : 0 < x) {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂)
    (ht2 : t₂ ≤ r - 1) (hu : pwCutoff ℓ t₂ ≤ (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ)) :
    pwPieceVal ℓ t₁ x ≤ pwPieceVal ℓ t₂ x := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := ht1.trans hm
    have hstep := pwPieceVal_succ_sub hpos hm1 (by omega) x
    have hu_m := (pwCutoff_mono hmono hm1 (Nat.le_succ m) (by omega)).trans hu
    have hnum_nn : 0 ≤ (1 - x) * (∑ i : Fin r, ℓ i : ℝ) - x * pwCutoff ℓ (m + 1) := by
      have hx_id : x * ((1 - x) / x * (∑ i : Fin r, ℓ i : ℝ)) =
          (1 - x) * (∑ i : Fin r, ℓ i : ℝ) := by field_simp [hx0.ne']
      linarith [mul_le_mul_of_nonneg_left hu hx0.le]
    have hh_pos : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (hpos ⟨0, by omega⟩)
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hden : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith [ih (by omega) hu_m, div_nonneg hnum_nn hden.le]

private lemma pwPieceVal_le_of_lt_cutoff {r : ℕ} {ℓ : Fin r → ℕ} (hpos : ∀ i, 0 < ℓ i)
    (hmono : Monotone ℓ) {x : ℝ} (hx0 : 0 < x) {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂)
    (ht2 : t₂ ≤ r - 1) (hu : (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ) ≤ pwCutoff ℓ (t₁ + 1)) :
    pwPieceVal ℓ t₂ x ≤ pwPieceVal ℓ t₁ x := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := ht1.trans hm
    have hstep := pwPieceVal_succ_sub hpos hm1 (by omega) x
    have hu_m := hu.trans (pwCutoff_mono hmono (by omega) (Nat.add_le_add_right hm 1) (by omega))
    have hnum_np : (1 - x) * (∑ i : Fin r, ℓ i : ℝ) - x * pwCutoff ℓ (m + 1) ≤ 0 := by
      have hx_id : x * ((1 - x) / x * (∑ i : Fin r, ℓ i : ℝ)) =
          (1 - x) * (∑ i : Fin r, ℓ i : ℝ) := by field_simp [hx0.ne']
      linarith [mul_le_mul_of_nonneg_left hu_m hx0.le]
    have hh_pos : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (hpos ⟨0, by omega⟩)
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hden : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith [ih (by omega), div_nonpos_of_nonpos_of_nonneg hnum_np hden.le]

/-- Maximum-of-affines representation of `orderedPropTilingThreshold` for
`orderedCompleteMultipartite ℓ` on `(0, 1]`. -/
theorem orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup' {r : ℕ} (hr : 2 ≤ r)
    {ℓ : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ℓ i) (hmono : Monotone ℓ)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x =
      univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ (fun j : Fin (r - 1) ↦
        1 - ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) +
            x * ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < j.1 + 1), (ℓ i : ℝ)) /
          ((∑ i : Fin r, ℓ i : ℝ) * ((j.1 + 1 : ℕ) : ℝ))) := by
  change orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x =
    univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ (fun j : Fin (r - 1) ↦ pwPieceVal ℓ (j.1 + 1) x)
  set u : ℝ := (1 - x) / x * (∑ i : Fin r, ℓ i : ℝ)
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
  have hh_pos : (0 : ℝ) < (∑ i : Fin r, ℓ i : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (hpos ⟨0, by omega⟩)
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (sub_nonneg.mpr hx1) hx0.le) hh_pos.le
  by_cases htail : pwCutoff ℓ r ≤ u
  · have htail' : (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) - (∑ i : Fin r, ℓ i : ℝ) ≤ u := by
      rwa [pwCutoff_of_mem ℓ (by omega) le_rfl, filter_val_lt_self] at htail
    rw [orderedPropTilingThreshold_orderedCompleteMultipartite_tail hr hpos hmono hx htail',
      ← pwlinear_coincides_at_pred hr ℓ x, ← pwPieceVal]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ pwPieceVal_le_of_cutoff_le hpos hmono hx0
      (by omega) (by omega) le_rfl ((pwCutoff_mono hmono (by omega) (by omega) le_rfl).trans htail))
    rw [show pwPieceVal ℓ (r - 1) x =
        pwPieceVal ℓ ((⟨r - 2, by omega⟩ : Fin (r - 1)).1 + 1) x by congr 1; dsimp; omega]
    exact Finset.le_sup' (fun j : Fin (r - 1) ↦ pwPieceVal ℓ (j.1 + 1) x) (mem_univ _)
  · push Not at htail
    let S : Finset ℕ := (Finset.Icc 1 (r - 1)).filter (fun t ↦ pwCutoff ℓ t ≤ u)
    have h1_mem : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,
      by rw [pwCutoff_one (by omega) ℓ]; exact hu_nn⟩
    set t := S.max' ⟨1, h1_mem⟩
    rcases mem_filter.mp (S.max'_mem ⟨1, h1_mem⟩) with ⟨ht_icc, ht_low⟩
    rcases mem_Icc.mp ht_icc with ⟨ht1, htr1⟩
    have ht_high : u < pwCutoff ℓ (t + 1) := by
      by_cases htr_eq : t = r - 1
      · rwa [show t + 1 = r by omega]
      · by_contra hge; push Not at hge
        exact absurd (S.le_max' (t + 1)
          (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)) (by omega)
    rw [orderedPropTilingThreshold_orderedCompleteMultipartite_piece hr hpos hmono ht1 htr1 hx
        (by rwa [pwCutoff_of_mem ℓ ht1 (by omega)] at ht_low)
        (by rwa [pwCutoff_of_mem ℓ (by omega) (by omega)] at ht_high), ← pwPieceVal]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
    · rw [show pwPieceVal ℓ t x =
          pwPieceVal ℓ ((⟨t - 1, by omega⟩ : Fin (r - 1)).1 + 1) x by congr 1; dsimp; omega]
      exact Finset.le_sup' (fun j : Fin (r - 1) ↦ pwPieceVal ℓ (j.1 + 1) x) (mem_univ _)
    · rcases le_or_gt (j.1 + 1) t with hj_le | hj_gt
      · exact pwPieceVal_le_of_cutoff_le hpos hmono hx0 (by omega) hj_le htr1 ht_low
      · exact pwPieceVal_le_of_lt_cutoff hpos hmono hx0 ht1 hj_gt.le (by omega) ht_high.le

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (mem_singleton_self a)
  | cons a t hat hne ih =>
    have h_eq : (fun x ↦ (cons a t hat).sup' (cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (t.sup' hne (fun i ↦ f i x)) := funext fun _ ↦ sup'_cons hne _
    rw [h_eq]; exact (hf a (mem_cons_self a t)).max (ih fun i hi ↦ hf i (mem_cons.mpr (Or.inr hi)))

/-- Continuity of `x ↦ orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x` on `(0, 1]`
for every monotone positive tuple `ℓ : Fin r → ℕ` (`2 ≤ r`). -/
theorem continuousOn_orderedPropTilingThreshold_orderedCompleteMultipartite {r : ℕ} (hr : 2 ≤ r)
    {ℓ : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ℓ i) (hmono : Monotone ℓ) :
    ContinuousOn (orderedPropTilingThreshold (orderedCompleteMultipartite ℓ))
      (Set.Ioc (0 : ℝ) 1) := by
  have hcont : Continuous (fun x : ℝ ↦ univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩
      (fun j : Fin (r - 1) ↦
        1 - ((1 - x) * (∑ i : Fin r, ℓ i : ℝ) +
            x * ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < j.1 + 1), (ℓ i : ℝ)) /
          ((∑ i : Fin r, ℓ i : ℝ) * ((j.1 + 1 : ℕ) : ℝ)))) :=
    continuous_finset_sup' _ _ _ fun _ _ ↦ by fun_prop
  exact hcont.continuousOn.congr fun x hx ↦
    orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup' hr hpos hmono hx

end PiecewiseFormulas

section PieceCountRepair

/-- Number of strict inequalities `ℓ_i < ℓ_{i+1}` across `i = 0, …, r - 2`. -/
def strictJumpCount {r : ℕ} (ℓ : Fin r → ℕ) : ℕ :=
  #((univ : Finset (Fin (r - 1))).filter fun i ↦ ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩)

/-- Definitional expansion of `strictJumpCount`. -/
theorem strictJumpCount_def {r : ℕ} (ℓ : Fin r → ℕ) :
    strictJumpCount ℓ =
      #((univ : Finset (Fin (r - 1))).filter fun i ↦
        ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩) := by rfl

/-- Exact minimal number of distinct affine pieces of
`orderedPropTilingThreshold (orderedCompleteMultipartite ℓ)` on `(0, 1]`, equal to one plus the
number of strict inequalities among the first `r - 1` parts `ℓ_0 ≤ ⋯ ≤ ℓ_{r-2}`. -/
def affinePieceCount {r : ℕ} (ℓ : Fin r → ℕ) : ℕ :=
  #((univ : Finset (Fin (r - 2))).filter fun i ↦ ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩) + 1

/-- Definitional expansion of `affinePieceCount`. -/
theorem affinePieceCount_def {r : ℕ} (ℓ : Fin r → ℕ) :
    affinePieceCount ℓ =
      #((univ : Finset (Fin (r - 2))).filter fun i ↦
        ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩) + 1 := by rfl

/-- Exact relationship between `affinePieceCount` and `strictJumpCount`: they agree when
`ℓ_{r-2} < ℓ_{r-1}` and differ by `1` otherwise. -/
theorem affinePieceCount_eq_strictJumpCount_or_succ {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin r → ℕ) :
    affinePieceCount ℓ =
      if ℓ ⟨r - 2, by omega⟩ < ℓ ⟨r - 1, by omega⟩ then strictJumpCount ℓ
      else strictJumpCount ℓ + 1 := by
  rw [affinePieceCount_def, strictJumpCount_def]
  let P : Fin (r - 1) → Prop := fun i ↦ ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩
  let i_last : Fin (r - 1) := ⟨r - 2, by omega⟩
  have herase_bij : #((univ.erase i_last).filter P) =
      #((univ : Finset (Fin (r - 2))).filter fun i ↦ ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩) :=
    card_bij (fun a ha ↦ ⟨a.1, by
        have hne : a ≠ i_last := (mem_erase.mp (mem_filter.mp ha).1).1
        have := a.isLt; have : a.1 ≠ r - 2 := fun h ↦ hne (Fin.ext h); omega⟩)
      (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb ↦ ⟨⟨b.1, by omega⟩, mem_filter.mpr ⟨mem_erase.mpr
        ⟨by simp [i_last, Fin.ext_iff, b.isLt.ne], mem_univ _⟩, (mem_filter.mp hb).2⟩, rfl⟩)
  have hPlast : P i_last ↔ ℓ ⟨r - 2, by omega⟩ < ℓ ⟨r - 1, by omega⟩ := by
    dsimp only [P, i_last]; congr! 2; ext; dsimp; omega
  split_ifs with hlast
  · have hset : (univ : Finset (Fin (r - 1))).filter P =
        insert i_last ((univ.erase i_last).filter P) := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
      exact ⟨fun ha ↦ if hEq : a = i_last then Or.inl hEq else Or.inr ⟨⟨hEq, trivial⟩, ha⟩,
        fun h ↦ h.elim (fun hEq ↦ hEq ▸ hPlast.mpr hlast) And.right⟩
    change _ = #((univ : Finset (Fin (r - 1))).filter P)
    rw [hset, card_insert_of_notMem (by simp), herase_bij]
  · have hset : (univ : Finset (Fin (r - 1))).filter P = (univ.erase i_last).filter P := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun ha ↦ ⟨⟨fun hEq ↦ hlast (hPlast.mp (hEq ▸ ha)), trivial⟩, ha⟩, And.right⟩
    change _ = #((univ : Finset (Fin (r - 1))).filter P) + 1
    rw [hset, herase_bij]

/-- Genuine-carrier counterexample for `r = 3`, `ℓ = ![1, 2, 2]`: all hypotheses hold with
`strictJumpCount (![1, 2, 2]) = 1`, yet `orderedPropTilingThreshold` takes non-collinear values
`3 / 5`, `2 / 3`, and `4 / 5` at `1 / 2`, `5 / 6`, and `1`. -/
theorem counterexample_pwlinear_piece_count_122 :
    let ℓ : Fin 3 → ℕ := ![1, 2, 2]
    (∀ i : Fin 3, 0 < ℓ i) ∧ Monotone ℓ ∧ strictJumpCount ℓ = 1 ∧ affinePieceCount ℓ = 2 ∧
      orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) (1 / 2) = 3 / 5 ∧
      orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) (5 / 6) = 2 / 3 ∧
      orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) 1 = 4 / 5 ∧
      ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x = a * x + b := by
  dsimp only
  have hpos : ∀ i : Fin 3, 0 < (![1, 2, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone (![1, 2, 2] : Fin 3 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have heval : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      orderedPropTilingThreshold (orderedCompleteMultipartite (![1, 2, 2] : Fin 3 → ℕ)) x =
        max (4 / 5 * x) (1 / 2 + x / 5) := fun x hx ↦ by
    rw [orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup' (by decide) hpos hmono hx]
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by ext j; fin_cases j <;> simp
    have hsum : ∑ i : Fin 3, ((![1, 2, 2] : Fin 3 → ℕ) i : ℝ) = 5 := by
      rw [← Nat.cast_sum, show (∑ i : Fin 3, (![1, 2, 2] : Fin 3 → ℕ) i) = 5 by decide]; norm_num
    have hf0 : ∑ i ∈ univ.filter (fun i : Fin 3 ↦ i.1 < 1),
        ((![1, 2, 2] : Fin 3 → ℕ) i : ℝ) = 1 := by
      rw [show univ.filter (fun i : Fin 3 ↦ i.1 < 1) = {0} by decide]; norm_num
    have hf1 : ∑ i ∈ univ.filter (fun i : Fin 3 ↦ i.1 < 2),
        ((![1, 2, 2] : Fin 3 → ℕ) i : ℝ) = 3 := by
      rw [show univ.filter (fun i : Fin 3 ↦ i.1 < 2) = {0, 1} by decide]; norm_num
    simp only [huniv, sup'_insert (H := singleton_nonempty (1 : Fin 2)), sup'_singleton,
      Fin.val_zero, zero_add, Fin.val_one, hsum, hf0, hf1]
    congr 1 <;> ring
  have hv1 : orderedPropTilingThreshold
      (orderedCompleteMultipartite (![1, 2, 2] : Fin 3 → ℕ)) (1 / 2) = 3 / 5 := by
    rw [heval (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
  have hv2 : orderedPropTilingThreshold
      (orderedCompleteMultipartite (![1, 2, 2] : Fin 3 → ℕ)) (5 / 6) = 2 / 3 := by
    rw [heval (5 / 6) ⟨by norm_num, by norm_num⟩]; norm_num
  have hv3 : orderedPropTilingThreshold
      (orderedCompleteMultipartite (![1, 2, 2] : Fin 3 → ℕ)) 1 = 4 / 5 := by
    rw [heval 1 ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨hpos, hmono, by rw [strictJumpCount_def]; decide, by rw [affinePieceCount_def]; decide,
    hv1, hv2, hv3, fun ⟨a, b, hab⟩ ↦ ?_⟩
  linarith [hv1.symm.trans (hab (1 / 2) ⟨by norm_num, by norm_num⟩),
    hv2.symm.trans (hab (5 / 6) ⟨by norm_num, by norm_num⟩),
    hv3.symm.trans (hab 1 ⟨by norm_num, by norm_num⟩)]

/-- Genuine-carrier counterexample for `r = 2`, `ℓ = ![1, 1]`: all hypotheses hold with
`strictJumpCount (![1, 1]) = 0`, while `orderedPropTilingThreshold` equals `x / 2` on `(0, 1]`
(`affinePieceCount (![1, 1]) = 1` affine piece rather than `0`). -/
theorem counterexample_pwlinear_piece_count_11 :
    let ℓ : Fin 2 → ℕ := ![1, 1]
    (∀ i : Fin 2, 0 < ℓ i) ∧ Monotone ℓ ∧ strictJumpCount ℓ = 0 ∧ affinePieceCount ℓ = 1 ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x = x / 2 := by
  dsimp only
  have hpos : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone (![1, 1] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hpos, hmono, by rw [strictJumpCount_def]; decide, by rw [affinePieceCount_def]; decide,
    fun x hx ↦ ?_⟩
  rw [orderedPropTilingThreshold_orderedCompleteMultipartite_eq_sup' (by decide) hpos hmono hx]
  have huniv : (univ : Finset (Fin 1)) = {0} := by ext j; fin_cases j; simp
  have hsum : ∑ i : Fin 2, ((![1, 1] : Fin 2 → ℕ) i : ℝ) = 2 := by
    rw [← Nat.cast_sum, show (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) = 2 by decide]; norm_num
  have hf0 : ∑ i ∈ univ.filter (fun i : Fin 2 ↦ i.1 < 1),
      ((![1, 1] : Fin 2 → ℕ) i : ℝ) = 1 := by
    rw [show univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} by decide]; norm_num
  simp only [huniv, sup'_singleton, Fin.val_zero, zero_add, hsum, hf0]; ring

private lemma eq_of_step_const_range {F : ℕ → ℝ} {a b : ℕ} (hle : a ≤ b)
    (hstep : ∀ s : ℕ, a ≤ s → s < b → F (s + 1) = F s) : F b = F a := by
  induction hle with
  | refl => rfl
  | @step m hm ih => rw [hstep m hm (Nat.lt_succ_self m), ih fun s hs1 hs2 ↦ hstep s hs1 (by omega)]

private lemma iUnion_Ioc_of_strictMono {k : ℕ} {pts : Fin (k + 1) → ℝ} (hmono : StrictMono pts) :
    (⋃ j : Fin k, Set.Ioc (pts j.castSucc) (pts j.succ)) = Set.Ioc (pts 0) (pts (Fin.last k)) := by
  induction k with
  | zero => ext x; simp only [Set.iUnion_of_empty, Fin.last_zero, Set.Ioc_self]
  | succ m ih =>
    let pts' : Fin (m + 1) → ℝ := fun i ↦ pts i.castSucc
    have hmono' : StrictMono pts' := fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hunion : (⋃ j : Fin (m + 1), Set.Ioc (pts j.castSucc) (pts j.succ)) =
        (⋃ j : Fin m, Set.Ioc (pts' j.castSucc) (pts' j.succ)) ∪
          Set.Ioc (pts (Fin.last m).castSucc) (pts (Fin.last (m + 1))) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, pts']
      refine ⟨fun ⟨j, hj⟩ ↦ Fin.lastCases (fun hlast ↦ Or.inr hlast)
        (fun i hi ↦ Or.inl ⟨i, by simpa only [Fin.castSucc_succ] using hi⟩) j hj, ?_⟩
      rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, by simpa only [Fin.castSucc_succ] using hi⟩
      · exact ⟨Fin.last m, hlast⟩
    rw [hunion, ih hmono', show pts' 0 = pts 0 from rfl,
      show pts' (Fin.last m) = pts (Fin.last m).castSucc from rfl]
    exact Set.Ioc_union_Ioc_eq_Ioc
      (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.castSucc_le_succ _))

/-- Sharp repaired piece-count theorem: `(0, 1]` is partitioned into `affinePieceCount ℓ` nonempty
half-open intervals on which `orderedPropTilingThreshold (orderedCompleteMultipartite ℓ)` agrees
with `affinePieceCount ℓ` pairwise distinct affine functions `x ↦ a j * x + b j` with `StrictMono a`
and `StrictAnti b`. -/
theorem exists_piecewise_affine_partition_orderedCompleteMultipartite {r : ℕ} (hr : 2 ≤ r)
    {ℓ : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < ℓ i) (hmono : Monotone ℓ) :
    ∃ (pts : Fin (affinePieceCount ℓ + 1) → ℝ)
      (a b : Fin (affinePieceCount ℓ) → ℝ),
      pts 0 = 0 ∧ pts (Fin.last (affinePieceCount ℓ)) = 1 ∧ StrictMono pts ∧
      (⋃ j : Fin (affinePieceCount ℓ), Set.Ioc (pts j.castSucc) (pts j.succ)) =
        Set.Ioc (0 : ℝ) 1 ∧
      StrictMono a ∧ StrictAnti b ∧
      Function.Injective (fun j : Fin (affinePieceCount ℓ) ↦ (a j, b j)) ∧
      ∀ (j : Fin (affinePieceCount ℓ)) (x : ℝ),
        x ∈ Set.Ioc (pts j.castSucc) (pts j.succ) →
        orderedPropTilingThreshold (orderedCompleteMultipartite ℓ) x = a j * x + b j := by
  classical
  let h : ℕ := ∑ i : Fin r, ℓ i
  have hh1 : 1 ≤ h := lt_of_lt_of_le (hpos ⟨0, by omega⟩)
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hh_cast : (∑ i : Fin r, (ℓ i : ℝ)) = (h : ℝ) := by simp [h]
  set k : ℕ := affinePieceCount ℓ
  have hk_pos : 0 < k := by dsimp only [k]; rw [affinePieceCount_def]; omega
  let active : Finset (Fin (r - 1)) :=
    univ.filter fun m : Fin (r - 1) ↦ m.1 = r - 2 ∨ ℓ ⟨m.1, by omega⟩ < ℓ ⟨m.1 + 1, by omega⟩
  let m_last : Fin (r - 1) := ⟨r - 2, by omega⟩
  have hmlast_mem : m_last ∈ active := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  have hcard_active : #active = k := by
    have herase : #(active.erase m_last) =
        #((univ : Finset (Fin (r - 2))).filter fun i ↦ ℓ ⟨i.1, by omega⟩ < ℓ ⟨i.1 + 1, by omega⟩) :=
      card_bij (fun m hm ↦ ⟨m.1, by
          have hne : m ≠ m_last := (mem_erase.mp hm).1
          have := m.isLt; have : m.1 ≠ r - 2 := fun hEq ↦ hne (Fin.ext hEq); omega⟩)
        (fun m hm ↦ mem_filter.mpr ⟨mem_univ _,
          ((mem_filter.mp (mem_erase.mp hm).2).2).resolve_left fun hEq ↦
            (mem_erase.mp hm).1 (Fin.ext hEq)⟩)
        (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun i hi ↦ ⟨⟨i.1, by omega⟩, mem_erase.mpr ⟨by simp [m_last, Fin.ext_iff, i.isLt.ne],
          mem_filter.mpr ⟨mem_univ _, Or.inr (mem_filter.mp hi).2⟩⟩, rfl⟩)
    rw [← card_erase_add_one hmlast_mem, herase]; dsimp only [k]; rw [affinePieceCount_def]
  let emb := active.orderEmbOfFin hcard_active
  let idx : Fin k → Fin (r - 1) := fun j ↦ emb j.rev
  let tOf : Fin k → ℕ := fun j ↦ (idx j).1 + 1
  have hidx_anti : StrictAnti idx := fun j₁ j₂ hlt ↦ emb.strictMono (Fin.rev_lt_rev.mpr hlt)
  have htOf_anti : StrictAnti tOf := fun j₁ j₂ hlt ↦ Nat.add_lt_add_right (hidx_anti hlt) 1
  have htOf_bounds : ∀ j : Fin k, 1 ≤ tOf j ∧ tOf j ≤ r - 1 := fun j ↦
    ⟨by dsimp [tOf]; omega, by dsimp [tOf]; have := (idx j).isLt; omega⟩
  have hidx_zero : idx ⟨0, hk_pos⟩ = m_last := by
    have hmem_rng : m_last ∈ Set.range emb := by rwa [range_orderEmbOfFin]
    rcases hmem_rng with ⟨q, hq⟩
    have hq_eq : q = (⟨0, hk_pos⟩ : Fin k).rev := le_antisymm
      (by rw [Fin.le_def, Fin.val_rev]; dsimp; have := q.isLt; omega)
      (emb.le_iff_le.mp (hq ▸ show emb (⟨0, hk_pos⟩ : Fin k).rev ≤ m_last by
        rw [Fin.le_def]; have := (emb (⟨0, hk_pos⟩ : Fin k).rev).isLt; dsimp [m_last]; omega))
    exact (congrArg emb hq_eq.symm).trans hq
  have htOf_zero : tOf ⟨0, hk_pos⟩ = r - 1 := by dsimp [tOf]; rw [hidx_zero]; dsimp [m_last]; omega
  have hnot_active_step : ∀ s : ℕ, (hs : s < r - 1) → (⟨s, hs⟩ : Fin (r - 1)) ∉ active →
      pwCutoff ℓ (s + 2) = pwCutoff ℓ (s + 1) := fun s hs hnot ↦ by
    have hnlt : ¬ (ℓ ⟨s, by omega⟩ < ℓ ⟨s + 1, by omega⟩) := fun hlt ↦
      hnot (mem_filter.mpr ⟨mem_univ _, Or.inr hlt⟩)
    have hEq : ℓ ⟨s, by omega⟩ = ℓ ⟨s + 1, by omega⟩ := le_antisymm
      (hmono (show (⟨s, by omega⟩ : Fin r) ≤ ⟨s + 1, by omega⟩ by rw [Fin.le_def]; dsimp; omega))
      (not_lt.mp hnlt)
    have hdiff := pwCutoff_succ_sub ℓ (t := s + 1) (by omega) (by omega)
    have hcast : (ℓ ⟨s + 1, by omega⟩ : ℝ) - (ℓ ⟨s + 1 - 1, by omega⟩ : ℝ) = 0 := by
      rw [show (⟨s + 1 - 1, by omega⟩ : Fin r) = ⟨s, by omega⟩ from rfl, hEq, sub_self]
    rw [hcast, mul_zero] at hdiff; linarith
  have hcut_gap : ∀ j : Fin k, (hj : 0 < j.1) →
      pwCutoff ℓ (tOf ⟨j.1 - 1, by omega⟩) = pwCutoff ℓ (tOf j + 1) := fun j hj ↦ by
    have hlt_idx : (idx j).1 < (idx ⟨j.1 - 1, by omega⟩).1 :=
      hidx_anti (show (⟨j.1 - 1, by omega⟩ : Fin k) < j by rw [Fin.lt_def]; dsimp; omega)
    refine eq_of_step_const_range (F := pwCutoff ℓ) (by dsimp [tOf]; omega) fun s hs1 hs2 ↦ ?_
    dsimp only [tOf] at hs1 hs2
    have hs_lt : s - 1 < r - 1 := by have := (idx ⟨j.1 - 1, by omega⟩).isLt; omega
    have hnot : (⟨s - 1, hs_lt⟩ : Fin (r - 1)) ∉ active := fun hmem ↦ by
      have hrng : (⟨s - 1, hs_lt⟩ : Fin (r - 1)) ∈ Set.range emb := by rwa [range_orderEmbOfFin]
      rcases hrng with ⟨q, hq⟩
      let p : Fin k := q.rev
      have hp_eq : idx p = ⟨s - 1, hs_lt⟩ := by dsimp [idx, p]; rw [Fin.rev_rev, hq]
      have hp_lt_j : p < j := by
        by_contra hge; push Not at hge
        have hle : (idx p).1 ≤ (idx j).1 := hidx_anti.antitone hge
        rw [hp_eq] at hle; dsimp at hle; omega
      have hj1_lt_p : (⟨j.1 - 1, by omega⟩ : Fin k) < p := by
        by_contra hge; push Not at hge
        have hle : (idx ⟨j.1 - 1, by omega⟩).1 ≤ (idx p).1 := hidx_anti.antitone hge
        rw [hp_eq] at hle; dsimp at hle; omega
      rw [Fin.lt_def] at hp_lt_j hj1_lt_p; dsimp at hj1_lt_p; omega
    simpa [show s - 1 + 2 = s + 1 by omega, show s - 1 + 1 = s by omega] using
      hnot_active_step (s - 1) hs_lt hnot
  have hcut_last : pwCutoff ℓ (tOf ⟨k - 1, by omega⟩) = 0 := by
    rw [← pwCutoff_one (by omega) ℓ]
    refine eq_of_step_const_range (F := pwCutoff ℓ) (htOf_bounds _).1 fun s _ hs2 ↦ ?_
    dsimp only [tOf] at hs2
    have hs_lt : s - 1 < r - 1 := by have := (idx ⟨k - 1, by omega⟩).isLt; omega
    have hnot : (⟨s - 1, hs_lt⟩ : Fin (r - 1)) ∉ active := fun hmem ↦ by
      have hrng : (⟨s - 1, hs_lt⟩ : Fin (r - 1)) ∈ Set.range emb := by rwa [range_orderEmbOfFin]
      rcases hrng with ⟨q, hq⟩
      let p : Fin k := q.rev
      have hp_eq : idx p = ⟨s - 1, hs_lt⟩ := by dsimp [idx, p]; rw [Fin.rev_rev, hq]
      have hk_lt_p : (⟨k - 1, by omega⟩ : Fin k) < p := by
        by_contra hge; push Not at hge
        have hle : (idx ⟨k - 1, by omega⟩).1 ≤ (idx p).1 := hidx_anti.antitone hge
        rw [hp_eq] at hle; dsimp at hle; omega
      rw [Fin.lt_def] at hk_lt_p; dsimp at hk_lt_p; have := p.isLt; omega
    simpa [show s - 1 + 2 = s + 1 by omega, show s - 1 + 1 = s by omega] using
      hnot_active_step (s - 1) hs_lt hnot
  let xBreak : ℕ → ℝ := fun t ↦ (h : ℝ) / ((h : ℝ) + pwCutoff ℓ t)
  let pts : Fin (k + 1) → ℝ := Fin.cases 0 (fun j : Fin k ↦ xBreak (tOf j))
  have hpts_zero : pts 0 = 0 := Fin.cases_zero
  have hpts_succ : ∀ j : Fin k, pts j.succ = xBreak (tOf j) := fun j ↦ Fin.cases_succ j
  have hpts_last : pts (Fin.last k) = 1 := by
    rw [show Fin.last k = (⟨k - 1, by omega⟩ : Fin k).succ from Fin.ext (by simp; omega),
      hpts_succ]; dsimp [xBreak]; rw [hcut_last, add_zero, div_self hh_pos.ne']
  have hpts_mono : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hj_eq : j = ⟨0, hk_pos⟩ := Fin.ext hj0
      rw [hj_eq, show (⟨0, hk_pos⟩ : Fin k).castSucc = 0 from rfl, hpts_zero, hpts_succ]
      have hnn := pwCutoff_nonneg (by omega) hmono (htOf_bounds ⟨0, hk_pos⟩).1
        ((htOf_bounds ⟨0, hk_pos⟩).2.trans (by omega))
      dsimp [xBreak]; exact div_pos hh_pos (by linarith)
    · rw [show j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin k).succ from Fin.ext (by simp; omega),
        hpts_succ, hpts_succ]; dsimp only [xBreak]; rw [hcut_gap j hj_pos]
      have hmem_j : idx j ∈ active := orderEmbOfFin_mem active hcard_active j.rev
      have hne_last : (idx j).1 ≠ r - 2 := fun hEq ↦
        (hidx_anti (show (⟨0, hk_pos⟩ : Fin k) < j by rw [Fin.lt_def]; exact hj_pos)).ne
          ((Fin.ext hEq : idx j = m_last).trans hidx_zero.symm)
      have hstrict : ℓ ⟨(idx j).1, by omega⟩ < ℓ ⟨(idx j).1 + 1, by omega⟩ :=
        ((mem_filter.mp hmem_j).2).resolve_left hne_last
      have hcut_lt : pwCutoff ℓ (tOf j) < pwCutoff ℓ (tOf j + 1) := by
        have ht_lt_r : tOf j < r := (htOf_bounds j).2.trans_lt (by omega)
        have hdiff := pwCutoff_succ_sub ℓ (htOf_bounds j).1 ht_lt_r
        have ht_pos : (0 : ℝ) < (tOf j : ℝ) := by exact_mod_cast (htOf_bounds j).1
        have hl_lt : (ℓ ⟨tOf j - 1, by omega⟩ : ℝ) < (ℓ ⟨tOf j, ht_lt_r⟩ : ℝ) := by
          have h1 : (⟨tOf j - 1, by omega⟩ : Fin r) = ⟨(idx j).1, by omega⟩ := rfl
          have h2 : (⟨tOf j, ht_lt_r⟩ : Fin r) = ⟨(idx j).1 + 1, by omega⟩ := rfl
          rw [h1, h2]; exact_mod_cast hstrict
        linarith [mul_pos ht_pos (sub_pos.mpr hl_lt)]
      have hden1 : 0 < (h : ℝ) + pwCutoff ℓ (tOf j) := by
        linarith [pwCutoff_nonneg (by omega) hmono (htOf_bounds j).1
          ((htOf_bounds j).2.trans (by omega))]
      exact div_lt_div_of_pos_left hh_pos hden1 (by linarith)
  let a : Fin k → ℝ := fun j ↦
    ((h : ℝ) - ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < tOf j), (ℓ i : ℝ)) /
      ((h : ℝ) * (tOf j : ℝ))
  let b : Fin k → ℝ := fun j ↦ 1 - 1 / (tOf j : ℝ)
  have ha_mono : StrictMono a := fun j₁ j₂ hlt ↦ by
    have ht_gt : tOf j₂ < tOf j₁ := htOf_anti hlt
    have hS_lt : ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < tOf j₂), (ℓ i : ℝ) <
        ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < tOf j₁), (ℓ i : ℝ) :=
      sum_lt_sum_of_subset
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ i, ((mem_filter.mp hi).2).trans ht_gt⟩)
        (mem_filter.mpr ⟨mem_univ (⟨tOf j₂, (htOf_bounds j₂).2.trans_lt (by omega)⟩ : Fin r),
          ht_gt⟩) (by simp) (by exact_mod_cast hpos _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hrem1_pos : 0 < (h : ℝ) - ∑ i ∈ univ.filter (fun i : Fin r ↦ i.1 < tOf j₁), (ℓ i : ℝ) := by
      have hsp := sum_filter_add_sum_filter_not univ (fun i : Fin r ↦ i.1 < tOf j₁)
        (fun i ↦ (ℓ i : ℝ))
      have hrem_pos : 0 < ∑ i ∈ univ.filter (fun i : Fin r ↦ ¬ i.1 < tOf j₁), (ℓ i : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast hpos ⟨tOf j₁, (htOf_bounds j₁).2.trans_lt (by omega)⟩)
          (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_filter.mpr ⟨mem_univ _, by simp⟩))
      rw [hh_cast] at hsp; linarith
    have ht2_pos : (0 : ℝ) < (tOf j₂ : ℝ) := by exact_mod_cast (htOf_bounds j₂).1
    dsimp only [a]
    exact (div_lt_div_of_pos_left hrem1_pos (mul_pos hh_pos ht2_pos)
      (mul_lt_mul_of_pos_left (by exact_mod_cast ht_gt) hh_pos)).trans
      (div_lt_div_of_pos_right (by linarith) (mul_pos hh_pos ht2_pos))
  have hb_anti : StrictAnti b := fun j₁ j₂ hlt ↦ by
    have ht2_pos : (0 : ℝ) < (tOf j₂ : ℝ) := by exact_mod_cast (htOf_bounds j₂).1
    dsimp only [b]; linarith [one_div_lt_one_div_of_lt ht2_pos (Nat.cast_lt.mpr (htOf_anti hlt))]
  refine ⟨pts, a, b, hpts_zero, hpts_last, hpts_mono,
    (iUnion_Ioc_of_strictMono hpts_mono).trans (by rw [hpts_zero, hpts_last]),
    ha_mono, hb_anti, fun _ _ hEq ↦ ha_mono.injective (congrArg Prod.fst hEq), fun j x hx_mem ↦ ?_⟩
  have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨(hpts_zero ▸ hpts_mono.monotone
      (Fin.zero_le j.castSucc)).trans_lt hx_mem.1,
    hx_mem.2.trans (hpts_last ▸ hpts_mono.monotone (Fin.le_last j.succ))⟩
  have hx0 : 0 < x := hx_ioc.1
  have hpiece_eq_ab : pwPieceVal ℓ (tOf j) x = a j * x + b j := by
    have ht_pos : (0 : ℝ) < (tOf j : ℝ) := by exact_mod_cast (htOf_bounds j).1
    dsimp only [pwPieceVal, a, b]; rw [hh_cast]; field_simp [hh_pos.ne', ht_pos.ne']; ring
  rw [← hpiece_eq_ab]
  have hx_le_cut : ∀ (t : ℕ), 1 ≤ t → t ≤ r → x ≤ xBreak t →
      pwCutoff ℓ t ≤ (1 - x) / x * (h : ℝ) := fun t ht1 htr hle ↦ by
    have hden : 0 < (h : ℝ) + pwCutoff ℓ t := by linarith [pwCutoff_nonneg (by omega) hmono ht1 htr]
    have h1 := (le_div_iff₀ hden).mp hle
    exact ((le_div_iff₀ hx0).mpr (by linarith : pwCutoff ℓ t * x ≤ (1 - x) * (h : ℝ))).trans_eq
      (by ring)
  have hcut_lt_x : ∀ (t : ℕ), 1 ≤ t → t ≤ r → xBreak t < x →
      (1 - x) / x * (h : ℝ) < pwCutoff ℓ t := fun t ht1 htr hlt ↦ by
    have hden : 0 < (h : ℝ) + pwCutoff ℓ t := by linarith [pwCutoff_nonneg (by omega) hmono ht1 htr]
    have h1 := (div_lt_iff₀ hden).mp hlt
    have h2 : (1 - x) * (h : ℝ) / x < pwCutoff ℓ t := (div_lt_iff₀ hx0).mpr (by linarith)
    linarith [show (1 - x) / x * (h : ℝ) = (1 - x) * (h : ℝ) / x by ring]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · have hj_eq : j = ⟨0, hk_pos⟩ := Fin.ext hj0
    have hxr : x ≤ xBreak (r - 1) := by have h1 := hx_mem.2; rwa [hj_eq, hpts_succ, htOf_zero] at h1
    rw [hj_eq, htOf_zero]
    have hu_low := hx_le_cut (r - 1) (by omega) (by omega) hxr
    by_cases hu_tail : pwCutoff ℓ r ≤ (1 - x) / x * (h : ℝ)
    · have hu_tail' : (r : ℝ) * (ℓ ⟨r - 1, by omega⟩ : ℝ) - (∑ i : Fin r, (ℓ i : ℝ)) ≤
          (1 - x) / x * (∑ i : Fin r, (ℓ i : ℝ)) := by
        rw [hh_cast]; rwa [pwCutoff_of_mem ℓ (by omega) le_rfl, filter_val_lt_self, hh_cast]
          at hu_tail
      rw [orderedPropTilingThreshold_orderedCompleteMultipartite_tail hr hpos hmono hx_ioc hu_tail',
        ← pwlinear_coincides_at_pred hr ℓ x, pwPieceVal]
    · push Not at hu_tail
      exact orderedPropTilingThreshold_orderedCompleteMultipartite_piece hr hpos hmono
        (by omega) le_rfl hx_ioc
        (by rw [hh_cast]; rwa [pwCutoff_of_mem ℓ (by omega) (by omega)] at hu_low)
        (by rw [hh_cast, show r - 1 + 1 = r by omega]
            rwa [pwCutoff_of_mem ℓ (by omega) le_rfl] at hu_tail)
  · have hcs : j.castSucc = (⟨j.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
    have hx_left : xBreak (tOf j + 1) < x := by
      have h1 := hx_mem.1; rw [hcs, hpts_succ] at h1
      dsimp only [xBreak] at h1 ⊢; rwa [hcut_gap j hj_pos] at h1
    have hu_low := hx_le_cut (tOf j) (htOf_bounds j).1 ((htOf_bounds j).2.trans (by omega))
      (by have := hx_mem.2; rwa [hpts_succ] at this)
    have hu_high := hcut_lt_x (tOf j + 1) (by omega) (by have := (htOf_bounds j).2; omega) hx_left
    exact orderedPropTilingThreshold_orderedCompleteMultipartite_piece hr hpos hmono
      (htOf_bounds j).1 (htOf_bounds j).2 hx_ioc
      (by rw [hh_cast]; rwa [pwCutoff_of_mem ℓ (htOf_bounds j).1
          ((htOf_bounds j).2.trans (by omega))] at hu_low)
      (by rw [hh_cast]; rwa [pwCutoff_of_mem ℓ (by omega)
          (by have := (htOf_bounds j).2; omega)] at hu_high)

end PieceCountRepair

section EndpointLimits

/-- Right-hand limit of `orderedPropTilingThreshold H x` as `x → 0⁺`:
`lim_{x → 0⁺} f(x, H) = 1 - 1 / (χ_<(H) - 1)` when `2 ≤ H.intervalChromaticNumber`. -/
theorem tendsto_orderedPropTilingThreshold_zero {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    Tendsto (orderedPropTilingThreshold H) (𝓝[>] (0 : ℝ))
      (𝓝 (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1))) := by
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hr1_pos : (0 : ℝ) < (H.intervalChromaticNumber : ℝ) - 1 := by linarith
  have hδ_pos : 0 < min (linearThresholdCutoff H) (1 / 2) :=
    lt_min (linearThresholdCutoff_pos hχ) (by norm_num)
  let g : ℝ → ℝ := fun x ↦ 1 - ((h : ℝ) - x * (maxMinClassSize H : ℝ)) /
    ((h : ℝ) * ((H.intervalChromaticNumber : ℝ) - 1))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg0 : g 0 = 1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) := by
    dsimp only [g]; rw [zero_mul, sub_zero]; field_simp [hh_pos.ne', hr1_pos.ne']
  refine (hg0 ▸ hg_cont.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x hx
  exact (orderedPropTilingThreshold_eq_linear_of_le_cutoff hχ hx.1
    (hx.2.le.trans (min_le_left _ _))
    (hx.2.trans_le ((min_le_right _ _).trans (by norm_num)))).symm

/-- Right-hand limit of `orderedPropCriticalChromaticNumber` as `x → 0⁺`:
`lim_{x → 0⁺} χ_cr^*(x, H) = χ_<(H) - 1` when `2 ≤ H.intervalChromaticNumber`. -/
theorem tendsto_orderedPropCriticalChromaticNumber_zero {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    Tendsto (orderedPropCriticalChromaticNumber H) (𝓝[>] (0 : ℝ))
      (𝓝 ((H.intervalChromaticNumber : ℝ) - 1)) := by
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hr1_pos : (0 : ℝ) < (H.intervalChromaticNumber : ℝ) - 1 := by linarith
  have h1_sub : Tendsto (fun x ↦ (1 : ℝ) - orderedPropTilingThreshold H x) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / ((H.intervalChromaticNumber : ℝ) - 1))) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_orderedPropTilingThreshold_zero hχ)
    rwa [sub_sub_cancel] at h0
  have hinv := h1_sub.inv₀ (one_div_ne_zero hr1_pos.ne')
  rw [one_div, inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  have hcx_ge1 : 1 ≤ orderedPropCriticalChromaticNumber H x := by
    linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx.1 hx.2.le]
  rw [orderedPropTilingThreshold_def]
  field_simp [(by linarith : orderedPropCriticalChromaticNumber H x ≠ 0)]; ring

/-- Left-hand limit of `orderedPropCriticalChromaticNumber` as `x → 1⁻`:
`lim_{x → 1⁻} χ_cr^*(x, H) = χ_cr^*(H)` when `2 ≤ H.intervalChromaticNumber`. -/
theorem tendsto_orderedPropCriticalChromaticNumber_one_left {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    Tendsto (orderedPropCriticalChromaticNumber H) (𝓝[<] (1 : ℝ))
      (𝓝 H.orderedCriticalChromaticNumber) := by
  let g := orderedPropCriticalChromaticNumber H
  let cstar := H.orderedCriticalChromaticNumber
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hcstar_ge1 : 1 ≤ cstar := by
    linarith [intervalChromaticNumber_sub_one_le_orderedCriticalChromaticNumber hχ]
  have hcstar_pos : 0 < cstar := by linarith
  let S : Set ℝ := g '' Set.Ioo (0 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hS_ub : ∀ y ∈ S, y ≤ cstar := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only [cstar, g]
    rw [orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one]
    exact orderedPropCriticalChromaticNumber_mono hχ hx.1 hx.2.le le_rfl
  have hS_bdd : BddAbove S := ⟨cstar, hS_ub⟩
  set ℓ : ℝ := sSup S
  have h1_le_ℓ : 1 ≤ ℓ := (by
    linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)] : 1 ≤ g (1 / 2)).trans
    (le_csSup hS_bdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hℓ_pos : 0 < ℓ := by linarith
  have hc_le : almostPerfectOrderedTilingConst H ≤ 1 - 1 / ℓ := by
    refine almostPerfectOrderedTilingConst_le_of_forall_add_pos
      (by rw [sub_nonneg, div_le_one hℓ_pos]; exact h1_le_ℓ) fun {ε η} hε hη ↦ ?_
    set η' : ℝ := min η (1 / 2)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    have hx_mem : 1 - η' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [min_le_right η (1 / 2)], by linarith⟩
    have hg_le_ℓ : g (1 - η') ≤ ℓ := le_csSup hS_bdd ⟨1 - η', hx_mem, rfl⟩
    have hg_ge1 : 1 ≤ g (1 - η') := by
      linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ
        hx_mem.1 hx_mem.2.le]
    have hf_le : orderedPropTilingThreshold H (1 - η') ≤ 1 - 1 / ℓ := by
      rw [orderedPropTilingThreshold_def]
      linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < g (1 - η')) hg_le_ℓ]
    obtain ⟨n₀, hn₀⟩ := ordered_komlos_threshold H hχ hx_mem.1 hx_mem.2 hε
    exact ⟨n₀, fun n hn G _ hdeg ↦ (hn₀ n hn G
      ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hdeg)).mono_prop
      (by linarith [min_le_left η (1 / 2)])⟩
  have hℓ_eq : ℓ = cstar := le_antisymm (csSup_le hS_ne hS_ub) <| by
    rw [almostPerfectOrderedTilingConst_eq_of_two_le H hχ] at hc_le
    exact (one_div_le_one_div hℓ_pos hcstar_pos).mp (by linarith)
  change Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 cstar)
  rw [← hℓ_eq, Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : ℓ - δ < ℓ)
  filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
  have hgx_ge : g x₀ ≤ g x := orderedPropCriticalChromaticNumber_mono hχ hx₀.1 hx.1.le hx.2.le
  have hgx_le : g x ≤ ℓ := le_csSup hS_bdd ⟨x, ⟨hx₀.1.trans hx.1, hx.2⟩, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Limit of `orderedPropCriticalChromaticNumber` on `(0, 1]` at `1` (`𝓝[≤] 1`). -/
theorem tendsto_orderedPropCriticalChromaticNumber_one_Iic {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    Tendsto (orderedPropCriticalChromaticNumber H) (𝓝[≤] (1 : ℝ))
      (𝓝 H.orderedCriticalChromaticNumber) := by
  rw [Set.Iio_union_right.symm, nhdsWithin_union, nhdsWithin_singleton]
  exact (tendsto_orderedPropCriticalChromaticNumber_one_left hχ).sup
    (by rw [orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one]
        exact tendsto_pure_nhds _ _)

end EndpointLimits

section OrderedShokoufandehZhaoCorollaries

/-- Conditional recovery of `almostPerfectOrderedTilingConst H ≤ 1 - 1 / χ_cr^*(H)` directly from
`SimpleGraph.OrderedShokoufandehZhaoConjecture`. -/
theorem almostPerfectOrderedTilingConst_le_of_orderedShokoufandehZhao
    (hconj : SimpleGraph.OrderedShokoufandehZhaoConjecture) {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    almostPerfectOrderedTilingConst H ≤ 1 - 1 / H.orderedCriticalChromaticNumber := by
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  have hc_ge1 : 1 ≤ H.orderedCriticalChromaticNumber := by
    linarith [intervalChromaticNumber_sub_one_le_orderedCriticalChromaticNumber hχ]
  exact almostPerfectOrderedTilingConst_le_of_forall
    (by rw [sub_nonneg, div_le_one (by linarith)]; exact hc_ge1)
    fun _ hη ↦ hconj.blt_almost_perfect H hχ hη

/-- Assuming `SimpleGraph.OrderedShokoufandehZhaoConjecture` and `2 ≤ H.intervalChromaticNumber`,
there exists `C : ℕ` depending only on `H` such that every `n`-vertex ordered graph `G` with
`almostPerfectOrderedTilingConst H * n ≤ G.minDegree` admits an ordered `H`-tiling leaving at most
`C` vertices uncovered. -/
theorem exists_constant_uncovered_of_orderedShokoufandehZhao
    (hconj : SimpleGraph.OrderedShokoufandehZhaoConjecture) {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      almostPerfectOrderedTilingConst H * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ ℳ : Finset (Finset (Fin n)),
        H.IsOrderedTiling G ℳ ∧ #(univ \ ℳ.biUnion id) ≤ C ∧
        (n : ℝ) - (C : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := by
  rw [orderedShokoufandehZhaoConjecture_def] at hconj
  obtain ⟨C, hC⟩ := hconj H hχ
  refine ⟨C, fun n G _ hdeg ↦ ?_⟩
  rw [almostPerfectOrderedTilingConst_eq_of_two_le H hχ] at hdeg
  obtain ⟨ℳ, hℳ_til, hℳ_cov⟩ := hC n G hdeg
  have hbi_le : #(ℳ.biUnion id) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have huncov : #(univ \ ℳ.biUnion id) ≤ C := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast (show ((n - #(ℳ.biUnion id) : ℕ) : ℝ) ≤ (C : ℝ) by
      rw [Nat.cast_sub hbi_le]; linarith)
  exact ⟨ℳ, hℳ_til, huncov, hℳ_cov⟩

end OrderedShokoufandehZhaoCorollaries

end Papers.arxiv_2112_02909
