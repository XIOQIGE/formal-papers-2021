module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.CyclesCommon
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Papers.arxiv_2107_09025.CyclesIntegralEngine
import Papers.arxiv_2107_09025.CyclesIntegralSound
import Papers.arxiv_2107_09025.CyclesIntegralCheck1
import Papers.arxiv_2107_09025.CyclesIntegralCheck2
import Papers.arxiv_2107_09025.CyclesIntegralCheck3
import Papers.arxiv_2107_09025.CyclesIntegralCheck4
import Papers.arxiv_2107_09025.CyclesIntegralCheck5
import Papers.arxiv_2107_09025.CyclesIntegralCheck6
import Papers.arxiv_2107_09025.CyclesIntegralCheck7
import Papers.arxiv_2107_09025.CyclesIntegralCheck8
import Papers.arxiv_2107_09025.CyclesIntegralCheck9
import Papers.arxiv_2107_09025.CyclesIntegralCheck10
import Papers.arxiv_2107_09025.CyclesIntegralCheck11
import Papers.arxiv_2107_09025.CyclesIntegralCheck12
import Papers.arxiv_2107_09025.CyclesIntegralCheck13
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral Spum of Cycles (Section 5, Table 2, and $\mathrm{ispum}(C_{12}) = 25$)

Formalization of Section 5 (`\label{section: ispum cycle}`, Theorem 5.1, Table 2, and
$\mathrm{ispum}(C_4) = 7$) and $\mathrm{ispum}(C_{12}) = 25$ (used in Section 7, Example 7.3) for
Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `three_le_integralSumNumber_cycleGraph_four`, `integralSumNumber_cycleGraph_four`,
  `ispum_cycleGraph_four`: $\zeta(C_4) = 3$ and $\mathrm{ispum}(C_4) = 7$
- `table2_n4_not_cycle4`: counterexample proving the literal Table 2 entry
  $\{-10,-9,-8,-6,5,-4,-3\}$ does not induce $C_4 + 3K_1$
- `integralSumNumber_cycleGraph_eq_zero`, `ispum_cycleGraph_five`, `ispum_cycleGraph_le`
  (`\label{theorem: ispum C_n}`, Theorem 5.1), `ispum_cycleGraph_twelve`
  ($\mathrm{ispum}(C_{12}) = 25$)

## Formalization Notes

- In Table 2 (`main.tex:501` in `arXiv:2107.09025`), the $n = 4$ integral sum labeling is
  printed as $\{-10, -9, -8, -6, 5, -4, -3\}$ (with $+5$ instead of $-5$), where $-9$ has degree
  $1$ (`-9 + 5 = -4`) rather than $0$ (`table2_n4_not_cycle4`). Replacing $5$ by $-5$ gives
  `{-10, -9, -8, -6, -5, -4, -3}` matching the $C_4 + 3K_1$ range $7$ (`ispum_cycleGraph_four`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Integral Sum Number $\zeta(C_4) = 3$, $\mathrm{ispum}(C_4) = 7$, and Table 2 Erratum -/

private lemma fin4_adj_succ (r : Fin 4) : (SimpleGraph.cycleGraph 4).Adj r (r + 1) := by
  fin_cases r <;> decide

private lemma fin4_idx_cases (r₀ idx : Fin 4) (h0 : idx ≠ r₀) (h1 : idx ≠ r₀ + 1) :
    idx = r₀ + 2 ∨ idx = r₀ + 3 := by
  fin_cases r₀ <;> fin_cases idx <;> simp_all

private lemma fin4_reparam_props (r₀ : Fin 4) (b : Bool) :
    let g : Fin 4 → Fin 4 := if b then fun i ↦ r₀ + i else fun i ↦ r₀ + 1 - i
    Function.Injective g ∧
      (∀ i : Fin 4, (SimpleGraph.cycleGraph 4).Adj (g i) (g (i + 1))) ∧
      (b = false → g 2 = r₀ + 3) := by
  fin_cases r₀ <;> cases b <;> decide

private lemma fin4_sum_S_contr (a : Fin 4 → ℤ) (L S : Finset ℤ)
    (ha_nz : ∀ i, a i ≠ 0) (ha_S : ∀ i, a i ∈ S) (ha_L : ∀ i, a i ∈ L)
    (h01 : a 0 ≠ a 1) (h02 : a 0 ≠ a 2) (h13 : a 1 ≠ a 3)
    (hz0 : (0 : ℤ) ∉ L) (hs0 : a 0 + a 1 = a 2)
    (hs1L : a 1 + a 2 ∈ L) (hs2L : a 2 + a 3 ∈ L) (hs3L : a 3 + a 0 ∈ L)
    (hS : ∀ z ∈ S, z = a 0 ∨ z = a 1 ∨ z = a 2 ∨ z = a 3)
    (hisol : ∀ z ∈ L \ S, ∀ x ∈ L, z ≠ x → z + x ∉ L)
    (hpair : ∀ z₁ ∈ L \ S, ∀ z₂ ∈ L \ S, z₁ ≠ z₂ → ∀ w ∈ L \ S, w = z₁ ∨ w = z₂) : False := by
  let s1 := a 1 + a 2; let s2 := a 2 + a 3; let s3 := a 3 + a 0
  have hz0a := ha_nz 0; have hz1a := ha_nz 1; have hz2a := ha_nz 2; have hz3a := ha_nz 3
  have hs1_LS : s1 ∈ L \ S := by
    refine mem_sdiff.mpr ⟨hs1L, fun hs ↦ ?_⟩
    rcases hS s1 hs with h | h | h | h
    · exact hz1a (by dsimp [s1] at h; linarith)
    · exact hz2a (by dsimp [s1] at h; linarith)
    · exact hz1a (by dsimp [s1] at h; linarith)
    · have hs3_LS : s3 ∈ L \ S := by
        refine mem_sdiff.mpr ⟨hs3L, fun hs3S ↦ ?_⟩
        rcases hS s3 hs3S with h3 | h3 | h3 | h3
        · exact hz3a (by dsimp [s1, s3] at h h3; linarith)
        · have hs2_LS : s2 ∈ L \ S := by
            refine mem_sdiff.mpr ⟨hs2L, fun hs2S ↦ ?_⟩
            rcases hS s2 hs2S with h2 | h2 | h2 | h2
            · exact hz1a (by dsimp [s1, s2, s3] at h h2 h3; linarith)
            · exact hz1a (by dsimp [s1, s2, s3] at h h2 h3; linarith)
            · exact h01 (by dsimp [s1, s2, s3] at h h2 h3; linarith)
            · exact hz0a (by dsimp [s1, s2, s3] at h h2 h3; linarith)
          exact hisol s2 hs2_LS (a 0) (ha_L 0) (fun heq ↦ (mem_sdiff.mp hs2_LS).2 (heq ▸ ha_S 0))
            (by convert ha_L 3 using 1; dsimp [s1, s2, s3] at h h3 ⊢; linarith)
        · exact hz2a (by dsimp [s1, s3] at h h3; linarith)
        · exact hz0a (by dsimp [s3] at h3; linarith)
      exact hisol s3 hs3_LS (a 1) (ha_L 1) (fun heq ↦ (mem_sdiff.mp hs3_LS).2 (heq ▸ ha_S 1))
        (by convert hs2L using 1; dsimp [s1, s2, s3] at h ⊢; linarith)
  have hs2_LS : s2 ∈ L \ S := by
    refine mem_sdiff.mpr ⟨hs2L, fun hs ↦ ?_⟩
    rcases hS s2 hs with h | h | h | h
    · exact hisol s1 hs1_LS (a 3) (ha_L 3) (fun heq ↦ (mem_sdiff.mp hs1_LS).2 (heq ▸ ha_S 3))
        (by convert ha_L 2 using 1; dsimp [s1, s2] at h ⊢; linarith)
    · exact hz0 (by convert hs3L using 1; dsimp [s2, s3] at h ⊢; linarith)
    · exact hz3a (by dsimp [s2] at h; linarith)
    · exact hz2a (by dsimp [s2] at h; linarith)
  by_cases hs3S : s3 ∈ S
  · rcases hS s3 hs3S with h | h | h | h
    · exact hz3a (by dsimp [s3] at h; linarith)
    · exact hisol s2 hs2_LS (a 0) (ha_L 0) (fun heq ↦ (mem_sdiff.mp hs2_LS).2 (heq ▸ ha_S 0))
        (by convert hs1L using 1; dsimp [s1, s2, s3] at h ⊢; linarith)
    · exact h13 (by dsimp [s3] at h; linarith)
    · exact hz0a (by dsimp [s3] at h; linarith)
  · have hs3_LS : s3 ∈ L \ S := mem_sdiff.mpr ⟨hs3L, hs3S⟩
    rcases hpair s1 hs1_LS s2 hs2_LS (fun h ↦ h13 (by dsimp [s1, s2] at h; linarith)) s3
        hs3_LS with h | h
    · exact hisol s1 hs1_LS (a 1) (ha_L 1) (fun heq ↦ (mem_sdiff.mp hs1_LS).2 (heq ▸ ha_S 1))
        (by convert hs2L using 1; dsimp [s1, s2, s3] at h ⊢; linarith)
    · exact h02 (by dsimp [s2, s3] at h; linarith)

/-- **Xu (1999)**: `3 ≤ integralSumNumber (SimpleGraph.cycleGraph 4)` ($\zeta(C_4) \ge 3$). -/
theorem three_le_integralSumNumber_cycleGraph_four :
    3 ≤ integralSumNumber (SimpleGraph.cycleGraph 4) := by
  classical
  obtain ⟨L, ⟨e⟩, _⟩ := exists_ispum_labeling (SimpleGraph.cycleGraph 4)
  by_contra hlt
  have hz0 : (0 : ℤ) ∉ L := not_zero_mem_of_maxDegree_le_two (by decide)
    (fun v ↦ (cycleGraph_degree (by decide) v).le) e
  let S := vertexLabels e; let f₀ : Fin 4 → ℤ := fun i ↦ (e (Sum.inl i)).1
  have hf₀_inj : Function.Injective f₀ := fun _ _ h ↦ Sum.inl.inj (e.injective (Subtype.ext h))
  have hf₀_nz : ∀ i, f₀ i ≠ 0 := fun i h ↦ hz0 (h ▸ (e (Sum.inl i)).2)
  have hf₀_S : ∀ i, f₀ i ∈ S := fun i ↦ mem_image_of_mem _ (mem_univ i)
  have hadj_iff : ∀ i j : Fin 4, i ≠ j →
      (f₀ i + f₀ j ∈ L ↔ (SimpleGraph.cycleGraph 4).Adj i j) := by
    intro i j hij; have he := e.map_adj_iff (v := Sum.inl i) (w := Sum.inl j)
    rw [addIsolated_adj_inl_inl, inducedSumGraph_adj] at he
    exact ⟨fun hm ↦ he.mp ⟨hf₀_inj.ne hij, hm⟩, fun ha ↦ (he.mpr ha).2⟩
  have hcard_diff : (L \ S).card ≤ 2 := by
    rw [card_sdiff_of_subset (vertexLabels_subset e), card_eq_add_isolated e,
      card_vertexLabels e, Fintype.card_fin]
    omega
  have hpair_eq : ∀ z₁ ∈ L \ S, ∀ z₂ ∈ L \ S, z₁ ≠ z₂ → ∀ w ∈ L \ S, w = z₁ ∨ w = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne w hw; by_contra hnw; push Not at hnw
    have hsub : ({z₁, z₂, w} : Finset ℤ) ⊆ L \ S := fun y hy ↦ by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, Ne.symm hnw.1]), card_pair (Ne.symm hnw.2)] at hc
    omega
  have hex_edge_S : ∃ r : Fin 4, f₀ r + f₀ (r + 1) ∈ S := by
    by_contra hall_not; push Not at hall_not
    have hmLS : ∀ r : Fin 4, f₀ r + f₀ (r + 1) ∈ L \ S := fun r ↦
      mem_sdiff.mpr ⟨(hadj_iff r (r + 1) (SimpleGraph.ne_of_adj _ (fin4_adj_succ r))).mpr
        (fin4_adj_succ r), hall_not r⟩
    have hne01 : f₀ 0 + f₀ 1 ≠ f₀ 1 + f₀ 2 := fun h ↦
      hf₀_inj.ne (by decide : (0 : Fin 4) ≠ 2) (by linarith)
    have hne12 : f₀ 1 + f₀ 2 ≠ f₀ 2 + f₀ 3 := fun h ↦
      hf₀_inj.ne (by decide : (1 : Fin 4) ≠ 3) (by linarith)
    have hne23 : f₀ 2 + f₀ 3 ≠ f₀ 3 + f₀ 0 := fun h ↦
      hf₀_inj.ne (by decide : (0 : Fin 4) ≠ 2) (by linarith)
    have h2 : f₀ 2 + f₀ 3 = f₀ 0 + f₀ 1 := by
      rcases hpair_eq _ (hmLS 0) _ (hmLS 1) hne01 _ (hmLS 2) with h | h
      · exact h
      · exact absurd h.symm hne12
    have h3 : f₀ 3 + f₀ 0 = f₀ 1 + f₀ 2 := by
      rcases hpair_eq _ (hmLS 0) _ (hmLS 1) hne01 _ (hmLS 3) with h | h
      · exact absurd (h2.trans h.symm) hne23
      · exact h
    have : (f₀ 0 + f₀ 1) + (f₀ 2 + f₀ 3) = (f₀ 1 + f₀ 2) + (f₀ 3 + f₀ 0) := by ring
    exact hne01 (by linarith)
  obtain ⟨r₀, hr₀S⟩ := hex_edge_S; obtain ⟨idx, _, hidx⟩ := mem_image.mp hr₀S
  change f₀ idx = f₀ r₀ + f₀ (r₀ + 1) at hidx
  have h_idx_cases := fin4_idx_cases r₀ idx
    (fun h ↦ hf₀_nz (r₀ + 1) (by rw [h] at hidx; linarith))
    (fun h ↦ hf₀_nz r₀ (by rw [h] at hidx; linarith))
  let b : Bool := decide (idx = r₀ + 2)
  let g : Fin 4 → Fin 4 := if b then fun i ↦ r₀ + i else fun i ↦ r₀ + 1 - i
  obtain ⟨hg_inj, hg_adj, hg_false⟩ := fin4_reparam_props r₀ b
  let a : Fin 4 → ℤ := fun i ↦ f₀ (g i)
  have ha_inj := hf₀_inj.comp hg_inj
  have hS_cases : ∀ z ∈ S, z = a 0 ∨ z = a 1 ∨ z = a 2 ∨ z = a 3 := fun z hz ↦ by
    obtain ⟨v, _, hv⟩ := mem_image.mp hz; change f₀ v = z at hv; subst hv
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hg_inj v
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hs0 : a 0 + a 1 = a 2 := by
    rcases h_idx_cases with h2 | h3
    · have hb : b = true := decide_eq_true h2
      dsimp [a, g]; simp only [hb, ↓reduceIte, add_zero, ← h2, hidx]
    · have hb : b = false := decide_eq_false (fun h ↦ absurd (add_left_cancel (h3.symm.trans h))
        (by decide))
      have hg0 : g 0 = r₀ + 1 := by dsimp [g]; simp [hb]
      have hg1 : g 1 = r₀ := by dsimp [g]; simp [hb]
      have hg2 : g 2 = r₀ + 3 := hg_false hb
      dsimp [a]; rw [hg0, hg1, hg2, ← h3, hidx, add_comm]
  have hedge : ∀ i : Fin 4, a i + a (i + 1) ∈ L := fun i ↦
    (hadj_iff _ _ (SimpleGraph.ne_of_adj _ (hg_adj i))).mpr (hg_adj i)
  exact fin4_sum_S_contr a L S (fun i ↦ hf₀_nz (g i)) (fun i ↦ hf₀_S (g i))
    (fun i ↦ (e (Sum.inl (g i))).2) (ha_inj.ne (by decide)) (ha_inj.ne (by decide))
    (ha_inj.ne (by decide)) hz0 hs0 (hedge 1) (hedge 2) (hedge 3) hS_cases
    (fun z hz x hx hne ↦ isolated_not_sum_mem e hz hx hne) hpair_eq

/-- Repaired Table 2 ($n = 4$) witness `{-10, -9, -8, -6, -5, -4, -3}` realizing
`C_4 + 3 K_1` with range `7` (`main.tex:492, 501`). -/
lemma cycle4_int_labeling :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 4) 3
      (([-6, -4, -5, -3] : List ℤ).toFinset ∪ ([-10, -9, -8] : List ℤ).toFinset) :=
  finite_cycle_labeling [-6, -4, -5, -3] [-10, -9, -8] (by decide)

/-- **Harary (1994) / Xu (1999)**: `integralSumNumber (SimpleGraph.cycleGraph 4) = 3`
($\zeta(C_4) = 3$). -/
theorem integralSumNumber_cycleGraph_four : integralSumNumber (SimpleGraph.cycleGraph 4) = 3 :=
  le_antisymm (integralSumNumber_le_of_isIntegralSumLabelingWith cycle4_int_labeling)
    three_le_integralSumNumber_cycleGraph_four

private lemma cycle4_all_pos_range {L : Finset ℤ} (hL : L.Nonempty) (hp : IsPositiveLabels L)
    (e : addIsolated (SimpleGraph.cycleGraph 4) 3 ≃g inducedSumGraph L) :
    7 ≤ labelRange L := by
  have hcardL : L.card = 7 := by have := card_eq_add_isolated e; rwa [card_cycleGraph_verts] at this
  have h6 : 6 ≤ labelRange L := by have := card_le_labelRange_add_one L hL; omega
  by_contra hlt
  have hr6 : labelRange L = 6 := by omega
  let a := L.min' hL
  have ha_pos : 0 < a := hp a (L.min'_mem hL)
  have hmax : L.max' hL = a + 6 := by have := intCast_labelRange hL; omega
  have hL_sub : L ⊆ Icc a (a + 6) := fun x hx ↦ mem_Icc.mpr ⟨L.min'_le x hx, hmax ▸ L.le_max' x hx⟩
  have hL_eq : L = Icc a (a + 6) :=
    eq_of_subset_of_card_le hL_sub (by rw [hcardL, Int.card_Icc]; omega)
  have hmem_Icc : ∀ x, x ∈ L ↔ a ≤ x ∧ x ≤ a + 6 := fun x ↦ by rw [hL_eq, mem_Icc]
  by_cases ha3 : a ≤ 3
  · have hsub : ({a + 1, a + 2, a + 3} : Finset ℤ) ⊆
        ((inducedSumGraph L).neighborFinset ⟨a, L.min'_mem hL⟩).image Subtype.val := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      have hxL : x ∈ L := (hmem_Icc x).mpr ⟨by omega, by omega⟩
      refine mem_image.mpr ⟨⟨x, hxL⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      exact inducedSumGraph_adj.mpr ⟨by dsimp; omega, (hmem_Icc (a + x)).mpr ⟨by omega, by omega⟩⟩
    have hdeg3 : 3 ≤ (inducedSumGraph L).degree ⟨a, L.min'_mem hL⟩ := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp), card_pair (by omega),
        card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree] at hc; exact hc
    obtain ⟨u, hu⟩ := e.surjective ⟨a, L.min'_mem hL⟩
    rcases u with v | j
    · rw [← hu, degree_in_inducedSumGraph_eq e v, cycleGraph_degree (by decide) v] at hdeg3; omega
    · rw [← hu, degree_addIsolated_inr e j] at hdeg3; omega
  · have hex : ∃ i : Fin 4, (e (Sum.inl i)).1 ≠ a ∧ (e (Sum.inl (i + 1))).1 ≠ a := by
      by_contra hall; push Not at hall
      have inj : ∀ i j : Fin 4, (e (Sum.inl i)).1 = a → (e (Sum.inl j)).1 = a → i = j :=
        fun i j hi hj ↦ Sum.inl.inj (e.injective (Subtype.ext (hi.trans hj.symm)))
      by_cases h0 : (e (Sum.inl 0)).1 = a
      · exact absurd (inj 0 2 h0 (hall 1 (fun h1 ↦ absurd (inj 0 1 h0 h1) (by decide)))) (by decide)
      · have h1 := hall 0 h0
        exact absurd (inj 1 3 h1 (hall 2 (fun h2 ↦ absurd (inj 1 2 h1 h2) (by decide)))) (by decide)
    obtain ⟨i, hi1, hi2⟩ := hex
    have hadj : (inducedSumGraph L).Adj (e (Sum.inl i)) (e (Sum.inl (i + 1))) :=
      e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr (fin4_adj_succ i))
    have h1 := (hmem_Icc _).mp (e (Sum.inl i)).2
    have h2 := (hmem_Icc _).mp (e (Sum.inl (i + 1))).2
    have h3 := (hmem_Icc _).mp (inducedSumGraph_adj.mp hadj).2
    have hne := (inducedSumGraph_adj.mp hadj).1; omega

/-- Exact value `ispum (SimpleGraph.cycleGraph 4) = 7` (`main.tex:489-492`). -/
theorem ispum_cycleGraph_four : ispum (SimpleGraph.cycleGraph 4) = 7 := by
  refine le_antisymm ?_ ?_
  · exact (ispum_le_of_labeling
      (integralSumNumber_cycleGraph_four.symm ▸ cycle4_int_labeling)).trans (by decide)
  · obtain ⟨L, ⟨e₀⟩, hr⟩ := exists_ispum_labeling (SimpleGraph.cycleGraph 4)
    let e : addIsolated (SimpleGraph.cycleGraph 4) 3 ≃g inducedSumGraph L :=
      integralSumNumber_cycleGraph_four ▸ e₀
    have hL : L.Nonempty := ⟨(e (Sum.inl 0)).1, (e (Sum.inl 0)).2⟩
    have hcard := card_eq_add_isolated e
    rw [card_cycleGraph_verts] at hcard
    have hz0 : (0 : ℤ) ∉ L := not_zero_mem_of_maxDegree_le_two (by decide)
      (fun v ↦ (cycleGraph_degree (by decide) v).le) e
    rw [← hr]
    by_cases hneg : ∃ x ∈ L, x < 0
    · by_cases hpos : ∃ y ∈ L, 0 < y
      · obtain ⟨x, hxL, hx0⟩ := hneg; obtain ⟨y, hyL, hy0⟩ := hpos
        have h0_mem : (0 : ℤ) ∈ Icc (L.min' hL) (L.max' hL) :=
          mem_Icc.mpr ⟨(L.min'_le x hxL).trans hx0.le, hy0.le.trans (L.le_max' y hyL)⟩
        have hsub : L ⊆ (Icc (L.min' hL) (L.max' hL)).erase 0 := fun z hz ↦
          mem_erase.mpr ⟨fun h ↦ hz0 (h ▸ hz), mem_Icc.mpr ⟨L.min'_le z hz, L.le_max' z hz⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem h0_mem, Int.card_Icc] at hc
        have := intCast_labelRange hL; omega
      · push Not at hpos
        have hneg_iso := Classical.choice (inducedSumGraph_image_neg_iso L)
        have hLn : (L.image (-·)).Nonempty := hL.image _
        have hpos' : IsPositiveLabels (L.image (-·)) := fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          have := hpos x hx; have hx0 : x ≠ 0 := fun h ↦ hz0 (h ▸ hx); omega
        rw [← labelRange_neg L]
        exact cycle4_all_pos_range hLn hpos' (e.trans hneg_iso)
    · push Not at hneg
      have hpos' : IsPositiveLabels L := fun x hx ↦ by
        have := hneg x hx; have hx0 : x ≠ 0 := fun h ↦ hz0 (h ▸ hx); omega
      exact cycle4_all_pos_range hL hpos' e

/-- **Counterexample to Table 2 ($n = 4$, `main.tex:501`)**: the printed set
`{-10, -9, -8, -6, 5, -4, -3}` has `-9 + 5 = -4`, giving `-9` degree `≥ 1`, whereas `C_4 + 3K_1`
has `3` vertices of degree `0`. -/
theorem table2_n4_not_cycle4 :
    ¬ IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 4) 3
      ({-10, -9, -8, -6, 5, -4, -3} : Finset ℤ) := by
  rintro ⟨e⟩
  have hd := degree_addIsolated_inr e
  have hex : ∃ x : ({-10, -9, -8, -6, 5, -4, -3} : Finset ℤ),
      x.1 ∉ ({-10, -8} : Finset ℤ) ∧
        (inducedSumGraph ({-10, -9, -8, -6, 5, -4, -3} : Finset ℤ)).degree x = 0 := by
    by_contra hnone; push Not at hnone
    have hsub : univ.image (fun j : Fin 3 ↦ (e (Sum.inr j)).1) ⊆ ({-10, -8} : Finset ℤ) := by
      intro y hy; obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      by_contra hnot; exact (hnone (e (Sum.inr j)) hnot) (hd j)
    have hc := card_le_card hsub
    rw [card_image_of_injective _ (fun j₁ j₂ h ↦ Sum.inr.inj (e.injective (Subtype.ext h))),
      card_fin] at hc
    exact absurd hc (by decide)
  have hdec : ¬ ∃ x : ({-10, -9, -8, -6, 5, -4, -3} : Finset ℤ),
      x.1 ∉ ({-10, -8} : Finset ℤ) ∧
        (inducedSumGraph ({-10, -9, -8, -6, 5, -4, -3} : Finset ℤ)).degree x = 0 := by
    decide
  exact hdec hex

/-! ### 3. Table 2 Integral Cycle Labelings (`n = 3`, `5 ≤ n ≤ 14`) and Theorem 5.1 -/

private lemma cycle3_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 3) 0
      (([-1, 0, 1] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-1, 0, 1] [] (by decide)

private lemma cycle5_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 5) 0
      (([-3, 1, -2, -1, 2] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-3, 1, -2, -1, 2] [] (by decide)

private lemma cycle6_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 6) 0
      (([-5, 2, -3, -2, -1, 3] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-5, 2, -3, -2, -1, 3] [] (by decide)

private lemma cycle7_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 7) 0
      (([-7, 2, -5, 1, -4, -3, 4] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-7, 2, -5, 1, -4, -3, 4] [] (by decide)

private lemma cycle8_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 8) 0
      (([-11, 1, -8, -3, -7, -1, -10, 3] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-11, 1, -8, -3, -7, -1, -10, 3] [] (by decide)

private lemma cycle9_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 9) 0
      (([-9, 1, -8, 4, -2, -7, 8, -4, 2] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-9, 1, -8, 4, -2, -7, 8, -4, 2] [] (by decide)

private lemma cycle10_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 10) 0
      (([-13, 3, -12, 2, -4, -9, -3, -10, -2, 4] : List ℤ).toFinset ∪ ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-13, 3, -12, 2, -4, -9, -3, -10, -2, 4] [] (by decide)

private lemma cycle11_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 11) 0
      (([-16, 4, -15, 3, -5, -11, -4, -12, -3, -2, 5] : List ℤ).toFinset ∪
        ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-16, 4, -15, 3, -5, -11, -4, -12, -3, -2, 5] [] (by decide)

private lemma cycle12_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 12) 0
      (([-19, 5, -18, 4, -17, 3, -6, -13, -5, -14, -3, 6] : List ℤ).toFinset ∪
        ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-19, 5, -18, 4, -17, 3, -6, -13, -5, -14, -3, 6] [] (by decide)

private lemma cycle13_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 13) 0
      (([-20, 5, -19, 4, -7, 3, -6, -14, -5, -15, -4, -3, 6] : List ℤ).toFinset ∪
        ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-20, 5, -19, 4, -7, 3, -6, -14, -5, -15, -4, -3, 6] [] (by decide)

private lemma cycle14_int_lab :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph 14) 0
      (([-26, 4, -25, 3, -22, -4, -21, -5, -14, -12, -13, -6, -19, 5] : List ℤ).toFinset ∪
        ([] : List ℤ).toFinset) :=
  finite_cycle_labeling [-26, 4, -25, 3, -22, -4, -21, -5, -14, -12, -13, -6, -19, 5] []
    (by decide)

private lemma cycleGraph_int_zero_iso_builder {n : ℕ} (f : Fin n → ℤ) (L : Finset ℤ)
    (hf_mem : ∀ i : Fin n, f i ∈ L) (hf_inj : Function.Injective f)
    (hcard : L.card ≤ n)
    (hcyc : ∀ i j : Fin n, i ≠ j → (f i + f j ∈ L ↔ (i - j).val = 1 ∨ (j - i).val = 1)) :
    IsIntegralSumLabelingWith (SimpleGraph.cycleGraph n) 0 L := by
  have himg : univ.image f = L :=
    eq_of_subset_of_card_le (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hf_mem i)
      (by rwa [card_image_of_injective _ hf_inj, card_fin])
  exact ⟨addIsolatedCycleIso f Fin.elim0 (by rw [himg]; simp) hf_inj
    (fun j ↦ j.elim0) (fun _ j ↦ j.elim0) hcyc (fun j ↦ j.elim0)⟩

private lemma card_six_le {a b c d e f : ℤ} :
    ({a, b, c, d, e, f} : Finset ℤ).card ≤ 6 := by
  have h1 : ({e, f} : Finset ℤ).card ≤ 2 := card_le_two
  have h2 : ({d, e, f} : Finset ℤ).card ≤ 3 := (card_insert_le d {e, f}).trans (by omega)
  have h3 : ({c, d, e, f} : Finset ℤ).card ≤ 4 := (card_insert_le c {d, e, f}).trans (by omega)
  have h4 : ({b, c, d, e, f} : Finset ℤ).card ≤ 5 :=
    (card_insert_le b {c, d, e, f}).trans (by omega)
  exact (card_insert_le a {b, c, d, e, f}).trans (by omega)

private def oddThm51Tail (k : ℕ) (t : Fin 7) : ℤ :=
  match t with
  | ⟨0, _⟩ => -(7 * (k : ℤ)) + 1
  | ⟨1, _⟩ => -(k : ℤ) - 1
  | ⟨2, _⟩ => 8 * (k : ℤ)
  | ⟨3, _⟩ => -(3 * (k : ℤ))
  | ⟨4, _⟩ => -(5 * (k : ℤ))
  | ⟨5, _⟩ => -(3 * (k : ℤ)) + 1
  | ⟨6, _⟩ => 7 * (k : ℤ) - 1

private def oddThm51F (k : ℕ) (i : Fin (2 * k + 9)) : ℤ :=
  if i.1 < 2 * k + 2 then
    if i.1 % 2 = 0 then -(8 * (k : ℤ)) + (i.1 / 2 : ℕ) else 5 * (k : ℤ) - (i.1 / 2 : ℕ)
  else oddThm51Tail k ⟨i.1 - (2 * k + 2), by omega⟩

private def oddThm51L (k : ℕ) : Finset ℤ :=
  Icc (-(8 * (k : ℤ))) (-(7 * (k : ℤ)) + 1) ∪ Icc (4 * (k : ℤ)) (5 * (k : ℤ)) ∪
    {-(3 * (k : ℤ)), -(3 * (k : ℤ)) + 1, -(5 * (k : ℤ)), -(k : ℤ) - 1,
      7 * (k : ℤ) - 1, 8 * (k : ℤ)}

private lemma mem_oddThm51L_iff (k : ℕ) (z : ℤ) :
    z ∈ oddThm51L k ↔
      (-(8 * (k : ℤ)) ≤ z ∧ z ≤ -(7 * (k : ℤ)) + 1) ∨ (4 * (k : ℤ) ≤ z ∧ z ≤ 5 * (k : ℤ)) ∨
      z = -(3 * (k : ℤ)) ∨ z = -(3 * (k : ℤ)) + 1 ∨ z = -(5 * (k : ℤ)) ∨
      z = -(k : ℤ) - 1 ∨ z = 7 * (k : ℤ) - 1 ∨ z = 8 * (k : ℤ) := by
  simp only [oddThm51L, mem_union, mem_Icc, mem_insert, mem_singleton]; tauto

private lemma oddThm51L_bounds {k : ℕ} (hk : 3 ≤ k) {z : ℤ} (hz : z ∈ oddThm51L k) :
    -(8 * (k : ℤ)) ≤ z ∧ z ≤ 8 * (k : ℤ) := by
  rw [mem_oddThm51L_iff] at hz
  have : 3 ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega

private lemma oddThm51L_empty_gt_zero {k : ℕ} (hk : 3 ≤ k) {z : ℤ} (hz : z ∈ oddThm51L k)
    (h1 : -(k : ℤ) ≤ z) (h2 : z < 4 * (k : ℤ)) : False := by
  rw [mem_oddThm51L_iff] at hz
  have : 3 ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega

private lemma oddThm51F_cases {k : ℕ} (i : Fin (2 * k + 9)) :
    (i.1 < 2 * k + 2 ∧ i.1 % 2 = 0 ∧ oddThm51F k i = -(8 * (k : ℤ)) + (i.1 / 2 : ℕ)) ∨
    (i.1 < 2 * k + 2 ∧ i.1 % 2 = 1 ∧ oddThm51F k i = 5 * (k : ℤ) - (i.1 / 2 : ℕ)) ∨
    (∃ t : Fin 7, i.1 = 2 * k + 2 + t.1 ∧ oddThm51F k i = oddThm51Tail k t) := by
  dsimp [oddThm51F]
  by_cases hlt : i.1 < 2 * k + 2
  · by_cases hev : i.1 % 2 = 0
    · exact Or.inl ⟨hlt, hev, by simp [hlt, hev]⟩
    · exact Or.inr (Or.inl ⟨hlt, by omega, by simp [hlt, hev]⟩)
  · right; right
    refine ⟨⟨i.1 - (2 * k + 2), by omega⟩, by dsimp; omega, by simp [hlt]⟩

private lemma oddThm51F_inj {k : ℕ} (hk : 3 ≤ k) : Function.Injective (oddThm51F k) := by
  have htail_sep : ∀ t : Fin 7,
      ¬ (-(8 * (k : ℤ)) ≤ oddThm51Tail k t ∧ oddThm51Tail k t ≤ -(7 * (k : ℤ))) ∧
      ¬ (4 * (k : ℤ) ≤ oddThm51Tail k t ∧ oddThm51Tail k t ≤ 5 * (k : ℤ)) := fun t ↦ by
    fin_cases t <;> dsimp [oddThm51Tail] <;> omega
  have htail_inj : Function.Injective (oddThm51Tail k) := fun t₁ t₂ h ↦ by
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [oddThm51Tail] at h <;> first | rfl | omega
  intro i j hij
  rcases oddThm51F_cases i with ⟨hi, hpi, hvi⟩ | ⟨hi, hpi, hvi⟩ | ⟨t₁, hi, hvi⟩ <;>
    rcases oddThm51F_cases j with ⟨hj, hpj, hvj⟩ | ⟨hj, hpj, hvj⟩ | ⟨t₂, hj, hvj⟩
  · exact Fin.ext (by omega)
  · exfalso; omega
  · exfalso; have := (htail_sep t₂).1; omega
  · exfalso; omega
  · exact Fin.ext (by omega)
  · exfalso; have := (htail_sep t₂).2; omega
  · exfalso; have := (htail_sep t₁).1; omega
  · exfalso; have := (htail_sep t₁).2; omega
  · have ht := htail_inj (show oddThm51Tail k t₁ = oddThm51Tail k t₂ by omega)
    subst ht; exact Fin.ext (by omega)

private lemma oddThm51F_mem {k : ℕ} (i : Fin (2 * k + 9)) : oddThm51F k i ∈ oddThm51L k := by
  rcases oddThm51F_cases i with ⟨hi, _, hvi⟩ | ⟨hi, _, hvi⟩ | ⟨t, _, hvi⟩
  · rw [hvi, mem_oddThm51L_iff]; omega
  · rw [hvi, mem_oddThm51L_iff]; omega
  · rw [hvi]; fin_cases t <;> dsimp [oddThm51Tail] <;> rw [mem_oddThm51L_iff] <;> omega

private lemma oddThm51F_succ_mem {k : ℕ} (i : Fin (2 * k + 9)) :
    oddThm51F k i + oddThm51F k (i + 1) ∈ oddThm51L k := by
  have hi_add : ∀ a : Fin (2 * k + 9), a.1 + 1 < 2 * k + 9 → (a + 1).1 = a.1 + 1 :=
    fun a ha ↦ by
      have h1 : (1 : Fin (2 * k + 9)).1 = 1 :=
        Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * k + 9 by omega)
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt ha]
  by_cases hlt1 : i.1 < 2 * k + 1
  · have hi1 : (i + 1).1 = i.1 + 1 := hi_add i (by omega)
    dsimp [oddThm51F]
    rw [ite_eq_left (by omega : i.1 < 2 * k + 2),
      ite_eq_left (by omega : (i + 1).1 < 2 * k + 2), hi1]
    by_cases hev : i.1 % 2 = 0
    · have hev1 : (i.1 + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hev1, mem_oddThm51L_iff]; omega
    · have hev1 : (i.1 + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hev1, mem_oddThm51L_iff]; omega
  · by_cases h2k1 : i.1 = 2 * k + 1
    · have hi1 : (i + 1).1 = 2 * k + 2 := (hi_add i (by omega)).trans (by omega)
      dsimp [oddThm51F]
      rw [ite_eq_left (by omega : i.1 < 2 * k + 2),
        ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2),
        ite_eq_right (by omega : i.1 % 2 ≠ 0)]
      have hsub : (i + 1).1 - (2 * k + 2) = 0 := by omega
      simp only [hsub, oddThm51Tail, mem_oddThm51L_iff]; omega
    · obtain ⟨t, hit⟩ : ∃ t : Fin 7, i.1 = 2 * k + 2 + t.1 :=
        ⟨⟨i.1 - (2 * k + 2), by omega⟩, by dsimp; omega⟩
      have hsucc : ∀ m : ℕ, m < 6 → i.1 = 2 * k + 2 + m →
          (i + 1).1 = 2 * k + 2 + (m + 1) := fun m hm hmeq ↦ by
        have := hi_add i (by omega); omega
      fin_cases t <;> dsimp only at hit
      · have hi1 := hsucc 0 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 0 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 1 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 := hsucc 1 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 1 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 2 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 := hsucc 2 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 2 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 3 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 := hsucc 3 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 3 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 4 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 := hsucc 4 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 4 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 5 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 := hsucc 5 (by decide) hit
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 2)]
        have hs1 : i.1 - (2 * k + 2) = 5 := by omega
        have hs2 : (i + 1).1 - (2 * k + 2) = 6 := by omega
        simp only [hs1, hs2, oddThm51Tail, mem_oddThm51L_iff]; omega
      · have hi1 : (i + 1).1 = 0 := by
          have h1 : (1 : Fin (2 * k + 9)).1 = 1 :=
            Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * k + 9 by omega)
          rw [Fin.val_add, hit, h1, show 2 * k + 2 + 6 + 1 = 2 * k + 9 by omega, Nat.mod_self]
        dsimp [oddThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 2),
          ite_eq_left (by omega : (i + 1).1 < 2 * k + 2),
          ite_eq_left (by omega : (i + 1).1 % 2 = 0)]
        have hs1 : i.1 - (2 * k + 2) = 6 := by omega
        simp only [hs1, hi1, oddThm51Tail, mem_oddThm51L_iff]; omega

private lemma oddThm51_bwd {k : ℕ} (hk : 3 ≤ k) {i j : Fin (2 * k + 9)} (hij : i.1 < j.1)
    (hmem : oddThm51F k i + oddThm51F k j ∈ oddThm51L k) :
    (i - j).val = 1 ∨ (j - i).val = 1 := by
  have hbd := oddThm51L_bounds hk hmem
  rcases oddThm51F_cases i with ⟨hi, hpi, hvi⟩ | ⟨hi, hpi, hvi⟩ | ⟨t₁, hi, hvi⟩ <;>
    rcases oddThm51F_cases j with ⟨hj, hpj, hvj⟩ | ⟨hj, hpj, hvj⟩ | ⟨t₂, hj, hvj⟩
  · exfalso; rw [hvi, hvj] at hbd; omega
  · rw [hvi, hvj] at hmem
    have hz : oddThm51F k i + oddThm51F k j = -(3 * (k : ℤ)) := by
      rw [hvi, hvj]; rw [mem_oddThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    have heq : j.1 = i.1 + 1 := by omega
    right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
  · rw [hvi, hvj] at hmem hbd
    fin_cases t₂ <;> dsimp [oddThm51Tail] at hmem hbd
    · exfalso; rw [mem_oddThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    · exfalso; omega
    · exfalso; exact oddThm51L_empty_gt_zero hk hmem (by omega) (by omega)
    · exfalso; rw [mem_oddThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    · exfalso; omega
    · exfalso; rw [mem_oddThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    · have hi0 : i.1 = 0 := by
        rw [mem_oddThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
      simp at hj; left; rw [Fin.coe_sub_iff_lt.mpr hij]; omega
  · rw [hvi, hvj] at hmem
    have hz : oddThm51F k i + oddThm51F k j = -(3 * (k : ℤ)) + 1 := by
      rw [hvi, hvj]; rw [mem_oddThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    have heq : j.1 = i.1 + 1 := by omega
    right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
  · exfalso; rw [hvi, hvj] at hbd; omega
  · rw [hvi, hvj] at hmem hbd
    fin_cases t₂ <;> dsimp [oddThm51Tail] at hmem hbd
    · have hi_end : i.1 = 2 * k + 1 := by
        rw [mem_oddThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
      simp at hj; right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
    · exfalso; exact oddThm51L_empty_gt_zero hk hmem (by omega) (by omega)
    · exfalso; omega
    · exfalso; exact oddThm51L_empty_gt_zero hk hmem (by omega) (by omega)
    · exfalso; exact oddThm51L_empty_gt_zero hk hmem (by omega) (by omega)
    · exfalso; exact oddThm51L_empty_gt_zero hk hmem (by omega) (by omega)
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [hvi, hvj] at hmem
    have hlt_t : t₁ < t₂ := by omega
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [oddThm51Tail] at hmem
    all_goals
      try
        exfalso
        omega
      try
        exfalso
        rw [mem_oddThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    all_goals
      simp at hi hj
      right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega

private lemma cycleGraph_int_odd_thm51 {k : ℕ} (hk : 3 ≤ k) :
    ∃ L : Finset ℤ, IsIntegralSumLabelingWith (SimpleGraph.cycleGraph (2 * k + 9)) 0 L ∧
      labelRange L = 16 * k := by
  let L := oddThm51L k
  have hL_card : L.card ≤ 2 * k + 9 := by
    have hc1 : (Icc (-(8 * (k : ℤ))) (-(7 * (k : ℤ)) + 1)).card = k + 2 := by
      rw [Int.card_Icc]; omega
    have hc2 : (Icc (4 * (k : ℤ)) (5 * (k : ℤ))).card = k + 1 := by rw [Int.card_Icc]; omega
    have hu1 : (Icc (-(8 * (k : ℤ))) (-(7 * (k : ℤ)) + 1) ∪
        Icc (4 * (k : ℤ)) (5 * (k : ℤ))).card ≤
        (Icc (-(8 * (k : ℤ))) (-(7 * (k : ℤ)) + 1)).card +
          (Icc (4 * (k : ℤ)) (5 * (k : ℤ))).card := card_union_le _ _
    have hu : L.card ≤
        (Icc (-(8 * (k : ℤ))) (-(7 * (k : ℤ)) + 1) ∪ Icc (4 * (k : ℤ)) (5 * (k : ℤ))).card +
        ({-(3 * (k : ℤ)), -(3 * (k : ℤ)) + 1, -(5 * (k : ℤ)), -(k : ℤ) - 1,
          7 * (k : ℤ) - 1, 8 * (k : ℤ)} : Finset ℤ).card := card_union_le _ _
    have h6 := card_six_le (a := -(3 * (k : ℤ))) (b := -(3 * (k : ℤ)) + 1)
      (c := -(5 * (k : ℤ))) (d := -(k : ℤ) - 1) (e := 7 * (k : ℤ) - 1) (f := 8 * (k : ℤ))
    dsimp [L, oddThm51L] at hu ⊢; omega
  refine ⟨L, cycleGraph_int_zero_iso_builder (oddThm51F k) L oddThm51F_mem (oddThm51F_inj hk)
    hL_card (fun i j hij ↦ ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩), ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact oddThm51_bwd hk hlt hm
    · rw [or_comm]; exact oddThm51_bwd hk hlt (by rw [add_comm]; exact hm)
  · rcases ha with h1 | h1
    · have hs : i - j = 1 := Fin.ext (by simp [h1])
      rw [eq_add_of_sub_eq hs, add_comm 1 j, add_comm]
      exact oddThm51F_succ_mem j
    · have hs : j - i = 1 := Fin.ext (by simp [h1])
      rw [eq_add_of_sub_eq hs, add_comm 1 i]
      exact oddThm51F_succ_mem i
  · have hL_ne : L.Nonempty := ⟨8 * (k : ℤ), (mem_oddThm51L_iff k _).mpr (by tauto)⟩
    have hr := labelRange_eq_of_bounds hL_ne ((mem_oddThm51L_iff k (-(8 * (k : ℤ)))).mpr (by omega))
      (fun x hx ↦ (oddThm51L_bounds hk hx).1)
      ((mem_oddThm51L_iff k (8 * (k : ℤ))).mpr (by omega))
      (fun x hx ↦ (oddThm51L_bounds hk hx).2)
    omega

private def evenThm51Tail (k : ℕ) (t : Fin 6) : ℤ :=
  match t with
  | ⟨0, _⟩ => -(2 * (k : ℤ)) - 4
  | ⟨1, _⟩ => -(5 * (k : ℤ)) - 16
  | ⟨2, _⟩ => -(2 * (k : ℤ)) - 3
  | ⟨3, _⟩ => -(5 * (k : ℤ)) - 17
  | ⟨4, _⟩ => -(k : ℤ) - 2
  | ⟨5, _⟩ => 2 * (k : ℤ) + 4

private def evenThm51F (k : ℕ) (i : Fin (2 * k + 10)) : ℤ :=
  if i.1 < 2 * k + 4 then
    if i.1 % 2 = 0 then -(7 * (k : ℤ)) - 20 + (i.1 / 2 : ℕ)
    else 2 * (k : ℤ) + 3 - (i.1 / 2 : ℕ)
  else evenThm51Tail k ⟨i.1 - (2 * k + 4), by omega⟩

private def evenThm51L (k : ℕ) : Finset ℤ :=
  Icc (-(7 * (k : ℤ)) - 20) (-(6 * (k : ℤ)) - 19) ∪
    Icc ((k : ℤ) + 2) (2 * (k : ℤ) + 3) ∪
    {-(5 * (k : ℤ)) - 17, -(5 * (k : ℤ)) - 16, -(2 * (k : ℤ)) - 4, -(2 * (k : ℤ)) - 3,
      -(k : ℤ) - 2, 2 * (k : ℤ) + 4}

private lemma mem_evenThm51L_iff (k : ℕ) (z : ℤ) :
    z ∈ evenThm51L k ↔
      (-(7 * (k : ℤ)) - 20 ≤ z ∧ z ≤ -(6 * (k : ℤ)) - 19) ∨
      ((k : ℤ) + 2 ≤ z ∧ z ≤ 2 * (k : ℤ) + 3) ∨
      z = -(5 * (k : ℤ)) - 17 ∨ z = -(5 * (k : ℤ)) - 16 ∨ z = -(2 * (k : ℤ)) - 4 ∨
      z = -(2 * (k : ℤ)) - 3 ∨ z = -(k : ℤ) - 2 ∨ z = 2 * (k : ℤ) + 4 := by
  simp only [evenThm51L, mem_union, mem_Icc, mem_insert, mem_singleton]; tauto

private lemma evenThm51L_bounds {k : ℕ} {z : ℤ} (hz : z ∈ evenThm51L k) :
    -(7 * (k : ℤ)) - 20 ≤ z ∧ z ≤ 2 * (k : ℤ) + 4 := by
  rw [mem_evenThm51L_iff] at hz
  rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega

private lemma evenThm51L_empty_mid {k : ℕ} (hk : 1 ≤ k) {z : ℤ} (hz : z ∈ evenThm51L k)
    (h1 : -(5 * (k : ℤ)) - 15 ≤ z) (h2 : z ≤ -(2 * (k : ℤ)) - 5) : False := by
  rw [mem_evenThm51L_iff] at hz
  have : 1 ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega

private lemma evenThm51F_cases {k : ℕ} (i : Fin (2 * k + 10)) :
    (i.1 < 2 * k + 4 ∧ i.1 % 2 = 0 ∧
      evenThm51F k i = -(7 * (k : ℤ)) - 20 + (i.1 / 2 : ℕ)) ∨
    (i.1 < 2 * k + 4 ∧ i.1 % 2 = 1 ∧
      evenThm51F k i = 2 * (k : ℤ) + 3 - (i.1 / 2 : ℕ)) ∨
    (∃ t : Fin 6, i.1 = 2 * k + 4 + t.1 ∧ evenThm51F k i = evenThm51Tail k t) := by
  dsimp [evenThm51F]
  by_cases hlt : i.1 < 2 * k + 4
  · by_cases hev : i.1 % 2 = 0
    · exact Or.inl ⟨hlt, hev, by simp [hlt, hev]⟩
    · exact Or.inr (Or.inl ⟨hlt, by omega, by simp [hlt, hev]⟩)
  · right; right
    refine ⟨⟨i.1 - (2 * k + 4), by omega⟩, by dsimp; omega, by simp [hlt]⟩

private lemma evenThm51F_inj {k : ℕ} (hk : 1 ≤ k) : Function.Injective (evenThm51F k) := by
  have htail_sep : ∀ t : Fin 6,
      ¬ (-(7 * (k : ℤ)) - 20 ≤ evenThm51Tail k t ∧ evenThm51Tail k t ≤ -(6 * (k : ℤ)) - 19) ∧
      ¬ ((k : ℤ) + 2 ≤ evenThm51Tail k t ∧ evenThm51Tail k t ≤ 2 * (k : ℤ) + 3) := fun t ↦ by
    fin_cases t <;> dsimp [evenThm51Tail] <;> omega
  have htail_inj : Function.Injective (evenThm51Tail k) := fun t₁ t₂ h ↦ by
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [evenThm51Tail] at h <;> first | rfl | omega
  intro i j hij
  rcases evenThm51F_cases i with ⟨hi, hpi, hvi⟩ | ⟨hi, hpi, hvi⟩ | ⟨t₁, hi, hvi⟩ <;>
    rcases evenThm51F_cases j with ⟨hj, hpj, hvj⟩ | ⟨hj, hpj, hvj⟩ | ⟨t₂, hj, hvj⟩
  · exact Fin.ext (by omega)
  · exfalso; omega
  · exfalso; have := (htail_sep t₂).1; omega
  · exfalso; omega
  · exact Fin.ext (by omega)
  · exfalso; have := (htail_sep t₂).2; omega
  · exfalso; have := (htail_sep t₁).1; omega
  · exfalso; have := (htail_sep t₁).2; omega
  · have ht := htail_inj (show evenThm51Tail k t₁ = evenThm51Tail k t₂ by omega)
    subst ht; exact Fin.ext (by omega)

private lemma evenThm51F_mem {k : ℕ} (i : Fin (2 * k + 10)) :
    evenThm51F k i ∈ evenThm51L k := by
  rcases evenThm51F_cases i with ⟨hi, _, hvi⟩ | ⟨hi, _, hvi⟩ | ⟨t, _, hvi⟩
  · rw [hvi, mem_evenThm51L_iff]; omega
  · rw [hvi, mem_evenThm51L_iff]; omega
  · rw [hvi]; fin_cases t <;> dsimp [evenThm51Tail] <;> rw [mem_evenThm51L_iff] <;> omega

private lemma evenThm51F_succ_mem {k : ℕ} (i : Fin (2 * k + 10)) :
    evenThm51F k i + evenThm51F k (i + 1) ∈ evenThm51L k := by
  have hi_add : ∀ a : Fin (2 * k + 10), a.1 + 1 < 2 * k + 10 → (a + 1).1 = a.1 + 1 :=
    fun a ha ↦ by
      have h1 : (1 : Fin (2 * k + 10)).1 = 1 :=
        Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * k + 10 by omega)
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt ha]
  by_cases hlt1 : i.1 < 2 * k + 3
  · have hi1 : (i + 1).1 = i.1 + 1 := hi_add i (by omega)
    dsimp [evenThm51F]
    rw [ite_eq_left (by omega : i.1 < 2 * k + 4),
      ite_eq_left (by omega : (i + 1).1 < 2 * k + 4), hi1]
    by_cases hev : i.1 % 2 = 0
    · have hev1 : (i.1 + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hev1, mem_evenThm51L_iff]; omega
    · have hev1 : (i.1 + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hev1, mem_evenThm51L_iff]; omega
  · by_cases h2k3 : i.1 = 2 * k + 3
    · have hi1 : (i + 1).1 = 2 * k + 4 := (hi_add i (by omega)).trans (by omega)
      dsimp [evenThm51F]
      rw [ite_eq_left (by omega : i.1 < 2 * k + 4),
        ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4),
        ite_eq_right (by omega : i.1 % 2 ≠ 0)]
      have hsub : (i + 1).1 - (2 * k + 4) = 0 := by omega
      simp only [hsub, evenThm51Tail, mem_evenThm51L_iff]; omega
    · obtain ⟨t, hit⟩ : ∃ t : Fin 6, i.1 = 2 * k + 4 + t.1 :=
        ⟨⟨i.1 - (2 * k + 4), by omega⟩, by dsimp; omega⟩
      have hsucc : ∀ m : ℕ, m < 5 → i.1 = 2 * k + 4 + m →
          (i + 1).1 = 2 * k + 4 + (m + 1) := fun m hm hmeq ↦ by
        have := hi_add i (by omega); omega
      fin_cases t <;> dsimp only at hit
      · have hi1 := hsucc 0 (by decide) hit
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4)]
        have hs1 : i.1 - (2 * k + 4) = 0 := by omega
        have hs2 : (i + 1).1 - (2 * k + 4) = 1 := by omega
        simp only [hs1, hs2, evenThm51Tail, mem_evenThm51L_iff]; omega
      · have hi1 := hsucc 1 (by decide) hit
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4)]
        have hs1 : i.1 - (2 * k + 4) = 1 := by omega
        have hs2 : (i + 1).1 - (2 * k + 4) = 2 := by omega
        simp only [hs1, hs2, evenThm51Tail, mem_evenThm51L_iff]; omega
      · have hi1 := hsucc 2 (by decide) hit
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4)]
        have hs1 : i.1 - (2 * k + 4) = 2 := by omega
        have hs2 : (i + 1).1 - (2 * k + 4) = 3 := by omega
        simp only [hs1, hs2, evenThm51Tail, mem_evenThm51L_iff]; omega
      · have hi1 := hsucc 3 (by decide) hit
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4)]
        have hs1 : i.1 - (2 * k + 4) = 3 := by omega
        have hs2 : (i + 1).1 - (2 * k + 4) = 4 := by omega
        simp only [hs1, hs2, evenThm51Tail, mem_evenThm51L_iff]; omega
      · have hi1 := hsucc 4 (by decide) hit
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_right (by omega : ¬ (i + 1).1 < 2 * k + 4)]
        have hs1 : i.1 - (2 * k + 4) = 4 := by omega
        have hs2 : (i + 1).1 - (2 * k + 4) = 5 := by omega
        simp only [hs1, hs2, evenThm51Tail, mem_evenThm51L_iff]; omega
      · have hi1 : (i + 1).1 = 0 := by
          have h1 : (1 : Fin (2 * k + 10)).1 = 1 :=
            Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * k + 10 by omega)
          rw [Fin.val_add, hit, h1, show 2 * k + 4 + 5 + 1 = 2 * k + 10 by omega, Nat.mod_self]
        dsimp [evenThm51F]
        rw [ite_eq_right (by omega : ¬ i.1 < 2 * k + 4),
          ite_eq_left (by omega : (i + 1).1 < 2 * k + 4),
          ite_eq_left (by omega : (i + 1).1 % 2 = 0)]
        have hs1 : i.1 - (2 * k + 4) = 5 := by omega
        simp only [hs1, hi1, evenThm51Tail, mem_evenThm51L_iff]; omega

private lemma evenThm51_bwd {k : ℕ} (hk : 1 ≤ k) {i j : Fin (2 * k + 10)} (hij : i.1 < j.1)
    (hmem : evenThm51F k i + evenThm51F k j ∈ evenThm51L k) :
    (i - j).val = 1 ∨ (j - i).val = 1 := by
  have hbd := evenThm51L_bounds hmem
  rcases evenThm51F_cases i with ⟨hi, hpi, hvi⟩ | ⟨hi, hpi, hvi⟩ | ⟨t₁, hi, hvi⟩ <;>
    rcases evenThm51F_cases j with ⟨hj, hpj, hvj⟩ | ⟨hj, hpj, hvj⟩ | ⟨t₂, hj, hvj⟩
  · exfalso; rw [hvi, hvj] at hbd; omega
  · rw [hvi, hvj] at hmem
    have hz : evenThm51F k i + evenThm51F k j = -(5 * (k : ℤ)) - 17 := by
      rw [hvi, hvj]; rw [mem_evenThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    have heq : j.1 = i.1 + 1 := by omega
    right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
  · rw [hvi, hvj] at hmem hbd
    fin_cases t₂ <;> dsimp [evenThm51Tail] at hmem hbd
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · have hi0 : i.1 = 0 := by
        rw [mem_evenThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
      simp at hj; left; rw [Fin.coe_sub_iff_lt.mpr hij]; omega
  · rw [hvi, hvj] at hmem
    have hz : evenThm51F k i + evenThm51F k j = -(5 * (k : ℤ)) - 16 := by
      rw [hvi, hvj]; rw [mem_evenThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    have heq : j.1 = i.1 + 1 := by omega
    right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
  · exfalso; rw [hvi, hvj] at hbd; omega
  · rw [hvi, hvj] at hmem hbd
    fin_cases t₂ <;> dsimp [evenThm51Tail] at hmem hbd
    · have hi_end : i.1 = 2 * k + 3 := by
        rw [mem_evenThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
      simp at hj; right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega
    · exfalso; exact evenThm51L_empty_mid hk hmem (by omega) (by omega)
    · exfalso; rw [mem_evenThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    · exfalso; exact evenThm51L_empty_mid hk hmem (by omega) (by omega)
    · exfalso; rw [mem_evenThm51L_iff] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [hvi, hvj] at hmem
    have hlt_t : t₁ < t₂ := by omega
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp [evenThm51Tail] at hmem
    all_goals
      try
        exfalso
        omega
      try
        exfalso
        rw [mem_evenThm51L_iff] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h | h | h | h | h | h <;> omega
    all_goals
      simp at hi hj
      right; rw [Fin.sub_val_of_le (Fin.le_def.mpr hij.le)]; omega

private lemma cycleGraph_int_even_thm51 {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : Finset ℤ, IsIntegralSumLabelingWith (SimpleGraph.cycleGraph (2 * k + 10)) 0 L ∧
      labelRange L = 9 * k + 24 := by
  let L := evenThm51L k
  have hL_card : L.card ≤ 2 * k + 10 := by
    have hc1 : (Icc (-(7 * (k : ℤ)) - 20) (-(6 * (k : ℤ)) - 19)).card = k + 2 := by
      rw [Int.card_Icc]; omega
    have hc2 : (Icc ((k : ℤ) + 2) (2 * (k : ℤ) + 3)).card = k + 2 := by rw [Int.card_Icc]; omega
    have hu1 : (Icc (-(7 * (k : ℤ)) - 20) (-(6 * (k : ℤ)) - 19) ∪
        Icc ((k : ℤ) + 2) (2 * (k : ℤ) + 3)).card ≤
        (Icc (-(7 * (k : ℤ)) - 20) (-(6 * (k : ℤ)) - 19)).card +
          (Icc ((k : ℤ) + 2) (2 * (k : ℤ) + 3)).card := card_union_le _ _
    have hu : L.card ≤
        (Icc (-(7 * (k : ℤ)) - 20) (-(6 * (k : ℤ)) - 19) ∪
          Icc ((k : ℤ) + 2) (2 * (k : ℤ) + 3)).card +
        ({-(5 * (k : ℤ)) - 17, -(5 * (k : ℤ)) - 16, -(2 * (k : ℤ)) - 4, -(2 * (k : ℤ)) - 3,
          -(k : ℤ) - 2, 2 * (k : ℤ) + 4} : Finset ℤ).card := card_union_le _ _
    have h6 := card_six_le (a := -(5 * (k : ℤ)) - 17) (b := -(5 * (k : ℤ)) - 16)
      (c := -(2 * (k : ℤ)) - 4) (d := -(2 * (k : ℤ)) - 3)
      (e := -(k : ℤ) - 2) (f := 2 * (k : ℤ) + 4)
    dsimp [L, evenThm51L] at hu ⊢; omega
  refine ⟨L, cycleGraph_int_zero_iso_builder (evenThm51F k) L evenThm51F_mem (evenThm51F_inj hk)
    hL_card (fun i j hij ↦ ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩), ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact evenThm51_bwd hk hlt hm
    · rw [or_comm]; exact evenThm51_bwd hk hlt (by rw [add_comm]; exact hm)
  · rcases ha with h1 | h1
    · have hs : i - j = 1 := Fin.ext (by simp [h1])
      rw [eq_add_of_sub_eq hs, add_comm 1 j, add_comm]
      exact evenThm51F_succ_mem j
    · have hs : j - i = 1 := Fin.ext (by simp [h1])
      rw [eq_add_of_sub_eq hs, add_comm 1 i]
      exact evenThm51F_succ_mem i
  · have hL_ne : L.Nonempty := ⟨2 * (k : ℤ) + 4, (mem_evenThm51L_iff k _).mpr (by tauto)⟩
    have hr := labelRange_eq_of_bounds hL_ne
      ((mem_evenThm51L_iff k (-(7 * (k : ℤ)) - 20)).mpr (by omega))
      (fun x hx ↦ (evenThm51L_bounds hx).1)
      ((mem_evenThm51L_iff k (2 * (k : ℤ) + 4)).mpr (by omega))
      (fun x hx ↦ (evenThm51L_bounds hx).2)
    omega

/-- **Harary (1994) / Melnikov–Pyatkin**: for `n = 3` or `n ≥ 5`,
`integralSumNumber (SimpleGraph.cycleGraph n) = 0` ($\zeta(C_n) = 0$). -/
theorem integralSumNumber_cycleGraph_eq_zero {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    integralSumNumber (SimpleGraph.cycleGraph n) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rcases hn with rfl | h5
  · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle3_int_lab
  · rcases le_or_gt n 14 with h14 | h15
    · have hc : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
          n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle5_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle6_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle7_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle8_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle9_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle10_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle11_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle12_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle13_int_lab
      · exact integralSumNumber_le_of_isIntegralSumLabelingWith cycle14_int_lab
    · by_cases hev : n % 2 = 0
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 10 := ⟨(n - 10) / 2, by omega⟩
        obtain ⟨L, hL, _⟩ := cycleGraph_int_even_thm51 (by omega : 1 ≤ k)
        exact hk ▸ integralSumNumber_le_of_isIntegralSumLabelingWith hL
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 9 := ⟨(n - 9) / 2, by omega⟩
        obtain ⟨L, hL, _⟩ := cycleGraph_int_odd_thm51 (by omega : 3 ≤ k)
        exact hk ▸ integralSumNumber_le_of_isIntegralSumLabelingWith hL

/-- `ispum (SimpleGraph.cycleGraph 5) = 5` (Table 2, `main.tex:502`). -/
theorem ispum_cycleGraph_five : ispum (SimpleGraph.cycleGraph 5) = 5 := by
  have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 5))
  refine le_antisymm ?_ ?_
  · exact (ispum_le_of_labeling (hζ.symm ▸ cycle5_int_lab)).trans (by decide)
  · have : Nonempty (Fin 5) := ⟨0⟩
    have h := ispum_ge_degree_bound (SimpleGraph.cycleGraph 5)
      (cycleGraph_not_isIsolated (by decide))
    rw [card_cycleGraph_verts, cycleGraph_maxDegree (by decide)] at h; exact h

/-- Exact value `ispum (SimpleGraph.cycleGraph 3) = 2` (since `C_3 ≃g K_3`). -/
theorem ispum_cycleGraph_three : ispum (SimpleGraph.cycleGraph 3) = 2 := by
  have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inl rfl)
  refine le_antisymm ((ispum_le_of_labeling (hζ.symm ▸ cycle3_int_lab)).trans (by decide)) ?_
  obtain ⟨L, ⟨e₀⟩, hr⟩ := exists_ispum_labeling (SimpleGraph.cycleGraph 3)
  let e : addIsolated (SimpleGraph.cycleGraph 3) 0 ≃g inducedSumGraph L := hζ ▸ e₀
  have hL : L.Nonempty := ⟨(e (Sum.inl 0)).1, (e (Sum.inl 0)).2⟩
  have hcard := card_eq_add_isolated e
  rw [card_cycleGraph_verts] at hcard
  have hlen := card_le_labelRange_add_one L hL
  omega

/-- **Table 2 (`n ∈ {6..11, 13, 14}`)**: explicit Table 2 integral sum labeling witnesses
(`main.tex:503-511`) proving upper bounds on `ispum (SimpleGraph.cycleGraph n)`. -/
theorem ispum_cycleGraph_table2_le :
    ispum (SimpleGraph.cycleGraph 6) ≤ 8 ∧
    ispum (SimpleGraph.cycleGraph 7) ≤ 11 ∧
    ispum (SimpleGraph.cycleGraph 8) ≤ 14 ∧
    ispum (SimpleGraph.cycleGraph 9) ≤ 17 ∧
    ispum (SimpleGraph.cycleGraph 10) ≤ 17 ∧
    ispum (SimpleGraph.cycleGraph 11) ≤ 21 ∧
    ispum (SimpleGraph.cycleGraph 13) ≤ 26 ∧
    ispum (SimpleGraph.cycleGraph 14) ≤ 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 6))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle6_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 7))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle7_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 8))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle8_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 9))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle9_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 10))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle10_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 11))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle11_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 13))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle13_int_lab)).trans (by decide)
  · have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 14))
    exact (ispum_le_of_labeling (hζ.symm ▸ cycle14_int_lab)).trans (by decide)

/-- **Theorem 5.1**: for every `n ≥ 12`,
`ispum (SimpleGraph.cycleGraph n) ≤ if n % 2 = 1 then 8 * (n - 9) else 3 * (3 * n - 14) / 2`. -/
theorem ispum_cycleGraph_le {n : ℕ} (hn : 12 ≤ n) :
    ispum (SimpleGraph.cycleGraph n) ≤
      if n % 2 = 1 then 8 * (n - 9) else 3 * (3 * n - 14) / 2 := by
  have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by omega : 5 ≤ n))
  split_ifs with hodd
  · by_cases h13 : n = 13
    · subst h13; exact (ispum_le_of_labeling (hζ.symm ▸ cycle13_int_lab)).trans (by decide)
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 9 := ⟨(n - 9) / 2, by omega⟩
      obtain ⟨L, hL, hr⟩ := cycleGraph_int_odd_thm51 (by omega : 3 ≤ k)
      have hζ' : integralSumNumber (SimpleGraph.cycleGraph (2 * k + 9)) = 0 := hk ▸ hζ
      exact hk ▸ (ispum_le_of_labeling (hζ'.symm ▸ hL)).trans (by omega)
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 10 := ⟨(n - 10) / 2, by omega⟩
    obtain ⟨L, hL, hr⟩ := cycleGraph_int_even_thm51 (by omega : 1 ≤ k)
    have hζ' : integralSumNumber (SimpleGraph.cycleGraph (2 * k + 10)) = 0 := hk ▸ hζ
    exact hk ▸ (ispum_le_of_labeling (hζ'.symm ▸ hL)).trans (by omega)

/-! ### 4. Exact Proof that $\mathrm{ispum}(C_{12}) = 25$ (Used in Section 7, Example 7.3) -/

private lemma neg_finset_min_max {L : Finset ℤ} (hL : L.Nonempty) :
    have hLn : (L.image (-·)).Nonempty := ⟨_, mem_image_of_mem _ (L.max'_mem hL)⟩
    (L.image (-·)).min' hLn = -(L.max' hL) ∧ (L.image (-·)).max' hLn = -(L.min' hL) := by
  intro hLn
  refine ⟨le_antisymm (min'_le _ _ (mem_image_of_mem _ (L.max'_mem hL)))
      (le_min' _ _ _ fun y hy ↦ ?_),
    le_antisymm (max'_le _ _ _ fun y hy ↦ ?_)
      (le_max' _ _ (mem_image_of_mem _ (L.min'_mem hL)))⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := L.le_max' x hx; omega
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := L.min'_le x hx; omega

private lemma checkR_false_of_forall {r z : ℕ} (hz : z ≤ r)
    (h : ∀ v1, z + 1 ≤ v1 → v1 < r + 1 → cycle12CheckV1 r z v1 = false) :
    cycle12CheckR r z = false :=
  anyInRange_false_of_forall (cycle12CheckV1 r z) (Nat.sub r z) (Nat.add z 1) fun v1 hv1 hv2 ↦
    h v1 (by change z + 1 ≤ v1 at hv1; exact hv1)
      (by change v1 < z + 1 + (r - z) at hv2; omega)

private lemma checkZRange_false {r lo cnt z : ℕ} (h : cycle12CheckZRange r lo cnt = false)
    (h1 : lo ≤ z) (h2 : z < lo + cnt) : cycle12CheckR r z = false :=
  forall_false_of_anyInRange_false (cycle12CheckR r) cnt lo h z h1 h2

private lemma checkV1Range_false {r z lo cnt v1 : ℕ}
    (h : cycle12CheckV1Range r z lo cnt = false) (h1 : lo ≤ v1) (h2 : v1 < lo + cnt) :
    cycle12CheckV1 r z v1 = false :=
  forall_false_of_anyInRange_false (cycle12CheckV1 r z) cnt lo h v1 h1 h2

/-- Exact value `ispum (SimpleGraph.cycleGraph 12) = 25` (used in Section 7, Example 7.3). -/
theorem ispum_cycleGraph_twelve : ispum (SimpleGraph.cycleGraph 12) = 25 := by
  have hζ := integralSumNumber_cycleGraph_eq_zero (Or.inr (by decide : 5 ≤ 12))
  refine le_antisymm ((ispum_le_of_labeling (hζ.symm ▸ cycle12_int_lab)).trans (by decide)) ?_
  have : Nonempty (Fin 12) := ⟨0⟩
  have h19 : 19 ≤ ispum (SimpleGraph.cycleGraph 12) := by
    have h := ispum_ge_degree_bound (SimpleGraph.cycleGraph 12)
      (cycleGraph_not_isIsolated (by decide))
    rw [card_cycleGraph_verts, cycleGraph_maxDegree (by decide)] at h; exact h
  by_contra hlt
  obtain ⟨L₀, ⟨e₀⟩, hr₀⟩ := exists_ispum_labeling (SimpleGraph.cycleGraph 12)
  have hL₀ : L₀.Nonempty := ⟨(e₀ (Sum.inl 0)).1, (e₀ (Sum.inl 0)).2⟩
  wlog hdom : -L₀.min' hL₀ ≥ L₀.max' hL₀ generalizing L₀ e₀
  · have hneg_iso := Classical.choice (inducedSumGraph_image_neg_iso L₀)
    have hLn : (L₀.image (-·)).Nonempty := ⟨_, mem_image_of_mem _ (L₀.max'_mem hL₀)⟩
    obtain ⟨hmn, hmx⟩ := neg_finset_min_max hL₀
    exact this (L₀.image (-·)) (by rw [labelRange_neg]; exact hr₀) (e₀.trans hneg_iso) hLn
      (by rw [hmn, hmx]; omega)
  let e : addIsolated (SimpleGraph.cycleGraph 12) 0 ≃g inducedSumGraph L₀ := hζ ▸ e₀
  have hnot_all_pos : ∀ {L : Finset ℤ} (hL : L.Nonempty),
      addIsolated (SimpleGraph.cycleGraph 12) 0 ≃g inducedSumGraph L → ¬ IsPositiveLabels L := by
    intro L hL eL hp
    have hiso := isIsolated_max_inducedSumGraph hL hp
    obtain ⟨u, hu⟩ := eL.surjective ⟨L.max' hL, L.max'_mem hL⟩
    rcases u with v | j
    · rw [← hu] at hiso
      exact cycleGraph_not_isIsolated (by decide) v fun w hw ↦
        hiso (eL (Sum.inl w)) (eL.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hw))
    · exact j.elim0
  have hmin_neg : L₀.min' hL₀ < 0 := by
    by_contra hge
    exact hnot_all_pos hL₀ e fun x hx ↦ by
      have hz0 := not_zero_mem_of_maxDegree_le_two (by decide)
        (fun v ↦ (cycleGraph_degree (by decide) v).le) e
      have := L₀.min'_le x hx
      by_cases hx0 : x = 0
      · subst hx0; exact absurd hx hz0
      · omega
  have hmax_pos : 0 < L₀.max' hL₀ := by
    by_contra hle
    have hneg_iso := Classical.choice (inducedSumGraph_image_neg_iso L₀)
    have hLn : (L₀.image (-·)).Nonempty := ⟨_, mem_image_of_mem _ (L₀.min'_mem hL₀)⟩
    exact hnot_all_pos hLn (e.trans hneg_iso) fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hz0 := not_zero_mem_of_maxDegree_le_two (by decide)
        (fun v ↦ (cycleGraph_degree (by decide) v).le) e
      have := L₀.le_max' x hx
      by_cases hx0 : x = 0
      · subst hx0; exact absurd hx hz0
      · omega
  obtain ⟨r, hr_def⟩ : ∃ r, labelRange L₀ = r := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z, (-L₀.min' hL₀).toNat = z := ⟨_, rfl⟩
  have hz_eq : L₀.min' hL₀ = -(z : ℤ) := by omega
  have hmax_eq : L₀.max' hL₀ = (r : ℤ) - z := by
    have := intCast_labelRange hL₀; rw [hr_def] at this; omega
  have hz_ub : z ≤ r - 2 := by
    by_contra hgt
    have hmax1 : L₀.max' hL₀ = 1 := by omega
    obtain ⟨u₀, hu₀⟩ := e.surjective ⟨L₀.min' hL₀, L₀.min'_mem hL₀⟩
    rcases u₀ with v | j
    swap; · exact j.elim0
    have hdeg : 1 < ((SimpleGraph.cycleGraph 12).neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, cycleGraph_degree (by decide) v]; decide
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hdeg
    have hadj : ∀ {w}, w ∈ (SimpleGraph.cycleGraph 12).neighborFinset v →
        L₀.min' hL₀ + (e (Sum.inl w)).1 ∈ L₀ := fun hw ↦ by
      have ha := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr
        (((SimpleGraph.cycleGraph 12).mem_neighborFinset v _).mp hw))
      rw [inducedSumGraph_adj, hu₀] at ha; exact ha.2
    have h1 := L₀.min'_le _ (hadj hw₁); have h2 := L₀.min'_le _ (hadj hw₂)
    have hle1 := L₀.le_max' _ (e (Sum.inl w₁)).2; have hle2 := L₀.le_max' _ (e (Sum.inl w₂)).2
    have hne' : (e (Sum.inl w₁)).1 ≠ (e (Sum.inl w₂)).1 :=
      fun h ↦ hne (Sum.inl.inj (e.injective (Subtype.ext h)))
    have hsum_ne : L₀.min' hL₀ + (e (Sum.inl w₁)).1 ≠ L₀.min' hL₀ + (e (Sum.inl w₂)).1 := by
      omega
    have hz0 := not_zero_mem_of_maxDegree_le_two (by decide)
      (fun v ↦ (cycleGraph_degree (by decide) v).le) e
    have hne0_1 : (e (Sum.inl w₁)).1 ≠ 0 := fun h ↦ hz0 (h ▸ (e (Sum.inl w₁)).2)
    have hne0_2 : (e (Sum.inl w₂)).1 ≠ 0 := fun h ↦ hz0 (h ▸ (e (Sum.inl w₂)).2)
    have he1_pos : 0 < (e (Sum.inl w₁)).1 := by omega
    have he2_pos : 0 < (e (Sum.inl w₂)).1 := by omega
    omega
  have hchk := cycle12CheckR_true_of_labeling e hL₀ r z hz_eq hmax_eq (by omega)
    (by rw [hr_def] at hr₀; omega)
  have h2z : r ≤ 2 * z := by omega
  have hr_cases : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 := by
    rw [hr_def] at hr₀; omega
  have hfalse : cycle12CheckR r z = false := by
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkZRange_false cycle12_check_r19 (by omega) (by omega)
    · exact checkZRange_false cycle12_check_r20 (by omega) (by omega)
    · by_cases hz16 : z < 16
      · exact checkZRange_false cycle12_check_r21a (by omega) hz16
      · exact checkZRange_false cycle12_check_r21b (by omega) (by omega)
    · rcases (by omega : z = 11 ∨ (12 ≤ z ∧ z < 16) ∨ (16 ≤ z ∧ z < 21)) with
          rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact checkZRange_false cycle12_check_r22a1 (by omega) (by omega)
      · exact checkZRange_false cycle12_check_r22a2 h1 h2
      · exact checkZRange_false cycle12_check_r22b h1 h2
    · rcases (by omega : z = 12 ∨ z = 13 ∨ (14 ≤ z ∧ z < 17) ∨ (17 ≤ z ∧ z < 22)) with
          rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv19 : v1 < 19
        · exact checkV1Range_false cycle12_check_r23_z12a hv1 hv19
        · exact checkV1Range_false cycle12_check_r23_z12b (by omega) (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv19 : v1 < 19
        · exact checkV1Range_false cycle12_check_r23_z13a hv1 hv19
        · exact checkV1Range_false cycle12_check_r23_z13b (by omega) (by omega)
      · exact checkZRange_false cycle12_check_r23a h1 h2
      · exact checkZRange_false cycle12_check_r23b h1 h2
    · rcases (by omega : z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18 ∨ z = 19 ∨
          (20 ≤ z ∧ z < 23)) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        rcases (by omega : v1 < 16 ∨ (16 ≤ v1 ∧ v1 < 19) ∨ (19 ≤ v1 ∧ v1 < 22) ∨ 22 ≤ v1) with
            h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | h
        · exact checkV1Range_false cycle12_check_r24_z12a hv1 h
        · exact checkV1Range_false cycle12_check_r24_z12b ha hb
        · exact checkV1Range_false cycle12_check_r24_z12c ha hb
        · exact checkV1Range_false cycle12_check_r24_z12d h (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        rcases (by omega : v1 < 18 ∨ (18 ≤ v1 ∧ v1 < 22) ∨ 22 ≤ v1) with h | ⟨ha, hb⟩ | h
        · exact checkV1Range_false cycle12_check_r24_z13a hv1 h
        · exact checkV1Range_false cycle12_check_r24_z13b ha hb
        · exact checkV1Range_false cycle12_check_r24_z13c h (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv20 : v1 < 20
        · exact checkV1Range_false cycle12_check_r24_z14a hv1 hv20
        · exact checkV1Range_false cycle12_check_r24_z14b (by omega) (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv21 : v1 < 21
        · exact checkV1Range_false cycle12_check_r24_z15a hv1 hv21
        · exact checkV1Range_false cycle12_check_r24_z15b (by omega) (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv21 : v1 < 21
        · exact checkV1Range_false cycle12_check_r24_z16a hv1 hv21
        · exact checkV1Range_false cycle12_check_r24_z16b (by omega) (by omega)
      · refine checkR_false_of_forall (by decide) fun v1 hv1 hv2 ↦ ?_
        by_cases hv22 : v1 < 22
        · exact checkV1Range_false cycle12_check_r24_z17a hv1 hv22
        · exact checkV1Range_false cycle12_check_r24_z17b (by omega) (by omega)
      · exact cycle12_check_r24_z18
      · exact cycle12_check_r24_z19
      · exact checkZRange_false cycle12_check_r24_hi h1 h2
  rw [hchk] at hfalse; cases hfalse

end Papers.arxiv_2107_09025
