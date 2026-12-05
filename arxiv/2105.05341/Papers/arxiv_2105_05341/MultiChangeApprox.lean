module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultiChangeSetup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment Approximation for Multi-Cut Reconstructed Parameters

This module formalizes deterministic segmentwise concentration transfer for
`reconstructedParamVec` (used in Theorem 2, Section 3.4) of Wang and Hsieh (2021),
*An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05341.abs_reconstructedParamVec_sub_le`: uniform interior approximation
  bound `|reconstructedParamVec E (seqDetectedCuts C τHatSeq) N t j - p j m| ≤ δ + 2 * M / L_min`
  away from `M`-neighborhoods of `τStar`.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Segment approximation of `\hat{r}_t^{(j)}` for Theorem 2 (lines 334–367):
  `abs_reconstructedParamVec_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Set
open scoped BigOperators

namespace Papers.arxiv_2105_05341

private lemma exists_unique_segment_of_mem_Ioc {k N : ℕ} (τStar : Fin (k + 2) → ℕ)
    (hτStar_zero : τStar 0 = 0) (hτStar_last : τStar (Fin.last (k + 1)) = N)
    (hτStar_mono : Monotone τStar) {s : ℕ} (hs : s ∈ Finset.Ioc 0 N) :
    ∃! m : Fin (k + 1), s ∈ Finset.Ioc (τStar m.castSucc) (τStar m.succ) := by
  rw [Finset.mem_Ioc] at hs
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ s ≤ τStar i
  have hS_ne : S.Nonempty := ⟨Fin.last (k + 1), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hτStar_last ▸ hs.2⟩⟩
  set j := S.min' hS_ne
  have hj_mem : s ≤ τStar j := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  rcases eq_or_ne j 0 with hj0 | hj0
  · exfalso
    rw [hj0, hτStar_zero] at hj_mem
    omega
  · have hj_val_pos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj0
    let m : Fin (k + 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
    have hm_succ : m.succ = j := Fin.ext (by simp [m]; omega)
    have hm_cast_lt : m.castSucc < j := Fin.lt_def.mpr (by change m.1 < j.1; dsimp [m]; omega)
    have hm_cast_not : ¬ (s ≤ τStar m.castSucc) := fun hle ↦
      not_lt_of_ge (S.min'_le m.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
        hm_cast_lt
    refine ⟨m, Finset.mem_Ioc.mpr ⟨by omega, hm_succ ▸ hj_mem⟩, fun m' hm' ↦ ?_⟩
    dsimp only at hm'
    rw [Finset.mem_Ioc] at hm'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : τStar m'.succ ≤ τStar m.castSucc :=
        hτStar_mono (Fin.le_def.mpr (by simpa using Fin.lt_def.mp hlt))
      have hm'_1 : τStar m'.castSucc < s := hm'.1
      have hm'_2 : s ≤ τStar m'.succ := hm'.2
      omega
    · have hle : τStar m.succ ≤ τStar m'.castSucc :=
        hτStar_mono (Fin.le_def.mpr (by simpa using Fin.lt_def.mp hgt))
      rw [hm_succ] at hle
      have hm'_1 : τStar m'.castSucc < s := hm'.1
      have hm'_2 : s ≤ τStar m'.succ := hm'.2
      omega

private lemma chain_eq_of_forall_succ_eq {V k : ℕ} (p : Fin V → Fin (k + 1) → ℝ)
    (j : Fin V) (lo hi : ℕ) (hhi : hi ≤ k + 1)
    (heq : ∀ i : Fin k, lo ≤ i.1 → i.1 + 1 < hi → p j i.castSucc = p j i.succ)
    {m₁ m₂ : Fin (k + 1)} (hm₁ : lo ≤ m₁.1 ∧ m₁.1 < hi) (hm₂ : lo ≤ m₂.1 ∧ m₂.1 < hi) :
    p j m₁ = p j m₂ := by
  wlog hle : m₁.1 ≤ m₂.1 generalizing m₁ m₂
  · exact (this hm₂ hm₁ (by omega)).symm
  have h_ind : ∀ n : ℕ, m₁.1 ≤ n → ∀ hn : n < hi, p j m₁ = p j ⟨n, by omega⟩ := by
    intro n hn_ge
    induction n, hn_ge using Nat.le_induction with
    | base =>
        intro _
        have : m₁ = ⟨m₁.1, by omega⟩ := Fin.ext rfl
        rw [← this]
    | succ n hle_n ih =>
        intro hn_lt
        have hn_lt' : n < hi := by omega
        have hprev := ih hn_lt'
        have hn_k : n < k := by omega
        let i_step : Fin k := ⟨n, hn_k⟩
        have h1 : (⟨n, by omega⟩ : Fin (k + 1)) = i_step.castSucc := Fin.ext rfl
        have h2 : (⟨n + 1, by omega⟩ : Fin (k + 1)) = i_step.succ := Fin.ext rfl
        have hstep_eq : p j i_step.castSucc = p j i_step.succ :=
          heq i_step (by simp [i_step]; omega) (by simp [i_step]; omega)
        have hstep : p j ⟨n, by omega⟩ = p j ⟨n + 1, by omega⟩ := by
          rw [← h1, ← h2] at hstep_eq
          exact hstep_eq
        exact hprev.trans hstep
  have hres := h_ind m₂.1 hle hm₂.2
  have hm₂_eq : (⟨m₂.1, by omega⟩ : Fin (k + 1)) = m₂ := Fin.ext rfl
  rwa [hm₂_eq] at hres

private lemma nat_sub_le_of_natAbs_sub_le {x y M : ℕ}
    (h : Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ M) : x - y ≤ M ∧ y - x ≤ M := by omega

private lemma nat_sub_ge_of_close {a b u v L M : ℕ}
    (hau : a - u ≤ M) (hvb : v - b ≤ M) (huv : L + 2 * M ≤ v - u) : L ≤ b - a := by omega

private lemma nat_lt_of_add_lt_sub {x y z w M₁ M₂ : ℕ}
    (hx : x ≤ y + M₁) (hz : w - M₂ ≤ z) (hadj : y + M₁ < w - M₂) : x < z := by omega

/-- **Deterministic segment approximation for `reconstructedParamVec`**: under non-overlapping
sequence-specific cut deviations bounded by `M` and uniform interval empirical mean concentration
`δ` on intervals of length `≥ L_min`, `reconstructedParamVec` approximates `p j m` within
`δ + 2 * M / L_min` on `(τStar m.castSucc + M, τStar m.succ - M]`. -/
theorem abs_reconstructedParamVec_sub_le {k V N : ℕ} (hk : 1 ≤ k)
    (τStar : Fin (k + 2) → ℕ) (hτStar_zero : τStar 0 = 0)
    (hτStar_last : τStar (Fin.last (k + 1)) = N) (hτStar_mono : StrictMono τStar)
    (p : Fin V → Fin (k + 1) → ℝ) (hp : ∀ j m, p j m ∈ Set.Icc (0 : ℝ) 1)
    (C : Fin k → Finset (Fin V))
    (hC_iff : ∀ (i : Fin k) (j : Fin V), j ∈ C i ↔ p j i.castSucc ≠ p j i.succ)
    (E : Fin V → ℕ → ℕ) (τHatSeq : Fin V → Fin k → ℕ)
    (hNonOverlap :
      seqCutMaxDev C τHatSeq τStar ⟨0, hk⟩ < τStar ⟨1, by omega⟩ ∧
      (∀ (i : Fin k) (hi : i.1 + 1 < k),
        seqCutMaxDev C τHatSeq τStar i + seqCutMaxDev C τHatSeq τStar ⟨i.1 + 1, hi⟩ <
          τStar ⟨i.1 + 2, by omega⟩ - τStar i.succ.castSucc) ∧
      seqCutMaxDev C τHatSeq τStar ⟨k - 1, by omega⟩ < N - τStar ⟨k, by omega⟩)
    (M L_min : ℕ) (hL_pos : 0 < L_min)
    (hM_bound : ∀ i : Fin k, seqCutMaxDev C τHatSeq τStar i ≤ M)
    (hSegLen : ∀ m : Fin (k + 1), L_min + 2 * M ≤ τStar m.succ - τStar m.castSucc)
    (pTrue : Fin V → ℕ → ℝ)
    (hpTrue : ∀ (j : Fin V) (m : Fin (k + 1)) (s : ℕ),
      s ∈ Finset.Ioc (τStar m.castSucc) (τStar m.succ) → pTrue j s = p j m)
    (δ : ℝ)
    (hEmpConc : ∀ (j : Fin V) (a b : ℕ), a < b → b ≤ N → L_min ≤ b - a →
      |((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b,
        ((if E j s = 1 then (1 : ℝ) else 0) - pTrue j s)| ≤ δ) :
    ∀ (m : Fin (k + 1)) (j : Fin V) (t : ℕ),
      τStar m.castSucc + M < t → t ≤ τStar m.succ - M →
      |reconstructedParamVec E (seqDetectedCuts C τHatSeq) N t j - p j m| ≤
        δ + (2 * (M : ℝ)) / (L_min : ℝ) := by
  intro m j t ht1 ht2
  let τ' : Fin k → ℕ := fun i ↦ τStar i.succ.castSucc
  let ζ : Fin k → ℕ := seqCutMaxDev C τHatSeq τStar
  have hτ'_mono : Monotone τ' := fun i₁ i₂ hij ↦
    hτStar_mono.monotone (Fin.le_def.mpr (by simp [Fin.le_def.mp hij]))
  have h0_no : ζ ⟨0, hk⟩ < τ' ⟨0, hk⟩ := hNonOverlap.1
  have hstep_no : ∀ (i : Fin k) (hi : i.1 + 1 < k),
      ζ i + ζ ⟨i.1 + 1, hi⟩ < τ' ⟨i.1 + 1, hi⟩ - τ' i :=
    fun i hi ↦ hNonOverlap.2.1 i hi
  have hlast_no : ζ ⟨k - 1, by omega⟩ < N - τ' ⟨k - 1, by omega⟩ := by
    have hτk : (⟨k, by omega⟩ : Fin (k + 2)) = (⟨k - 1, by omega⟩ : Fin k).succ.castSucc :=
      Fin.ext (by simp; omega)
    have h1 := hNonOverlap.2.2
    rw [hτk] at h1
    exact h1
  have hcut_bnd : ∀ (i : Fin k), j ∈ C i →
      τ' i - ζ i ≤ τHatSeq j i ∧ τHatSeq j i ≤ τ' i + ζ i := by
    intro i hj
    have h1 := nat_sub_le_of_natAbs_sub_le (natAbs_sub_le_seqCutMaxDev C τHatSeq τStar hj)
    dsimp only [τ', ζ] at h1 ⊢
    exact ⟨by omega, by omega⟩
  have hcut_adj : ∀ (i₁ i₂ : Fin k), i₁ < i₂ → τ' i₁ + ζ i₁ < τ' i₂ - ζ i₂ := by
    intro i₁ i₂ hij
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hsucc | hlt2
    · have hi₁_lt : i₁.1 + 1 < k := by omega
      have hi₂_eq : i₂ = ⟨i₁.1 + 1, hi₁_lt⟩ := Fin.ext hsucc.symm
      have h1 := hstep_no i₁ hi₁_lt
      rw [← hi₂_eq] at h1
      omega
    · have hi₁_lt : i₁.1 + 1 < k := by omega
      have hi₂'_lt : (i₂.1 - 1) + 1 < k := by omega
      have hi₂'_succ : (⟨(i₂.1 - 1) + 1, hi₂'_lt⟩ : Fin k) = i₂ := Fin.ext (by dsimp; omega)
      have h1 := hstep_no i₁ hi₁_lt
      have h2 := hstep_no ⟨i₂.1 - 1, by omega⟩ hi₂'_lt
      rw [hi₂'_succ] at h2
      have hmid : τ' ⟨i₁.1 + 1, hi₁_lt⟩ ≤ τ' ⟨i₂.1 - 1, by omega⟩ :=
        hτ'_mono (Fin.le_def.mpr (by dsimp; omega))
      have ha1 : τ' i₁ + ζ i₁ < τ' ⟨i₁.1 + 1, hi₁_lt⟩ - ζ ⟨i₁.1 + 1, hi₁_lt⟩ :=
        Nat.lt_sub_of_add_lt (by omega)
      have ha2 : τ' ⟨i₂.1 - 1, by omega⟩ + ζ ⟨i₂.1 - 1, by omega⟩ < τ' i₂ - ζ i₂ :=
        Nat.lt_sub_of_add_lt (by omega)
      exact lt_of_lt_of_le ha1 (le_trans (Nat.sub_le _ _) (le_trans hmid
        (le_trans (Nat.le_add_right _ _) ha2.le)))
  have hcut_pos : ∀ (i : Fin k), j ∈ C i → 0 < τHatSeq j i ∧ τHatSeq j i < N := by
    intro i hj
    obtain ⟨hlo, hhi⟩ := hcut_bnd i hj
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi_eq : i = ⟨0, hk⟩ := Fin.ext hi0
        rw [hi_eq] at hlo ⊢
        omega
      · have hadj := hcut_adj ⟨0, hk⟩ i (Fin.lt_def.mpr hipos)
        have hpos0 : 0 < τ' ⟨0, hk⟩ + ζ ⟨0, hk⟩ := by omega
        exact lt_of_lt_of_le (lt_trans hpos0 hadj) hlo
    · by_cases hik : i.1 = k - 1
      · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik
        rw [hi_eq] at hhi ⊢
        omega
      · have hilt : i.1 < k - 1 := by have := i.isLt; omega
        have hadj := hcut_adj i ⟨k - 1, by omega⟩ (Fin.lt_def.mpr hilt)
        have hlt_sub : τ' ⟨k - 1, by omega⟩ - ζ ⟨k - 1, by omega⟩ < N := by omega
        exact lt_trans (lt_of_le_of_lt hhi hadj) hlt_sub
  have hN_pos : 0 < N := by
    have h0 := hSegLen m
    have hlt : τStar m.castSucc < τStar m.succ := hτStar_mono (Fin.lt_def.mpr (by simp))
    have hleN : τStar m.succ ≤ N := hτStar_last ▸ hτStar_mono.monotone (Fin.le_last _)
    omega
  have ht_mem : t ∈ Finset.Ioc 0 N := by
    rw [Finset.mem_Ioc]
    have h0le : 0 ≤ τStar m.castSucc := hτStar_zero ▸ hτStar_mono.monotone (Fin.zero_le _)
    have hleN : τStar m.succ ≤ N := hτStar_last ▸ hτStar_mono.monotone (Fin.le_last _)
    omega
  obtain ⟨⟨a, b⟩, hab_mem, ht_ab⟩ :=
    exists_mem_segmentIntervals_of_mem_Ioc (seqDetectedCuts C τHatSeq j) ht_mem
  rw [Finset.mem_Ioc] at ht_ab
  rw [reconstructedParamVec_apply,
    piecewiseSegmentMean_eq_of_mem hab_mem (Finset.mem_Ioc.mpr ht_ab)]
  have hend := segmentIntervals_endpoints hab_mem
  have hex_left : ∃ idx₁ : Fin (k + 2), idx₁.1 ≤ m.1 ∧
      (a - τStar idx₁ ≤ M ∧ τStar idx₁ - a ≤ M) ∧
      ((a = 0 ∧ idx₁.1 = 0) ∨ ∃ i₁ : Fin k, idx₁.1 = i₁.1 + 1 ∧ j ∈ C i₁ ∧ τHatSeq j i₁ = a) := by
    rcases hend.1 with rfl | hca
    · exact ⟨0, Nat.zero_le _, by simp [hτStar_zero], Or.inl ⟨rfl, rfl⟩⟩
    · rw [mem_canonicalCuts, mem_seqDetectedCuts] at hca
      obtain ⟨⟨i₁, hi₁_mem, ha_eq⟩, _, _⟩ := hca
      have hi₁_lt_m : i₁.1 < m.1 := by
        by_contra hge
        push Not at hge
        have hτ_le : τStar m.succ ≤ τ' i₁ :=
          hτStar_mono.monotone (Fin.le_def.mpr (by simp; omega))
        have hlo := (hcut_bnd i₁ hi₁_mem).1
        have hζM : ζ i₁ ≤ M := hM_bound i₁
        omega
      have hna := nat_sub_le_of_natAbs_sub_le
        (ha_eq ▸ (natAbs_sub_le_seqCutMaxDev C τHatSeq τStar hi₁_mem).trans (hM_bound i₁))
      exact ⟨i₁.succ.castSucc, by simp; omega, hna, Or.inr ⟨i₁, rfl, hi₁_mem, ha_eq⟩⟩
  have hex_right : ∃ idx₂ : Fin (k + 2), m.1 + 1 ≤ idx₂.1 ∧
      (b - τStar idx₂ ≤ M ∧ τStar idx₂ - b ≤ M) ∧
      ((b = N ∧ idx₂.1 = k + 1) ∨
        ∃ i₂ : Fin k, idx₂.1 = i₂.1 + 1 ∧ j ∈ C i₂ ∧ τHatSeq j i₂ = b) := by
    rcases hend.2 with rfl | hcb
    · exact ⟨Fin.last (k + 1), by simp; omega, by simp [hτStar_last], Or.inl ⟨rfl, by simp⟩⟩
    · rw [mem_canonicalCuts, mem_seqDetectedCuts] at hcb
      obtain ⟨⟨i₂, hi₂_mem, hb_eq⟩, _, _⟩ := hcb
      have hm_le_i₂ : m.1 ≤ i₂.1 := by
        by_contra hlt
        push Not at hlt
        have hτ_le : τ' i₂ ≤ τStar m.castSucc :=
          hτStar_mono.monotone (Fin.le_def.mpr (by simp; omega))
        have hhi := (hcut_bnd i₂ hi₂_mem).2
        have hζM : ζ i₂ ≤ M := hM_bound i₂
        omega
      have hnb := nat_sub_le_of_natAbs_sub_le
        (hb_eq ▸ (natAbs_sub_le_seqCutMaxDev C τHatSeq τStar hi₂_mem).trans (hM_bound i₂))
      exact ⟨i₂.succ.castSucc, by simp; omega, hnb, Or.inr ⟨i₂, rfl, hi₂_mem, hb_eq⟩⟩
  obtain ⟨idx₁, hidx₁_le, ⟨ha_sub_τ, hτ_sub_a⟩, hidx₁_src⟩ := hex_left
  obtain ⟨idx₂, hidx₂_ge, ⟨hb_sub_τ, hτ_sub_b⟩, hidx₂_src⟩ := hex_right
  have hτ_diff_ge : L_min + 2 * M ≤ τStar idx₂ - τStar idx₁ := by
    let m_sub : Fin (k + 1) := ⟨idx₁.1, by omega⟩
    have hm_sub_cast : m_sub.castSucc = idx₁ := Fin.ext rfl
    have hm_sub_succ_le : m_sub.succ ≤ idx₂ := Fin.le_def.mpr (by simp [m_sub]; omega)
    have h1 := hSegLen m_sub
    have h2 : τStar m_sub.succ ≤ τStar idx₂ := hτStar_mono.monotone hm_sub_succ_le
    rw [hm_sub_cast] at h1
    omega
  have hab_lt : a < b := segmentIntervals_lt hab_mem
  have hba_ge : L_min ≤ b - a := nat_sub_ge_of_close ha_sub_τ hτ_sub_b hτ_diff_ge
  have hb_le_N : b ≤ N := by
    rcases hend.2 with rfl | hcb
    · exact le_rfl
    · exact le_of_lt (mem_canonicalCuts.mp hcb).2.2
  have hnot_mem_C : ∀ i : Fin k, idx₁.1 ≤ i.1 → i.1 + 1 < idx₂.1 → j ∉ C i := by
    intro i hi_lo hi_hi hjC
    have ha_lt_cut : a < τHatSeq j i := by
      rcases hidx₁_src with ⟨ha0, _⟩ | ⟨i₁, hi₁_eq, hi₁C, ha_eq⟩
      · rw [ha0]; exact (hcut_pos i hjC).1
      · have hi₁_lt_i : i₁ < i := Fin.lt_def.mpr (by omega)
        exact ha_eq ▸ nat_lt_of_add_lt_sub (hcut_bnd i₁ hi₁C).2 (hcut_bnd i hjC).1
          (hcut_adj i₁ i hi₁_lt_i)
    have hcut_lt_b : τHatSeq j i < b := by
      rcases hidx₂_src with ⟨hbN, _⟩ | ⟨i₂, hi₂_eq, hi₂C, hb_eq⟩
      · rw [hbN]; exact (hcut_pos i hjC).2
      · have hi_lt_i₂ : i < i₂ := Fin.lt_def.mpr (by omega)
        exact hb_eq ▸ nat_lt_of_add_lt_sub (hcut_bnd i hjC).2 (hcut_bnd i₂ hi₂C).1
          (hcut_adj i i₂ hi_lt_i₂)
    have hcan : τHatSeq j i ∈ canonicalCuts N (seqDetectedCuts C τHatSeq j) :=
      mem_canonicalCuts.mpr ⟨(mem_seqDetectedCuts C τHatSeq j _).mpr ⟨i, hjC, rfl⟩,
        hcut_pos i hjC⟩
    let pts : List ℕ := 0 :: canonicalCuts N (seqDetectedCuts C τHatSeq j) ++ [N]
    have hpts_pair : pts.Pairwise (· < ·) := by
      have happ : (canonicalCuts N (seqDetectedCuts C τHatSeq j) ++ [N]).Pairwise (· < ·) :=
        List.pairwise_append.mpr ⟨canonicalCuts_pairwise_lt _ _, List.pairwise_singleton _ _,
          fun x hx y hy ↦ by
            rw [List.mem_singleton] at hy; subst hy; exact (mem_canonicalCuts.mp hx).2.2⟩
      dsimp only [pts]
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, happ⟩
      rcases List.mem_append.mp hy with hy_cs | hy_N
      · exact (mem_canonicalCuts.mp hy_cs).2.1
      · rw [List.mem_singleton] at hy_N; subst hy_N; exact hN_pos
    have hab_zip : (a, b) ∈ pts.zip pts.tail := by
      rw [segmentIntervals_def] at hab_mem
      split_ifs at hab_mem with h0
      · omega
      · exact hab_mem
    obtain ⟨n, hn_len, hnab⟩ := List.mem_iff_getElem.mp hab_zip
    have hn_pts : n + 1 < pts.length := by
      rw [List.length_zip, List.length_tail] at hn_len
      omega
    have ha_eq : pts[n] = a := by
      have := congrArg Prod.fst hnab
      simpa [List.getElem_zip] using this
    have hb_eq : pts[n + 1] = b := by
      have := congrArg Prod.snd hnab
      simpa [List.getElem_zip, List.getElem_tail] using this
    have hx_pts : τHatSeq j i ∈ pts :=
      List.mem_cons_of_mem 0 (List.mem_append_left [N] hcan)
    obtain ⟨m_idx, hm_len, hmx⟩ := List.mem_iff_getElem.mp hx_pts
    rcases lt_trichotomy m_idx n with hlt | rfl | hgt
    · have hlt_val : pts[m_idx] < pts[n] :=
        (List.pairwise_iff_getElem.mp hpts_pair) m_idx n hm_len (by omega) hlt
      omega
    · omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
      · have heq_val : pts[n + 1] = pts[m_idx] := by congr 1
        omega
      · have hlt_val : pts[n + 1] < pts[m_idx] :=
          (List.pairwise_iff_getElem.mp hpts_pair) (n + 1) m_idx hn_pts hm_len hgt2
        omega
  have hp_eq : ∀ m' : Fin (k + 1), idx₁.1 ≤ m'.1 → m'.1 < idx₂.1 → p j m' = p j m := by
    intro m' hm'_lo hm'_hi
    refine chain_eq_of_forall_succ_eq p j idx₁.1 idx₂.1 (by omega)
      (fun i hi1 hi2 ↦ by
        by_contra hne
        exact hnot_mem_C i hi1 hi2 ((hC_iff i j).mpr hne))
      ⟨hm'_lo, hm'_hi⟩ ⟨hidx₁_le, by omega⟩
  have hconc := hEmpConc j a b hab_lt hb_le_N hba_ge
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_split : segmentEmpiricalMean (E j) a b - p j m =
      (((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b,
        ((if E j s = 1 then (1 : ℝ) else 0) - pTrue j s)) +
      (((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b, (pTrue j s - p j m)) := by
    rw [segmentEmpiricalMean_def, div_eq_inv_mul]
    have hp_const : p j m = ((b - a : ℕ) : ℝ)⁻¹ * ∑ _s ∈ Finset.Ioc a b, p j m := by
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hba_pos.ne', one_mul]
    conv_lhs =>
      arg 2
      rw [hp_const]
    rw [← mul_sub, ← mul_add]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hp_diff_bound : |((b - a : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ioc a b, (pTrue j s - p j m)| ≤
      (2 * (M : ℝ)) / (L_min : ℝ) := by
    let sBad : Finset ℕ := Finset.Ioc a (τStar idx₁) ∪ Finset.Ioc (τStar idx₂) b
    have hzero_out : ∀ s ∈ Finset.Ioc a b, s ∉ sBad → pTrue j s - p j m = 0 := by
      intro s hs hs_not
      rw [Finset.mem_Ioc] at hs
      simp only [sBad, Finset.mem_union, Finset.mem_Ioc, not_or, not_and, not_le] at hs_not
      obtain ⟨m', hm'_mem, _⟩ := exists_unique_segment_of_mem_Ioc τStar hτStar_zero hτStar_last
        hτStar_mono.monotone (s := s) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rw [hpTrue j m' s hm'_mem]
      rw [Finset.mem_Ioc] at hm'_mem
      have hm'_lo : idx₁.1 ≤ m'.1 := by
        by_contra hlt
        push Not at hlt
        have hle : τStar m'.succ ≤ τStar idx₁ :=
          hτStar_mono.monotone (Fin.le_def.mpr (by simp; omega))
        have hs1 : τStar idx₁ < s := hs_not.1 hs.1
        omega
      have hm'_hi : m'.1 < idx₂.1 := by
        by_contra hge
        push Not at hge
        have hle : τStar idx₂ ≤ τStar m'.castSucc :=
          hτStar_mono.monotone (Fin.le_def.mpr (by simp; omega))
        have hs2 : s ≤ τStar idx₂ := by
          by_contra hs_gt
          push Not at hs_gt
          exact absurd hs.2 (not_le.mpr (hs_not.2 hs_gt))
        omega
      rw [hp_eq m' hm'_lo hm'_hi, sub_self]
    have hsum_eq : ∑ s ∈ Finset.Ioc a b, (pTrue j s - p j m) =
        ∑ s ∈ (Finset.Ioc a b).filter (· ∈ sBad), (pTrue j s - p j m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) (· ∈ sBad)
        (fun s ↦ pTrue j s - p j m)]
      have hdiff0 : ∑ s ∈ (Finset.Ioc a b).filter (fun x ↦ ¬ x ∈ sBad),
          (pTrue j s - p j m) = 0 :=
        Finset.sum_eq_zero fun s hs ↦
          hzero_out s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
      rw [hdiff0, add_zero]
    have hsBad_card : ((Finset.Ioc a b).filter (· ∈ sBad)).card ≤ 2 * M := by
      have hsub : (Finset.Ioc a b).filter (· ∈ sBad) ⊆ sBad :=
        fun _ hx ↦ (Finset.mem_filter.mp hx).2
      have hle2 : (τStar idx₁ - a) + (b - τStar idx₂) ≤ 2 * M := by omega
      calc ((Finset.Ioc a b).filter (· ∈ sBad)).card
          ≤ sBad.card := Finset.card_le_card hsub
        _ ≤ (Finset.Ioc a (τStar idx₁)).card + (Finset.Ioc (τStar idx₂) b).card :=
            Finset.card_union_le _ _
        _ = (τStar idx₁ - a) + (b - τStar idx₂) := by rw [Nat.card_Ioc, Nat.card_Ioc]
        _ ≤ 2 * M := hle2
    have hsum_abs : |∑ s ∈ Finset.Ioc a b, (pTrue j s - p j m)| ≤ 2 * (M : ℝ) := by
      rw [hsum_eq]
      calc |∑ s ∈ (Finset.Ioc a b).filter (· ∈ sBad), (pTrue j s - p j m)|
          ≤ ∑ s ∈ (Finset.Ioc a b).filter (· ∈ sBad), |pTrue j s - p j m| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ (Finset.Ioc a b).filter (· ∈ sBad), (1 : ℝ) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hs_ab := (Finset.mem_filter.mp hs).1
              rw [Finset.mem_Ioc] at hs_ab
              have hs_mem : s ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
              obtain ⟨m', hm'_mem, _⟩ := exists_unique_segment_of_mem_Ioc τStar hτStar_zero
                hτStar_last hτStar_mono.monotone hs_mem
              rw [hpTrue j m' s hm'_mem]
              have h1 := hp j m'
              have h2 := hp j m
              exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        _ = (((Finset.Ioc a b).filter (· ∈ sBad)).card : ℝ) := by simp
        _ ≤ 2 * (M : ℝ) := by exact_mod_cast hsBad_card
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hba_pos.le), ← div_eq_inv_mul]
    calc |∑ s ∈ Finset.Ioc a b, (pTrue j s - p j m)| / ((b - a : ℕ) : ℝ)
        ≤ (2 * (M : ℝ)) / ((b - a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsum_abs hba_pos.le
      _ ≤ (2 * (M : ℝ)) / (L_min : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hL_pos)
              (Nat.cast_le.mpr hba_ge)
  rw [hmean_split]
  exact (abs_add_le _ _).trans (add_le_add hconc hp_diff_bound)

end Papers.arxiv_2105_05341

end
