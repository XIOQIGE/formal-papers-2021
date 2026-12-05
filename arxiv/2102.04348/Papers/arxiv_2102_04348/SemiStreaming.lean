module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2102_04348.BipartiteMatching
public import Papers.arxiv_2102_04348.ReplacementStacks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Streaming Local-Ratio Algorithm (`\ref{streaming}`, `\ref{mainresult}`)

Formalizes Algorithm `\ref{ssmlr}` (`Papers.arxiv_2102_04348.runLocalRatio` and
`Papers.arxiv_2102_04348.runLocalRatioTwo` with `α_thr > 1` and finite threshold `y = (y₀ : ℝ)`):
max-gain survival, deletion-loss and prefix memory bounds, Theorems `\ref{streaming}` and
`\ref{mainresult}` (`rk` and `[RankFinite]` `rank` forms plus `2 + ε'`), and Note 2
counterexamples / bipartite `2α` tightness.

## Main declarations

- `Papers.arxiv_2102_04348.gain_le_sum_mem_accepted`,
  `Papers.arxiv_2102_04348.semiStreaming_deletion_bound`,
  `Papers.arxiv_2102_04348.semiStreaming_two_deletion_bound`,
  `Papers.arxiv_2102_04348.semiStreaming_two_deletion_bound_eps`:
  max-gain survival (`1 ≤ y₀ ∨ 2 ≤ α_thr`) and `ε * (1 + ε)` deletion-loss bounds.
- `Papers.arxiv_2102_04348.semiStreaming_mem_card_le`,
  `Papers.arxiv_2102_04348.semiStreaming_mem_card_le_of_le`,
  `Papers.arxiv_2102_04348.semiStreaming_two_mem_card_le_prefix`: memory bounds at every prefix
  `L' <+: L`.
- `Papers.arxiv_2102_04348.streaming`, `Papers.arxiv_2102_04348.mainresult`,
  `Papers.arxiv_2102_04348.mainresult_eps`, `Papers.arxiv_2102_04348.streaming_rank`,
  `Papers.arxiv_2102_04348.mainresult_rank`,
  `Papers.arxiv_2102_04348.exists_mainresult_nontrivial_witness`: Theorems `\ref{streaming}`
  and `\ref{mainresult}` plus non-vacuity witness.
- `Papers.arxiv_2102_04348.erratum2_wMat_bound_counterexample`,
  `Papers.arxiv_2102_04348.erratum2_memory_bound_counterexample`,
  `Papers.arxiv_2102_04348.bipartite_two_alpha_tightness`: Note 2 counterexamples and
  bipartite `2α` tightness.

## Source correspondence

- `arxiv.tex`: Algorithm `\ref{ssmlr}` (lines 746–768),
  Lemma `\ref{streaming}` (686–712), Theorem `\ref{mainresult}` (714–720), and `2α` tightness
  (736–738).
- `submodular_extension.tex`: Lemma `\ref{submodular_lem4}`
  (114–119).

## Formalization notes

- **Note 1 (`arxiv.tex:386, 755`)**: Handled via `Papers.arxiv_2102_04348.thresholdWeight`
  (`⊤` on loops) and `Papers.arxiv_2102_04348.runLocalRatio_eq_empty_of_rk_eq_zero`.
- **Note 2 (`arxiv.tex:686–714`; `submodular_extension.tex:115`)**:
  1. `arxiv.tex:703` claims `w_i(f) < (1/ε) g(f)` whereas acceptance gives `w_i(f) < (1 + 1/ε)
     g(f)` (`Papers.arxiv_2102_04348.erratum2_wMat_bound_counterexample`), yielding deletion loss
     `≤ ε(1+ε) g(S)` and approximation `2(1+ε)(1 + ε(1+ε))`.
  2. `arxiv.tex:687, 706` gives unguarded `r₁ + r₂ + min r₁ r₂ * log_α (y / ε)`, which fails
     when `y₀ < ε` (`Papers.arxiv_2102_04348.erratum2_memory_bound_counterexample`) and omits
     `+ 1` from `α ^ (m - 1) < y₀ / (α - 1)`; the repaired term is
     `max 0 (1 + log (y₀/(α-1)) / log α)`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators
open Set Matroid

/-! ### 1. Max-Gain Survival and Deletion Loss Bound -/

section DeletionBound

variable {α : Type*}

private lemma finite_mem_list_semi (L : List α) : ({e | e ∈ L} : Set α).Finite := by
  classical
  exact List.coe_toFinset L ▸ L.toFinset.finite_toSet

private lemma exists_mem_gain_ge_of_one_le_y [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 ≤ α_thr) (hy₀ : 1 ≤ y₀)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    ∀ x ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted,
      ∃ m ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem,
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain x ≤
          (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain m := by
  induction L using List.reverseRecOn with
  | nil => intro x hx; simp at hx
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, _, heL⟩ := List.nodup_append.mp hNodup
    have hLE' : ∀ j, ∀ x ∈ L, x ∈ (M j).E := fun j x hx ↦ hLE j x (by simp [hx])
    have heL' : e ∉ L := fun h ↦ heL e h e (by simp) rfl
    have hinv₁ := runLocalRatio_invariant M w hα (y₀ : WithTop ℝ) hL_nodup hLE'
    have he_acc : e ∉ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted := fun h ↦ by
      have hs := hinv₁.accepted_subset_seen h
      rw [runLocalRatio_seen, List.mem_toFinset] at hs
      exact heL' hs
    set st₁ := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
    set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) (L ++ [e])
    have hst_eq : st = localRatioStep M w α_thr (y₀ : WithTop ℝ) st₁ e :=
      runLocalRatio_snoc M w α_thr (y₀ : WithTop ℝ) L e
    by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
    · have hinv := runLocalRatio_invariant M w hα (y₀ : WithTop ℝ) hNodup hLE
      have hacc_eq : st.accepted = insert e st₁.accepted :=
        hst_eq ▸ localRatioStep_accepted_of_accept hacc
      have hg_congr : ∀ x ∈ st₁.accepted, st.gain x = st₁.gain x := fun x hx ↦
        hst_eq ▸ localRatioStep_gain_of_ne M w α_thr (y₀ : WithTop ℝ) st₁
          (by rintro rfl; exact he_acc hx)
      let insMem : Finset α := insert e st₁.mem
      obtain ⟨m₀, hm₀_ins, hm₀_max⟩ :=
        insMem.exists_max_image st.gain (Finset.insert_nonempty e st₁.mem)
      have hm₀_acc : m₀ ∈ st.accepted :=
        hacc_eq ▸ Finset.insert_subset_insert e hinv₁.mem_subset_accepted hm₀_ins
      have hm₀_pos : 0 < st.gain m₀ := hinv.gain_pos m₀ hm₀_acc
      have hm₀_mem : m₀ ∈ st.mem := by
        rw [hst_eq, localRatioStep_mem_coe_iff_of_accept hacc]
        refine ⟨hm₀_ins, Or.inr fun z hz ↦ ?_⟩
        rw [← hst_eq]
        exact (hm₀_max z hz).trans (le_mul_of_one_le_left hm₀_pos.le hy₀)
      intro x hx; refine ⟨m₀, hm₀_mem, ?_⟩
      rcases Finset.mem_insert.mp (hacc_eq ▸ hx) with rfl | hx₁
      · exact hm₀_max x (Finset.mem_insert_self x st₁.mem)
      · obtain ⟨m₁, hm₁_mem, hm₁_le⟩ := ih hL_nodup hLE' x hx₁
        rw [← hg_congr x hx₁, ← hg_congr m₁ (hinv₁.mem_subset_accepted hm₁_mem)] at hm₁_le
        exact hm₁_le.trans (hm₀_max m₁ (Finset.mem_insert_of_mem hm₁_mem))
    · rw [hst_eq, localRatioStep_accepted_of_not_accept hacc,
        localRatioStep_mem_of_not_accept hacc, localRatioStep_gain_of_not_accept hacc]
      exact ih hL_nodup hLE'

private lemma exists_mem_gain_ge_of_two_le_alpha [DecidableEq α] {k : ℕ} [NeZero k]
    (M : Fin k → Matroid α) (w : α → ℝ) {α_thr : ℝ} (hα2 : 2 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    ∀ x ∈ (runLocalRatio M w α_thr y L).accepted,
      ∃ m ∈ (runLocalRatio M w α_thr y L).mem,
        (runLocalRatio M w α_thr y L).gain x ≤ (runLocalRatio M w α_thr y L).gain m := by
  have hα : 1 ≤ α_thr := by linarith
  have hα_pos : 0 < α_thr := by linarith
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  let i : Fin k := 0; have hstk := runStacks_invariant M w hα y i hNodup hLE
  set st := runLocalRatio M w α_thr y L
  intro x hx
  obtain ⟨stk, hstk_mem, hx_stk⟩ := List.mem_flatten.mp ((hstk.flattenMem x).mpr hx)
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hx_stk
  have hne : stk ≠ [] := hstk.nonempty stk hstk_mem
  let b : ℕ := stk.length - 1
  have hb : b < stk.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  let t : α := stk[b]
  have ht_last : t = stk.getLast hne := (List.getLast_eq_getElem hne).symm
  have ht_mem : t ∈ st.mem :=
    (hinv.basis_mem i).subset (ht_last ▸ hstk.getLastMem stk hstk_mem hne)
  refine ⟨t, ht_mem, ?_⟩
  rcases eq_or_lt_of_le (Nat.le_pred_of_lt ha) with rfl | hlt
  · exact le_rfl
  · have hgain_le_w : st.gain stk[a] ≤ st.wMat i stk[a] := by
      rw [← hstk.prefixSum stk hstk_mem a ha]
      exact Finset.single_le_sum (f := fun s : Fin (a + 1) ↦ st.gain stk[s.1])
        (fun s _ ↦ (hinv.gain_pos _ ((hstk.flattenMem _).mp
          (List.mem_flatten.mpr ⟨stk, hstk_mem, List.getElem_mem _⟩))).le)
        (Finset.mem_univ (⟨a, Nat.lt_succ_self a⟩ : Fin (a + 1)))
    have hw_pos : 0 < st.wMat i stk[a] :=
      runStacks_wMat_pos M w hα y i hNodup hLE hstk_mem ha
    have hpow_ge : α_thr ≤ α_thr ^ (b - a) := by
      have h1 : 1 ≤ b - a := Nat.sub_pos_of_lt (by simpa [b] using hlt)
      simpa only [pow_one] using pow_le_pow_right₀ hα h1
    have hgeom := runStacks_geom_growth_strict M w hα y i hNodup hLE hstk_mem hlt hb
    have hmul_t := hinv.mul_wMat_lt_gain t (hinv.mem_subset_accepted ht_mem) i
    have ht_w_pos : 0 < st.wMat i t := runStacks_wMat_pos M w hα y i hNodup hLE hstk_mem hb
    have hα_lt : α_thr * st.gain stk[a] < α_thr * st.gain t := calc
      α_thr * st.gain stk[a] ≤ α_thr * st.wMat i stk[a] :=
        mul_le_mul_of_nonneg_left hgain_le_w hα_pos.le
      _ ≤ α_thr ^ (b - a) * st.wMat i stk[a] := mul_le_mul_of_nonneg_right hpow_ge hw_pos.le
      _ < st.wMat i t := hgeom
      _ ≤ (α_thr - 1) * st.wMat i t := le_mul_of_one_le_left ht_w_pos.le (by linarith)
      _ < α_thr * st.gain t := hmul_t
    exact (lt_of_mul_lt_mul_left hα_lt hα_pos.le).le

/-- **Max-gain survival**: if `y = ⊤` or `y = (y₀ : WithTop ℝ)` with `1 ≤ y₀ ∨ 2 ≤ α_thr`, then
every accepted element has gain at most `∑ u ∈ st.mem, st.gain u`. -/
theorem gain_le_sum_mem_accepted [DecidableEq α] {k : ℕ} [NeZero k] (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    (hy : y = ⊤ ∨ ∃ y₀ : ℝ, y = (y₀ : WithTop ℝ) ∧ (1 ≤ y₀ ∨ 2 ≤ α_thr))
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    {x : α} (hx : x ∈ (runLocalRatio M w α_thr y L).accepted) :
    (runLocalRatio M w α_thr y L).gain x ≤
      ∑ u ∈ (runLocalRatio M w α_thr y L).mem, (runLocalRatio M w α_thr y L).gain u := by
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hex : ∃ m ∈ (runLocalRatio M w α_thr y L).mem,
      (runLocalRatio M w α_thr y L).gain x ≤ (runLocalRatio M w α_thr y L).gain m := by
    rcases hy with rfl | ⟨y₀, rfl, hy₀ | hα2⟩
    · exact ⟨x, (runLocalRatio_eq_y_top M w hα ⊤ hNodup hLE).2.2.1.symm ▸ hx, le_rfl⟩
    · exact exists_mem_gain_ge_of_one_le_y M w hα hy₀ hNodup hLE x hx
    · exact exists_mem_gain_ge_of_two_le_alpha M w hα2 _ hNodup hLE x hx
  obtain ⟨m, hm_mem, hm_le⟩ := hex
  exact hm_le.trans (Finset.single_le_sum
    (fun u hu ↦ (hinv.gain_pos u (hinv.mem_subset_accepted hu)).le) hm_mem)

private lemma exists_gain_gt_mul_of_mem_sdiff_mem [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    ∀ d ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted \
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem,
      ∃ z ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted,
        y₀ * (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain d <
          (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain z := by
  induction L using List.reverseRecOn with
  | nil => intro d hd; simp at hd
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, _, heL⟩ := List.nodup_append.mp hNodup
    have hLE' : ∀ j, ∀ x ∈ L, x ∈ (M j).E := fun j x hx ↦ hLE j x (by simp [hx])
    have heL' : e ∉ L := fun h ↦ heL e h e (by simp) rfl
    have hinv₁ := runLocalRatio_invariant M w hα (y₀ : WithTop ℝ) hL_nodup hLE'
    have he_acc : e ∉ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted := fun h ↦ by
      have hs := hinv₁.accepted_subset_seen h
      rw [runLocalRatio_seen, List.mem_toFinset] at hs
      exact heL' hs
    set st₁ := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
    set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) (L ++ [e])
    have hst_eq : st = localRatioStep M w α_thr (y₀ : WithTop ℝ) st₁ e :=
      runLocalRatio_snoc M w α_thr (y₀ : WithTop ℝ) L e
    by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
    · have hacc_eq : st.accepted = insert e st₁.accepted :=
        hst_eq ▸ localRatioStep_accepted_of_accept hacc
      have hg_congr : ∀ x ∈ st₁.accepted, st.gain x = st₁.gain x := fun x hx ↦
        hst_eq ▸ localRatioStep_gain_of_ne M w α_thr (y₀ : WithTop ℝ) st₁
          (by rintro rfl; exact he_acc hx)
      intro d hd; obtain ⟨hd_acc, hd_not_mem⟩ := Finset.mem_sdiff.mp hd
      by_cases hd_ins : d ∈ insert e st₁.mem
      · rw [hst_eq, localRatioStep_mem_coe_iff_of_accept hacc, not_and, not_or] at hd_not_mem
        have hnot_all := (hd_not_mem hd_ins).2; push Not at hnot_all
        obtain ⟨z, hz_ins, hz_lt⟩ := hnot_all
        exact ⟨z, hacc_eq ▸ Finset.insert_subset_insert e hinv₁.mem_subset_accepted hz_ins,
          hst_eq ▸ hz_lt⟩
      · have hne_d : d ≠ e := fun h ↦ hd_ins (h ▸ Finset.mem_insert_self d _)
        have hd_acc₁ := (Finset.mem_insert.mp (hacc_eq ▸ hd_acc)).resolve_left hne_d
        obtain ⟨z, hz_acc₁, hz_lt⟩ := ih hL_nodup hLE' d
          (Finset.mem_sdiff.mpr ⟨hd_acc₁, fun h ↦ hd_ins (Finset.mem_insert_of_mem h)⟩)
        refine ⟨z, hacc_eq ▸ Finset.mem_insert_of_mem hz_acc₁, ?_⟩
        rw [hg_congr d hd_acc₁, hg_congr z hz_acc₁]; exact hz_lt
    · rw [hst_eq, localRatioStep_accepted_of_not_accept hacc,
        localRatioStep_mem_of_not_accept hacc, localRatioStep_gain_of_not_accept hacc]
      exact ih hL_nodup hLE'

/-- **Semi-streaming deletion-loss bound**: for `1 < α_thr`, `0 < y₀` with `1 ≤ y₀ ∨ 2 ≤ α_thr`,
and any `i : Fin k`, the total gain of deleted elements `st.accepted \ st.mem` is at most
`((M i).rk {e | e ∈ L} : ℝ) * (α_thr / ((α_thr - 1) * y₀)) * ∑ x ∈ st.mem, st.gain x`. -/
theorem semiStreaming_deletion_bound [DecidableEq α] {k : ℕ} [NeZero k] (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy₀ : 0 < y₀) (hy_alt : 1 ≤ y₀ ∨ 2 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) (i : Fin k) :
    let st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
    ∑ x ∈ st.accepted \ st.mem, st.gain x ≤
      ((M i).rk {e | e ∈ L} : ℝ) * (α_thr / ((α_thr - 1) * y₀)) *
        ∑ x ∈ st.mem, st.gain x := by
  set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
  have hα_le : 1 ≤ α_thr := hα.le; have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
  have hinv := runLocalRatio_invariant M w hα_le (y₀ : WithTop ℝ) hNodup hLE
  have hstk := runStacks_invariant M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
  set stks := runStacks M w α_thr (y₀ : WithTop ℝ) i L
  have hmem_sum_nn : 0 ≤ ∑ x ∈ st.mem, st.gain x :=
    Finset.sum_nonneg fun x hx ↦ (hinv.gain_pos x (hinv.mem_subset_accepted hx)).le
  have hcoef_nn : 0 ≤ α_thr / ((α_thr - 1) * y₀) :=
    div_nonneg (zero_le_one.trans hα_le) (mul_pos hα1_pos hy₀).le
  have hstack_le : ∀ a : Fin stks.length,
      ∑ x ∈ (st.accepted \ st.mem) ∩ stks[a.1].toFinset, st.gain x ≤
        (α_thr / ((α_thr - 1) * y₀)) * ∑ x ∈ st.mem, st.gain x := fun a ↦ by
    set stk := stks[a.1]; set D_a := (st.accepted \ st.mem) ∩ stk.toFinset
    by_cases hne : D_a.Nonempty
    · let idxSet : Finset (Fin stk.length) := Finset.univ.filter fun s ↦ stk[s.1] ∈ D_a
      have hidx_ne : idxSet.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        have hx2 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx2
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      let sMax : Fin stk.length := idxSet.max' hidx_ne; let d : α := stk[sMax.1]
      have hd_sdiff : d ∈ st.accepted \ st.mem :=
        (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2).1
      have hD_sum_le := runStacks_sum_subset_le M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
        (List.getElem_mem a.2) Finset.inter_subset_right sMax.2 fun s hs ↦
        Finset.le_max' idxSet s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      have hw_d_lt : st.wMat i d < (α_thr / (α_thr - 1)) * st.gain d := by
        rw [div_mul_eq_mul_div, lt_div_iff₀' hα1_pos]
        exact hinv.mul_wMat_lt_gain d (Finset.mem_sdiff.mp hd_sdiff).1 i
      obtain ⟨z, hz_acc, hz_lt⟩ :=
        exists_gain_gt_mul_of_mem_sdiff_mem M w hα_le hNodup hLE d hd_sdiff
      have hd_lt_mem : st.gain d < (∑ x ∈ st.mem, st.gain x) / y₀ :=
        (lt_div_iff₀' hy₀).mpr (hz_lt.trans_le (gain_le_sum_mem_accepted M w hα_le (y₀ : WithTop ℝ)
          (Or.inr ⟨y₀, rfl, hy_alt⟩) hNodup hLE hz_acc))
      have hlt_calc : ∑ x ∈ D_a, st.gain x <
          (α_thr / ((α_thr - 1) * y₀)) * ∑ x ∈ st.mem, st.gain x := calc
        _ ≤ st.wMat i d := hD_sum_le
        _ < (α_thr / (α_thr - 1)) * st.gain d := hw_d_lt
        _ < (α_thr / (α_thr - 1)) * ((∑ x ∈ st.mem, st.gain x) / y₀) :=
            mul_lt_mul_of_pos_left hd_lt_mem (div_pos (by linarith) hα1_pos)
        _ = (α_thr / ((α_thr - 1) * y₀)) * ∑ x ∈ st.mem, st.gain x := by field_simp
      exact hlt_calc.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.sum_empty]
      exact mul_nonneg hcoef_nn hmem_sum_nn
  have hsum_stks : ∑ x ∈ st.accepted \ st.mem, st.gain x ≤
      (stks.length : ℝ) * ((α_thr / ((α_thr - 1) * y₀)) * ∑ x ∈ st.mem, st.gain x) := by
    rw [sum_subset_eq_sum_stacks hstk.flattenNodup Finset.sdiff_subset hstk.flattenMem st.gain]
    exact (Finset.sum_le_sum fun a _ ↦ hstack_le a).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hlen_le : (stks.length : ℝ) ≤ ((M i).rk {e | e ∈ L} : ℝ) := by
    exact_mod_cast (runStacks_length_eq M w hα_le (y₀ : WithTop ℝ) i hNodup hLE).symm ▸
      card_protectedSet_le_rk M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
  exact hsum_stks.trans <| (mul_le_mul_of_nonneg_right hlen_le
    (mul_nonneg hcoef_nn hmem_sum_nn)).trans_eq (by ring)

private lemma two_deletion_bound_of_ge [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy₀ : 0 < y₀) (hy_alt : 1 ≤ y₀ ∨ 2 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let st := runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L
    ∑ x ∈ st.accepted \ st.mem, st.gain x ≤
      (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) * (α_thr / ((α_thr - 1) * y₀)) *
        ∑ x ∈ st.mem, st.gain x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  let i : Fin 2 := if M₁.rk {e | e ∈ L} ≤ M₂.rk {e | e ∈ L} then 0 else 1
  have hmin : (M i).rk {e | e ∈ L} = min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) := by
    by_cases hle : M₁.rk {e | e ∈ L} ≤ M₂.rk {e | e ∈ L}
    · simp [i, M, twoMatroids_zero, hle]
    · have hlt : M₂.rk {e | e ∈ L} ≤ M₁.rk {e | e ∈ L} := le_of_not_ge hle
      simp [i, hle, M, twoMatroids_one, hlt]
  simpa [runLocalRatioTwo_def, hmin] using
    semiStreaming_deletion_bound M w hα hy₀ hy_alt hNodup hLE' i

private lemma two_sum_accepted_le_of_bound [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr y₀ δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (hr_le : (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / δ ^ 2 ≤ y₀) :
    let st := runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L
    ∑ x ∈ st.accepted, st.gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x ∧
      ∑ x ∈ st.accepted, st.gain x ≤ (1 + α_thr * δ) * ∑ x ∈ st.mem, st.gain x := by
  let rmin := min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}); let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  by_cases hr0 : rmin = 0
  · have hor : M₁.rk {e | e ∈ L} = 0 ∨ M₂.rk {e | e ∈ L} = 0 := by omega
    have hzero : (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).accepted = ∅ ∧
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem = ∅ := hor.elim
      (fun h1 ↦ runLocalRatio_eq_empty_of_rk_eq_zero M w α_thr (y₀ : WithTop ℝ) 0
        (by simpa [M, twoMatroids_zero] using h1) (hLE' 0))
      (fun h2 ↦ runLocalRatio_eq_empty_of_rk_eq_zero M w α_thr (y₀ : WithTop ℝ) 1
        (by simpa [M, twoMatroids_one] using h2) (hLE' 1))
    dsimp only; rw [runLocalRatioTwo_def, hzero.1, hzero.2]; simp
  · have hr_le' : (rmin : ℝ) / δ ^ 2 ≤ y₀ := by simpa only [rmin, Nat.cast_min] using hr_le
    have hr_ge1 : (1 : ℝ) ≤ rmin := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (div_pos (by positivity) (sq_pos_of_pos hδ0)) hr_le'
    have hy_alt : 1 ≤ y₀ ∨ 2 ≤ α_thr := by
      by_cases h2 : 2 ≤ α_thr
      · exact Or.inr h2
      · left; have hδ1 : δ < 1 := by linarith
        have hδsq : δ ^ 2 < 1 := by nlinarith
        exact ((one_lt_div (sq_pos_of_pos hδ0)).mpr (hδsq.trans_le hr_ge1)).le.trans hr_le'
    have hinv := runLocalRatio_invariant M w hα.le (y₀ : WithTop ℝ) hNodup hLE'
    have hsdiff := two_deletion_bound_of_ge M₁ M₂ w hα hy₀_pos hy_alt hNodup hLE
    dsimp only at hsdiff ⊢; rw [← Nat.cast_min] at hsdiff
    have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
    have hmem_nn : 0 ≤ ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).mem,
        (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x := by
      rw [runLocalRatioTwo_def]
      exact Finset.sum_nonneg fun x hx ↦ (hinv.gain_pos x (hinv.mem_subset_accepted hx)).le
    have hdiv_le : (rmin : ℝ) / y₀ ≤ δ ^ 2 := by
      rw [div_le_iff₀ hy₀_pos]
      calc (rmin : ℝ) = ((rmin : ℝ) / δ ^ 2) * δ ^ 2 := by field_simp
        _ ≤ y₀ * δ ^ 2 := mul_le_mul_of_nonneg_right hr_le' (sq_nonneg δ)
        _ = δ ^ 2 * y₀ := mul_comm _ _
    have hcoef_le : (rmin : ℝ) * (α_thr / ((α_thr - 1) * y₀)) ≤
        (α_thr / (α_thr - 1)) * δ ^ 2 := by
      rw [show (rmin : ℝ) * (α_thr / ((α_thr - 1) * y₀)) =
          (α_thr / (α_thr - 1)) * ((rmin : ℝ) / y₀) by field_simp]
      exact mul_le_mul_of_nonneg_left hdiv_le (div_pos (by linarith) hα1_pos).le
    have hsdiff' := hsdiff.trans (mul_le_mul_of_nonneg_right hcoef_le hmem_nn)
    have hsum_acc : ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).accepted,
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x =
        ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).accepted \
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).mem,
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x +
        ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).mem,
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x := by
      rw [runLocalRatioTwo_def, ← Finset.sum_sdiff hinv.mem_subset_accepted]
    have h1 : ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).accepted,
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).mem,
          (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L).gain x := by
      rw [hsum_acc]; linarith
    have hfac_le : (α_thr / (α_thr - 1)) * δ ^ 2 ≤ α_thr * δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα1_pos]
      have hmul := mul_le_mul_of_nonneg_left hδα (mul_pos (by linarith : 0 < α_thr) hδ0).le
      linarith [show α_thr * δ * δ = α_thr * δ ^ 2 by ring]
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (by linarith) hmem_nn)⟩

/-- **Two-matroid deletion-loss bound**: with `y₀ := min(r₁, r₂) / δ²` for `0 < δ ≤ α_thr - 1`,
`∑ x ∈ st.accepted, st.gain x` exceeds `∑ x ∈ st.mem, st.gain x` by at most a factor
`1 + (α_thr / (α_thr - 1)) * δ ^ 2 ≤ 1 + α_thr * δ`. -/
theorem semiStreaming_two_deletion_bound [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let y₀ : ℝ := (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / δ ^ 2
    let st := runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L
    ∑ x ∈ st.accepted, st.gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x ∧
      ∑ x ∈ st.accepted, st.gain x ≤ (1 + α_thr * δ) * ∑ x ∈ st.mem, st.gain x :=
  two_sum_accepted_le_of_bound M₁ M₂ w hα hδ0 hδα hNodup hLE le_rfl

/-- Specialization of `semiStreaming_two_deletion_bound` to `α_thr = 1 + ε` and `δ = ε`:
`∑ x ∈ st.accepted, st.gain x ≤ (1 + ε * (1 + ε)) * ∑ x ∈ st.mem, st.gain x`. -/
theorem semiStreaming_two_deletion_bound_eps [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {ε : ℝ} (hε : 0 < ε) {L : List α} (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let y₀ : ℝ := (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / ε ^ 2
    let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
    ∑ x ∈ st.accepted, st.gain x ≤ (1 + ε * (1 + ε)) * ∑ x ∈ st.mem, st.gain x := by
  have h := (semiStreaming_two_deletion_bound (α_thr := 1 + ε) (δ := ε) M₁ M₂ w
    (by linarith) hε (by linarith) hNodup hLE).2
  simpa [mul_comm (1 + ε) ε] using h

end DeletionBound

/-! ### 2. Memory Bound at Any Point in Time (`arxiv.tex:687, 706`, `submodular_lem4`) -/

section MemoryBound

variable {α : Type*}

private lemma stack_unprotected_card_lt [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 < α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) (i : Fin k)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr (y₀ : WithTop ℝ) i L)
    (hUne : (((runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem \
      Finset.univ.biUnion (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).protectedSet) ∩
        stk.toFinset).Nonempty) :
    α_thr ^ ((((runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem \
      Finset.univ.biUnion (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).protectedSet) ∩
        stk.toFinset).card - 1) < y₀ / (α_thr - 1) := by
  set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
  set P := Finset.univ.biUnion st.protectedSet; set U := (st.mem \ P) ∩ stk.toFinset
  have hα_le : 1 ≤ α_thr := hα.le; have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
  have hα_pos : 0 < α_thr := by linarith
  have hinv := runLocalRatio_invariant M w hα_le (y₀ : WithTop ℝ) hNodup hLE
  have hstk_inv := runStacks_invariant M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
  have hstk_nd := runStacks_mem_nodup M w hα_le (y₀ : WithTop ℝ) i hNodup hLE hstk
  have hne : stk ≠ [] := hstk_inv.nonempty stk hstk
  let idxSet : Finset (Fin stk.length) := Finset.univ.filter fun s ↦ stk[s.1] ∈ U
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    have hx2 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx2
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let sMin : Fin stk.length := idxSet.min' hidx_ne; let sMax : Fin stk.length := idxSet.max' hidx_ne
  have hsMin_U : stk[sMin.1] ∈ U := (Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)).2
  have hsMax_U : stk[sMax.1] ∈ U := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
  have hU_card : U.card = idxSet.card := by
    symm; refine Finset.card_bij (fun (s : Fin stk.length) _ ↦ stk[s.1])
      (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ heq ↦ Fin.ext ((hstk_nd.getElem_inj_iff).mp heq)) fun x hx ↦ ?_
    have hx2 := List.mem_toFinset.mp (Finset.mem_inter.mp hx).2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx2
    exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcard_le_icc : U.card ≤ sMax.1 - sMin.1 + 1 := by
    rw [hU_card, ← Finset.card_image_of_injective idxSet Fin.val_injective]
    have hsub : idxSet.image Fin.val ⊆ Finset.Icc sMin.1 sMax.1 := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le idxSet s hs, Finset.le_max' idxSet s hs⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
  let b : ℕ := stk.length - 1
  have hb : b < stk.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  let low : α := stk[sMin.1]; let t : α := stk[b]
  have ht_last : t = stk.getLast hne := (List.getLast_eq_getElem hne).symm
  have ht_prot : t ∈ st.protectedSet i := ht_last ▸ hstk_inv.getLastMem stk hstk hne
  have ht_mem : t ∈ st.mem := (hinv.basis_mem i).subset ht_prot
  have hsMax_lt_b : sMax.1 < b := lt_of_le_of_ne (Nat.le_pred_of_lt sMax.2) fun heq ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsMax_U).1).2 <| Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, (show stk[sMax.1] = t by simp only [t, heq]) ▸ ht_prot⟩
  have hU_le_diff : U.card ≤ b - sMin.1 := by
    have := Finset.min'_le idxSet sMax (Finset.max'_mem idxSet hidx_ne); omega
  have hgeom := runStacks_geom_growth_strict M w hα_le (y₀ : WithTop ℝ) i hNodup hLE hstk
    (lt_of_le_of_lt (Finset.min'_le idxSet sMax (Finset.max'_mem idxSet hidx_ne)) hsMax_lt_b) hb
  have hlow_pos : 0 < st.gain low := hinv.gain_pos low <|
    (hstk_inv.flattenMem _).mp (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩)
  have hlow_gain_le_w : st.gain low ≤ st.wMat i low := by
    change (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain stk[sMin.1] ≤
      (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).wMat i stk[sMin.1]
    rw [← hstk_inv.prefixSum stk hstk sMin.1 sMin.2]
    exact Finset.single_le_sum (f := fun s : Fin (sMin.1 + 1) ↦
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).gain stk[s.1])
      (fun s _ ↦ (hinv.gain_pos _ ((hstk_inv.flattenMem _).mp
        (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩))).le)
      (Finset.mem_univ (⟨sMin.1, Nat.lt_succ_self _⟩ : Fin (sMin.1 + 1)))
  have hlow_not_prot : ¬ ∃ j, low ∈ st.protectedSet j := fun ⟨j, hj⟩ ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsMin_U).1).2
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have ht_le_y_low : st.gain t ≤ y₀ * st.gain low :=
    ((hinv.mem_deletion_bound y₀ rfl low
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hsMin_U).1).1).resolve_left hlow_not_prot) t ht_mem
  have hw_t_lt : st.wMat i t < (α_thr / (α_thr - 1)) * st.gain t := by
    rw [div_mul_eq_mul_div, lt_div_iff₀' hα1_pos]
    exact hinv.mul_wMat_lt_gain t (hinv.mem_subset_accepted ht_mem) i
  have hchain : α_thr ^ U.card * st.gain low < (α_thr / (α_thr - 1)) * (y₀ * st.gain low) := calc
    _ ≤ α_thr ^ U.card * st.wMat i low :=
        mul_le_mul_of_nonneg_left hlow_gain_le_w (pow_nonneg hα_pos.le _)
    _ ≤ α_thr ^ (b - sMin.1) * st.wMat i low :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα_le hU_le_diff)
          (runStacks_wMat_pos M w hα_le (y₀ : WithTop ℝ) i hNodup hLE hstk sMin.2).le
    _ < st.wMat i t := hgeom
    _ < (α_thr / (α_thr - 1)) * st.gain t := hw_t_lt
    _ ≤ _ := mul_le_mul_of_nonneg_left ht_le_y_low (div_pos hα_pos hα1_pos).le
  have hpow_split : α_thr ^ U.card = α_thr * α_thr ^ (U.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hUne.card_pos, pow_succ']
  have hlt_cancel : α_thr * α_thr ^ (U.card - 1) * st.gain low <
      α_thr * (y₀ / (α_thr - 1)) * st.gain low := by
    rw [← hpow_split]; exact hchain.trans_eq (by ring)
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right hlt_cancel hlow_pos.le) hα_pos.le

/-- **Exact `ℕ` memory bound when `y₀ ≤ α_thr - 1`**: when `k ≠ 0`, no unprotected elements
survive in `mem`, so `st.mem.card ≤ ∑ j, (M j).rk {e | e ∈ L}`. -/
theorem semiStreaming_mem_card_le_of_le [DecidableEq α] {k : ℕ} [NeZero k] (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy_le : y₀ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    (runLocalRatio M w α_thr (y₀ : WithTop ℝ) L).mem.card ≤ ∑ j, (M j).rk {e | e ∈ L} := by
  set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
  let P : Finset α := Finset.univ.biUnion st.protectedSet
  have hα_le : 1 ≤ α_thr := hα.le
  have hinv := runLocalRatio_invariant M w hα_le (y₀ : WithTop ℝ) hNodup hLE
  let i : Fin k := 0
  have hstk := runStacks_invariant M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
  set stks := runStacks M w α_thr (y₀ : WithTop ℝ) i L
  have hU_empty : ∀ a : Fin stks.length, ((st.mem \ P) ∩ stks[a.1].toFinset) = ∅ := fun a ↦ by
    by_contra hne
    have hlt := stack_unprotected_card_lt M w hα hNodup hLE i (List.getElem_mem a.2)
      (Finset.nonempty_iff_ne_empty.mpr hne)
    have hge1 : 1 ≤ α_thr ^ (((st.mem \ P) ∩ stks[a.1].toFinset).card - 1) := one_le_pow₀ hα_le
    have hdiv_le : y₀ / (α_thr - 1) ≤ 1 := (div_le_one (sub_pos.mpr hα)).mpr hy_le
    linarith
  have hsdiff0 : (st.mem \ P).card = 0 := by
    rw [card_subset_eq_sum_stacks hstk.flattenNodup
      (Finset.sdiff_subset.trans hinv.mem_subset_accepted) hstk.flattenMem]
    exact Finset.sum_eq_zero fun a _ ↦ by
      dsimp only [st] at hU_empty; rw [hU_empty a, Finset.card_empty]
  have hmem_sub_P : st.mem ⊆ P := fun x hx ↦ by
    by_contra hxP
    have := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxP⟩⟩
    omega
  exact (Finset.card_le_card hmem_sub_P).trans <| Finset.card_biUnion_le.trans <|
    Finset.sum_le_sum fun j _ ↦ card_protectedSet_le_rk M w hα_le (y₀ : WithTop ℝ) j hNodup hLE

/-- **Semi-streaming memory bound**: for `1 < α_thr`, `0 < y₀`, and any `i : Fin k`,
`(st.mem.card : ℝ)` is bounded by
`(∑ j, (M j).rk L) + (M i).rk L * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr)`.
-/
theorem semiStreaming_mem_card_le [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy₀ : 0 < y₀)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) (i : Fin k) :
    let st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
    (st.mem.card : ℝ) ≤ (∑ j, ((M j).rk {e | e ∈ L} : ℝ)) +
      ((M i).rk {e | e ∈ L} : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) := by
  set st := runLocalRatio M w α_thr (y₀ : WithTop ℝ) L
  let P : Finset α := Finset.univ.biUnion st.protectedSet; have hα_le : 1 ≤ α_thr := hα.le
  have hinv := runLocalRatio_invariant M w hα_le (y₀ : WithTop ℝ) hNodup hLE
  have hstk := runStacks_invariant M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
  set stks := runStacks M w α_thr (y₀ : WithTop ℝ) i L
  let B : ℝ := max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr)
  have hB_nn : 0 ≤ B := le_max_left 0 _
  have hstack_card_le : ∀ a : Fin stks.length,
      (((st.mem \ P) ∩ stks[a.1].toFinset).card : ℝ) ≤ B := fun a ↦ by
    set U := (st.mem \ P) ∩ stks[a.1].toFinset
    by_cases hne : U.Nonempty
    · have hdiv_pos : 0 < y₀ / (α_thr - 1) := div_pos hy₀ (sub_pos.mpr hα)
      have hlog_lt := (Real.log_lt_log_iff (pow_pos (by linarith) _) hdiv_pos).mpr
        (stack_unprotected_card_lt M w hα hNodup hLE i (List.getElem_mem a.2) hne)
      rw [Real.log_pow] at hlog_lt
      have hdiv_lt : ((U.card - 1 : ℕ) : ℝ) < Real.log (y₀ / (α_thr - 1)) / Real.log α_thr :=
        (lt_div_iff₀ (Real.log_pos hα)).mpr hlog_lt
      rw [Nat.cast_sub hne.card_pos, Nat.cast_one] at hdiv_lt
      exact (by linarith : (U.card : ℝ) < 1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr).le.trans
        (le_max_right 0 _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]; exact hB_nn
  have hsdiff_le : ((st.mem \ P).card : ℝ) ≤ ((M i).rk {e | e ∈ L} : ℝ) * B := by
    rw [card_subset_eq_sum_stacks hstk.flattenNodup
      (Finset.sdiff_subset.trans hinv.mem_subset_accepted) hstk.flattenMem, Nat.cast_sum]
    have hsum1 : ∑ a : Fin stks.length, (((st.mem \ P) ∩ stks[a.1].toFinset).card : ℝ) ≤
        (stks.length : ℝ) * B :=
      (Finset.sum_le_sum fun a _ ↦ hstack_card_le a).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hlen_le : (stks.length : ℝ) ≤ ((M i).rk {e | e ∈ L} : ℝ) := by
      exact_mod_cast (runStacks_length_eq M w hα_le (y₀ : WithTop ℝ) i hNodup hLE).symm ▸
        card_protectedSet_le_rk M w hα_le (y₀ : WithTop ℝ) i hNodup hLE
    exact hsum1.trans (mul_le_mul_of_nonneg_right hlen_le hB_nn)
  have hP_le : (P.card : ℝ) ≤ ∑ j : Fin k, ((M j).rk {e | e ∈ L} : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ ↦ card_protectedSet_le_rk M w hα_le (y₀ : WithTop ℝ) j hNodup hLE)
  have hmem_le : (st.mem.card : ℝ) ≤ (P.card : ℝ) + ((st.mem \ P).card : ℝ) := by
    have hsub : st.mem ⊆ P ∪ (st.mem \ P) := fun x hx ↦
      (em (x ∈ P)).elim (Finset.mem_union_left _) fun h ↦
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le P (st.mem \ P))
  exact hmem_le.trans (add_le_add hP_le hsdiff_le)

/-- **Prefix 2-matroid `ℕ` memory bound when `y₀ ≤ α_thr - 1`**: at any prefix `L' <+: L`,
`st'.mem.card ≤ M₁.rk L + M₂.rk L`. -/
theorem semiStreaming_two_mem_card_le_prefix_of_le [DecidableEq α] (M₁ M₂ : Matroid α)
    (w : α → ℝ) {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy_le : y₀ ≤ α_thr - 1)
    {L L' : List α} (hpref : L' <+: L) (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L').mem.card ≤
      M₁.rk {e | e ∈ L} + M₂.rk {e | e ∈ L} := by
  let M := twoMatroids M₁ M₂
  have hL'_nodup : L'.Nodup := by obtain ⟨R, rfl⟩ := hpref; exact (List.nodup_append.mp hNodup).1
  have hL'_LE : ∀ j : Fin 2, ∀ e ∈ L', e ∈ (M j).E := fun j e he ↦ by
    have heL := hpref.subset he
    fin_cases j
    · exact (hLE e heL).1
    · exact (hLE e heL).2
  have hmem := semiStreaming_mem_card_le_of_le M w hα hy_le hL'_nodup hL'_LE
  have hrk_le : ∀ j : Fin 2, (M j).rk {e | e ∈ L'} ≤ (M j).rk {e | e ∈ L} := fun j ↦
    rk_mono_of_isRkFinite ((M j).isRkFinite_of_finite (finite_mem_list_semi L))
      fun x hx ↦ hpref.subset hx
  rw [Fin.sum_univ_two] at hmem
  rw [runLocalRatioTwo_def]
  exact hmem.trans (add_le_add (by simpa [M, twoMatroids_zero] using hrk_le 0)
    (by simpa [M, twoMatroids_one] using hrk_le 1))

/-- **Prefix 2-matroid memory bound**: at any prefix `L' <+: L` with `0 < y₀`,
`runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L'` retains at most
`r₁ + r₂ + min r₁ r₂ * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr)` elements. -/
theorem semiStreaming_two_mem_card_le_prefix [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr y₀ : ℝ} (hα : 1 < α_thr) (hy₀ : 0 < y₀)
    {L L' : List α} (hpref : L' <+: L) (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    ((runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) L').mem.card : ℝ) ≤
      (M₁.rk {e | e ∈ L} : ℝ) + M₂.rk {e | e ∈ L} +
        (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) *
          max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) := by
  let M := twoMatroids M₁ M₂
  have hL'_nodup : L'.Nodup := by obtain ⟨R, rfl⟩ := hpref; exact (List.nodup_append.mp hNodup).1
  have hL'_LE : ∀ j : Fin 2, ∀ e ∈ L', e ∈ (M j).E := fun j e he ↦ by
    have heL := hpref.subset he
    fin_cases j
    · exact (hLE e heL).1
    · exact (hLE e heL).2
  have hrk_le : ∀ j : Fin 2, (M j).rk {e | e ∈ L'} ≤ (M j).rk {e | e ∈ L} := fun j ↦
    rk_mono_of_isRkFinite ((M j).isRkFinite_of_finite (finite_mem_list_semi L))
      fun x hx ↦ hpref.subset hx
  let i : Fin 2 := if M₁.rk {e | e ∈ L} ≤ M₂.rk {e | e ∈ L} then 0 else 1
  have hmem := semiStreaming_mem_card_le M w hα hy₀ hL'_nodup hL'_LE i
  have hsum_le : (∑ j : Fin 2, ((M j).rk {e | e ∈ L'} : ℝ)) ≤
      (M₁.rk {e | e ∈ L} : ℝ) + M₂.rk {e | e ∈ L} := by
    rw [Fin.sum_univ_two]
    exact add_le_add (Nat.cast_le.mpr (by simpa [M, twoMatroids_zero] using hrk_le 0))
      (Nat.cast_le.mpr (by simpa [M, twoMatroids_one] using hrk_le 1))
  have hi_le : (M i).rk {e | e ∈ L'} ≤ min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) := by
    by_cases hle : M₁.rk {e | e ∈ L} ≤ M₂.rk {e | e ∈ L}
    · simpa [i, hle, M, twoMatroids_zero, min_eq_left hle] using hrk_le 0
    · have hgt : M₂.rk {e | e ∈ L} ≤ M₁.rk {e | e ∈ L} := le_of_not_ge hle
      simpa [i, hle, M, twoMatroids_one, min_eq_right hgt] using hrk_le 1
  have hB_nn : 0 ≤ max (0 : ℝ) (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) :=
    le_max_left 0 _
  have hmul_le := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hi_le) hB_nn
  rw [Nat.cast_min] at hmul_le; rw [runLocalRatioTwo_def]
  exact hmem.trans (add_le_add hsum_le hmul_le)

end MemoryBound

/-! ### 3. Main Theorems (`\ref{streaming}` and `\ref{mainresult}`) -/

section MainTheorems

variable {α : Type*}

/-- Guarded semi-streaming space upper bound
`r₁ + r₂ + (if min r₁ r₂ = 0 then 0 else min r₁ r₂ * max 0 (1 + log(y₀ / ε) / log(1 + ε)))`. -/
noncomputable abbrev semiStreamingSpaceBound (r₁ r₂ : ℕ) (y₀ ε : ℝ) : ℝ :=
  (r₁ : ℝ) + r₂ +
    if min r₁ r₂ = 0 then 0 else
      (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / ε) / Real.log (1 + ε))

/-- **Semi-streaming gain and prefix memory bound (`rk` form)**: running `runLocalRatioTwo` with
`α_thr = 1 + ε` and `y₀ = min(r₁, r₂) / ε²` achieves a `2 * (1 + ε) * (1 + ε * (1 + ε))` gain
bound over every common-independent `I ⊆ L`, and keeps `st'.mem.card` bounded by
`semiStreamingSpaceBound r₁ r₂ y₀ ε` at every prefix `L' <+: L`. -/
theorem streaming [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / ε ^ 2
    let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
    (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
      ∑ e ∈ I, w e ≤ 2 * (1 + ε) * (1 + ε * (1 + ε)) * ∑ x ∈ st.mem, st.gain x) ∧
    (∀ L', L' <+: L →
      ((runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L').mem.card : ℝ) ≤
        semiStreamingSpaceBound r₁ r₂ y₀ ε) := by
  intro r₁ r₂ y₀ st
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hdel := semiStreaming_two_deletion_bound_eps M₁ M₂ w hε hNodup hLE
  dsimp only at hdel
  refine ⟨fun I hIL hI₁ hI₂ ↦ ?_, fun L' hpref ↦ ?_⟩
  · have hI' : ∀ i : Fin 2, (M i).Indep (I : Set α) := fun i ↦ by
      fin_cases i
      · exact hI₁
      · exact hI₂
    have hsum := sum_le_card_mul_alpha_accepted_gain M w (α_thr := 1 + ε) (by linarith)
      (y₀ : WithTop ℝ) hNodup hLE' hIL hI'
    rw [← runLocalRatioTwo_def] at hsum
    have hmul := hsum.trans (mul_le_mul_of_nonneg_left hdel (by positivity))
    simpa [st, Nat.cast_ofNat, mul_assoc] using hmul
  · by_cases hr0 : min r₁ r₂ = 0
    · simp only [semiStreamingSpaceBound, hr0, ↓reduceIte, add_zero]
      have hy_le : y₀ ≤ (1 + ε) - 1 := by
        simp only [y₀]; rw [← Nat.cast_min, hr0, Nat.cast_zero, zero_div]; linarith
      exact_mod_cast semiStreaming_two_mem_card_le_prefix_of_le M₁ M₂ w (by linarith) hy_le
        hpref hNodup hLE
    · simp only [semiStreamingSpaceBound, hr0, ↓reduceIte]
      have hy_pos : 0 < y₀ := by
        have hpos : 0 < min r₁ r₂ := Nat.pos_of_ne_zero hr0
        dsimp only [y₀]
        rw [← Nat.cast_min]
        exact div_pos (by exact_mod_cast hpos) (sq_pos_of_pos hε)
      have hm := semiStreaming_two_mem_card_le_prefix (α_thr := 1 + ε) M₁ M₂ w (by linarith)
        hy_pos hpref hNodup hLE
      simpa [add_sub_cancel_left] using hm

/-- **Semi-streaming local-ratio approximation theorem (`rk` form)**: under the setting of
`Papers.arxiv_2102_04348.streaming`, `st.mem` contains a common-independent subset `T ⊆ st.mem`
satisfying `∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x` and `∑ e ∈ I, w e ≤ 2 * (1 + ε) *
(1 + ε * (1 + ε)) * ∑ x ∈ T, w x` for every common-independent `I ⊆ L`. -/
theorem mainresult [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / ε ^ 2
    let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x ∧
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        ∑ e ∈ I, w e ≤ 2 * (1 + ε) * (1 + ε * (1 + ε)) * ∑ x ∈ T, w x := by
  let y₀ : ℝ := (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / ε ^ 2
  obtain ⟨T, hT_sub, hT₁, hT₂, hgain⟩ :=
    atleastgain (α_thr := 1 + ε) M₁ M₂ w (by linarith) (y₀ : WithTop ℝ) hNodup hLE
  have hstr := (streaming M₁ M₂ w hε hNodup hLE).1
  exact ⟨T, hT_sub, hT₁, hT₂, hgain, fun I hIL hI₁ hI₂ ↦
    (hstr I hIL hI₁ hI₂).trans (mul_le_mul_of_nonneg_left hgain (by positivity))⟩

/-- **`2 + ε'` approximation and semi-streaming space guarantee**: for every `ε' > 0`, choosing
`ε := min 1 (ε' / 10)` guarantees a common-independent `T ⊆ st.mem` achieving a
`(2 + ε')`-approximation on all streams `L` together with the prefix memory bound. -/
theorem mainresult_eps {α : Type*} {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε > 0, ∀ [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ) {L : List α},
      L.Nodup → (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) →
      let r₁ := M₁.rk {e | e ∈ L}
      let r₂ := M₂.rk {e | e ∈ L}
      let y₀ : ℝ := (min r₁ r₂ : ℝ) / ε ^ 2
      let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
      (∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
        ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
          ∑ e ∈ I, w e ≤ (2 + ε') * ∑ x ∈ T, w x) ∧
      (∀ L', L' <+: L →
        ((runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L').mem.card : ℝ) ≤
          semiStreamingSpaceBound r₁ r₂ y₀ ε) := by
  let ε : ℝ := min 1 (ε' / 10)
  have hε : 0 < ε := lt_min zero_lt_one (by linarith)
  have hratio : 2 * (1 + ε) * (1 + ε * (1 + ε)) ≤ 2 + ε' := by
    have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr (min_le_left 1 _)
    have h2 : 0 ≤ 3 + ε := by linarith
    have hdiff : 2 + 10 * ε - 2 * (1 + ε) * (1 + ε * (1 + ε)) = 2 * ε * (1 - ε) * (3 + ε) := by
      ring
    have hnn : 0 ≤ 2 * ε * (1 - ε) * (3 + ε) := by positivity
    linarith [min_le_right 1 (ε' / 10)]
  refine ⟨ε, hε, ?_⟩
  intro _ M₁ M₂ w L hNodup hLE
  obtain ⟨_, hmem_str⟩ := streaming M₁ M₂ w hε hNodup hLE
  obtain ⟨T, hT_sub, hT₁, hT₂, hgain_T, hmain⟩ := mainresult M₁ M₂ w hε hNodup hLE
  let y₀ : ℝ := (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / ε ^ 2
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hinv := runLocalRatio_invariant M w (by linarith : 1 ≤ 1 + ε) (y₀ : WithTop ℝ) hNodup hLE'
  have hmem_nn : 0 ≤ ∑ x ∈ (runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L).mem,
      (runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L).gain x := by
    rw [runLocalRatioTwo_def]
    exact Finset.sum_nonneg fun x hx ↦ (hinv.gain_pos x (hinv.mem_subset_accepted hx)).le
  exact ⟨⟨T, hT_sub, hT₁, hT₂, fun I hIL hI₁ hI₂ ↦ (hmain I hIL hI₁ hI₂).trans
    (mul_le_mul_of_nonneg_right hratio (hmem_nn.trans hgain_T))⟩, hmem_str⟩

/-- **`[RankFinite]` semi-streaming gain and prefix memory bound**: runs with
`y₀ := min M₁.rank M₂.rank / ε²` and bounds prefix memory by
`M₁.rank + M₂.rank + if min M₁.rank M₂.rank = 0 then 0 else ...`. -/
theorem streaming_rank [DecidableEq α] (M₁ M₂ : Matroid α) [RankFinite M₁] [RankFinite M₂]
    (w : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let y₀ : ℝ := (min M₁.rank M₂.rank : ℝ) / ε ^ 2
    let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
    (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
      ∑ e ∈ I, w e ≤ 2 * (1 + ε) * (1 + ε * (1 + ε)) * ∑ x ∈ st.mem, st.gain x) ∧
    (∀ L', L' <+: L →
      ((runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L').mem.card : ℝ) ≤
        (M₁.rank : ℝ) + M₂.rank +
          if min M₁.rank M₂.rank = 0 then 0 else
            (min M₁.rank M₂.rank : ℝ) *
              max 0 (1 + Real.log (y₀ / ε) / Real.log (1 + ε))) := by
  intro y₀ st
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hr1 : M₁.rk {e | e ∈ L} ≤ M₁.rank := M₁.rk_le_rank _
  have hr2 : M₂.rk {e | e ∈ L} ≤ M₂.rank := M₂.rk_le_rank _
  have hrmin_le : min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) ≤ min M₁.rank M₂.rank :=
    le_min (min_le_left _ _ |>.trans hr1) (min_le_right _ _ |>.trans hr2)
  have hr_div : (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / ε ^ 2 ≤ y₀ := by
    dsimp only [y₀]; rw [← Nat.cast_min, ← Nat.cast_min]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrmin_le) (sq_nonneg ε)
  have hacc_le := (two_sum_accepted_le_of_bound (α_thr := 1 + ε) (δ := ε) M₁ M₂ w
    (by linarith) hε (by linarith) hNodup hLE hr_div).2
  refine ⟨fun I hIL hI₁ hI₂ ↦ ?_, fun L' hpref ↦ ?_⟩
  · have hI' : ∀ i : Fin 2, (M i).Indep (I : Set α) := fun i ↦ by
      fin_cases i
      · exact hI₁
      · exact hI₂
    have hsum := sum_le_card_mul_alpha_accepted_gain M w (α_thr := 1 + ε) (by linarith)
      (y₀ : WithTop ℝ) hNodup hLE' hIL hI'
    rw [← runLocalRatioTwo_def] at hsum
    simpa [st, Nat.cast_ofNat, mul_assoc, mul_comm (1 + ε) ε] using
      hsum.trans (mul_le_mul_of_nonneg_left hacc_le (by positivity))
  · by_cases hr0 : min M₁.rank M₂.rank = 0
    · simp only [hr0, ↓reduceIte, add_zero]
      have hy_le : y₀ ≤ (1 + ε) - 1 := by
        dsimp only [y₀]; rw [← Nat.cast_min, hr0, Nat.cast_zero, zero_div]; linarith
      have hm := semiStreaming_two_mem_card_le_prefix_of_le M₁ M₂ w (by linarith) hy_le
        hpref hNodup hLE
      exact_mod_cast hm.trans (add_le_add hr1 hr2)
    · simp only [hr0, ↓reduceIte]
      have hy_pos : 0 < y₀ := by
        have hpos : 0 < min M₁.rank M₂.rank := Nat.pos_of_ne_zero hr0
        dsimp only [y₀]; rw [← Nat.cast_min]
        exact div_pos (by exact_mod_cast hpos) (sq_pos_of_pos hε)
      have hmem := semiStreaming_two_mem_card_le_prefix (α_thr := 1 + ε) M₁ M₂ w (by linarith)
        hy_pos hpref hNodup hLE
      have hB_nn : 0 ≤ max (0 : ℝ) (1 + Real.log (y₀ / ε) / Real.log (1 + ε)) := le_max_left 0 _
      have hadd : (M₁.rk {e | e ∈ L} : ℝ) + M₂.rk {e | e ∈ L} +
            min (M₁.rk {e | e ∈ L} : ℝ) (M₂.rk {e | e ∈ L}) *
              max 0 (1 + Real.log (y₀ / ε) / Real.log (1 + ε)) ≤
          (M₁.rank : ℝ) + M₂.rank +
            min (M₁.rank : ℝ) M₂.rank *
              max 0 (1 + Real.log (y₀ / ε) / Real.log (1 + ε)) := by
        have hmin_cast : min (M₁.rk {e | e ∈ L} : ℝ) (M₂.rk {e | e ∈ L}) ≤
            min (M₁.rank : ℝ) M₂.rank := by
          rw [← Nat.cast_min, ← Nat.cast_min]
          exact Nat.cast_le.mpr hrmin_le
        exact add_le_add (add_le_add (Nat.cast_le.mpr hr1) (Nat.cast_le.mpr hr2))
          (mul_le_mul_of_nonneg_right hmin_cast hB_nn)
      simp only [add_sub_cancel_left] at hmem
      exact hmem.trans hadd

/-- **`[RankFinite]` semi-streaming local-ratio approximation theorem**: runs with
`y₀ := min M₁.rank M₂.rank / ε²` and extracts a common-independent `T ⊆ st.mem` achieving
`2 * (1 + ε) * (1 + ε * (1 + ε))`-approximation. -/
theorem mainresult_rank [DecidableEq α] (M₁ M₂ : Matroid α) [RankFinite M₁] [RankFinite M₂]
    (w : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let y₀ : ℝ := (min M₁.rank M₂.rank : ℝ) / ε ^ 2
    let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x ∧
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        ∑ e ∈ I, w e ≤ 2 * (1 + ε) * (1 + ε * (1 + ε)) * ∑ x ∈ T, w x := by
  let y₀ : ℝ := (min M₁.rank M₂.rank : ℝ) / ε ^ 2
  obtain ⟨T, hT_sub, hT₁, hT₂, hgain⟩ :=
    atleastgain (α_thr := 1 + ε) M₁ M₂ w (by linarith) (y₀ : WithTop ℝ) hNodup hLE
  have hstr := (streaming_rank M₁ M₂ w hε hNodup hLE).1
  exact ⟨T, hT_sub, hT₁, hT₂, hgain, fun I hIL hI₁ hI₂ ↦
    (hstr I hIL hI₁ hI₂).trans (mul_le_mul_of_nonneg_left hgain (by positivity))⟩

/-- Non-degenerate joint-hypothesis non-vacuity witness for `Papers.arxiv_2102_04348.streaming`
and `Papers.arxiv_2102_04348.mainresult`: on `Fin 4` with distinct rank-`≥ 2` matroids
`unif 2 4` and `unif 3 4`, strictly positive weights `w x = x.val + 1`, `ε = 1 / 2`, and
`L = [0, 1, 2, 3]`, the algorithm produces a nonempty common-independent `T ⊆ st.mem` of strictly
positive weight satisfying both the approximation guarantee and the prefix memory bound. -/
theorem exists_mainresult_nontrivial_witness :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (w : Fin 4 → ℝ) (ε : ℝ) (L : List (Fin 4))
      (T : Finset (Fin 4)),
      2 ≤ M₁.rank ∧ 2 ≤ M₂.rank ∧ (∀ x, 0 < w x) ∧ 0 < ε ∧ L.Nodup ∧
      (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) ∧
      let r₁ := M₁.rk {e | e ∈ L}
      let r₂ := M₂.rk {e | e ∈ L}
      let y₀ : ℝ := (min r₁ r₂ : ℝ) / ε ^ 2
      let st := runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L
      T ⊆ st.mem ∧ T.Nonempty ∧ M₁.Indep (T : Set (Fin 4)) ∧ M₂.Indep (T : Set (Fin 4)) ∧
      0 < ∑ x ∈ T, w x ∧
      ∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x ∧
      (∀ I : Finset (Fin 4), (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set (Fin 4)) →
        M₂.Indep (I : Set (Fin 4)) →
        ∑ e ∈ I, w e ≤ 2 * (1 + ε) * (1 + ε * (1 + ε)) * ∑ x ∈ T, w x) ∧
      (∀ L', L' <+: L →
        ((runLocalRatioTwo M₁ M₂ w (1 + ε) (y₀ : WithTop ℝ) L').mem.card : ℝ) ≤
          semiStreamingSpaceBound r₁ r₂ y₀ ε) := by
  let M₁ : Matroid (Fin 4) := unif 2 4
  let M₂ : Matroid (Fin 4) := unif 3 4
  let w : Fin 4 → ℝ := fun x ↦ (x.val : ℝ) + 1
  let ε : ℝ := 1 / 2
  let L : List (Fin 4) := [0, 1, 2, 3]
  have hrk₁ : 2 ≤ M₁.rank := by rw [unif_rank_eq]; decide
  have hrk₂ : 2 ≤ M₂.rank := by rw [unif_rank_eq]; decide
  have hw_pos : ∀ x : Fin 4, 0 < w x := fun x ↦ by positivity
  have hε : 0 < ε := by norm_num
  have hNodup : L.Nodup := by decide
  have hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E := fun e _ ↦ by simp [M₁, M₂]
  obtain ⟨T, hT_sub, hT₁, hT₂, hgain_T, happrox⟩ := mainresult M₁ M₂ w hε hNodup hLE
  obtain ⟨_, hpref⟩ := streaming M₁ M₂ w hε hNodup hLE
  let I : Finset (Fin 4) := {0, 1}
  have hIL : ∀ e ∈ I, e ∈ L := by decide
  have hI₁ : M₁.Indep (I : Set (Fin 4)) := by
    rw [unif_indep_iff, Finset.coe_insert, Finset.coe_singleton, Set.encard_pair (by decide)]
    decide
  have hI₂ : M₂.Indep (I : Set (Fin 4)) := by
    rw [unif_indep_iff, Finset.coe_insert, Finset.coe_singleton, Set.encard_pair (by decide)]
    decide
  have hI_sum : ∑ e ∈ I, w e = 3 := by
    rw [Finset.sum_pair (by decide)]; norm_num [w]
  have hI_bd := happrox I hIL hI₁ hI₂
  have hT_pos : 0 < ∑ x ∈ T, w x := by
    rw [hI_sum] at hI_bd
    dsimp only [ε] at hI_bd
    linarith
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hT_pos
  exact ⟨M₁, M₂, w, ε, L, T, hrk₁, hrk₂, hw_pos, hε, hNodup, hLE,
    hT_sub, hT_ne, hT₁, hT₂, hT_pos, hgain_T, happrox, hpref⟩

end MainTheorems

/-! ### 4. Note 2 Counterexamples and Bipartite `2α` Tightness -/

section NoteTwoAndTightness

private lemma realThreshold_singleton_of_not_indep {α : Type*} {M : Matroid α} {w' : α → ℝ}
    {a e : α} (hae : e ≠ a) (heE : e ∈ M.E) (he_nl : e ∉ M.closure ∅)
    (ha_ind : M.Indep ({a} : Set α)) (hnot : ¬ M.Indep ({e, a} : Set α))
    (ha_nn : 0 ≤ w' a) :
    realThreshold M {a} w' e = w' a := by
  refine le_antisymm ?_ ((le_realThreshold_iff he_nl (w' a)).mpr (Or.inr ?_))
  · by_contra! hgt
    have h_or := (le_realThreshold_iff he_nl (realThreshold M {a} w' e)).mp le_rfl
    have hrt_nn : 0 ≤ realThreshold M {a} w' e := realThreshold_nonneg M {a} w' e
    have hcl := h_or.resolve_left (not_le_of_gt (lt_of_le_of_lt ha_nn hgt))
    have hemp : (({a} : Finset α).filter fun f ↦ realThreshold M {a} w' e ≤ w' f) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun f hf ↦ by
        rw [Finset.mem_singleton.mp hf]; exact hgt.not_ge
    rw [hemp, Finset.coe_empty] at hcl; exact he_nl hcl
  · have hfilt : (({a} : Finset α).filter fun f ↦ w' a ≤ w' f) = {a} :=
      Finset.filter_true_of_mem fun f hf ↦ by rw [Finset.mem_singleton.mp hf]
    rw [hfilt, Finset.coe_singleton]
    have hnot' : ¬ M.Indep (insert e ({a} : Set α)) := by simpa using hnot
    exact not_not.mp fun hnc ↦
      hnot' ((ha_ind.notMem_closure_iff_of_notMem (by simpa using hae) heE).mp hnc)

private lemma unif_one_three_notMem_closure_empty (e : Fin 3) :
    e ∉ (unif 1 3).closure ∅ := by
  intro hcl
  have hind : (unif 1 3).Indep ({e} : Set (Fin 3)) := by
    rw [unif_indep_iff, encard_singleton]; decide
  exact ((unif 1 3).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (unif_ground 1 3 ▸ mem_univ e)).mpr (by simp) hcl

private lemma unif_one_three_realThreshold_max {S : Finset (Fin 3)} {b e : Fin 3}
    (hbS : b ∈ S) (heS : e ∉ S) {w' : Fin 3 → ℝ} (hb0 : 0 ≤ w' b)
    (hmax : ∀ f ∈ S, w' f ≤ w' b) :
    realThreshold (unif 1 3) S w' e = w' b := by
  have he_nl := unif_one_three_notMem_closure_empty e
  refine le_antisymm ?_ ((le_realThreshold_iff he_nl (w' b)).mpr (Or.inr ?_))
  · by_contra! hgt
    have hcl := ((le_realThreshold_iff he_nl (realThreshold (unif 1 3) S w' e)).mp
      le_rfl).resolve_left (by linarith)
    have hemp : (S.filter fun f ↦ realThreshold (unif 1 3) S w' e ≤ w' f) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun f hf ↦ ((hmax f hf).trans_lt hgt).not_ge
    rw [hemp, Finset.coe_empty] at hcl; exact he_nl hcl
  · have hb_sub : ({b} : Set (Fin 3)) ⊆ (S.filter fun f ↦ w' b ≤ w' f : Finset (Fin 3)) := by
      intro x hx; rw [mem_singleton_iff.mp hx, Finset.mem_coe, Finset.mem_filter]
      exact ⟨hbS, le_rfl⟩
    have hbe : e ≠ b := fun h ↦ heS (h ▸ hbS)
    have hind : (unif 1 3).Indep ({b} : Set (Fin 3)) := by
      rw [unif_indep_iff, encard_singleton]; decide
    have hnot : ¬ (unif 1 3).Indep (insert e ({b} : Set (Fin 3))) := by
      rw [unif_indep_iff, encard_insert_of_notMem (by simpa using hbe), encard_singleton]; decide
    exact (unif 1 3).closure_mono hb_sub <| not_not.mp fun hnc ↦
      hnot ((hind.notMem_closure_iff_of_notMem (by simpa using hbe)
        (unif_ground 1 3 ▸ mem_univ e)).mp hnc)

private lemma unif_one_three_update_singleton {a e : Fin 3} (hae : e ≠ a) {w' : Fin 3 → ℝ}
    (ha : 0 ≤ w' a) :
    updateThresholdBasis (unif 1 3) {a} w' e = {e} := by
  have hnot : ¬ (unif 1 3).Indep (insert e (({a} : Finset (Fin 3)) : Set (Fin 3))) := by
    rw [unif_indep_iff, Finset.coe_singleton, encard_insert_of_notMem (by simpa using hae),
      encard_singleton]; decide
  have hind : (unif 1 3).Indep (({a} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [unif_indep_iff, Finset.coe_singleton, encard_singleton]; decide
  obtain ⟨f, hf, hrep_eq, _⟩ := replacedElem?_eq_some_of_not_insert_indep hind
    (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ ha) (unif_ground 1 3 ▸ mem_univ e)
    (unif_one_three_notMem_closure_empty e) (by simpa using hae) hnot
  obtain rfl : f = a := Finset.mem_singleton.mp hf
  rw [updateThresholdBasis_eq_insert_erase_of_some hrep_eq, Finset.erase_singleton]; simp

/-- **Counterexample showing sharpness of `1 + 1 / ε` vs `1 / ε` in semi-streaming deletion loss**:
on `Fin 3` with `M₁ = M₂ = unif 1 3`, `α_thr = 8 / 5` (`ε = 3 / 5`), `y₀ = 25 / 9 = 1 / ε²`,
`w = ![1, 321 / 100, 39 / 5]`, and stream `[0, 1, 2]`, `runLocalRatioTwo` accepts all three
elements, retains only `{2}`, and satisfies `(1 / ε) * g(1) < w_1(1)` and `ε * g(S) < g(S' \ S)`.
-/
theorem erratum2_wMat_bound_counterexample :
    let M₁ : Matroid (Fin 3) := unif 1 3
    let M₂ : Matroid (Fin 3) := unif 1 3
    let α_thr : ℝ := 8 / 5
    let ε : ℝ := α_thr - 1
    let y₀ : ℝ := 25 / 9
    let w : Fin 3 → ℝ := ![1, 321 / 100, 39 / 5]
    let st := runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) [0, 1, 2]
    (1 / ε) * st.gain 1 < st.wMat 0 1 ∧
      ε * ∑ x ∈ st.mem, st.gain x < ∑ x ∈ st.accepted \ st.mem, st.gain x := by
  dsimp only
  let M : Fin 2 → Matroid (Fin 3) := twoMatroids (unif 1 3) (unif 1 3)
  let α_thr : ℝ := 8 / 5; let y₀ : ℝ := 25 / 9; let w : Fin 3 → ℝ := ![1, 321 / 100, 39 / 5]
  have hMi : ∀ i : Fin 2, M i = unif 1 3 := fun i ↦ by fin_cases i <;> rfl
  have hnl : ∀ (i : Fin 2) (e : Fin 3), e ∉ (M i).closure ∅ := fun i e ↦
    hMi i ▸ unif_one_three_notMem_closure_empty e
  let st₀ := LocalRatioState.empty 2 (Fin 3)
  have hacc0 : LocalRatioAccepts M w α_thr st₀ 0 :=
    localRatioAccepts_iff.mpr ⟨fun i ↦ hnl i 0, by simp [st₀, α_thr, w, realThreshold_empty]⟩
  let st₁ := localRatioStep M w α_thr (y₀ : WithTop ℝ) st₀ 0
  have hst1_eq : runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0] = st₁ := by
    rw [← List.nil_append [0], runLocalRatio_snoc, runLocalRatio_nil]
  have hst1_acc : st₁.accepted = {0} := by
    simp [st₁, st₀, localRatioStep_accepted_of_accept hacc0]
  have hst1_prot : ∀ i, st₁.protectedSet i = {0} := fun i ↦ by
    rw [localRatioStep_protectedSet_of_accept hacc0 i, LocalRatioState.empty_protectedSet, hMi i,
      updateThresholdBasis_eq_insert_of_indep _ (by simp [unif_indep_iff])]; simp
  have hst1_mem : st₁.mem = {0} := by
    ext x
    rw [localRatioStep_mem_coe_iff_of_accept hacc0, LocalRatioState.empty_mem, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, Or.inl ⟨0, by rw [hst1_prot 0]; simp [hx]⟩⟩⟩
  have hst1_g0 : st₁.gain 0 = 1 := by
    rw [localRatioStep_gain_self_of_accept hacc0]; simp [st₀, w, realThreshold_empty]
  have hst1_w0 : ∀ i, st₁.wMat i 0 = 1 := fun i ↦ by
    rw [localRatioStep_wMat_self_of_accept hacc0 i]; simp [st₀, w, realThreshold_empty]
  have hthr1 : ∀ i, realThreshold (M i) st₁.mem (st₁.wMat i) 1 = 1 := fun i ↦ by
    rw [hst1_mem, hMi i, unif_one_three_realThreshold_max (Finset.mem_singleton_self 0)
      (by decide) (by simp [hst1_w0 i]) (fun f hf ↦ by rw [Finset.mem_singleton.mp hf]),
      hst1_w0 i]
  have hacc1 : LocalRatioAccepts M w α_thr st₁ 1 := by
    rw [localRatioAccepts_iff]; refine ⟨fun i ↦ hnl i 1, ?_⟩
    simp only [Fin.sum_univ_two, hthr1, α_thr, w, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  let st₂ := localRatioStep M w α_thr (y₀ : WithTop ℝ) st₁ 1
  have hst2_eq : runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1] = st₂ := by
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, runLocalRatio_snoc, hst1_eq]
  have hst2_acc : st₂.accepted = {0, 1} := by
    rw [localRatioStep_accepted_of_accept hacc1, hst1_acc]; decide
  have hst2_prot : ∀ i, st₂.protectedSet i = {1} := fun i ↦ by
    rw [localRatioStep_protectedSet_of_accept hacc1 i, hst1_prot i, hMi i]
    exact unif_one_three_update_singleton (by decide) (by rw [hst1_w0 i]; norm_num)
  have hst2_g0 : st₂.gain 0 = 1 :=
    (localRatioStep_gain_of_ne M w α_thr (y₀ : WithTop ℝ) st₁ (by decide)).trans hst1_g0
  have hst2_g1 : st₂.gain 1 = 121 / 100 := by
    rw [localRatioStep_gain_self_of_accept hacc1]
    simp only [Fin.sum_univ_two, hthr1, w, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hst2_w0 : ∀ i, st₂.wMat i 0 = 1 := fun i ↦
    (localRatioStep_wMat_of_ne M w α_thr (y₀ : WithTop ℝ) st₁ (by decide) i).trans (hst1_w0 i)
  have hst2_w1 : ∀ i, st₂.wMat i 1 = 221 / 100 := fun i ↦ by
    rw [localRatioStep_wMat_self_of_accept hacc1 i, hthr1 i]
    simp only [Fin.sum_univ_two, hthr1, w, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hst2_mem : st₂.mem = {0, 1} := by
    ext x; rw [localRatioStep_mem_coe_iff_of_accept hacc1, hst1_mem, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, _⟩ ↦ hx.symm, fun hx ↦ ⟨hx.symm, ?_⟩⟩
    rcases hx with rfl | rfl
    · right; intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [hst2_g1, hst2_g0]; norm_num [y₀]
      · rw [Finset.mem_singleton.mp hz', hst2_g0]; norm_num [y₀]
    · left; exact ⟨0, by rw [hst2_prot 0]; simp⟩
  have hthr2 : ∀ i, realThreshold (M i) st₂.mem (st₂.wMat i) 2 = 221 / 100 := fun i ↦ by
    rw [hst2_mem, hMi i, unif_one_three_realThreshold_max
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) (by decide)
      (by rw [hst2_w1 i]; norm_num) fun f hf ↦ ?_]
    · exact hst2_w1 i
    · rcases Finset.mem_insert.mp hf with rfl | hf'
      · rw [hst2_w0 i, hst2_w1 i]; norm_num
      · rw [Finset.mem_singleton.mp hf']
  have hacc2 : LocalRatioAccepts M w α_thr st₂ 2 := by
    rw [localRatioAccepts_iff]; refine ⟨fun i ↦ hnl i 2, ?_⟩
    simp only [Fin.sum_univ_two, hthr2, α_thr, w, Matrix.cons_val_two]; norm_num
  let st₃ := localRatioStep M w α_thr (y₀ : WithTop ℝ) st₂ 2
  have hst3_eq : runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2] = st₃ := by
    rw [show ([0, 1, 2] : List (Fin 3)) = [0, 1] ++ [2] from rfl, runLocalRatio_snoc, hst2_eq]
  have hst3_acc : st₃.accepted = {0, 1, 2} := by
    rw [localRatioStep_accepted_of_accept hacc2, hst2_acc]; decide
  have hst3_prot : ∀ i, st₃.protectedSet i = {2} := fun i ↦ by
    rw [localRatioStep_protectedSet_of_accept hacc2 i, hst2_prot i, hMi i]
    exact unif_one_three_update_singleton (by decide) (by rw [hst2_w1 i]; norm_num)
  have hst3_g0 : st₃.gain 0 = 1 :=
    (localRatioStep_gain_of_ne M w α_thr (y₀ : WithTop ℝ) st₂ (by decide)).trans hst2_g0
  have hst3_g1 : st₃.gain 1 = 121 / 100 :=
    (localRatioStep_gain_of_ne M w α_thr (y₀ : WithTop ℝ) st₂ (by decide)).trans hst2_g1
  have hst3_g2 : st₃.gain 2 = 338 / 100 := by
    rw [localRatioStep_gain_self_of_accept hacc2]
    simp only [Fin.sum_univ_two, hthr2, w, Matrix.cons_val_two]; norm_num
  have hst3_w1 : st₃.wMat 0 1 = 221 / 100 :=
    (localRatioStep_wMat_of_ne M w α_thr (y₀ : WithTop ℝ) st₂ (by decide) 0).trans (hst2_w1 0)
  have hst3_mem : st₃.mem = {2} := by
    ext x; rw [localRatioStep_mem_coe_iff_of_accept hacc2, hst2_mem, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ by
      subst hx; exact ⟨Finset.mem_insert_self 2 _, Or.inl ⟨0, by rw [hst3_prot 0]; simp⟩⟩⟩
    rintro ⟨hx, hkeep⟩; rcases Finset.mem_insert.mp hx with rfl | hx'
    · rfl
    · exfalso; rcases hkeep with ⟨i, hi⟩ | hbound
      · rw [hst3_prot i, Finset.mem_singleton] at hi
        rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact absurd hi (by decide)
        · exact absurd (Finset.mem_singleton.mp hx'' ▸ hi) (by decide)
      · have h2 := hbound 2 (Finset.mem_insert_self 2 _); rw [hst3_g2] at h2
        rcases Finset.mem_insert.mp hx' with rfl | hx''
        · rw [hst3_g0] at h2; norm_num [y₀] at h2
        · rw [Finset.mem_singleton.mp hx'', hst3_g1] at h2; norm_num [y₀] at h2
  rw [runLocalRatioTwo_def]
  change (1 / (8 / 5 - 1)) * (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).gain 1 <
      (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).wMat 0 1 ∧
    (8 / 5 - 1) * ∑ x ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).mem,
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).gain x <
      ∑ x ∈ (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).accepted \
          (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).mem,
        (runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0, 1, 2]).gain x
  rw [hst3_eq, hst3_g1, hst3_w1, hst3_mem, hst3_acc]
  have hsdiff : ({0, 1, 2} : Finset (Fin 3)) \ {2} = {0, 1} := by decide
  rw [hsdiff, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
    hst3_g0, hst3_g1, hst3_g2]
  constructor <;> norm_num

/-- **Counterexample showing necessity of the `max 0 (1 + ...)` guard in the memory bound**: on
`Fin 3` with `M₁ = M₂ = unif 1 3`, `α_thr = 3` (`ε = 2`), `y₀ = 1 / 4`, `w = ![1, 0, 0]`, and
stream `[0]`, `st.mem = {0}` has cardinality `1`, strictly exceeding the unguarded expression
`r₁ + r₂ + min r₁ r₂ * log₃ ((1/4) / 2) = 2 - log 8 / log 3 < 1`. -/
theorem erratum2_memory_bound_counterexample :
    let M₁ : Matroid (Fin 3) := unif 1 3
    let M₂ : Matroid (Fin 3) := unif 1 3
    let α_thr : ℝ := 3
    let ε : ℝ := α_thr - 1
    let y₀ : ℝ := 1 / 4
    let w : Fin 3 → ℝ := ![1, 0, 0]
    let st := runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) [0]
    (M₁.rank : ℝ) + M₂.rank +
        min (M₁.rank : ℝ) M₂.rank * (Real.log (y₀ / ε) / Real.log α_thr) <
      (st.mem.card : ℝ) := by
  dsimp only
  let M : Fin 2 → Matroid (Fin 3) := twoMatroids (unif 1 3) (unif 1 3)
  let α_thr : ℝ := 3; let y₀ : ℝ := 1 / 4; let w : Fin 3 → ℝ := ![1, 0, 0]
  have hMi : ∀ i : Fin 2, M i = unif 1 3 := fun i ↦ by fin_cases i <;> rfl
  have hacc0 : LocalRatioAccepts M w α_thr (LocalRatioState.empty 2 (Fin 3)) 0 :=
    localRatioAccepts_iff.mpr ⟨fun i ↦ hMi i ▸ unif_one_three_notMem_closure_empty 0,
      by simp [α_thr, w, realThreshold_empty]⟩
  let st₁ := localRatioStep M w α_thr (y₀ : WithTop ℝ) (LocalRatioState.empty 2 (Fin 3)) 0
  have hst1_eq : runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0] = st₁ := by
    rw [← List.nil_append [0], runLocalRatio_snoc, runLocalRatio_nil]
  have hst1_prot0 : st₁.protectedSet 0 = {0} := by
    rw [localRatioStep_protectedSet_of_accept hacc0 0, LocalRatioState.empty_protectedSet, hMi 0,
      updateThresholdBasis_eq_insert_of_indep _ (by simp [unif_indep_iff])]; simp
  have hst1_mem : st₁.mem = {0} := by
    ext x
    rw [localRatioStep_mem_coe_iff_of_accept hacc0, LocalRatioState.empty_mem, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun h ↦ ⟨h, Or.inl ⟨0, by rw [hst1_prot0]; simp [h]⟩⟩⟩
  have hcard :
      ((runLocalRatioTwo (unif 1 3) (unif 1 3) w α_thr (y₀ : WithTop ℝ) [0]).mem.card : ℝ) = 1 :=
    by
    rw [runLocalRatioTwo_def]
    change ((runLocalRatio M w α_thr (y₀ : WithTop ℝ) [0]).mem.card : ℝ) = 1
    rw [hst1_eq, hst1_mem, Finset.card_singleton, Nat.cast_one]
  have hrk : (unif 1 3).rank = 1 := by rw [unif_rank_eq]; decide
  rw [hcard, hrk]
  have hlog_lt : Real.log ((1 / 4 : ℝ) / (3 - 1)) < -Real.log 3 := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have hdiv_lt : Real.log ((1 / 4 : ℝ) / (3 - 1)) / Real.log 3 < -1 :=
    (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
  simp only [Nat.cast_one, min_self, one_mul]; linarith

private lemma bipartite_pair_indep_fin4 (G : SimpleGraph (Fin 4)) (c : G.Coloring Bool) (b : Bool)
    {a d : Sym2 (Fin 4)} (ha : a ∈ G.edgeSet) (hd : d ∈ G.edgeSet)
    (hpair : ∀ v : Fin 4, c v = b → v ∈ a → v ∈ d → a = d) :
    (bipartiteIncMatroid G c b).Indep ({a, d} : Set (Sym2 (Fin 4))) := by
  rw [bipartiteIncMatroid_indep_iff]
  refine ⟨fun e he ↦ by rcases he with rfl | rfl <;> assumption, fun v hcv x hx y hy ↦ ?_⟩
  rcases hx with ⟨rfl | rfl, _, hxv⟩ <;> rcases hy with ⟨rfl | rfl, _, hyv⟩
  · rfl
  · exact hpair v hcv hxv hyv
  · exact (hpair v hcv hyv hxv).symm
  · rfl

/-- **Bipartite `2α` tightness lower bound**: for every `α_thr ≥ 1`, on the 4-vertex path `P₃`
(`Fin 4`) with edges `[s(1,2), s(0,1), s(2,3)]` and weights `(1, α_thr, α_thr)`, `runLocalRatioTwo`
retains only `st.mem = {s(1,2)}` of weight `1` regardless of `y : WithTop ℝ`, whereas
`{s(0,1), s(2,3)}` is a common-independent matching of weight `2 * α_thr`. -/
theorem bipartite_two_alpha_tightness {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) :
    let P₃ : SimpleGraph (Fin 4) :=
      { Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let c : P₃.Coloring Bool :=
      SimpleGraph.Coloring.mk (fun i ↦ decide (i.val % 2 = 0)) fun {u v} hadj ↦ by
        rcases hadj with h | h <;> fin_cases u <;> fin_cases v <;> simp_all
    let M₁ : Matroid (Sym2 (Fin 4)) := bipartiteIncMatroid P₃ c true
    let M₂ : Matroid (Sym2 (Fin 4)) := bipartiteIncMatroid P₃ c false
    let e₁ : Sym2 (Fin 4) := s(1, 2)
    let e₂ : Sym2 (Fin 4) := s(0, 1)
    let e₃ : Sym2 (Fin 4) := s(2, 3)
    let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = e₁ then 1 else α_thr
    let st := runLocalRatioTwo M₁ M₂ w α_thr y [e₁, e₂, e₃]
    st.mem = {e₁} ∧
      (∀ T ⊆ st.mem, M₁.Indep (T : Set (Sym2 (Fin 4))) → M₂.Indep (T : Set (Sym2 (Fin 4))) →
        ∑ x ∈ T, w x ≤ 1) ∧
      M₁.Indep ({e₂, e₃} : Set (Sym2 (Fin 4))) ∧
      M₂.Indep ({e₂, e₃} : Set (Sym2 (Fin 4))) ∧
      (matchingSubgraph P₃ ({e₂, e₃} : Set (Sym2 (Fin 4)))).IsMatching ∧
      ∑ x ∈ ({e₂, e₃} : Finset (Sym2 (Fin 4))), w x = 2 * α_thr := by
  intro P₃ c M₁ M₂ e₁ e₂ e₃ w st
  have he1E : e₁ ∈ P₃.edgeSet := by simp [P₃, e₁]
  have he2E : e₂ ∈ P₃.edgeSet := by simp [P₃, e₂]
  have he3E : e₃ ∈ P₃.edgeSet := by simp [P₃, e₃]
  have he12 : e₂ ≠ e₁ := by decide
  have he13 : e₃ ≠ e₁ := by decide
  have he23 : e₂ ≠ e₃ := by decide
  let M : Fin 2 → Matroid (Sym2 (Fin 4)) := twoMatroids M₁ M₂
  have hM0 : M 0 = M₁ := twoMatroids_zero _ _; have hM1 : M 1 = M₂ := twoMatroids_one _ _
  have he_nl : ∀ (i : Fin 2) (e : Sym2 (Fin 4)), e ∈ P₃.edgeSet → e ∉ (M i).closure ∅ :=
    fun i e he ↦ by
      fin_cases i
      · simpa [M, twoMatroids_zero] using notMem_bipartiteIncMatroid_closure_empty he
      · simpa [M, twoMatroids_one] using notMem_bipartiteIncMatroid_closure_empty he
  have hacc1 : LocalRatioAccepts M w α_thr (LocalRatioState.empty 2 (Sym2 (Fin 4))) e₁ :=
    localRatioAccepts_iff.mpr ⟨fun i ↦ he_nl i e₁ he1E, by simp [w, realThreshold_empty]⟩
  let st₁ := localRatioStep M w α_thr y (LocalRatioState.empty 2 (Sym2 (Fin 4))) e₁
  have hst1_eq : runLocalRatio M w α_thr y [e₁] = st₁ := by
    rw [← List.nil_append [e₁], runLocalRatio_snoc, runLocalRatio_nil]
  have hinv1 : LocalRatioInvariant M w α_thr y st₁ := by
    rw [← hst1_eq]
    refine runLocalRatio_invariant M w hα y (List.nodup_singleton e₁) fun i e he ↦ ?_
    obtain rfl : e = e₁ := List.mem_singleton.mp he
    fin_cases i
    · simpa [M, twoMatroids_zero, M₁, bipartiteIncMatroid_ground] using he1E
    · simpa [M, twoMatroids_one, M₂, bipartiteIncMatroid_ground] using he1E
  have h1_ind_M1 : M₁.Indep ({e₁} : Set (Sym2 (Fin 4))) := by
    simpa only [pair_eq_singleton] using
      bipartite_pair_indep_fin4 P₃ c true he1E he1E fun _ _ _ _ ↦ rfl
  have h1_ind_M2 : M₂.Indep ({e₁} : Set (Sym2 (Fin 4))) := by
    simpa only [pair_eq_singleton] using
      bipartite_pair_indep_fin4 P₃ c false he1E he1E fun _ _ _ _ ↦ rfl
  have hst1_prot : ∀ i, st₁.protectedSet i = {e₁} := fun i ↦ by
    rw [localRatioStep_protectedSet_of_accept hacc1 i, LocalRatioState.empty_protectedSet,
      updateThresholdBasis_eq_insert_of_indep]
    · simp
    · fin_cases i
      · simpa [M, twoMatroids_zero] using h1_ind_M1
      · simpa [M, twoMatroids_one] using h1_ind_M2
  have hst1_mem : st₁.mem = {e₁} := by
    have hsub := hinv1.mem_subset_accepted; have hprot_sub := (hinv1.basis_mem 0).subset
    have hacc1_eq : st₁.accepted = {e₁} := by rw [localRatioStep_accepted_of_accept hacc1]; rfl
    rw [hst1_prot 0] at hprot_sub; rw [hacc1_eq] at hsub
    exact Finset.Subset.antisymm hsub hprot_sub
  have hst1_w : ∀ i, st₁.wMat i e₁ = 1 := fun i ↦ by
    rw [localRatioStep_wMat_self_of_accept hacc1 i]; simp [w, realThreshold_empty]
  have hc_val : ∀ v : Fin 4, c v = decide (v.val % 2 = 0) := fun _ ↦ rfl
  have h12_ind_M1 : M₁.Indep ({e₂, e₁} : Set (Sym2 (Fin 4))) :=
    bipartite_pair_indep_fin4 P₃ c true he2E he1E fun v hv ↦ by
      rw [hc_val v] at hv; revert v hv; decide
  have h12_not_M2 : ¬ M₂.Indep ({e₂, e₁} : Set (Sym2 (Fin 4))) := by
    rw [bipartiteIncMatroid_indep_iff]; intro ⟨_, hcap⟩
    exact he12 <| (hcap 1 (by decide)) ⟨mem_insert e₂ _, he2E, Sym2.mem_mk_right 0 1⟩
      ⟨mem_insert_of_mem e₂ (mem_singleton e₁), he1E, Sym2.mem_mk_left 1 2⟩
  have h13_not_M1 : ¬ M₁.Indep ({e₃, e₁} : Set (Sym2 (Fin 4))) := by
    rw [bipartiteIncMatroid_indep_iff]; intro ⟨_, hcap⟩
    exact he13 <| (hcap 2 (by decide)) ⟨mem_insert e₃ _, he3E, Sym2.mem_mk_left 2 3⟩
      ⟨mem_insert_of_mem e₃ (mem_singleton e₁), he1E, Sym2.mem_mk_right 1 2⟩
  have h13_ind_M2 : M₂.Indep ({e₃, e₁} : Set (Sym2 (Fin 4))) :=
    bipartite_pair_indep_fin4 P₃ c false he3E he1E fun v hv ↦ by
      rw [hc_val v] at hv; revert v hv; decide
  have hthr2_0 : realThreshold (M 0) st₁.mem (st₁.wMat 0) e₂ = 0 := by
    rw [hst1_mem, hM0]
    exact realThreshold_eq_zero_of_insert_indep (by simpa using he12) (by simpa using h12_ind_M1)
  have hthr2_1 : realThreshold (M 1) st₁.mem (st₁.wMat 1) e₂ = 1 := by
    rw [hst1_mem, hM1]
    exact (realThreshold_singleton_of_not_indep he12
      (bipartiteIncMatroid_ground P₃ c false ▸ he2E)
      (notMem_bipartiteIncMatroid_closure_empty he2E) h1_ind_M2 h12_not_M2
      (hst1_w 1 ▸ zero_le_one)).trans (hst1_w 1)
  have hnot2 : ¬ LocalRatioAccepts M w α_thr st₁ e₂ := by
    rw [localRatioAccepts_iff]; intro ⟨_, hlt⟩
    rw [Fin.sum_univ_two, hthr2_0, hthr2_1, zero_add, mul_one] at hlt
    have hwe2 : w e₂ = α_thr := by simp [w, he12]
    linarith
  let st₂ := localRatioStep M w α_thr y st₁ e₂
  have hst2_eq : runLocalRatio M w α_thr y [e₁, e₂] = st₂ := by
    rw [show [e₁, e₂] = [e₁] ++ [e₂] from rfl, runLocalRatio_snoc, hst1_eq]
  have hst2_mem : st₂.mem = {e₁} := by rw [localRatioStep_mem_of_not_accept hnot2, hst1_mem]
  have hst2_w0 : st₂.wMat 0 e₁ = 1 :=
    (localRatioStep_wMat_of_ne M w α_thr y st₁ he12.symm 0).trans (hst1_w 0)
  have hthr3_0 : realThreshold (M 0) st₂.mem (st₂.wMat 0) e₃ = 1 := by
    rw [hst2_mem, hM0]
    exact (realThreshold_singleton_of_not_indep he13
      (bipartiteIncMatroid_ground P₃ c true ▸ he3E)
      (notMem_bipartiteIncMatroid_closure_empty he3E) h1_ind_M1 h13_not_M1
      (hst2_w0 ▸ zero_le_one)).trans hst2_w0
  have hthr3_1 : realThreshold (M 1) st₂.mem (st₂.wMat 1) e₃ = 0 := by
    rw [hst2_mem, hM1]
    exact realThreshold_eq_zero_of_insert_indep (by simpa using he13) (by simpa using h13_ind_M2)
  have hnot3 : ¬ LocalRatioAccepts M w α_thr st₂ e₃ := by
    rw [localRatioAccepts_iff]; intro ⟨_, hlt⟩
    rw [Fin.sum_univ_two, hthr3_0, hthr3_1, add_zero, mul_one] at hlt
    have hwe3 : w e₃ = α_thr := by simp [w, he13]
    linarith
  have hst_mem : st.mem = {e₁} := by
    change (runLocalRatioTwo M₁ M₂ w α_thr y [e₁, e₂, e₃]).mem = {e₁}
    rw [runLocalRatioTwo_def, show [e₁, e₂, e₃] = [e₁, e₂] ++ [e₃] from rfl,
      runLocalRatio_snoc, hst2_eq, localRatioStep_mem_of_not_accept hnot3, hst2_mem]
  have h23_ind_M1 : M₁.Indep ({e₂, e₃} : Set (Sym2 (Fin 4))) :=
    bipartite_pair_indep_fin4 P₃ c true he2E he3E fun v hv ↦ by
      rw [hc_val v] at hv; revert v hv; decide
  have h23_ind_M2 : M₂.Indep ({e₂, e₃} : Set (Sym2 (Fin 4))) :=
    bipartite_pair_indep_fin4 P₃ c false he2E he3E fun v hv ↦ by
      rw [hc_val v] at hv; revert v hv; decide
  have hm23 : (matchingSubgraph P₃ ({e₂, e₃} : Set (Sym2 (Fin 4)))).IsMatching := fun v hv ↦ by
    rcases hv with ⟨_, hw'⟩
    fin_cases v <;> simp only [e₂, e₃, mem_insert_iff, mem_singleton_iff] at hw'
    · exact ⟨1, by simp [e₂, e₃, P₃]⟩
    · exact ⟨0, by simp [e₂, e₃, P₃]⟩
    · exact ⟨3, by simp [e₂, e₃, P₃]⟩
    · exact ⟨2, by simp [e₂, e₃, P₃]⟩
  refine ⟨hst_mem, fun T hT _ _ ↦ ?_, h23_ind_M1, h23_ind_M2, hm23, ?_⟩
  · rw [hst_mem] at hT
    rcases Finset.subset_singleton_iff.mp hT with rfl | rfl <;> simp [w]
  · rw [Finset.sum_pair he23]; simp [w, he12, he13]; ring

end NoteTwoAndTightness

end Papers.arxiv_2102_04348
