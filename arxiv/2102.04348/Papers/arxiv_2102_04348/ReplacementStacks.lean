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

public import Papers.arxiv_2102_04348.LocalRatio

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Rank Stream Guards and Arrival-Order Replacement Stacks

This module isolates the deterministic stack bookkeeping and rank-zero guards for
`Papers.arxiv_2102_04348.runLocalRatio`:

- Zero-rank guards (`Papers.arxiv_2102_04348.mem_closure_empty_of_rk_eq_zero`,
  `Papers.arxiv_2102_04348.indep_eq_empty_of_rk_eq_zero`,
  `Papers.arxiv_2102_04348.runLocalRatio_eq_empty_of_rk_eq_zero`), ensuring empty
  accepted/retained sets cleanly when some matroid has rank zero on the stream.
- Arrival-order replacement stacks (`Papers.arxiv_2102_04348.replaceStackStep`,
  `Papers.arxiv_2102_04348.runStacksState`, `Papers.arxiv_2102_04348.runStacks`), invariant
  `Papers.arxiv_2102_04348.ReplaceStackInvariant`, exact prefix-sum identities
  (`Papers.arxiv_2102_04348.runStacks_prefix_sum_eq`), geometric stack growth
  (`Papers.arxiv_2102_04348.runStacks_geom_growth`,
  `Papers.arxiv_2102_04348.runStacks_geom_growth_strict`), stack partition identities, and
  protected-basis cardinality bounds (`Papers.arxiv_2102_04348.card_protectedSet_le_rk`,
  `Papers.arxiv_2102_04348.card_protectedSet_le_rank`).

## Main declarations

- `Papers.arxiv_2102_04348.mem_closure_empty_of_rk_eq_zero`,
  `Papers.arxiv_2102_04348.indep_eq_empty_of_rk_eq_zero`,
  `Papers.arxiv_2102_04348.runLocalRatio_eq_empty_of_rk_eq_zero`: rank-zero stream guards.
- `Papers.arxiv_2102_04348.replaceStackStep`, `Papers.arxiv_2102_04348.runStacksState`,
  `Papers.arxiv_2102_04348.runStacks`, `Papers.arxiv_2102_04348.ReplaceStackInvariant`,
  `Papers.arxiv_2102_04348.runStacks_invariant`, `Papers.arxiv_2102_04348.runStacks_length_eq`,
  `Papers.arxiv_2102_04348.card_protectedSet_le_rk`,
  `Papers.arxiv_2102_04348.card_protectedSet_le_rank`,
  `Papers.arxiv_2102_04348.runStacks_mem_nonempty`,
  `Papers.arxiv_2102_04348.runStacks_flatten_nodup`,
  `Papers.arxiv_2102_04348.runStacks_mem_nodup`,
  `Papers.arxiv_2102_04348.runStacks_pairwise_disjoint`,
  `Papers.arxiv_2102_04348.runStacks_flatten_toFinset`,
  `Papers.arxiv_2102_04348.runStacks_getLast_mem_protectedSet`,
  `Papers.arxiv_2102_04348.runStacks_exists_getLast_of_mem_protectedSet`,
  `Papers.arxiv_2102_04348.runStacks_prefix_sum_eq`,
  `Papers.arxiv_2102_04348.runStacks_sum_subset_le`,
  `Papers.arxiv_2102_04348.runStacks_wMat_pos`,
  `Papers.arxiv_2102_04348.runStacks_geom_growth_strict`,
  `Papers.arxiv_2102_04348.runStacks_geom_growth`,
  `Papers.arxiv_2102_04348.sum_subset_eq_sum_stacks`,
  `Papers.arxiv_2102_04348.card_subset_eq_sum_stacks`,
  `Papers.arxiv_2102_04348.exists_replaceStackInvariant_nontrivial`.

## Source correspondence

- `arxiv.tex`: replacement stacks (lines 697–712) in the proof of
  Lemma `\ref{streaming}` (``).

## Formalization notes

- **Note 1 (`arxiv.tex:386, 755`)**: Handled via `Papers.arxiv_2102_04348.thresholdWeight` (`⊤`
  on loops) and `Papers.arxiv_2102_04348.runLocalRatio_eq_empty_of_rk_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators
open Set Matroid

/-! ### 1. Zero-Rank Stream Guards -/

section ZeroRankGuard

private lemma finite_mem_list {α : Type*} (L : List α) : ({e | e ∈ L} : Set α).Finite := by
  classical
  exact List.coe_toFinset L ▸ L.toFinset.finite_toSet

/-- If `M.rk {e | e ∈ L} = 0`, then every element `e ∈ L` lying in `M.E` is a loop of `M`. -/
theorem mem_closure_empty_of_rk_eq_zero {α : Type*} {M : Matroid α} {L : List α}
    (h0 : M.rk {e | e ∈ L} = 0) {e : α} (heL : e ∈ L) (heE : e ∈ M.E) :
    e ∈ M.closure ∅ := by
  by_contra hnl
  have hind : M.Indep ({e} : Set α) := by
    simpa [insert_empty_eq] using
      (M.empty_indep.notMem_closure_iff_of_notMem (notMem_empty e) heE).mp hnl
  have h1 : M.rk ({e} : Set α) = 1 := by rw [hind.rk_eq_ncard, ncard_singleton]
  have hle := rk_mono_of_isRkFinite (M.isRkFinite_of_finite (finite_mem_list L))
    (singleton_subset_iff.mpr heL)
  omega

/-- If `M.rk {e | e ∈ L} = 0`, then every `M`-independent finset `I ⊆ L` is empty. -/
theorem indep_eq_empty_of_rk_eq_zero {α : Type*} {M : Matroid α} {L : List α}
    (h0 : M.rk {e | e ∈ L} = 0) {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L)
    (hI : M.Indep (I : Set α)) : I = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e heI
  have hecl := mem_closure_empty_of_rk_eq_zero h0 (hIL e heI) (hI.subset_ground heI)
  have he_ind : M.Indep (insert e (∅ : Set α)) := by
    simpa [insert_empty_eq] using hI.subset (singleton_subset_iff.mpr heI)
  exact ((M.empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (hI.subset_ground heI)).mpr he_ind) hecl

/-- If `(M i).rk {e | e ∈ L} = 0` for some `i : Fin k` (and `L ⊆ (M i).E`), then
`runLocalRatio M w α_thr y L` accepts and retains nothing (`.accepted = ∅` and `.mem = ∅`). -/
theorem runLocalRatio_eq_empty_of_rk_eq_zero {α : Type*} [DecidableEq α] {k : ℕ}
    (M : Fin k → Matroid α) (w : α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) {L : List α}
    (i : Fin k) (h0 : (M i).rk {e | e ∈ L} = 0) (hLE : ∀ e ∈ L, e ∈ (M i).E) :
    (runLocalRatio M w α_thr y L).accepted = ∅ ∧ (runLocalRatio M w α_thr y L).mem = ∅ := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    have hL0 : (M i).rk {x | x ∈ L} = 0 := by
      have hle := rk_mono_of_isRkFinite
        ((M i).isRkFinite_of_finite (finite_mem_list (L ++ [e])))
        (show {x | x ∈ L} ⊆ {x | x ∈ L ++ [e]} from
          fun x hx ↦ List.mem_append.mpr (Or.inl hx))
      omega
    obtain ⟨hacc, hmem⟩ := ih hL0 fun x hx ↦ hLE x (by simp [hx])
    have hecl := mem_closure_empty_of_rk_eq_zero h0 (by simp) (hLE e (by simp))
    have hnot : ¬ LocalRatioAccepts M w α_thr (runLocalRatio M w α_thr y L) e := by
      rw [localRatioAccepts_iff]; exact fun ⟨hnl, _⟩ ↦ hnl i hecl
    rw [runLocalRatio_snoc, localRatioStep_accepted_of_not_accept hnot,
      localRatioStep_mem_of_not_accept hnot]
    exact ⟨hacc, hmem⟩

end ZeroRankGuard

/-! ### 2. Arrival-Order Replacement Stacks (`arxiv.tex:697–712`) -/

section ReplacementStacks

variable {α : Type*}

/-- Single-step update of the arrival-order replacement stacks for matroid `M i`. -/
noncomputable def replaceStackStep [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (i : Fin k) (st : LocalRatioState k α)
    (stks : List (List α)) (e : α) : List (List α) :=
  let _ := Classical.propDecidable (LocalRatioAccepts M w α_thr st e)
  if LocalRatioAccepts M w α_thr st e then
    match replacedElem? (M i) (st.protectedSet i) (st.wMat i) e with
    | none => stks ++ [[e]]
    | some f => stks.map fun stk ↦ if stk.getLast? = some f then stk ++ [e] else stk
  else stks

/-- Joint state-and-stack fold executing `localRatioStep` and `replaceStackStep` along `L`. -/
noncomputable def runStacksState [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (i : Fin k) (L : List α) :
    LocalRatioState k α × List (List α) :=
  L.foldl
    (fun p e ↦ (localRatioStep M w α_thr y p.1 e, replaceStackStep M w α_thr i p.1 p.2 e))
    (LocalRatioState.empty k α, [])

/-- Arrival-order replacement stacks generated alongside `runLocalRatio M w α_thr y L` with
respect to matroid `M i`. -/
noncomputable def runStacks [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (i : Fin k) (L : List α) : List (List α) :=
  (runStacksState M w α_thr y i L).2

private lemma runStacksState_fst [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (i : Fin k) (L : List α) :
    (runStacksState M w α_thr y i L).1 = runLocalRatio M w α_thr y L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    dsimp only [runStacksState]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change localRatioStep M w α_thr y (runStacksState M w α_thr y i L).1 e =
      runLocalRatio M w α_thr y (L ++ [e])
    rw [ih, runLocalRatio_snoc]

@[simp]
lemma runStacks_nil [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (i : Fin k) : runStacks M w α_thr y i [] = [] := rfl

lemma runStacks_snoc [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (i : Fin k) (L : List α) (e : α) :
    runStacks M w α_thr y i (L ++ [e]) =
      replaceStackStep M w α_thr i (runLocalRatio M w α_thr y L)
        (runStacks M w α_thr y i L) e := by
  dsimp only [runStacks, runStacksState]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only; rw [← runStacksState_fst M w α_thr y i L]; rfl

private lemma mem_of_getLast?_eq_some {stk : List α} {f : α} (h : stk.getLast? = some f) :
    f ∈ stk := by
  cases stk using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at h
    cases h; simp

private lemma getLast?_eq_some_getLast {stk : List α} (hne : stk ≠ []) :
    stk.getLast? = some (stk.getLast hne) := by
  cases stk using List.reverseRecOn with
  | nil => exact False.elim (hne rfl)
  | append_singleton l a => simp

private lemma map_append_singleton_eq_of_notMem [DecidableEq α] (stks : List (List α)) {f e : α}
    (hf : f ∉ stks.flatten) :
    (stks.map fun stk ↦ if stk.getLast? = some f then stk ++ [e] else stk) = stks := by
  induction stks with
  | nil => rfl
  | cons stk rest ih =>
    rw [List.flatten_cons, List.mem_append, not_or] at hf
    have hnot : stk.getLast? ≠ some f := fun h ↦ hf.1 (mem_of_getLast?_eq_some h)
    simp only [List.map_cons, hnot, ↓reduceIte, ih hf.2]

private lemma mem_flatten_map_append_imp [DecidableEq α] {stks : List (List α)} {f e x : α}
    (hx : x ∈ (stks.map fun stk ↦ if stk.getLast? = some f then stk ++ [e] else stk).flatten) :
    x = e ∨ x ∈ stks.flatten := by
  induction stks with
  | nil => simp at hx
  | cons stk rest ih =>
    rw [List.map_cons, List.flatten_cons, List.mem_append] at hx
    rcases hx with hx_hd | hx_tl
    · split_ifs at hx_hd
      · exact (List.mem_append.mp hx_hd).elim (fun h ↦ Or.inr (by simp [h]))
          (fun h ↦ Or.inl (List.mem_singleton.mp h))
      · exact Or.inr (by simp [hx_hd])
    · exact (ih hx_tl).imp id fun h ↦ by simp [h]

private lemma mem_flatten_map_append_iff [DecidableEq α] {stks : List (List α)} {f e : α}
    (hex : ∃ stk ∈ stks, stk.getLast? = some f) (x : α) :
    x ∈ (stks.map fun stk ↦ if stk.getLast? = some f then stk ++ [e] else stk).flatten ↔
      x = e ∨ x ∈ stks.flatten := by
  refine ⟨mem_flatten_map_append_imp, fun hx ↦ ?_⟩
  rcases hx with hxe | hx_flat
  · obtain ⟨s, hs, hsl⟩ := hex
    exact List.mem_flatten.mpr ⟨s ++ [e], List.mem_map.mpr ⟨s, hs, by simp [hsl]⟩, by simp [hxe]⟩
  · obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx_flat
    refine List.mem_flatten.mpr
      ⟨if r.getLast? = some f then r ++ [e] else r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    split_ifs <;> simp [hxr]

private lemma flatten_map_append_nodup [DecidableEq α] {stks : List (List α)} {f e : α}
    (hnd : stks.flatten.Nodup) (he : e ∉ stks.flatten) :
    (stks.map fun stk ↦ if stk.getLast? = some f then stk ++ [e] else stk).flatten.Nodup := by
  induction stks with
  | nil => simp
  | cons stk rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.flatten_cons, List.mem_append, not_or] at he
    rcases hnd with ⟨hstk_nd, hrest_nd, hdisj⟩
    rw [List.map_cons, List.flatten_cons]
    by_cases hlast : stk.getLast? = some f
    · have hf_rest : f ∉ rest.flatten := fun hf ↦
        hdisj f (mem_of_getLast?_eq_some hlast) f hf rfl
      simp only [hlast, ↓reduceIte, map_append_singleton_eq_of_notMem rest hf_rest]
      rw [List.nodup_append]
      have hstk_e : (stk ++ [e]).Nodup := List.nodup_append.mpr
        ⟨hstk_nd, List.nodup_singleton e, fun x hx y hy hxy ↦
          he.1 ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩
      refine ⟨hstk_e, hrest_nd, fun x hx y hy hxy ↦ ?_⟩
      rcases List.mem_append.mp hx with hx_s | hxe
      · exact hdisj x hx_s y hy hxy
      · exact he.2 ((List.mem_singleton.mp hxe) ▸ hxy ▸ hy)
    · simp only [hlast, ↓reduceIte, List.nodup_append]
      refine ⟨hstk_nd, ih hrest_nd he.2, fun x hx y hy hxy ↦ ?_⟩
      rcases mem_flatten_map_append_imp hy with rfl | hyr
      · exact he.1 (hxy ▸ hx)
      · exact hdisj x hx y hyr hxy

private lemma getElem_eq_of_flatten_nodup {L : List (List α)} (hnd : L.flatten.Nodup)
    {a b : Fin L.length} {x : α} (ha : x ∈ L[a.1]) (hb : x ∈ L[b.1]) : a = b := by
  induction L with
  | nil => exact Fin.elim0 a
  | cons s rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨_, hrest_nd, hdisj⟩
    rcases a with ⟨_ | a', ha'⟩ <;> rcases b with ⟨_ | b', hb'⟩
    · rfl
    · exact False.elim (hdisj x ha x (List.mem_flatten.mpr
        ⟨rest[b']'(Nat.lt_of_succ_lt_succ hb'), List.getElem_mem _, hb⟩) rfl)
    · exact False.elim (hdisj x hb x (List.mem_flatten.mpr
        ⟨rest[a']'(Nat.lt_of_succ_lt_succ ha'), List.getElem_mem _, ha⟩) rfl)
    · exact Fin.ext (congrArg (·.1 + 1) (ih hrest_nd
        (a := ⟨a', Nat.lt_of_succ_lt_succ ha'⟩) (b := ⟨b', Nat.lt_of_succ_lt_succ hb'⟩) ha hb))

private lemma sum_append_singleton_lt {s : List α} {e : α} {g : α → ℝ} {j : ℕ}
    (hj : j < s.length) :
    ∑ t : Fin (j + 1),
        g ((s ++ [e])[t.1]'(by rw [List.length_append, List.length_singleton]; omega)) =
      ∑ t : Fin (j + 1), g s[t.1] :=
  Finset.sum_congr rfl fun t _ ↦ by
    rw [List.getElem_append_left (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ t.2) hj)]

private lemma sum_append_singleton_full {s : List α} {e : α} {g : α → ℝ} (hne : s ≠ []) :
    ∑ t : Fin (s.length + 1),
        g ((s ++ [e])[t.1]'(lt_of_lt_of_eq t.2 (by simp))) =
      (∑ t : Fin ((s.length - 1) + 1),
          g (s[t.1]'(lt_of_lt_of_eq t.2 (Nat.sub_add_cancel (List.length_pos_of_ne_nil hne))))) +
        g e := by
  have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hne
  rw [Fin.sum_univ_castSucc]
  have hhead : ∑ t : Fin s.length,
        g ((s ++ [e])[t.castSucc.1]'(lt_of_lt_of_eq t.castSucc.2 (by simp))) =
      ∑ t : Fin (s.length - 1 + 1),
        g (s[t.1]'(lt_of_lt_of_eq t.2 (Nat.sub_add_cancel hlen_pos))) :=
    Finset.sum_bij (fun t _ ↦ ⟨t.1, lt_of_lt_of_eq t.2 (Nat.sub_add_cancel hlen_pos).symm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_eq b.2 (Nat.sub_add_cancel hlen_pos)⟩, Finset.mem_univ _, rfl⟩)
      fun t _ ↦ by simp [List.getElem_append_left t.2]
  have htail : (s ++ [e])[(Fin.last s.length).1]'(by simp) = e := by simp
  rw [hhead, htail]

/-- Core inductive invariant satisfied by `runStacks M w α_thr y i L` alongside `runLocalRatio`. -/
structure ReplaceStackInvariant {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ) (α_thr : ℝ)
    (y : WithTop ℝ) (i : Fin k) (st : LocalRatioState k α) (stks : List (List α)) : Prop where
  /-- Every stack is nonempty. -/
  nonempty : ∀ stk ∈ stks, stk ≠ []
  /-- The concatenation of all stacks has no duplicates. -/
  flattenNodup : stks.flatten.Nodup
  /-- Elements appearing in the stacks are precisely `st.accepted`. -/
  flattenMem : ∀ x, x ∈ stks.flatten ↔ x ∈ st.accepted
  /-- Every stack's top element lies in `st.protectedSet i`. -/
  getLastMem : ∀ stk ∈ stks, ∀ hne : stk ≠ [], stk.getLast hne ∈ st.protectedSet i
  /-- Every element of `st.protectedSet i` is the top of some stack. -/
  protectedGetLast :
    ∀ t ∈ st.protectedSet i, ∃ stk ∈ stks, ∃ hne : stk ≠ [], stk.getLast hne = t
  /-- Exact prefix-sum identity along each stack. -/
  prefixSum : ∀ stk ∈ stks, ∀ (j : ℕ) (hj : j < stk.length),
    ∑ s : Fin (j + 1), st.gain stk[s.1] = st.wMat i stk[j]
  /-- Adjacent elements in any stack satisfy `α_thr * st.wMat i stk[a] < st.wMat i stk[a + 1]`. -/
  stepLt : ∀ stk ∈ stks, ∀ (a : ℕ) (ha : a + 1 < stk.length),
    α_thr * st.wMat i stk[a] < st.wMat i stk[a + 1]

private lemma replaceStackInvariant_step_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {st₁ : LocalRatioState k α} {stks₁ : List (List α)}
    (hinv₁ : LocalRatioInvariant M w α_thr y st₁)
    (hstk₁ : ReplaceStackInvariant M w α_thr y i st₁ stks₁)
    {e : α} (he_seen : e ∉ st₁.seen) (heE : e ∈ (M i).E)
    (hacc : LocalRatioAccepts M w α_thr st₁ e) :
    ReplaceStackInvariant M w α_thr y i
      (localRatioStep M w α_thr y st₁ e) (replaceStackStep M w α_thr i st₁ stks₁ e) := by
  set st := localRatioStep M w α_thr y st₁ e
  have he_acc : e ∉ st₁.accepted := fun h ↦ he_seen (hinv₁.accepted_subset_seen h)
  have he_prot : e ∉ st₁.protectedSet i := fun h ↦ he_acc ((hinv₁.basis_accepted i).subset h)
  have he_flat : e ∉ stks₁.flatten := fun h ↦ he_acc ((hstk₁.flattenMem e).mp h)
  have he_nl : e ∉ (M i).closure ∅ := (localRatioAccepts_iff.mp hacc).1 i
  have hlt : α_thr * ∑ j, realThreshold (M j) st₁.mem (st₁.wMat j) e < w e :=
    (localRatioAccepts_iff.mp hacc).2
  set thr : ℝ := realThreshold (M i) st₁.mem (st₁.wMat i) e
  have hthr_le_sum : thr ≤ ∑ j, realThreshold (M j) st₁.mem (st₁.wMat j) e :=
    Finset.single_le_sum (fun j _ ↦ realThreshold_nonneg (M j) st₁.mem (st₁.wMat j) e)
      (Finset.mem_univ i)
  have hw_e : st.wMat i e = thr + st.gain e := by
    rw [localRatioStep_wMat_self_of_accept hacc i, localRatioStep_gain_self_of_accept hacc]
  have hα_thr_lt : α_thr * thr < st.wMat i e := by
    have h1 := mul_le_mul_of_nonneg_left hthr_le_sum (sub_nonneg.mpr hα)
    have hge := localRatioStep_gain_self_of_accept hacc (y := y); linarith
  have hthr_prot : thr = realThreshold (M i) (st₁.protectedSet i) (st₁.wMat i) e := by
    have htw := (hinv₁.basis_mem i).thresholdWeight_eq e
    rwa [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
      thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
  have hacc_eq : st.accepted = insert e st₁.accepted := localRatioStep_accepted_of_accept hacc
  have hprot_eq : st.protectedSet i =
      updateThresholdBasis (M i) (st₁.protectedSet i) (st₁.wMat i) e :=
    localRatioStep_protectedSet_of_accept hacc i
  have hcongr_w : ∀ x ∈ st₁.accepted, st.wMat i x = st₁.wMat i x := fun x hx ↦
    localRatioStep_wMat_of_ne M w α_thr y st₁ (by rintro rfl; exact he_acc hx) i
  have hcongr_g : ∀ x ∈ st₁.accepted, st.gain x = st₁.gain x := fun x hx ↦
    localRatioStep_gain_of_ne M w α_thr y st₁ (by rintro rfl; exact he_acc hx)
  have hold_pre : ∀ s ∈ stks₁, ∀ (j : ℕ) (hj : j < s.length),
      ∑ t : Fin (j + 1), st.gain s[t.1] = st.wMat i s[j] := fun s hs j hj ↦ by
    have hel : ∀ t : Fin (j + 1), s[t.1] ∈ st₁.accepted := fun t ↦
      (hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩)
    rw [Finset.sum_congr rfl (fun t _ ↦ hcongr_g _ (hel t)),
      hcongr_w _ ((hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩))]
    exact hstk₁.prefixSum s hs j hj
  have hold_step : ∀ s ∈ stks₁, ∀ (a : ℕ) (ha : a + 1 < s.length),
      α_thr * st.wMat i s[a] < st.wMat i s[a + 1] := fun s hs a ha ↦ by
    rw [hcongr_w _ ((hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩)),
      hcongr_w _ ((hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩))]
    exact hstk₁.stepLt s hs a ha
  dsimp only [replaceStackStep]; split_ifs
  cases hrep : replacedElem? (M i) (st₁.protectedSet i) (st₁.wMat i) e with
  | none =>
    have hins : (M i).Indep (insert e (st₁.protectedSet i : Set α)) := by
      by_contra hnot
      obtain ⟨f, _, hf_eq, _⟩ := replacedElem?_eq_some_of_not_insert_indep
        (hinv₁.basis_accepted i).indep (fun f _ ↦ hinv₁.wMat_nonneg i f) heE he_nl he_prot hnot
      rw [hrep] at hf_eq; cases hf_eq
    have hthr0 : thr = 0 := hthr_prot.trans (realThreshold_eq_zero_of_insert_indep he_prot hins)
    have hprot_ins : st.protectedSet i = insert e (st₁.protectedSet i) :=
      hprot_eq.trans (updateThresholdBasis_eq_insert_of_none hrep)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro stk hstk; rcases List.mem_append.mp hstk with h | h
      · exact hstk₁.nonempty stk h
      · rw [List.mem_singleton.mp h]; exact List.cons_ne_nil e []
    · rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.nodup_append]
      exact ⟨hstk₁.flattenNodup, List.nodup_singleton e,
        fun x hx y hy hxy ↦ he_flat ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)⟩
    · intro x
      rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append, List.mem_singleton, hacc_eq, Finset.mem_insert,
        hstk₁.flattenMem x, or_comm]
    · intro stk hstk hne; rw [hprot_ins, Finset.mem_insert]
      exact (List.mem_append.mp hstk).elim (fun h ↦ Or.inr (hstk₁.getLastMem stk h hne))
        fun h ↦ Or.inl (by simp [List.mem_singleton.mp h])
    · intro t ht; rcases Finset.mem_insert.mp (hprot_ins ▸ ht) with hte | ht₁
      · exact ⟨[e], by simp, List.cons_ne_nil _ _, by simp [hte]⟩
      · obtain ⟨stk, hstk, hne, hlast⟩ := hstk₁.protectedGetLast t ht₁
        exact ⟨stk, by simp [hstk], hne, hlast⟩
    · intro stk hstk j hj; rcases List.mem_append.mp hstk with h | h
      · exact hold_pre stk h j hj
      · obtain rfl := List.mem_singleton.mp h; obtain rfl : j = 0 := by simp at hj; omega
        simp [hw_e, hthr0]
    · intro stk hstk a ha; rcases List.mem_append.mp hstk with h | h
      · exact hold_step stk h a ha
      · rw [List.mem_singleton.mp h] at ha; simp at ha
  | some f =>
    have hspec := replacedElem?_eq_some_spec hrep
    have hwf : st₁.wMat i f = thr := hspec.2.2.2.trans hthr_prot.symm
    obtain ⟨stk_f, hstk_f_mem, hstk_f_ne, hstk_f_last⟩ := hstk₁.protectedGetLast f hspec.2.1
    have hstk_f_last? : stk_f.getLast? = some f :=
      (getLast?_eq_some_getLast hstk_f_ne).trans (congrArg some hstk_f_last)
    have hprot_er : st.protectedSet i = insert e ((st₁.protectedSet i).erase f) :=
      hprot_eq.trans (updateThresholdBasis_eq_insert_erase_of_some hrep)
    refine ⟨?_, flatten_map_append_nodup hstk₁.flattenNodup he_flat, ?_, ?_, ?_, ?_, ?_⟩
    · rintro stk hstk; rcases List.mem_map.mp hstk with ⟨s, hs, rfl⟩
      split_ifs
      · exact List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil e [])
      · exact hstk₁.nonempty s hs
    · intro x
      rw [mem_flatten_map_append_iff ⟨stk_f, hstk_f_mem, hstk_f_last?⟩ x, hacc_eq,
        Finset.mem_insert, hstk₁.flattenMem x]
    · intro stk hstk _; rcases List.mem_map.mp hstk with ⟨s, hs, rfl⟩
      rw [hprot_er, Finset.mem_insert, Finset.mem_erase]
      by_cases hlast : s.getLast? = some f
      · simp [hlast]
      · simp only [hlast, ↓reduceIte]
        have hs_ne : s ≠ [] := hstk₁.nonempty s hs
        exact Or.inr ⟨fun heq ↦ hlast ((getLast?_eq_some_getLast hs_ne).trans (congrArg some heq)),
          hstk₁.getLastMem s hs hs_ne⟩
    · intro t ht; rcases Finset.mem_insert.mp (hprot_er ▸ ht) with hte | ht₁
      · exact ⟨stk_f ++ [e], List.mem_map.mpr ⟨stk_f, hstk_f_mem, by simp [hstk_f_last?]⟩,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by simp [hte]⟩
      · obtain ⟨htf, ht₁'⟩ := Finset.mem_erase.mp ht₁
        obtain ⟨s, hs, hs_ne, hs_last⟩ := hstk₁.protectedGetLast t ht₁'
        have hnot_f : s.getLast? ≠ some f := fun h ↦ htf <| hs_last.symm.trans <|
          Option.some.inj ((getLast?_eq_some_getLast hs_ne).symm.trans h)
        exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [hnot_f]⟩, hs_ne, hs_last⟩
    · intro stk hstk j hj; rcases List.mem_map.mp hstk with ⟨s, hs, rfl⟩
      by_cases hlast : s.getLast? = some f
      · simp only [hlast, ↓reduceIte] at hj ⊢
        have hs_ne : s ≠ [] := hstk₁.nonempty s hs
        have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
        have hs_last_el : s[s.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = f := by
          have := Option.some.inj ((getLast?_eq_some_getLast hs_ne).symm.trans hlast)
          rwa [← List.getLast_eq_getElem hs_ne]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hj)) with hj_lt | rfl
        · rw [sum_append_singleton_lt hj_lt, List.getElem_append_left hj_lt]
          exact hold_pre s hs j hj_lt
        · rw [sum_append_singleton_full hs_ne, show (s ++ [e])[s.length] = e by simp]
          have hpre := hold_pre s hs (s.length - 1) (Nat.sub_lt hlen_pos Nat.one_pos)
          have hcw := hcongr_w (s[s.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos))
            ((hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩))
          rw [hpre, hcw, hs_last_el, hwf, hw_e]
      · simp only [hlast, ↓reduceIte] at hj ⊢; exact hold_pre s hs j hj
    · intro stk hstk a ha; rcases List.mem_map.mp hstk with ⟨s, hs, rfl⟩
      by_cases hlast : s.getLast? = some f
      · simp only [hlast, ↓reduceIte] at ha ⊢
        have hs_ne : s ≠ [] := hstk₁.nonempty s hs
        have hlen_pos : 0 < s.length := List.length_pos_of_ne_nil hs_ne
        have hs_last_el : s[s.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = f := by
          have := Option.some.inj ((getLast?_eq_some_getLast hs_ne).symm.trans hlast)
          rwa [← List.getLast_eq_getElem hs_ne]
        have ha_le : a + 1 ≤ s.length := by simpa using ha
        rcases Nat.lt_or_eq_of_le ha_le with ha_lt | ha_eq
        · rw [List.getElem_append_left (Nat.lt_of_succ_lt ha_lt), List.getElem_append_left ha_lt]
          exact hold_step s hs a ha_lt
        · have ha_val : a = s.length - 1 := by omega
          subst ha_val
          have hm0 : s[s.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) ∈ st₁.accepted :=
            (hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨s, hs, List.getElem_mem _⟩)
          have hleft :
              (s ++ [e])[s.length - 1]'(by
                rw [List.length_append, List.length_singleton]; omega) =
              s[s.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) :=
            List.getElem_append_left (Nat.sub_lt hlen_pos Nat.one_pos)
          have hright :
              (s ++ [e])[s.length - 1 + 1]'(by
                rw [List.length_append, List.length_singleton]; omega) = e := by
            simp [Nat.sub_add_cancel hlen_pos]
          rw [hleft, hright, hcongr_w _ hm0, hs_last_el, hwf]; exact hα_thr_lt
      · simp only [hlast, ↓reduceIte] at ha ⊢; exact hold_step s hs a ha

/-- `runStacks M w α_thr y i L` satisfies `ReplaceStackInvariant` whenever `1 ≤ α_thr`,
`L.Nodup`, and `(L : Set α) ⊆ (M j).E` for all `j`. -/
theorem runStacks_invariant [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    ReplaceStackInvariant M w α_thr y i
      (runLocalRatio M w α_thr y L) (runStacks M w α_thr y i L) := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [runLocalRatio_nil, runStacks_nil]
    exact ⟨fun _ h ↦ by simp at h, by simp, fun _ ↦ by simp, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, _, heL⟩ := List.nodup_append.mp hNodup
    have hLE' : ∀ j, ∀ x ∈ L, x ∈ (M j).E := fun j x hx ↦ hLE j x (by simp [hx])
    have heL' : e ∉ L := fun h ↦ heL e h e (by simp) rfl
    have hinv₁ := runLocalRatio_invariant M w hα y hL_nodup hLE'
    have hstk₁ := ih hL_nodup hLE'
    have he_seen : e ∉ (runLocalRatio M w α_thr y L).seen := by
      rw [runLocalRatio_seen, List.mem_toFinset]; exact heL'
    rw [runLocalRatio_snoc, runStacks_snoc]
    by_cases hacc : LocalRatioAccepts M w α_thr (runLocalRatio M w α_thr y L) e
    · exact replaceStackInvariant_step_accept hα y i hinv₁ hstk₁ he_seen (hLE i e (by simp)) hacc
    · dsimp only [replaceStackStep]; simp only [hacc, ↓reduceIte]
      set st₁ := runLocalRatio M w α_thr y L; set st := localRatioStep M w α_thr y st₁ e
      have he_acc : e ∉ st₁.accepted := fun h ↦ he_seen (hinv₁.accepted_subset_seen h)
      have hacc_eq : st.accepted = st₁.accepted := localRatioStep_accepted_of_not_accept hacc
      have hprot_eq : st.protectedSet i = st₁.protectedSet i :=
        localRatioStep_protectedSet_of_not_accept hacc i
      have hw_eq : ∀ x ∈ st₁.accepted, st.wMat i x = st₁.wMat i x := fun x hx ↦
        localRatioStep_wMat_of_ne M w α_thr y st₁ (by rintro rfl; exact he_acc hx) i
      refine ⟨hstk₁.nonempty, hstk₁.flattenNodup, fun x ↦ hacc_eq ▸ hstk₁.flattenMem x,
        fun stk hstk hne ↦ hprot_eq ▸ hstk₁.getLastMem stk hstk hne,
        fun t ht ↦ hstk₁.protectedGetLast t (hprot_eq ▸ ht), ?_, ?_⟩
      · intro stk hstk j hj
        have hm : stk[j] ∈ st₁.accepted :=
          (hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩)
        rw [localRatioStep_gain_of_not_accept hacc, hw_eq _ hm]
        exact hstk₁.prefixSum stk hstk j hj
      · intro stk hstk a ha
        have hma : stk[a] ∈ st₁.accepted :=
          (hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩)
        have hmb : stk[a + 1] ∈ st₁.accepted :=
          (hstk₁.flattenMem _).mp (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩)
        rw [hw_eq _ hma, hw_eq _ hmb]
        exact hstk₁.stepLt stk hstk a ha

/-- The number of replacement stacks for `M i` equals `(st.protectedSet i).card`. -/
theorem runStacks_length_eq [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    (runStacks M w α_thr y i L).length =
      ((runLocalRatio M w α_thr y L).protectedSet i).card := by
  have hstk := runStacks_invariant M w hα y i hNodup hLE
  set stks := runStacks M w α_thr y i L
  rw [← Fintype.card_fin stks.length, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (a : Fin stks.length) _ ↦ stks[a.1].getLast (hstk.nonempty _ (List.getElem_mem a.2)))
    (fun a _ ↦ hstk.getLastMem _ (List.getElem_mem a.2) _)
    (fun a _ b _ heq ↦ getElem_eq_of_flatten_nodup hstk.flattenNodup
      (List.getLast_mem _) (heq.symm ▸ List.getLast_mem _))
    (fun t ht ↦ ?_)
  obtain ⟨stk, hstk_mem, _, hlast⟩ := hstk.protectedGetLast t ht
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hstk_mem
  exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hlast⟩

/-- The threshold basis `st.protectedSet i` has cardinality at most `(M i).rk {e | e ∈ L}`. -/
theorem card_protectedSet_le_rk [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    ((runLocalRatio M w α_thr y L).protectedSet i).card ≤ (M i).rk {e | e ∈ L} := by
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hbas := hinv.basis_accepted i
  have hsub : ((runLocalRatio M w α_thr y L).protectedSet i : Set α) ⊆ {e | e ∈ L} := fun x hx ↦ by
    have hs := hinv.accepted_subset_seen (hbas.subset hx)
    rwa [runLocalRatio_seen, List.mem_toFinset] at hs
  rw [← Set.ncard_coe_finset, ← hbas.indep.rk_eq_ncard]
  exact rk_mono_of_isRkFinite ((M i).isRkFinite_of_finite (finite_mem_list L)) hsub

/-- `[RankFinite (M i)]` corollary bounding `(st.protectedSet i).card` by `(M i).rank`. -/
theorem card_protectedSet_le_rank [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k) [RankFinite (M i)]
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    ((runLocalRatio M w α_thr y L).protectedSet i).card ≤ (M i).rank :=
  (card_protectedSet_le_rk M w hα y i hNodup hLE).trans ((M i).rk_le_rank _)

/-- Every replacement stack is nonempty. -/
theorem runStacks_mem_nonempty [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) : stk ≠ [] :=
  (runStacks_invariant M w hα y i hNodup hLE).nonempty stk hstk

/-- The flattened concatenation of all replacement stacks is duplicate-free. -/
theorem runStacks_flatten_nodup [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    (runStacks M w α_thr y i L).flatten.Nodup :=
  (runStacks_invariant M w hα y i hNodup hLE).flattenNodup

/-- Every individual replacement stack is duplicate-free. -/
theorem runStacks_mem_nodup [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) : stk.Nodup :=
  (List.nodup_flatten.mp (runStacks_flatten_nodup M w hα y i hNodup hLE)).1 stk hstk

/-- Distinct replacement stacks have pairwise disjoint `Finset`s. -/
theorem runStacks_pairwise_disjoint [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    (runStacks M w α_thr y i L).Pairwise fun s₁ s₂ ↦ Disjoint s₁.toFinset s₂.toFinset := by
  have hnd := runStacks_flatten_nodup M w hα y i hNodup hLE
  generalize runStacks M w α_thr y i L = stks at hnd ⊢
  induction stks with
  | nil => simp
  | cons s rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    refine List.pairwise_cons.mpr ⟨fun s₂ hs₂ ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
      ih hnd.2.1⟩
    rw [List.mem_toFinset] at hx₁ hx₂
    exact hnd.2.2 x hx₁ x (List.mem_flatten.mpr ⟨s₂, hs₂, hx₂⟩) rfl

/-- The replacement stacks cover precisely `st.accepted`. -/
theorem runStacks_flatten_toFinset [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E) :
    (runStacks M w α_thr y i L).flatten.toFinset = (runLocalRatio M w α_thr y L).accepted := by
  have hstk := runStacks_invariant M w hα y i hNodup hLE
  ext x; rw [List.mem_toFinset]; exact hstk.flattenMem x

/-- The top element of every replacement stack belongs to `st.protectedSet i`. -/
theorem runStacks_getLast_mem_protectedSet [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) (hne : stk ≠ []) :
    stk.getLast hne ∈ (runLocalRatio M w α_thr y L).protectedSet i :=
  (runStacks_invariant M w hα y i hNodup hLE).getLastMem stk hstk hne

/-- Every element of `st.protectedSet i` is the top element of some replacement stack. -/
theorem runStacks_exists_getLast_of_mem_protectedSet [DecidableEq α] {k : ℕ}
    (M : Fin k → Matroid α) (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    (i : Fin k) {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {t : α} (ht : t ∈ (runLocalRatio M w α_thr y L).protectedSet i) :
    ∃ stk ∈ runStacks M w α_thr y i L, ∃ hne : stk ≠ [], stk.getLast hne = t :=
  (runStacks_invariant M w hα y i hNodup hLE).protectedGetLast t ht

/-- **Exact prefix-sum identity**: along any replacement stack `stk`, the sum of `st.gain` over
the prefix `0 .. j` equals `st.wMat i stk[j]`. -/
theorem runStacks_prefix_sum_eq [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) {j : ℕ} (hj : j < stk.length) :
    ∑ s : Fin (j + 1), (runLocalRatio M w α_thr y L).gain stk[s.1] =
      (runLocalRatio M w α_thr y L).wMat i stk[j] :=
  (runStacks_invariant M w hα y i hNodup hLE).prefixSum stk hstk j hj

/-- For any subset `D ⊆ stk.toFinset` all of whose elements appear at indices `≤ j` in `stk`,
the total gain on `D` is at most `st.wMat i stk[j]`. -/
theorem runStacks_sum_subset_le [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L)
    {D : Finset α} (hD : D ⊆ stk.toFinset) {j : ℕ} (hj : j < stk.length)
    (hlast : ∀ s : Fin stk.length, stk[s.1] ∈ D → s.1 ≤ j) :
    ∑ x ∈ D, (runLocalRatio M w α_thr y L).gain x ≤
      (runLocalRatio M w α_thr y L).wMat i stk[j] := by
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hstk_inv := runStacks_invariant M w hα y i hNodup hLE
  have hstk_nd := runStacks_mem_nodup M w hα y i hNodup hLE hstk
  let pref : Finset α := Finset.univ.image fun s : Fin (j + 1) ↦ stk[s.1]
  have hD_sub : D ⊆ pref := fun x hxD ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hD hxD))
    exact Finset.mem_image.mpr ⟨⟨idx, Nat.lt_succ_of_le (hlast ⟨idx, hidx⟩ hxD)⟩,
      Finset.mem_univ _, rfl⟩
  calc
    ∑ x ∈ D, (runLocalRatio M w α_thr y L).gain x
      ≤ ∑ x ∈ pref, (runLocalRatio M w α_thr y L).gain x :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun x hx _ ↦ by
            rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
            exact (hinv.gain_pos _ ((hstk_inv.flattenMem _).mp
              (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩))).le
    _ = ∑ s : Fin (j + 1), (runLocalRatio M w α_thr y L).gain stk[s.1] :=
          Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext ((hstk_nd.getElem_inj_iff).mp hab))
    _ = (runLocalRatio M w α_thr y L).wMat i stk[j] :=
          runStacks_prefix_sum_eq M w hα y i hNodup hLE hstk hj

/-- Every stack element has strictly positive `wMat i` weight. -/
theorem runStacks_wMat_pos [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) {a : ℕ} (ha : a < stk.length) :
    0 < (runLocalRatio M w α_thr y L).wMat i stk[a] := by
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hstk_inv := runStacks_invariant M w hα y i hNodup hLE
  rw [← runStacks_prefix_sum_eq M w hα y i hNodup hLE hstk ha]
  exact Finset.sum_pos (fun s _ ↦ hinv.gain_pos _ ((hstk_inv.flattenMem _).mp
    (List.mem_flatten.mpr ⟨stk, hstk, List.getElem_mem _⟩))) Finset.univ_nonempty

/-- **Strict geometric stack growth**: along any stack `stk`, for `a < b < stk.length`,
`α_thr ^ (b - a) * st.wMat i stk[a] < st.wMat i stk[b]`. -/
theorem runStacks_geom_growth_strict [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) {a b : ℕ}
    (hab : a < b) (hb : b < stk.length) :
    α_thr ^ (b - a) * (runLocalRatio M w α_thr y L).wMat i stk[a] <
      (runLocalRatio M w α_thr y L).wMat i stk[b] := by
  have hstk_inv := runStacks_invariant M w hα y i hNodup hLE
  set st := runLocalRatio M w α_thr y L
  have hstep : ∀ d a' (ha' : a' + (d + 1) < stk.length),
      α_thr ^ (d + 1) * st.wMat i stk[a'] < st.wMat i stk[a' + (d + 1)] := by
    intro d; induction d with
    | zero => intro a' ha'; simpa using hstk_inv.stepLt stk hstk a' ha'
    | succ d' ih =>
      intro a' ha'
      have h1 := hstk_inv.stepLt stk hstk a' (by omega)
      have h2 := ih (a' + 1) (by omega)
      have hmul := mul_lt_mul_of_pos_left h1 (pow_pos (zero_lt_one.trans_le hα) (d' + 1))
      rw [← mul_assoc, ← pow_succ] at hmul
      have hidx : a' + (d' + 1 + 1) = a' + 1 + (d' + 1) := by omega
      exact hmul.trans (by simpa only [hidx] using h2)
  have hba : b - a = (b - a - 1) + 1 := by omega
  have hidx : a + (b - a - 1 + 1) = b := by omega
  rw [hba]; simpa only [hidx] using hstep (b - a - 1) a (by omega)

/-- **Geometric stack growth**: along any stack `stk`, for `a ≤ b < stk.length`,
`α_thr ^ (b - a) * st.wMat i stk[a] ≤ st.wMat i stk[b]`. -/
theorem runStacks_geom_growth [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) (i : Fin k)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ j, ∀ e ∈ L, e ∈ (M j).E)
    {stk : List α} (hstk : stk ∈ runStacks M w α_thr y i L) {a b : ℕ}
    (hab : a ≤ b) (hb : b < stk.length) :
    α_thr ^ (b - a) * (runLocalRatio M w α_thr y L).wMat i stk[a] ≤
      (runLocalRatio M w α_thr y L).wMat i stk[b] :=
  (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; simp) fun hlt ↦
    (runStacks_geom_growth_strict M w hα y i hNodup hLE hstk hlt hb).le

/-- Partition a sum over `S₀ ⊆ A` by the disjoint stacks `stks` whose flatten covers `A`. -/
lemma sum_subset_eq_sum_stacks [DecidableEq α] {stks : List (List α)}
    (hnd : stks.flatten.Nodup) {S₀ A : Finset α}
    (hSA : S₀ ⊆ A) (hA : ∀ x, x ∈ stks.flatten ↔ x ∈ A) (f : α → ℝ) :
    ∑ x ∈ S₀, f x = ∑ a : Fin stks.length, ∑ x ∈ S₀ ∩ stks[a.1].toFinset, f x := by
  have hcov : Finset.univ.biUnion (fun a : Fin stks.length ↦ S₀ ∩ stks[a.1].toFinset) = S₀ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, List.mem_toFinset, true_and]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hxS ↦ ?_⟩
    obtain ⟨stk, hstk, hx_stk⟩ := List.mem_flatten.mp ((hA x).mpr (hSA hxS))
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hstk
    exact ⟨⟨idx, hidx⟩, hxS, hx_stk⟩
  have hdisj :
      ((Finset.univ : Finset (Fin stks.length)) : Set (Fin stks.length)).PairwiseDisjoint
        (fun a : Fin stks.length ↦ S₀ ∩ stks[a.1].toFinset) := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun x hxa hxb ↦ hab <| by
      rw [Finset.mem_inter, List.mem_toFinset] at hxa hxb
      exact getElem_eq_of_flatten_nodup hnd hxa.2 hxb.2
  conv_lhs => rw [← hcov]
  exact Finset.sum_biUnion hdisj

/-- Partition cardinality of `S₀ ⊆ A` across the stacks `stks`. -/
lemma card_subset_eq_sum_stacks [DecidableEq α] {stks : List (List α)}
    (hnd : stks.flatten.Nodup) {S₀ A : Finset α}
    (hSA : S₀ ⊆ A) (hA : ∀ x, x ∈ stks.flatten ↔ x ∈ A) :
    S₀.card = ∑ a : Fin stks.length, (S₀ ∩ stks[a.1].toFinset).card := by
  have h1 := sum_subset_eq_sum_stacks hnd hSA hA (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [← Nat.cast_sum] at h1
  exact Nat.cast_injective h1

private lemma unif_one_three_notMem_closure_empty (e : Fin 3) :
    e ∉ (unif 1 3).closure ∅ := fun hcl ↦
  ((unif 1 3).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (unif_ground 1 3 ▸ mem_univ e)).mpr (by simp [unif_indep_iff]) hcl

private lemma unif_one_three_singleton_replace {a e : Fin 3} (hae : e ≠ a) {w' : Fin 3 → ℝ}
    (ha : 0 ≤ w' a) :
    replacedElem? (unif 1 3) {a} w' e = some a ∧
      realThreshold (unif 1 3) {a} w' e = w' a := by
  have hind : (unif 1 3).Indep (({a} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [unif_indep_iff, Finset.coe_singleton, encard_singleton]; decide
  have hnot : ¬ (unif 1 3).Indep (insert e (({a} : Finset (Fin 3)) : Set (Fin 3))) := by
    rw [unif_indep_iff, Finset.coe_singleton, encard_insert_of_notMem (by simpa using hae),
      encard_singleton]
    decide
  obtain ⟨f, hf, hrep, _, hwf⟩ := replacedElem?_eq_some_of_not_insert_indep hind
    (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ ha) (unif_ground 1 3 ▸ mem_univ e)
    (unif_one_three_notMem_closure_empty e) (by simpa using hae) hnot
  obtain rfl : f = a := Finset.mem_singleton.mp hf
  exact ⟨hrep, hwf.symm⟩

/-- Unconditional non-degenerate witness for `Papers.arxiv_2102_04348.ReplaceStackInvariant`:
on `Fin 3` with two copies of `Matroid.unif 1 3`, strictly positive geometrically growing weights
`![1, 5, 20]`, `α_thr = 2`, `y = ⊤`, and stream `[0, 1, 2]`, `runStacks` produces a single
replacement stack `[0, 1, 2]` of length `3 ≥ 2` satisfying `ReplaceStackInvariant`. -/
theorem exists_replaceStackInvariant_nontrivial :
    ∃ (M : Fin 2 → Matroid (Fin 3)) (w : Fin 3 → ℝ) (α_thr : ℝ) (y : WithTop ℝ)
      (L : List (Fin 3)),
      1 < α_thr ∧ (∀ e, 0 < w e) ∧ L.Nodup ∧ (∀ j : Fin 2, ∀ e ∈ L, e ∈ (M j).E) ∧
      ReplaceStackInvariant M w α_thr y 0
        (runLocalRatio M w α_thr y L) (runStacks M w α_thr y 0 L) ∧
      (runStacks M w α_thr y 0 L).length = 1 ∧
      ∃ stk ∈ runStacks M w α_thr y 0 L, 2 ≤ stk.length := by
  let M : Fin 2 → Matroid (Fin 3) := twoMatroids (unif 1 3) (unif 1 3)
  let w : Fin 3 → ℝ := ![1, 5, 20]
  let α_thr : ℝ := 2
  let y : WithTop ℝ := ⊤
  let L : List (Fin 3) := [0, 1, 2]
  have hM : ∀ j : Fin 2, M j = unif 1 3 := fun j ↦ by
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hα_lt : (1 : ℝ) < α_thr := by norm_num [α_thr]
  have hα : (1 : ℝ) ≤ α_thr := hα_lt.le
  have hw_pos : ∀ e : Fin 3, 0 < w e := fun e ↦ by
    match e with
    | ⟨0, _⟩ => norm_num [w]
    | ⟨1, _⟩ => norm_num [w]
    | ⟨2, _⟩ => norm_num [w]
  have hNodup : L.Nodup := by decide
  have hLE : ∀ j : Fin 2, ∀ e ∈ L, e ∈ (M j).E := fun j e _ ↦ by
    rw [hM j, unif_ground]; trivial
  have hnl : ∀ (j : Fin 2) (e : Fin 3), e ∉ (M j).closure ∅ := fun j e ↦
    hM j ▸ unif_one_three_notMem_closure_empty e
  have hinv := runStacks_invariant M w hα y 0 hNodup hLE
  let st₀ := LocalRatioState.empty 2 (Fin 3)
  have hacc0 : LocalRatioAccepts M w α_thr st₀ 0 :=
    localRatioAccepts_iff.mpr ⟨fun j ↦ hnl j 0, by simp [st₀, α_thr, w, realThreshold_empty]⟩
  have hrep0 : replacedElem? (M 0) (st₀.protectedSet 0) (st₀.wMat 0) 0 = none := by
    rw [hM 0, LocalRatioState.empty_protectedSet]
    exact replacedElem?_eq_none_of_indep _ (by simp [unif_indep_iff])
  have hst1_eq : runLocalRatio M w α_thr y [0] = localRatioStep M w α_thr y st₀ 0 := by
    rw [show ([0] : List (Fin 3)) = [] ++ [0] from rfl, runLocalRatio_snoc, runLocalRatio_nil]
  have hstks1 : runStacks M w α_thr y 0 [0] = [[0]] := by
    rw [show ([0] : List (Fin 3)) = [] ++ [0] from rfl, runStacks_snoc, runLocalRatio_nil,
      runStacks_nil]
    change replaceStackStep M w α_thr 0 st₀ [] 0 = [[0]]
    dsimp only [replaceStackStep]
    simp only [hacc0, ↓reduceIte, hrep0]
    rfl
  have hst1_prot : ∀ j, (runLocalRatio M w α_thr y [0]).protectedSet j = {0} := fun j ↦ by
    rw [hst1_eq, localRatioStep_protectedSet_of_accept hacc0 j,
      LocalRatioState.empty_protectedSet, hM j,
      updateThresholdBasis_eq_insert_of_indep _ (by simp [unif_indep_iff])]
    simp
  have hst1_w0 : ∀ j, (runLocalRatio M w α_thr y [0]).wMat j 0 = 1 := fun j ↦ by
    rw [hst1_eq, localRatioStep_wMat_self_of_accept hacc0 j]
    simp [st₀, w, realThreshold_empty]
  let st₁ := runLocalRatio M w α_thr y [0]
  have hinv1 := runLocalRatio_invariant M w hα y (L := [0]) (by decide)
    (fun j e _ ↦ by rw [hM j, unif_ground]; trivial)
  have hrep_thr1 : ∀ j,
      replacedElem? (M j) (st₁.protectedSet j) (st₁.wMat j) 1 = some 0 ∧
        realThreshold (M j) (st₁.protectedSet j) (st₁.wMat j) 1 = 1 := fun j ↦ by
    rw [hM j, hst1_prot j]
    have h := unif_one_three_singleton_replace (a := (0 : Fin 3)) (e := 1) (by decide)
      (w' := st₁.wMat j) (by rw [hst1_w0 j]; norm_num)
    rwa [hst1_w0 j] at h
  have hthr1 : ∀ j, realThreshold (M j) st₁.mem (st₁.wMat j) 1 = 1 := fun j ↦ by
    have htw := (hinv1.basis_mem j).thresholdWeight_eq 1
    rw [thresholdWeight_of_notMem_closure_empty _ _ (hnl j 1),
      thresholdWeight_of_notMem_closure_empty _ _ (hnl j 1), WithTop.coe_inj] at htw
    exact htw.trans (hrep_thr1 j).2
  have hacc1 : LocalRatioAccepts M w α_thr st₁ 1 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun j ↦ hnl j 1, ?_⟩
    simp only [Fin.sum_univ_two, hthr1, α_thr, w, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hst2_eq : runLocalRatio M w α_thr y [0, 1] = localRatioStep M w α_thr y st₁ 1 := by
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, runLocalRatio_snoc]
  have hstks2 : runStacks M w α_thr y 0 [0, 1] = [[0, 1]] := by
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, runStacks_snoc, hstks1]
    change replaceStackStep M w α_thr 0 st₁ [[0]] 1 = [[0, 1]]
    dsimp only [replaceStackStep]
    simp only [hacc1, ↓reduceIte, (hrep_thr1 0).1]
    simp
  have hst2_prot : ∀ j, (runLocalRatio M w α_thr y [0, 1]).protectedSet j = {1} := fun j ↦ by
    rw [hst2_eq, localRatioStep_protectedSet_of_accept hacc1 j,
      updateThresholdBasis_eq_insert_erase_of_some (hrep_thr1 j).1, hst1_prot j,
      Finset.erase_singleton]
    simp
  have hst2_w1 : ∀ j, (runLocalRatio M w α_thr y [0, 1]).wMat j 1 = 4 := fun j ↦ by
    rw [hst2_eq, localRatioStep_wMat_self_of_accept hacc1 j, hthr1 j]
    simp only [Fin.sum_univ_two, hthr1, w, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  let st₂ := runLocalRatio M w α_thr y [0, 1]
  have hinv2 := runLocalRatio_invariant M w hα y (L := [0, 1]) (by decide)
    (fun j e _ ↦ by rw [hM j, unif_ground]; trivial)
  have hrep_thr2 : ∀ j,
      replacedElem? (M j) (st₂.protectedSet j) (st₂.wMat j) 2 = some 1 ∧
        realThreshold (M j) (st₂.protectedSet j) (st₂.wMat j) 2 = 4 := fun j ↦ by
    rw [hM j, hst2_prot j]
    have h := unif_one_three_singleton_replace (a := (1 : Fin 3)) (e := 2) (by decide)
      (w' := st₂.wMat j) (by rw [hst2_w1 j]; norm_num)
    rwa [hst2_w1 j] at h
  have hthr2 : ∀ j, realThreshold (M j) st₂.mem (st₂.wMat j) 2 = 4 := fun j ↦ by
    have htw := (hinv2.basis_mem j).thresholdWeight_eq 2
    rw [thresholdWeight_of_notMem_closure_empty _ _ (hnl j 2),
      thresholdWeight_of_notMem_closure_empty _ _ (hnl j 2), WithTop.coe_inj] at htw
    exact htw.trans (hrep_thr2 j).2
  have hacc2 : LocalRatioAccepts M w α_thr st₂ 2 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun j ↦ hnl j 2, ?_⟩
    simp only [Fin.sum_univ_two, hthr2, α_thr, w, Matrix.cons_val_two]
    norm_num
  have hstks3 : runStacks M w α_thr y 0 [0, 1, 2] = [[0, 1, 2]] := by
    rw [show ([0, 1, 2] : List (Fin 3)) = [0, 1] ++ [2] from rfl, runStacks_snoc, hstks2]
    change replaceStackStep M w α_thr 0 st₂ [[0, 1]] 2 = [[0, 1, 2]]
    dsimp only [replaceStackStep]
    simp only [hacc2, ↓reduceIte, (hrep_thr2 0).1]
    simp
  exact ⟨M, w, α_thr, y, L, hα_lt, hw_pos, hNodup, hLE, hinv, by simp [L, hstks3],
    ⟨[0, 1, 2], by simp [L, hstks3], by decide⟩⟩

end ReplacementStacks

end Papers.arxiv_2102_04348
