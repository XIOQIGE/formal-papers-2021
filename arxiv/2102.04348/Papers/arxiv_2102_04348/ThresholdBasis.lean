module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348 (v1),
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning Threshold Weights and Replacement Bases (`w_i^*(e)`, `T_i`)

This module defines the `WithTop ℝ`-guarded spanning threshold weight
`Papers.arxiv_2102_04348.thresholdWeight` (whose real part is
`Papers.arxiv_2102_04348.realThreshold`) together with threshold-preserving independent bases
`Papers.arxiv_2102_04348.IsThresholdBasis` and canonical min-weight fundamental-circuit swaps
(`Papers.arxiv_2102_04348.replacedElem?`, `Papers.arxiv_2102_04348.updateThresholdBasis`),
establishing deletion invariance, greedy weighted optimality over independent sets, and exact
threshold-basis preservation upon arrivals.

## Main declarations

- `Papers.arxiv_2102_04348.realThreshold`, `Papers.arxiv_2102_04348.isGreatest_realThreshold`,
  `Papers.arxiv_2102_04348.thresholdWeight`: real and `WithTop ℝ`-valued spanning threshold
  weights (`⊤` iff `e ∈ M.closure ∅`, formalization Note 1 for loops), with full
  `@[simp]`/`_def`/`_iff`/monotonicity/congruence API.
- `Papers.arxiv_2102_04348.IsThresholdBasis`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.of_subset`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.congr_weights`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.thresholdWeight_eq`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.sum_le_sum_of_indep`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.sum_le_sum_of_subset_indep`: threshold bases,
  deletion invariance of threshold weights, and weighted optimality against independent sets.
- `Papers.arxiv_2102_04348.isLeast_fundCircuit_swap_weights_realThreshold`,
  `Papers.arxiv_2102_04348.replacedElem?`, `Papers.arxiv_2102_04348.updateThresholdBasis`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.update_insert`: equivalence with min-weight
  fundamental-circuit replacement (`\eqref{eq:adapt1}`) and arrival updates.
- `Papers.arxiv_2102_04348.exists_isThresholdBasis_fin2`,
  `Papers.arxiv_2102_04348.exists_not_isThresholdBasis_fin2`: nontrivial positive and negative
  witnesses on `Fin 2`.

## Source correspondence

In `arxiv.tex`:

- Algorithm `\ref{mlr2}` (``, line 386), Algorithm `\ref{ssmlr}` (``,
  line 755), Algorithm `\ref{ssmlrk}` (``, line 969):
  `Papers.arxiv_2102_04348.thresholdWeight`,
  `Papers.arxiv_2102_04348.isGreatest_realThreshold`.
- Equation `\eqref{eq:adapt1}` (lines 410–418):
  `Papers.arxiv_2102_04348.isLeast_fundCircuit_swap_weights_realThreshold`.
- Lemma `\ref{goodsubset}` (lines 518–534) & Lemma `\ref{streaming}` (lines 697–701):
  `Papers.arxiv_2102_04348.IsThresholdBasis`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.sum_le_sum_of_indep`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.sum_le_sum_of_subset_indep`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.thresholdWeight_eq`,
  `Papers.arxiv_2102_04348.IsThresholdBasis.update_insert`.

## Formalization notes

- **Note 1 (`arxiv.tex`, lines 386, 514, 755, 969)**: When `e` is a loop of `M`, the spanning
  threshold set `{θ ∈ ℝ | e ∈ M.closure {f ∈ S | θ ≤ w f}}` equals `ℝ` and has no real maximum.
  `Papers.arxiv_2102_04348.thresholdWeight` avoids taking a real value on loops by returning
  `⊤ : WithTop ℝ` iff `e ∈ M.closure ∅`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators
open Set Matroid

/-! ### 1. Threshold Weights (`w_i^*(e)`) -/

section ThresholdWeight

variable {α : Type*}

/-- Real part of the spanning threshold weight of `e` relative to `(M, S, w)`, defined as `max 0`
over weights `w f` (`f ∈ S`) whose level set `{g ∈ S | w f ≤ w g}` spans `e` in `M` (defaulting to
`0` when no such `f` exists or `e ∈ M.closure ∅`). See `Papers.arxiv_2102_04348.thresholdWeight`
for the canonical `WithTop ℝ` totalization returning `⊤` on loops. -/
noncomputable def realThreshold (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α) : ℝ :=
  let _ := Classical.propDecidable
  let cands : Finset ℝ :=
    (S.image w).filter fun θ ↦ e ∈ M.closure ((S.filter fun f ↦ θ ≤ w f : Finset α) : Set α)
  (insert (0 : ℝ) cands).max' (Finset.insert_nonempty 0 cands)

/-- Definitional formula for `Papers.arxiv_2102_04348.realThreshold`. -/
lemma realThreshold_def (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α)
    [DecidablePred fun θ : ℝ ↦
      e ∈ M.closure ((S.filter fun f ↦ θ ≤ w f : Finset α) : Set α)] :
    realThreshold M S w e =
      (insert (0 : ℝ) ((S.image w).filter fun θ ↦
        e ∈ M.closure ((S.filter fun f ↦ θ ≤ w f : Finset α) : Set α))).max'
        (Finset.insert_nonempty 0 _) := by
  classical
  dsimp only [realThreshold]
  congr 2
  ext θ
  simp only [Finset.mem_filter, Finset.mem_image]

/-- `realThreshold` is always nonnegative. -/
lemma realThreshold_nonneg (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α) :
    0 ≤ realThreshold M S w e :=
  Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _)

/-- Characterization of `r ≤ realThreshold M S w e` for `e ∉ M.closure ∅`: either `r ≤ 0` or `e`
lies in the `M`-closure of `{f ∈ S | r ≤ w f}`. -/
theorem le_realThreshold_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α}
    (he : e ∉ M.closure ∅) (r : ℝ) :
    r ≤ realThreshold M S w e ↔
      r ≤ 0 ∨ e ∈ M.closure ((S.filter fun f ↦ r ≤ w f : Finset α) : Set α) := by
  classical
  rw [realThreshold_def]
  let A : Finset α := S.filter fun f ↦ r ≤ w f
  let cands : Finset ℝ :=
    (S.image w).filter fun θ ↦ e ∈ M.closure ((S.filter fun f ↦ θ ≤ w f : Finset α) : Set α)
  change r ≤ (insert (0 : ℝ) cands).max' (Finset.insert_nonempty 0 cands) ↔
    r ≤ 0 ∨ e ∈ M.closure (A : Set α)
  constructor
  · intro hr
    rcases le_or_gt r 0 with hr0 | hrpos
    · exact Or.inl hr0
    · refine Or.inr ?_
      have hm := Finset.max'_mem (insert (0 : ℝ) cands) (Finset.insert_nonempty 0 cands)
      rcases Finset.mem_insert.mp hm with hm0 | hmc
      · linarith
      · have hθ := (Finset.mem_filter.mp hmc).2
        refine M.closure_mono ?_ hθ
        intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, A] at hf ⊢
        exact ⟨hf.1, hr.trans hf.2⟩
  · intro h
    rcases h with hr0 | heA
    · exact hr0.trans (Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self 0 cands))
    · have hAne : A.Nonempty := by
        by_contra hAE
        rw [Finset.not_nonempty_iff_eq_empty] at hAE
        rw [hAE, Finset.coe_empty] at heA
        exact he heA
      obtain ⟨f₀, hf₀A, hf₀min⟩ := A.exists_min_image w hAne
      have hf₀S : f₀ ∈ S := (Finset.mem_filter.mp hf₀A).1
      have hrf₀ : r ≤ w f₀ := (Finset.mem_filter.mp hf₀A).2
      have hA_eq : S.filter (fun f ↦ w f₀ ≤ w f) = A := by
        ext f
        simp only [Finset.mem_filter, A]
        exact ⟨fun ⟨hfS, hwf⟩ ↦ ⟨hfS, hrf₀.trans hwf⟩,
          fun ⟨hfS, hrf⟩ ↦ ⟨hfS, hf₀min f (Finset.mem_filter.mpr ⟨hfS, hrf⟩)⟩⟩
      have hmem : w f₀ ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem w hf₀S, hA_eq ▸ heA⟩
      exact hrf₀.trans (Finset.le_max' _ _ (Finset.mem_insert_of_mem hmem))

/-- Characterization of `realThreshold M S w e < r` for `e ∉ M.closure ∅`. -/
theorem realThreshold_lt_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α}
    (he : e ∉ M.closure ∅) (r : ℝ) :
    realThreshold M S w e < r ↔
      0 < r ∧ e ∉ M.closure ((S.filter fun f ↦ r ≤ w f : Finset α) : Set α) := by
  classical
  rw [← not_le, le_realThreshold_iff he, not_or, not_le]

/-- For any non-loop `e ∉ M.closure ∅`, `realThreshold M S w e` is the greatest element of
`{0} ∪ {θ : ℝ | e ∈ M.closure {f ∈ S | θ ≤ w f}}`. -/
theorem isGreatest_realThreshold {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α}
    (he : e ∉ M.closure ∅) :
    IsGreatest ({(0 : ℝ)} ∪ {θ : ℝ | e ∈ M.closure {f ∈ (S : Set α) | θ ≤ w f}})
      (realThreshold M S w e) := by
  classical
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (realThreshold_nonneg M S w e) with h0 | hpos
    · exact Or.inl h0.symm
    · have hmem := ((le_realThreshold_iff he (realThreshold M S w e)).mp le_rfl).resolve_left
        hpos.not_ge
      exact Or.inr (by simpa [Finset.coe_filter] using hmem)
  · rintro θ (hθ0 | hθcl)
    · rw [Set.mem_singleton_iff.mp hθ0]
      exact realThreshold_nonneg M S w e
    · refine (le_realThreshold_iff he θ).mpr (Or.inr ?_)
      simpa [Finset.coe_filter] using hθcl

/-- `realThreshold` vanishes on `∅`. -/
@[simp]
lemma realThreshold_empty (M : Matroid α) (w : α → ℝ) (e : α) :
    realThreshold M ∅ w e = 0 := by
  classical
  rw [realThreshold_def]
  simp

/-- Monotonicity of `realThreshold` in `S` when `e ∉ M.closure ∅`. -/
theorem realThreshold_mono {M : Matroid α} {S S' : Finset α} (hSS' : S ⊆ S') (w : α → ℝ)
    {e : α} (he : e ∉ M.closure ∅) :
    realThreshold M S w e ≤ realThreshold M S' w e := by
  classical
  refine (le_realThreshold_iff he _).mpr ?_
  rcases eq_or_lt_of_le (realThreshold_nonneg M S w e) with h0 | hpos
  · exact Or.inl h0.symm.le
  · have heS : e ∈ M.closure ((S.filter fun f ↦ realThreshold M S w e ≤ w f : Finset α) : Set α) :=
      ((le_realThreshold_iff he _).mp le_rfl).resolve_left hpos.not_ge
    refine Or.inr (M.closure_mono ?_ heS)
    intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter] at hf ⊢
    exact ⟨hSS' hf.1, hf.2⟩

/-- Congruence of `realThreshold` when `w` and `w'` agree on `S`. -/
lemma realThreshold_congr {M : Matroid α} {S : Finset α} {w w' : α → ℝ}
    (hw : ∀ f ∈ S, w f = w' f) (e : α) :
    realThreshold M S w e = realThreshold M S w' e := by
  classical
  rw [realThreshold_def, realThreshold_def]
  congr 2
  ext θ
  simp only [Finset.mem_filter, Finset.mem_image]
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨f, hf, hwf⟩ ↦ ⟨f, hf, hw f hf ▸ hwf⟩,
      fun ⟨f, hf, hwf⟩ ↦ ⟨f, hf, (hw f hf).symm ▸ hwf⟩⟩
  · have hfeq : (S.filter (fun f ↦ θ ≤ w f) : Set α) = S.filter (fun f ↦ θ ≤ w' f) := by
      ext f
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact and_congr_right fun hf ↦ by rw [hw f hf]
    rw [hfeq]

/-- `WithTop ℝ`-valued spanning threshold weight `w_i^*(e)` of `e` with respect to `(M, S, w)`:
returns `⊤` when `e ∈ M.closure ∅` (guarding loops against unbounded real thresholds), and
`realThreshold M S w e` otherwise. -/
noncomputable def thresholdWeight (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α) :
    WithTop ℝ :=
  let _ := Classical.propDecidable (e ∈ M.closure ∅)
  if e ∈ M.closure ∅ then ⊤ else (realThreshold M S w e : WithTop ℝ)

/-- Definitional formula for `Papers.arxiv_2102_04348.thresholdWeight`. -/
lemma thresholdWeight_def (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α)
    [Decidable (e ∈ M.closure ∅)] :
    thresholdWeight M S w e =
      if e ∈ M.closure ∅ then ⊤ else (realThreshold M S w e : WithTop ℝ) := by
  dsimp only [thresholdWeight]
  split_ifs <;> simp [*]

/-- `thresholdWeight M S w e = ⊤` if and only if `e` lies in `M.closure ∅`. -/
@[simp, grind =]
lemma thresholdWeight_eq_top_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α} :
    thresholdWeight M S w e = ⊤ ↔ e ∈ M.closure ∅ := by
  classical
  rw [thresholdWeight_def]
  split_ifs with he
  · simp [he]
  · simp [he]

/-- `thresholdWeight M S w e` equals `(realThreshold M S w e : WithTop ℝ)` whenever
`e ∉ M.closure ∅`. -/
lemma thresholdWeight_of_notMem_closure_empty {M : Matroid α} (S : Finset α) (w : α → ℝ) {e : α}
    (he : e ∉ M.closure ∅) :
    thresholdWeight M S w e = (realThreshold M S w e : WithTop ℝ) := by
  classical
  simp [thresholdWeight_def, he]

/-- `thresholdWeight` is always nonnegative. -/
lemma thresholdWeight_nonneg (M : Matroid α) (S : Finset α) (w : α → ℝ) (e : α) :
    0 ≤ thresholdWeight M S w e := by
  classical
  rw [thresholdWeight_def]
  split_ifs with he
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (realThreshold_nonneg M S w e)

/-- On the empty set `∅`, `thresholdWeight` is `0` on non-loops. -/
@[simp]
lemma thresholdWeight_empty {M : Matroid α} {w : α → ℝ} {e : α} (he : e ∉ M.closure ∅) :
    thresholdWeight M ∅ w e = 0 := by
  rw [thresholdWeight_of_notMem_closure_empty _ _ he, realThreshold_empty]
  rfl

/-- Characterization of `(r : WithTop ℝ) ≤ thresholdWeight M S w e` for `e ∉ M.closure ∅`. -/
theorem coe_le_thresholdWeight_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α}
    (he : e ∉ M.closure ∅) (r : ℝ) :
    (r : WithTop ℝ) ≤ thresholdWeight M S w e ↔
      r ≤ 0 ∨ e ∈ M.closure ((S.filter fun f ↦ r ≤ w f : Finset α) : Set α) := by
  classical
  rw [thresholdWeight_of_notMem_closure_empty _ _ he, WithTop.coe_le_coe,
    le_realThreshold_iff he]

/-- Characterization of `thresholdWeight M S w e < (r : WithTop ℝ)`. -/
theorem thresholdWeight_lt_coe_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {e : α} (r : ℝ) :
    thresholdWeight M S w e < (r : WithTop ℝ) ↔
      e ∉ M.closure ∅ ∧ 0 < r ∧
        e ∉ M.closure ((S.filter fun f ↦ r ≤ w f : Finset α) : Set α) := by
  classical
  by_cases he : e ∈ M.closure ∅
  · simp [thresholdWeight_eq_top_iff.mpr he, he]
  · rw [thresholdWeight_of_notMem_closure_empty _ _ he, WithTop.coe_lt_coe,
      realThreshold_lt_iff he]
    have hfeq : (S.filter (fun f ↦ r ≤ w f) : Set α) = ({f ∈ S | r ≤ w f} : Set α) := by
      ext f; simp
    rw [hfeq]
    exact ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩

/-- Monotonicity of `thresholdWeight` with respect to `S`. -/
theorem thresholdWeight_mono {M : Matroid α} {S S' : Finset α} (hSS' : S ⊆ S') (w : α → ℝ)
    (e : α) :
    thresholdWeight M S w e ≤ thresholdWeight M S' w e := by
  by_cases he : e ∈ M.closure ∅
  · simp [thresholdWeight_eq_top_iff.mpr he]
  · rw [thresholdWeight_of_notMem_closure_empty _ _ he,
      thresholdWeight_of_notMem_closure_empty _ _ he, WithTop.coe_le_coe]
    exact realThreshold_mono hSS' w he

/-- Congruence of `thresholdWeight` when `w` and `w'` agree on `S`. -/
lemma thresholdWeight_congr {M : Matroid α} {S : Finset α} {w w' : α → ℝ}
    (hw : ∀ f ∈ S, w f = w' f) (e : α) :
    thresholdWeight M S w e = thresholdWeight M S w' e := by
  by_cases he : e ∈ M.closure ∅
  · simp [thresholdWeight_eq_top_iff.mpr he]
  · rw [thresholdWeight_of_notMem_closure_empty _ _ he,
      thresholdWeight_of_notMem_closure_empty _ _ he, realThreshold_congr hw e]

/-- Combined monotonicity and agreement congruence for `thresholdWeight`: if `S ⊆ S'` and
`w f = w' f` for all `f ∈ S`, then `thresholdWeight M S w e ≤ thresholdWeight M S' w' e`. -/
theorem thresholdWeight_mono_congr {M : Matroid α} {S S' : Finset α} (hSS' : S ⊆ S')
    {w w' : α → ℝ} (hw : ∀ f ∈ S, w f = w' f) (e : α) :
    thresholdWeight M S w e ≤ thresholdWeight M S' w' e :=
  (thresholdWeight_congr hw e).trans_le (thresholdWeight_mono hSS' w' e)

end ThresholdWeight

/-! ### 2. Threshold Bases and Min-Weight Fundamental-Circuit Replacement -/

section ThresholdBasis

variable {α : Type*}

/-- An `M`-independent subset `T ⊆ S` is a *threshold basis* of `(S, w)` in `M` if every level set
`{f ∈ S | θ ≤ w f}` lies in the closure of `{f ∈ T | θ ≤ w f}` for all real thresholds `θ`. -/
structure IsThresholdBasis (M : Matroid α) (S : Finset α) (w : α → ℝ) (T : Finset α) : Prop where
  /-- `T` is a subset of `S`. -/
  subset : T ⊆ S
  /-- `T` is independent in `M`. -/
  indep : M.Indep (T : Set α)
  /-- Every upper level set of `(S, w)` is spanned by the corresponding level set of `(T, w)`. -/
  spans_ge : ∀ θ : ℝ,
    {f ∈ (S : Set α) | θ ≤ w f} ⊆ M.closure {f ∈ (T : Set α) | θ ≤ w f}

/-- Equivalence characterization of `Papers.arxiv_2102_04348.IsThresholdBasis`. -/
@[simp, grind =]
lemma isThresholdBasis_iff {M : Matroid α} {S : Finset α} {w : α → ℝ} {T : Finset α} :
    IsThresholdBasis M S w T ↔
      T ⊆ S ∧ M.Indep (T : Set α) ∧
        ∀ θ : ℝ, {f ∈ (S : Set α) | θ ≤ w f} ⊆ M.closure {f ∈ (T : Set α) | θ ≤ w f} :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The empty finset is a threshold basis of `∅`. -/
lemma isThresholdBasis_empty (M : Matroid α) (w : α → ℝ) :
    IsThresholdBasis M ∅ w ∅ :=
  ⟨Finset.Subset.refl _, by simp, fun _ _ hf ↦ False.elim (by simpa using hf.1)⟩

/-- Deleting elements outside a threshold basis `T` preserves `IsThresholdBasis`. -/
theorem IsThresholdBasis.of_subset {M : Matroid α} {S S' : Finset α} {w : α → ℝ} {T : Finset α}
    (hT : IsThresholdBasis M S w T) (hTS' : T ⊆ S') (hS'S : S' ⊆ S) :
    IsThresholdBasis M S' w T :=
  ⟨hTS', hT.indep, fun θ _ hf ↦ hT.spans_ge θ ⟨hS'S hf.1, hf.2⟩⟩

/-- Congruence of `IsThresholdBasis` when `w` and `w'` agree on `S`. -/
theorem IsThresholdBasis.congr_weights {M : Matroid α} {S : Finset α} {w w' : α → ℝ}
    {T : Finset α} (hT : IsThresholdBasis M S w T) (hw : ∀ f ∈ S, w f = w' f) :
    IsThresholdBasis M S w' T := by
  refine ⟨hT.subset, hT.indep, fun θ f ⟨hfS, hθ⟩ ↦ ?_⟩
  have hf' : f ∈ M.closure {g ∈ (T : Set α) | θ ≤ w g} :=
    hT.spans_ge θ ⟨hfS, (hw f hfS).symm ▸ hθ⟩
  refine M.closure_mono ?_ hf'
  intro g hg
  exact ⟨hg.1, hw g (hT.subset hg.1) ▸ hg.2⟩

/-- **Threshold invariance**: if `T` is a threshold basis of `(S, w)` in `M`, then `S` and `T`
yield identical `thresholdWeight` for every element `e`. -/
theorem IsThresholdBasis.thresholdWeight_eq {M : Matroid α} {S : Finset α} {w : α → ℝ}
    {T : Finset α} (hT : IsThresholdBasis M S w T) (e : α) :
    thresholdWeight M S w e = thresholdWeight M T w e := by
  classical
  refine le_antisymm ?_ (thresholdWeight_mono hT.subset w e)
  by_cases he : e ∈ M.closure ∅
  · simp [thresholdWeight_eq_top_iff.mpr he]
  · rw [thresholdWeight_of_notMem_closure_empty _ _ he, coe_le_thresholdWeight_iff he]
    rcases eq_or_lt_of_le (realThreshold_nonneg M S w e) with h0 | hpos
    · exact Or.inl h0.symm.le
    · have heS :
          e ∈ M.closure ((S.filter fun f ↦ realThreshold M S w e ≤ w f : Finset α) : Set α) :=
        ((le_realThreshold_iff he _).mp le_rfl).resolve_left hpos.not_ge
      refine Or.inr (M.closure_subset_closure_of_subset_closure ?_ heS)
      intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter] at hf
      have hsub := hT.spans_ge (realThreshold M S w e) hf
      refine M.closure_mono ?_ hsub
      intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact hg

private noncomputable def posSum (X : Finset α) (w : α → ℝ) : ℝ :=
  ∑ e ∈ X, max (w e) 0

private lemma posSum_nonneg (X : Finset α) (w : α → ℝ) : 0 ≤ posSum X w :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

private lemma sum_le_posSum (X : Finset α) (w : α → ℝ) : ∑ e ∈ X, w e ≤ posSum X w :=
  Finset.sum_le_sum fun _ _ ↦ le_max_left _ _

private lemma posSum_eq_sum_of_nonneg {X : Finset α} {w : α → ℝ} (hw : ∀ e ∈ X, 0 ≤ w e) :
    posSum X w = ∑ e ∈ X, w e :=
  Finset.sum_congr rfl fun e he ↦ max_eq_left (hw e he)

private lemma posSum_peel_eq {U X : Finset α} (hXU : X ⊆ U) (w : α → ℝ) {m : ℝ}
    (hm_nonneg : 0 ≤ m) (hm : ∀ e ∈ U, 0 < w e → m ≤ w e) :
    posSum X w = posSum X (fun e ↦ w e - m) + m * ((X.filter fun e ↦ m ≤ w e).card : ℝ) := by
  classical
  have hcard : m * ((X.filter fun e ↦ m ≤ w e).card : ℝ) =
      ∑ e ∈ X, if m ≤ w e then m else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_comm]
  rw [hcard, posSum, posSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  by_cases hme : m ≤ w e
  · have hpos : 0 ≤ w e := hm_nonneg.trans hme
    have hm0 : 0 ≤ w e - m := sub_nonneg.mpr hme
    simp only [hme, ↓reduceIte, max_eq_left hpos, max_eq_left hm0]
    ring
  · have hwm : w e < m := lt_of_not_ge hme
    have hw0 : w e ≤ 0 := by
      by_contra! hgt
      exact hwm.not_ge (hm e (hXU he) hgt)
    have hsub0 : w e - m ≤ 0 := sub_nonpos.mpr hwm.le
    simp only [hme, ↓reduceIte, max_eq_right hw0, max_eq_right hsub0, add_zero]

private lemma posSum_le_of_forall_card_filter_le_aux :
    ∀ n : ℕ, ∀ U I T : Finset α, ∀ w : α → ℝ,
      (let _ := Classical.propDecidable; (U.filter fun e ↦ 0 < w e).card) = n →
      I ⊆ U → T ⊆ U →
      (∀ θ : ℝ, 0 < θ →
        (let _ := Classical.propDecidable; (I.filter fun e ↦ θ ≤ w e).card) ≤
        (let _ := Classical.propDecidable; (T.filter fun e ↦ θ ≤ w e).card)) →
      posSum I w ≤ posSum T w := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U I T w hcard hIU hTU hfilt
    by_cases hn : n = 0
    · subst hn
      have hne : (U.filter fun e ↦ 0 < w e) = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
      have hI0 : posSum I w = 0 := Finset.sum_eq_zero fun e heI ↦ by
        have hle0 : w e ≤ 0 := by
          by_contra! hgt
          have hmem : e ∈ U.filter (fun x ↦ 0 < w x) := Finset.mem_filter.mpr ⟨hIU heI, hgt⟩
          rw [hne] at hmem
          exact Finset.notMem_empty e hmem
        exact max_eq_right hle0
      rw [hI0]
      exact posSum_nonneg T w
    · set posU : Finset α := U.filter fun e ↦ 0 < w e
      have hposU_ne : posU.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hn
        rw [← hcard]
        simpa [posU] using congrArg Finset.card hemp
      obtain ⟨m_el, hm_el, hm_min⟩ := posU.exists_min_image w hposU_ne
      set m : ℝ := w m_el
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm_el).2
      have hm_lb : ∀ e ∈ U, 0 < w e → m ≤ w e := fun e heU hepos ↦
        hm_min e (Finset.mem_filter.mpr ⟨heU, hepos⟩)
      let w' : α → ℝ := fun e ↦ w e - m
      have hsub_pos : (U.filter fun e ↦ 0 < w' e) ⊂ posU := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨m_el, hm_el, ?_⟩
          simp [w', m]
        · intro e he
          simp only [Finset.mem_filter, w', posU] at he ⊢
          exact ⟨he.1, by linarith⟩
      have hcard_lt : (U.filter fun e ↦ 0 < w' e).card < n := by
        have hc : posU.card = n := by simpa [posU] using hcard
        rw [← hc]
        exact Finset.card_lt_card hsub_pos
      have hfilt' : ∀ θ : ℝ, 0 < θ →
          (I.filter fun e ↦ θ ≤ w' e).card ≤ (T.filter fun e ↦ θ ≤ w' e).card := by
        intro θ hθ
        have hIeq : I.filter (fun e ↦ θ ≤ w' e) = I.filter (fun e ↦ θ + m ≤ w e) := by
          ext e; simp only [Finset.mem_filter, w']; exact and_congr_right fun _ ↦ le_sub_iff_add_le
        have hTeq : T.filter (fun e ↦ θ ≤ w' e) = T.filter (fun e ↦ θ + m ≤ w e) := by
          ext e; simp only [Finset.mem_filter, w']; exact and_congr_right fun _ ↦ le_sub_iff_add_le
        rw [hIeq, hTeq]
        simpa using hfilt (θ + m) (by linarith)
      have hrec := ih _ hcard_lt U I T w' rfl hIU hTU (fun θ hθ ↦ by simpa using hfilt' θ hθ)
      rw [posSum_peel_eq hIU w hm_pos.le hm_lb, posSum_peel_eq hTU w hm_pos.le hm_lb]
      have hcard_m : (I.filter fun e ↦ m ≤ w e).card ≤ (T.filter fun e ↦ m ≤ w e).card := by
        simpa using hfilt m hm_pos
      exact add_le_add hrec (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_m) hm_pos.le)

/-- **Weighted optimality from threshold bases**: if `T` is a threshold basis of `(S, w)` in `M`,
`w` is nonnegative on `T`, and `I` is an `M`-independent finset whose elements outside `S` satisfy
`(w e : WithTop ℝ) ≤ thresholdWeight M S w e`, then `∑ e ∈ I, w e ≤ ∑ e ∈ T, w e`. -/
theorem IsThresholdBasis.sum_le_sum_of_indep {M : Matroid α} {S T I : Finset α} {w : α → ℝ}
    (hT : IsThresholdBasis M S w T) (hw : ∀ e ∈ T, 0 ≤ w e)
    (hI : M.Indep (I : Set α))
    (hI_ext : ∀ e ∈ I, e ∉ S → (w e : WithTop ℝ) ≤ thresholdWeight M S w e) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ T, w e := by
  classical
  have hcard : ∀ θ : ℝ, 0 < θ →
      (I.filter fun e ↦ θ ≤ w e).card ≤ (T.filter fun e ↦ θ ≤ w e).card := by
    intro θ hθ
    set Iθ : Finset α := I.filter fun e ↦ θ ≤ w e
    set Tθ : Finset α := T.filter fun e ↦ θ ≤ w e
    have hIθ_ind : M.Indep (Iθ : Set α) :=
      hI.subset (Finset.coe_subset.mpr (Finset.filter_subset _ I))
    have hTθ_ind : M.Indep (Tθ : Set α) :=
      hT.indep.subset (Finset.coe_subset.mpr (Finset.filter_subset _ T))
    have hcl : (Iθ : Set α) ⊆ M.closure (Tθ : Set α) := by
      intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Iθ] at he
      by_cases heS : e ∈ S
      · simpa [Tθ] using hT.spans_ge θ ⟨heS, he.2⟩
      · have he_nl : e ∉ M.closure ∅ :=
          (M.empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
            (hI.subset_ground he.1)).mpr (by simpa using hI.subset (singleton_subset_iff.mpr he.1))
        have hle := (coe_le_thresholdWeight_iff he_nl θ).mp
          ((WithTop.coe_le_coe.mpr he.2).trans (hI_ext e he.1 heS))
        have heS_cl := hle.resolve_left hθ.not_ge
        refine M.closure_subset_closure_of_subset_closure ?_ heS_cl
        intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter] at hf
        simpa [Tθ] using hT.spans_ge θ hf
    rw [← Nat.cast_le (α := ℕ∞), ← encard_coe_eq_coe_finsetCard Iθ,
      ← encard_coe_eq_coe_finsetCard Tθ, ← hIθ_ind.eRk_eq_encard, ← hTθ_ind.eRk_eq_encard]
    exact (M.eRk_mono hcl).trans_eq (M.eRk_closure_eq (Tθ : Set α))
  calc
    ∑ e ∈ I, w e ≤ posSum I w := sum_le_posSum I w
    _ ≤ posSum T w := by
      simpa using posSum_le_of_forall_card_filter_le_aux _ (I ∪ T) I T w rfl
        Finset.subset_union_left Finset.subset_union_right (fun θ hθ ↦ by simpa using hcard θ hθ)
    _ = ∑ e ∈ T, w e := posSum_eq_sum_of_nonneg hw

/-- **Weighted optimality over independent subsets of `S`**: if `T` is a threshold basis of
`(S, w)` in `M` with `w ≥ 0` on `T`, then `T` maximizes `∑ e ∈ I, w e` over all `M`-independent
subsets `I ⊆ S`. -/
theorem IsThresholdBasis.sum_le_sum_of_subset_indep {M : Matroid α} {S T I : Finset α} {w : α → ℝ}
    (hT : IsThresholdBasis M S w T) (hw : ∀ e ∈ T, 0 ≤ w e) (hIS : I ⊆ S)
    (hI : M.Indep (I : Set α)) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ T, w e :=
  hT.sum_le_sum_of_indep hw hI fun _ heI heS ↦ False.elim (heS (hIS heI))

end ThresholdBasis

/-! ### 3. Min-Weight Fundamental-Circuit Swaps (`\eqref{eq:adapt1}`) -/

section Replacement

variable {α : Type*}

/-- If `T` is `M`-independent with nonnegative weights, `e ∈ M.E \ (T ∪ M.closure ∅)`, and
`insert e (T : Set α)` is dependent, then there exists `f ∈ T` with `w f = realThreshold M T w e`
whose removal makes `insert e ((T : Set α) \ {f})` independent in `M`. -/
theorem exists_swap_of_not_insert_indep {M : Matroid α} {T : Finset α} {w : α → ℝ} {e : α}
    (hT : M.Indep (T : Set α)) (hw : ∀ f ∈ T, 0 ≤ w f) (heE : e ∈ M.E)
    (he_nl : e ∉ M.closure ∅) (heT : e ∉ T) (hnot : ¬ M.Indep (insert e (T : Set α))) :
    ∃ f ∈ T, M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = realThreshold M T w e := by
  classical
  set θ : ℝ := realThreshold M T w e
  set T_ge : Finset α := T.filter fun x ↦ θ ≤ w x
  set T_gt : Finset α := T.filter fun x ↦ θ < w x
  have hecl_T : e ∈ M.closure (T : Set α) :=
    not_not.mp fun hnc ↦ hnot ((hT.notMem_closure_iff_of_notMem heT heE).mp hnc)
  have hecl_ge : e ∈ M.closure (T_ge : Set α) := by
    rcases eq_or_lt_of_le (realThreshold_nonneg M T w e) with h0 | hpos
    · have hTeq : T_ge = T := Finset.filter_true_of_mem fun x hx ↦ by
        change realThreshold M T w e ≤ w x
        rw [← h0]
        exact hw x hx
      simpa [hTeq] using hecl_T
    · exact ((le_realThreshold_iff he_nl θ).mp le_rfl).resolve_left hpos.not_ge
  have hecl_gt : e ∉ M.closure (T_gt : Set α) := by
    intro hgt
    by_cases hne : T_gt.Nonempty
    · obtain ⟨m_el, hm_el, hm_min⟩ := T_gt.exists_min_image w hne
      have hθm : θ < w m_el := (Finset.mem_filter.mp hm_el).2
      have hcl : e ∈ M.closure ((T.filter fun x ↦ w m_el ≤ w x : Finset α) : Set α) := by
        refine M.closure_mono (fun x hx ↦ ?_) hgt
        simp only [Finset.mem_coe, Finset.mem_filter, T_gt] at hx ⊢
        exact ⟨hx.1, hm_min x (Finset.mem_filter.mpr hx)⟩
      exact hθm.not_ge ((le_realThreshold_iff he_nl (w m_el)).mpr (Or.inr hcl))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.coe_empty] at hgt
      exact he_nl hgt
  have hTge_ind : M.Indep (T_ge : Set α) :=
    hT.subset (Finset.coe_subset.mpr (Finset.filter_subset _ T))
  have hTgt_ind : M.Indep (T_gt : Set α) :=
    hT.subset (Finset.coe_subset.mpr (Finset.filter_subset _ T))
  have he_not_Tgt : e ∉ (T_gt : Set α) := fun h ↦ heT (Finset.filter_subset _ T h)
  have he_not_Tge : e ∉ (T_ge : Set α) := fun h ↦ heT (Finset.filter_subset _ T h)
  have h_gt_ins_ind : M.Indep (insert e (T_gt : Set α)) :=
    (hTgt_ind.notMem_closure_iff_of_notMem he_not_Tgt heE).mp hecl_gt
  have h_gt_sub_ge : insert e (T_gt : Set α) ⊆ insert e (T_ge : Set α) :=
    insert_subset_insert fun _ hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.le⟩
  obtain ⟨B, hB, hgtB⟩ := h_gt_ins_ind.subset_isBasis_of_subset h_gt_sub_ge
    (insert_subset heE hTge_ind.subset_ground)
  have hTge_bas : M.IsBasis (T_ge : Set α) (insert e (T_ge : Set α)) :=
    hTge_ind.isBasis_of_subset_of_subset_closure (subset_insert e _)
      (insert_subset hecl_ge (M.subset_closure _ hTge_ind.subset_ground))
  have hB_encard : B.encard = (T_ge : Set α).encard := by
    rw [hB.encard_eq_eRk, ← hTge_bas.encard_eq_eRk]
  have hf_ex : ∃ f ∈ T_ge, f ∉ B := by
    by_contra! hall
    have hsub : insert e (T_ge : Set α) ⊆ B :=
      insert_subset (hgtB (mem_insert e _)) hall
    have hB_eq : B = insert e (T_ge : Set α) := Subset.antisymm hB.subset hsub
    have henc_eq : (insert e (T_ge : Set α)).encard = (T_ge : Set α).encard := by
      rw [← hB_eq, hB_encard]
    rw [encard_insert_of_notMem he_not_Tge, encard_coe_eq_coe_finsetCard T_ge,
      ← Nat.cast_add_one, Nat.cast_inj] at henc_eq
    omega
  obtain ⟨f, hfTge, hfB⟩ := hf_ex
  have hfT : f ∈ T := (Finset.mem_filter.mp hfTge).1
  have hθf : θ ≤ w f := (Finset.mem_filter.mp hfTge).2
  have hfnotgt : f ∉ T_gt := fun hfgt ↦ hfB (hgtB (mem_insert_of_mem e hfgt))
  have hwfeq : w f = θ := le_antisymm (not_lt.mp fun hlt ↦
    hfnotgt (Finset.mem_filter.mpr ⟨hfT, hlt⟩)) hθf
  refine ⟨f, hfT, ?_, hwfeq⟩
  have hB_sub : B ⊆ insert e ((T_ge : Set α) \ {f}) := by
    intro x hxB
    rcases mem_insert_iff.mp (hB.subset hxB) with hxe | hxTge
    · rw [hxe]; exact mem_insert e _
    · exact mem_insert_of_mem e ⟨hxTge, fun hxf ↦ hfB (hxf ▸ hxB)⟩
  have hsub_fin : (insert e ((T_ge : Set α) \ {f})).Finite :=
    (T_ge.finite_toSet.subset sdiff_subset).insert e
  have hB_eq : B = insert e ((T_ge : Set α) \ {f}) := by
    refine (hsub_fin.subset hB_sub).eq_of_subset_of_encard_le hB_sub ?_
    have he_not_erase : e ∉ (T_ge : Set α) \ {f} := fun h ↦ he_not_Tge h.1
    have hcard_rhs : (insert e ((T_ge : Set α) \ {f})).encard = (T_ge : Set α).encard := by
      rw [encard_insert_of_notMem he_not_erase,
        encard_sdiff_singleton_add_one (show f ∈ (T_ge : Set α) from hfTge)]
    rw [hB_encard, hcard_rhs]
  by_contra hdep
  have hT_sdiff_ind : M.Indep ((T : Set α) \ {f}) := hT.subset sdiff_subset
  have he_not_sdiff : e ∉ (T : Set α) \ {f} := fun h ↦ heT h.1
  have he_cl_sdiff : e ∈ M.closure ((T : Set α) \ {f}) :=
    not_not.mp fun hnc ↦ hdep ((hT_sdiff_ind.notMem_closure_iff_of_notMem he_not_sdiff heE).mp hnc)
  have hB_sub_cl : B ⊆ M.closure ((T : Set α) \ {f}) := by
    rw [hB_eq]
    intro x hx
    rcases mem_insert_iff.mp hx with hxe | hx_ge
    · exact hxe ▸ he_cl_sdiff
    · exact M.mem_closure_of_mem ⟨Finset.filter_subset _ T hx_ge.1, hx_ge.2⟩
        hT_sdiff_ind.subset_ground
  have hf_cl_sdiff : f ∈ M.closure ((T : Set α) \ {f}) :=
    M.closure_subset_closure_of_subset_closure hB_sub_cl
      (hB.subset_closure (mem_insert_of_mem e hfTge))
  have hT_ins : insert f ((T : Set α) \ {f}) = (T : Set α) := insert_sdiff_self_of_mem hfT
  exact (hT_sdiff_ind.notMem_closure_iff_of_notMem (fun h ↦ h.2 rfl)
    (hT.subset_ground hfT)).mpr (by simpa [hT_ins] using hT) hf_cl_sdiff

/-- If `e ∉ T` and `insert e (T : Set α)` is independent in `M`, then
`realThreshold M T w e = 0`. -/
theorem realThreshold_eq_zero_of_insert_indep {M : Matroid α} {T : Finset α} {w : α → ℝ} {e : α}
    (heT : e ∉ T) (hins : M.Indep (insert e (T : Set α))) :
    realThreshold M T w e = 0 := by
  refine le_antisymm ?_ (realThreshold_nonneg M T w e)
  by_contra! hpos
  have he_nl : e ∉ M.closure ∅ := fun hcl ↦
    ((M.empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
      (hins.subset_ground (mem_insert e _))).mpr
        (by simpa using hins.subset (singleton_subset_iff.mpr (mem_insert e _)))) hcl
  have he_cl :
      e ∈ M.closure ((T.filter fun f ↦ realThreshold M T w e ≤ w f : Finset α) : Set α) :=
    ((le_realThreshold_iff he_nl _).mp le_rfl).resolve_left hpos.not_ge
  have he_cl_T : e ∈ M.closure (T : Set α) :=
    M.closure_mono (Finset.coe_subset.mpr (Finset.filter_subset _ T)) he_cl
  exact ((hins.subset (subset_insert e _)).notMem_closure_iff_of_notMem heT
    (hins.subset_ground (mem_insert e _))).mpr hins he_cl_T

/-- Minimum fundamental-circuit swap weight characterization: if `T` is a threshold basis of
`(S, w)` in `M`, `w ≥ 0` on `S`, `e ∈ M.E \ (S ∪ M.closure ∅)`, and
`¬ M.Indep (insert e (T : Set α))`, then `realThreshold M S w e` is the minimum of `w f` over
elements `f ∈ T` satisfying `M.Indep (insert e ((T : Set α) \ {f}))`. -/
theorem isLeast_fundCircuit_swap_weights_realThreshold {M : Matroid α} {S T : Finset α}
    {w : α → ℝ} {e : α} (hT : IsThresholdBasis M S w T) (hwS : ∀ f ∈ S, 0 ≤ w f)
    (heE : e ∈ M.E) (he_nl : e ∉ M.closure ∅) (heS : e ∉ S)
    (hnot : ¬ M.Indep (insert e (T : Set α))) :
    IsLeast {r : ℝ | ∃ f ∈ T, M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = r}
      (realThreshold M S w e) := by
  have htw := hT.thresholdWeight_eq e
  rw [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
    thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
  rw [htw]
  refine ⟨?_, ?_⟩
  · exact exists_swap_of_not_insert_indep hT.indep (fun f hf ↦ hwS f (hT.subset hf)) heE he_nl
      (fun h ↦ heS (hT.subset h)) hnot
  · rintro r ⟨f, hfT, hswap, rfl⟩
    by_contra! hlt
    have hθ_pos : 0 < realThreshold M T w e := (hwS f (hT.subset hfT)).trans_lt hlt
    have he_cl :
        e ∈ M.closure ((T.filter fun g ↦ realThreshold M T w e ≤ w g : Finset α) : Set α) :=
      ((le_realThreshold_iff he_nl _).mp le_rfl).resolve_left hθ_pos.not_ge
    have hsub : ((T.filter fun g ↦ realThreshold M T w e ≤ w g : Finset α) : Set α) ⊆
        (T : Set α) \ {f} := by
      intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter] at hg
      exact ⟨hg.1, fun hgf ↦ hlt.not_ge (hgf ▸ hg.2)⟩
    have he_cl_sdiff : e ∈ M.closure ((T : Set α) \ {f}) := M.closure_mono hsub he_cl
    exact ((hT.indep.subset sdiff_subset).notMem_closure_iff_of_notMem
      (fun h ↦ heS (hT.subset h.1)) heE).mpr hswap he_cl_sdiff

/-- Canonical witness selecting a minimum-`w` element `f ∈ T` whose removal leaves
`insert e ((T : Set α) \ {f})` independent in `M` (`none` when `insert e (T : Set α)` is
already independent or no swap exists). -/
noncomputable def replacedElem? (M : Matroid α) (T : Finset α) (w : α → ℝ) (e : α) : Option α :=
  let _ := Classical.propDecidable
  if h : ¬ M.Indep (insert e (T : Set α)) ∧
      ∃ f ∈ T, M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = realThreshold M T w e then
    some (Classical.choose h.2)
  else none

/-- Unfolding lemma for `Papers.arxiv_2102_04348.replacedElem?` when `insert e (T : Set α)` is
independent. -/
lemma replacedElem?_eq_none_of_indep {M : Matroid α} {T : Finset α} (w : α → ℝ) {e : α}
    (hins : M.Indep (insert e (T : Set α))) :
    replacedElem? M T w e = none := by
  dsimp only [replacedElem?]
  split_ifs with hcond
  · exact False.elim (hcond.1 hins)
  · rfl

/-- Specification of `Papers.arxiv_2102_04348.replacedElem?`: when
`replacedElem? M T w e = some f`, we have `¬ M.Indep (insert e (T : Set α))`, `f ∈ T`,
`M.Indep (insert e ((T : Set α) \ {f}))`, and `w f = realThreshold M T w e`. -/
lemma replacedElem?_eq_some_spec {M : Matroid α} {T : Finset α} {w : α → ℝ} {e f : α}
    (h : replacedElem? M T w e = some f) :
    ¬ M.Indep (insert e (T : Set α)) ∧ f ∈ T ∧
      M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = realThreshold M T w e := by
  dsimp only [replacedElem?] at h
  split_ifs at h with hcond
  have hch := Classical.choose_spec hcond.2
  obtain rfl : Classical.choose hcond.2 = f := Option.some.inj h
  exact ⟨hcond.1, hch⟩

/-- When `T` is independent with nonnegative weights and `e ∈ M.E \ (T ∪ M.closure ∅)` makes
`insert e (T : Set α)` dependent, `replacedElem? M T w e` returns `some f` for some `f ∈ T`. -/
lemma replacedElem?_eq_some_of_not_insert_indep {M : Matroid α} {T : Finset α} {w : α → ℝ} {e : α}
    (hT : M.Indep (T : Set α)) (hw : ∀ f ∈ T, 0 ≤ w f) (heE : e ∈ M.E)
    (he_nl : e ∉ M.closure ∅) (heT : e ∉ T) (hnot : ¬ M.Indep (insert e (T : Set α))) :
    ∃ f ∈ T, replacedElem? M T w e = some f ∧
      M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = realThreshold M T w e := by
  have hex := exists_swap_of_not_insert_indep hT hw heE he_nl heT hnot
  dsimp only [replacedElem?]
  split_ifs with hcond
  · have hch := Classical.choose_spec hcond.2
    exact ⟨Classical.choose hcond.2, hch.1, rfl, hch.2⟩
  · exact False.elim (hcond ⟨hnot, hex⟩)

/-- Congruence of `Papers.arxiv_2102_04348.replacedElem?` when `w` and `w'` agree on `T`. -/
lemma replacedElem?_congr {M : Matroid α} {T : Finset α} {w w' : α → ℝ}
    (hw : ∀ f ∈ T, w f = w' f) (e : α) :
    replacedElem? M T w e = replacedElem? M T w' e := by
  have hrt := realThreshold_congr (M := M) hw e
  have hpred : (fun f ↦ f ∈ T ∧ M.Indep (insert e ((T : Set α) \ {f})) ∧
        w f = realThreshold M T w e) =
      (fun f ↦ f ∈ T ∧ M.Indep (insert e ((T : Set α) \ {f})) ∧
        w' f = realThreshold M T w' e) :=
    funext fun f ↦ propext (and_congr_right fun hf ↦ and_congr_right fun _ ↦ by rw [hw f hf, hrt])
  have hcon : (¬ M.Indep (insert e (T : Set α)) ∧
      ∃ f, f ∈ T ∧ M.Indep (insert e ((T : Set α) \ {f})) ∧ w f = realThreshold M T w e) =
      (¬ M.Indep (insert e (T : Set α)) ∧
        ∃ f, f ∈ T ∧ M.Indep (insert e ((T : Set α) \ {f})) ∧
          w' f = realThreshold M T w' e) := by
    rw [hpred]
  dsimp only [replacedElem?]
  split_ifs with h1 h2 h2
  · congr 1
    simp only [hpred]
  · exact False.elim (h2 (hcon ▸ h1))
  · exact False.elim (h1 (hcon.symm ▸ h2))
  · rfl

/-- Updating a threshold basis `T` upon inserting `e`: returns `insert e T` if `insert e T` is
independent (`replacedElem? = none`), or `insert e (T.erase f)` when `replacedElem? = some f`. -/
noncomputable def updateThresholdBasis [DecidableEq α] (M : Matroid α) (T : Finset α) (w : α → ℝ)
    (e : α) : Finset α :=
  match replacedElem? M T w e with
  | none => insert e T
  | some f => insert e (T.erase f)

/-- Congruence of `Papers.arxiv_2102_04348.updateThresholdBasis` when `w` and `w'` agree on
`T`. -/
lemma updateThresholdBasis_congr [DecidableEq α] {M : Matroid α} {T : Finset α} {w w' : α → ℝ}
    (hw : ∀ f ∈ T, w f = w' f) (e : α) :
    updateThresholdBasis M T w e = updateThresholdBasis M T w' e := by
  dsimp only [updateThresholdBasis]
  rw [replacedElem?_congr hw e]

/-- Unfolding lemma for `Papers.arxiv_2102_04348.updateThresholdBasis` when
`replacedElem? M T w e = none`. -/
lemma updateThresholdBasis_eq_insert_of_none [DecidableEq α] {M : Matroid α} {T : Finset α}
    {w : α → ℝ} {e : α} (h : replacedElem? M T w e = none) :
    updateThresholdBasis M T w e = insert e T := by
  dsimp only [updateThresholdBasis]
  rw [h]

/-- Unfolding lemma for `Papers.arxiv_2102_04348.updateThresholdBasis` when
`replacedElem? M T w e = some f`. -/
lemma updateThresholdBasis_eq_insert_erase_of_some [DecidableEq α] {M : Matroid α} {T : Finset α}
    {w : α → ℝ} {e f : α} (h : replacedElem? M T w e = some f) :
    updateThresholdBasis M T w e = insert e (T.erase f) := by
  dsimp only [updateThresholdBasis]
  rw [h]

/-- When `insert e (T : Set α)` is independent in `M`, `updateThresholdBasis M T w e` equals
`insert e T`. -/
lemma updateThresholdBasis_eq_insert_of_indep [DecidableEq α] {M : Matroid α} {T : Finset α}
    (w : α → ℝ) {e : α} (hins : M.Indep (insert e (T : Set α))) :
    updateThresholdBasis M T w e = insert e T :=
  updateThresholdBasis_eq_insert_of_none (replacedElem?_eq_none_of_indep w hins)

/-- Every element of `updateThresholdBasis M T w e` lies in `insert e T`. -/
lemma updateThresholdBasis_subset_insert [DecidableEq α] (M : Matroid α) (T : Finset α)
    (w : α → ℝ) (e : α) :
    updateThresholdBasis M T w e ⊆ insert e T := by
  cases h : replacedElem? M T w e with
  | none => rw [updateThresholdBasis_eq_insert_of_none h]
  | some f =>
    rw [updateThresholdBasis_eq_insert_erase_of_some h]
    exact Finset.insert_subset_insert e (Finset.erase_subset f T)

/-- The newly inserted element `e` always belongs to `updateThresholdBasis M T w e`. -/
@[simp]
lemma mem_updateThresholdBasis_self [DecidableEq α] (M : Matroid α) (T : Finset α)
    (w : α → ℝ) (e : α) :
    e ∈ updateThresholdBasis M T w e := by
  cases h : replacedElem? M T w e with
  | none =>
    rw [updateThresholdBasis_eq_insert_of_none h]
    exact Finset.mem_insert_self e T
  | some f =>
    rw [updateThresholdBasis_eq_insert_erase_of_some h]
    exact Finset.mem_insert_self e _

/-- Cardinality of `updateThresholdBasis M T w e` when `replacedElem? M T w e = none` and
`e ∉ T`. -/
lemma card_updateThresholdBasis_of_none [DecidableEq α] {M : Matroid α} {T : Finset α}
    {w : α → ℝ} {e : α} (heT : e ∉ T) (h : replacedElem? M T w e = none) :
    (updateThresholdBasis M T w e).card = T.card + 1 := by
  rw [updateThresholdBasis_eq_insert_of_none h, Finset.card_insert_of_notMem heT]

/-- Cardinality of `updateThresholdBasis M T w e` when `replacedElem? M T w e = some f` and
`e ∉ T`. -/
lemma card_updateThresholdBasis_of_some [DecidableEq α] {M : Matroid α} {T : Finset α}
    {w : α → ℝ} {e f : α} (heT : e ∉ T) (h : replacedElem? M T w e = some f) :
    (updateThresholdBasis M T w e).card = T.card := by
  have hfT : f ∈ T := (replacedElem?_eq_some_spec h).2.1
  have he_erase : e ∉ T.erase f := fun hm ↦ heT (Finset.mem_of_mem_erase hm)
  rw [updateThresholdBasis_eq_insert_erase_of_some h, Finset.card_insert_of_notMem he_erase,
    Finset.card_erase_of_mem hfT, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨f, hfT⟩)]

/-- **Preservation of threshold bases under arrival + swap**: if `T` is a threshold basis of
`(S, w)`, `w ≥ 0` on `S`, `e ∈ M.E \ (S ∪ M.closure ∅)`, and `w'` extends `w` on `S` with
`realThreshold M S w e ≤ w' e`, then `updateThresholdBasis M T w e` is a threshold basis of
`(insert e S, w')`. -/
theorem IsThresholdBasis.update_insert [DecidableEq α] {M : Matroid α} {S T : Finset α}
    {w w' : α → ℝ} {e : α} (hT : IsThresholdBasis M S w T) (hwS : ∀ f ∈ S, 0 ≤ w f)
    (heE : e ∈ M.E) (he_nl : e ∉ M.closure ∅) (heS : e ∉ S)
    (hw_eq : ∀ f ∈ S, w' f = w f) (hw_ge : realThreshold M S w e ≤ w' e) :
    IsThresholdBasis M (insert e S) w' (updateThresholdBasis M T w e) := by
  classical
  have heT : e ∉ T := fun h ↦ heS (hT.subset h)
  have hrt_eq : realThreshold M S w e = realThreshold M T w e := by
    have htw := hT.thresholdWeight_eq e
    rwa [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
      thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
  have hw_geT : realThreshold M T w e ≤ w' e := hrt_eq ▸ hw_ge
  by_cases hins : M.Indep (insert e (T : Set α))
  · rw [updateThresholdBasis_eq_insert_of_indep w hins]
    refine ⟨Finset.insert_subset_insert e hT.subset, by simpa [Finset.coe_insert] using hins,
      fun θ x hx ↦ ?_⟩
    rcases hx with ⟨hxmem, hθ⟩
    rw [Finset.mem_coe, Finset.mem_insert] at hxmem
    rcases hxmem with hxe | hxS
    · rw [hxe]
      exact M.mem_closure_of_mem'
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hxe ▸ hθ⟩ heE
    · have hθw : θ ≤ w x := (hw_eq x hxS) ▸ hθ
      refine M.closure_mono (fun g hg ↦ ?_) (hT.spans_ge θ ⟨hxS, hθw⟩)
      exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hg.1),
        (hw_eq g (hT.subset hg.1)).symm ▸ hg.2⟩
  · obtain ⟨f, hfT, hrep, hswap_ind, hwf⟩ := replacedElem?_eq_some_of_not_insert_indep
      hT.indep (fun g hg ↦ hwS g (hT.subset hg)) heE he_nl heT hins
    rw [updateThresholdBasis_eq_insert_erase_of_some hrep]
    let T' : Finset α := insert e (T.erase f)
    have hT'sub : T' ⊆ insert e S :=
      Finset.insert_subset_insert e ((Finset.erase_subset f T).trans hT.subset)
    have hT'ind : M.Indep (T' : Set α) := by
      simpa [T', Finset.coe_insert, Finset.coe_erase] using hswap_ind
    refine ⟨hT'sub, hT'ind, ?_⟩
    set θ₀ : ℝ := realThreshold M T w e
    set T_ge : Finset α := T.filter fun g ↦ θ₀ ≤ w g
    have hfTge : f ∈ T_ge := Finset.mem_filter.mpr ⟨hfT, hwf.ge⟩
    have hecl_Tge : e ∈ M.closure (T_ge : Set α) := by
      rcases eq_or_lt_of_le (realThreshold_nonneg M T w e) with h0 | hpos
      · have hTeq : T_ge = T := Finset.filter_true_of_mem fun g hg ↦ by
          change realThreshold M T w e ≤ w g
          rw [← h0]
          exact hwS g (hT.subset hg)
        rw [hTeq]
        exact not_not.mp fun hnc ↦ hins ((hT.indep.notMem_closure_iff_of_notMem heT heE).mp hnc)
      · exact ((le_realThreshold_iff he_nl θ₀).mp le_rfl).resolve_left hpos.not_ge
    let B₀ : Set α := insert e ((T_ge : Set α) \ {f})
    have hB₀_ind : M.Indep B₀ := by
      refine hT'ind.subset ?_
      intro g hg
      rcases hg with hge | ⟨hgTge, hgf⟩
      · exact Finset.mem_coe.mpr (hge ▸ Finset.mem_insert_self _ _)
      · exact Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, Finset.filter_subset _ T hgTge⟩))
    have hf_not_B₀ : f ∉ B₀ := by
      rintro (hfe | ⟨_, hff⟩)
      · exact heT (hfe ▸ hfT)
      · exact hff rfl
    have hf_cl_B₀ : f ∈ M.closure B₀ := by
      refine not_not.mp fun hnc ↦ ?_
      have hdep := (hB₀_ind.notMem_closure_iff_of_notMem hf_not_B₀
        (hT.indep.subset_ground hfT)).mp hnc
      have hB₀_card : B₀.encard = (T_ge : Set α).encard := by
        have he_not_sdiff : e ∉ (T_ge : Set α) \ {f} :=
          fun h ↦ heT (Finset.filter_subset _ T h.1)
        rw [encard_insert_of_notMem he_not_sdiff,
          encard_sdiff_singleton_add_one (show f ∈ (T_ge : Set α) from hfTge)]
      have hTge_ind : M.Indep (T_ge : Set α) :=
        hT.indep.subset (Finset.coe_subset.mpr (Finset.filter_subset _ T))
      have hsub_cl : insert f B₀ ⊆ M.closure (T_ge : Set α) := by
        rintro x (hxf | hxe | hx)
        · exact hxf ▸ M.mem_closure_of_mem' hfTge (hT.indep.subset_ground hfT)
        · exact hxe ▸ hecl_Tge
        · exact M.mem_closure_of_mem' hx.1 (hTge_ind.subset_ground hx.1)
      have henc := hdep.encard_le_eRk_of_subset hsub_cl
      rw [M.eRk_closure_eq, hTge_ind.eRk_eq_encard, encard_insert_of_notMem hf_not_B₀,
        hB₀_card, encard_coe_eq_coe_finsetCard T_ge, ← Nat.cast_add_one, Nat.cast_le] at henc
      omega
    intro θ x hx
    have hT_sub_cl : {g ∈ (T : Set α) | θ ≤ w' g} ⊆ M.closure {g ∈ (T' : Set α) | θ ≤ w' g} := by
      intro g ⟨hgT, hθg⟩
      by_cases hgf : g = f
      · subst hgf
        have hθθ₀ : θ ≤ θ₀ := by
          have hgS : g ∈ S := hT.subset hgT
          rwa [hw_eq g hgS, hwf] at hθg
        refine M.closure_mono (fun h hh ↦ ?_) hf_cl_B₀
        rcases hh with hhe | ⟨hhTge, hhf⟩
        · exact ⟨Finset.mem_coe.mpr (hhe ▸ Finset.mem_insert_self _ _),
            hhe ▸ (hθθ₀.trans hw_geT)⟩
        · have hhT : h ∈ T := Finset.filter_subset _ T hhTge
          have hhS : h ∈ S := hT.subset hhT
          exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hhf, hhT⟩)),
            (hw_eq h hhS).symm ▸ hθθ₀.trans (Finset.mem_filter.mp hhTge).2⟩
      · exact M.mem_closure_of_mem'
          ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, hgT⟩)), hθg⟩
          (hT.indep.subset_ground hgT)
    rcases hx with ⟨hxmem, hθ⟩
    rw [Finset.mem_coe, Finset.mem_insert] at hxmem
    rcases hxmem with hxe | hxS
    · rw [hxe]
      exact M.mem_closure_of_mem'
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hxe ▸ hθ⟩ heE
    · have hθw : θ ≤ w x := (hw_eq x hxS) ▸ hθ
      refine M.closure_subset_closure_of_subset_closure hT_sub_cl ?_
      refine M.closure_mono (fun g hg ↦ ?_) (hT.spans_ge θ ⟨hxS, hθw⟩)
      exact ⟨hg.1, (hw_eq g (hT.subset hg.1)).symm ▸ hg.2⟩

/-- Non-vacuity witness on `Fin 2`: `{0, 1}` is a threshold basis of `({0, 1}, fun _ ↦ 1)` in
the rank-`2` free matroid `freeOn univ`. -/
theorem exists_isThresholdBasis_fin2 :
    ∃ (M : Matroid (Fin 2)) (S T : Finset (Fin 2)) (w : Fin 2 → ℝ),
      S.Nonempty ∧ IsThresholdBasis M S w T := by
  refine ⟨freeOn univ, Finset.univ, Finset.univ, fun _ ↦ 1, ⟨0, Finset.mem_univ _⟩,
    Subset.rfl, by simp, fun θ x hx ↦ ?_⟩
  exact (freeOn univ).mem_closure_of_mem' hx (mem_univ x)

/-- Non-tautology witness on `Fin 2`: `∅` fails `IsThresholdBasis` on `({0, 1}, fun _ ↦ 1)` in
`freeOn univ` despite being an independent subset. -/
theorem exists_not_isThresholdBasis_fin2 :
    ∃ (M : Matroid (Fin 2)) (S T : Finset (Fin 2)) (w : Fin 2 → ℝ),
      T ⊆ S ∧ M.Indep (T : Set (Fin 2)) ∧ ¬ IsThresholdBasis M S w T := by
  refine ⟨freeOn univ, Finset.univ, ∅, fun _ ↦ 1, Finset.empty_subset _, by simp, fun h ↦ ?_⟩
  have hcl : (0 : Fin 2) ∈
      (freeOn (univ : Set (Fin 2))).closure {x ∈ (∅ : Finset (Fin 2)) | (0 : ℝ) ≤ 1} :=
    h.spans_ge 0 ⟨Finset.mem_univ 0, by norm_num⟩
  simp at hcl

end Replacement

end Papers.arxiv_2102_04348
