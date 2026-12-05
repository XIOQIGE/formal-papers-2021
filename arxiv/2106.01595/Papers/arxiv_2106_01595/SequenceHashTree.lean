module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.CartesianTree
public import Mathlib.Order.Fin.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Sqrt

/-!
# Sequence Hash Trees and String Cartesian-Tree Position Heaps

This module formalizes Section 2.2 (Sequence Hash Trees and maximal reach pointers) and the
structural properties of Cartesian-tree Position Heaps (`CPH(S)`) from `arXiv:2106.01595`:

* `ValidSHTSeq`, `shortestFreshPrefix`, `shtBuild`, `shtNodeOf`, `shtMrp`, `outEdges`, `shtHeight`
* `suffixPDs`, `cph`, `cphNode`, `cphMrp`, `IsRslink`, and `slink`-closure of `cph S`
* **Lemma 4 (`lem:upper_bound_a`)**: `rslink_label_le_alphabetSize` (`a ≤ σ_S`)
* **Lemma 5 (`lem:monotonicity`)**: `rslink_label_monotonicity` (`0 ≤ a - a' ≤ 1`)
* **Lemma 7 (`lem:many_branches`)**: `exists_binary_string_sqrt_outEdges` (`Ω(√n)` branching)
* **Lemma 9 (`lem:number_of_branches`)**:
  - `outEdges_cph_literal_bound_false`: non-root counterexample (`S = [0, 1, 0]`, `v = [0]`) to the
    literal `≤ |v|` statement
  - `outEdges_sht_le_length_add_one` and `outEdges_cph_le_length_add_one`: sharp `≤ |v| + 1` bound
  - `outEdges_cph_sharp`: tightness (`= |v| + 1`) for every depth `k`
* **Lemma 10 (`lemma:decendant_condition`)**: `sht_descendant_condition` and
  `cph_descendant_condition`
-/

namespace Papers.arxiv_2106_01595

public section

/-! ### Generic Sequence Hash Trees (`main.tex:418-476`) -/

section SequenceHashTree

variable {α : Type*} [DecidableEq α]

/-- Validity condition for an input sequence `W = ⟨w₁, ..., w_k⟩` to a sequence hash tree
(`main.tex:420-422`): every string is non-empty and no string is a prefix of an earlier one. -/
def ValidSHTSeq (W : List (List α)) : Prop :=
  (∀ w ∈ W, w ≠ []) ∧
    ∀ (i : ℕ) (hi : i < W.length) (j : ℕ) (_ : j < i), ¬ (W[i] <+: W[j])

omit [DecidableEq α] in
/-- Semantic characterization of `ValidSHTSeq`. -/
theorem validSHTSeq_iff (W : List (List α)) :
    ValidSHTSeq W ↔
      (∀ w ∈ W, w ≠ []) ∧
      ∀ (i : ℕ) (hi : i < W.length) (j : ℕ) (_ : j < i), ¬ (W[i] <+: W[j]) :=
  Iff.rfl

/-- Shortest non-empty prefix of `w` not yet present in `V` (defaulting to `w` if all prefixes
already lie in `V`). -/
def shortestFreshPrefix (V : List (List α)) (w : List α) : List α :=
  (((List.range w.length).map fun j => w.take (j + 1)).find? fun p => decide (p ∉ V)).getD w

/-- Helper: `shortestFreshPrefix V w` is always a prefix of `w`. -/
theorem shortestFreshPrefix_prefix (V : List (List α)) (w : List α) :
    shortestFreshPrefix V w <+: w := by
  unfold shortestFreshPrefix
  cases h : (((List.range w.length).map fun j => w.take (j + 1)).find? fun p =>
      decide (p ∉ V)) with
  | none => exact List.prefix_refl w
  | some p =>
    simp only [Option.getD_some]
    have hmem : p ∈ (List.range w.length).map fun j => w.take (j + 1) := List.mem_of_find?_eq_some h
    rw [List.mem_map] at hmem
    obtain ⟨j, _, rfl⟩ := hmem
    exact List.take_prefix (j + 1) w

/-- Helper: if `w ≠ []` and `w ∉ V`, then `shortestFreshPrefix V w` is non-empty, not in `V`,
has length `≤ w.length`, and every strictly shorter non-empty prefix of `w` lies in `V`. -/
theorem shortestFreshPrefix_spec {V : List (List α)} {w : List α}
    (hne : w ≠ []) (hw : w ∉ V) :
    let u := shortestFreshPrefix V w
    u <+: w ∧ u ≠ [] ∧ u ∉ V ∧
      ∀ k, 1 ≤ k → k < u.length → w.take k ∈ V := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  have hex : ∃ p ∈ (List.range w.length).map (fun j => w.take (j + 1)), decide (p ∉ V) = true := by
    refine ⟨w, ?_, by simp [hw]⟩
    rw [List.mem_map]
    refine ⟨w.length - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show w.length - 1 + 1 = w.length by omega, List.take_length]
  obtain ⟨u, hu_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hu_def : shortestFreshPrefix V w = u := by
    rw [shortestFreshPrefix, hu_eq]; rfl
  rw [hu_def]
  have hu_pred : u ∉ V := by
    have := List.find?_some hu_eq
    simpa using this
  have hu_mem : u ∈ (List.range w.length).map fun j => w.take (j + 1) :=
    List.mem_of_find?_eq_some hu_eq
  rw [List.mem_map] at hu_mem
  obtain ⟨j₀, hj₀, rfl⟩ := hu_mem
  rw [List.mem_range] at hj₀
  refine ⟨List.take_prefix _ _, ?_, hu_pred, ?_⟩
  · intro hnil
    have hlen_eq : min (j₀ + 1) w.length = 0 := by
      simpa [List.length_take] using congrArg List.length hnil
    omega
  · intro k hk1 hklt
    have hklt' : k < j₀ + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hklt; exact hklt
    obtain ⟨_, idx, hidx_len, hidx_get, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hu_eq
    rw [List.length_map, List.length_range] at hidx_len
    simp only [List.getElem_map, List.getElem_range] at hidx_get
    have hidx_eq : idx = j₀ := by
      have hlen_eq := congrArg List.length hidx_get
      simp only [List.length_take] at hlen_eq
      omega
    have hk_idx : k - 1 < idx := by omega
    have hnot := hbefore (k - 1) hk_idx
    simp only [List.getElem_map, List.getElem_range, show k - 1 + 1 = k by omega,
      Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnot
    exact hnot

/-- If `[] ∈ V`, `w ≠ []`, and `w ∉ V`, then `(shortestFreshPrefix V w).dropLast ∈ V`. -/
theorem shortestFreshPrefix_dropLast_mem {V : List (List α)} {w : List α}
    (hroot : [] ∈ V) (hne : w ≠ []) (hw : w ∉ V) :
    (shortestFreshPrefix V w).dropLast ∈ V := by
  obtain ⟨hpref, hu_ne, _, hmin⟩ := shortestFreshPrefix_spec hne hw
  set u := shortestFreshPrefix V w
  have hu_len : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hu_ne)
  have hu_eq : u = w.take u.length := by
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.take_left]
  have hdl : u.dropLast = w.take (u.length - 1) := by
    rw [List.dropLast_eq_take]
    conv_lhs => arg 2; rw [hu_eq]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hdl]
  rcases Nat.eq_or_lt_of_le hu_len with h1 | hgt
  · rw [← h1]; simpa using hroot
  · exact hmin (u.length - 1) (by omega) (by omega)

/-- Uniqueness characterization of `shortestFreshPrefix V w` when `V` is prefix-closed. -/
theorem shortestFreshPrefix_eq_take_of_parent_mem {V : List (List α)} {w : List α} {k : ℕ}
    (hclosed : ∀ u ∈ V, ∀ p, p <+: u → p ∈ V) (hk : k < w.length)
    (hpar : w.take k ∈ V) (hfresh : w.take (k + 1) ∉ V) :
    shortestFreshPrefix V w = w.take (k + 1) := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw : w ∉ V := fun hmem => hfresh (hclosed w hmem _ (List.take_prefix (k + 1) w))
  obtain ⟨hpref, hu_ne, hu_not, hmin⟩ := shortestFreshPrefix_spec hne hw
  set u := shortestFreshPrefix V w
  have hu_eq : u = w.take u.length := by
    obtain ⟨t, ht⟩ := hpref; rw [← ht, List.take_left]
  have hulen : u.length = k + 1 := by
    rcases lt_trichotomy u.length (k + 1) with hlt | heq | hgt
    · exfalso
      apply hu_not
      rw [hu_eq]
      have hsub : w.take u.length <+: w.take k := by
        have h1 : w.take u.length = (w.take k).take u.length := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1]
        exact List.take_prefix u.length (w.take k)
      exact hclosed (w.take k) hpar _ hsub
    · exact heq
    · exfalso
      exact hfresh (hmin (k + 1) (by omega) hgt)
  rw [hu_eq, hulen]

/-- Single insertion step of a Sequence Hash Tree (`main.tex:445-448`). -/
def shtStep (V : List (List α)) (w : List α) : List (List α) :=
  V ++ [shortestFreshPrefix V w]

/-- Node list of the Sequence Hash Tree `SHT(W)` in insertion order: index `0` is the root `[]`,
and index `i + 1` is node `u_{i+1}` inserted for `W[i]`. -/
def shtBuild (W : List (List α)) : List (List α) :=
  W.foldl shtStep [[]]

/-- `shtBuild [] = [[]]`. -/
@[simp] theorem shtBuild_nil : shtBuild ([] : List (List α)) = [[]] := by
  simp [shtBuild]

/-- Appending one string performs one `shtStep`. -/
theorem shtBuild_append_singleton (W : List (List α)) (w : List α) :
    shtBuild (W ++ [w]) = shtBuild W ++ [shortestFreshPrefix (shtBuild W) w] := by
  simp [shtBuild, shtStep]

/-- `SHT(W)` has `W.length + 1` nodes (including the root). -/
@[simp] theorem length_shtBuild (W : List (List α)) : (shtBuild W).length = W.length + 1 := by
  induction W using List.reverseRecOn with
  | nil => simp
  | append_singleton W w ih => simp [shtBuild_append_singleton, ih]

/-- The root `[]` is always at index `0` of `shtBuild W`. -/
@[simp] theorem shtBuild_zero (W : List (List α)) :
    (shtBuild W)[0]'(by simp) = [] := by
  induction W using List.reverseRecOn with
  | nil => simp
  | append_singleton W w ih =>
    have hpos : 0 < (shtBuild W).length := by simp
    simp only [shtBuild_append_singleton, List.getElem_append_left hpos]
    exact ih

/-- The root `[]` is always a member of `shtBuild W`. -/
theorem nil_mem_shtBuild (W : List (List α)) : [] ∈ shtBuild W := by
  simpa using List.getElem_mem (l := shtBuild W) (n := 0) (by simp)

/-- Taking the first `m + 1` nodes of `shtBuild W` yields `shtBuild (W.take m)`
for `m ≤ W.length`. -/
theorem take_shtBuild (W : List (List α)) {m : ℕ} (hm : m ≤ W.length) :
    (shtBuild W).take (m + 1) = shtBuild (W.take m) := by
  induction W using List.reverseRecOn generalizing m with
  | nil =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp
  | append_singleton W w ih =>
    rw [List.length_append, List.length_singleton] at hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
    · rw [shtBuild_append_singleton, List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by omega)]
      exact ih (by omega)

/-- Monotonicity: `shtBuild (W.take m)` is a prefix (hence subset) of `shtBuild W`. -/
theorem mem_shtBuild_of_mem_take {W : List (List α)} {m : ℕ} {u : List α}
    (hm : m ≤ W.length) (hu : u ∈ shtBuild (W.take m)) : u ∈ shtBuild W := by
  rw [← take_shtBuild W hm] at hu
  exact List.mem_of_mem_take hu

/-- Every node of `shtBuild W` is either `[]` or a prefix of some string in `W`. -/
theorem shtBuild_mem_nil_or_prefix (W : List (List α)) :
    ∀ u ∈ shtBuild W, u = [] ∨ ∃ j, ∃ hj : j < W.length, u <+: W[j] := by
  induction W using List.reverseRecOn with
  | nil =>
    intro u hu
    simp only [shtBuild_nil, List.mem_singleton] at hu
    exact Or.inl hu
  | append_singleton W w ih =>
    intro u hu
    rw [shtBuild_append_singleton, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · rcases ih u hu with rfl | ⟨j, hj, hpref⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨j, by simp; omega, ?_⟩
        rwa [List.getElem_append_left hj]
    · refine Or.inr ⟨W.length, by simp, ?_⟩
      simpa using shortestFreshPrefix_prefix (shtBuild W) w

/-- `shtBuild W` is prefix-closed whenever `ValidSHTSeq W` holds. -/
theorem shtBuild_prefix_closed {W : List (List α)} (hvalid : ValidSHTSeq W) :
    ∀ u ∈ shtBuild W, ∀ p, p <+: u → p ∈ shtBuild W := by
  induction W using List.reverseRecOn with
  | nil =>
    intro u hu p hp
    simp only [shtBuild_nil, List.mem_singleton] at hu
    subst hu
    simp [List.prefix_nil.mp hp]
  | append_singleton W w ih =>
    have hvalidW : ValidSHTSeq W := by
      refine ⟨fun x hx => hvalid.1 x (List.mem_append_left _ hx), fun i hi j hj => ?_⟩
      have hi' : i < (W ++ [w]).length := by simp; omega
      have hnp := hvalid.2 i hi' j hj
      simpa [List.getElem_append_left hi, List.getElem_append_left (lt_trans hj hi)] using hnp
    have hw_ne : w ≠ [] := hvalid.1 w (by simp)
    have hw_not : w ∉ shtBuild W := by
      intro hmem
      rcases shtBuild_mem_nil_or_prefix W w hmem with hnil | ⟨j, hj, hpref⟩
      · exact hw_ne hnil
      · have hnp := hvalid.2 W.length (by simp) j hj
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
          List.getElem_append_left hj] at hnp
        exact hnp hpref
    intro u hu p hp
    rw [shtBuild_append_singleton, List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with hu | rfl
    · exact Or.inl (ih hvalidW u hu p hp)
    · rcases Nat.eq_or_lt_of_le hp.length_le with heq | hlt
      · right
        obtain ⟨t, ht⟩ := hp
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; rw [List.length_append] at this; omega)
        subst ht0; rw [List.append_nil] at ht; exact ht
      · left
        have hpar : (shortestFreshPrefix (shtBuild W) w).dropLast ∈ shtBuild W :=
          shortestFreshPrefix_dropLast_mem (nil_mem_shtBuild W) hw_ne hw_not
        have hp_dl : p <+: (shortestFreshPrefix (shtBuild W) w).dropLast := by
          obtain ⟨t, ht⟩ := hp
          have htne : t ≠ [] := by
            intro h; subst h; rw [List.append_nil] at ht; subst ht; omega
          rw [← ht, List.dropLast_append_of_ne_nil htne]
          exact List.prefix_append p t.dropLast
        exact ih hvalidW _ hpar p hp_dl

/-- Under `ValidSHTSeq W`, `shtBuild W` has no duplicate nodes. -/
theorem shtBuild_nodup {W : List (List α)} (hvalid : ValidSHTSeq W) :
    (shtBuild W).Nodup := by
  induction W using List.reverseRecOn with
  | nil => simp
  | append_singleton W w ih =>
    have hvalidW : ValidSHTSeq W := by
      refine ⟨fun x hx => hvalid.1 x (List.mem_append_left _ hx), fun i hi j hj => ?_⟩
      have hi' : i < (W ++ [w]).length := by simp; omega
      have hnp := hvalid.2 i hi' j hj
      simpa [List.getElem_append_left hi, List.getElem_append_left (lt_trans hj hi)] using hnp
    have hw_ne : w ≠ [] := hvalid.1 w (by simp)
    have hw_not : w ∉ shtBuild W := by
      intro hmem
      rcases shtBuild_mem_nil_or_prefix W w hmem with hnil | ⟨j, hj, hpref⟩
      · exact hw_ne hnil
      · have hnp := hvalid.2 W.length (by simp) j hj
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
          List.getElem_append_left hj] at hnp
        exact hnp hpref
    rw [shtBuild_append_singleton, List.nodup_append]
    refine ⟨ih hvalidW, List.nodup_singleton _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    exact (shortestFreshPrefix_spec hw_ne hw_not).2.2.1 hx

/-- Node `u_{i+1}` inserted for the `i`-th string `W[i]` (`0 ≤ i < W.length`). -/
def shtNodeOf (W : List (List α)) (i : ℕ) : List α :=
  (shtBuild W).getD (i + 1) []

/-- `shtNodeOf W i` equals `(shtBuild W)[i + 1]` for `i < W.length`. -/
theorem shtNodeOf_eq_getElem (W : List (List α)) {i : ℕ} (hi : i < W.length) :
    shtNodeOf W i = (shtBuild W)[i + 1]'(by simp; omega) := by
  unfold shtNodeOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

/-- `shtNodeOf W i` equals `shortestFreshPrefix (shtBuild (W.take i)) W[i]`. -/
theorem shtNodeOf_eq_shortestFreshPrefix (W : List (List α)) {i : ℕ} (hi : i < W.length) :
    shtNodeOf W i = shortestFreshPrefix (shtBuild (W.take i)) W[i] := by
  rw [shtNodeOf_eq_getElem W hi]
  have htake : (shtBuild W).take (i + 2) = shtBuild (W.take (i + 1)) :=
    take_shtBuild W (by omega)
  have hget : (shtBuild W)[i + 1]'(by simp; omega) =
      ((shtBuild W).take (i + 2))[i + 1]'(by simp; omega) := by
    rw [List.getElem_take]
  rw [hget]
  have hlen_t : (shtBuild (W.take i)).length = i + 1 := by simp; omega
  simp only [htake, List.take_succ_eq_append_getElem hi, shtBuild_append_singleton,
    List.getElem_append_right (show (shtBuild (W.take i)).length ≤ i + 1 by omega),
    hlen_t, Nat.sub_self, List.getElem_singleton]

/-- `shtNodeOf W i` belongs to `shtBuild W` and is a prefix of `W[i]`. -/
theorem shtNodeOf_mem_and_prefix (W : List (List α)) {i : ℕ} (hi : i < W.length) :
    shtNodeOf W i ∈ shtBuild W ∧ shtNodeOf W i <+: W[i] := by
  refine ⟨?_, ?_⟩
  · rw [shtNodeOf_eq_getElem W hi]; exact List.getElem_mem _
  · rw [shtNodeOf_eq_shortestFreshPrefix W hi]
    exact shortestFreshPrefix_prefix _ _

/-- Under `ValidSHTSeq W`, `shtNodeOf W i` is non-empty, not in `shtBuild (W.take i)`,
and its parent `(shtNodeOf W i).dropLast` lies in `shtBuild (W.take i)`. -/
theorem shtNodeOf_spec {W : List (List α)} (hvalid : ValidSHTSeq W) {i : ℕ} (hi : i < W.length) :
    shtNodeOf W i ≠ [] ∧
    shtNodeOf W i ∉ shtBuild (W.take i) ∧
    (shtNodeOf W i).dropLast ∈ shtBuild (W.take i) := by
  rw [shtNodeOf_eq_shortestFreshPrefix W hi]
  have hne : W[i] ≠ [] := hvalid.1 W[i] (List.getElem_mem hi)
  have hnot : W[i] ∉ shtBuild (W.take i) := by
    intro hmem
    rcases shtBuild_mem_nil_or_prefix (W.take i) W[i] hmem with hnil | ⟨j, hj, hpref⟩
    · exact hne hnil
    · rw [List.length_take, Nat.min_eq_left (by omega)] at hj
      rw [List.getElem_take] at hpref
      exact hvalid.2 i hi j hj hpref
  obtain ⟨_, h1, h2, _⟩ := shortestFreshPrefix_spec hne hnot
  exact ⟨h1, h2, shortestFreshPrefix_dropLast_mem (nil_mem_shtBuild _) hne hnot⟩

/-- `shtNodeOf W` is injective on `Fin W.length` under `ValidSHTSeq W`. -/
theorem shtNodeOf_injective {W : List (List α)} (hvalid : ValidSHTSeq W)
    {i j : ℕ} (hi : i < W.length) (hj : j < W.length)
    (heq : shtNodeOf W i = shtNodeOf W j) : i = j := by
  rw [shtNodeOf_eq_getElem W hi, shtNodeOf_eq_getElem W hj] at heq
  have hfin : (⟨i + 1, by simp; omega⟩ : Fin (shtBuild W).length) = ⟨j + 1, by simp; omega⟩ :=
    (List.nodup_iff_injective_getElem.mp (shtBuild_nodup hvalid)) heq
  simp only [Fin.mk.injEq] at hfin
  omega

/-- Longest prefix of `w` present in `V`. -/
def longestPrefixIn (V : List (List α)) (w : List α) : List α :=
  (((List.range (w.length + 1)).reverse.map fun k => w.take k).find?
    fun p => decide (p ∈ V)).getD []

/-- Characterization of `longestPrefixIn V w` when `[] ∈ V`: it is in `V`, is a prefix of `w`,
and every prefix `p` of `w` in `V` is a prefix of `longestPrefixIn V w`. -/
theorem longestPrefixIn_spec {V : List (List α)} (hroot : [] ∈ V) (w : List α) :
    let m := longestPrefixIn V w
    m ∈ V ∧ m <+: w ∧ ∀ p ∈ V, p <+: w → p <+: m := by
  set cand := (List.range (w.length + 1)).reverse.map fun k => w.take k
  have hex : ∃ p ∈ cand, decide (p ∈ V) = true := by
    refine ⟨[], ?_, by simp [hroot]⟩
    rw [List.mem_map]
    exact ⟨0, by simp, by simp⟩
  obtain ⟨m, hm_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hm_def : longestPrefixIn V w = m := by rw [longestPrefixIn, hm_eq]; rfl
  rw [hm_def]
  have hm_in : m ∈ V := by simpa using List.find?_some hm_eq
  have hm_mem : m ∈ cand := List.mem_of_find?_eq_some hm_eq
  rw [List.mem_map] at hm_mem
  obtain ⟨k₀, hk₀, rfl⟩ := hm_mem
  simp only [List.mem_reverse, List.mem_range] at hk₀
  refine ⟨hm_in, List.take_prefix _ _, fun p hpV hpw => ?_⟩
  have hp_eq : p = w.take p.length := by
    obtain ⟨t, ht⟩ := hpw; rw [← ht, List.take_left]
  have hp_len : p.length ≤ w.length := hpw.length_le
  have hle : p.length ≤ k₀ := by
    by_contra hgt
    push Not at hgt
    obtain ⟨_, idx, hidx_len, hidx_get, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hm_eq
    have hidx_rev : idx < (List.range (w.length + 1)).reverse.length := by
      simpa [cand] using hidx_len
    simp only [cand, List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range] at hidx_get
    have hk₀_eq : w.length - idx = k₀ := by
      have hlen_eq := congrArg List.length hidx_get
      simp only [List.length_take] at hlen_eq
      omega
    have hj_lt : w.length - p.length < idx := by omega
    have hnot := hbefore (w.length - p.length) hj_lt
    simp only [cand, List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
    have hsub : w.length + 1 - 1 - (w.length - p.length) = p.length := by omega
    rw [hsub, ← hp_eq] at hnot
    exact hnot hpV
  rw [hp_eq]
  have hsub : w.take p.length = (w.take k₀).take p.length := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [hsub]
  exact List.take_prefix _ _

/-- Maximal reach pointer `mrp(u_{i+1})` in `SHT(W)` (`main.tex:460-473`):
the deepest node in `shtBuild W` that is a prefix of `W[i]`. -/
def shtMrp (W : List (List α)) (i : ℕ) : List α :=
  longestPrefixIn (shtBuild W) (W.getD i [])

/-- Specification of `shtMrp W i` for `i < W.length`. -/
theorem shtMrp_spec (W : List (List α)) {i : ℕ} (hi : i < W.length) :
    shtMrp W i ∈ shtBuild W ∧
    shtMrp W i <+: W[i] ∧
    shtNodeOf W i <+: shtMrp W i ∧
    ∀ p ∈ shtBuild W, p <+: W[i] → p <+: shtMrp W i := by
  have hget : W.getD i [] = W[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  unfold shtMrp
  rw [hget]
  obtain ⟨h1, h2, h3⟩ := longestPrefixIn_spec (nil_mem_shtBuild W) W[i]
  obtain ⟨hn_mem, hn_pref⟩ := shtNodeOf_mem_and_prefix W hi
  exact ⟨h1, h2, h3 _ hn_mem hn_pref, h3⟩

/-- **Lemma 10 (`lemma:decendant_condition`, `main.tex:1104-1111`, general SHT form)**:
For any node `u ∈ shtBuild W` and any index `i < W.length`, `u` is a prefix of `W[i]` iff
(a) `shtNodeOf W i` is a descendant of `u`, OR (b) `shtMrp W i` is a descendant of `u`. -/
theorem sht_descendant_condition (W : List (List α)) {u : List α} (hu : u ∈ shtBuild W)
    {i : ℕ} (hi : i < W.length) :
    u <+: W[i] ↔ u <+: shtNodeOf W i ∨ u <+: shtMrp W i := by
  obtain ⟨_, hmrp_pref, hnode_mrp, hmrp_max⟩ := shtMrp_spec W hi
  constructor
  · intro hpref
    exact Or.inr (hmrp_max u hu hpref)
  · rintro (hnode | hmrp)
    · exact hnode.trans (shtNodeOf_mem_and_prefix W hi).2
    · exact hmrp.trans hmrp_pref

/-- Disjoint decomposition of Lemma 10 used in pattern matching (`k = 1` vs `k ≥ 2`):
`u <+: W[i]` iff either `shtNodeOf W i` is a descendant of `u`, or `shtNodeOf W i` is a proper
ancestor of `u` whose maximal reach pointer `shtMrp W i` is a descendant of `u`. -/
theorem sht_descendant_condition_disjoint (W : List (List α)) {u : List α} (hu : u ∈ shtBuild W)
    {i : ℕ} (hi : i < W.length) :
    u <+: W[i] ↔
      u <+: shtNodeOf W i ∨
        (shtNodeOf W i <+: u ∧ shtNodeOf W i ≠ u ∧ u <+: shtMrp W i) := by
  rw [sht_descendant_condition W hu hi]
  obtain ⟨_, hmrp_pref, hnode_mrp, _⟩ := shtMrp_spec W hi
  constructor
  · rintro (h | hmrp)
    · exact Or.inl h
    · by_cases h1 : u <+: shtNodeOf W i
      · exact Or.inl h1
      · right
        have hboth : u <+: W[i] := hmrp.trans hmrp_pref
        have hn_pref : shtNodeOf W i <+: W[i] := (shtNodeOf_mem_and_prefix W hi).2
        have hcmp := List.prefix_or_prefix_of_prefix hn_pref hboth
        rcases hcmp with hlt | hgt
        · exact ⟨hlt, fun heq => h1 (heq ▸ List.prefix_refl _), hmrp⟩
        · exact absurd hgt h1
  · rintro (h | ⟨_, _, hmrp⟩)
    · exact Or.inl h
    · exact Or.inr hmrp

/-- Deduplicated list of outgoing edge labels from node `v` in a node set `V`. -/
def outEdges (V : List (List α)) (v : List α) : List α :=
  (V.filterMap fun u =>
    if u.length = v.length + 1 ∧ v <+: u then u[v.length]? else none).dedup

/-- `outEdges V v` is duplicate-free. -/
theorem nodup_outEdges (V : List (List α)) (v : List α) : (outEdges V v).Nodup :=
  List.nodup_dedup _

/-- Membership characterization for `outEdges V v`: `c ∈ outEdges V v ↔ v ++ [c] ∈ V`. -/
theorem mem_outEdges_iff (V : List (List α)) (v : List α) (c : α) :
    c ∈ outEdges V v ↔ v ++ [c] ∈ V := by
  simp only [outEdges, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨u, huV, hopt⟩
    split_ifs at hopt with hcond
    · obtain ⟨hlen, hpref⟩ := hcond
      obtain ⟨t, rfl⟩ := hpref
      have htlen : t.length = 1 := by simp at hlen; omega
      rcases List.length_eq_one_iff.mp htlen with ⟨x, rfl⟩
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hopt
      subst hopt
      exact huV
  · intro hmem
    refine ⟨v ++ [c], hmem, ?_⟩
    have hcond : (v ++ [c]).length = v.length + 1 ∧ v <+: v ++ [c] :=
      ⟨by simp, List.prefix_append v [c]⟩
    simp only [hcond, and_self, ↓reduceIte, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]

omit [DecidableEq α] in
/-- Height of a sequence hash tree (maximum node depth). -/
def shtHeight (V : List (List α)) : ℕ :=
  (V.map List.length).foldl max 0

omit [DecidableEq α] in
/-- Equation lemma for `shtHeight`. -/
theorem shtHeight_eq (V : List (List α)) :
    shtHeight V = (V.map List.length).foldl max 0 := by rfl

/-- Helper: `foldl max init l` is `≥ init` and `≥` every element of `l`. -/
private theorem le_foldl_max_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons x xs ih => exact (le_max_left init x).trans (ih (max init x))

private theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact (le_max_right init x).trans (le_foldl_max_init ys (max init x))
    · exact ih hys (max init y)

omit [DecidableEq α] in
/-- Every node `u ∈ V` has depth `u.length ≤ shtHeight V`. -/
theorem length_le_shtHeight {V : List (List α)} {u : List α} (hu : u ∈ V) :
    u.length ≤ shtHeight V :=
  mem_le_foldl_max (List.mem_map.mpr ⟨u, hu, rfl⟩) 0

/-- **Lemma 9 (`lem:number_of_branches`, `main.tex:1080-1093`, sharp repaired bound for PD SHTs)**:
If every string `w ∈ W` satisfies the parent-distance range bound `w[j] ≤ j` for all `j < w.length`,
then every node `v` in `shtBuild W` has at most `v.length + 1` outgoing edges. -/
theorem outEdges_sht_le_length_add_one {W : List (List ℕ)}
    (hpd : ∀ w ∈ W, ∀ j (hj : j < w.length), w[j] ≤ j) (v : List ℕ) :
    (outEdges (shtBuild W) v).length ≤ v.length + 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_outEdges (shtBuild W) v)]
  have hsub : (outEdges (shtBuild W) v).toFinset ⊆ Finset.range (v.length + 1) := by
    intro c hc
    rw [List.mem_toFinset, mem_outEdges_iff] at hc
    rw [Finset.mem_range]
    rcases shtBuild_mem_nil_or_prefix W (v ++ [c]) hc with hnil | ⟨j, hj, hpref⟩
    · simp at hnil
    · have hlen : v.length < W[j].length := by
        have := hpref.length_le; simp at this; omega
      obtain ⟨t, ht⟩ := hpref
      have hget : W[j][v.length]'hlen = c := by
        have h1 : (v ++ [c] ++ t)[v.length]'(by simp) = c := by
          simp only [List.append_assoc, List.getElem_append_right (le_refl _)]
          simp
        simpa [ht] using h1
      have hle := hpd W[j] (List.getElem_mem hj) v.length hlen
      rw [hget] at hle
      omega
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

end SequenceHashTree

/-! ### String Cartesian-Tree Position Heaps (`CPH(S)`) -/

section StringCPH

variable {α : Type*} [LinearOrder α]

/-- Suffix PD sequence `W_S = ⟨PD(S[n-1..]), ..., PD(S[0..])⟩` sorted by increasing length
(`main.tex:493-498`). -/
def suffixPDs (S : List α) : List (List ℕ) :=
  (List.range S.length).map fun t => pd (S.drop (S.length - 1 - t))

/-- Length of `suffixPDs S`. -/
@[simp] theorem length_suffixPDs (S : List α) : (suffixPDs S).length = S.length := by
  simp [suffixPDs]

/-- Indexing into `suffixPDs S`. -/
@[simp] theorem getElem_suffixPDs (S : List α) (t : ℕ) (ht : t < (suffixPDs S).length) :
    (suffixPDs S)[t] = pd (S.drop (S.length - 1 - t)) := by
  simp [suffixPDs]

/-- `suffixPDs [] = []`. -/
@[simp] theorem suffixPDs_nil : suffixPDs ([] : List α) = [] := by
  simp [suffixPDs]

/-- Prepending a character appends `pd (c :: T)` to `suffixPDs T` (`main.tex:502-503`). -/
theorem suffixPDs_cons (c : α) (T : List α) :
    suffixPDs (c :: T) = suffixPDs T ++ [pd (c :: T)] := by
  apply List.ext_getElem
  · simp
  · intro t ht₁ ht₂
    rw [length_suffixPDs, List.length_cons] at ht₁
    rw [getElem_suffixPDs]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht₁) with hlt | rfl
    · rw [List.getElem_append_left (by simp; omega), getElem_suffixPDs]
      have hsub : (c :: T).length - 1 - t = (T.length - 1 - t) + 1 := by simp; omega
      rw [hsub, List.drop_succ_cons]
    · rw [List.getElem_append_right (by simp)]
      simp only [length_suffixPDs, Nat.sub_self, List.getElem_singleton]
      have hsub : (c :: T).length - 1 - T.length = 0 := by simp
      rw [hsub, List.drop_zero]

/-- `suffixPDs S` satisfies `ValidSHTSeq` because suffix lengths strictly increase. -/
theorem validSHTSeq_suffixPDs (S : List α) : ValidSHTSeq (suffixPDs S) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [suffixPDs, List.mem_map] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    rw [List.mem_range] at ht
    intro hnil
    have := congrArg List.length hnil
    simp [List.length_drop] at this
    omega
  · intro i hi j hj hpref
    rw [length_suffixPDs] at hi
    have hlen := hpref.length_le
    simp only [getElem_suffixPDs, length_pd, List.length_drop] at hlen
    omega

/-- The Cartesian-tree Position Heap `CPH(S) = SHT(W_S)` (`main.tex:499-501`). -/
def cph (S : List α) : List (List ℕ) :=
  shtBuild (suffixPDs S)

/-- `cph [] = [[]]`. -/
@[simp] theorem cph_nil : cph ([] : List α) = [[]] := by
  simp [cph]

/-- Right-to-left online recurrence for `cph` (`main.tex:502-508`):
`cph (c :: T) = cph T ++ [shortestFreshPrefix (cph T) (pd (c :: T))]`. -/
theorem cph_cons (c : α) (T : List α) :
    cph (c :: T) = cph T ++ [shortestFreshPrefix (cph T) (pd (c :: T))] := by
  simp [cph, suffixPDs_cons, shtBuild_append_singleton]

/-- `cph S` contains `S.length + 1` nodes (including the root). -/
@[simp] theorem length_cph (S : List α) : (cph S).length = S.length + 1 := by
  simp [cph]

/-- `cph S` has no duplicate nodes. -/
theorem nodup_cph (S : List α) : (cph S).Nodup :=
  shtBuild_nodup (validSHTSeq_suffixPDs S)

/-- `cph S` is prefix-closed. -/
theorem cph_prefix_closed (S : List α) {u p : List ℕ} (hu : u ∈ cph S) (hp : p <+: u) :
    p ∈ cph S :=
  shtBuild_prefix_closed (validSHTSeq_suffixPDs S) u hu p hp

/-- The root `[]` lies in `cph S`. -/
theorem nil_mem_cph (S : List α) : [] ∈ cph S :=
  nil_mem_shtBuild _

/-- Root node `(cph S)[0] = []`. -/
@[simp] theorem cph_zero (S : List α) :
    (cph S)[0]'(by rw [length_cph]; omega) = [] :=
  shtBuild_zero (suffixPDs S)

/-- Monotonicity of `cph` under prepending a string on the left. -/
theorem mem_cph_append_left (A B : List α) {u : List ℕ} (hu : u ∈ cph B) :
    u ∈ cph (A ++ B) := by
  induction A with
  | nil => simpa using hu
  | cons a A ih =>
    rw [List.cons_append, cph_cons]
    exact List.mem_append_left _ ih

/-- Every node of `cph S` is the PD encoding of some contiguous substring of `S`. -/
theorem mem_cph_exists_substring (S : List α) {u : List ℕ} (hu : u ∈ cph S) :
    ∃ i ≤ S.length, u = pd ((S.drop i).take u.length) := by
  rcases shtBuild_mem_nil_or_prefix (suffixPDs S) u hu with rfl | ⟨t, ht, hpref⟩
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · rw [length_suffixPDs] at ht
    rw [getElem_suffixPDs] at hpref
    refine ⟨S.length - 1 - t, by omega, ?_⟩
    obtain ⟨r, hr⟩ := hpref
    have hu_eq : u = (pd (S.drop (S.length - 1 - t))).take u.length := by
      rw [← hr, List.take_left]
    rw [pd_take]
    exact hu_eq

/-- Key insertion criterion for `cph`: if `(pd (c :: T)).take k ∈ cph T` with `k < (c :: T).length`,
then `(pd (c :: T)).take (k + 1) ∈ cph (c :: T)`. -/
theorem take_succ_mem_cph_cons {c : α} {T : List α} {k : ℕ}
    (hk : k < (c :: T).length) (hpar : (pd (c :: T)).take k ∈ cph T) :
    (pd (c :: T)).take (k + 1) ∈ cph (c :: T) := by
  rw [cph_cons, List.mem_append, List.mem_singleton]
  by_cases hmem : (pd (c :: T)).take (k + 1) ∈ cph T
  · exact Or.inl hmem
  · right
    exact (shortestFreshPrefix_eq_take_of_parent_mem
      (fun u hu p hp => cph_prefix_closed T hu hp) (by simpa using hk) hpar hmem).symm

/-- Node `u(i)` associated to suffix `S[i..]` (`0 ≤ i < S.length`). -/
def cphNode (S : List α) (i : ℕ) : List ℕ :=
  shtNodeOf (suffixPDs S) (S.length - 1 - i)

/-- Maximal reach pointer `mrp(u(i))` for suffix `S[i..]` (`0 ≤ i < S.length`). -/
def cphMrp (S : List α) (i : ℕ) : List ℕ :=
  shtMrp (suffixPDs S) (S.length - 1 - i)

/-- For `S = c :: T`, the newest node `cphNode (c :: T) 0` is
`shortestFreshPrefix (cph T) (pd (c :: T))`. -/
theorem cphNode_cons_zero (c : α) (T : List α) :
    cphNode (c :: T) 0 = shortestFreshPrefix (cph T) (pd (c :: T)) := by
  unfold cphNode
  have hidx : (c :: T).length - 1 - 0 = T.length := by simp
  rw [hidx, shtNodeOf_eq_shortestFreshPrefix (suffixPDs (c :: T)) (by simp)]
  have htake : (suffixPDs (c :: T)).take T.length = suffixPDs T := by
    rw [suffixPDs_cons, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  rw [htake, getElem_suffixPDs]
  have hsub : (c :: T).length - 1 - T.length = 0 := by simp
  rw [hsub, List.drop_zero, cph]

/-- For `i < T.length`, `cphNode (c :: T) (i + 1) = cphNode T i`. -/
theorem cphNode_cons_succ (c : α) (T : List α) {i : ℕ} (hi : i < T.length) :
    cphNode (c :: T) (i + 1) = cphNode T i := by
  unfold cphNode
  have h1 : (c :: T).length - 1 - (i + 1) = T.length - 1 - i := by simp; omega
  rw [h1, shtNodeOf_eq_getElem (suffixPDs (c :: T)) (by simp; omega),
    shtNodeOf_eq_getElem (suffixPDs T) (by simp; omega)]
  have hlt : T.length - 1 - i + 1 < (cph T).length := by simp; omega
  simp only [show shtBuild (suffixPDs (c :: T)) = cph (c :: T) from rfl,
    show shtBuild (suffixPDs T) = cph T from rfl, cph_cons, List.getElem_append_left hlt]

/-- `cphNode S i` lies in `cph S` and is a non-empty prefix of `pd (S.drop i)`. -/
theorem cphNode_spec (S : List α) {i : ℕ} (hi : i < S.length) :
    cphNode S i ∈ cph S ∧ cphNode S i ≠ [] ∧ cphNode S i <+: pd (S.drop i) := by
  have ht : S.length - 1 - i < (suffixPDs S).length := by simp; omega
  obtain ⟨hmem, hpref⟩ := shtNodeOf_mem_and_prefix (suffixPDs S) ht
  obtain ⟨hne, _, _⟩ := shtNodeOf_spec (validSHTSeq_suffixPDs S) ht
  have hsub : S.length - 1 - (S.length - 1 - i) = i := by omega
  rw [getElem_suffixPDs, hsub] at hpref
  exact ⟨hmem, hne, hpref⟩

/-- `cphNode S i` is injective on `0 ≤ i < S.length`. -/
theorem cphNode_injective (S : List α) {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (heq : cphNode S i = cphNode S j) : i = j := by
  have h := shtNodeOf_injective (validSHTSeq_suffixPDs S) (by simp; omega) (by simp; omega) heq
  omega

/-- For any `i < S.length`, `cphMrp S i = longestPrefixIn (cph S) (pd (S.drop i))`. -/
theorem cphMrp_eq_longestPrefixIn (S : List α) {i : ℕ} (hi : i < S.length) :
    cphMrp S i = longestPrefixIn (cph S) (pd (S.drop i)) := by
  unfold cphMrp shtMrp
  have ht : S.length - 1 - i < (suffixPDs S).length := by simp; omega
  have hsub : S.length - 1 - (S.length - 1 - i) = i := by omega
  simp only [cph, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some,
    getElem_suffixPDs, hsub]

/-- For any `i < S.length`, `(cph S).getD (S.length - i) [] = cphNode S i`. -/
theorem cph_getD_sub_eq_cphNode (S : List α) {i : ℕ} (hi : i < S.length) :
    (cph S).getD (S.length - i) [] = cphNode S i := by
  have hlt : S.length - i < (cph S).length := by rw [length_cph]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  unfold cphNode
  rw [shtNodeOf_eq_getElem (suffixPDs S) (by rw [length_suffixPDs]; omega)]
  have hidx : S.length - 1 - i + 1 = S.length - i := by omega
  simp only [show shtBuild (suffixPDs S) = cph S from rfl, hidx]

/-- Helper: for any non-empty `T`, `pd (c :: T) ∉ cph T`. -/
private theorem pd_cons_not_mem_cph (c : α) (T : List α) : pd (c :: T) ∉ cph T := by
  intro hmem
  rcases shtBuild_mem_nil_or_prefix (suffixPDs T) _ hmem with hnil | ⟨j, hj, hp⟩
  · have := congrArg List.length hnil; simp at this
  · have hlen := hp.length_le
    simp only [length_suffixPDs, getElem_suffixPDs, length_pd, List.length_drop,
      List.length_cons] at hj hlen
    omega

/-- Key structural invariant of string CPHs: `cph S` is closed under `slink`. -/
theorem slink_mem_cph (S : List α) : ∀ u ∈ cph S, slink u ∈ cph S := by
  suffices h : ∀ n (L : List α), L.length ≤ n → ∀ u ∈ cph L, slink u ∈ cph L from
    h S.length S (le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hlen u hu
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    simp only [cph_nil, List.mem_singleton] at hu
    subst hu; simp
  | succ m ih =>
    intro L hlen u hu
    cases L with
    | nil =>
      simp only [cph_nil, List.mem_singleton] at hu
      subst hu; simp
    | cons c T =>
      rw [cph_cons, List.mem_append, List.mem_singleton] at hu
      rcases hu with huT | rfl
      · rw [cph_cons]
        exact List.mem_append_left _ (ih T (by simp at hlen; omega) u huT)
      · rw [cph_cons]
        apply List.mem_append_left
        cases T with
        | nil =>
          have hpd : pd [c] = [0] := by
            apply List.ext_getElem (by simp)
            intro k hk _; have hk0 : k = 0 := by simpa using hk
            subst hk0; simp [pdAt_zero]
          have hu1 : shortestFreshPrefix (cph ([] : List α)) (pd [c]) = [0] := by
            rw [hpd, cph_nil]; simp [shortestFreshPrefix]
          rw [hu1]
          have hs0 : slink [0] = [] := List.eq_nil_of_length_eq_zero (by simp)
          rw [hs0]; exact nil_mem_cph _
        | cons d T' =>
          set u_new := shortestFreshPrefix (cph (d :: T')) (pd (c :: d :: T'))
          set u_prev := shortestFreshPrefix (cph T') (pd (d :: T'))
          have hne_new : pd (c :: d :: T') ≠ [] := by
            intro h; have := congrArg List.length h; simp at this
          have hnot_new : pd (c :: d :: T') ∉ cph (d :: T') := pd_cons_not_mem_cph c (d :: T')
          obtain ⟨hpref_new, hu_new_ne, _, _⟩ := shortestFreshPrefix_spec hne_new hnot_new
          have hu_new_pos : 0 < u_new.length := List.length_pos_iff.mpr hu_new_ne
          have hpar : u_new.dropLast ∈ cph (d :: T') :=
            shortestFreshPrefix_dropLast_mem (nil_mem_cph _) hne_new hnot_new
          have hu_new_take : u_new = (pd (c :: d :: T')).take u_new.length := by
            obtain ⟨r, hr⟩ := hpref_new; rw [← hr, List.take_left]
          have hsl_new : slink u_new = (pd (d :: T')).take (u_new.length - 1) := by
            have h1 : u_new.length = (u_new.length - 1) + 1 := by omega
            conv_lhs => rw [hu_new_take, h1]
            rw [slink_take, slink_pd_cons]
          have hne_prev : pd (d :: T') ≠ [] := by
            intro h; have := congrArg List.length h; simp at this
          have hnot_prev : pd (d :: T') ∉ cph T' := pd_cons_not_mem_cph d T'
          obtain ⟨hpref_prev, _, hu_prev_not, _⟩ := shortestFreshPrefix_spec hne_prev hnot_prev
          have hu_prev_take : u_prev = (pd (d :: T')).take u_prev.length := by
            obtain ⟨r, hr⟩ := hpref_prev; rw [← hr, List.take_left]
          have hu_prev_mem : u_prev ∈ cph (d :: T') := by
            rw [cph_cons]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hlen_le : u_new.length - 1 ≤ u_prev.length := by
            rw [cph_cons, List.mem_append, List.mem_singleton] at hpar
            rcases hpar with hparT' | hpar_eq
            · have hsl_par_mem : slink u_new.dropLast ∈ cph T' :=
                ih T' (by simp at hlen; omega) _ hparT'
              have hsl_par_eq : slink u_new.dropLast = (pd (d :: T')).take (u_new.length - 2) := by
                have hdl : u_new.dropLast = (pd (c :: d :: T')).take (u_new.length - 1) := by
                  rw [List.dropLast_eq_take]
                  conv_lhs => arg 2; rw [hu_new_take]
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rcases Nat.lt_or_ge (u_new.length - 1) 1 with h0 | h1
                · have hsub1 : u_new.length - 1 = 0 := by omega
                  have hsub2 : u_new.length - 2 = 0 := by omega
                  simp [hdl, hsub1, hsub2]
                · rw [hdl, show u_new.length - 1 = (u_new.length - 2) + 1 by omega,
                    slink_take, slink_pd_cons]
              by_contra hgt
              push Not at hgt
              have hup_pref : u_prev <+: slink u_new.dropLast := by
                have htk : (pd (d :: T')).take u_prev.length =
                    ((pd (d :: T')).take (u_new.length - 2)).take u_prev.length := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [hu_prev_take, hsl_par_eq, htk]
                exact List.take_prefix _ _
              exact hu_prev_not (cph_prefix_closed T' hsl_par_mem hup_pref)
            · have hdl_len : u_new.length - 1 = u_prev.length := by
                simpa [List.length_dropLast] using congrArg List.length hpar_eq
              omega
          rw [hsl_new]
          have hpref_up : (pd (d :: T')).take (u_new.length - 1) <+: u_prev := by
            have htk : (pd (d :: T')).take (u_new.length - 1) =
                ((pd (d :: T')).take u_prev.length).take (u_new.length - 1) := by
              rw [List.take_take, Nat.min_eq_left hlen_le]
            rw [hu_prev_take, htk]
            exact List.take_prefix _ _
          exact cph_prefix_closed (d :: T') hu_prev_mem hpref_up

/-- For any string `c :: d :: T'`, `slink (cphNode (c :: d :: T') 0)` is a prefix of
`cphNode (d :: T') 0` (the core invariant of Algorithm 1 in `main.tex:687-705`). -/
theorem slink_cphNode_cons_prefix (c d : α) (T' : List α) :
    slink (cphNode (c :: d :: T') 0) <+: cphNode (d :: T') 0 := by
  rw [cphNode_cons_zero, cphNode_cons_zero]
  set u_new := shortestFreshPrefix (cph (d :: T')) (pd (c :: d :: T'))
  set u_prev := shortestFreshPrefix (cph T') (pd (d :: T'))
  have hne_new : pd (c :: d :: T') ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  have hnot_new : pd (c :: d :: T') ∉ cph (d :: T') := pd_cons_not_mem_cph c (d :: T')
  obtain ⟨hpref_new, hu_new_ne, _, _⟩ := shortestFreshPrefix_spec hne_new hnot_new
  have hu_new_pos : 0 < u_new.length := List.length_pos_iff.mpr hu_new_ne
  have hpar : u_new.dropLast ∈ cph (d :: T') :=
    shortestFreshPrefix_dropLast_mem (nil_mem_cph _) hne_new hnot_new
  have hu_new_take : u_new = (pd (c :: d :: T')).take u_new.length := by
    obtain ⟨r, hr⟩ := hpref_new; rw [← hr, List.take_left]
  have hsl_new : slink u_new = (pd (d :: T')).take (u_new.length - 1) := by
    have h1 : u_new.length = (u_new.length - 1) + 1 := by omega
    conv_lhs => rw [hu_new_take, h1]
    rw [slink_take, slink_pd_cons]
  have hne_prev : pd (d :: T') ≠ [] := by
    intro h; have := congrArg List.length h; simp at this
  have hnot_prev : pd (d :: T') ∉ cph T' := pd_cons_not_mem_cph d T'
  obtain ⟨hpref_prev, _, hu_prev_not, _⟩ := shortestFreshPrefix_spec hne_prev hnot_prev
  have hu_prev_take : u_prev = (pd (d :: T')).take u_prev.length := by
    obtain ⟨r, hr⟩ := hpref_prev; rw [← hr, List.take_left]
  have hlen_le : u_new.length - 1 ≤ u_prev.length := by
    rw [cph_cons, List.mem_append, List.mem_singleton] at hpar
    rcases hpar with hparT' | hpar_eq
    · have hsl_par_mem : slink u_new.dropLast ∈ cph T' := slink_mem_cph T' _ hparT'
      have hsl_par_eq : slink u_new.dropLast = (pd (d :: T')).take (u_new.length - 2) := by
        have hdl : u_new.dropLast = (pd (c :: d :: T')).take (u_new.length - 1) := by
          rw [List.dropLast_eq_take]
          conv_lhs => arg 2; rw [hu_new_take]
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rcases Nat.lt_or_ge (u_new.length - 1) 1 with h0 | h1
        · have hsub1 : u_new.length - 1 = 0 := by omega
          have hsub2 : u_new.length - 2 = 0 := by omega
          simp [hdl, hsub1, hsub2]
        · rw [hdl, show u_new.length - 1 = (u_new.length - 2) + 1 by omega,
            slink_take, slink_pd_cons]
      by_contra hgt
      push Not at hgt
      have hup_pref : u_prev <+: slink u_new.dropLast := by
        have htk : (pd (d :: T')).take u_prev.length =
            ((pd (d :: T')).take (u_new.length - 2)).take u_prev.length := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hu_prev_take, hsl_par_eq, htk]
        exact List.take_prefix _ _
      exact hu_prev_not (cph_prefix_closed T' hsl_par_mem hup_pref)
    · have hdl_len : u_new.length - 1 = u_prev.length := by
        simpa [List.length_dropLast] using congrArg List.length hpar_eq
      omega
  have htk : (pd (d :: T')).take (u_new.length - 1) =
      ((pd (d :: T')).take u_prev.length).take (u_new.length - 1) := by
    rw [List.take_take, Nat.min_eq_left hlen_le]
  rw [hsl_new, hu_prev_take, htk]
  exact List.take_prefix _ _

/-! ### Reversed Suffix Links, Lemma 4, and Lemma 5 -/

/-- Reversed suffix link relation `rslink(v, a) = u` (`main.tex:591-593`). -/
@[expose] def IsRslink (v : List ℕ) (a : ℕ) (u : List ℕ) : Prop :=
  u ≠ [] ∧ slink u = v ∧ (frontPointers u).length = a

/-- For any singleton string `[c]`, `cph [c] = [[], [0]]`. -/
theorem cph_singleton (c : α) : cph [c] = [[], [0]] := by
  have hpd : pd [c] = [0] := by
    apply List.ext_getElem (by simp)
    intro k hk₁ _; have hk0 : k = 0 := by simpa using hk₁
    subst hk0; simp [pdAt_zero]
  rw [cph_cons, cph_nil, hpd]
  simp [shortestFreshPrefix]

/-- For any non-empty string `S`, `[0] ∈ cph S`. -/
theorem zero_mem_cph_of_ne_nil {S : List α} (hne : S ≠ []) : [0] ∈ cph S := by
  have hsplit : S = S.dropLast ++ [S.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hsplit]
  exact mem_cph_append_left S.dropLast [S.getLast hne] (by simp [cph_singleton])

/-- Uniqueness of reversed suffix link targets among nodes of `cph S` (`main.tex:591-593`). -/
theorem isRslink_unique_of_mem_cph (S : List α) {v u₁ u₂ : List ℕ} {a : ℕ}
    (hu₁ : u₁ ∈ cph S) (hu₂ : u₂ ∈ cph S)
    (h₁ : IsRslink v a u₁) (h₂ : IsRslink v a u₂) : u₁ = u₂ := by
  obtain ⟨i₁, _, hpd₁⟩ := mem_cph_exists_substring S hu₁
  obtain ⟨i₂, _, hpd₂⟩ := mem_cph_exists_substring S hu₂
  have hne₁ : (S.drop i₁).take u₁.length ≠ [] := by
    intro h; rw [h, pd_nil] at hpd₁; exact h₁.1 hpd₁
  have hne₂ : (S.drop i₂).take u₂.length ≠ [] := by
    intro h; rw [h, pd_nil] at hpd₂; exact h₂.1 hpd₂
  have heq₁ := pd_eq_prependPD_slink _ hne₁
  have heq₂ := pd_eq_prependPD_slink _ hne₂
  rw [← hpd₁, h₁.2.1, h₁.2.2] at heq₁
  rw [← hpd₂, h₂.2.1, h₂.2.2] at heq₂
  exact heq₁.trans heq₂.symm

/-- **Lemma 4 (`lem:upper_bound_a`, `main.tex:597-612`)**:
For any reversed suffix link `rslink(v, a) = u` between nodes of `CPH(S)`, `a ≤ σ_S`. -/
theorem rslink_label_le_alphabetSize (S : List α) {u v : List ℕ} {a : ℕ}
    (hu : u ∈ cph S) (h : IsRslink v a u) : a ≤ alphabetSize S := by
  have hv : v ∈ cph S := h.2.1 ▸ slink_mem_cph S u hu
  obtain ⟨i, _, hpdv⟩ := mem_cph_exists_substring S hv
  have h1 : a ≤ (zeroPositions v).length := by
    rw [← h.2.2, ← h.2.1]
    exact length_frontPointers_le_zeroPositions_slink u
  have h2 : (zeroPositions v).length ≤ alphabetSize ((S.drop i).take v.length) := by
    conv_lhs => rw [hpdv]
    exact length_zeroPositions_pd_le ((S.drop i).take v.length)
  have h3 : alphabetSize ((S.drop i).take v.length) ≤ alphabetSize S :=
    (alphabetSize_take_le _ _).trans (alphabetSize_drop_le S i)
  exact h1.trans (h2.trans h3)

/-- `slink` commutes with `dropLast`: `slink u.dropLast = (slink u).dropLast`. -/
theorem slink_dropLast (u : List ℕ) : slink u.dropLast = (slink u).dropLast := by
  cases u with
  | nil => simp
  | cons x xs =>
    rw [List.dropLast_eq_take, List.dropLast_eq_take, length_slink]
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      exact slink_take (x :: y :: ys) ys.length

/-- **Lemma 5 (`lem:monotonicity`, `main.tex:644-655`)**:
If `rslink(v, a) = u` and `rslink(v', a') = u'` with `u' = parent(u)` (which automatically
satisfies `v' = parent(v)` by `slink_dropLast`), then `a' ≤ a ≤ a' + 1` (i.e. `0 ≤ a - a' ≤ 1`). -/
theorem rslink_label_monotonicity {v u v' u' : List ℕ} {a a' : ℕ}
    (h : IsRslink v a u) (h' : IsRslink v' a' u') (hu' : u' = u.dropLast) :
    a' ≤ a ∧ a ≤ a' + 1 := by
  obtain ⟨hne, _, hfp⟩ := h
  obtain ⟨_, _, hfp'⟩ := h'
  have hu_eq : u = u' ++ [u.getLast hne] := by
    rw [hu', List.dropLast_append_getLast hne]
  have hlen := length_frontPointers_append_singleton u' (u.getLast hne)
  rw [← hu_eq, hfp, hfp'] at hlen
  split_ifs at hlen <;> omega

/-- **Lemma 9 (`lem:number_of_branches`, `main.tex:1080-1093`, sharp repaired bound for `CPH(S)`)**:
Any node `v` in `CPH(S)` has at most `|v| + 1` outgoing edges. -/
theorem outEdges_cph_le_length_add_one (S : List α) (v : List ℕ) :
    (outEdges (cph S) v).length ≤ v.length + 1 := by
  refine outEdges_sht_le_length_add_one (fun w hw j hj => ?_) v
  rw [suffixPDs, List.mem_map] at hw
  obtain ⟨t, _, rfl⟩ := hw
  rw [getElem_pd]
  exact pdAt_le _ j

/-- **Lemma 10 (`lemma:decendant_condition`, `main.tex:1104-1111`, string CPH form)**:
For any node `u ∈ cph S` and position `i < S.length`,
`(pd (S.drop i)).take u.length = u` iff `u` is an ancestor of `cphNode S i` or of `cphMrp S i`. -/
theorem cph_descendant_condition (S : List α) {u : List ℕ} (hu : u ∈ cph S)
    {i : ℕ} (hi : i < S.length) :
    (pd (S.drop i)).take u.length = u ↔ u <+: cphNode S i ∨ u <+: cphMrp S i := by
  have ht : S.length - 1 - i < (suffixPDs S).length := by simp; omega
  have hsub : S.length - 1 - (S.length - 1 - i) = i := by omega
  have h1 := sht_descendant_condition (suffixPDs S) hu ht
  rw [getElem_suffixPDs, hsub] at h1
  unfold cphNode cphMrp
  rw [← h1]
  constructor
  · intro heq
    rw [← heq]
    exact List.take_prefix _ _
  · intro hpref
    obtain ⟨r, hr⟩ := hpref
    rw [← hr, List.take_left]

end StringCPH

/-! ### Lemma 7 (`lem:many_branches`) and Lemma 9 Counterexample & Tightness -/

section BranchingBounds

/-- Helper: PD encoding of `m` identical characters `0` is `0 :: replicate (m - 1) 1`. -/
private theorem pd_replicate_zero : ∀ m : ℕ, 1 ≤ m →
    pd (List.replicate m (0 : Fin 2)) = 0 :: List.replicate (m - 1) 1
  | 0, hm => by omega
  | m + 1, _ => by
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      rw [length_pd, List.length_replicate] at hj₁
      rw [getElem_pd]
      cases j with
      | zero => simp [pdAt_zero]
      | succ j' =>
        simp only [List.getElem_cons_succ, List.getElem_replicate]
        refine (pdAt_eq_pos_iff _ (by simp; omega) (by omega)).mpr
          ⟨j', by omega, by omega, ?_, ?_⟩
        · simp
        · intro m' hm1 hm2; omega

/-- Helper: `0 :: replicate (m - 1) 1 ∈ cph (replicate m (0 : Fin 2))` for `m ≥ 1`. -/
private theorem zero_ones_mem_cph_replicate : ∀ m : ℕ, 1 ≤ m →
    (0 :: List.replicate (m - 1) 1) ∈ cph (List.replicate m (0 : Fin 2))
  | 0, hm => by omega
  | 1, _ => by
    have h1 : (0 :: List.replicate 0 1) = (pd ((0 : Fin 2) :: [])).take 1 := by
      have hpd : pd ((0 : Fin 2) :: []) = [0] := pd_replicate_zero 1 (le_refl 1)
      rw [hpd]; rfl
    rw [show List.replicate 1 (0 : Fin 2) = (0 : Fin 2) :: [] from rfl, h1]
    exact take_succ_mem_cph_cons (k := 0) (by simp) (by simp)
  | m + 2, _ => by
    have ih := zero_ones_mem_cph_replicate (m + 1) (by omega)
    have hpd := pd_replicate_zero (m + 2) (by omega)
    have htake : (pd (List.replicate (m + 2) (0 : Fin 2))).take (m + 1) =
        0 :: List.replicate m 1 := by
      rw [hpd]
      simp [List.take_succ_cons, List.take_replicate]
    have hfull : (pd (List.replicate (m + 2) (0 : Fin 2))).take (m + 2) =
        0 :: List.replicate (m + 1) 1 := by
      rw [hpd, List.take_of_length_le (by simp)]
      rfl
    change (0 :: List.replicate (m + 1) 1) ∈ cph (0 :: List.replicate (m + 1) (0 : Fin 2))
    rw [List.replicate_succ] at htake hfull
    rw [← hfull]
    exact take_succ_mem_cph_cons (k := m + 1) (by simp) (by simpa [htake] using ih)

/-- Helper: a single block `0^{k - ℓ + 1} ++ 1^{ℓ - 1}` of length `k` (for `2 ≤ ℓ ≤ k`). -/
private def branchBlock (k ℓ : ℕ) : List (Fin 2) :=
  List.replicate (k - ℓ + 1) 0 ++ List.replicate (ℓ - 1) 1

private theorem length_branchBlock {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    (branchBlock k ℓ).length = k := by
  simp [branchBlock]; omega

/-- Helper: sum of `replicate n a` equals `n * a`. -/
private theorem sum_replicate_nat (n a : ℕ) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Concatenation of blocks `ℓ = 2, ..., k` followed by `0^{k+1}` (length `k² + 1`). -/
def branchCore (k : ℕ) : List (Fin 2) :=
  ((List.range (k - 1)).map fun j => branchBlock k (j + 2)).flatten ++ List.replicate (k + 1) 0

/-- Length of `branchCore k` is `k * k + 1` for all `k ≥ 1`. -/
theorem length_branchCore {k : ℕ} (hk : 1 ≤ k) : (branchCore k).length = k * k + 1 := by
  unfold branchCore
  rw [List.length_append, List.length_replicate, List.length_flatten, List.map_map]
  have hconst : (List.range (k - 1)).map (List.length ∘ fun j => branchBlock k (j + 2)) =
      List.replicate (k - 1) k := by
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.length_map, List.length_range] at hj₁
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
      exact length_branchBlock (by omega) (by omega)
  rw [hconst, sum_replicate_nat]
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul]
    omega

/-- Key PD evaluation on `branchBlock k ℓ ++ 0 :: rest` (`2 ≤ ℓ ≤ k`):
the prefix of length `k + 1` of its PD encoding is `(0 :: replicate (k - 1) 1) ++ [ℓ]`. -/
private theorem pd_take_branchBlock_zero {k ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (rest : List (Fin 2)) :
    (pd (branchBlock k ℓ ++ 0 :: rest)).take (k + 1) =
      (0 :: List.replicate (k - 1) 1) ++ [ℓ] := by
  set B := branchBlock k ℓ ++ 0 :: rest
  have hblen : (branchBlock k ℓ).length = k := length_branchBlock (by omega) hℓk
  have hBlen : k + 1 ≤ B.length := by simp [B, hblen]
  have hgetB : ∀ j (hj : j < k + 1),
      B[j]'(lt_of_lt_of_le hj hBlen) =
        if j ≤ k - ℓ then (0 : Fin 2)
        else if j < k then (1 : Fin 2)
        else (0 : Fin 2) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
    · have h1 : B[j]'(lt_of_lt_of_le hj hBlen) = (branchBlock k ℓ)[j]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [h1]
      unfold branchBlock
      by_cases hle : j ≤ k - ℓ
      · simp only [hle, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · simp only [hle, hjk, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · subst j
      have hnot1 : ¬ k ≤ k - ℓ := by omega
      have hnot2 : ¬ k < k := Nat.lt_irrefl k
      simp only [hnot1, hnot2, ↓reduceIte]
      rw [show B[k]'(lt_of_lt_of_le hj hBlen) = (0 :: rest)[0]'(by simp) by
        simp [B, hblen]]
      rfl
  apply List.ext_getElem
  · simp [List.length_take, hBlen]; omega
  · intro j hj₁ hj₂
    have hjk1 : j < k + 1 := by simp [List.length_take, hBlen] at hj₁; omega
    rw [List.getElem_take, getElem_pd]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk1) with hjk | hjeq
    · rw [List.getElem_append_left (by simp; omega)]
      cases j with
      | zero => simp [pdAt_zero]
      | succ j' =>
        simp only [List.getElem_cons_succ, List.getElem_replicate]
        refine (pdAt_eq_pos_iff B (lt_of_lt_of_le hjk1 hBlen) (by omega)).mpr
          ⟨j', by omega, by omega, ?_, ?_⟩
        · rw [hgetB j' (by omega), hgetB (j' + 1) hjk1]
          split_ifs <;> omega
        · intro m hm1 hm2; omega
    · subst j
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_replicate, List.getElem_singleton]
      refine (pdAt_eq_pos_iff B (lt_of_lt_of_le hjk1 hBlen) (by omega)).mpr
        ⟨k - ℓ, by omega, by omega, ?_, ?_⟩
      · rw [hgetB (k - ℓ) (by omega), hgetB k hjk1]
        have hn1 : ¬ k ≤ k - ℓ := by omega
        simp [hn1]
      · intro m hm1 hm2
        rw [hgetB k hjk1, hgetB m (by omega)]
        have h1 : ¬ m ≤ k - ℓ := by omega
        have h2 : ¬ k ≤ k - ℓ := by omega
        have h3 : ¬ k < k := Nat.lt_irrefl k
        simp only [h1, h2, h3, hm2, ↓reduceIte]
        decide

/-- Helper: decomposing `branchCore k` at any block index `j < k - 1`. -/
private theorem branchCore_split {k j : ℕ} (hj : j < k - 1) :
    ∃ A rest : List (Fin 2),
      branchCore k = A ++ branchBlock k (j + 2) ++ 0 :: rest ∧
      ∃ C : List (Fin 2), rest = C ++ List.replicate k 0 := by
  set blocks := (List.range (k - 1)).map fun t => branchBlock k (t + 2)
  have hjlen : j < blocks.length := by simp [blocks, hj]
  have hsplit : blocks = blocks.take j ++ blocks[j] :: blocks.drop (j + 1) := by
    simp
  have hblock_j : blocks[j] = branchBlock k (j + 2) := by simp [blocks]
  have hflat : blocks.flatten =
      (blocks.take j).flatten ++ branchBlock k (j + 2) ++ (blocks.drop (j + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp [hblock_j, List.append_assoc]
  unfold branchCore
  rw [hflat]
  set tailB := (blocks.drop (j + 1)).flatten
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hlast | hmore
  · have hdrop : blocks.drop (j + 1) = [] := List.drop_eq_nil_of_le (by simp [blocks]; omega)
    refine ⟨(blocks.take j).flatten, List.replicate k 0, ?_, [], by simp⟩
    simp [tailB, hdrop, List.replicate_succ, List.append_assoc]
  · have hnext_lt : j + 1 < blocks.length := by simp [blocks]; omega
    have hdrop : blocks.drop (j + 1) = blocks[j + 1] :: blocks.drop (j + 2) :=
      List.drop_eq_getElem_cons hnext_lt
    have hnext_val : blocks[j + 1] = branchBlock k (j + 3) := by simp [blocks]
    have hnext_zero : ∃ s, branchBlock k (j + 3) = 0 :: s := by
      unfold branchBlock
      have hrep : List.replicate (k - (j + 3) + 1) (0 : Fin 2) =
          0 :: List.replicate (k - (j + 3)) 0 := List.replicate_succ
      exact ⟨List.replicate (k - (j + 3)) 0 ++ List.replicate (j + 2) 1, by simp [hrep]⟩
    obtain ⟨s, hs⟩ := hnext_zero
    refine ⟨(blocks.take j).flatten,
      s ++ (blocks.drop (j + 2)).flatten ++ List.replicate (k + 1) 0, ?_,
      s ++ (blocks.drop (j + 2)).flatten ++ [0], ?_⟩
    · simp only [tailB, hdrop, hnext_val, List.flatten_cons, hs, List.cons_append,
        List.append_assoc]
    · simp only [List.append_assoc, List.singleton_append, ← List.replicate_succ]

/-- For every `k ≥ 1`, node `v = 0 :: replicate (k - 1) 1` in `cph (branchCore k)` has outgoing
edges `1, 2, ..., k`, hence at least `k` outgoing edges. -/
theorem outEdges_branchCore_ge {k : ℕ} (hk : 1 ≤ k) :
    let v := 0 :: List.replicate (k - 1) 1
    v ∈ cph (branchCore k) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ℓ ∈ outEdges (cph (branchCore k)) v) ∧
    k ≤ (outEdges (cph (branchCore k)) v).length := by
  set v := 0 :: List.replicate (k - 1) 1
  have hv_mem_tail : v ∈ cph (List.replicate k (0 : Fin 2)) :=
    zero_ones_mem_cph_replicate k hk
  have hv_mem : v ∈ cph (branchCore k) := by
    have hsplit : branchCore k =
        (((List.range (k - 1)).map fun j => branchBlock k (j + 2)).flatten ++ [0]) ++
          List.replicate k 0 := by
      simp [branchCore, List.append_assoc, ← List.replicate_succ]
    rw [hsplit]
    exact mem_cph_append_left _ _ hv_mem_tail
  have hall : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ℓ ∈ outEdges (cph (branchCore k)) v := by
    intro ℓ h1 hℓk
    rw [mem_outEdges_iff]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · have hv1 : v ++ [1] = 0 :: List.replicate k 1 := by
        simp only [v, List.cons_append]
        congr 1
        conv_rhs => rw [show k = (k - 1) + 1 by omega, List.replicate_succ']
      rw [hv1]
      exact mem_cph_append_left _ (List.replicate (k + 1) 0)
        (zero_ones_mem_cph_replicate (k + 1) (by omega))
    · obtain ⟨A, rest, hcore_eq, C, hrest⟩ := branchCore_split (k := k) (j := ℓ - 2) (by omega)
      rw [show ℓ - 2 + 2 = ℓ by omega] at hcore_eq
      set B := branchBlock k ℓ ++ 0 :: rest
      have hBne : branchBlock k ℓ ≠ [] := by
        intro h; have hlen := congrArg List.length h
        rw [length_branchBlock (by omega) hℓk, List.length_nil] at hlen; omega
      obtain ⟨b, bTail, hbeq⟩ := List.exists_cons_of_ne_nil hBne
      have hv_in_tail : v ∈ cph (bTail ++ 0 :: rest) := by
        rw [hrest, show bTail ++ 0 :: (C ++ List.replicate k 0) =
          (bTail ++ 0 :: C) ++ List.replicate k 0 by simp [List.append_assoc]]
        exact mem_cph_append_left _ _ hv_mem_tail
      have hpd_take := pd_take_branchBlock_zero (k := k) (ℓ := ℓ) h2 hℓk rest
      have hpd_k : (pd (b :: (bTail ++ 0 :: rest))).take k = v := by
        have h1 : ((pd B).take (k + 1)).take k = v := by
          rw [hpd_take, List.take_left' (by simp; omega)]
        rw [List.take_take, Nat.min_eq_left (by omega)] at h1
        simpa [B, hbeq] using h1
      have hmem_B : v ++ [ℓ] ∈ cph B := by
        rw [← hpd_take]
        have hblen : (branchBlock k ℓ).length = k := length_branchBlock (by omega) hℓk
        have hklt : k < (b :: (bTail ++ 0 :: rest)).length := by
          have : (b :: (bTail ++ 0 :: rest)).length = B.length := by simp [B, hbeq]
          rw [this]; simp [B, hblen]
        have hstep := take_succ_mem_cph_cons (c := b) (T := bTail ++ 0 :: rest) hklt
          (hpd_k ▸ hv_in_tail)
        simpa [B, hbeq] using hstep
      rw [hcore_eq, List.append_assoc]
      exact mem_cph_append_left A B hmem_B
  refine ⟨hv_mem, hall, ?_⟩
  rw [← List.toFinset_card_of_nodup (nodup_outEdges (cph (branchCore k)) v)]
  let S_idx : Finset ℕ := (Finset.range k).image (· + 1)
  have hsub : S_idx ⊆ (outEdges (cph (branchCore k)) v).toFinset := by
    intro ℓ hℓ
    simp only [S_idx, Finset.mem_image, Finset.mem_range] at hℓ
    obtain ⟨j, hj, rfl⟩ := hℓ
    exact List.mem_toFinset.mpr (hall (j + 1) (by omega) (by omega))
  have hcard : S_idx.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)

/-- **Lemma 7 (`lem:many_branches`, `main.tex:796-809`)**:
For every `n ≥ 1`, there exists a binary string `S : List (Fin 2)` of length `n` and a node
`v ∈ cph S` with at least `Nat.sqrt (n - 1)` outgoing edges (`Ω(√n)`). -/
theorem exists_binary_string_sqrt_outEdges (n : ℕ) (hn : 1 ≤ n) :
    ∃ (S : List (Fin 2)) (v : List ℕ),
      S.length = n ∧ v ∈ cph S ∧ Nat.sqrt (n - 1) ≤ (outEdges (cph S) v).length := by
  set k := Nat.sqrt (n - 1)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · refine ⟨List.replicate n (0 : Fin 2), [], List.length_replicate, nil_mem_cph _, ?_⟩
    rw [hk0]; exact Nat.zero_le _
  · have hlen_core : (branchCore k).length = k * k + 1 := length_branchCore hkpos
    have hsq : k * k ≤ n - 1 := Nat.sqrt_le (n - 1)
    have hle : (branchCore k).length ≤ n := by omega
    set pad := List.replicate (n - (branchCore k).length) (0 : Fin 2)
    set S := pad ++ branchCore k
    set v := 0 :: List.replicate (k - 1) 1
    obtain ⟨hv_mem, hall, _⟩ := outEdges_branchCore_ge hkpos
    refine ⟨S, v, by simp [S, pad]; omega, mem_cph_append_left pad _ hv_mem, ?_⟩
    rw [← List.toFinset_card_of_nodup (nodup_outEdges (cph S) v)]
    let S_idx : Finset ℕ := (Finset.range k).image (· + 1)
    have hsub : S_idx ⊆ (outEdges (cph S) v).toFinset := by
      intro ℓ hℓ
      simp only [S_idx, Finset.mem_image, Finset.mem_range] at hℓ
      obtain ⟨j, hj, rfl⟩ := hℓ
      rw [List.mem_toFinset, mem_outEdges_iff]
      have hmem := (mem_outEdges_iff _ _ _).mp (hall (j + 1) (by omega) (by omega))
      exact mem_cph_append_left pad _ hmem
    have hcard : S_idx.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hsub)

/-- **Sharpness of the repaired Lemma 9 bound `≤ |v| + 1`**:
For every depth `k : ℕ`, there exists a binary string `S : List (Fin 2)` and a node `v ∈ cph S`
of length `k` having exactly `k + 1` outgoing edges. -/
theorem outEdges_cph_sharp (k : ℕ) :
    ∃ (S : List (Fin 2)) (v : List ℕ),
      v ∈ cph S ∧ v.length = k ∧ (outEdges (cph S) v).length = v.length + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨[0], [], nil_mem_cph _, rfl, ?_⟩
    apply le_antisymm (outEdges_cph_le_length_add_one [0] [])
    have h0 : (0 : ℕ) ∈ outEdges (cph ([0] : List (Fin 2))) [] := by
      rw [mem_outEdges_iff]
      simpa using zero_ones_mem_cph_replicate 1 (le_refl 1)
    have hpos : 0 < (outEdges (cph ([0] : List (Fin 2))) []).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem h0)
    exact Nat.succ_le_of_lt hpos
  · set S := List.replicate k (1 : Fin 2) ++ branchCore k
    set v := 0 :: List.replicate (k - 1) 1
    obtain ⟨hv_mem, hall, _⟩ := outEdges_branchCore_ge hk
    have hcore_head : ∃ rest, branchCore k = 0 :: rest := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · refine ⟨[0], ?_⟩; decide
      · unfold branchCore
        rw [show k - 1 = (k - 2) + 1 by omega, List.range_succ_eq_map]
        simp only [List.map_cons, List.flatten_cons, branchBlock]
        have hrep : List.replicate (k - (0 + 2) + 1) (0 : Fin 2) =
            0 :: List.replicate (k - 2) 0 := by
          rw [show k - (0 + 2) + 1 = (k - 2) + 1 by omega, List.replicate_succ]
        rw [hrep]
        simp only [List.cons_append, List.append_assoc]
        exact ⟨_, rfl⟩
    obtain ⟨rest, hcore_eq⟩ := hcore_head
    have hpd0 : (pd S).take (k + 1) = v ++ [0] := by
      have hS : S = List.replicate k (1 : Fin 2) ++ 0 :: rest := by rw [← hcore_eq]
      rw [hS]
      set B := List.replicate k (1 : Fin 2) ++ 0 :: rest
      have hBlen : k + 1 ≤ B.length := by simp [B]
      have hgetB : ∀ j (hj : j < k + 1),
          B[j]'(lt_of_lt_of_le hj hBlen) = if j < k then (1 : Fin 2) else 0 := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjeq
        · simp only [hjk, ↓reduceIte, B]
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · subst j
          simp only [Nat.lt_irrefl, ↓reduceIte, B]
          rw [List.getElem_append_right (by simp)]
          simp
      apply List.ext_getElem
      · simp [List.length_take, hBlen, v]; omega
      · intro j hj₁ hj₂
        have hjk1 : j < k + 1 := by simp [List.length_take, hBlen] at hj₁; omega
        rw [List.getElem_take, getElem_pd]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk1) with hjk | hjeq
        · rw [List.getElem_append_left (by simp [v]; omega)]
          cases j with
          | zero => simp [v, pdAt_zero]
          | succ j' =>
            simp only [v, List.getElem_cons_succ, List.getElem_replicate]
            refine (pdAt_eq_pos_iff B (lt_of_lt_of_le hjk1 hBlen) (by omega)).mpr
              ⟨j', by omega, by omega, ?_, ?_⟩
            · rw [hgetB j' (by omega), hgetB (j' + 1) hjk1]
              simp [hjk, show j' < k by omega]
            · intro m hm1 hm2; omega
        · subst j
          rw [List.getElem_append_right (by simp [v]; omega)]
          simp only [v, List.length_cons, List.length_replicate, List.getElem_singleton]
          refine (pdAt_eq_zero_iff B (lt_of_lt_of_le hjk1 hBlen)).mpr fun j hj => ?_
          rw [hgetB k hjk1, hgetB j (by omega)]
          simp only [Nat.lt_irrefl, hj, ↓reduceIte]
          decide
    have h0_mem : v ++ [0] ∈ cph S := by
      have hS_cons : S = 1 :: (List.replicate (k - 1) (1 : Fin 2) ++ branchCore k) := by
        have hrep : List.replicate k (1 : Fin 2) = 1 :: List.replicate (k - 1) 1 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          exact List.replicate_succ
        simp only [S, hrep, List.cons_append]
      have hv_tail : v ∈ cph (List.replicate (k - 1) (1 : Fin 2) ++ branchCore k) :=
        mem_cph_append_left _ _ hv_mem
      have hpd_k : (pd S).take k = v := by
        have := congrArg (List.take k) hpd0
        rw [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by simp [v]; omega)] at this
        exact this
      have hklt : k < S.length := by
        have hlen := length_branchCore hk
        simp only [S, List.length_append, List.length_replicate, hlen]
        omega
      rw [← hpd0, hS_cons]
      have hpd_k' :
          (pd (1 :: (List.replicate (k - 1) (1 : Fin 2) ++ branchCore k))).take k = v := by
        rwa [← hS_cons]
      exact take_succ_mem_cph_cons (by simpa [hS_cons] using hklt) (hpd_k' ▸ hv_tail)
    refine ⟨S, v, mem_cph_append_left _ _ hv_mem, by simp [v]; omega, ?_⟩
    apply le_antisymm (outEdges_cph_le_length_add_one S v)
    rw [← List.toFinset_card_of_nodup (nodup_outEdges (cph S) v)]
    have hsub : Finset.range (v.length + 1) ⊆ (outEdges (cph S) v).toFinset := by
      intro ℓ hℓ
      rw [Finset.mem_range] at hℓ
      rw [List.mem_toFinset, mem_outEdges_iff]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · exact h0_mem
      · have hℓk : ℓ ≤ k := by simp [v] at hℓ; omega
        exact mem_cph_append_left _ _ ((mem_outEdges_iff _ _ _).mp (hall ℓ hpos hℓk))
    exact (by rw [Finset.card_range] : v.length + 1 ≤ (Finset.range (v.length + 1)).card).trans
      (Finset.card_le_card hsub)

/-- **Counterexample to the literal `≤ |v|` statement of Lemma 9 (`lem:number_of_branches`,
`main.tex:1080-1093`)**:
There exists a binary string `S : List (Fin 2)` and a non-root node `v ∈ cph S`
with `v.length < (outEdges (cph S) v).length` (explicitly `S = [1, 0, 0]`, `v = [0]` from
`outEdges_cph_sharp 1`, which has outgoing edges `0` and `1`). -/
theorem outEdges_cph_literal_bound_false :
    ∃ (S : List (Fin 2)) (v : List ℕ),
      v ∈ cph S ∧ v ≠ [] ∧ v.length < (outEdges (cph S) v).length := by
  obtain ⟨S, v, hv_mem, hv_len, hv_out⟩ := outEdges_cph_sharp 1
  exact ⟨S, v, hv_mem, List.ne_nil_of_length_pos (by omega), by omega⟩

end BranchingBounds

end

end Papers.arxiv_2106_01595
