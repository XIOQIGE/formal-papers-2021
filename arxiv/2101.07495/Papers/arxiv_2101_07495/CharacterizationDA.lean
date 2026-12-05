module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.ParametrizationDA

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Characterization of `DA` via `DA_k` (`arXiv:2101.07495`, Section 5.1)

Under standard Lean axioms, this module formalizes the exact language and variety equivalence
between `DA` and the hierarchy `DA_k` (`daParamVariety k`) from Section 5.1 of
Grosshans–Mckenzie–Segoufin (`arXiv:2101.07495`):

* `daParamVariety_le_da`: every variety `daParamVariety k` (`DA_k`) is contained in
  `MonoidVariety.da` (`DA`), proved by pumping strongly unambiguous monomials (`IsSUM`).
* `isSUL_markedConcat_left` and `isSUL_markedConcat_right`: closure of `SUL_k` (`IsSUL`) under
  unambiguous left-marked and right-marked concatenation (`SUL_{k₁}` and `SUL_{k₂}` into
  `SUL_{k₁ + k₂ + 1}`).
* `mem_varietyLang_da_iff_exists_isSUL`: over any finite alphabet `α`,
  `L ∈ VarietyLang α MonoidVariety.da ↔ ∃ k : ℕ, IsSUL α k L` (Gavaldà–Thérien / Grosshans).
* `contains_da_iff_exists_daParamVariety`: for every finite monoid `M`,
  `MonoidVariety.da.Contains M ↔ ∃ k : ℕ, (daParamVariety k).Contains M`
  ($\bigcup_{k \in \mathbb{N}} \mathbf{DA}_k = \mathbf{DA}$).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

/-! ### 1. Inclusion `DA_k ≤ DA` via Pumping on `SUM_k` -/

private def repPow {α : Type*} (m : ℕ) (u : List α) : List α :=
  (List.replicate m u).flatten

private lemma mem_repPow_iff {α : Type*} {m : ℕ} (hm : 1 ≤ m) {u : List α} {x : α} :
    x ∈ repPow m u ↔ x ∈ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp [repPow]
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, repPow, List.replicate_succ, List.flatten_cons,
      List.mem_append, ← repPow, ih (Nat.le_add_right 1 d), or_self]

private lemma repPow_split_left {α : Type*} {m : ℕ} (hm : 1 ≤ m) (u : List α) :
    repPow m u = u ++ repPow (m - 1) u := by
  dsimp [repPow]
  conv_lhs => rw [← Nat.sub_add_cancel hm, List.replicate_succ, List.flatten_cons]

private lemma repPow_split_right {α : Type*} {m : ℕ} (hm : 1 ≤ m) (u : List α) :
    repPow m u = repPow (m - 1) u ++ u := by
  dsimp [repPow]
  conv_lhs => rw [← Nat.sub_add_cancel hm, List.replicate_succ', List.flatten_append,
    List.flatten_singleton]

private lemma ofList_repPow {α : Type*} (m : ℕ) (u : List α) :
    FreeMonoid.ofList (repPow m u) = (FreeMonoid.ofList u) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [repPow]
    rw [List.replicate_succ, List.flatten_cons, FreeMonoid.ofList_append, ← repPow, ih, pow_succ']

private lemma isSUM_pump {α : Type} :
    ∀ {k : ℕ} {L : _root_.Language α}, IsSUM α k L →
      ∀ (u v : List α), (∀ x ∈ v, x ∈ u) →
        ∀ {m₁ m₂ : ℕ}, k + 1 ≤ m₁ → k + 1 ≤ m₂ →
          ∀ (left right : List α),
            left ++ repPow m₁ u ++ right ∈ L ↔
              left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right ∈ L
  | _, _, .base A, u, v, hvu, m₁, m₂, hm₁, hm₂, left, right => by
    change (∀ x ∈ left ++ repPow m₁ u ++ right, x ∈ A) ↔
      (∀ x ∈ left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right, x ∈ A)
    simp only [List.mem_append, mem_repPow_iff (le_trans (Nat.le_add_left 1 _) hm₁),
      mem_repPow_iff (le_trans (Nat.le_add_left 1 _) hm₂)]
    exact ⟨fun h x hx ↦ by
        rcases hx with (((h1 | h2) | h3) | h4) | h5
        · exact h x (Or.inl (Or.inl h1))
        · exact h x (Or.inl (Or.inr h2))
        · exact h x (Or.inl (Or.inr (hvu x h3)))
        · exact h x (Or.inl (Or.inr h4))
        · exact h x (Or.inr h5),
      fun h x hx ↦ by
        rcases hx with (h1 | h2) | h3
        · exact h x (Or.inl (Or.inl (Or.inl (Or.inl h1))))
        · exact h x (Or.inl (Or.inl (Or.inl (Or.inr h2))))
        · exact h x (Or.inr h3)⟩
  | _, _, .step h, u, v, hvu, _, _, hm₁, hm₂, left, right =>
    isSUM_pump h u v hvu (Nat.le_of_succ_le hm₁) (Nat.le_of_succ_le hm₂) left right
  | _, _, @IsSUM.concat_left _ i j L₁ L₂ a h₁ h₂ hno₁, u, v, hvu, m₁, m₂, hm₁, hm₂, left,
    right => by
    classical
    let W_L := left ++ repPow m₁ u ++ right
    let W_R := left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right
    have hm₁_pos : 1 ≤ m₁ := by omega
    have hm₂_pos : 1 ≤ m₂ := by omega
    have hmem_a : a ∈ W_L ↔ a ∈ W_R := by
      dsimp [W_L, W_R]
      simp only [List.mem_append, mem_repPow_iff hm₁_pos, mem_repPow_iff hm₂_pos]
      exact ⟨fun h ↦ by
          rcases h with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
          · exact Or.inr h3,
        fun h ↦ by
          rcases h with (((h1 | h2) | h3) | h4) | h5
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inr (hvu a h3))
          · exact Or.inl (Or.inr h4)
          · exact Or.inr h5⟩
    have hchar : ∀ W : List α, W ∈ markedConcat L₁ a L₂ ↔
        ∃ u₁ u₂, W = u₁ ++ [a] ++ u₂ ∧ (∀ x ∈ u₁, x ≠ a) ∧ u₁ ∈ L₁ ∧ u₂ ∈ L₂ := fun W ↦ by
      refine ⟨fun ⟨u₁, hu₁, u₂, hu₂, hEq⟩ ↦
        ⟨u₁, u₂, hEq, fun x hx hxa ↦ hno₁ u₁ hu₁ (hxa ▸ hx), hu₁, hu₂⟩,
        fun ⟨u₁, u₂, hEq, _, hu₁, hu₂⟩ ↦ ⟨u₁, hu₁, u₂, hu₂, hEq⟩⟩
    change W_L ∈ markedConcat L₁ a L₂ ↔ W_R ∈ markedConcat L₁ a L₂
    by_cases haL : a ∈ left
    · obtain ⟨l₁, c, l₂, hl_eq, hc_eq, hno_l₁⟩ := first_split_of_mem (· = a) ⟨a, haL, rfl⟩
      subst c
      have hWL_eq : W_L = l₁ ++ [a] ++ (l₂ ++ repPow m₁ u ++ right) := by
        dsimp [W_L]; rw [hl_eq]; simp [List.append_assoc]
      have hWR_eq : W_R = l₁ ++ [a] ++ (l₂ ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right) := by
        dsimp [W_R]; rw [hl_eq]; simp [List.append_assoc]
      rw [hchar W_L, hchar W_R]
      have ih₂ := isSUM_pump h₂ u v hvu (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) l₂ right
      constructor
      · rintro ⟨u₁, u₂, hEq, hno_u₁, hu₁, hu₂⟩
        have hu := first_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_u₁ hno_l₁
        exact ⟨l₁, _, hWR_eq, hno_l₁, hu.1 ▸ hu₁, ih₂.mp (hu.2.2 ▸ hu₂)⟩
      · rintro ⟨u₁, u₂, hEq, hno_u₁, hu₁, hu₂⟩
        have hu := first_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_u₁ hno_l₁
        exact ⟨l₁, _, hWL_eq, hno_l₁, hu.1 ▸ hu₁, ih₂.mpr (hu.2.2 ▸ hu₂)⟩
    · by_cases haU : a ∈ u
      · obtain ⟨u₁, c, u₂, hu_eq, hc_eq, hno_u₁⟩ := first_split_of_mem (· = a) ⟨a, haU, rfl⟩
        subst c
        have hno_lu₁ : ∀ x ∈ left ++ u₁, x ≠ a := fun x hx hxa ↦ by
          subst hxa
          rcases List.mem_append.mp hx with h1 | h2
          · exact haL h1
          · exact hno_u₁ x h2 rfl
        have hWL_eq : W_L = (left ++ u₁) ++ [a] ++ (u₂ ++ repPow (m₁ - 1) u ++ right) := by
          dsimp [W_L]
          rw [repPow_split_left hm₁_pos u]
          nth_rw 1 [hu_eq]
          simp [List.append_assoc]
        have hWR_eq : W_R = (left ++ u₁) ++ [a] ++
            (u₂ ++ repPow (m₁ - 1) u ++ v ++ repPow m₂ u ++ right) := by
          dsimp [W_R]
          rw [repPow_split_left hm₁_pos u]
          nth_rw 1 [hu_eq]
          simp [List.append_assoc]
        rw [hchar W_L, hchar W_R]
        have ih₂ := isSUM_pump h₂ u v hvu (m₁ := m₁ - 1) (m₂ := m₂) (by omega) (by omega) u₂ right
        constructor
        · rintro ⟨p₁, p₂, hEq, hno_p₁, hp₁, hp₂⟩
          have hu := first_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_p₁ hno_lu₁
          exact ⟨left ++ u₁, _, hWR_eq, hno_lu₁, hu.1 ▸ hp₁, ih₂.mp (hu.2.2 ▸ hp₂)⟩
        · rintro ⟨p₁, p₂, hEq, hno_p₁, hp₁, hp₂⟩
          have hu := first_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_p₁ hno_lu₁
          exact ⟨left ++ u₁, _, hWL_eq, hno_lu₁, hu.1 ▸ hp₁, ih₂.mpr (hu.2.2 ▸ hp₂)⟩
      · have haV : a ∉ v := fun hav ↦ haU (hvu a hav)
        by_cases haR : a ∈ right
        · obtain ⟨r₁, c, r₂, hr_eq, hc_eq, hno_r₁⟩ := first_split_of_mem (· = a) ⟨a, haR, rfl⟩
          subst c
          have hno_WL₁ : ∀ x ∈ left ++ repPow m₁ u ++ r₁, x ≠ a := fun x hx hxa ↦ by
            subst hxa
            simp only [List.mem_append, mem_repPow_iff hm₁_pos] at hx
            rcases hx with (h1 | h2) | h3
            · exact haL h1
            · exact haU h2
            · exact hno_r₁ x h3 rfl
          have hno_WR₁ : ∀ x ∈ left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ r₁, x ≠ a :=
            fun x hx hxa ↦ by
              subst hxa
              simp only [List.mem_append, mem_repPow_iff hm₁_pos, mem_repPow_iff hm₂_pos] at hx
              rcases hx with (((h1 | h2) | h3) | h4) | h5
              · exact haL h1
              · exact haU h2
              · exact haV h3
              · exact haU h4
              · exact hno_r₁ x h5 rfl
          have hWL_eq : W_L = (left ++ repPow m₁ u ++ r₁) ++ [a] ++ r₂ := by
            dsimp [W_L]; rw [hr_eq]; simp [List.append_assoc]
          have hWR_eq : W_R = (left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ r₁) ++ [a] ++ r₂ := by
            dsimp [W_R]; rw [hr_eq]; simp [List.append_assoc]
          rw [hchar W_L, hchar W_R]
          have ih₁ := isSUM_pump h₁ u v hvu (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) left r₁
          constructor
          · rintro ⟨p₁, p₂, hEq, hno_p₁, hp₁, hp₂⟩
            have hu := first_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_p₁ hno_WL₁
            exact ⟨_, r₂, hWR_eq, hno_WR₁, ih₁.mp (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
          · rintro ⟨p₁, p₂, hEq, hno_p₁, hp₁, hp₂⟩
            have hu := first_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_p₁ hno_WR₁
            exact ⟨_, r₂, hWL_eq, hno_WL₁, ih₁.mpr (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
        · have hnotWL : a ∉ W_L := by
            dsimp [W_L]
            simp [List.mem_append, mem_repPow_iff hm₁_pos, haL, haU, haR]
          have hnotWR : a ∉ W_R := mt hmem_a.mpr hnotWL
          exact iff_of_false
            (fun ⟨u₁, _, u₂, _, hEq⟩ ↦ hnotWL (by rw [hEq]; simp))
            (fun ⟨u₁, _, u₂, _, hEq⟩ ↦ hnotWR (by rw [hEq]; simp))
  | _, _, @IsSUM.concat_right _ i j L₁ L₂ a h₁ h₂ hno₂, u, v, hvu, m₁, m₂, hm₁, hm₂, left,
    right => by
    classical
    let W_L := left ++ repPow m₁ u ++ right
    let W_R := left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right
    have hm₁_pos : 1 ≤ m₁ := by omega
    have hm₂_pos : 1 ≤ m₂ := by omega
    have hchar : ∀ W : List α, W ∈ markedConcat L₁ a L₂ ↔
        ∃ u₁ u₂, W = u₁ ++ [a] ++ u₂ ∧ (∀ x ∈ u₂, x ≠ a) ∧ u₁ ∈ L₁ ∧ u₂ ∈ L₂ := fun W ↦ by
      refine ⟨fun ⟨u₁, hu₁, u₂, hu₂, hEq⟩ ↦
        ⟨u₁, u₂, hEq, fun x hx hxa ↦ hno₂ u₂ hu₂ (hxa ▸ hx), hu₁, hu₂⟩,
        fun ⟨u₁, u₂, hEq, _, hu₁, hu₂⟩ ↦ ⟨u₁, hu₁, u₂, hu₂, hEq⟩⟩
    change W_L ∈ markedConcat L₁ a L₂ ↔ W_R ∈ markedConcat L₁ a L₂
    by_cases haR : a ∈ right
    · obtain ⟨r₁, c, r₂, hr_eq, hc_eq, hno_r₂⟩ := last_split_of_mem (· = a) ⟨a, haR, rfl⟩
      subst c
      have hWL_eq : W_L = (left ++ repPow m₁ u ++ r₁) ++ [a] ++ r₂ := by
        dsimp [W_L]; rw [hr_eq]; simp [List.append_assoc]
      have hWR_eq : W_R = (left ++ repPow m₁ u ++ v ++ repPow m₂ u ++ r₁) ++ [a] ++ r₂ := by
        dsimp [W_R]; rw [hr_eq]; simp [List.append_assoc]
      rw [hchar W_L, hchar W_R]
      have ih₁ := isSUM_pump h₁ u v hvu (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) left r₁
      constructor
      · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
        have hu := last_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_p₂ hno_r₂
        exact ⟨_, r₂, hWR_eq, hno_r₂, ih₁.mp (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
      · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
        have hu := last_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_p₂ hno_r₂
        exact ⟨_, r₂, hWL_eq, hno_r₂, ih₁.mpr (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
    · by_cases haU : a ∈ u
      · obtain ⟨u₁, c, u₂, hu_eq, hc_eq, hno_u₂⟩ := last_split_of_mem (· = a) ⟨a, haU, rfl⟩
        subst c
        have hno_u₂r : ∀ x ∈ u₂ ++ right, x ≠ a := fun x hx hxa ↦ by
          subst hxa
          rcases List.mem_append.mp hx with h1 | h2
          · exact hno_u₂ x h1 rfl
          · exact haR h2
        have hWL_eq : W_L = (left ++ repPow (m₁ - 1) u ++ u₁) ++ [a] ++ (u₂ ++ right) := by
          dsimp [W_L]
          rw [repPow_split_right hm₁_pos u]
          conv_lhs => arg 1; arg 2; arg 2; rw [hu_eq]
          simp [List.append_assoc]
        have hu_split2 : repPow m₂ u = repPow (m₂ - 1) u ++ (u₁ ++ [a] ++ u₂) := by
          rw [repPow_split_right hm₂_pos u]
          exact congrArg (repPow (m₂ - 1) u ++ ·) hu_eq
        have hWR_eq : W_R =
            (left ++ repPow m₁ u ++ v ++ repPow (m₂ - 1) u ++ u₁) ++ [a] ++ (u₂ ++ right) := by
          dsimp [W_R]
          rw [hu_split2]
          simp [List.append_assoc]
        have hWR_eq' : left ++ repPow m₁ u ++ v ++ repPow (m₂ - 1) u ++ u₁ =
            left ++ repPow (m₁ - 1) u ++ (u ++ v) ++ repPow (m₂ - 1) u ++ u₁ := by
          rw [repPow_split_right hm₁_pos u]
          simp [List.append_assoc]
        have huv_sub : ∀ x ∈ u ++ v, x ∈ u := fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact h1
          · exact hvu x h2
        rw [hchar W_L, hchar W_R]
        have ih₁ := isSUM_pump h₁ u (u ++ v) huv_sub (m₁ := m₁ - 1) (m₂ := m₂ - 1)
          (by omega) (by omega) left u₁
        rw [← hWR_eq'] at ih₁
        constructor
        · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
          have hu := last_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_p₂ hno_u₂r
          exact ⟨_, u₂ ++ right, hWR_eq, hno_u₂r, ih₁.mp (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
        · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
          have hu := last_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_p₂ hno_u₂r
          exact ⟨_, u₂ ++ right, hWL_eq, hno_u₂r, ih₁.mpr (hu.1 ▸ hp₁), hu.2.2 ▸ hp₂⟩
      · have haV : a ∉ v := fun hav ↦ haU (hvu a hav)
        by_cases haL : a ∈ left
        · obtain ⟨l₁, c, l₂, hl_eq, hc_eq, hno_l₂⟩ := last_split_of_mem (· = a) ⟨a, haL, rfl⟩
          subst c
          have hno_WL₂ : ∀ x ∈ l₂ ++ repPow m₁ u ++ right, x ≠ a := fun x hx hxa ↦ by
            subst hxa
            simp only [List.mem_append, mem_repPow_iff hm₁_pos] at hx
            rcases hx with (h1 | h2) | h3
            · exact hno_l₂ x h1 rfl
            · exact haU h2
            · exact haR h3
          have hno_WR₂ : ∀ x ∈ l₂ ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right, x ≠ a :=
            fun x hx hxa ↦ by
              subst hxa
              simp only [List.mem_append, mem_repPow_iff hm₁_pos, mem_repPow_iff hm₂_pos] at hx
              rcases hx with (((h1 | h2) | h3) | h4) | h5
              · exact hno_l₂ x h1 rfl
              · exact haU h2
              · exact haV h3
              · exact haU h4
              · exact haR h5
          have hWL_eq : W_L = l₁ ++ [a] ++ (l₂ ++ repPow m₁ u ++ right) := by
            dsimp [W_L]; rw [hl_eq]; simp [List.append_assoc]
          have hWR_eq : W_R = l₁ ++ [a] ++ (l₂ ++ repPow m₁ u ++ v ++ repPow m₂ u ++ right) := by
            dsimp [W_R]; rw [hl_eq]; simp [List.append_assoc]
          rw [hchar W_L, hchar W_R]
          have ih₂ := isSUM_pump h₂ u v hvu (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) l₂ right
          constructor
          · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
            have hu := last_split_unique (· = a) (hEq.symm.trans hWL_eq) rfl rfl hno_p₂ hno_WL₂
            exact ⟨l₁, _, hWR_eq, hno_WR₂, hu.1 ▸ hp₁, ih₂.mp (hu.2.2 ▸ hp₂)⟩
          · rintro ⟨p₁, p₂, hEq, hno_p₂, hp₁, hp₂⟩
            have hu := last_split_unique (· = a) (hEq.symm.trans hWR_eq) rfl rfl hno_p₂ hno_WR₂
            exact ⟨l₁, _, hWL_eq, hno_WL₂, hu.1 ▸ hp₁, ih₂.mpr (hu.2.2 ▸ hp₂)⟩
        · have hnotWL : a ∉ W_L := by
            dsimp [W_L]
            simp [List.mem_append, mem_repPow_iff hm₁_pos, haL, haU, haR]
          have hnotWR : a ∉ W_R := by
            dsimp [W_R]
            simp [List.mem_append, mem_repPow_iff hm₁_pos, mem_repPow_iff hm₂_pos, haL, haU, haV,
              haR]
          exact iff_of_false
            (fun ⟨u₁, _, u₂, _, hEq⟩ ↦ hnotWL (by rw [hEq]; simp))
            (fun ⟨u₁, _, u₂, _, hEq⟩ ↦ hnotWR (by rw [hEq]; simp))

theorem isDA_syntacticMonoid_of_isSUM {α : Type} {k : ℕ} {L : _root_.Language α}
    (hL : IsSUM α k L) :
    @IsDA L.SyntacticMonoid _
      ((_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hL.isRegular) := by
  have _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hL.isRegular
  intro x y
  obtain ⟨wx, rfl⟩ : ∃ w : List α, L.homSyntacticMonoid (FreeMonoid.ofList w) = x := by
    obtain ⟨w, rfl⟩ := Con.mk'_surjective x
    exact ⟨w.toList, by simp [FreeMonoid.ofList_toList]⟩
  obtain ⟨wy, rfl⟩ : ∃ w : List α, L.homSyntacticMonoid (FreeMonoid.ofList w) = y := by
    obtain ⟨w, rfl⟩ := Con.mk'_surjective y
    exact ⟨w.toList, by simp [FreeMonoid.ofList_toList]⟩
  let ω := Semigroup.idempotentPower L.SyntacticMonoid
  have hω : 0 < ω := Semigroup.idempotentPower_pos L.SyntacticMonoid
  let m := (k + 1) * ω
  have hm_ge : k + 1 ≤ m := by
    calc
      k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * ω := Nat.mul_le_mul_left _ hω
  let u := wx ++ wy
  have hpump : L.homSyntacticMonoid (FreeMonoid.ofList (repPow m u)) =
      L.homSyntacticMonoid (FreeMonoid.ofList (repPow m u ++ wx ++ repPow m u)) := by
    apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
    intro left right
    have h2 : left ++ (repPow m u ++ wx ++ repPow m u) ++ right =
        left ++ repPow m u ++ wx ++ repPow m u ++ right := by simp [List.append_assoc]
    rw [h2]
    exact isSUM_pump hL u wx (fun c hc ↦ List.mem_append_left wy hc) hm_ge hm_ge left right
  have hev_u : L.homSyntacticMonoid (FreeMonoid.ofList u) =
      L.homSyntacticMonoid (FreeMonoid.ofList wx) *
        L.homSyntacticMonoid (FreeMonoid.ofList wy) := rfl
  have hev_m : L.homSyntacticMonoid (FreeMonoid.ofList (repPow m u)) =
      (L.homSyntacticMonoid (FreeMonoid.ofList wx) *
        L.homSyntacticMonoid (FreeMonoid.ofList wy)) ^ ω := by
    rw [ofList_repPow, map_pow, hev_u]
    dsimp [m]
    rw [Nat.mul_comm, pow_mul]
    exact pow_eq_self_of_isIdempotentElem
      (isIdempotentElem_pow_idempotentPower _) (Nat.succ_pos k)
  rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul, hev_m] at hpump
  exact hpump

theorem isDA_syntacticMonoid_of_isSUL {α : Type} {k : ℕ} {L : _root_.Language α}
    (hL : IsSUL α k L) :
    @IsDA L.SyntacticMonoid _
      ((_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hL.isRegular) := by
  induction hL with
  | of_sum h => exact isDA_syntacticMonoid_of_isSUM h
  | @compl K hK ih =>
    have _ : Finite K.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid K).mp hK.isRegular
    have _ : Finite Kᶜ.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid Kᶜ).mp hK.isRegular.compl
    obtain ⟨e⟩ := syntacticMonoid_compl_mulEquiv K
    have hV : MonoidVariety.da.Contains K.SyntacticMonoid :=
      (MonoidVariety.contains_da_iff _).mpr ih
    exact (MonoidVariety.contains_da_iff _).mp
      (MonoidVariety.da.contains_of_divides hV (MonoidDivides.of_mulEquiv e))
  | @add L₁ L₂ h₁ h₂ ih₁ ih₂ =>
    have _ : Finite L₁.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₁).mp h₁.isRegular
    have _ : Finite L₂.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₂).mp h₂.isRegular
    have _ : Finite (L₁ + L₂).SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid (L₁ + L₂)).mp
        (Cslib.Language.IsRegular.add h₁.isRegular h₂.isRegular)
    let P := L₁.SyntacticMonoid × L₂.SyntacticMonoid
    have hVP : MonoidVariety.da.Contains P :=
      MonoidVariety.da.contains_prod
        ((MonoidVariety.contains_da_iff _).mpr ih₁)
        ((MonoidVariety.contains_da_iff _).mpr ih₂)
    let f : FreeMonoid α →* P := L₁.homSyntacticMonoid.prod L₂.homSyntacticMonoid
    let F₁ := (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₁
    let F₂ := (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₂
    have hrec : (f ∘ FreeMonoid.ofList) ⁻¹' {p : P | p.1 ∈ F₁ ∨ p.2 ∈ F₂} = L₁ + L₂ := by
      refine Set.ext fun w ↦ Iff.trans ?_ (_root_.Language.mem_add L₁ L₂ w).symm
      change (L₁.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₁ ∨
        L₂.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₂) ↔ (w ∈ L₁ ∨ w ∈ L₂)
      have hr₁ : L₁.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₁ ↔ w ∈ L₁ := by
        refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      have hr₂ : L₂.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₂ ↔ w ∈ L₂ := by
        refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      rw [hr₁, hr₂]
    exact (MonoidVariety.contains_da_iff _).mp
      (MonoidVariety.da.contains_of_divides hVP
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes f _ hrec))
  | @inf L₁ L₂ h₁ h₂ ih₁ ih₂ =>
    have _ : Finite L₁.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₁).mp h₁.isRegular
    have _ : Finite L₂.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₂).mp h₂.isRegular
    have _ : Finite (L₁ ⊓ L₂).SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid (L₁ ⊓ L₂)).mp
        (Cslib.Language.IsRegular.inf h₁.isRegular h₂.isRegular)
    let P := L₁.SyntacticMonoid × L₂.SyntacticMonoid
    have hVP : MonoidVariety.da.Contains P :=
      MonoidVariety.da.contains_prod
        ((MonoidVariety.contains_da_iff _).mpr ih₁)
        ((MonoidVariety.contains_da_iff _).mpr ih₂)
    let f : FreeMonoid α →* P := L₁.homSyntacticMonoid.prod L₂.homSyntacticMonoid
    let F₁ := (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₁
    let F₂ := (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₂
    have hrec : (f ∘ FreeMonoid.ofList) ⁻¹' {p : P | p.1 ∈ F₁ ∧ p.2 ∈ F₂} = L₁ ⊓ L₂ := by
      ext w
      change (L₁.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₁ ∧
        L₂.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₂) ↔ (w ∈ L₁ ∧ w ∈ L₂)
      have hr₁ : L₁.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₁ ↔ w ∈ L₁ := by
        refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      have hr₂ : L₂.homSyntacticMonoid (FreeMonoid.ofList w) ∈ F₂ ↔ w ∈ L₂ := by
        refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
        have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
        simp only [List.nil_append, List.append_nil] at hmy
        exact hmy.mp hy
      rw [hr₁, hr₂]
    exact (MonoidVariety.contains_da_iff _).mp
      (MonoidVariety.da.contains_of_divides hVP
        (PaperLib.Language.syntacticMonoid_divides_of_recognizes f _ hrec))

private lemma monoidDivides_pi_syntacticMonoid (M : Type) [Monoid M] :
    MonoidDivides M
      (∀ t : M, @_root_.Language.SyntacticMonoid M
        ((FreeMonoid.lift (id : M → M) ∘ FreeMonoid.ofList) ⁻¹' {t})) := by
  classical
  let φ : FreeMonoid M →* M := FreeMonoid.lift id
  let Lt (t : M) : _root_.Language M := (φ ∘ FreeMonoid.ofList) ⁻¹' {t}
  have hφ_prod : ∀ w : List M, φ (FreeMonoid.ofList w) = w.prod := fun w ↦ by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of, id, ih, List.prod_cons]
  let emb : M →* (∀ t : M, (Lt t).SyntacticMonoid) :=
    { toFun := fun m t ↦ (Lt t).homSyntacticMonoid (FreeMonoid.ofList [m])
      map_one' := funext fun t ↦ by
        apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
        intro x y
        change φ (FreeMonoid.ofList (x ++ [1] ++ y)) = t ↔
          φ (FreeMonoid.ofList (x ++ [] ++ y)) = t
        simp [hφ_prod]
      map_mul' := fun m₁ m₂ ↦ funext fun t ↦ by
        change (Lt t).homSyntacticMonoid (FreeMonoid.ofList [m₁ * m₂]) =
          (Lt t).homSyntacticMonoid (FreeMonoid.ofList [m₁]) *
            (Lt t).homSyntacticMonoid (FreeMonoid.ofList [m₂])
        have hmul_of : FreeMonoid.ofList [m₁] * FreeMonoid.ofList [m₂] =
            FreeMonoid.ofList ([m₁] ++ [m₂]) := (FreeMonoid.ofList_append [m₁] [m₂]).symm
        rw [← map_mul, hmul_of]
        apply _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr
        intro x y
        change φ (FreeMonoid.ofList (x ++ [m₁ * m₂] ++ y)) = t ↔
          φ (FreeMonoid.ofList (x ++ ([m₁] ++ [m₂]) ++ y)) = t
        simp [hφ_prod, mul_assoc] }
  have hemb_inj : Function.Injective emb := fun m₁ m₂ hEq ↦ by
    have ht₁ := congrFun hEq m₁
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp ht₁) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    have hm₁ : [m₁] ∈ Lt m₁ := by change φ (FreeMonoid.ofList [m₁]) = m₁; simp [hφ_prod]
    have hm₂ : [m₂] ∈ Lt m₁ := hmy.mp hm₁
    change φ (FreeMonoid.ofList [m₂]) = m₁ at hm₂
    simp only [hφ_prod, List.prod_singleton] at hm₂
    exact hm₂.symm
  exact MonoidDivides.of_injective emb hemb_inj

theorem daParamVariety_le_da (k : ℕ) : daParamVariety k ≤ MonoidVariety.da := by
  rintro ⟨n, inst⟩ hmem
  let _ : Monoid (FinCarrier n) := inst
  apply (MonoidVariety.da.contains_fin_iff n inst).mp
  have hVk : (daParamVariety k).Contains (FinCarrier n) :=
    ((daParamVariety k).contains_fin_iff n inst).mpr hmem
  let φ : FreeMonoid (FinCarrier n) →* FinCarrier n := FreeMonoid.lift id
  let Lt (t : FinCarrier n) : _root_.Language (FinCarrier n) := (φ ∘ FreeMonoid.ofList) ⁻¹' {t}
  have hLt_da : ∀ t : FinCarrier n, MonoidVariety.da.Contains (Lt t).SyntacticMonoid := fun t ↦ by
    have hSUL := isSUL_of_recognizes_daParamVariety hVk φ {t}
    have _ : Finite (Lt t).SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid (Lt t)).mp hSUL.isRegular
    exact (MonoidVariety.contains_da_iff _).mpr (isDA_syntacticMonoid_of_isSUL hSUL)
  exact MonoidVariety.da.contains_of_divides
    (MonoidVariety.da.contains_pi hLt_da)
    (monoidDivides_pi_syntacticMonoid (FinCarrier n))

/-! ### 2. Unambiguous Marked Concatenation Closure of `SUL_k` and `DA ⊆ ⋃_k DA_k` -/

private def embedAvoid {α : Type} (a : α) (M : _root_.Language {x : α // x ≠ a}) :
    _root_.Language α :=
  {w : List α | ∃ u ∈ M, u.map Subtype.val = w}

private lemma embedAvoid_isSUM {α : Type} (a : α) :
    ∀ {k : ℕ} {M : _root_.Language {x : α // x ≠ a}},
      IsSUM {x : α // x ≠ a} k M →
      IsSUM α k (embedAvoid a M) ∧ ∀ w ∈ embedAvoid a M, a ∉ w
  | _, _, .base A => by
    have hEq : embedAvoid a (starSetLang A) = starSetLang (Subtype.val '' A) := by
      ext w
      change (∃ u : List {x : α // x ≠ a}, (∀ y ∈ u, y ∈ A) ∧ u.map Subtype.val = w) ↔
        ∀ x ∈ w, x ∈ Subtype.val '' A
      constructor
      · rintro ⟨u, hu, rfl⟩ x hx
        obtain ⟨y, hyu, rfl⟩ := List.mem_map.mp hx
        exact ⟨y, hu y hyu, rfl⟩
      · intro hw
        induction w with
        | nil => exact ⟨[], by simp, rfl⟩
        | cons x rest ih =>
          obtain ⟨y, hyA, rfl⟩ := hw x List.mem_cons_self
          obtain ⟨u, hu, hmap⟩ := ih (fun z hz ↦ hw z (List.mem_cons_of_mem y.1 hz))
          refine ⟨y :: u, fun z hz ↦ ?_, by simp [hmap]⟩
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hyA
          · exact hu z hmem
    rw [hEq]
    refine ⟨.base _, fun w hw haw ↦ ?_⟩
    obtain ⟨y, _, hy⟩ := hw a haw
    exact y.2 hy
  | _, _, .step h =>
    let ⟨h₁, h₂⟩ := embedAvoid_isSUM a h
    ⟨.step h₁, h₂⟩
  | _, _, @IsSUM.concat_left _ i j M₁ M₂ b h₁ h₂ hno => by
    obtain ⟨ih₁, hno_a₁⟩ := embedAvoid_isSUM a h₁
    obtain ⟨ih₂, hno_a₂⟩ := embedAvoid_isSUM a h₂
    have hEq : embedAvoid a (markedConcat M₁ b M₂) =
        markedConcat (embedAvoid a M₁) b.1 (embedAvoid a M₂) := by
      ext w
      change (∃ u, (∃ u₁ ∈ M₁, ∃ u₂ ∈ M₂, u = u₁ ++ [b] ++ u₂) ∧ u.map Subtype.val = w) ↔
        ∃ w₁ ∈ embedAvoid a M₁, ∃ w₂ ∈ embedAvoid a M₂, w = w₁ ++ [b.1] ++ w₂
      constructor
      · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨u₁.map Subtype.val, ⟨u₁, hu₁, rfl⟩, u₂.map Subtype.val, ⟨u₂, hu₂, rfl⟩,
          by simp [List.map_append]⟩
      · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨u₁ ++ [b] ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, by simp [List.map_append]⟩
    rw [hEq]
    refine ⟨.concat_left b.1 ih₁ ih₂ fun w hw hbw ↦ ?_,
      fun w hw haw ↦ ?_⟩
    · rcases hw with ⟨u₁, hu₁, rfl⟩
      obtain ⟨y, hyu₁, hyb⟩ := List.mem_map.mp hbw
      exact hno u₁ hu₁ (Subtype.ext hyb ▸ hyu₁)
    · rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at haw
      rcases haw with (ha₁ | hab) | ha₂
      · exact hno_a₁ w₁ hw₁ ha₁
      · exact b.2 hab.symm
      · exact hno_a₂ w₂ hw₂ ha₂
  | _, _, @IsSUM.concat_right _ i j M₁ M₂ b h₁ h₂ hno => by
    obtain ⟨ih₁, hno_a₁⟩ := embedAvoid_isSUM a h₁
    obtain ⟨ih₂, hno_a₂⟩ := embedAvoid_isSUM a h₂
    have hEq : embedAvoid a (markedConcat M₁ b M₂) =
        markedConcat (embedAvoid a M₁) b.1 (embedAvoid a M₂) := by
      ext w
      change (∃ u, (∃ u₁ ∈ M₁, ∃ u₂ ∈ M₂, u = u₁ ++ [b] ++ u₂) ∧ u.map Subtype.val = w) ↔
        ∃ w₁ ∈ embedAvoid a M₁, ∃ w₂ ∈ embedAvoid a M₂, w = w₁ ++ [b.1] ++ w₂
      constructor
      · rintro ⟨_, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨u₁.map Subtype.val, ⟨u₁, hu₁, rfl⟩, u₂.map Subtype.val, ⟨u₂, hu₂, rfl⟩,
          by simp [List.map_append]⟩
      · rintro ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, rfl⟩
        exact ⟨u₁ ++ [b] ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, by simp [List.map_append]⟩
    rw [hEq]
    refine ⟨.concat_right b.1 ih₁ ih₂ fun w hw hbw ↦ ?_,
      fun w hw haw ↦ ?_⟩
    · rcases hw with ⟨u₂, hu₂, rfl⟩
      obtain ⟨y, hyu₂, hyb⟩ := List.mem_map.mp hbw
      exact hno u₂ hu₂ (Subtype.ext hyb ▸ hyu₂)
    · rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at haw
      rcases haw with (ha₁ | hab) | ha₂
      · exact hno_a₁ w₁ hw₁ ha₁
      · exact b.2 hab.symm
      · exact hno_a₂ w₂ hw₂ ha₂

theorem isSUL_markedConcat_left {α : Type} [Finite α] {k₁ k₂ : ℕ} {L₁ L₂ : _root_.Language α}
    (a : α) (h₁ : IsSUL α k₁ L₁) (h₂ : IsSUL α k₂ L₂) (hno₁ : ∀ w ∈ L₁, a ∉ w) :
    IsSUL α (k₁ + k₂ + 1) (markedConcat L₁ a L₂) := by
  classical
  have hstep1 : ∀ {M₁ : _root_.Language α}, IsSUM α k₁ M₁ → (∀ w ∈ M₁, a ∉ w) →
      ∀ {K₂ : _root_.Language α}, IsSUL α k₂ K₂ →
        IsSUL α (k₁ + k₂ + 1) (markedConcat M₁ a K₂) := by
    intro M₁ hM₁ hnoM₁ K₂ hK₂
    induction hK₂ with
    | of_sum h => exact .of_sum (.concat_left a hM₁ h hnoM₁)
    | @compl K₂ _ ih =>
      have hEq : markedConcat M₁ a K₂ᶜ =
          markedConcat M₁ a ⊤ ⊓ (markedConcat M₁ a K₂)ᶜ := by
        ext w
        change (∃ u₁ ∈ M₁, ∃ u₂, u₂ ∉ K₂ ∧ w = u₁ ++ [a] ++ u₂) ↔
          (∃ u₁ ∈ M₁, ∃ u₂ ∈ (⊤ : _root_.Language α), w = u₁ ++ [a] ++ u₂) ∧
            ¬(∃ v₁ ∈ M₁, ∃ v₂ ∈ K₂, w = v₁ ++ [a] ++ v₂)
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
          refine ⟨⟨u₁, hu₁, u₂, trivial, rfl⟩, fun ⟨v₁, hv₁, v₂, hv₂, hEq⟩ ↦ hu₂ ?_⟩
          have hu := first_split_unique (· = a) hEq rfl rfl
            (fun x hx hxa ↦ hnoM₁ u₁ hu₁ (hxa ▸ hx))
            (fun x hx hxa ↦ hnoM₁ v₁ hv₁ (hxa ▸ hx))
          exact hu.2.2 ▸ hv₂
        · rintro ⟨⟨u₁, hu₁, u₂, _, rfl⟩, hnot⟩
          exact ⟨u₁, hu₁, u₂, fun hu₂ ↦ hnot ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      rw [hEq]
      exact .inf (.of_sum (.concat_left a hM₁ (isSUM_top α k₂) hnoM₁)) ih.compl
    | @add A B _ _ ihA ihB =>
      have hEq : markedConcat M₁ a (A + B) = markedConcat M₁ a A + markedConcat M₁ a B := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ M₁, ∃ u₂ ∈ A + B, w = u₁ ++ [a] ++ u₂) ↔ _
        simp only [_root_.Language.mem_add]
        exact ⟨fun ⟨u₁, hu₁, u₂, hu₂, hEq⟩ ↦
            hu₂.elim (fun hA ↦ Or.inl ⟨u₁, hu₁, u₂, hA, hEq⟩)
              (fun hB ↦ Or.inr ⟨u₁, hu₁, u₂, hB, hEq⟩),
          fun h ↦ h.elim (fun ⟨u₁, hu₁, u₂, hA, hEq⟩ ↦ ⟨u₁, hu₁, u₂, Or.inl hA, hEq⟩)
            (fun ⟨u₁, hu₁, u₂, hB, hEq⟩ ↦ ⟨u₁, hu₁, u₂, Or.inr hB, hEq⟩)⟩
      rw [hEq]
      exact .add ihA ihB
    | @inf A B _ _ ihA ihB =>
      have hEq : markedConcat M₁ a (A ⊓ B) = markedConcat M₁ a A ⊓ markedConcat M₁ a B := by
        ext w
        change (∃ u₁ ∈ M₁, ∃ u₂, (u₂ ∈ A ∧ u₂ ∈ B) ∧ w = u₁ ++ [a] ++ u₂) ↔
          (∃ u₁ ∈ M₁, ∃ u₂ ∈ A, w = u₁ ++ [a] ++ u₂) ∧
            (∃ v₁ ∈ M₁, ∃ v₂ ∈ B, w = v₁ ++ [a] ++ v₂)
        constructor
        · rintro ⟨u₁, hu₁, u₂, ⟨hA, hB⟩, rfl⟩
          exact ⟨⟨u₁, hu₁, u₂, hA, rfl⟩, ⟨u₁, hu₁, u₂, hB, rfl⟩⟩
        · rintro ⟨⟨u₁, hu₁, u₂, hA, rfl⟩, ⟨v₁, hv₁, v₂, hB, hEq⟩⟩
          have hu := first_split_unique (· = a) hEq rfl rfl
            (fun x hx hxa ↦ hnoM₁ u₁ hu₁ (hxa ▸ hx))
            (fun x hx hxa ↦ hnoM₁ v₁ hv₁ (hxa ▸ hx))
          exact ⟨u₁, hu₁, u₂, ⟨hA, hu.2.2.symm ▸ hB⟩, rfl⟩
      rw [hEq]
      exact .inf ihA ihB
  let π_a : _root_.Language.Hom {x : α // x ≠ a} α :=
    { toFun := List.map Subtype.val
      map_nil' := rfl
      map_append' := fun _ _ ↦ List.map_append }
  have hno_emb : ∀ M : _root_.Language {x : α // x ≠ a}, ∀ w ∈ embedAvoid a M, a ∉ w :=
    fun _ _ ⟨u, _, hEq⟩ haw ↦ by
      subst hEq
      obtain ⟨y, _, hy⟩ := List.mem_map.mp haw
      exact y.2 hy
  have hstep2 : ∀ {M : _root_.Language {x : α // x ≠ a}},
      IsSUL {x : α // x ≠ a} k₁ M →
      IsSUL α (k₁ + k₂ + 1) (markedConcat (embedAvoid a M) a L₂) := by
    intro M hM
    induction hM with
    | of_sum h =>
      obtain ⟨hsum, hno⟩ := embedAvoid_isSUM a h
      exact hstep1 hsum hno h₂
    | @compl M _ ih =>
      have hEq : markedConcat (embedAvoid a Mᶜ) a L₂ =
          markedConcat (starSetLang {x : α | x ≠ a}) a L₂ ⊓
            (markedConcat (embedAvoid a M) a L₂)ᶜ := by
        ext w
        change (∃ u₁ ∈ embedAvoid a Mᶜ, ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ↔
          (∃ u₁ ∈ starSetLang {x : α | x ≠ a}, ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ∧
            ¬(∃ v₁ ∈ embedAvoid a M, ∃ v₂ ∈ L₂, w = v₁ ++ [a] ++ v₂)
        constructor
        · rintro ⟨_, ⟨u, huM, rfl⟩, u₂, hu₂, rfl⟩
          have hstar : u.map Subtype.val ∈ starSetLang {x : α | x ≠ a} := fun x hx ↦ by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
          refine ⟨⟨u.map Subtype.val, hstar, u₂, hu₂, rfl⟩, fun ⟨v₁, hv₁, v₂, _, hEq⟩ ↦ ?_⟩
          rcases hv₁ with ⟨v, hvM, rfl⟩
          have hu_eq := first_split_unique (· = a) hEq rfl rfl
            (fun x hx hxa ↦ hstar x hx hxa)
            (fun x hx hxa ↦ hno_emb M _ ⟨v, hvM, rfl⟩ (hxa ▸ hx))
          have huv : u = v := List.map_injective_iff.mpr Subtype.coe_injective hu_eq.1
          exact huM (huv ▸ hvM)
        · rintro ⟨⟨u₁, hu₁_star, u₂, hu₂, rfl⟩, hnot⟩
          have hlift : ∃ u : List {x : α // x ≠ a}, u.map Subtype.val = u₁ := by
            clear hnot
            induction u₁ with
            | nil => exact ⟨[], rfl⟩
            | cons x rest ihr =>
              have hx : x ≠ a := hu₁_star x List.mem_cons_self
              obtain ⟨u', rfl⟩ := ihr (fun z hz ↦ hu₁_star z (List.mem_cons_of_mem x hz))
              exact ⟨⟨x, hx⟩ :: u', rfl⟩
          obtain ⟨u, rfl⟩ := hlift
          exact ⟨u.map Subtype.val,
            ⟨u, fun huM ↦ hnot ⟨u.map Subtype.val, ⟨u, huM, rfl⟩, u₂, hu₂, rfl⟩, rfl⟩,
            u₂, hu₂, rfl⟩
      rw [hEq]
      exact .inf (hstep1 ((IsSUM.base {x : α | x ≠ a}).mono (Nat.zero_le k₁))
        (fun w hw haw ↦ hw a haw rfl) h₂) ih.compl
    | @add A B _ _ ihA ihB =>
      have hEq : markedConcat (embedAvoid a (A + B)) a L₂ =
          markedConcat (embedAvoid a A) a L₂ + markedConcat (embedAvoid a B) a L₂ := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ embedAvoid a (A + B), ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ↔ _
        constructor
        · rintro ⟨_, ⟨u, huAB, rfl⟩, u₂, hu₂, rfl⟩
          rcases (_root_.Language.mem_add A B u).mp huAB with hA | hB
          · exact Or.inl ⟨u.map Subtype.val, ⟨u, hA, rfl⟩, u₂, hu₂, rfl⟩
          · exact Or.inr ⟨u.map Subtype.val, ⟨u, hB, rfl⟩, u₂, hu₂, rfl⟩
        · rintro (⟨_, ⟨u, hA, rfl⟩, u₂, hu₂, rfl⟩ | ⟨_, ⟨u, hB, rfl⟩, u₂, hu₂, rfl⟩)
          · exact ⟨u.map Subtype.val, ⟨u, (_root_.Language.mem_add A B u).mpr (Or.inl hA), rfl⟩,
              u₂, hu₂, rfl⟩
          · exact ⟨u.map Subtype.val, ⟨u, (_root_.Language.mem_add A B u).mpr (Or.inr hB), rfl⟩,
              u₂, hu₂, rfl⟩
      rw [hEq]
      exact .add ihA ihB
    | @inf A B _ _ ihA ihB =>
      have hEq : markedConcat (embedAvoid a (A ⊓ B)) a L₂ =
          markedConcat (embedAvoid a A) a L₂ ⊓ markedConcat (embedAvoid a B) a L₂ := by
        ext w
        change (∃ u₁ ∈ embedAvoid a (A ⊓ B), ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ↔
          (∃ u₁ ∈ embedAvoid a A, ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ∧
            (∃ v₁ ∈ embedAvoid a B, ∃ v₂ ∈ L₂, w = v₁ ++ [a] ++ v₂)
        constructor
        · rintro ⟨_, ⟨u, ⟨hA, hB⟩, rfl⟩, u₂, hu₂, rfl⟩
          exact ⟨⟨_, ⟨u, hA, rfl⟩, u₂, hu₂, rfl⟩, ⟨_, ⟨u, hB, rfl⟩, u₂, hu₂, rfl⟩⟩
        · rintro ⟨⟨_, ⟨u, hA, rfl⟩, u₂, hu₂, rfl⟩, ⟨_, ⟨v, hB, rfl⟩, v₂, _, hEq⟩⟩
          have hu_eq := first_split_unique (· = a) hEq rfl rfl
            (fun x hx hxa ↦ hno_emb A _ ⟨u, hA, rfl⟩ (hxa ▸ hx))
            (fun x hx hxa ↦ hno_emb B _ ⟨v, hB, rfl⟩ (hxa ▸ hx))
          have huv : u = v := List.map_injective_iff.mpr Subtype.coe_injective hu_eq.1
          exact ⟨_, ⟨u, ⟨hA, huv.symm ▸ hB⟩, rfl⟩, u₂, hu₂, rfl⟩
      rw [hEq]
      exact .inf ihA ihB
  have hL₁_eq : embedAvoid a (L₁.preimage π_a) = L₁ := by
    ext w
    change (∃ u : List {x : α // x ≠ a}, u.map Subtype.val ∈ L₁ ∧ u.map Subtype.val = w) ↔ w ∈ L₁
    refine ⟨fun ⟨_, hu, hEq⟩ ↦ hEq ▸ hu, fun hw ↦ ?_⟩
    have hlift : ∀ z : List α, (∀ x ∈ z, x ≠ a) →
        ∃ u : List {x : α // x ≠ a}, u.map Subtype.val = z := by
      intro z; induction z with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons x rest ihr =>
        intro hz
        obtain ⟨u', rfl⟩ := ihr (fun y hy ↦ hz y (List.mem_cons_of_mem x hy))
        exact ⟨⟨x, hz x List.mem_cons_self⟩ :: u', rfl⟩
    obtain ⟨u, rfl⟩ := hlift w (fun x hx hxa ↦ hno₁ w hw (hxa ▸ hx))
    exact ⟨u, hw, rfl⟩
  rw [← hL₁_eq]
  exact hstep2 (isSUL_preimage π_a h₁)

private def langRev {α : Type} (L : _root_.Language α) : _root_.Language α :=
  {w : List α | w.reverse ∈ L}

private lemma langRev_markedConcat {α : Type} (L₁ : _root_.Language α) (a : α)
    (L₂ : _root_.Language α) :
    langRev (markedConcat L₁ a L₂) = markedConcat (langRev L₂) a (langRev L₁) := by
  ext w
  change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, w.reverse = u₁ ++ [a] ++ u₂) ↔
    ∃ v₁ ∈ langRev L₂, ∃ v₂ ∈ langRev L₁, w = v₁ ++ [a] ++ v₂
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
    refine ⟨u₂.reverse, ?_, u₁.reverse, ?_, ?_⟩
    · change u₂.reverse.reverse ∈ L₂; simpa using hu₂
    · change u₁.reverse.reverse ∈ L₁; simpa using hu₁
    · have := congrArg List.reverse hEq
      simpa [List.append_assoc] using this
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨v₂.reverse, hv₂, v₁.reverse, hv₁, by simp [List.append_assoc]⟩

private lemma langRev_isSUM {α : Type} :
    ∀ {k : ℕ} {L : _root_.Language α}, IsSUM α k L → IsSUM α k (langRev L)
  | _, _, .base A => by
    have hEq : langRev (starSetLang A) = starSetLang A := by
      ext w; change (∀ x ∈ w.reverse, x ∈ A) ↔ ∀ x ∈ w, x ∈ A; simp
    rw [hEq]; exact .base A
  | _, _, .step h => .step (langRev_isSUM h)
  | _, _, @IsSUM.concat_left _ i j L₁ L₂ a h₁ h₂ hno => by
    rw [langRev_markedConcat, show i + j + 1 = j + i + 1 by omega]
    exact .concat_right a (langRev_isSUM h₂) (langRev_isSUM h₁)
      fun w hw haw ↦ hno w.reverse hw (List.mem_reverse.mpr haw)
  | _, _, @IsSUM.concat_right _ i j L₁ L₂ a h₁ h₂ hno => by
    rw [langRev_markedConcat, show i + j + 1 = j + i + 1 by omega]
    exact .concat_left a (langRev_isSUM h₂) (langRev_isSUM h₁)
      fun w hw haw ↦ hno w.reverse hw (List.mem_reverse.mpr haw)

private lemma langRev_isSUL {α : Type} {k : ℕ} :
    ∀ {L : _root_.Language α}, IsSUL α k L → IsSUL α k (langRev L)
  | _, .of_sum h => .of_sum (langRev_isSUM h)
  | _, .compl h => .compl (langRev_isSUL h)
  | _, @IsSUL.add _ _ L₁ L₂ h₁ h₂ => by
    have hEq : langRev (L₁ + L₂) = langRev L₁ + langRev L₂ :=
      Set.ext fun w ↦ (_root_.Language.mem_add L₁ L₂ w.reverse).trans
        (_root_.Language.mem_add (langRev L₁) (langRev L₂) w).symm
    rw [hEq]; exact .add (langRev_isSUL h₁) (langRev_isSUL h₂)
  | _, .inf h₁ h₂ => .inf (langRev_isSUL h₁) (langRev_isSUL h₂)

theorem isSUL_markedConcat_right {α : Type} [Finite α] {k₁ k₂ : ℕ} {L₁ L₂ : _root_.Language α}
    (a : α) (h₁ : IsSUL α k₁ L₁) (h₂ : IsSUL α k₂ L₂) (hno₂ : ∀ w ∈ L₂, a ∉ w) :
    IsSUL α (k₁ + k₂ + 1) (markedConcat L₁ a L₂) := by
  have hrev : langRev (markedConcat (langRev L₂) a (langRev L₁)) = markedConcat L₁ a L₂ := by
    rw [langRev_markedConcat]
    have hinv : ∀ K : _root_.Language α, langRev (langRev K) = K := fun K ↦ by
      ext w; change w.reverse.reverse ∈ K ↔ w ∈ K; simp
    rw [hinv, hinv]
  rw [← hrev, show k₁ + k₂ + 1 = k₂ + k₁ + 1 by omega]
  exact langRev_isSUL (isSUL_markedConcat_left a (langRev_isSUL h₂) (langRev_isSUL h₁)
    fun w hw haw ↦ hno₂ w.reverse hw (List.mem_reverse.mpr haw))

private noncomputable def rCard {M : Type*} [Monoid M] [Finite M] (u : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeR u) := Classical.decPred _
  (Finset.univ.filter (LeR u)).card

private noncomputable def lCard {M : Type*} [Monoid M] [Finite M] (v : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeL v) := Classical.decPred _
  (Finset.univ.filter (LeL v)).card

private noncomputable def jCard {M : Type*} [Monoid M] [Finite M] (x : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeJ x) := Classical.decPred _
  (Finset.univ.filter (LeJ x)).card

private lemma rCard_pos {M : Type*} [Monoid M] [Finite M] (u : M) : 1 ≤ rCard u := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, leR_refl u⟩⟩

private lemma lCard_pos {M : Type*} [Monoid M] [Finite M] (v : M) : 1 ≤ lCard v := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, leL_refl v⟩⟩

private lemma rCard_lt_of_ltR {M : Type*} [Monoid M] [Finite M] {u₂ u₁ : M}
    (h : LtR u₂ u₁) : rCard u₁ < rCard u₂ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [rCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leR_trans h.1 hz.2⟩
  · have hmem : u₂ ∈ Finset.univ.filter (LeR u₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, leR_refl u₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma lCard_lt_of_ltL {M : Type*} [Monoid M] [Finite M] {v₂ v₁ : M}
    (h : LtL v₂ v₁) : lCard v₁ < lCard v₂ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [lCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leL_trans h.1 hz.2⟩
  · have hmem : v₂ ∈ Finset.univ.filter (LeL v₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, leL_refl v₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma jCard_lt_of_ltJ {M : Type*} [Monoid M] [Finite M] {a b : M}
    (h : LtJ a b) : jCard b < jCard a := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [jCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leJ_trans h.1 hz.2⟩
  · have hmem : a ∈ Finset.univ.filter (LeJ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, leJ_refl a⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma exists_isSUL_recognizes_of_isDA {α : Type} [Finite α] {M : Type*} [Monoid M]
    [Finite M] (hDA : IsDA M) (φ : FreeMonoid α →* M) :
    ∀ t : M, ∃ k : ℕ, IsSUL α k ((φ ∘ FreeMonoid.ofList) ⁻¹' {t} : _root_.Language α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  let cM := Fintype.card M
  have hcM_pos : 1 ≤ cM := Fintype.card_pos
  let daWordLang (S : Finset α) (u v t : M) : _root_.Language α :=
    {w : List α | (∀ x ∈ w, x ∈ S) ∧ u * φ (FreeMonoid.ofList w) * v = t}
  let Reach (S : Finset α) : Finset M :=
    Finset.univ.filter fun m ↦ ∃ w : List α, (∀ x ∈ w, x ∈ S) ∧ φ (FreeMonoid.ofList w) = m
  have hReach_one : ∀ S : Finset α, (1 : M) ∈ Reach S := fun S ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ 1, [],
      fun _ hx ↦ False.elim (List.not_mem_nil hx), map_one φ⟩
  let innerPot (S : Finset α) (u v : M) : ℕ :=
    2 * cM * ((Reach S).sup fun m ↦ cM - jCard (u * m * v)) + (rCard u - 1) + (lCard v - 1)
  have hmain : ∀ (sc : ℕ) (S : Finset α), S.card = sc →
      ∀ (P : ℕ) (u v : M), innerPot S u v = P →
        ∀ t : M, ∃ k : ℕ, IsSUL α k (daWordLang S u v t) := by
    intro sc
    induction sc using Nat.strongRecOn with
    | ind sc ih_sc =>
      intro S hSc P
      induction P using Nat.strongRecOn with
      | ind P ih_P =>
        intro u v hP t
        have hnoR_reach : (∀ b ∈ S, ¬ LtR u (u * φ (FreeMonoid.of b))) →
            ∀ w : List α, (∀ x ∈ w, x ∈ S) → EqR u (u * φ (FreeMonoid.ofList w)) := by
          intro hno w
          induction w using List.reverseRecOn with
          | nil => intro _; simp [eqR_refl]
          | append_singleton w a ihw =>
            intro hw
            have hprev := ihw (fun x hx ↦ hw x (List.mem_append_left [a] hx))
            have haS : a ∈ S := hw a (by simp)
            have heq_a : EqR (u * φ (FreeMonoid.of a)) u := by
              refine ⟨?_, leR_mul_right u _⟩
              by_contra h2
              exact hno a haS ⟨leR_mul_right u _, fun hs ↦ h2 hs.2⟩
            have h1 : FreeMonoid.ofList (w ++ [a]) = FreeMonoid.ofList w * FreeMonoid.of a := by
              rw [FreeMonoid.ofList_append]; rfl
            rw [h1, map_mul, ← mul_assoc]
            exact eqR_symm (greens_relations_da_R hDA hprev heq_a)
        have hnoL_reach : (∀ b ∈ S, ¬ LtL v (φ (FreeMonoid.of b) * v)) →
            ∀ w : List α, (∀ x ∈ w, x ∈ S) → EqL v (φ (FreeMonoid.ofList w) * v) := by
          intro hno w
          induction w with
          | nil => intro _; simp [eqL_refl]
          | cons a w ihw =>
            intro hw
            have hnext := ihw (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
            have haS : a ∈ S := hw a List.mem_cons_self
            have heq_a : EqL (φ (FreeMonoid.of a) * v) v := by
              refine ⟨?_, leL_mul_left _ v⟩
              by_contra h2
              exact hno a haS ⟨leL_mul_left _ v, fun hs ↦ h2 hs.2⟩
            have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
            rw [h1, map_mul, mul_assoc]
            exact eqL_symm (greens_relations_da_L hDA hnext heq_a)
        -- Case 1: some `a ∈ S` is `R`-bad for `u`
        by_cases hCase1 : ∃ a ∈ S, LtR u (u * φ (FreeMonoid.of a))
        · let GoodR := S.filter fun b ↦ ¬ LtR u (u * φ (FreeMonoid.of b))
          let BadR := S.filter fun b ↦ LtR u (u * φ (FreeMonoid.of b))
          have hGood_lt : GoodR.card < sc := by
            rw [← hSc]
            obtain ⟨a₀, ha₀S, ha₀lt⟩ := hCase1
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ S, fun hEq ↦ ?_⟩
            have hmem : a₀ ∈ GoodR := hEq ▸ ha₀S
            exact (Finset.mem_filter.mp hmem).2 ha₀lt
          obtain ⟨k₀, hk₀⟩ := ih_sc GoodR.card hGood_lt GoodR rfl _ u v rfl t
          let Idx := {a : α // a ∈ BadR} × {m : M // m ∈ Reach GoodR}
          have hpair : ∀ p : Idx, ∃ kp : ℕ, IsSUL α kp
              (markedConcat (daWordLang GoodR 1 1 p.2.1) p.1.1
                (daWordLang S (u * p.2.1 * φ (FreeMonoid.of p.1.1)) v t)) := fun ⟨a, m₁⟩ ↦ by
            obtain ⟨k₁, hk₁⟩ := ih_sc GoodR.card hGood_lt GoodR rfl _ 1 1 rfl m₁.1
            obtain ⟨w₁, hw₁G, hw₁_eq⟩ := (Finset.mem_filter.mp m₁.2).2
            have hu_m₁ : EqR u (u * φ (FreeMonoid.ofList w₁)) := by
              have h1 : ∀ w₀ : List α, (∀ x ∈ w₀, x ∈ GoodR) →
                  EqR u (u * φ (FreeMonoid.ofList w₀)) := by
                intro w₀; induction w₀ using List.reverseRecOn with
                | nil => intro _; simp [eqR_refl]
                | append_singleton w₀ c ihw =>
                  intro hw₀
                  have hprev := ihw (fun x hx ↦ hw₀ x (List.mem_append_left [c] hx))
                  have hcG := Finset.mem_filter.mp (hw₀ c (by simp))
                  have heq_c : EqR (u * φ (FreeMonoid.of c)) u := by
                    refine ⟨?_, leR_mul_right u _⟩
                    by_contra h2; exact hcG.2 ⟨leR_mul_right u _, fun hs ↦ h2 hs.2⟩
                  have hf : FreeMonoid.ofList (w₀ ++ [c]) =
                      FreeMonoid.ofList w₀ * FreeMonoid.of c := by
                    rw [FreeMonoid.ofList_append]; rfl
                  rw [hf, map_mul, ← mul_assoc]
                  exact eqR_symm (greens_relations_da_R hDA hprev heq_c)
              exact h1 w₁ hw₁G
            have ha_bad : LtR u (u * φ (FreeMonoid.of a.1)) := (Finset.mem_filter.mp a.2).2
            have haS : a.1 ∈ S := (Finset.mem_filter.mp a.2).1
            let u' := u * φ (FreeMonoid.ofList w₁) * φ (FreeMonoid.of a.1)
            have hltR_u' : LtR u u' := by
              refine ⟨leR_trans hu_m₁.1 (leR_mul_right _ _), fun hEq ↦ ha_bad.2 ?_⟩
              have h1 : EqR u' (u * φ (FreeMonoid.ofList w₁)) := eqR_trans (eqR_symm hEq) hu_m₁
              exact eqR_symm (eqR_trans (greens_relations_da_R hDA (eqR_symm hu_m₁) h1)
                (eqR_symm hu_m₁))
            have hpot_lt : innerPot S u' v < P := by
              rw [← hP]
              have hsup_le : ((Reach S).sup fun m ↦ cM - jCard (u' * m * v)) ≤
                  ((Reach S).sup fun m ↦ cM - jCard (u * m * v)) := by
                apply Finset.sup_le
                intro m hm
                obtain ⟨w₂, hw₂S, rfl⟩ := (Finset.mem_filter.mp hm).2
                have hw_comb : ∀ x ∈ w₁ ++ [a.1] ++ w₂, x ∈ S := fun x hx ↦ by
                  simp only [List.mem_append, List.mem_singleton] at hx
                  rcases hx with (h1 | rfl) | h2
                  · exact (Finset.mem_filter.mp (hw₁G x h1)).1
                  · exact haS
                  · exact hw₂S x h2
                have hm_comb : φ (FreeMonoid.ofList (w₁ ++ [a.1] ++ w₂)) ∈ Reach S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hw_comb, rfl⟩
                have hev_comb : u' * φ (FreeMonoid.ofList w₂) * v =
                    u * φ (FreeMonoid.ofList (w₁ ++ [a.1] ++ w₂)) * v := by
                  dsimp [u']
                  simp [mul_assoc]
                rw [hev_comb]
                exact Finset.le_sup (f := fun m₀ ↦ cM - jCard (u * m₀ * v)) hm_comb
              have hr_lt : rCard u' < rCard u := rCard_lt_of_ltR hltR_u'
              have hr_pos : 1 ≤ rCard u' := rCard_pos u'
              have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_le
              dsimp [innerPot]
              omega
            obtain ⟨k₂, hk₂⟩ := ih_P (innerPot S u' v) hpot_lt u' v rfl t
            have hu'_eq : u * m₁.1 * φ (FreeMonoid.of a.1) = u' := by
              dsimp [u']; rw [hw₁_eq]
            rw [hu'_eq]
            refine ⟨k₁ + k₂ + 1, isSUL_markedConcat_left a.1 hk₁ hk₂ fun z hz haz ↦ ?_⟩
            have haG : a.1 ∈ GoodR := hz.1 a.1 haz
            exact (Finset.mem_filter.mp haG).2 ha_bad
          let kp_of : Idx → ℕ := fun p ↦ Classical.choose (hpair p)
          let K := max k₀ (Finset.univ.sup kp_of)
          refine ⟨K, ?_⟩
          let piece (p : Idx) : _root_.Language α :=
            markedConcat (daWordLang GoodR 1 1 p.2.1) p.1.1
              (daWordLang S (u * p.2.1 * φ (FreeMonoid.of p.1.1)) v t)
          have hEq : daWordLang S u v t =
              daWordLang GoodR u v t + (⨆ p : Idx, piece p : _root_.Language α) := by
            ext w
            rw [_root_.Language.mem_add]
            have hi : w ∈ (⨆ p : Idx, piece p : _root_.Language α) ↔ ∃ p : Idx, w ∈ piece p :=
              Set.mem_iUnion
            rw [hi]
            constructor
            · rintro ⟨hwS, hev⟩
              by_cases hbad : ∃ x ∈ w, x ∈ BadR
              · obtain ⟨w₁, a₀, w₂, rfl, ha₀B, hno_w₁⟩ := first_split_of_mem (· ∈ BadR) hbad
                have hw₁G : ∀ x ∈ w₁, x ∈ GoodR := fun x hx ↦
                  Finset.mem_filter.mpr
                    ⟨hwS x (by simp [hx]), fun hlt ↦ hno_w₁ x hx (Finset.mem_filter.mpr
                      ⟨hwS x (by simp [hx]), hlt⟩)⟩
                have hw₂S : ∀ x ∈ w₂, x ∈ S := fun x hx ↦ hwS x (by simp [hx])
                let m₁ : {m : M // m ∈ Reach GoodR} :=
                  ⟨φ (FreeMonoid.ofList w₁),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, hw₁G, rfl⟩⟩
                refine Or.inr ⟨(⟨a₀, ha₀B⟩, m₁), w₁, ⟨hw₁G, by simp [m₁]⟩, w₂, ⟨hw₂S, ?_⟩, rfl⟩
                simpa [m₁, FreeMonoid.ofList_append, mul_assoc] using hev
              · refine Or.inl ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨hwS x hx, fun hlt ↦
                  hbad ⟨x, hx, Finset.mem_filter.mpr ⟨hwS x hx, hlt⟩⟩⟩, hev⟩
            · rintro (⟨hwG, hev⟩ | ⟨⟨a, m₁⟩, w₁, ⟨hw₁G, hm₁_eq⟩, w₂, ⟨hw₂S, hev₂⟩, rfl⟩)
              · exact ⟨fun x hx ↦ (Finset.mem_filter.mp (hwG x hx)).1, hev⟩
              · simp only [one_mul, mul_one] at hm₁_eq
                refine ⟨fun x hx ↦ ?_, ?_⟩
                · simp only [List.mem_append, List.mem_singleton] at hx
                  rcases hx with (h1 | rfl) | h2
                  · exact (Finset.mem_filter.mp (hw₁G x h1)).1
                  · exact (Finset.mem_filter.mp a.2).1
                  · exact hw₂S x h2
                · simpa [FreeMonoid.ofList_append, hm₁_eq, mul_assoc] using hev₂
          rw [hEq]
          exact .add (hk₀.mono (Nat.le_max_left _ _))
            (isSUL_iSup fun p ↦ (Classical.choose_spec (hpair p)).mono
              (le_trans (Finset.le_sup (f := kp_of) (Finset.mem_univ p)) (Nat.le_max_right _ _)))
        · have hnoR : ∀ b ∈ S, ¬ LtR u (u * φ (FreeMonoid.of b)) :=
            fun b hb hlt ↦ hCase1 ⟨b, hb, hlt⟩
          -- Case 2: `LtR u (u * v)`
          by_cases hCase2 : LtR u (u * v)
          · have hpot_lt : innerPot S u 1 < P := by
              rw [← hP]
              obtain ⟨m_max, hm_max_mem, hm_max_eq⟩ :=
                Finset.exists_mem_eq_sup (Reach S) ⟨1, hReach_one S⟩
                  (fun m ↦ cM - jCard (u * m * 1))
              obtain ⟨w_max, hw_maxS, rfl⟩ := (Finset.mem_filter.mp hm_max_mem).2
              have hu_w := hnoR_reach hnoR w_max hw_maxS
              have hltR_w : LtR (u * φ (FreeMonoid.ofList w_max))
                  (u * φ (FreeMonoid.ofList w_max) * v) := by
                refine ⟨leR_mul_right _ _, fun hEq ↦ hCase2.2 ?_⟩
                have h1 := greens_relations_da_R hDA (eqR_symm hu_w) (eqR_symm hEq)
                exact eqR_symm (eqR_trans h1 (eqR_symm hu_w))
              have hltJ_w : LtJ (u * φ (FreeMonoid.ofList w_max) * 1)
                  (u * φ (FreeMonoid.ofList w_max) * v) := by
                rw [mul_one]
                refine ⟨leJ_of_leR hltR_w.1, fun hJ ↦ hltR_w.2 (eqR_of_leR_of_eqJ hltR_w.1 hJ)⟩
              have hj_lt := jCard_lt_of_ltJ hltJ_w
              have hj_le : jCard (u * φ (FreeMonoid.ofList w_max) * 1) ≤ cM :=
                Finset.card_filter_le _ _
              have hdef_lt : cM - jCard (u * φ (FreeMonoid.ofList w_max) * 1) <
                  cM - jCard (u * φ (FreeMonoid.ofList w_max) * v) := by omega
              have hsup_lt : ((Reach S).sup fun m ↦ cM - jCard (u * m * 1)) + 1 ≤
                  ((Reach S).sup fun m ↦ cM - jCard (u * m * v)) := by
                rw [hm_max_eq]
                exact Nat.succ_le_of_lt (lt_of_lt_of_le hdef_lt
                  (Finset.le_sup (f := fun m ↦ cM - jCard (u * m * v)) hm_max_mem))
              have hl1_le : lCard (1 : M) ≤ cM := Finset.card_filter_le _ _
              have hmul := Nat.mul_le_mul_left (2 * cM) hsup_lt
              rw [Nat.mul_add, Nat.mul_one] at hmul
              dsimp [innerPot]
              omega
            let Idx := {m : M // m * v = t}
            have hm_sul : ∀ m : Idx, ∃ km : ℕ, IsSUL α km (daWordLang S u 1 m.1) :=
              fun m ↦ ih_P (innerPot S u 1) hpot_lt u 1 rfl m.1
            let km_of : Idx → ℕ := fun m ↦ Classical.choose (hm_sul m)
            let K := Finset.univ.sup km_of
            refine ⟨K, ?_⟩
            have hEq : daWordLang S u v t = ⨆ m : Idx, daWordLang S u 1 m.1 := by
              refine Set.ext fun w ↦ ?_
              have hi : (w ∈ (⨆ m : Idx, daWordLang S u 1 m.1 : _root_.Language α)) ↔
                  ∃ m : Idx, w ∈ daWordLang S u 1 m.1 := Set.mem_iUnion
              refine Iff.trans ?_ hi.symm
              constructor
              · rintro ⟨hwS, hev⟩
                exact ⟨⟨u * φ (FreeMonoid.ofList w), hev⟩, hwS, by simp⟩
              · rintro ⟨⟨m, hm⟩, hwS, hev1⟩
                rw [mul_one] at hev1
                exact ⟨hwS, by rw [hev1, hm]⟩
            rw [hEq]
            exact isSUL_iSup fun m ↦ (Classical.choose_spec (hm_sul m)).mono
              (Finset.le_sup (f := km_of) (Finset.mem_univ m))
          · -- Case 3: some `a ∈ S` is `L`-bad for `v`
            by_cases hCase3 : ∃ a ∈ S, LtL v (φ (FreeMonoid.of a) * v)
            · let GoodL := S.filter fun b ↦ ¬ LtL v (φ (FreeMonoid.of b) * v)
              let BadL := S.filter fun b ↦ LtL v (φ (FreeMonoid.of b) * v)
              have hGood_lt : GoodL.card < sc := by
                rw [← hSc]
                obtain ⟨a₀, ha₀S, ha₀lt⟩ := hCase3
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.filter_subset _ S, fun hEq ↦ ?_⟩
                have hmem : a₀ ∈ GoodL := hEq ▸ ha₀S
                exact (Finset.mem_filter.mp hmem).2 ha₀lt
              obtain ⟨k₀, hk₀⟩ := ih_sc GoodL.card hGood_lt GoodL rfl _ u v rfl t
              let Idx := {a : α // a ∈ BadL} × {m : M // m ∈ Reach GoodL}
              have hpair : ∀ p : Idx, ∃ kp : ℕ, IsSUL α kp
                  (markedConcat
                    (daWordLang S u (φ (FreeMonoid.of p.1.1) * p.2.1 * v) t) p.1.1
                    (daWordLang GoodL 1 1 p.2.1)) := fun ⟨a, m₂⟩ ↦ by
                obtain ⟨k₂, hk₂⟩ := ih_sc GoodL.card hGood_lt GoodL rfl _ 1 1 rfl m₂.1
                obtain ⟨w₂, hw₂G, hw₂_eq⟩ := (Finset.mem_filter.mp m₂.2).2
                have hv_m₂ : EqL v (φ (FreeMonoid.ofList w₂) * v) := by
                  have h1 : ∀ w₀ : List α, (∀ x ∈ w₀, x ∈ GoodL) →
                      EqL v (φ (FreeMonoid.ofList w₀) * v) := by
                    intro w₀; induction w₀ with
                    | nil => intro _; simp [eqL_refl]
                    | cons c w₀ ihw =>
                      intro hw₀
                      have hnext := ihw (fun x hx ↦ hw₀ x (List.mem_cons_of_mem c hx))
                      have hcG := Finset.mem_filter.mp (hw₀ c List.mem_cons_self)
                      have heq_c : EqL (φ (FreeMonoid.of c) * v) v := by
                        refine ⟨?_, leL_mul_left _ v⟩
                        by_contra h2; exact hcG.2 ⟨leL_mul_left _ v, fun hs ↦ h2 hs.2⟩
                      have hf : FreeMonoid.ofList (c :: w₀) =
                          FreeMonoid.of c * FreeMonoid.ofList w₀ := rfl
                      rw [hf, map_mul, mul_assoc]
                      exact eqL_symm (greens_relations_da_L hDA hnext heq_c)
                  exact h1 w₂ hw₂G
                have ha_bad : LtL v (φ (FreeMonoid.of a.1) * v) := (Finset.mem_filter.mp a.2).2
                have haS : a.1 ∈ S := (Finset.mem_filter.mp a.2).1
                let v' := φ (FreeMonoid.of a.1) * φ (FreeMonoid.ofList w₂) * v
                have hltL_v' : LtL v v' := by
                  have hv'_assoc : v' = φ (FreeMonoid.of a.1) * (φ (FreeMonoid.ofList w₂) * v) :=
                    mul_assoc _ _ _
                  refine ⟨hv'_assoc ▸ leL_trans hv_m₂.1 (leL_mul_left _ _), fun hEq ↦ ha_bad.2 ?_⟩
                  have h1 : EqL (φ (FreeMonoid.of a.1) * (φ (FreeMonoid.ofList w₂) * v))
                      (φ (FreeMonoid.ofList w₂) * v) :=
                    hv'_assoc ▸ eqL_trans (eqL_symm hEq) hv_m₂
                  exact eqL_symm (eqL_trans (greens_relations_da_L hDA (eqL_symm hv_m₂) h1)
                    (eqL_symm hv_m₂))
                have hpot_lt : innerPot S u v' < P := by
                  rw [← hP]
                  have hsup_le : ((Reach S).sup fun m ↦ cM - jCard (u * m * v')) ≤
                      ((Reach S).sup fun m ↦ cM - jCard (u * m * v)) := by
                    apply Finset.sup_le
                    intro m hm
                    obtain ⟨w₁, hw₁S, rfl⟩ := (Finset.mem_filter.mp hm).2
                    have hw_comb : ∀ x ∈ w₁ ++ [a.1] ++ w₂, x ∈ S := fun x hx ↦ by
                      simp only [List.mem_append, List.mem_singleton] at hx
                      rcases hx with (h1 | rfl) | h2
                      · exact hw₁S x h1
                      · exact haS
                      · exact (Finset.mem_filter.mp (hw₂G x h2)).1
                    have hm_comb : φ (FreeMonoid.ofList (w₁ ++ [a.1] ++ w₂)) ∈ Reach S :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hw_comb, rfl⟩
                    have hev_comb : u * φ (FreeMonoid.ofList w₁) * v' =
                        u * φ (FreeMonoid.ofList (w₁ ++ [a.1] ++ w₂)) * v := by
                      dsimp [v']
                      simp [mul_assoc]
                    rw [hev_comb]
                    exact Finset.le_sup (f := fun m₀ ↦ cM - jCard (u * m₀ * v)) hm_comb
                  have hl_lt : lCard v' < lCard v := lCard_lt_of_ltL hltL_v'
                  have hl_pos : 1 ≤ lCard v' := lCard_pos v'
                  have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_le
                  dsimp [innerPot]
                  omega
                obtain ⟨k₁, hk₁⟩ := ih_P (innerPot S u v') hpot_lt u v' rfl t
                have hv'_eq : φ (FreeMonoid.of a.1) * m₂.1 * v = v' := by
                  dsimp [v']; rw [hw₂_eq]
                rw [hv'_eq]
                refine ⟨k₁ + k₂ + 1, isSUL_markedConcat_right a.1 hk₁ hk₂ fun z hz haz ↦ ?_⟩
                have haG : a.1 ∈ GoodL := hz.1 a.1 haz
                exact (Finset.mem_filter.mp haG).2 ha_bad
              let kp_of : Idx → ℕ := fun p ↦ Classical.choose (hpair p)
              let K := max k₀ (Finset.univ.sup kp_of)
              refine ⟨K, ?_⟩
              let piece (p : Idx) : _root_.Language α :=
                markedConcat (daWordLang S u (φ (FreeMonoid.of p.1.1) * p.2.1 * v) t) p.1.1
                  (daWordLang GoodL 1 1 p.2.1)
              have hEq : daWordLang S u v t =
                  daWordLang GoodL u v t + (⨆ p : Idx, piece p : _root_.Language α) := by
                ext w
                rw [_root_.Language.mem_add]
                have hi : w ∈ (⨆ p : Idx, piece p : _root_.Language α) ↔
                    ∃ p : Idx, w ∈ piece p := Set.mem_iUnion
                rw [hi]
                constructor
                · rintro ⟨hwS, hev⟩
                  by_cases hbad : ∃ x ∈ w, x ∈ BadL
                  · obtain ⟨w₁, a₀, w₂, rfl, ha₀B, hno_w₂⟩ := last_split_of_mem (· ∈ BadL) hbad
                    have hw₂G : ∀ x ∈ w₂, x ∈ GoodL := fun x hx ↦
                      Finset.mem_filter.mpr
                        ⟨hwS x (by simp [hx]), fun hlt ↦ hno_w₂ x hx (Finset.mem_filter.mpr
                          ⟨hwS x (by simp [hx]), hlt⟩)⟩
                    have hw₁S : ∀ x ∈ w₁, x ∈ S := fun x hx ↦ hwS x (by simp [hx])
                    let m₂ : {m : M // m ∈ Reach GoodL} :=
                      ⟨φ (FreeMonoid.ofList w₂),
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₂, hw₂G, rfl⟩⟩
                    refine Or.inr ⟨(⟨a₀, ha₀B⟩, m₂), w₁, ⟨hw₁S, ?_⟩, w₂,
                      ⟨hw₂G, by simp [m₂]⟩, rfl⟩
                    simpa [m₂, FreeMonoid.ofList_append, mul_assoc] using hev
                  · refine Or.inl ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨hwS x hx, fun hlt ↦
                      hbad ⟨x, hx, Finset.mem_filter.mpr ⟨hwS x hx, hlt⟩⟩⟩, hev⟩
                · rintro (⟨hwG, hev⟩ | ⟨⟨a, m₂⟩, w₁, ⟨hw₁S, hev₁⟩, w₂, ⟨hw₂G, hm₂_eq⟩, rfl⟩)
                  · exact ⟨fun x hx ↦ (Finset.mem_filter.mp (hwG x hx)).1, hev⟩
                  · simp only [one_mul, mul_one] at hm₂_eq
                    refine ⟨fun x hx ↦ ?_, ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at hx
                      rcases hx with (h1 | rfl) | h2
                      · exact hw₁S x h1
                      · exact (Finset.mem_filter.mp a.2).1
                      · exact (Finset.mem_filter.mp (hw₂G x h2)).1
                    · simpa [FreeMonoid.ofList_append, hm₂_eq, mul_assoc] using hev₁
              rw [hEq]
              exact .add (hk₀.mono (Nat.le_max_left _ _))
                (isSUL_iSup fun p ↦ (Classical.choose_spec (hpair p)).mono
                  (le_trans (Finset.le_sup (f := kp_of) (Finset.mem_univ p))
                    (Nat.le_max_right _ _)))
            · have hnoL : ∀ b ∈ S, ¬ LtL v (φ (FreeMonoid.of b) * v) :=
                fun b hb hlt ↦ hCase3 ⟨b, hb, hlt⟩
              -- Case 4: `LtL v (u * v)`
              by_cases hCase4 : LtL v (u * v)
              · have hpot_lt : innerPot S 1 v < P := by
                  rw [← hP]
                  obtain ⟨m_max, hm_max_mem, hm_max_eq⟩ :=
                    Finset.exists_mem_eq_sup (Reach S) ⟨1, hReach_one S⟩
                      (fun m ↦ cM - jCard (1 * m * v))
                  obtain ⟨w_max, hw_maxS, rfl⟩ := (Finset.mem_filter.mp hm_max_mem).2
                  have hv_w := hnoL_reach hnoL w_max hw_maxS
                  have hltL_w : LtL (φ (FreeMonoid.ofList w_max) * v)
                      (u * (φ (FreeMonoid.ofList w_max) * v)) := by
                    refine ⟨leL_mul_left _ _, fun hEq ↦ hCase4.2 ?_⟩
                    have h1 := greens_relations_da_L hDA (eqL_symm hv_w) (eqL_symm hEq)
                    exact eqL_symm (eqL_trans h1 (eqL_symm hv_w))
                  have hltJ_w : LtJ (1 * φ (FreeMonoid.ofList w_max) * v)
                      (u * φ (FreeMonoid.ofList w_max) * v) := by
                    rw [one_mul, mul_assoc u]
                    refine ⟨leJ_of_leL hltL_w.1, fun hJ ↦ hltL_w.2 (eqL_of_leL_of_eqJ hltL_w.1 hJ)⟩
                  have hj_lt := jCard_lt_of_ltJ hltJ_w
                  have hj_le : jCard (1 * φ (FreeMonoid.ofList w_max) * v) ≤ cM :=
                    Finset.card_filter_le _ _
                  have hdef_lt : cM - jCard (1 * φ (FreeMonoid.ofList w_max) * v) <
                      cM - jCard (u * φ (FreeMonoid.ofList w_max) * v) := by omega
                  have hsup_lt : ((Reach S).sup fun m ↦ cM - jCard (1 * m * v)) + 1 ≤
                      ((Reach S).sup fun m ↦ cM - jCard (u * m * v)) := by
                    rw [hm_max_eq]
                    exact Nat.succ_le_of_lt (lt_of_lt_of_le hdef_lt
                      (Finset.le_sup (f := fun m ↦ cM - jCard (u * m * v)) hm_max_mem))
                  have hr1_le : rCard (1 : M) ≤ cM := Finset.card_filter_le _ _
                  have hmul := Nat.mul_le_mul_left (2 * cM) hsup_lt
                  rw [Nat.mul_add, Nat.mul_one] at hmul
                  dsimp [innerPot]
                  omega
                let Idx := {m : M // u * m = t}
                have hm_sul : ∀ m : Idx, ∃ km : ℕ, IsSUL α km (daWordLang S 1 v m.1) :=
                  fun m ↦ ih_P (innerPot S 1 v) hpot_lt 1 v rfl m.1
                let km_of : Idx → ℕ := fun m ↦ Classical.choose (hm_sul m)
                let K := Finset.univ.sup km_of
                refine ⟨K, ?_⟩
                have hEq : daWordLang S u v t = ⨆ m : Idx, daWordLang S 1 v m.1 := by
                  refine Set.ext fun w ↦ ?_
                  have hi : (w ∈ (⨆ m : Idx, daWordLang S 1 v m.1 : _root_.Language α)) ↔
                      ∃ m : Idx, w ∈ daWordLang S 1 v m.1 := Set.mem_iUnion
                  refine Iff.trans ?_ hi.symm
                  constructor
                  · rintro ⟨hwS, hev⟩
                    rw [mul_assoc] at hev
                    exact ⟨⟨φ (FreeMonoid.ofList w) * v, hev⟩, hwS, by simp⟩
                  · rintro ⟨⟨m, hm⟩, hwS, hev1⟩
                    rw [one_mul] at hev1
                    exact ⟨hwS, by rw [mul_assoc, hev1, hm]⟩
                rw [hEq]
                exact isSUL_iSup fun m ↦ (Classical.choose_spec (hm_sul m)).mono
                  (Finset.le_sup (f := km_of) (Finset.mem_univ m))
              · -- Case 5: `u * φ(w) * v = u * v` is constant on `S*`
                have heqR_uv : EqR (u * v) u := by
                  refine ⟨?_, leR_mul_right u v⟩
                  by_contra h2; exact hCase2 ⟨leR_mul_right u v, fun hs ↦ h2 hs.2⟩
                have heqL_uv : EqL (u * v) v := by
                  refine ⟨?_, leL_mul_left u v⟩
                  by_contra h2; exact hCase4 ⟨leL_mul_left u v, fun hs ↦ h2 hs.2⟩
                have hconst : ∀ w : List α, (∀ x ∈ w, x ∈ S) →
                    u * φ (FreeMonoid.ofList w) * v = u * v := fun w hwS ↦ by
                  have hR := greens_relations_da_R hDA (hnoR_reach hnoR w hwS) heqR_uv
                  have hL : EqL (u * φ (FreeMonoid.ofList w) * v) v := by
                    rw [mul_assoc]
                    exact greens_relations_da_L hDA (hnoL_reach hnoL w hwS) heqL_uv
                  exact eq_of_eqH_of_isAperiodic hDA.isAperiodic
                    ⟨eqR_trans hR (eqR_symm heqR_uv), eqL_trans hL (eqL_symm heqL_uv)⟩
                by_cases huv_t : u * v = t
                · refine ⟨0, ?_⟩
                  have hEq : daWordLang S u v t = starSetLang (S : Set α) := by
                    ext w
                    change ((∀ x ∈ w, x ∈ S) ∧ u * φ (FreeMonoid.ofList w) * v = t) ↔
                      ∀ x ∈ w, x ∈ (S : Set α)
                    refine ⟨fun h ↦ h.1, fun hwS ↦ ⟨hwS, ?_⟩⟩
                    rw [hconst w hwS, huv_t]
                  rw [hEq]
                  exact .of_sum (.base (S : Set α))
                · refine ⟨0, ?_⟩
                  have hEq : daWordLang S u v t = 0 := by
                    ext w
                    change ((∀ x ∈ w, x ∈ S) ∧ u * φ (FreeMonoid.ofList w) * v = t) ↔ False
                    exact ⟨fun ⟨hwS, hev⟩ ↦ huv_t ((hconst w hwS).symm.trans hev), False.elim⟩
                  rw [hEq]
                  exact isSUL_zero α 0
  intro t
  obtain ⟨k, hk⟩ := hmain Finset.univ.card Finset.univ rfl _ 1 1 rfl t
  have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' {t} : _root_.Language α) =
      daWordLang Finset.univ 1 1 t := by
    ext w
    change φ (FreeMonoid.ofList w) = t ↔
      ((∀ x ∈ w, x ∈ (Finset.univ : Finset α)) ∧ 1 * φ (FreeMonoid.ofList w) * 1 = t)
    simp
  rw [hEq]
  exact ⟨k, hk⟩

/-- **Gavaldà–Thérien / Grosshans characterization of `L(DA)` (Section 5, p. 19)**: over any finite
alphabet `α`, a language is recognized by a monoid in `DA` (`L ∈ VarietyLang α MonoidVariety.da`)
if and only if there exists `k : ℕ` such that `L ∈ SUL_k` (`IsSUL α k L`). -/
theorem mem_varietyLang_da_iff_exists_isSUL {α : Type} [Finite α] (L : _root_.Language α) :
    L ∈ VarietyLang α MonoidVariety.da ↔ ∃ k : ℕ, IsSUL α k L := by
  constructor
  · rintro ⟨hreg, hV⟩
    obtain ⟨M, _, _, hVM, f, S, rfl⟩ :=
      (PaperLib.Language.isRegular_and_contains_syntacticMonoid_iff MonoidVariety.da L).mp
        ⟨hreg, hV⟩
    have hDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hVM
    classical
    let _ : Fintype M := Fintype.ofFinite M
    let Stype := {t : M // t ∈ S}
    have ht : ∀ t : Stype, ∃ kt : ℕ,
        IsSUL α kt ((f ∘ FreeMonoid.ofList) ⁻¹' {t.1} : _root_.Language α) :=
      fun t ↦ exists_isSUL_recognizes_of_isDA hDA f t.1
    let kt_of : Stype → ℕ := fun t ↦ Classical.choose (ht t)
    let K := Finset.univ.sup kt_of
    refine ⟨K, ?_⟩
    let Lf (t : Stype) : _root_.Language α := (f ∘ FreeMonoid.ofList) ⁻¹' {t.1}
    have hEq : ((f ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language α) = ⨆ t : Stype, Lf t := by
      refine Set.ext fun w ↦ ?_
      have hi : (w ∈ (⨆ t : Stype, Lf t : _root_.Language α)) ↔ ∃ t : Stype, w ∈ Lf t :=
        Set.mem_iUnion
      refine Iff.trans ?_ hi.symm
      exact ⟨fun hw ↦ ⟨⟨f (FreeMonoid.ofList w), hw⟩, rfl⟩,
        fun ⟨⟨t, htS⟩, hEq_t⟩ ↦ by
          change f (FreeMonoid.ofList w) ∈ S
          rw [show f (FreeMonoid.ofList w) = t from hEq_t]
          exact htS⟩
    rw [hEq]
    exact isSUL_iSup fun t ↦ (Classical.choose_spec (ht t)).mono
      (Finset.le_sup (f := kt_of) (Finset.mem_univ t))
  · rintro ⟨k, hSUL⟩
    have hVk := (mem_varietyLang_daParamVariety_iff k L).mpr hSUL
    exact ⟨hVk.1, MonoidVariety.contains_mono (daParamVariety_le_da k) hVk.2⟩

/-- **Parametrization $\bigcup_{k \in \mathbb{N}} \mathbf{DA}_k = \mathbf{DA}$
(Section 5.1, p. 19)**: a finite monoid `M` belongs to `MonoidVariety.da` if and only if there
exists `k : ℕ` such that `M` belongs to `daParamVariety k`. -/
theorem contains_da_iff_exists_daParamVariety {M : Type} [Monoid M] [Finite M] :
    MonoidVariety.da.Contains M ↔ ∃ k : ℕ, (daParamVariety k).Contains M := by
  constructor
  · intro hVM
    have hDA : IsDA M := (MonoidVariety.contains_da_iff M).mp hVM
    classical
    let _ : Fintype M := Fintype.ofFinite M
    let φ : FreeMonoid M →* M := FreeMonoid.lift id
    have ht : ∀ t : M, ∃ kt : ℕ,
        IsSUL M kt ((φ ∘ FreeMonoid.ofList) ⁻¹' {t} : _root_.Language M) :=
      exists_isSUL_recognizes_of_isDA hDA φ
    let kt_of : M → ℕ := fun t ↦ Classical.choose (ht t)
    let K := Finset.univ.sup kt_of
    let Lt (t : M) : _root_.Language M := (φ ∘ FreeMonoid.ofList) ⁻¹' {t}
    have hLt_V : ∀ t : M, (daParamVariety K).Contains (Lt t).SyntacticMonoid := fun t ↦
      daParamVariety_contains_syntacticMonoid
        ((Classical.choose_spec (ht t)).mono (Finset.le_sup (f := kt_of) (Finset.mem_univ t)))
    have hprod_V : (daParamVariety K).Contains (∀ t : M, (Lt t).SyntacticMonoid) :=
      (daParamVariety K).contains_pi hLt_V
    exact ⟨K, (daParamVariety K).contains_of_divides hprod_V (monoidDivides_pi_syntacticMonoid M)⟩
  · rintro ⟨k, hk⟩
    exact MonoidVariety.contains_mono (daParamVariety_le_da k) hk

end Papers.arxiv_2101_07495
