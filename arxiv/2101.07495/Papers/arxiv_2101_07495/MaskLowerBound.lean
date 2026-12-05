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

public import Papers.arxiv_2101_07495.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Mask Lower Bounds and Lemma 4.6 (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module formalizes the mask-restriction lower-bound machinery over
monoids in `DA` and proves Lemma 4.6 (`\label{lemma-R}`):

* **Lemma 4.4 (`\label{lem:Green's_relations_link}`)**: `greens_relations_link_R` and
  `greens_relations_link_L` (1:1 recalls of `PaperLib.Monoid.eqR_of_leR_of_eqJ` and
  `PaperLib.Monoid.eqL_of_leL_of_eqJ`).
* **Lemma 4.5 (`\label{lem:Green's_relations_DA}`)**: `greens_relations_da_R` and
  `greens_relations_da_L` (1:1 recalls of `PaperLib.Monoid.eqR_mul_right_of_isDA` and
  `PaperLib.Monoid.eqL_mul_left_of_isDA`).
* Masks (`Mask α n`), submasks, completions, `Δ`-compatibility, dangerous/safe positions, safe
  sets `Δ` (`IsSafeDelta`), safe completions (`IsSafeCompletion`), and the well-founded strict
  quadruplet relation `QuadStep` ($\prec$) of height `< 2 * |M| ^ 2`.
* **Lemma 4.6 (`\label{lemma-R}`)**: `lemma_R`, proving that for every `Δ`-compatible mask `λ` of
  length `n`, program `P` over `M ∈ DA`, and `u, v ∈ M` of height `h`, there exist `t ∈ M` and a
  `Δ`-compatible submask `λ'` of `λ` with
  `fixedCount λ' ≤ (2 ^ h * 6 * l) ^ (2 ^ h) * max (fixedCount λ) 1` such that
  `u * P.eval w * v = t`
  for every safe completion `w` of `λ'`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib Cslib.BranchingPrograms

/-! ### 1. Green's Relations Recalls (Lemmas 4.4 and 4.5) and Strict Preorders -/

/-- **Lemma 4.4 (right, `\label{lem:Green's_relations_link}`)**: in any finite monoid `M`,
`u ≤_R v` and `u ~_J v` imply `u ~_R v` (Section 4, p. 16). -/
theorem greens_relations_link_R {M : Type*} [Monoid M] [Finite M] {u v : M}
    (hR : LeR u v) (hJ : EqJ u v) : EqR u v :=
  PaperLib.Monoid.eqR_of_leR_of_eqJ hR hJ

/-- **Lemma 4.4 (left, `\label{lem:Green's_relations_link}`)**: in any finite monoid `M`,
`u ≤_L v` and `u ~_J v` imply `u ~_L v` (Section 4, p. 16). -/
theorem greens_relations_link_L {M : Type*} [Monoid M] [Finite M] {u v : M}
    (hL : LeL u v) (hJ : EqJ u v) : EqL u v :=
  PaperLib.Monoid.eqL_of_leL_of_eqJ hL hJ

/-- **Lemma 4.5 (right, `\label{lem:Green's_relations_DA}`)**: if `M ∈ DA`, `u ~_R u'`, and
`u * r ~_R u`, then `u' * r ~_R u` (Section 4, p. 16). -/
theorem greens_relations_da_R {M : Type*} [Monoid M] [Finite M] (hDA : IsDA M) {u u' r : M}
    (hu : EqR u u') (hur : EqR (u * r) u) : EqR (u' * r) u :=
  PaperLib.Monoid.eqR_mul_right_of_isDA hDA hu hur

/-- **Lemma 4.5 (left, `\label{lem:Green's_relations_DA}`)**: if `M ∈ DA`, `u ~_L u'`, and
`r * u ~_L u`, then `r * u' ~_L u` (Section 4, p. 16). -/
theorem greens_relations_da_L {M : Type*} [Monoid M] [Finite M] (hDA : IsDA M) {u u' r : M}
    (hu : EqL u u') (hru : EqL (r * u) u) : EqL (r * u') u :=
  PaperLib.Monoid.eqL_mul_left_of_isDA hDA hu hru

/-- Strict `R`-order `u <_R u'` (`u ≤_R u' ∧ ¬ u' ~_R u`, Section 4, p. 15). -/
@[expose]
def LtR {M : Type*} [Monoid M] (u u' : M) : Prop :=
  LeR u u' ∧ ¬ EqR u u'

/-- Strict `L`-order `u <_L u'` (`u ≤_L u' ∧ ¬ u' ~_L u`, Section 4, p. 15). -/
@[expose]
def LtL {M : Type*} [Monoid M] (u u' : M) : Prop :=
  LeL u u' ∧ ¬ EqL u u'

/-- Strict `J`-order `u <_J u'` (`u ≤_J u' ∧ ¬ u' ~_J u`, Section 4, p. 15). -/
@[expose]
def LtJ {M : Type*} [Monoid M] (u u' : M) : Prop :=
  LeJ u u' ∧ ¬ EqJ u u'

private lemma ltJ_of_ltR_of_leR {M : Type*} [Monoid M] [Finite M] {a b c : M}
    (hab : LtR a b) (hbc : LeR b c) : LtJ a c := by
  have hacR : LeR a c := leR_trans hab.1 hbc
  refine ⟨leJ_of_leR hacR, fun hJ ↦ hab.2 ?_⟩
  have hacEq : EqR a c := eqR_of_leR_of_eqJ hacR hJ
  exact ⟨hab.1, leR_trans hbc hacEq.2⟩

private lemma ltJ_of_ltL_of_leL {M : Type*} [Monoid M] [Finite M] {a b c : M}
    (hab : LtL a b) (hbc : LeL b c) : LtJ a c := by
  have hacL : LeL a c := leL_trans hab.1 hbc
  refine ⟨leJ_of_leL hacL, fun hJ ↦ hab.2 ?_⟩
  have hacEq : EqL a c := eqL_of_leL_of_eqJ hacL hJ
  exact ⟨hab.1, leL_trans hbc hacEq.2⟩

/-! ### 2. Masks, `Δ`-Compatibility, Dangerous Positions, and Safe Completions -/

/-- A **mask** of length `n` over alphabet `α` (`none` = free position `⊥`, `some a` = fixed
position carrying `a`, Section 4, p. 15). -/
@[expose]
def Mask (α : Type*) (n : ℕ) : Type _ :=
  Fin n → Option α

private lemma mask_update_self {α : Type*} {n : ℕ} (mask : Mask α n) (i : Fin n) (v : Option α) :
    Function.update mask i v i = v :=
  Function.update_self (f := (mask : Fin n → Option α)) i v

private lemma mask_update_of_ne {α : Type*} {n : ℕ} (mask : Mask α n) {j i : Fin n} (h : j ≠ i)
    (v : Option α) : Function.update mask i v j = mask j :=
  Function.update_of_ne (f := (mask : Fin n → Option α)) h v

/-- Number of fixed positions `|λ|_Σ` in a mask `λ : Mask α n` (Section 4, p. 17). -/
@[expose]
def fixedCount {α : Type*} {n : ℕ} (mask : Mask α n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (mask i).isSome).card

@[simp]
theorem fixedCount_const_none {α : Type*} {n : ℕ} :
    fixedCount (fun _ : Fin n ↦ (none : Option α)) = 0 := by
  simp [fixedCount]

/-- Any injection from `Fin m` into the fixed positions of `mask` bounds `fixedCount mask` below by
`m`. -/
theorem card_le_fixedCount_of_inj {α : Type*} {n m : ℕ} (mask : Mask α n) (f : Fin m → Fin n)
    (hf_some : ∀ r, (mask (f r)).isSome) (hf_inj : Function.Injective f) :
    m ≤ fixedCount mask := by
  dsimp [fixedCount]
  calc
    m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ (Finset.univ.filter fun j : Fin n ↦ (mask j).isSome).card :=
      Finset.card_le_card_of_injOn f
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_some r⟩)
        (fun _ _ _ _ h ↦ hf_inj h)

/-- `mask'` is a **submask** of `mask` if every fixed entry of `mask` remains unchanged in `mask'`
(Section 4, p. 15). -/
@[expose]
def IsSubmask {α : Type*} {n : ℕ} (mask' mask : Mask α n) : Prop :=
  ∀ (i : Fin n) (a : α), mask i = some a → mask' i = some a

/-- `w : Fin n → α` is a **completion** of `mask : Mask α n` if `w i = a` at every fixed position
`mask i = some a` (Section 4, p. 15). -/
@[expose]
def IsCompletion {α : Type*} {n : ℕ} (w : Fin n → α) (mask : Mask α n) : Prop :=
  ∀ (i : Fin n) (a : α), mask i = some a → w i = a

/-- The Kleene star language `Δ* ⊆ List α` generated by a finite set of words `Δ : Finset (List α)`:
concatenations of words in `Δ`. -/
inductive InDeltaStar {α : Type*} (Δ : Finset (List α)) : List α → Prop
  | nil : InDeltaStar Δ []
  | append {u v : List α} : u ∈ Δ → InDeltaStar Δ v → InDeltaStar Δ (u ++ v)

private lemma inDeltaStar_append {α : Type*} {Δ : Finset (List α)} {w₁ w₂ : List α}
    (h₁ : InDeltaStar Δ w₁) (h₂ : InDeltaStar Δ w₂) : InDeltaStar Δ (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | append hu _ ih =>
    rw [List.append_assoc]
    exact .append hu ih

/-- A mask `mask : Mask α n` is **`Δ`-compatible** if it has a completion `w` with
`List.ofFn w ∈ Δ*` (Section 4, p. 15). -/
@[expose]
def IsDeltaCompatible {α : Type*} {n : ℕ} (Δ : Finset (List α)) (mask : Mask α n) : Prop :=
  ∃ w : Fin n → α, IsCompletion w mask ∧ InDeltaStar Δ (List.ofFn w)

/-- Maximum length `l` of a word in `Δ` (Section 4, p. 15). -/
@[expose]
def maxDeltaLen {α : Type*} (Δ : Finset (List α)) : ℕ :=
  Δ.sup List.length

/-- Position `i : Fin n` of `mask` is **dangerous** with respect to `Δ` (`l = maxDeltaLen Δ`) if
`i` is within distance `l - 1` of the start (`i < l - 1`), within distance `l - 1` of the end
(`n ≤ i + (l - 1)`), or within distance `2 * l - 2` of some fixed position `j` of `mask`
(Section 4, p. 15). -/
@[expose]
def IsDangerous {α : Type*} {n : ℕ} (Δ : Finset (List α)) (mask : Mask α n) (i : Fin n) : Prop :=
  let l := maxDeltaLen Δ
  i.val < l - 1 ∨ n ≤ i.val + (l - 1) ∨
    ∃ j : Fin n, (mask j).isSome ∧ i.val ≤ j.val + (2 * l - 2) ∧ j.val ≤ i.val + (2 * l - 2)

/-- Every fixed position of `mask` is dangerous (for `l ≥ 1`, `2 * l - 2 ≥ 0`, and in fact
`i.val ≤ i.val + (2 * l - 2)` holds for all `l : ℕ`). -/
theorem isDangerous_of_isSome {α : Type*} {n : ℕ} (Δ : Finset (List α)) (mask : Mask α n)
    {i : Fin n} (hi : (mask i).isSome) : IsDangerous Δ mask i :=
  Or.inr (Or.inr ⟨i, hi, Nat.le_add_right _ _, Nat.le_add_right _ _⟩)

/-- A finite set of words `Δ` is **safe** if fixing any non-dangerous (safe) position `i` of any
`Δ`-compatible mask `mask` to any letter `a : α` yields a `Δ`-compatible submask
(Section 4, p. 15). -/
@[expose]
def IsSafeDelta {α : Type*} (Δ : Finset (List α)) : Prop :=
  Δ.Nonempty ∧ (∀ u ∈ Δ, u ≠ []) ∧
    ∀ {n : ℕ} (mask : Mask α n), IsDeltaCompatible Δ mask →
      ∀ (i : Fin n), ¬ IsDangerous Δ mask i →
        ∀ a : α, IsDeltaCompatible Δ (Function.update mask i (some a))

/-- `w : Fin n → α` is a **safe completion** of `mask` with respect to `Δ` if `w` is obtained from
some `Δ*`-completion `w₀` of `mask` by modifying only letters at non-dangerous (safe) positions of
`mask`, leaving all dangerous positions unchanged (Section 4, p. 15). -/
@[expose]
def IsSafeCompletion {α : Type*} {n : ℕ} (Δ : Finset (List α)) (mask : Mask α n)
    (w : Fin n → α) : Prop :=
  ∃ w₀ : Fin n → α, IsCompletion w₀ mask ∧ InDeltaStar Δ (List.ofFn w₀) ∧
    ∀ i : Fin n, IsDangerous Δ mask i → w i = w₀ i

private lemma isCompletion_of_isSafeCompletion {α : Type*} {n : ℕ} {Δ : Finset (List α)}
    {mask : Mask α n} {w : Fin n → α} (hw : IsSafeCompletion Δ mask w) :
    IsCompletion w mask := by
  rcases hw with ⟨w₀, hw₀, _, hEq⟩
  intro i a hmask
  have hsome : (mask i).isSome := by rw [hmask]; rfl
  rw [hEq i (isDangerous_of_isSome Δ mask hsome)]
  exact hw₀ i a hmask

private lemma isSafeCompletion_of_submask {α : Type*} {n : ℕ} {Δ : Finset (List α)}
    {mask' mask : Mask α n} (hsub : IsSubmask mask' mask) {w : Fin n → α}
    (hw : IsSafeCompletion Δ mask' w) : IsSafeCompletion Δ mask w := by
  rcases hw with ⟨w₀, hw₀, hstar, hEq⟩
  refine ⟨w₀, fun i a h ↦ hw₀ i a (hsub i a h), hstar, fun i hdang ↦ hEq i ?_⟩
  rcases hdang with h1 | h2 | ⟨j, hjsome, hj1, hj2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hjsome
    have hjsome' : (mask' j).isSome := by rw [hsub j a ha]; rfl
    exact Or.inr (Or.inr ⟨j, hjsome', hj1, hj2⟩)

private lemma update_isDeltaCompatible_of_isSafeCompletion {α : Type*} {n : ℕ}
    {Δ : Finset (List α)} (hsafe : IsSafeDelta Δ) {mask : Mask α n} {w : Fin n → α}
    (hw : IsSafeCompletion Δ mask w) (i : Fin n) :
    IsSubmask (Function.update mask i (some (w i))) mask ∧
      IsDeltaCompatible Δ (Function.update mask i (some (w i))) := by
  have hcomp : IsCompletion w mask := isCompletion_of_isSafeCompletion hw
  have hsub : IsSubmask (Function.update mask i (some (w i))) mask := by
    intro j a hmj
    by_cases hji : j = i
    · subst hji
      rw [mask_update_self, hcomp j a hmj]
    · rwa [mask_update_of_ne mask hji]
  refine ⟨hsub, ?_⟩
  by_cases hdang : IsDangerous Δ mask i
  · rcases hw with ⟨w₀, hw₀, hstar, hEq⟩
    refine ⟨w₀, fun j a hupd ↦ ?_, hstar⟩
    by_cases hji : j = i
    · subst hji
      rw [mask_update_self] at hupd
      injection hupd with hwa
      rw [← hEq j hdang, hwa]
    · rw [mask_update_of_ne mask hji] at hupd
      exact hw₀ j a hupd
  · rcases hw with ⟨w₀, hw₀, hstar, _⟩
    exact hsafe.2.2 mask ⟨w₀, hw₀, hstar⟩ i hdang (w i)

private lemma card_dangerous_le {α : Type*} {n : ℕ} (Δ : Finset (List α))
    (hne : Δ.Nonempty) (hnonempty_words : ∀ u ∈ Δ, u ≠ []) (mask : Mask α n) :
    have _ : DecidablePred (IsDangerous Δ mask) := Classical.decPred _
    (Finset.univ.filter (IsDangerous Δ mask)).card ≤
      6 * maxDeltaLen Δ * max (fixedCount mask) 1 := by
  classical
  let l := maxDeltaLen Δ
  obtain ⟨u₀, hu₀⟩ := hne
  have hl_pos : 1 ≤ l := by
    have h1 : 1 ≤ u₀.length := List.length_pos_iff.mpr (hnonempty_words u₀ hu₀)
    exact le_trans h1 (Finset.le_sup (f := List.length) hu₀)
  let LeftB : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < l - 1
  let RightB : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n ≤ i.val + (l - 1)
  let FixedS : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (mask j).isSome
  let Nbh (j : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ i.val ≤ j.val + (2 * l - 2) ∧ j.val ≤ i.val + (2 * l - 2)
  have hsub : Finset.univ.filter (IsDangerous Δ mask) ⊆
      LeftB ∪ RightB ∪ FixedS.biUnion Nbh := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi.2 with h1 | h2 | ⟨j, hjs, hj1, hj2⟩
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjs⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj1, hj2⟩
  have hLeft_card : LeftB.card ≤ l - 1 := by
    have hinj : ∀ i ∈ LeftB, i.val ∈ Finset.range (l - 1) := fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc
      LeftB.card ≤ (Finset.range (l - 1)).card :=
        Finset.card_le_card_of_injOn Fin.val hinj fun _ _ _ _ h ↦ Fin.ext h
      _ = l - 1 := Finset.card_range _
  have hRight_card : RightB.card ≤ l - 1 := by
    have hinj : ∀ i ∈ RightB, (n - 1 - i.val) ∈ Finset.range (l - 1) := fun i hi ↦ by
      have h2 := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      rw [Finset.mem_range]
      omega
    calc
      RightB.card ≤ (Finset.range (l - 1)).card :=
        Finset.card_le_card_of_injOn (fun i : Fin n ↦ n - 1 - i.val) hinj fun a _ b _ h ↦ by
          dsimp at h; have := a.isLt; have := b.isLt; ext; omega
      _ = l - 1 := Finset.card_range _
  have hNbh_card : ∀ j : Fin n, (Nbh j).card ≤ 4 * l - 3 := fun j ↦ by
    have hinj : ∀ i ∈ Nbh j, (i.val + (2 * l - 2) - j.val) ∈ Finset.range (4 * l - 3) :=
      fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        rw [Finset.mem_range]
        omega
    calc
      (Nbh j).card ≤ (Finset.range (4 * l - 3)).card :=
        Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val + (2 * l - 2) - j.val) hinj
          fun a ha b hb h ↦ by
            dsimp at h
            have ha2 := (Finset.mem_filter.mp ha).2.2
            have hb2 := (Finset.mem_filter.mp hb).2.2
            ext; omega
      _ = 4 * l - 3 := Finset.card_range _
  have hbi_card : (FixedS.biUnion Nbh).card ≤ FixedS.card * (4 * l - 3) := by
    calc
      (FixedS.biUnion Nbh).card ≤ ∑ j ∈ FixedS, (Nbh j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ FixedS, (4 * l - 3) := Finset.sum_le_sum fun j _ ↦ hNbh_card j
      _ = FixedS.card * (4 * l - 3) := by simp
  have htot : (Finset.univ.filter (IsDangerous Δ mask)).card ≤
      (l - 1) + (l - 1) + FixedS.card * (4 * l - 3) := by
    calc
      (Finset.univ.filter (IsDangerous Δ mask)).card ≤
          (LeftB ∪ RightB ∪ FixedS.biUnion Nbh).card := Finset.card_le_card hsub
      _ ≤ (LeftB ∪ RightB).card + (FixedS.biUnion Nbh).card := Finset.card_union_le _ _
      _ ≤ LeftB.card + RightB.card + FixedS.card * (4 * l - 3) := by
        have := Finset.card_union_le LeftB RightB; omega
      _ ≤ (l - 1) + (l - 1) + FixedS.card * (4 * l - 3) := by omega
  change (Finset.univ.filter (IsDangerous Δ mask)).card ≤ 6 * l * max FixedS.card 1
  rcases Nat.eq_zero_or_pos FixedS.card with h0 | hpos
  · rw [h0] at htot ⊢
    simp only [Nat.zero_max, Nat.mul_one, Nat.zero_mul, Nat.add_zero] at htot ⊢
    omega
  · rw [max_eq_left hpos]
    calc
      (Finset.univ.filter (IsDangerous Δ mask)).card ≤
          2 * (l - 1) + FixedS.card * (4 * l - 3) := by omega
      _ ≤ FixedS.card * (2 * l) + FixedS.card * (4 * l) := by
        have hA : 2 * (l - 1) ≤ 1 * (2 * l) := by omega
        have hB : 1 * (2 * l) ≤ FixedS.card * (2 * l) := Nat.mul_le_mul_right _ hpos
        have hC : FixedS.card * (4 * l - 3) ≤ FixedS.card * (4 * l) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      _ = 6 * l * FixedS.card := by ring

/-! ### 3. Quadruplet Ordering `QuadStep` ($\prec$), Potential Bound `< 2 * |M|^2`, and Lemma 4.6 -/

/-- A quadruplet `(λ, P, u, v)` for the inductive restriction argument over `M` on inputs of
length `n` (Section 4, p. 16). -/
structure MaskQuad (α M : Type*) (n : ℕ) where
  /-- Current input mask `λ`. -/
  mask : Mask α n
  /-- Current program `P` over `M`. -/
  prog : MonoidProgram (Fin n) α M
  /-- Left context multiplier `u ∈ M`. -/
  left : M
  /-- Right context multiplier `v ∈ M`. -/
  right : M

/-- `P₁` is a prefix subprogram of `P₂` (`P₁.toList <+: P₂.toList`). -/
@[expose]
def IsPrefixProg {ι α M : Type*} (P₁ P₂ : MonoidProgram ι α M) : Prop :=
  P₁.toList <+: P₂.toList

/-- `P₁` is a suffix subprogram of `P₂` (`P₁.toList <:+ P₂.toList`). -/
@[expose]
def IsSuffixProg {ι α M : Type*} (P₁ P₂ : MonoidProgram ι α M) : Prop :=
  P₁.toList <:+ P₂.toList

/-- The strict quadruplet relation `q₁ ≺ q₂` (`QuadStep Δ q₁ q₂`, Section 4, p. 16–17). -/
@[expose]
def QuadStep {α M : Type*} [Monoid M] {n : ℕ} (Δ : Finset (List α))
    (q₁ q₂ : MaskQuad α M n) : Prop :=
  IsSubmask q₁.mask q₂.mask ∧
    ((LtR q₂.left q₁.left ∧ q₁.right = q₂.right ∧ IsSuffixProg q₁.prog q₂.prog ∧
        ∀ w, IsSafeCompletion Δ q₁.mask w →
          q₁.left * q₁.prog.eval w * q₁.right = q₂.left * q₂.prog.eval w * q₂.right) ∨
     (LtL q₂.right q₁.right ∧ q₁.left = q₂.left ∧ IsPrefixProg q₁.prog q₂.prog ∧
        ∀ w, IsSafeCompletion Δ q₁.mask w →
          q₁.left * q₁.prog.eval w * q₁.right = q₂.left * q₂.prog.eval w * q₂.right) ∨
     (q₂.left = q₁.left ∧ q₁.right = 1 ∧ IsPrefixProg q₁.prog q₂.prog ∧
        ∀ w, IsSafeCompletion Δ q₁.mask w →
          LtJ (q₁.left * q₁.prog.eval w * q₁.right) (q₂.left * q₂.prog.eval w * q₂.right)) ∨
     (q₂.right = q₁.right ∧ q₁.left = 1 ∧ IsSuffixProg q₁.prog q₂.prog ∧
        ∀ w, IsSafeCompletion Δ q₁.mask w →
          LtJ (q₁.left * q₁.prog.eval w * q₁.right) (q₂.left * q₂.prog.eval w * q₂.right)))

private noncomputable def rIdealCard {M : Type*} [Monoid M] [Finite M] (u : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeR u) := Classical.decPred _
  (Finset.univ.filter (LeR u)).card

private noncomputable def lIdealCard {M : Type*} [Monoid M] [Finite M] (v : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeL v) := Classical.decPred _
  (Finset.univ.filter (LeL v)).card

private noncomputable def jIdealCard {M : Type*} [Monoid M] [Finite M] (x : M) : ℕ :=
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (LeJ x) := Classical.decPred _
  (Finset.univ.filter (LeJ x)).card

private lemma rIdealCard_pos {M : Type*} [Monoid M] [Finite M] (u : M) : 1 ≤ rIdealCard u := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [rIdealCard]
  refine Finset.card_pos.mpr ⟨u, ?_⟩
  simp [leR_refl]

private lemma lIdealCard_pos {M : Type*} [Monoid M] [Finite M] (v : M) : 1 ≤ lIdealCard v := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [lIdealCard]
  refine Finset.card_pos.mpr ⟨v, ?_⟩
  simp [leL_refl]

private lemma jIdealCard_pos {M : Type*} [Monoid M] [Finite M] (x : M) : 1 ≤ jIdealCard x := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [jIdealCard]
  refine Finset.card_pos.mpr ⟨x, ?_⟩
  simp [leJ_refl]

private lemma rIdealCard_lt_of_ltR {M : Type*} [Monoid M] [Finite M] {u₂ u₁ : M}
    (h : LtR u₂ u₁) : rIdealCard u₁ < rIdealCard u₂ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [rIdealCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leR_trans h.1 hz.2⟩
  · have hmem : u₂ ∈ Finset.univ.filter (LeR u₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, leR_refl u₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma lIdealCard_lt_of_ltL {M : Type*} [Monoid M] [Finite M] {v₂ v₁ : M}
    (h : LtL v₂ v₁) : lIdealCard v₁ < lIdealCard v₂ := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [lIdealCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leL_trans h.1 hz.2⟩
  · have hmem : v₂ ∈ Finset.univ.filter (LeL v₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, leL_refl v₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma jIdealCard_lt_of_ltJ {M : Type*} [Monoid M] [Finite M] {a b : M}
    (h : LtJ a b) : jIdealCard b < jIdealCard a := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  dsimp [jIdealCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leJ_trans h.1 hz.2⟩
  · have hmem : a ∈ Finset.univ.filter (LeJ a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, leJ_refl a⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

/-- Potential of a `Δ`-compatible quadruplet `q`, strictly bounded by `2 * |M| ^ 2` and strictly
decreasing along every `QuadStep` `q₁ ≺ q₂` when `q₁` is `Δ`-compatible (Section 4, p. 17). -/
noncomputable def quadPotential {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    (Δ : Finset (List α)) (q : MaskQuad α M n) : ℕ :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidablePred (IsSafeCompletion Δ q.mask) := Classical.decPred _
  let cardM := Fintype.card M
  let S := Finset.univ.filter (IsSafeCompletion Δ q.mask)
  let maxDeficit := S.sup fun w ↦ cardM - jIdealCard (q.left * q.prog.eval w * q.right)
  2 * cardM * maxDeficit + (rIdealCard q.left - 1) + (lIdealCard q.right - 1)

/-- For every finite monoid `M` and quadruplet `q`, `quadPotential Δ q < 2 * |M| ^ 2`
(Section 4, p. 17). -/
theorem quadPotential_lt {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    (Δ : Finset (List α)) (q : MaskQuad α M n) :
    have _ : Fintype M := Fintype.ofFinite M
    quadPotential Δ q < 2 * Fintype.card M ^ 2 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  let cM := Fintype.card M
  have hcM_pos : 1 ≤ cM := Fintype.card_pos
  have hsup_le : (Finset.univ.filter (IsSafeCompletion Δ q.mask)).sup
      (fun w ↦ cM - jIdealCard (q.left * q.prog.eval w * q.right)) ≤ cM - 1 := by
    apply Finset.sup_le
    intro w _
    have h1 := jIdealCard_pos (q.left * q.prog.eval w * q.right)
    omega
  have hr_le : rIdealCard q.left ≤ cM := by
    dsimp [rIdealCard, cM]
    exact Finset.card_filter_le _ _
  have hl_le : lIdealCard q.right ≤ cM := by
    dsimp [lIdealCard, cM]
    exact Finset.card_filter_le _ _
  have hpot_le : quadPotential Δ q ≤ 2 * cM * (cM - 1) + (cM - 1) + (cM - 1) := by
    dsimp [quadPotential, cM] at *
    have hmul := Nat.mul_le_mul_left (2 * Fintype.card M) hsup_le
    have hr1 := Nat.sub_le_sub_right hr_le 1
    have hl1 := Nat.sub_le_sub_right hl_le 1
    omega
  have hsq : 2 * cM * (cM - 1) + (cM - 1) + (cM - 1) < 2 * cM ^ 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcM_pos
    rw [hd]
    have hring : 2 * (1 + d) * (1 + d - 1) + (1 + d - 1) + (1 + d - 1) + 2 =
        2 * (1 + d) ^ 2 := by
      simp only [Nat.add_sub_cancel_left]
      ring
    omega
  exact lt_of_le_of_lt hpot_le hsq

private lemma quadPotential_lt_of_quadStep {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    {Δ : Finset (List α)} {q₁ q₂ : MaskQuad α M n} (hcompat₁ : IsDeltaCompatible Δ q₁.mask)
    (hstep : QuadStep Δ q₁ q₂) : quadPotential Δ q₁ < quadPotential Δ q₂ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype M := Fintype.ofFinite M
  let cM := Fintype.card M
  let S₁ := Finset.univ.filter (IsSafeCompletion Δ q₁.mask)
  let S₂ := Finset.univ.filter (IsSafeCompletion Δ q₂.mask)
  have hS_sub : S₁ ⊆ S₂ := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ w, isSafeCompletion_of_submask hstep.1 hw.2⟩
  rcases hcompat₁ with ⟨w₀, hw₀_comp, hw₀_star⟩
  have hw₀_safe : IsSafeCompletion Δ q₁.mask w₀ := ⟨w₀, hw₀_comp, hw₀_star, fun _ _ ↦ rfl⟩
  have hS₁_ne : S₁.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀_safe⟩⟩
  let def₁ : (Fin n → α) → ℕ := fun w ↦ cM - jIdealCard (q₁.left * q₁.prog.eval w * q₁.right)
  let def₂ : (Fin n → α) → ℕ := fun w ↦ cM - jIdealCard (q₂.left * q₂.prog.eval w * q₂.right)
  rcases hstep.2 with ⟨hltR, hR_eq, _, heval_eq⟩ | ⟨hltL, hL_eq, _, heval_eq⟩ |
      ⟨_, _, _, hltJ_all⟩ | ⟨_, _, _, hltJ_all⟩
  · have hsup_le : S₁.sup def₁ ≤ S₂.sup def₂ := by
      apply Finset.sup_le
      intro w hw
      have hw_safe := (Finset.mem_filter.mp hw).2
      have hd_eq : def₁ w = def₂ w := by dsimp [def₁, def₂]; rw [heval_eq w hw_safe]
      rw [hd_eq]
      exact Finset.le_sup (hS_sub hw)
    have hr_lt : rIdealCard q₁.left < rIdealCard q₂.left := rIdealCard_lt_of_ltR hltR
    have hr_pos : 1 ≤ rIdealCard q₁.left := rIdealCard_pos q₁.left
    have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_le
    dsimp [quadPotential]
    change 2 * cM * S₁.sup def₁ + (rIdealCard q₁.left - 1) + (lIdealCard q₁.right - 1) <
      2 * cM * S₂.sup def₂ + (rIdealCard q₂.left - 1) + (lIdealCard q₂.right - 1)
    rw [hR_eq]
    omega
  · have hsup_le : S₁.sup def₁ ≤ S₂.sup def₂ := by
      apply Finset.sup_le
      intro w hw
      have hw_safe := (Finset.mem_filter.mp hw).2
      have hd_eq : def₁ w = def₂ w := by dsimp [def₁, def₂]; rw [heval_eq w hw_safe]
      rw [hd_eq]
      exact Finset.le_sup (hS_sub hw)
    have hl_lt : lIdealCard q₁.right < lIdealCard q₂.right := lIdealCard_lt_of_ltL hltL
    have hl_pos : 1 ≤ lIdealCard q₁.right := lIdealCard_pos q₁.right
    have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_le
    dsimp [quadPotential]
    change 2 * cM * S₁.sup def₁ + (rIdealCard q₁.left - 1) + (lIdealCard q₁.right - 1) <
      2 * cM * S₂.sup def₂ + (rIdealCard q₂.left - 1) + (lIdealCard q₂.right - 1)
    rw [hL_eq]
    omega
  · obtain ⟨w_max, hw_max_mem, hw_max_eq⟩ := Finset.exists_mem_eq_sup S₁ hS₁_ne def₁
    have hw_max_safe := (Finset.mem_filter.mp hw_max_mem).2
    have hj_lt : jIdealCard (q₂.left * q₂.prog.eval w_max * q₂.right) <
        jIdealCard (q₁.left * q₁.prog.eval w_max * q₁.right) :=
      jIdealCard_lt_of_ltJ (hltJ_all w_max hw_max_safe)
    have hj_le_cM : jIdealCard (q₁.left * q₁.prog.eval w_max * q₁.right) ≤ cM :=
      Finset.card_filter_le _ _
    have hdef_lt : def₁ w_max < def₂ w_max := by dsimp [def₁, def₂]; omega
    have hsup_lt : S₁.sup def₁ + 1 ≤ S₂.sup def₂ := by
      rw [hw_max_eq]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hdef_lt (Finset.le_sup (hS_sub hw_max_mem)))
    have hr_le : rIdealCard q₁.left ≤ cM := Finset.card_filter_le _ _
    have hl_le : lIdealCard q₁.right ≤ cM := Finset.card_filter_le _ _
    have hcM_pos : 1 ≤ cM := Fintype.card_pos
    have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_lt
    dsimp [quadPotential]
    change 2 * cM * S₁.sup def₁ + (rIdealCard q₁.left - 1) + (lIdealCard q₁.right - 1) <
      2 * cM * S₂.sup def₂ + (rIdealCard q₂.left - 1) + (lIdealCard q₂.right - 1)
    rw [Nat.mul_add, Nat.mul_one] at hmul_le
    omega
  · obtain ⟨w_max, hw_max_mem, hw_max_eq⟩ := Finset.exists_mem_eq_sup S₁ hS₁_ne def₁
    have hw_max_safe := (Finset.mem_filter.mp hw_max_mem).2
    have hj_lt : jIdealCard (q₂.left * q₂.prog.eval w_max * q₂.right) <
        jIdealCard (q₁.left * q₁.prog.eval w_max * q₁.right) :=
      jIdealCard_lt_of_ltJ (hltJ_all w_max hw_max_safe)
    have hj_le_cM : jIdealCard (q₁.left * q₁.prog.eval w_max * q₁.right) ≤ cM :=
      Finset.card_filter_le _ _
    have hdef_lt : def₁ w_max < def₂ w_max := by dsimp [def₁, def₂]; omega
    have hsup_lt : S₁.sup def₁ + 1 ≤ S₂.sup def₂ := by
      rw [hw_max_eq]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hdef_lt (Finset.le_sup (hS_sub hw_max_mem)))
    have hr_le : rIdealCard q₁.left ≤ cM := Finset.card_filter_le _ _
    have hl_le : lIdealCard q₁.right ≤ cM := Finset.card_filter_le _ _
    have hcM_pos : 1 ≤ cM := Fintype.card_pos
    have hmul_le := Nat.mul_le_mul_left (2 * cM) hsup_lt
    dsimp [quadPotential]
    change 2 * cM * S₁.sup def₁ + (rIdealCard q₁.left - 1) + (lIdealCard q₁.right - 1) <
      2 * cM * S₂.sup def₂ + (rIdealCard q₂.left - 1) + (lIdealCard q₂.right - 1)
    rw [Nat.mul_add, Nat.mul_one] at hmul_le
    omega

/-- `HasChainOfLength Δ h q` holds if there is a `Δ`-compatible decreasing `QuadStep`-chain
`q_h ≺ q_{h - 1} ≺ ⋯ ≺ q_0 = q` of length `h` (Section 4, p. 17). -/
inductive HasChainOfLength {α M : Type*} [Monoid M] {n : ℕ} (Δ : Finset (List α)) :
    ℕ → MaskQuad α M n → Prop
  | zero (q : MaskQuad α M n) : HasChainOfLength Δ 0 q
  | succ {h : ℕ} {q' q : MaskQuad α M n} :
      IsDeltaCompatible Δ q'.mask → QuadStep Δ q' q → HasChainOfLength Δ h q' →
        HasChainOfLength Δ (h + 1) q

private lemma chain_length_le_potential {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    {Δ : Finset (List α)} : ∀ {h : ℕ} {q : MaskQuad α M n},
      HasChainOfLength Δ h q → h ≤ quadPotential Δ q
  | 0, _, _ => Nat.zero_le _
  | _ + 1, _, .succ hcompat hstep hchain =>
    Nat.succ_le_of_lt (lt_of_le_of_lt (chain_length_le_potential hchain)
      (quadPotential_lt_of_quadStep hcompat hstep))

/-- Height of a quadruplet `q` under `≺` (`QuadStep Δ`, Section 4, p. 17): the largest `h : ℕ`
such that there exists a `Δ`-compatible decreasing chain `q_h ≺ ⋯ ≺ q_0 = q`. -/
noncomputable def quadHeight {α M : Type*} [Monoid M] {n : ℕ}
    (Δ : Finset (List α)) (q : MaskQuad α M n) : ℕ :=
  sSup {h : ℕ | HasChainOfLength Δ h q}

/-- For every quadruplet `q`, `quadHeight Δ q < 2 * |M| ^ 2` (Section 4, p. 17). -/
theorem quadHeight_lt_two_mul_card_sq {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    (Δ : Finset (List α)) (q : MaskQuad α M n) :
    have _ : Fintype M := Fintype.ofFinite M
    quadHeight Δ q < 2 * Fintype.card M ^ 2 := by
  let _ : Fintype M := Fintype.ofFinite M
  have hbdd : BddAbove {h : ℕ | HasChainOfLength Δ h q} :=
    ⟨quadPotential Δ q, fun _ hh ↦ chain_length_le_potential hh⟩
  have hle : quadHeight Δ q ≤ quadPotential Δ q :=
    csSup_le ⟨0, .zero q⟩ fun _ hh ↦ chain_length_le_potential hh
  exact lt_of_le_of_lt hle (quadPotential_lt Δ q)

private lemma quadHeight_lt_of_quadStep {α M : Type*} [Finite α] [Monoid M] [Finite M] {n : ℕ}
    {Δ : Finset (List α)} {q' q : MaskQuad α M n} (hcompat' : IsDeltaCompatible Δ q'.mask)
    (hstep : QuadStep Δ q' q) : quadHeight Δ q' < quadHeight Δ q := by
  have hbdd' : BddAbove {h : ℕ | HasChainOfLength Δ h q'} :=
    ⟨quadPotential Δ q', fun _ hh ↦ chain_length_le_potential hh⟩
  have hbdd : BddAbove {h : ℕ | HasChainOfLength Δ h q} :=
    ⟨quadPotential Δ q, fun _ hh ↦ chain_length_le_potential hh⟩
  have hmem' : quadHeight Δ q' ∈ {h : ℕ | HasChainOfLength Δ h q'} :=
    Nat.sSup_mem ⟨0, .zero q'⟩ hbdd'
  have hmem_succ : quadHeight Δ q' + 1 ∈ {h : ℕ | HasChainOfLength Δ h q} :=
    .succ hcompat' hstep hmem'
  exact Nat.lt_of_succ_le (le_csSup hbdd hmem_succ)

private lemma bound_mono_height {l h₁ h₂ : ℕ} (hl : 1 ≤ l) (hh : h₁ ≤ h₂) :
    (2 ^ h₁ * 6 * l) ^ (2 ^ h₁) ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₂) := by
  have hpow2 : 2 ^ h₁ ≤ 2 ^ h₂ := Nat.pow_le_pow_right (by decide) hh
  have hbase_pos : 1 ≤ 2 ^ h₂ * 6 * l :=
    Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (by decide)) hl
  calc
    (2 ^ h₁ * 6 * l) ^ (2 ^ h₁) ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₁) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right l (Nat.mul_le_mul_right 6 hpow2)) _
    _ ≤ (2 ^ h₂ * 6 * l) ^ (2 ^ h₂) := Nat.pow_le_pow_right hbase_pos hpow2

private lemma fixedCount_update_le {α : Type*} {n : ℕ} (mask : Mask α n) (i : Fin n) (a : α) :
    fixedCount (Function.update mask i (some a)) ≤ fixedCount mask + 1 := by
  classical
  dsimp [fixedCount]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ (Function.update mask i (some a) j).isSome) ⊆
      insert i (Finset.univ.filter fun j : Fin n ↦ (mask j).isSome) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hji : j = i
    · subst hji; exact Finset.mem_insert_self j _
    · rw [mask_update_of_ne mask hji] at hj
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private def progTake {ι α M : Type*} (k : ℕ) (P : MonoidProgram ι α M) : MonoidProgram ι α M :=
  FreeMonoid.ofList (P.toList.take k)

private def progDrop {ι α M : Type*} (k : ℕ) (P : MonoidProgram ι α M) : MonoidProgram ι α M :=
  FreeMonoid.ofList (P.toList.drop k)

private lemma prog_eval_split_at {ι α M : Type*} [Monoid M] (P : MonoidProgram ι α M)
    {i : ℕ} (hi : i < P.toList.length) (x : ι → α) :
    P.eval x = (progTake i P).eval x *
      (P.toList[i]'hi).eval x * (progDrop (i + 1) P).eval x := by
  have hsplit : P.toList = P.toList.take i ++ [P.toList[i]'hi] ++ P.toList.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  dsimp [progTake, progDrop]
  simp only [MonoidProgram.eval_eq_prod]
  conv_lhs => rw [hsplit]
  simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    mul_assoc]

/-- **Lemma 4.6 (`\label{lemma-R}`, Section 4, p. 17)**: let `Δ` be a safe finite set of words over
`α` with `l = maxDeltaLen Δ`, let `M ∈ DA` be a finite monoid, let `mask` be a `Δ`-compatible mask
of length `n`, let `P` be a program over `M` on `Fin n`, and let `u, v ∈ M` be such that
`q = ⟨mask, P, u, v⟩` has height `h = quadHeight Δ q`. Then there exist `t ∈ M` and a
`Δ`-compatible submask `mask'` of `mask` satisfying
`fixedCount mask' ≤ (2 ^ h * 6 * l) ^ (2 ^ h) * max (fixedCount mask) 1`
such that every safe completion `w` of `mask'` satisfies `u * P.eval w * v = t`. -/
theorem lemma_R {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (hDA : IsDA M) {Δ : Finset (List α)} (hsafe : IsSafeDelta Δ) {n : ℕ}
    (q : MaskQuad α M n) (hcompat : IsDeltaCompatible Δ q.mask) :
    let h := quadHeight Δ q
    let l := maxDeltaLen Δ
    ∃ (t : M) (mask' : Mask α n),
      IsSubmask mask' q.mask ∧ IsDeltaCompatible Δ mask' ∧
      fixedCount mask' ≤ (2 ^ h * 6 * l) ^ (2 ^ h) * max (fixedCount q.mask) 1 ∧
      ∀ w : Fin n → α, IsSafeCompletion Δ mask' w →
        q.left * q.prog.eval w * q.right = t := by
  classical
  obtain ⟨u₀_Δ, hu₀_Δ⟩ := hsafe.1
  have hl_pos : 1 ≤ maxDeltaLen Δ :=
    le_trans (Nat.succ_le_of_lt (List.length_pos_iff.mpr (hsafe.2.1 u₀_Δ hu₀_Δ)))
      (Finset.le_sup (f := List.length) hu₀_Δ)
  suffices ∀ H : ℕ, ∀ (q : MaskQuad α M n), quadHeight Δ q = H → IsDeltaCompatible Δ q.mask →
      ∃ (t : M) (mask' : Mask α n),
        IsSubmask mask' q.mask ∧ IsDeltaCompatible Δ mask' ∧
        fixedCount mask' ≤
          (2 ^ H * 6 * maxDeltaLen Δ) ^ (2 ^ H) * max (fixedCount q.mask) 1 ∧
        ∀ w : Fin n → α, IsSafeCompletion Δ mask' w →
          q.left * q.prog.eval w * q.right = t by
    exact this (quadHeight Δ q) q rfl hcompat
  intro H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro q hH hcompat_q
    let u := q.left
    let v := q.right
    let P := q.prog
    let mask := q.mask
    let l := maxDeltaLen Δ
    let BadR (I : Instruction (Fin n) α M) : Prop :=
      ∃ a : α, IsSubmask (Function.update mask I.var (some a)) mask ∧
        IsDeltaCompatible Δ (Function.update mask I.var (some a)) ∧
        LtR u (u * I.select a)
    let BadL (I : Instruction (Fin n) α M) : Prop :=
      ∃ a : α, IsSubmask (Function.update mask I.var (some a)) mask ∧
        IsDeltaCompatible Δ (Function.update mask I.var (some a)) ∧
        LtL v (I.select a * v)
    have hnoBadR_eval : (¬ ∃ i : Fin P.toList.length, BadR (P.toList[i])) →
        ∀ (k : ℕ) (_ : k ≤ P.toList.length) (w : Fin n → α),
          IsSafeCompletion Δ mask w →
            EqR u (u * (progTake k P).eval w) := by
      intro hno k
      induction k with
      | zero =>
        intro _ w _
        dsimp [progTake]
        simp [MonoidProgram.eval_eq_prod, eqR_refl]
      | succ k ihk =>
        intro hk w hw
        have hk_lt : k < P.toList.length := Nat.lt_of_succ_le hk
        have hprev := ihk (Nat.le_of_lt hk_lt) w hw
        let Ik := P.toList[k]'hk_lt
        have hupd := update_isDeltaCompatible_of_isSafeCompletion hsafe hw Ik.var
        have hnotLtR : ¬ LtR u (u * Ik.select (w Ik.var)) := fun hlt ↦
          hno ⟨⟨k, hk_lt⟩, w Ik.var, hupd.1, hupd.2, hlt⟩
        have heqR_step : EqR (u * Ik.select (w Ik.var)) u := by
          have hle := leR_mul_right u (Ik.select (w Ik.var))
          by_contra hneq
          exact hnotLtR ⟨hle, fun hsymm ↦ hneq (eqR_symm hsymm)⟩
        have htake_succ : P.toList.take (k + 1) = P.toList.take k ++ [Ik] :=
          List.take_succ_eq_append_getElem hk_lt
        have heval_succ : (progTake (k + 1) P).eval w =
            (progTake k P).eval w * Ik.select (w Ik.var) := by
          dsimp [progTake]
          simp only [htake_succ, MonoidProgram.eval_eq_prod, List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton]
          rfl
        rw [heval_succ, ← mul_assoc]
        exact eqR_symm (greens_relations_da_R hDA hprev heqR_step)
    have hnoBadL_eval : (¬ ∃ i : Fin P.toList.length, BadL (P.toList[i])) →
        ∀ (k : ℕ) (w : Fin n → α),
          IsSafeCompletion Δ mask w →
            EqL v ((progDrop k P).eval w * v) := by
      intro hno k
      induction hp_rem : P.toList.length - k generalizing k with
      | zero =>
        intro w _
        have hge : P.toList.length ≤ k := by omega
        dsimp [progDrop]
        rw [List.drop_eq_nil_of_le hge]
        simp [MonoidProgram.eval_eq_prod, eqL_refl]
      | succ rem ih_rem =>
        intro w hw
        have hk_lt : k < P.toList.length := by omega
        have hnext : EqL v ((progDrop (k + 1) P).eval w * v) :=
          ih_rem (k + 1) (by omega) w hw
        let Ik := P.toList[k]'hk_lt
        have hupd := update_isDeltaCompatible_of_isSafeCompletion hsafe hw Ik.var
        have hnotLtL : ¬ LtL v (Ik.select (w Ik.var) * v) := fun hlt ↦
          hno ⟨⟨k, hk_lt⟩, w Ik.var, hupd.1, hupd.2, hlt⟩
        have heqL_step : EqL (Ik.select (w Ik.var) * v) v := by
          have hle := leL_mul_left (Ik.select (w Ik.var)) v
          by_contra hneq
          exact hnotLtL ⟨hle, fun hsymm ↦ hneq (eqL_symm hsymm)⟩
        have hdrop_k : P.toList.drop k = Ik :: P.toList.drop (k + 1) :=
          (List.cons_getElem_drop_succ (h := hk_lt)).symm
        have heval_k : (progDrop k P).eval w =
            Ik.select (w Ik.var) * (progDrop (k + 1) P).eval w := by
          dsimp [progDrop]
          simp only [hdrop_k, MonoidProgram.eval_eq_prod, List.map_cons, List.prod_cons]
          rfl
        rw [heval_k, mul_assoc]
        exact eqL_symm (greens_relations_da_L hDA hnext heqL_step)
    -- Case 1: Condition (a) is violated
    by_cases hCase1 : ∃ idx : ℕ, ∃ hlt : idx < P.toList.length, BadR (P.toList[idx]'hlt)
    · let i := Nat.find hCase1
      obtain ⟨hi_lt, a, hsub_m', hcompat_m', hltR_a⟩ := Nat.find_spec hCase1
      have hmin_i : ∀ j < i, ∀ hj : j < P.toList.length, ¬ BadR (P.toList[j]'hj) :=
        fun j hji hj hbad ↦ Nat.find_min hCase1 hji ⟨hj, hbad⟩
      let mask' := Function.update mask (P.toList[i]'hi_lt).var (some a)
      let P' : MonoidProgram (Fin n) α M := progTake i P
      let P'' : MonoidProgram (Fin n) α M := progDrop (i + 1) P
      have heqR_P' : ∀ w : Fin n → α, IsSafeCompletion Δ mask w → EqR u (u * P'.eval w) := by
        intro w hw
        have h1 : ∀ (k : ℕ) (_ : k ≤ i),
            EqR u (u * (progTake k P).eval w) := by
          intro k; induction k with
          | zero => intro _; dsimp [progTake]; simp [MonoidProgram.eval_eq_prod, eqR_refl]
          | succ k ihk =>
            intro hki
            have hk_lt_i : k < i := Nat.lt_of_succ_le hki
            have hk_lt_P : k < P.toList.length := lt_trans hk_lt_i hi_lt
            have hprev := ihk (Nat.le_of_lt hk_lt_i)
            let Ik := P.toList[k]'hk_lt_P
            have hupd := update_isDeltaCompatible_of_isSafeCompletion hsafe hw Ik.var
            have hnotLtR : ¬ LtR u (u * Ik.select (w Ik.var)) := fun hlt ↦
              hmin_i k hk_lt_i hk_lt_P ⟨w Ik.var, hupd.1, hupd.2, hlt⟩
            have heqR_step : EqR (u * Ik.select (w Ik.var)) u := by
              refine ⟨?_, leR_mul_right _ _⟩
              by_contra h2
              exact hnotLtR ⟨leR_mul_right _ _, fun hs ↦ h2 hs.2⟩
            have hts : P.toList.take (k + 1) = P.toList.take k ++ [Ik] :=
              List.take_succ_eq_append_getElem hk_lt_P
            have hev : (progTake (k + 1) P).eval w =
                (progTake k P).eval w * Ik.select (w Ik.var) := by
              dsimp [progTake]
              simp only [hts, MonoidProgram.eval_eq_prod, List.map_append, List.prod_append,
                List.map_singleton, List.prod_singleton]
              rfl
            rw [hev, ← mul_assoc]
            exact eqR_symm (greens_relations_da_R hDA hprev heqR_step)
        exact h1 i le_rfl
      let q₁ : MaskQuad α M n := ⟨mask', P', u, 1⟩
      have hstep₁ : QuadStep Δ q₁ q := by
        refine ⟨hsub_m', Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, fun w hw' ↦ ?_⟩))⟩
        · dsimp [IsPrefixProg, q₁, P', progTake]
          rw [FreeMonoid.toList_ofList]
          exact List.take_prefix i P.toList
        · have hw : IsSafeCompletion Δ mask w := isSafeCompletion_of_submask hsub_m' hw'
          have hwa : w (P.toList[i]'hi_lt).var = a :=
            isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
          have huP' : EqR u (u * P'.eval w) := heqR_P' w hw
          have hltR_step : LtR (u * P'.eval w) (u * P'.eval w * (P.toList[i]'hi_lt).select a) := by
            refine ⟨leR_mul_right _ _, fun hEq ↦ hltR_a.2 ?_⟩
            have h1 : EqR ((u * P'.eval w) * (P.toList[i]'hi_lt).select a) (u * P'.eval w) :=
              eqR_symm hEq
            have h2 := greens_relations_da_R hDA (eqR_symm huP') h1
            exact eqR_symm (eqR_trans h2 (eqR_symm huP'))
          have hsplit := prog_eval_split_at P hi_lt w
          change LtJ (u * P'.eval w * 1) (u * P.eval w * v)
          rw [mul_one, hsplit]
          dsimp [Instruction.eval]
          rw [hwa]
          have hleR_end : LeR (u * P'.eval w * (P.toList[i]'hi_lt).select a)
              (u * (P'.eval w * (P.toList[i]'hi_lt).select a * P''.eval w) * v) :=
            ⟨P''.eval w * v, by simp [mul_assoc]⟩
          exact ltJ_of_ltR_of_leR hltR_step hleR_end
      have hH₁_lt : quadHeight Δ q₁ < H := hH ▸ quadHeight_lt_of_quadStep hcompat_m' hstep₁
      obtain ⟨t₁, mask₁, hsub₁, hcompat₁, hcnt₁, heval₁⟩ :=
        ih (quadHeight Δ q₁) hH₁_lt q₁ rfl hcompat_m'
      rcases hcompat₁ with ⟨w₁_wit, hw₁_comp, hw₁_star⟩
      have hw₁_safe : IsSafeCompletion Δ mask₁ w₁_wit :=
        ⟨w₁_wit, hw₁_comp, hw₁_star, fun _ _ ↦ rfl⟩
      have ht₁_eq : u * P'.eval w₁_wit = t₁ := by
        simpa only [q₁, mul_one] using heval₁ w₁_wit hw₁_safe
      have hu_t₁ : EqR u t₁ := ht₁_eq ▸ heqR_P' w₁_wit
        (isSafeCompletion_of_submask (fun j b h ↦ hsub₁ j b (hsub_m' j b h)) hw₁_safe)
      let fa := (P.toList[i]'hi_lt).select a
      have hltR_t₁ : LtR u (t₁ * fa) := by
        refine ⟨leR_trans hu_t₁.1 (leR_mul_right t₁ fa), fun hEq ↦ hltR_a.2 ?_⟩
        have h1 : EqR (t₁ * fa) t₁ := eqR_trans (eqR_symm hEq) hu_t₁
        exact eqR_symm (eqR_trans (greens_relations_da_R hDA (eqR_symm hu_t₁) h1) (eqR_symm hu_t₁))
      let q₂ : MaskQuad α M n := ⟨mask₁, P'', t₁ * fa, v⟩
      have hsub₁_mask : IsSubmask mask₁ mask := fun j b h ↦ hsub₁ j b (hsub_m' j b h)
      have hstep₂ : QuadStep Δ q₂ q := by
        refine ⟨hsub₁_mask, Or.inl ⟨hltR_t₁, rfl, ?_, fun w hw₁ ↦ ?_⟩⟩
        · dsimp [IsSuffixProg, q₂, P'', progDrop]
          rw [FreeMonoid.toList_ofList]
          exact List.drop_suffix (i + 1) P.toList
        · have hw' : IsSafeCompletion Δ mask' w := isSafeCompletion_of_submask hsub₁ hw₁
          have hwa : w (P.toList[i]'hi_lt).var = a :=
            isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
          have huP'_w : u * P'.eval w = t₁ := by simpa only [q₁, mul_one] using heval₁ w hw₁
          change t₁ * fa * P''.eval w * v = u * P.eval w * v
          rw [prog_eval_split_at P hi_lt w]
          change t₁ * fa * P''.eval w * v =
            u * (P'.eval w * (P.toList[i]'hi_lt).eval w * P''.eval w) * v
          dsimp [Instruction.eval, fa]
          rw [hwa, ← huP'_w]
          simp only [mul_assoc]
      have hcompat₁' : IsDeltaCompatible Δ mask₁ := ⟨w₁_wit, hw₁_comp, hw₁_star⟩
      have hH₂_lt : quadHeight Δ q₂ < H := hH ▸ quadHeight_lt_of_quadStep hcompat₁' hstep₂
      obtain ⟨t, mask₂, hsub₂, hcompat₂, hcnt₂, heval₂⟩ :=
        ih (quadHeight Δ q₂) hH₂_lt q₂ rfl hcompat₁'
      refine ⟨t, mask₂, fun j b h ↦ hsub₂ j b (hsub₁_mask j b h), hcompat₂, ?_, fun w hw₂ ↦ ?_⟩
      · have hH_pos : 1 ≤ H := by omega
        let B := (2 ^ (H - 1) * 6 * l) ^ (2 ^ (H - 1))
        have hB_pos : 1 ≤ B :=
          Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (by decide)) hl_pos)
        have h1_le : (2 ^ quadHeight Δ q₁ * 6 * l) ^ (2 ^ quadHeight Δ q₁) ≤ B :=
          bound_mono_height hl_pos (by omega)
        have h2_le : (2 ^ quadHeight Δ q₂ * 6 * l) ^ (2 ^ quadHeight Δ q₂) ≤ B :=
          bound_mono_height hl_pos (by omega)
        have hm'_le : max (fixedCount mask') 1 ≤ fixedCount mask + 1 := by
          have := fixedCount_update_le mask (P.toList[i]'hi_lt).var a
          dsimp [mask']; omega
        have hm₁_le : max (fixedCount mask₁) 1 ≤ B * (fixedCount mask + 1) := by
          have hc1 : fixedCount mask₁ ≤ B * max (fixedCount mask') 1 :=
            hcnt₁.trans (Nat.mul_le_mul_right _ h1_le)
          have hc1' : fixedCount mask₁ ≤ B * (fixedCount mask + 1) :=
            hc1.trans (Nat.mul_le_mul_left B hm'_le)
          have hBp : 1 ≤ B * (fixedCount mask + 1) := Nat.mul_pos hB_pos (Nat.succ_pos _)
          exact max_le hc1' hBp
        have hc2 : fixedCount mask₂ ≤ B * (B * (fixedCount mask + 1)) :=
          (hcnt₂.trans (Nat.mul_le_mul_right _ h2_le)).trans (Nat.mul_le_mul_left B hm₁_le)
        have hplus_le : fixedCount mask + 1 ≤ 2 * max (fixedCount mask) 1 := by omega
        have hpow_2 : 2 ≤ 2 ^ (2 ^ H) := by
          have h2H_pos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
          calc
            2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (2 ^ H) := Nat.pow_le_pow_right (by decide) h2H_pos
        have hBB : B * B * (2 ^ (2 ^ H)) = (2 ^ H * 6 * l) ^ (2 ^ H) := by
          dsimp [B]
          have h2H_split : 2 ^ H = 2 ^ (H - 1) + 2 ^ (H - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hH_pos, pow_succ, Nat.mul_two]
          have hbase_split : 2 ^ H * 6 * l = 2 * (2 ^ (H - 1) * 6 * l) := by
            conv_lhs => rw [← Nat.sub_add_cancel hH_pos, pow_succ]
            ring
          rw [hbase_split, Nat.mul_pow 2 (2 ^ (H - 1) * 6 * l) (2 ^ H), h2H_split, pow_add]
          ring
        calc
          fixedCount mask₂ ≤ B * B * (fixedCount mask + 1) := by
            simpa [Nat.mul_assoc] using hc2
          _ ≤ B * B * (2 * max (fixedCount mask) 1) :=
            Nat.mul_le_mul_left _ hplus_le
          _ = (B * B * 2) * max (fixedCount mask) 1 := by ring
          _ ≤ (B * B * 2 ^ (2 ^ H)) * max (fixedCount mask) 1 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_2)
          _ = (2 ^ H * 6 * l) ^ (2 ^ H) * max (fixedCount mask) 1 := by rw [hBB]
      · have hw₁ : IsSafeCompletion Δ mask₁ w := isSafeCompletion_of_submask hsub₂ hw₂
        have hw' : IsSafeCompletion Δ mask' w := isSafeCompletion_of_submask hsub₁ hw₁
        have hwa : w (P.toList[i]'hi_lt).var = a :=
          isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
        have huP'_w : u * P'.eval w = t₁ := by simpa only [q₁, mul_one] using heval₁ w hw₁
        change u * P.eval w * v = t
        rw [prog_eval_split_at P hi_lt w]
        change u * (P'.eval w * (P.toList[i]'hi_lt).eval w * P''.eval w) * v = t
        dsimp [Instruction.eval]
        have hassoc : u * (P'.eval w * (P.toList[i]'hi_lt).select a * P''.eval w) * v =
            (u * P'.eval w) * fa * P''.eval w * v := by simp [fa, mul_assoc]
        rw [hwa, hassoc, huP'_w]
        exact heval₂ w hw₂
    · have hnoBadR : ¬ ∃ i : Fin P.toList.length, BadR (P.toList[i]) :=
        fun ⟨⟨idx, hlt⟩, hbad⟩ ↦ hCase1 ⟨idx, hlt, hbad⟩
      -- Case 2: Condition (a) holds, Condition (b) is violated (`LtR u (u * v)`)
      by_cases hCase2 : LtR u (u * v)
      · let q₁ : MaskQuad α M n := ⟨mask, P, u, 1⟩
        have hstep₁ : QuadStep Δ q₁ q := by
          refine ⟨fun j b h ↦ h, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, fun w hw ↦ ?_⟩))⟩
          · dsimp [IsPrefixProg, q₁]
            exact List.prefix_refl P.toList
          · have htake_all := hnoBadR_eval hnoBadR P.toList.length le_rfl w hw
            dsimp [progTake] at htake_all
            rw [List.take_length, FreeMonoid.ofList_toList] at htake_all
            have hltR_w : LtR (u * P.eval w) (u * P.eval w * v) := by
              refine ⟨leR_mul_right _ _, fun hEq ↦ hCase2.2 ?_⟩
              have h1 := greens_relations_da_R hDA (eqR_symm htake_all) (eqR_symm hEq)
              exact eqR_symm (eqR_trans h1 (eqR_symm htake_all))
            change LtJ (u * P.eval w * 1) (u * P.eval w * v)
            rw [mul_one]
            exact ltJ_of_ltR_of_leR hltR_w (leR_refl _)
        have hH₁_lt : quadHeight Δ q₁ < H := hH ▸ quadHeight_lt_of_quadStep hcompat_q hstep₁
        obtain ⟨t₁, mask', hsub', hcompat', hcnt', heval'⟩ :=
          ih (quadHeight Δ q₁) hH₁_lt q₁ rfl hcompat_q
        refine ⟨t₁ * v, mask', hsub', hcompat', ?_, fun w hw' ↦ ?_⟩
        · exact hcnt'.trans (Nat.mul_le_mul_right _
            (bound_mono_height hl_pos (Nat.le_of_lt hH₁_lt)))
        · have h1 : u * P.eval w * 1 = t₁ := heval' w hw'
          rw [mul_one] at h1
          rw [h1]
      · -- Case 3: Condition (c) is violated (take the largest index `i` with `BadL`)
        by_cases hCase3_rev : ∃ r : ℕ, ∃ hr : r < P.toList.length,
            BadL (P.toList[P.toList.length - 1 - r]'(by omega))
        · let r₀ := Nat.find hCase3_rev
          obtain ⟨hr₀_lt, a, hsub_m', hcompat_m', hltL_a⟩ := Nat.find_spec hCase3_rev
          let i := P.toList.length - 1 - r₀
          have hi_lt : i < P.toList.length := by omega
          have hmax_i : ∀ j, i < j → ∀ hj : j < P.toList.length, ¬ BadL (P.toList[j]'hj) := by
            intro j hji hj hbad
            have hr_j : P.toList.length - 1 - j < r₀ := by omega
            have hidx_eq : P.toList.length - 1 - (P.toList.length - 1 - j) = j := by omega
            exact Nat.find_min hCase3_rev hr_j ⟨by omega, by simpa only [hidx_eq] using hbad⟩
          let mask' := Function.update mask (P.toList[i]'hi_lt).var (some a)
          let P' : MonoidProgram (Fin n) α M := progTake i P
          let P'' : MonoidProgram (Fin n) α M := progDrop (i + 1) P
          have heqL_P'' : ∀ w : Fin n → α, IsSafeCompletion Δ mask w →
              EqL v (P''.eval w * v) := by
            intro w hw
            have h1 : ∀ (k : ℕ), i < k →
                EqL v ((progDrop k P).eval w * v) := by
              intro k
              induction hp_rem : P.toList.length - k generalizing k with
              | zero =>
                intro _
                dsimp [progDrop]
                rw [List.drop_eq_nil_of_le (by omega)]
                simp [MonoidProgram.eval_eq_prod, eqL_refl]
              | succ rem ih_rem =>
                intro hik
                have hk_lt : k < P.toList.length := by omega
                have hnext : EqL v ((progDrop (k + 1) P).eval w * v) :=
                  ih_rem (k + 1) (by omega) (Nat.lt_succ_of_lt hik)
                let Ik := P.toList[k]'hk_lt
                have hupd := update_isDeltaCompatible_of_isSafeCompletion hsafe hw Ik.var
                have hnotLtL : ¬ LtL v (Ik.select (w Ik.var) * v) := fun hlt ↦
                  hmax_i k hik hk_lt ⟨w Ik.var, hupd.1, hupd.2, hlt⟩
                have heqL_step : EqL (Ik.select (w Ik.var) * v) v := by
                  refine ⟨?_, leL_mul_left _ _⟩
                  by_contra h2
                  exact hnotLtL ⟨leL_mul_left _ _, fun hs ↦ h2 hs.2⟩
                have hdrop_k : P.toList.drop k = Ik :: P.toList.drop (k + 1) :=
                  (List.cons_getElem_drop_succ (h := hk_lt)).symm
                have hev : (progDrop k P).eval w =
                    Ik.select (w Ik.var) * (progDrop (k + 1) P).eval w := by
                  dsimp [progDrop]
                  simp only [hdrop_k, MonoidProgram.eval_eq_prod, List.map_cons, List.prod_cons]
                  rfl
                rw [hev, mul_assoc]
                exact eqL_symm (greens_relations_da_L hDA hnext heqL_step)
            exact h1 (i + 1) (Nat.lt_succ_self i)
          let fa := (P.toList[i]'hi_lt).select a
          let q₁ : MaskQuad α M n := ⟨mask', P'', 1, v⟩
          have hstep₁ : QuadStep Δ q₁ q := by
            refine ⟨hsub_m', Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, fun w hw' ↦ ?_⟩))⟩
            · dsimp [IsSuffixProg, q₁, P'', progDrop]
              rw [FreeMonoid.toList_ofList]
              exact List.drop_suffix (i + 1) P.toList
            · have hw : IsSafeCompletion Δ mask w := isSafeCompletion_of_submask hsub_m' hw'
              have hwa : w (P.toList[i]'hi_lt).var = a :=
                isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
              have hvP'' : EqL v (P''.eval w * v) := heqL_P'' w hw
              have hltL_step : LtL (P''.eval w * v) (fa * (P''.eval w * v)) := by
                refine ⟨leL_mul_left _ _, fun hEq ↦ hltL_a.2 ?_⟩
                have h1 : EqL (fa * (P''.eval w * v)) (P''.eval w * v) := eqL_symm hEq
                have h2 := greens_relations_da_L hDA (eqL_symm hvP'') h1
                exact eqL_symm (eqL_trans h2 (eqL_symm hvP''))
              change LtJ (1 * P''.eval w * v) (u * P.eval w * v)
              rw [one_mul, prog_eval_split_at P hi_lt w]
              dsimp [Instruction.eval, fa]
              rw [hwa]
              have hleL_end : LeL (fa * (P''.eval w * v))
                  (u * (P'.eval w * fa * P''.eval w) * v) :=
                ⟨u * P'.eval w, by simp [mul_assoc]⟩
              exact ltJ_of_ltL_of_leL hltL_step hleL_end
          have hH₁_lt : quadHeight Δ q₁ < H := hH ▸ quadHeight_lt_of_quadStep hcompat_m' hstep₁
          obtain ⟨t₁, mask₁, hsub₁, hcompat₁, hcnt₁, heval₁⟩ :=
            ih (quadHeight Δ q₁) hH₁_lt q₁ rfl hcompat_m'
          rcases hcompat₁ with ⟨w₁_wit, hw₁_comp, hw₁_star⟩
          have hw₁_safe : IsSafeCompletion Δ mask₁ w₁_wit :=
            ⟨w₁_wit, hw₁_comp, hw₁_star, fun _ _ ↦ rfl⟩
          have ht₁_eq : P''.eval w₁_wit * v = t₁ := by
            simpa only [q₁, one_mul] using heval₁ w₁_wit hw₁_safe
          have hv_t₁ : EqL v t₁ := ht₁_eq ▸ heqL_P'' w₁_wit
            (isSafeCompletion_of_submask (fun j b h ↦ hsub₁ j b (hsub_m' j b h)) hw₁_safe)
          have hltL_t₁ : LtL v (fa * t₁) := by
            refine ⟨leL_trans hv_t₁.1 (leL_mul_left fa t₁), fun hEq ↦ hltL_a.2 ?_⟩
            have h1 : EqL (fa * t₁) t₁ := eqL_trans (eqL_symm hEq) hv_t₁
            exact eqL_symm (eqL_trans (greens_relations_da_L hDA (eqL_symm hv_t₁) h1)
              (eqL_symm hv_t₁))
          let q₂ : MaskQuad α M n := ⟨mask₁, P', u, fa * t₁⟩
          have hsub₁_mask : IsSubmask mask₁ mask := fun j b h ↦ hsub₁ j b (hsub_m' j b h)
          have hstep₂ : QuadStep Δ q₂ q := by
            refine ⟨hsub₁_mask, Or.inr (Or.inl ⟨hltL_t₁, rfl, ?_, fun w hw₁ ↦ ?_⟩)⟩
            · dsimp [IsPrefixProg, q₂, P', progTake]
              rw [FreeMonoid.toList_ofList]
              exact List.take_prefix i P.toList
            · have hw' : IsSafeCompletion Δ mask' w := isSafeCompletion_of_submask hsub₁ hw₁
              have hwa : w (P.toList[i]'hi_lt).var = a :=
                isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
              have hP''v_w : P''.eval w * v = t₁ := by
                simpa only [q₁, one_mul] using heval₁ w hw₁
              change u * P'.eval w * (fa * t₁) = u * P.eval w * v
              rw [prog_eval_split_at P hi_lt w]
              change u * P'.eval w * (fa * t₁) =
                u * (P'.eval w * (P.toList[i]'hi_lt).eval w * P''.eval w) * v
              dsimp [Instruction.eval, fa]
              rw [hwa, ← hP''v_w]
              simp only [mul_assoc]
          have hcompat₁' : IsDeltaCompatible Δ mask₁ := ⟨w₁_wit, hw₁_comp, hw₁_star⟩
          have hH₂_lt : quadHeight Δ q₂ < H := hH ▸ quadHeight_lt_of_quadStep hcompat₁' hstep₂
          obtain ⟨t, mask₂, hsub₂, hcompat₂, hcnt₂, heval₂⟩ :=
            ih (quadHeight Δ q₂) hH₂_lt q₂ rfl hcompat₁'
          refine ⟨t, mask₂, fun j b h ↦ hsub₂ j b (hsub₁_mask j b h), hcompat₂, ?_,
              fun w hw₂ ↦ ?_⟩
          · have hH_pos : 1 ≤ H := by omega
            let B := (2 ^ (H - 1) * 6 * l) ^ (2 ^ (H - 1))
            have hB_pos : 1 ≤ B :=
              Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (by decide)) hl_pos)
            have h1_le : (2 ^ quadHeight Δ q₁ * 6 * l) ^ (2 ^ quadHeight Δ q₁) ≤ B :=
              bound_mono_height hl_pos (by omega)
            have h2_le : (2 ^ quadHeight Δ q₂ * 6 * l) ^ (2 ^ quadHeight Δ q₂) ≤ B :=
              bound_mono_height hl_pos (by omega)
            have hm'_le : max (fixedCount mask') 1 ≤ fixedCount mask + 1 := by
              have := fixedCount_update_le mask (P.toList[i]'hi_lt).var a
              dsimp [mask']; omega
            have hm₁_le : max (fixedCount mask₁) 1 ≤ B * (fixedCount mask + 1) := by
              have hc1 : fixedCount mask₁ ≤ B * max (fixedCount mask') 1 :=
                hcnt₁.trans (Nat.mul_le_mul_right _ h1_le)
              have hc1' : fixedCount mask₁ ≤ B * (fixedCount mask + 1) :=
                hc1.trans (Nat.mul_le_mul_left B hm'_le)
              have hBp : 1 ≤ B * (fixedCount mask + 1) := Nat.mul_pos hB_pos (Nat.succ_pos _)
              exact max_le hc1' hBp
            have hc2 : fixedCount mask₂ ≤ B * (B * (fixedCount mask + 1)) :=
              (hcnt₂.trans (Nat.mul_le_mul_right _ h2_le)).trans (Nat.mul_le_mul_left B hm₁_le)
            have hplus_le : fixedCount mask + 1 ≤ 2 * max (fixedCount mask) 1 := by omega
            have hpow_2 : 2 ≤ 2 ^ (2 ^ H) := by
              have h2H_pos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
              calc
                2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (2 ^ H) := Nat.pow_le_pow_right (by decide) h2H_pos
            have hBB : B * B * (2 ^ (2 ^ H)) = (2 ^ H * 6 * l) ^ (2 ^ H) := by
              dsimp [B]
              have h2H_split : 2 ^ H = 2 ^ (H - 1) + 2 ^ (H - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hH_pos, pow_succ, Nat.mul_two]
              have hbase_split : 2 ^ H * 6 * l = 2 * (2 ^ (H - 1) * 6 * l) := by
                conv_lhs => rw [← Nat.sub_add_cancel hH_pos, pow_succ]
                ring
              rw [hbase_split, Nat.mul_pow 2 (2 ^ (H - 1) * 6 * l) (2 ^ H), h2H_split, pow_add]
              ring
            calc
              fixedCount mask₂ ≤ B * B * (fixedCount mask + 1) := by
                simpa [Nat.mul_assoc] using hc2
              _ ≤ B * B * (2 * max (fixedCount mask) 1) :=
                Nat.mul_le_mul_left _ hplus_le
              _ = (B * B * 2) * max (fixedCount mask) 1 := by ring
              _ ≤ (B * B * 2 ^ (2 ^ H)) * max (fixedCount mask) 1 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_2)
              _ = (2 ^ H * 6 * l) ^ (2 ^ H) * max (fixedCount mask) 1 := by rw [hBB]
          · have hw₁ : IsSafeCompletion Δ mask₁ w := isSafeCompletion_of_submask hsub₂ hw₂
            have hw' : IsSafeCompletion Δ mask' w := isSafeCompletion_of_submask hsub₁ hw₁
            have hwa : w (P.toList[i]'hi_lt).var = a :=
              isCompletion_of_isSafeCompletion hw' _ a (mask_update_self mask _ _)
            have hP''v_w : P''.eval w * v = t₁ := by
              simpa only [q₁, one_mul] using heval₁ w hw₁
            change u * P.eval w * v = t
            rw [prog_eval_split_at P hi_lt w]
            change u * (P'.eval w * (P.toList[i]'hi_lt).eval w * P''.eval w) * v = t
            dsimp [Instruction.eval]
            rw [hwa]
            have hassoc : u * (P'.eval w * fa * P''.eval w) * v =
                u * P'.eval w * (fa * (P''.eval w * v)) := by simp [mul_assoc]
            rw [hassoc, hP''v_w]
            exact heval₂ w hw₂
        · have hnoBadL : ¬ ∃ i : Fin P.toList.length, BadL (P.toList[i]) := by
            rintro ⟨⟨idx, hlt⟩, hbad⟩
            simp only [Fin.getElem_fin] at hbad
            have hr : P.toList.length - 1 - idx < P.toList.length := by omega
            have hidx_eq : P.toList.length - 1 - (P.toList.length - 1 - idx) = idx := by omega
            exact hCase3_rev ⟨P.toList.length - 1 - idx, hr, by simpa only [hidx_eq] using hbad⟩
          -- Case 4: Condition (c) holds, Condition (d) is violated (`LtL v (u * v)`)
          by_cases hCase4 : LtL v (u * v)
          · let q₁ : MaskQuad α M n := ⟨mask, P, 1, v⟩
            have hstep₁ : QuadStep Δ q₁ q := by
              refine ⟨fun j b h ↦ h, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, fun w hw ↦ ?_⟩))⟩
              · dsimp [IsSuffixProg, q₁]
                exact List.suffix_refl P.toList
              · have hdrop_all := hnoBadL_eval hnoBadL 0 w hw
                dsimp [progDrop] at hdrop_all
                rw [List.drop_zero, FreeMonoid.ofList_toList] at hdrop_all
                have hltL_w : LtL (P.eval w * v) (u * (P.eval w * v)) := by
                  refine ⟨leL_mul_left _ _, fun hEq ↦ hCase4.2 ?_⟩
                  have h1 := greens_relations_da_L hDA (eqL_symm hdrop_all) (eqL_symm hEq)
                  exact eqL_symm (eqL_trans h1 (eqL_symm hdrop_all))
                change LtJ (1 * P.eval w * v) (u * P.eval w * v)
                rw [one_mul, mul_assoc u (P.eval w) v]
                exact ltJ_of_ltL_of_leL hltL_w (leL_refl _)
            have hH₁_lt : quadHeight Δ q₁ < H := hH ▸ quadHeight_lt_of_quadStep hcompat_q hstep₁
            obtain ⟨t₁, mask', hsub', hcompat', hcnt', heval'⟩ :=
              ih (quadHeight Δ q₁) hH₁_lt q₁ rfl hcompat_q
            refine ⟨u * t₁, mask', hsub', hcompat', ?_, fun w hw' ↦ ?_⟩
            · exact hcnt'.trans (Nat.mul_le_mul_right _
                (bound_mono_height hl_pos (Nat.le_of_lt hH₁_lt)))
            · have h1 : 1 * P.eval w * v = t₁ := heval' w hw'
              rw [one_mul] at h1
              rw [mul_assoc u (P.eval w) v, h1]
          · -- Case 5: Conditions (a), (b), (c), and (d) all hold
            have heqR_uv : EqR (u * v) u := by
              refine ⟨?_, leR_mul_right u v⟩
              by_contra h2
              exact hCase2 ⟨leR_mul_right u v, fun hs ↦ h2 hs.2⟩
            have heqL_uv : EqL (u * v) v := by
              refine ⟨?_, leL_mul_left u v⟩
              by_contra h2
              exact hCase4 ⟨leL_mul_left u v, fun hs ↦ h2 hs.2⟩
            have hR_all : ∀ w : Fin n → α, IsSafeCompletion Δ mask w →
                EqR (u * P.eval w * v) u := fun w hw ↦ by
              have hP := hnoBadR_eval hnoBadR P.toList.length le_rfl w hw
              dsimp [progTake] at hP
              rw [List.take_length, FreeMonoid.ofList_toList] at hP
              exact greens_relations_da_R hDA hP heqR_uv
            have hL_all : ∀ w : Fin n → α, IsSafeCompletion Δ mask w →
                EqL (u * P.eval w * v) v := fun w hw ↦ by
              have hP := hnoBadL_eval hnoBadL 0 w hw
              dsimp [progDrop] at hP
              rw [List.drop_zero, FreeMonoid.ofList_toList] at hP
              rw [mul_assoc]
              exact greens_relations_da_L hDA hP heqL_uv
            rcases hcompat_q with ⟨w₀, hw₀_comp, hw₀_star⟩
            let mask' : Mask α n := fun i ↦
              if IsDangerous Δ mask i then some (w₀ i) else none
            let t := u * P.eval w₀ * v
            have hsub' : IsSubmask mask' mask := fun i a hmi ↦ by
              have hsome : (mask i).isSome := by rw [hmi]; rfl
              have hd := isDangerous_of_isSome Δ mask hsome
              dsimp [mask']
              simp [hd, hw₀_comp i a hmi]
            have hcompat' : IsDeltaCompatible Δ mask' := by
              refine ⟨w₀, fun i a hmi' ↦ ?_, hw₀_star⟩
              dsimp [mask'] at hmi'
              by_cases hd : IsDangerous Δ mask i
              · simp only [hd, ↓reduceIte, Option.some.injEq] at hmi'
                exact hmi'
              · simp only [hd, ↓reduceIte, reduceCtorEq] at hmi'
            refine ⟨t, mask', hsub', hcompat', ?_, fun w hw' ↦ ?_⟩
            · have hfc_eq : fixedCount mask' =
                  (Finset.univ.filter (IsDangerous Δ mask)).card := by
                dsimp [fixedCount]
                congr 1
                ext i
                by_cases hd : IsDangerous Δ mask i <;> simp [mask', hd]
              rw [hfc_eq]
              have hdang_le := card_dangerous_le Δ hsafe.1 hsafe.2.1 mask
              have h0_eq : 6 * l = (2 ^ 0 * 6 * l) ^ (2 ^ 0) := by simp
              calc
                (Finset.univ.filter (IsDangerous Δ mask)).card ≤
                    6 * l * max (fixedCount mask) 1 := hdang_le
                _ = (2 ^ 0 * 6 * l) ^ (2 ^ 0) * max (fixedCount mask) 1 := by rw [← h0_eq]
                _ ≤ (2 ^ H * 6 * l) ^ (2 ^ H) * max (fixedCount mask) 1 :=
                  Nat.mul_le_mul_right _ (bound_mono_height hl_pos (Nat.zero_le H))
            · have hw_comp' : IsCompletion w mask' := isCompletion_of_isSafeCompletion hw'
              have hw_safe : IsSafeCompletion Δ mask w := by
                refine ⟨w₀, hw₀_comp, hw₀_star, fun i hd ↦ ?_⟩
                have hm' : mask' i = some (w₀ i) := by dsimp [mask']; simp [hd]
                exact hw_comp' i (w₀ i) hm'
              have hw₀_safe : IsSafeCompletion Δ mask w₀ :=
                ⟨w₀, hw₀_comp, hw₀_star, fun _ _ ↦ rfl⟩
              have hEqR_wt : EqR (u * P.eval w * v) t :=
                eqR_trans (hR_all w hw_safe) (eqR_symm (hR_all w₀ hw₀_safe))
              have hEqL_wt : EqL (u * P.eval w * v) t :=
                eqL_trans (hL_all w hw_safe) (eqL_symm (hL_all w₀ hw₀_safe))
              exact eq_of_eqH_of_isAperiodic hDA.isAperiodic ⟨hEqR_wt, hEqL_wt⟩

end Papers.arxiv_2101_07495
