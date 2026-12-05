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

public import Papers.arxiv_2101_07495.DelayWreath
public import Papers.arxiv_2101_07495.MaskLowerBound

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
# Parametrization `DA_k` via Strongly Unambiguous Monomials (`arXiv:2101.07495`, Section 5.1)

Under standard Lean axioms, this module formalizes the hierarchy `SUM_k`, `SUL_k`, and `DA_k`
from Section 5.1 of Grosshans–Mckenzie–Segoufin (`arXiv:2101.07495`):

* Word alphabets `wordAlphabet`, subalphabet Kleene stars `starSetLang`, marked concatenations
  `markedConcat` (`L₁ a L₂`), strongly unambiguous monomials `IsSUM` (`SUM_k`), unions of `SUM_k`
  languages `IsUnionOfSUM`, Boolean combinations `IsSUL` (`SUL_k`), and the monoid varieties
  `daParamVariety k` (`DA_k`).
* **Lemma 5.1 (`\label{lem:SUP_k_closure_quotients}`)**: `lemma_sup_k_closure_quotients`, proving
  that left and right quotients of any language in `SUM_k` are unions of languages in `SUM_k`.
* **Lemma 5.2**: `lemma_sup_k_closure_preimage`, proving that preimages under free-monoid morphisms
  of any language in `SUM_k` are unions of languages in `SUM_k`.
* Eilenberg characterization `mem_varietyLang_daParamVariety_iff`: over any finite alphabet `α`,
  `L ∈ VarietyLang α (daParamVariety k) ↔ IsSUL α k L`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

/-! ### 1. First/Last Occurrence Splits and Strongly Unambiguous Monomials (`SUM_k`) -/

/-- The set of letters `alph(u)` appearing in a word `u : List α` (Section 5.1, p. 19). -/
@[expose]
def wordAlphabet {α : Type*} (u : List α) : Set α :=
  {a | a ∈ u}

/-- Subalphabet Kleene star `A* ⊆ List α` for `A : Set α` (Section 5, p. 19). -/
@[expose]
def starSetLang {α : Type} (A : Set α) : _root_.Language α :=
  {w : List α | ∀ x ∈ w, x ∈ A}

/-- Marked concatenation `L₁ a L₂` of two languages around a letter `a : α` (Section 5, p. 19). -/
@[expose]
def markedConcat {α : Type} (L₁ : _root_.Language α) (a : α) (L₂ : _root_.Language α) :
    _root_.Language α :=
  {w : List α | ∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂}

theorem markedConcat_eq_mul {α : Type} (L₁ : _root_.Language α) (a : α) (L₂ : _root_.Language α) :
    markedConcat L₁ a L₂ = L₁ * ({[a]} : _root_.Language α) * L₂ := by
  ext w
  change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, w = u₁ ++ [a] ++ u₂) ↔
    w ∈ (L₁ * ({[a]} : _root_.Language α)) * L₂
  simp only [_root_.Language.mem_mul]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨u₁ ++ [a], ⟨u₁, hu₁, [a], rfl, rfl⟩, u₂, hu₂, rfl⟩
  · rintro ⟨_, ⟨u₁, hu₁, _, rfl, rfl⟩, u₂, hu₂, hEq⟩
    exact ⟨u₁, hu₁, u₂, hu₂, hEq.symm⟩

theorem first_split_of_mem {α : Type*} (P : α → Prop) :
    ∀ {w : List α}, (∃ x ∈ w, P x) →
      ∃ (w₁ : List α) (a : α) (w₂ : List α), w = w₁ ++ [a] ++ w₂ ∧ P a ∧ ∀ x ∈ w₁, ¬ P x
  | [], ⟨_, hx, _⟩ => by cases hx
  | c :: rest, h => by
    classical
    by_cases hc : P c
    · exact ⟨[], c, rest, rfl, hc, fun _ hx ↦ by cases hx⟩
    · have hrest : ∃ x ∈ rest, P x := by
        rcases h with ⟨x, hx, hPx⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hPx hc
        · exact ⟨x, hmem, hPx⟩
      obtain ⟨w₁, a, w₂, hEq, ha, hno⟩ := first_split_of_mem P hrest
      refine ⟨c :: w₁, a, w₂, by simp [hEq], ha, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hc
      · exact hno x hmem

theorem first_split_unique {α : Type*} (P : α → Prop) :
    ∀ {u₁ v₁ : List α} {a b : α} {u₂ v₂ : List α},
      u₁ ++ [a] ++ u₂ = v₁ ++ [b] ++ v₂ → P a → P b →
      (∀ x ∈ u₁, ¬ P x) → (∀ x ∈ v₁, ¬ P x) →
      u₁ = v₁ ∧ a = b ∧ u₂ = v₂
  | [], [], a, b, u₂, v₂, hEq, _, _, _, _ => by
    simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hEq
    exact ⟨rfl, hEq.1, hEq.2⟩
  | [], d :: v₁, a, b, u₂, v₂, hEq, ha, _, _, hnov => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
    exact absurd (hEq.1 ▸ ha) (hnov d List.mem_cons_self)
  | c :: u₁, [], a, b, u₂, v₂, hEq, _, hb, hnou, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
    exact absurd (hEq.1.symm ▸ hb) (hnou c List.mem_cons_self)
  | c :: u₁, d :: v₁, a, b, u₂, v₂, hEq, ha, hb, hnou, hnov => by
    simp only [List.cons_append, List.cons.injEq] at hEq
    obtain ⟨rfl, hrest⟩ := hEq
    have ih := first_split_unique P hrest ha hb
      (fun x hx ↦ hnou x (List.mem_cons_of_mem c hx))
      (fun x hx ↦ hnov x (List.mem_cons_of_mem c hx))
    exact ⟨congrArg (c :: ·) ih.1, ih.2.1, ih.2.2⟩

theorem last_split_of_mem {α : Type*} (P : α → Prop) {w : List α} (h : ∃ x ∈ w, P x) :
    ∃ (w₁ : List α) (a : α) (w₂ : List α), w = w₁ ++ [a] ++ w₂ ∧ P a ∧ ∀ x ∈ w₂, ¬ P x := by
  rcases h with ⟨x, hx, hPx⟩
  obtain ⟨r₁, a, r₂, hrEq, ha, hno⟩ :=
    first_split_of_mem P ⟨x, List.mem_reverse.mpr hx, hPx⟩
  refine ⟨r₂.reverse, a, r₁.reverse, ?_, ha, fun y hy ↦ hno y (List.mem_reverse.mp hy)⟩
  have hrev := congrArg List.reverse hrEq
  simpa [List.append_assoc] using hrev

theorem last_split_unique {α : Type*} (P : α → Prop) {u₁ v₁ : List α} {a b : α}
    {u₂ v₂ : List α} (hEq : u₁ ++ [a] ++ u₂ = v₁ ++ [b] ++ v₂) (ha : P a) (hb : P b)
    (hnou : ∀ x ∈ u₂, ¬ P x) (hnov : ∀ x ∈ v₂, ¬ P x) :
    u₁ = v₁ ∧ a = b ∧ u₂ = v₂ := by
  have hrev : u₂.reverse ++ [a] ++ u₁.reverse = v₂.reverse ++ [b] ++ v₁.reverse := by
    have := congrArg List.reverse hEq
    simpa [List.append_assoc] using this
  have huniq := first_split_unique P hrev ha hb
    (fun x hx ↦ hnou x (List.mem_reverse.mp hx))
    (fun x hx ↦ hnov x (List.mem_reverse.mp hx))
  exact ⟨List.reverse_injective huniq.2.2, huniq.2.1, List.reverse_injective huniq.1⟩

/-- The hierarchy `SUM_k` (`\LVSUM[k]`) of **strongly unambiguous monomial** languages over `α`
(Section 5, p. 19). -/
inductive IsSUM (α : Type) : ℕ → _root_.Language α → Prop
  | base (A : Set α) : IsSUM α 0 (starSetLang A)
  | step {k : ℕ} {L : _root_.Language α} : IsSUM α k L → IsSUM α (k + 1) L
  | concat_left {i j : ℕ} {L₁ L₂ : _root_.Language α} (a : α) :
      IsSUM α i L₁ → IsSUM α j L₂ → (∀ w ∈ L₁, a ∉ w) →
        IsSUM α (i + j + 1) (markedConcat L₁ a L₂)
  | concat_right {i j : ℕ} {L₁ L₂ : _root_.Language α} (a : α) :
      IsSUM α i L₁ → IsSUM α j L₂ → (∀ w ∈ L₂, a ∉ w) →
        IsSUM α (i + j + 1) (markedConcat L₁ a L₂)

theorem isSUM_zero_iff {α : Type} {L : _root_.Language α} :
    IsSUM α 0 L ↔ ∃ A : Set α, L = starSetLang A := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ .base A⟩
  generalize hk : (0 : ℕ) = k at h
  cases h with
  | base A => exact ⟨A, rfl⟩
  | step _ => cases hk
  | concat_left _ _ _ _ => cases hk
  | concat_right _ _ _ _ => cases hk

theorem isSUM_succ_iff {α : Type} {k : ℕ} {L : _root_.Language α} :
    IsSUM α (k + 1) L ↔
      IsSUM α k L ∨
        ∃ (i j : ℕ) (L₁ L₂ : _root_.Language α) (a : α),
          i + j = k ∧ IsSUM α i L₁ ∧ IsSUM α j L₂ ∧
          ((∀ w ∈ L₁, a ∉ w) ∨ (∀ w ∈ L₂, a ∉ w)) ∧ L = markedConcat L₁ a L₂ := by
  constructor
  · intro h
    generalize hk1 : k + 1 = m at h
    cases h with
    | base _ => cases hk1
    | step hprev =>
      injection hk1 with hk_eq
      subst hk_eq
      exact Or.inl hprev
    | @concat_left i j L₁ L₂ a h₁ h₂ hno =>
      injection hk1 with hk_eq
      exact Or.inr ⟨i, j, L₁, L₂, a, hk_eq.symm, h₁, h₂, Or.inl hno, rfl⟩
    | @concat_right i j L₁ L₂ a h₁ h₂ hno =>
      injection hk1 with hk_eq
      exact Or.inr ⟨i, j, L₁, L₂, a, hk_eq.symm, h₁, h₂, Or.inr hno, rfl⟩
  · rintro (hprev | ⟨i, j, L₁, L₂, a, hij, h₁, h₂, hno, rfl⟩)
    · exact .step hprev
    · subst hij
      rcases hno with hno₁ | hno₂
      · exact .concat_left a h₁ h₂ hno₁
      · exact .concat_right a h₁ h₂ hno₂

theorem IsSUM.mono {α : Type} {k₁ k₂ : ℕ} {L : _root_.Language α} (h : k₁ ≤ k₂)
    (hL : IsSUM α k₁ L) : IsSUM α k₂ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simpa using hL
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact .step ih

theorem isSUM_top (α : Type) (k : ℕ) : IsSUM α k (⊤ : _root_.Language α) := by
  have hEq : starSetLang (Set.univ : Set α) = (⊤ : _root_.Language α) := by
    ext w; change (∀ x ∈ w, x ∈ Set.univ) ↔ True; simp
  rw [← hEq]
  exact (IsSUM.base Set.univ).mono (Nat.zero_le k)

/-- `IsUnionOfSUM α k L` holds if `L` is a union of languages in `SUM_k` over `α`
(Section 5.1, Lemmas 5.1–5.2). -/
@[expose]
def IsUnionOfSUM (α : Type) (k : ℕ) (L : _root_.Language α) : Prop :=
  ∃ S : Set (_root_.Language α), (∀ K ∈ S, IsSUM α k K) ∧ L = ⨆ K : S, K.1

theorem mem_isUnionOfSUM_set {α : Type} {S : Set (_root_.Language α)} {w : List α} :
    w ∈ (⨆ K : S, K.1 : _root_.Language α) ↔ ∃ K ∈ S, w ∈ K := by
  have h : (w ∈ (⨆ K : S, K.1 : _root_.Language α)) ↔ ∃ K : S, w ∈ K.1 := Set.mem_iUnion
  exact h.trans ⟨fun ⟨⟨K, hK⟩, hw⟩ ↦ ⟨K, hK, hw⟩, fun ⟨K, hK, hw⟩ ↦ ⟨⟨K, hK⟩, hw⟩⟩

theorem IsSUM.isUnionOfSUM {α : Type} {k : ℕ} {L : _root_.Language α} (hL : IsSUM α k L) :
    IsUnionOfSUM α k L := by
  refine ⟨{L}, fun K hK ↦ hK ▸ hL, ?_⟩
  ext w
  rw [mem_isUnionOfSUM_set]
  exact ⟨fun hw ↦ ⟨L, rfl, hw⟩, fun ⟨_, rfl, hw⟩ ↦ hw⟩

theorem isUnionOfSUM_zero (α : Type) (k : ℕ) : IsUnionOfSUM α k (0 : _root_.Language α) := by
  refine ⟨∅, fun _ h ↦ False.elim h, ?_⟩
  ext w
  rw [mem_isUnionOfSUM_set]
  exact ⟨fun h ↦ False.elim h, fun ⟨_, h, _⟩ ↦ False.elim h⟩

theorem IsUnionOfSUM.mono {α : Type} {k₁ k₂ : ℕ} {L : _root_.Language α} (h : k₁ ≤ k₂) :
    IsUnionOfSUM α k₁ L → IsUnionOfSUM α k₂ L := by
  rintro ⟨S, hS, hEq⟩
  exact ⟨S, fun K hK ↦ (hS K hK).mono h, hEq⟩

theorem IsUnionOfSUM.add {α : Type} {k : ℕ} {L₁ L₂ : _root_.Language α}
    (h₁ : IsUnionOfSUM α k L₁) (h₂ : IsUnionOfSUM α k L₂) : IsUnionOfSUM α k (L₁ + L₂) := by
  rcases h₁ with ⟨S₁, hS₁, hEq₁⟩
  rcases h₂ with ⟨S₂, hS₂, hEq₂⟩
  refine ⟨S₁ ∪ S₂, fun K hK ↦ hK.elim (hS₁ K) (hS₂ K), ?_⟩
  ext w
  rw [_root_.Language.mem_add, hEq₁, hEq₂, mem_isUnionOfSUM_set, mem_isUnionOfSUM_set,
    mem_isUnionOfSUM_set]
  exact ⟨fun h ↦ h.elim (fun ⟨K, hK, hw⟩ ↦ ⟨K, Or.inl hK, hw⟩)
      (fun ⟨K, hK, hw⟩ ↦ ⟨K, Or.inr hK, hw⟩),
    fun ⟨K, hK, hw⟩ ↦ hK.elim (fun h1 ↦ Or.inl ⟨K, h1, hw⟩) (fun h2 ↦ Or.inr ⟨K, h2, hw⟩)⟩

theorem isUnionOfSUM_iSup {α : Type} {ι : Type*} {k : ℕ} {f : ι → _root_.Language α}
    (hf : ∀ t, IsUnionOfSUM α k (f t)) :
    IsUnionOfSUM α k {w | ∃ t, w ∈ f t} := by
  classical
  let S_of : ι → Set (_root_.Language α) := fun t ↦ Classical.choose (hf t)
  have hS_of : ∀ t, (∀ K ∈ S_of t, IsSUM α k K) ∧ f t = ⨆ K : S_of t, K.1 :=
    fun t ↦ Classical.choose_spec (hf t)
  refine ⟨{K | ∃ t, K ∈ S_of t}, fun K ⟨t, hKt⟩ ↦ (hS_of t).1 K hKt, ?_⟩
  ext w
  rw [mem_isUnionOfSUM_set]
  change (∃ t, w ∈ f t) ↔ ∃ K, (∃ t, K ∈ S_of t) ∧ w ∈ K
  constructor
  · rintro ⟨t, hwt⟩
    rw [(hS_of t).2, mem_isUnionOfSUM_set] at hwt
    rcases hwt with ⟨K, hKt, hwK⟩
    exact ⟨K, ⟨t, hKt⟩, hwK⟩
  · rintro ⟨K, ⟨t, hKt⟩, hwK⟩
    refine ⟨t, ?_⟩
    rw [(hS_of t).2, mem_isUnionOfSUM_set]
    exact ⟨K, hKt, hwK⟩

/-! ### 2. Lemmas 5.1 and 5.2: Quotients and Morphism Preimages of `SUM_k` -/

private lemma singleQuotient_isUnionOfSUM {α : Type} :
    ∀ {k : ℕ} {L : _root_.Language α}, IsSUM α k L →
      (∀ c : α, IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [c] [] L)) ∧
      (∀ c : α, IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [] [c] L))
  | _, _, .base A => by
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · by_cases hc : c ∈ A
      · have hEq : PaperLib.Language.twoSidedQuotient [c] [] (starSetLang A) = starSetLang A := by
          ext w
          change (∀ x ∈ [c] ++ w ++ [], x ∈ A) ↔ ∀ x ∈ w, x ∈ A
          simp [hc]
        rw [hEq]
        exact (IsSUM.base A).isUnionOfSUM
      · have hEq : PaperLib.Language.twoSidedQuotient [c] [] (starSetLang A) = 0 := by
          ext w
          change (∀ x ∈ [c] ++ w ++ [], x ∈ A) ↔ False
          simp only [List.append_nil, List.singleton_append, List.mem_cons, forall_eq_or_imp, hc,
            false_and]
        rw [hEq]
        exact isUnionOfSUM_zero α 0
    · by_cases hc : c ∈ A
      · have hEq : PaperLib.Language.twoSidedQuotient [] [c] (starSetLang A) = starSetLang A := by
          ext w
          change (∀ x ∈ [] ++ w ++ [c], x ∈ A) ↔ ∀ x ∈ w, x ∈ A
          exact ⟨fun h x hx ↦ h x (by simp [hx]), fun h x hx ↦ by
            simp only [List.nil_append, List.mem_append, List.mem_singleton] at hx
            rcases hx with h1 | rfl
            · exact h x h1
            · exact hc⟩
        rw [hEq]
        exact (IsSUM.base A).isUnionOfSUM
      · have hEq : PaperLib.Language.twoSidedQuotient [] [c] (starSetLang A) = 0 := by
          ext w
          change (∀ x ∈ [] ++ w ++ [c], x ∈ A) ↔ False
          simp [hc]
        rw [hEq]
        exact isUnionOfSUM_zero α 0
  | _, _, .step h => by
    have ih := singleQuotient_isUnionOfSUM h
    exact ⟨fun c ↦ (ih.1 c).mono (Nat.le_succ _), fun c ↦ (ih.2 c).mono (Nat.le_succ _)⟩
  | _, _, @IsSUM.concat_left _ i j L₁ L₂ a h₁ h₂ hno₁ => by
    have ih₁ := singleQuotient_isUnionOfSUM h₁
    have ih₂ := singleQuotient_isUnionOfSUM h₂
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · rcases ih₁.1 c with ⟨S₁, hS₁, hEq₁⟩
      have hK₁_no : ∀ K₁ ∈ S₁, ∀ z ∈ K₁, a ∉ z := fun K₁ hK₁ z hz ↦ by
        have hmem : z ∈ PaperLib.Language.twoSidedQuotient [c] [] L₁ := by
          rw [hEq₁, mem_isUnionOfSUM_set]
          exact ⟨K₁, hK₁, hz⟩
        have hcz : c :: z ∈ L₁ := by simpa [PaperLib.Language.mem_twoSidedQuotient] using hmem
        exact fun haz ↦ hno₁ (c :: z) hcz (List.mem_cons_of_mem c haz)
      let S_main : Set (_root_.Language α) := {M | ∃ K₁ ∈ S₁, M = markedConcat K₁ a L₂}
      have hmain : IsUnionOfSUM α (i + j + 1)
          (markedConcat (PaperLib.Language.twoSidedQuotient [c] [] L₁) a L₂) := by
        refine ⟨S_main, ?_, ?_⟩
        · rintro _ ⟨K₁, hK₁, rfl⟩
          exact .concat_left a (hS₁ K₁ hK₁) h₂ (hK₁_no K₁ hK₁)
        · ext w
          rw [mem_isUnionOfSUM_set]
          change (∃ u₁ ∈ PaperLib.Language.twoSidedQuotient [c] [] L₁, ∃ u₂ ∈ L₂,
            w = u₁ ++ [a] ++ u₂) ↔ _
          simp only [hEq₁, mem_isUnionOfSUM_set]
          constructor
          · rintro ⟨u₁, ⟨K₁, hK₁, hu₁⟩, u₂, hu₂, rfl⟩
            exact ⟨markedConcat K₁ a L₂, ⟨K₁, hK₁, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
          · rintro ⟨_, ⟨K₁, hK₁, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
            exact ⟨u₁, ⟨K₁, hK₁, hu₁⟩, u₂, hu₂, rfl⟩
      classical
      let L_head : _root_.Language α := if [] ∈ L₁ ∧ c = a then L₂ else 0
      have hhead : IsUnionOfSUM α (i + j + 1) L_head := by
        dsimp [L_head]
        split_ifs
        · exact (h₂.mono (by omega)).isUnionOfSUM
        · exact isUnionOfSUM_zero α (i + j + 1)
      have hsplit : PaperLib.Language.twoSidedQuotient [c] [] (markedConcat L₁ a L₂) =
          L_head + markedConcat (PaperLib.Language.twoSidedQuotient [c] [] L₁) a L₂ := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, [c] ++ w ++ [] = u₁ ++ [a] ++ u₂) ↔ _
        simp only [List.append_nil, List.singleton_append]
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
          rcases u₁ with _ | ⟨d, u₁'⟩
          · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hEq
            refine Or.inl ?_
            dsimp [L_head]
            simp only [hu₁, hEq.1, and_self, ↓reduceIte, hEq.2]
            exact hu₂
          · simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨rfl, hEq'⟩ := hEq
            refine Or.inr ⟨u₁', ?_, u₂, hu₂, hEq'⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₁
        · rintro (hL | ⟨u₁', hu₁', u₂, hu₂, rfl⟩)
          · dsimp [L_head] at hL
            split_ifs at hL with hcond
            · exact ⟨[], hcond.1, w, hL, by simp [hcond.2]⟩
            · cases hL
          · refine ⟨c :: u₁', ?_, u₂, hu₂, rfl⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₁'
      rw [hsplit]
      exact hhead.add hmain
    · rcases ih₂.2 c with ⟨S₂, hS₂, hEq₂⟩
      let S_main : Set (_root_.Language α) := {M | ∃ K₂ ∈ S₂, M = markedConcat L₁ a K₂}
      have hmain : IsUnionOfSUM α (i + j + 1)
          (markedConcat L₁ a (PaperLib.Language.twoSidedQuotient [] [c] L₂)) := by
        refine ⟨S_main, ?_, ?_⟩
        · rintro _ ⟨K₂, hK₂, rfl⟩
          exact .concat_left a h₁ (hS₂ K₂ hK₂) hno₁
        · ext w
          rw [mem_isUnionOfSUM_set]
          change (∃ u₁ ∈ L₁, ∃ u₂ ∈ PaperLib.Language.twoSidedQuotient [] [c] L₂,
            w = u₁ ++ [a] ++ u₂) ↔ _
          simp only [hEq₂, mem_isUnionOfSUM_set]
          constructor
          · rintro ⟨u₁, hu₁, u₂, ⟨K₂, hK₂, hu₂⟩, rfl⟩
            exact ⟨markedConcat L₁ a K₂, ⟨K₂, hK₂, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
          · rintro ⟨_, ⟨K₂, hK₂, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
            exact ⟨u₁, hu₁, u₂, ⟨K₂, hK₂, hu₂⟩, rfl⟩
      classical
      let L_tail : _root_.Language α := if [] ∈ L₂ ∧ c = a then L₁ else 0
      have htail : IsUnionOfSUM α (i + j + 1) L_tail := by
        dsimp [L_tail]
        split_ifs
        · exact (h₁.mono (by omega)).isUnionOfSUM
        · exact isUnionOfSUM_zero α (i + j + 1)
      have hsplit : PaperLib.Language.twoSidedQuotient [] [c] (markedConcat L₁ a L₂) =
          L_tail + markedConcat L₁ a (PaperLib.Language.twoSidedQuotient [] [c] L₂) := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, [] ++ w ++ [c] = u₁ ++ [a] ++ u₂) ↔ _
        simp only [List.nil_append]
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
          induction u₂ using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at hEq
            have hlen : u₁.length = w.length := by
              have := congrArg List.length hEq; simp at this; omega
            obtain ⟨rfl, hca⟩ := List.append_inj hEq hlen.symm
            rw [List.singleton_inj] at hca
            refine Or.inl ?_
            dsimp [L_tail]
            simp only [hu₂, hca, and_self, ↓reduceIte]
            exact hu₁
          | append_singleton u₂' d _ =>
            have hEq' : w ++ [c] = (u₁ ++ [a] ++ u₂') ++ [d] := by
              simpa [List.append_assoc] using hEq
            have hlen : w.length = (u₁ ++ [a] ++ u₂').length := by
              have := congrArg List.length hEq'
              simp only [List.length_append, List.length_singleton] at this ⊢
              omega
            obtain ⟨hw_eq, hcd⟩ := List.append_inj hEq' hlen
            rw [List.singleton_inj] at hcd
            subst hcd
            refine Or.inr ⟨u₁, hu₁, u₂', ?_, hw_eq⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₂
        · rintro (hL | ⟨u₁, hu₁, u₂', hu₂', rfl⟩)
          · dsimp [L_tail] at hL
            split_ifs at hL with hcond
            · exact ⟨w, hL, [], hcond.1, by simp [hcond.2]⟩
            · cases hL
          · refine ⟨u₁, hu₁, u₂' ++ [c], ?_, by simp [List.append_assoc]⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₂'
      rw [hsplit]
      exact htail.add hmain
  | _, _, @IsSUM.concat_right _ i j L₁ L₂ a h₁ h₂ hno₂ => by
    have ih₁ := singleQuotient_isUnionOfSUM h₁
    have ih₂ := singleQuotient_isUnionOfSUM h₂
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · rcases ih₁.1 c with ⟨S₁, hS₁, hEq₁⟩
      let S_main : Set (_root_.Language α) := {M | ∃ K₁ ∈ S₁, M = markedConcat K₁ a L₂}
      have hmain : IsUnionOfSUM α (i + j + 1)
          (markedConcat (PaperLib.Language.twoSidedQuotient [c] [] L₁) a L₂) := by
        refine ⟨S_main, ?_, ?_⟩
        · rintro _ ⟨K₁, hK₁, rfl⟩
          exact .concat_right a (hS₁ K₁ hK₁) h₂ hno₂
        · ext w
          rw [mem_isUnionOfSUM_set]
          change (∃ u₁ ∈ PaperLib.Language.twoSidedQuotient [c] [] L₁, ∃ u₂ ∈ L₂,
            w = u₁ ++ [a] ++ u₂) ↔ _
          simp only [hEq₁, mem_isUnionOfSUM_set]
          constructor
          · rintro ⟨u₁, ⟨K₁, hK₁, hu₁⟩, u₂, hu₂, rfl⟩
            exact ⟨markedConcat K₁ a L₂, ⟨K₁, hK₁, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
          · rintro ⟨_, ⟨K₁, hK₁, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
            exact ⟨u₁, ⟨K₁, hK₁, hu₁⟩, u₂, hu₂, rfl⟩
      classical
      let L_head : _root_.Language α := if [] ∈ L₁ ∧ c = a then L₂ else 0
      have hhead : IsUnionOfSUM α (i + j + 1) L_head := by
        dsimp [L_head]
        split_ifs
        · exact (h₂.mono (by omega)).isUnionOfSUM
        · exact isUnionOfSUM_zero α (i + j + 1)
      have hsplit : PaperLib.Language.twoSidedQuotient [c] [] (markedConcat L₁ a L₂) =
          L_head + markedConcat (PaperLib.Language.twoSidedQuotient [c] [] L₁) a L₂ := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, [c] ++ w ++ [] = u₁ ++ [a] ++ u₂) ↔ _
        simp only [List.append_nil, List.singleton_append]
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
          rcases u₁ with _ | ⟨d, u₁'⟩
          · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hEq
            refine Or.inl ?_
            dsimp [L_head]; simp only [hu₁, hEq.1, and_self, ↓reduceIte, hEq.2]; exact hu₂
          · simp only [List.cons_append, List.cons.injEq] at hEq
            obtain ⟨rfl, hEq'⟩ := hEq
            refine Or.inr ⟨u₁', ?_, u₂, hu₂, hEq'⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₁
        · rintro (hL | ⟨u₁', hu₁', u₂, hu₂, rfl⟩)
          · dsimp [L_head] at hL
            split_ifs at hL with hcond
            · exact ⟨[], hcond.1, w, hL, by simp [hcond.2]⟩
            · cases hL
          · refine ⟨c :: u₁', ?_, u₂, hu₂, rfl⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₁'
      rw [hsplit]
      exact hhead.add hmain
    · rcases ih₂.2 c with ⟨S₂, hS₂, hEq₂⟩
      have hK₂_no : ∀ K₂ ∈ S₂, ∀ z ∈ K₂, a ∉ z := fun K₂ hK₂ z hz ↦ by
        have hmem : z ∈ PaperLib.Language.twoSidedQuotient [] [c] L₂ := by
          rw [hEq₂, mem_isUnionOfSUM_set]
          exact ⟨K₂, hK₂, hz⟩
        have hzc : z ++ [c] ∈ L₂ := by simpa [PaperLib.Language.mem_twoSidedQuotient] using hmem
        exact fun haz ↦ hno₂ (z ++ [c]) hzc (List.mem_append_left [c] haz)
      let S_main : Set (_root_.Language α) := {M | ∃ K₂ ∈ S₂, M = markedConcat L₁ a K₂}
      have hmain : IsUnionOfSUM α (i + j + 1)
          (markedConcat L₁ a (PaperLib.Language.twoSidedQuotient [] [c] L₂)) := by
        refine ⟨S_main, ?_, ?_⟩
        · rintro _ ⟨K₂, hK₂, rfl⟩
          exact .concat_right a h₁ (hS₂ K₂ hK₂) (hK₂_no K₂ hK₂)
        · ext w
          rw [mem_isUnionOfSUM_set]
          change (∃ u₁ ∈ L₁, ∃ u₂ ∈ PaperLib.Language.twoSidedQuotient [] [c] L₂,
            w = u₁ ++ [a] ++ u₂) ↔ _
          simp only [hEq₂, mem_isUnionOfSUM_set]
          constructor
          · rintro ⟨u₁, hu₁, u₂, ⟨K₂, hK₂, hu₂⟩, rfl⟩
            exact ⟨markedConcat L₁ a K₂, ⟨K₂, hK₂, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
          · rintro ⟨_, ⟨K₂, hK₂, rfl⟩, u₁, hu₁, u₂, hu₂, rfl⟩
            exact ⟨u₁, hu₁, u₂, ⟨K₂, hK₂, hu₂⟩, rfl⟩
      classical
      let L_tail : _root_.Language α := if [] ∈ L₂ ∧ c = a then L₁ else 0
      have htail : IsUnionOfSUM α (i + j + 1) L_tail := by
        dsimp [L_tail]
        split_ifs
        · exact (h₁.mono (by omega)).isUnionOfSUM
        · exact isUnionOfSUM_zero α (i + j + 1)
      have hsplit : PaperLib.Language.twoSidedQuotient [] [c] (markedConcat L₁ a L₂) =
          L_tail + markedConcat L₁ a (PaperLib.Language.twoSidedQuotient [] [c] L₂) := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, [] ++ w ++ [c] = u₁ ++ [a] ++ u₂) ↔ _
        simp only [List.nil_append]
        constructor
        · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
          induction u₂ using List.reverseRecOn with
          | nil =>
            simp only [List.append_nil] at hEq
            have hlen : u₁.length = w.length := by
              have := congrArg List.length hEq; simp at this; omega
            obtain ⟨rfl, hca⟩ := List.append_inj hEq hlen.symm
            rw [List.singleton_inj] at hca
            refine Or.inl ?_
            dsimp [L_tail]; simp only [hu₂, hca, and_self, ↓reduceIte]; exact hu₁
          | append_singleton u₂' d _ =>
            have hEq' : w ++ [c] = (u₁ ++ [a] ++ u₂') ++ [d] := by
              simpa [List.append_assoc] using hEq
            have hlen : w.length = (u₁ ++ [a] ++ u₂').length := by
              have := congrArg List.length hEq'
              simp only [List.length_append, List.length_singleton] at this ⊢
              omega
            obtain ⟨hw_eq, hcd⟩ := List.append_inj hEq' hlen
            rw [List.singleton_inj] at hcd
            subst hcd
            refine Or.inr ⟨u₁, hu₁, u₂', ?_, hw_eq⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₂
        · rintro (hL | ⟨u₁, hu₁, u₂', hu₂', rfl⟩)
          · dsimp [L_tail] at hL
            split_ifs at hL with hcond
            · exact ⟨w, hL, [], hcond.1, by simp [hcond.2]⟩
            · cases hL
          · refine ⟨u₁, hu₁, u₂' ++ [c], ?_, by simp [List.append_assoc]⟩
            simpa [PaperLib.Language.mem_twoSidedQuotient] using hu₂'
      rw [hsplit]
      exact htail.add hmain

theorem isUnionOfSUM_twoSidedQuotient {α : Type} {k : ℕ} (u v : List α) {L : _root_.Language α}
    (hL : IsUnionOfSUM α k L) :
    IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient u v L) := by
  have hsingleL : ∀ (c : α) {M : _root_.Language α}, IsUnionOfSUM α k M →
      IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [c] [] M) := by
    rintro c M ⟨S, hS, hEq⟩
    have hEq' : PaperLib.Language.twoSidedQuotient [c] [] M =
        {w | ∃ K : S, w ∈ PaperLib.Language.twoSidedQuotient [c] [] K.1} := by
      ext w
      change [c] ++ w ++ [] ∈ M ↔ ∃ K : S, [c] ++ w ++ [] ∈ K.1
      rw [hEq, mem_isUnionOfSUM_set]
      exact ⟨fun ⟨K, hK, hw⟩ ↦ ⟨⟨K, hK⟩, hw⟩, fun ⟨⟨K, hK⟩, hw⟩ ↦ ⟨K, hK, hw⟩⟩
    rw [hEq']
    exact isUnionOfSUM_iSup fun K : S ↦ (singleQuotient_isUnionOfSUM (hS K.1 K.2)).1 c
  have hsingleR : ∀ (c : α) {M : _root_.Language α}, IsUnionOfSUM α k M →
      IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [] [c] M) := by
    rintro c M ⟨S, hS, hEq⟩
    have hEq' : PaperLib.Language.twoSidedQuotient [] [c] M =
        {w | ∃ K : S, w ∈ PaperLib.Language.twoSidedQuotient [] [c] K.1} := by
      ext w
      change [] ++ w ++ [c] ∈ M ↔ ∃ K : S, [] ++ w ++ [c] ∈ K.1
      rw [hEq, mem_isUnionOfSUM_set]
      exact ⟨fun ⟨K, hK, hw⟩ ↦ ⟨⟨K, hK⟩, hw⟩, fun ⟨⟨K, hK⟩, hw⟩ ↦ ⟨K, hK, hw⟩⟩
    rw [hEq']
    exact isUnionOfSUM_iSup fun K : S ↦ (singleQuotient_isUnionOfSUM (hS K.1 K.2)).2 c
  have hLeft : ∀ (u₀ : List α) {M : _root_.Language α}, IsUnionOfSUM α k M →
      IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient u₀ [] M) := by
    intro u₀
    induction u₀ with
    | nil =>
      intro M hM
      have hEq : PaperLib.Language.twoSidedQuotient [] [] M = M := by
        ext w; simp
      rwa [hEq]
    | cons c u₀ ih =>
      intro M hM
      have hEq : PaperLib.Language.twoSidedQuotient (c :: u₀) [] M =
          PaperLib.Language.twoSidedQuotient u₀ []
            (PaperLib.Language.twoSidedQuotient [c] [] M) := by
        ext w; simp [PaperLib.Language.mem_twoSidedQuotient]
      rw [hEq]
      exact ih (hsingleL c hM)
  have hRight : ∀ (v₀ : List α) {M : _root_.Language α}, IsUnionOfSUM α k M →
      IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [] v₀ M) := by
    intro v₀
    induction v₀ using List.reverseRecOn with
    | nil =>
      intro M hM
      have hEq : PaperLib.Language.twoSidedQuotient [] [] M = M := by
        ext w; simp
      rwa [hEq]
    | append_singleton v₀ c ih =>
      intro M hM
      have hEq : PaperLib.Language.twoSidedQuotient [] (v₀ ++ [c]) M =
          PaperLib.Language.twoSidedQuotient [] v₀
            (PaperLib.Language.twoSidedQuotient [] [c] M) := by
        ext w; simp [PaperLib.Language.mem_twoSidedQuotient, List.append_assoc]
      rw [hEq]
      exact ih (hsingleR c hM)
  have hcomb : PaperLib.Language.twoSidedQuotient u v L =
      PaperLib.Language.twoSidedQuotient [] v (PaperLib.Language.twoSidedQuotient u [] L) := by
    ext w; simp [PaperLib.Language.mem_twoSidedQuotient, List.append_assoc]
  rw [hcomb]
  exact hRight v (hLeft u hL)

/-- **Lemma 5.1 (`\label{lem:SUP_k_closure_quotients}`, Section 5.1, p. 19)**: for every `k : ℕ`,
every language `L ∈ SUM_k` over `α`, and every word `u : List α`, both the left quotient `u⁻¹ L`
and the right quotient `L u⁻¹` are unions of languages in `SUM_k` over `α`. -/
theorem lemma_sup_k_closure_quotients {α : Type} {k : ℕ} {L : _root_.Language α}
    (hL : IsSUM α k L) (u : List α) :
    IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient u [] L) ∧
      IsUnionOfSUM α k (PaperLib.Language.twoSidedQuotient [] u L) :=
  ⟨isUnionOfSUM_twoSidedQuotient u [] hL.isUnionOfSUM,
    isUnionOfSUM_twoSidedQuotient [] u hL.isUnionOfSUM⟩

private lemma hom_mem_iff_exists_letter {α β : Type*} (φ : _root_.Language.Hom β α)
    (a : α) : ∀ w : List β, a ∈ φ w ↔ ∃ b ∈ w, a ∈ φ [b]
  | [] => by simp
  | b :: rest => by
    have hcons : φ (b :: rest) = φ [b] ++ φ rest :=
      _root_.Language.Hom.map_append φ [b] rest
    rw [hcons, List.mem_append, hom_mem_iff_exists_letter φ a rest]
    simp

/-- **Lemma 5.2 (Section 5.1, p. 20)**: for every `k : ℕ`, every language `L ∈ SUM_k` over `α`,
and every free-monoid morphism `φ : _root_.Language.Hom β α`, the preimage `L.preimage φ` is a
union of languages in `SUM_k` over `β`. -/
theorem lemma_sup_k_closure_preimage {α β : Type} (φ : _root_.Language.Hom β α) :
    ∀ {k : ℕ} {L : _root_.Language α}, IsSUM α k L → IsUnionOfSUM β k (L.preimage φ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hL
    have ih_union : ∀ {m : ℕ}, m < k → ∀ {M : _root_.Language α},
        IsUnionOfSUM α m M → IsUnionOfSUM β m (M.preimage φ) := by
      rintro m hm M ⟨S, hS, hEq⟩
      have hEq' : M.preimage φ = {w : List β | ∃ K : S, w ∈ K.1.preimage φ} := by
        ext w
        change φ w ∈ M ↔ ∃ K : S, φ w ∈ K.1
        rw [hEq, mem_isUnionOfSUM_set]
        exact ⟨fun ⟨K, hK, hw⟩ ↦ ⟨⟨K, hK⟩, hw⟩, fun ⟨⟨K, hK⟩, hw⟩ ↦ ⟨K, hK, hw⟩⟩
      rw [hEq']
      exact isUnionOfSUM_iSup fun K : S ↦ ih m hm (hS K.1 K.2)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨A, rfl⟩ := isSUM_zero_iff.mp hL
      let B : Set β := {b : β | ∀ x ∈ φ [b], x ∈ A}
      have hEq : (starSetLang A).preimage φ = starSetLang B := by
        ext w
        change (∀ x ∈ φ w, x ∈ A) ↔ ∀ b ∈ w, ∀ x ∈ φ [b], x ∈ A
        induction w with
        | nil => simp
        | cons b rest ihw =>
          have hcons : φ (b :: rest) = φ [b] ++ φ rest :=
            _root_.Language.Hom.map_append φ [b] rest
          rw [hcons]
          simp only [List.mem_append, List.mem_cons, forall_eq_or_imp, ← ihw]
          exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
            fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩
      rw [hEq]
      exact (IsSUM.base B).isUnionOfSUM
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      rcases isSUM_succ_iff.mp hL with hprev | ⟨i, j, L₁, L₂, a, hij, h₁, h₂, hno, rfl⟩
      · exact (ih k' (Nat.lt_succ_self k') hprev).mono (Nat.le_succ k')
      · subst hij
        classical
        let Btype := {b : β // a ∈ φ [b]}
        rcases hno with hno₁ | hno₂
        · have hspB : ∀ b : Btype, ∃ (ub₁ ub₂ : List α),
              φ [b.1] = ub₁ ++ [a] ++ ub₂ ∧ ∀ x ∈ ub₁, x ≠ a := fun b ↦ by
            obtain ⟨u₁, c, u₂, hEq, hc, hno_u⟩ :=
              first_split_of_mem (· = a) ⟨a, b.2, rfl⟩
            subst hc
            exact ⟨u₁, u₂, hEq, hno_u⟩
          let ub₁ : Btype → List α := fun b ↦ Classical.choose (hspB b)
          let ub₂ : Btype → List α := fun b ↦ Classical.choose (Classical.choose_spec (hspB b))
          have hub : ∀ b : Btype, φ [b.1] = ub₁ b ++ [a] ++ ub₂ b ∧ ∀ x ∈ ub₁ b, x ≠ a :=
            fun b ↦ Classical.choose_spec (Classical.choose_spec (hspB b))
          have hpiece : ∀ b : Btype, IsUnionOfSUM β (i + j + 1)
              (markedConcat
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) b.1
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ)) := fun b ↦ by
            have hU₁ : IsUnionOfSUM β i
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) :=
              ih_union (by omega) ((lemma_sup_k_closure_quotients h₁ (ub₁ b)).2)
            have hU₂ : IsUnionOfSUM β j
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ) :=
              ih_union (by omega) ((lemma_sup_k_closure_quotients h₂ (ub₂ b)).1)
            rcases hU₁ with ⟨S₁, hS₁, hEq₁⟩
            rcases hU₂ with ⟨S₂, hS₂, hEq₂⟩
            have hK₁_nob : ∀ K₁ ∈ S₁, ∀ w₁ ∈ K₁, b.1 ∉ w₁ := fun K₁ hK₁ w₁ hw₁ hbw₁ ↦ by
              have hmem : w₁ ∈ (PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ := by
                rw [hEq₁, mem_isUnionOfSUM_set]; exact ⟨K₁, hK₁, hw₁⟩
              have hφ₁ : φ w₁ ++ ub₁ b ∈ L₁ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hmem
              have ha_in : a ∈ φ w₁ :=
                (hom_mem_iff_exists_letter φ a w₁).mpr ⟨b.1, hbw₁, b.2⟩
              exact hno₁ _ hφ₁ (List.mem_append_left (ub₁ b) ha_in)
            refine ⟨{M | ∃ K₁ ∈ S₁, ∃ K₂ ∈ S₂, M = markedConcat K₁ b.1 K₂}, ?_, ?_⟩
            · rintro _ ⟨K₁, hK₁, K₂, hK₂, rfl⟩
              exact .concat_left b.1 (hS₁ K₁ hK₁) (hS₂ K₂ hK₂) (hK₁_nob K₁ hK₁)
            · ext w
              rw [mem_isUnionOfSUM_set]
              change (∃ w₁ ∈ (PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ,
                ∃ w₂ ∈ (PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ,
                w = w₁ ++ [b.1] ++ w₂) ↔ _
              simp only [hEq₁, hEq₂, mem_isUnionOfSUM_set]
              constructor
              · rintro ⟨w₁, ⟨K₁, hK₁, hw₁⟩, w₂, ⟨K₂, hK₂, hw₂⟩, rfl⟩
                exact ⟨markedConcat K₁ b.1 K₂, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, w₁, hw₁, w₂, hw₂, rfl⟩
              · rintro ⟨_, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, w₁, hw₁, w₂, hw₂, rfl⟩
                exact ⟨w₁, ⟨K₁, hK₁, hw₁⟩, w₂, ⟨K₂, hK₂, hw₂⟩, rfl⟩
          have hEq : (markedConcat L₁ a L₂).preimage φ =
              {w : List β | ∃ b : Btype, w ∈ markedConcat
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) b.1
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ)} := by
            ext w
            change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, φ w = u₁ ++ [a] ++ u₂) ↔ _
            constructor
            · rintro ⟨u₁, hu₁, u₂, hu₂, hφw⟩
              have ha_φw : a ∈ φ w := by rw [hφw]; simp
              obtain ⟨w₁, b₀, w₂, hw_eq, hb₀, hno_w₁⟩ :=
                first_split_of_mem (fun c ↦ a ∈ φ [c])
                  ((hom_mem_iff_exists_letter φ a w).mp ha_φw)
              let b : Btype := ⟨b₀, hb₀⟩
              have hφ_split : φ w = (φ w₁ ++ ub₁ b) ++ [a] ++ (ub₂ b ++ φ w₂) := by
                rw [hw_eq, _root_.Language.Hom.map_append, _root_.Language.Hom.map_append,
                  (hub b).1]
                simp [List.append_assoc]
              have hno_lhs : ∀ x ∈ φ w₁ ++ ub₁ b, x ≠ a := by
                intro x hx hxa
                subst hxa
                rcases List.mem_append.mp hx with hx₁ | hx₂
                · obtain ⟨c, hc, hac⟩ := (hom_mem_iff_exists_letter φ x w₁).mp hx₁
                  exact hno_w₁ c hc hac
                · exact (hub b).2 x hx₂ rfl
              have huniq := first_split_unique (· = a) (hφw.symm.trans hφ_split) rfl rfl
                (fun x hx hxa ↦ hno₁ u₁ hu₁ (hxa ▸ hx)) hno_lhs
              refine ⟨b, w₁, ?_, w₂, ?_, hw_eq⟩
              · change [] ++ φ w₁ ++ ub₁ b ∈ L₁
                rw [List.nil_append, ← huniq.1]; exact hu₁
              · change ub₂ b ++ φ w₂ ++ [] ∈ L₂
                rw [List.append_nil, ← huniq.2.2]; exact hu₂
            · rintro ⟨b, w₁, hw₁, w₂, hw₂, rfl⟩
              have h1 : φ w₁ ++ ub₁ b ∈ L₁ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hw₁
              have h2 : ub₂ b ++ φ w₂ ∈ L₂ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hw₂
              refine ⟨φ w₁ ++ ub₁ b, h1, ub₂ b ++ φ w₂, h2, ?_⟩
              rw [_root_.Language.Hom.map_append, _root_.Language.Hom.map_append, (hub b).1]
              simp [List.append_assoc]
          rw [hEq]
          exact isUnionOfSUM_iSup hpiece
        · have hspB : ∀ b : Btype, ∃ (ub₁ ub₂ : List α),
              φ [b.1] = ub₁ ++ [a] ++ ub₂ ∧ ∀ x ∈ ub₂, x ≠ a := fun b ↦ by
            obtain ⟨u₁, c, u₂, hEq, hc, hno_u⟩ :=
              last_split_of_mem (· = a) ⟨a, b.2, rfl⟩
            subst hc
            exact ⟨u₁, u₂, hEq, hno_u⟩
          let ub₁ : Btype → List α := fun b ↦ Classical.choose (hspB b)
          let ub₂ : Btype → List α := fun b ↦ Classical.choose (Classical.choose_spec (hspB b))
          have hub : ∀ b : Btype, φ [b.1] = ub₁ b ++ [a] ++ ub₂ b ∧ ∀ x ∈ ub₂ b, x ≠ a :=
            fun b ↦ Classical.choose_spec (Classical.choose_spec (hspB b))
          have hpiece : ∀ b : Btype, IsUnionOfSUM β (i + j + 1)
              (markedConcat
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) b.1
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ)) := fun b ↦ by
            have hU₁ : IsUnionOfSUM β i
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) :=
              ih_union (by omega) ((lemma_sup_k_closure_quotients h₁ (ub₁ b)).2)
            have hU₂ : IsUnionOfSUM β j
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ) :=
              ih_union (by omega) ((lemma_sup_k_closure_quotients h₂ (ub₂ b)).1)
            rcases hU₁ with ⟨S₁, hS₁, hEq₁⟩
            rcases hU₂ with ⟨S₂, hS₂, hEq₂⟩
            have hK₂_nob : ∀ K₂ ∈ S₂, ∀ w₂ ∈ K₂, b.1 ∉ w₂ := fun K₂ hK₂ w₂ hw₂ hbw₂ ↦ by
              have hmem : w₂ ∈ (PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ := by
                rw [hEq₂, mem_isUnionOfSUM_set]; exact ⟨K₂, hK₂, hw₂⟩
              have hφ₂ : ub₂ b ++ φ w₂ ∈ L₂ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hmem
              have ha_in : a ∈ φ w₂ :=
                (hom_mem_iff_exists_letter φ a w₂).mpr ⟨b.1, hbw₂, b.2⟩
              exact hno₂ _ hφ₂ (List.mem_append_right (ub₂ b) ha_in)
            refine ⟨{M | ∃ K₁ ∈ S₁, ∃ K₂ ∈ S₂, M = markedConcat K₁ b.1 K₂}, ?_, ?_⟩
            · rintro _ ⟨K₁, hK₁, K₂, hK₂, rfl⟩
              exact .concat_right b.1 (hS₁ K₁ hK₁) (hS₂ K₂ hK₂) (hK₂_nob K₂ hK₂)
            · ext w
              rw [mem_isUnionOfSUM_set]
              change (∃ w₁ ∈ (PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ,
                ∃ w₂ ∈ (PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ,
                w = w₁ ++ [b.1] ++ w₂) ↔ _
              simp only [hEq₁, hEq₂, mem_isUnionOfSUM_set]
              constructor
              · rintro ⟨w₁, ⟨K₁, hK₁, hw₁⟩, w₂, ⟨K₂, hK₂, hw₂⟩, rfl⟩
                exact ⟨markedConcat K₁ b.1 K₂, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, w₁, hw₁, w₂, hw₂, rfl⟩
              · rintro ⟨_, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, w₁, hw₁, w₂, hw₂, rfl⟩
                exact ⟨w₁, ⟨K₁, hK₁, hw₁⟩, w₂, ⟨K₂, hK₂, hw₂⟩, rfl⟩
          have hEq : (markedConcat L₁ a L₂).preimage φ =
              {w : List β | ∃ b : Btype, w ∈ markedConcat
                ((PaperLib.Language.twoSidedQuotient [] (ub₁ b) L₁).preimage φ) b.1
                ((PaperLib.Language.twoSidedQuotient (ub₂ b) [] L₂).preimage φ)} := by
            ext w
            change (∃ u₁ ∈ L₁, ∃ u₂ ∈ L₂, φ w = u₁ ++ [a] ++ u₂) ↔ _
            constructor
            · rintro ⟨u₁, hu₁, u₂, hu₂, hφw⟩
              have ha_φw : a ∈ φ w := by rw [hφw]; simp
              obtain ⟨w₁, b₀, w₂, hw_eq, hb₀, hno_w₂⟩ :=
                last_split_of_mem (fun c ↦ a ∈ φ [c])
                  ((hom_mem_iff_exists_letter φ a w).mp ha_φw)
              let b : Btype := ⟨b₀, hb₀⟩
              have hφ_split : φ w = (φ w₁ ++ ub₁ b) ++ [a] ++ (ub₂ b ++ φ w₂) := by
                rw [hw_eq, _root_.Language.Hom.map_append, _root_.Language.Hom.map_append,
                  (hub b).1]
                simp [List.append_assoc]
              have hno_rhs : ∀ x ∈ ub₂ b ++ φ w₂, x ≠ a := by
                intro x hx hxa
                subst hxa
                rcases List.mem_append.mp hx with hx₁ | hx₂
                · exact (hub b).2 x hx₁ rfl
                · obtain ⟨c, hc, hac⟩ := (hom_mem_iff_exists_letter φ x w₂).mp hx₂
                  exact hno_w₂ c hc hac
              have huniq := last_split_unique (· = a) (hφw.symm.trans hφ_split) rfl rfl
                (fun x hx hxa ↦ hno₂ u₂ hu₂ (hxa ▸ hx)) hno_rhs
              refine ⟨b, w₁, ?_, w₂, ?_, hw_eq⟩
              · change [] ++ φ w₁ ++ ub₁ b ∈ L₁
                rw [List.nil_append, ← huniq.1]; exact hu₁
              · change ub₂ b ++ φ w₂ ++ [] ∈ L₂
                rw [List.append_nil, ← huniq.2.2]; exact hu₂
            · rintro ⟨b, w₁, hw₁, w₂, hw₂, rfl⟩
              have h1 : φ w₁ ++ ub₁ b ∈ L₁ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hw₁
              have h2 : ub₂ b ++ φ w₂ ∈ L₂ := by
                simpa [PaperLib.Language.mem_twoSidedQuotient] using hw₂
              refine ⟨φ w₁ ++ ub₁ b, h1, ub₂ b ++ φ w₂, h2, ?_⟩
              rw [_root_.Language.Hom.map_append, _root_.Language.Hom.map_append, (hub b).1]
              simp [List.append_assoc]
          rw [hEq]
          exact isUnionOfSUM_iSup hpiece

/-! ### 3. Boolean Combinations `SUL_k`, Regularity, and `daParamVariety` (`DA_k`) -/

/-- The class `SUL_k` (`\LVSUL[k]`) of Boolean combinations of languages in `SUM_k`
(Section 5.1, p. 19). -/
inductive IsSUL (α : Type) (k : ℕ) : _root_.Language α → Prop
  | of_sum {L : _root_.Language α} : IsSUM α k L → IsSUL α k L
  | compl {L : _root_.Language α} : IsSUL α k L → IsSUL α k Lᶜ
  | add {L₁ L₂ : _root_.Language α} : IsSUL α k L₁ → IsSUL α k L₂ → IsSUL α k (L₁ + L₂)
  | inf {L₁ L₂ : _root_.Language α} : IsSUL α k L₁ → IsSUL α k L₂ → IsSUL α k (L₁ ⊓ L₂)

theorem IsSUL.mono {α : Type} {k₁ k₂ : ℕ} {L : _root_.Language α} (h : k₁ ≤ k₂) :
    IsSUL α k₁ L → IsSUL α k₂ L
  | .of_sum hL => .of_sum (hL.mono h)
  | .compl hL => .compl (hL.mono h)
  | .add h₁ h₂ => .add (h₁.mono h) (h₂.mono h)
  | .inf h₁ h₂ => .inf (h₁.mono h) (h₂.mono h)

theorem isSUL_top (α : Type) (k : ℕ) : IsSUL α k (⊤ : _root_.Language α) :=
  .of_sum (isSUM_top α k)

theorem isSUL_zero (α : Type) (k : ℕ) : IsSUL α k (0 : _root_.Language α) := by
  have hEq : (⊤ : _root_.Language α)ᶜ = 0 :=
    Set.ext fun _ ↦ ⟨fun h ↦ False.elim (h trivial), fun h _ ↦ False.elim h⟩
  rw [← hEq]
  exact (isSUL_top α k).compl

theorem isSUL_iSup {α : Type} {ι : Type*} [Finite ι] {k : ℕ} {f : ι → _root_.Language α}
    (hf : ∀ i, IsSUL α k (f i)) : IsSUL α k (⨆ i, f i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on (isSUL_zero α k) fun i _ _ ih ↦ ?_
  rw [Finset.sup_insert]
  exact .add (hf i) ih

theorem isSUL_iInf {α : Type} {ι : Type*} [Finite ι] {k : ℕ} {f : ι → _root_.Language α}
    (hf : ∀ i, IsSUL α k (f i)) : IsSUL α k (⨅ i, f i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  refine Finset.univ.induction_on (isSUL_top α k) fun i _ _ ih ↦ ?_
  rw [Finset.inf_insert]
  exact .inf (hf i) ih

theorem finite_subtype_isSUM (α : Type) [Finite α] :
    ∀ k : ℕ, Finite {L : _root_.Language α // IsSUM α k L} := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    classical
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · let enc : {L : _root_.Language α // IsSUM α 0 L} → (α → Bool) := fun x a ↦
        decide (a ∈ Classical.choose (isSUM_zero_iff.mp x.2))
      refine Finite.of_injective enc fun x y hEq ↦ Subtype.ext ?_
      have hx := Classical.choose_spec (isSUM_zero_iff.mp x.2)
      have hy := Classical.choose_spec (isSUM_zero_iff.mp y.2)
      rw [hx, hy]
      ext w
      change (∀ a ∈ w, a ∈ Classical.choose (isSUM_zero_iff.mp x.2)) ↔
        (∀ a ∈ w, a ∈ Classical.choose (isSUM_zero_iff.mp y.2))
      refine forall₂_congr fun a _ ↦ ?_
      have ha := congrFun hEq a
      dsimp [enc] at ha
      simpa using ha
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have _ : Finite {L : _root_.Language α // IsSUM α k' L} := ih k' (Nat.lt_succ_self k')
      have _ : ∀ p : Fin (k' + 1), Finite {L : _root_.Language α // IsSUM α p.val L} :=
        fun p ↦ ih p.val (lt_of_lt_of_le p.isLt (le_rfl))
      have _ : ∀ p : Fin (k' + 1), Finite {L : _root_.Language α // IsSUM α (k' - p.val) L} :=
        fun p ↦ ih (k' - p.val) (Nat.lt_succ_of_le (Nat.sub_le k' p.val))
      let Target := {L : _root_.Language α // IsSUM α k' L} ⊕
        (Σ p : Fin (k' + 1), α × {L : _root_.Language α // IsSUM α p.val L} ×
          {L : _root_.Language α // IsSUM α (k' - p.val) L})
      let enc : {L : _root_.Language α // IsSUM α (k' + 1) L} → Target := fun x ↦
        if hprev : IsSUM α k' x.1 then
          Sum.inl ⟨x.1, hprev⟩
        else
          have hex : ∃ (i j : ℕ) (L₁ L₂ : _root_.Language α) (a : α),
              i + j = k' ∧ IsSUM α i L₁ ∧ IsSUM α j L₂ ∧
              ((∀ w ∈ L₁, a ∉ w) ∨ (∀ w ∈ L₂, a ∉ w)) ∧ x.1 = markedConcat L₁ a L₂ :=
            (isSUM_succ_iff.mp x.2).resolve_left hprev
          let i := Classical.choose hex
          let j := Classical.choose (Classical.choose_spec hex)
          let L₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
          let L₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec hex)))
          let a := Classical.choose (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec hex))))
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec hex))))
          let p : Fin (k' + 1) := ⟨i, by have := hspec.1; omega⟩
          have hj_eq : j = k' - p.val := by dsimp [p]; have := hspec.1; omega
          Sum.inr ⟨p, a, ⟨L₁, hspec.2.1⟩, ⟨L₂, hj_eq ▸ hspec.2.2.1⟩⟩
      have henc_val : ∀ x : {L : _root_.Language α // IsSUM α (k' + 1) L},
          (match enc x with
            | Sum.inl y => y.1
            | Sum.inr ⟨_, a, y₁, y₂⟩ => markedConcat y₁.1 a y₂.1) = x.1 := fun x ↦ by
        dsimp only [enc]
        split_ifs with hprev
        · rfl
        · set hex := (isSUM_succ_iff.mp x.2).resolve_left hprev
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec hex))))
          exact hspec.2.2.2.2.symm
      refine Finite.of_injective enc fun x y hEq ↦ Subtype.ext ?_
      rw [← henc_val x, ← henc_val y, hEq]

theorem isSUL_of_isUnionOfSUM {α : Type} [Finite α] {k : ℕ} {L : _root_.Language α}
    (hL : IsUnionOfSUM α k L) : IsSUL α k L := by
  rcases hL with ⟨S, hS, hEq⟩
  have _ : Finite {K : _root_.Language α // IsSUM α k K} := finite_subtype_isSUM α k
  have _ : Finite S := Finite.of_injective
    (fun x : S ↦ (⟨x.1, hS x.1 x.2⟩ : {K : _root_.Language α // IsSUM α k K}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {K : _root_.Language α // IsSUM α k K} → _) h)
  rw [hEq]
  exact isSUL_iSup fun x : S ↦ .of_sum (hS x.1 x.2)

theorem isSUL_twoSidedQuotient {α : Type} [Finite α] {k : ℕ} (u v : List α)
    {L : _root_.Language α} (hL : IsSUL α k L) :
    IsSUL α k (PaperLib.Language.twoSidedQuotient u v L) := by
  induction hL with
  | of_sum h =>
    exact isSUL_of_isUnionOfSUM (isUnionOfSUM_twoSidedQuotient u v h.isUnionOfSUM)
  | compl _ ih =>
    rw [PaperLib.Language.twoSidedQuotient_compl]
    exact .compl ih
  | add _ _ ih₁ ih₂ =>
    rw [PaperLib.Language.twoSidedQuotient_add]
    exact .add ih₁ ih₂
  | inf _ _ ih₁ ih₂ =>
    rw [PaperLib.Language.twoSidedQuotient_inf]
    exact .inf ih₁ ih₂

theorem isSUL_preimage {α β : Type} [Finite β] (φ : _root_.Language.Hom β α) {k : ℕ}
    {L : _root_.Language α} (hL : IsSUL α k L) : IsSUL β k (L.preimage φ) := by
  induction hL with
  | of_sum h =>
    exact isSUL_of_isUnionOfSUM (lemma_sup_k_closure_preimage φ h)
  | compl _ ih => exact .compl ih
  | @add L₁ L₂ _ _ ih₁ ih₂ =>
    have hEq : (L₁ + L₂).preimage φ = L₁.preimage φ + L₂.preimage φ :=
      Set.ext fun w ↦ (_root_.Language.mem_add L₁ L₂ (φ w)).trans
        (_root_.Language.mem_add (L₁.preimage φ) (L₂.preimage φ) w).symm
    rw [hEq]
    exact .add ih₁ ih₂
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

@[ext]
private structure BoolAndMon where
  val : Bool
  deriving DecidableEq

private instance instFiniteBoolAndMon : Finite BoolAndMon :=
  Finite.of_injective BoolAndMon.val fun _ _ ↦ BoolAndMon.ext

private instance instMonoidBoolAndMon : Monoid BoolAndMon where
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  mul_assoc a b c := BoolAndMon.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolAndMon.ext (Bool.true_and a.val)
  mul_one a := BoolAndMon.ext (Bool.and_true a.val)

private def mul3 : Fin 3 → Fin 3 → Fin 3
  | 0, y => y
  | x, 0 => x
  | _, _ => 2

private lemma mul3_assoc : ∀ a b c : Fin 3, mul3 (mul3 a b) c = mul3 a (mul3 b c) := by
  decide

private lemma mul3_zero_left : ∀ a : Fin 3, mul3 0 a = a := by decide

private lemma mul3_zero_right : ∀ a : Fin 3, mul3 a 0 = a := by decide

@[ext]
private structure SingMon where
  val : Fin 3
  deriving DecidableEq

private instance instFiniteSingMon : Finite SingMon :=
  Finite.of_injective SingMon.val fun _ _ ↦ SingMon.ext

private instance instMonoidSingMon : Monoid SingMon where
  mul a b := ⟨mul3 a.val b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := SingMon.ext (mul3_assoc a.val b.val c.val)
  one_mul a := SingMon.ext (mul3_zero_left a.val)
  mul_one a := SingMon.ext (mul3_zero_right a.val)

private lemma isRegular_singleton_letter {α : Type} (a : α) :
    ({[a]} : _root_.Language α).IsRegular := by
  classical
  let φ : FreeMonoid α →* SingMon :=
    FreeMonoid.lift fun x ↦ if x = a then ⟨1⟩ else ⟨2⟩
  have hφ : ∀ w : List α, φ (FreeMonoid.ofList w) = ⟨1⟩ ↔ w = [a] := by
    intro w
    induction w with
    | nil =>
      change (⟨0⟩ : SingMon) = ⟨1⟩ ↔ [] = [a]
      simp [SingMon.ext_iff]
    | cons x rest ih =>
      rcases rest with _ | ⟨y, rest'⟩
      · change (if x = a then (⟨1⟩ : SingMon) else ⟨2⟩) = ⟨1⟩ ↔ [x] = [a]
        by_cases hx : x = a <;> simp [hx, SingMon.ext_iff]
      · have h1 : FreeMonoid.ofList (x :: y :: rest') =
            FreeMonoid.of x * FreeMonoid.of (y) * FreeMonoid.ofList rest' := by
          rw [mul_assoc]; rfl
        rw [h1, map_mul, map_mul]
        have hdead : ∀ s₁ s₂ s₃ : SingMon, s₁ ≠ ⟨0⟩ → s₂ ≠ ⟨0⟩ → s₁ * s₂ * s₃ = ⟨2⟩ := by
          rintro ⟨v₁⟩ ⟨v₂⟩ ⟨v₃⟩ h1' h2'
          revert h1' h2'
          revert v₁ v₂ v₃
          decide
        have hx0 : φ (FreeMonoid.of x) ≠ ⟨0⟩ := by
          dsimp [φ]; split_ifs <;> decide
        have hy0 : φ (FreeMonoid.of y) ≠ ⟨0⟩ := by
          dsimp [φ]; split_ifs <;> decide
        rw [hdead _ _ _ hx0 hy0]
        simp [SingMon.ext_iff]
  have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' ({⟨1⟩} : Set SingMon) : _root_.Language α) = {[a]} := by
    ext w
    change φ (FreeMonoid.ofList w) = ⟨1⟩ ↔ w = [a]
    exact hφ w
  exact hEq ▸ _root_.Language.IsRegular.of_finite_monoid φ _

theorem IsSUM.isRegular {α : Type} {k : ℕ} {L : _root_.Language α} (hL : IsSUM α k L) :
    L.IsRegular := by
  classical
  induction hL with
  | base A =>
    let φ : FreeMonoid α →* BoolAndMon :=
      FreeMonoid.lift fun x ↦ ⟨decide (x ∈ A)⟩
    have hφ : ∀ w : List α, φ (FreeMonoid.ofList w) = ⟨true⟩ ↔ ∀ x ∈ w, x ∈ A := by
      intro w
      induction w with
      | nil => exact ⟨fun _ _ hx ↦ (by cases hx), fun _ ↦ rfl⟩
      | cons x rest ih =>
        have h1 : FreeMonoid.ofList (x :: rest) = FreeMonoid.of x * FreeMonoid.ofList rest := rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of]
        cases hmem : decide (x ∈ A)
        · have hxA : x ∉ A := of_decide_eq_false hmem
          change (⟨false && (φ (FreeMonoid.ofList rest)).val⟩ : BoolAndMon) = ⟨true⟩ ↔ _
          simp [hxA]
        · have hxA : x ∈ A := of_decide_eq_true hmem
          change (⟨true && (φ (FreeMonoid.ofList rest)).val⟩ : BoolAndMon) = ⟨true⟩ ↔ _
          rw [Bool.true_and]
          have h2 : (⟨(φ (FreeMonoid.ofList rest)).val⟩ : BoolAndMon) = ⟨true⟩ ↔
              φ (FreeMonoid.ofList rest) = ⟨true⟩ := by
            cases φ (FreeMonoid.ofList rest); rfl
          rw [h2, ih]
          simp [hxA]
    have hEq : ((φ ∘ FreeMonoid.ofList) ⁻¹' ({⟨true⟩} : Set BoolAndMon) : _root_.Language α) =
        starSetLang A := by
      ext w
      change φ (FreeMonoid.ofList w) = ⟨true⟩ ↔ ∀ x ∈ w, x ∈ A
      exact hφ w
    rw [← hEq]
    exact _root_.Language.IsRegular.of_finite_monoid φ _
  | step _ ih => exact ih
  | concat_left a _ _ _ ih₁ ih₂ =>
    rw [markedConcat_eq_mul]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.mul ih₁
      (isRegular_singleton_letter a)) ih₂
  | concat_right a _ _ _ ih₁ ih₂ =>
    rw [markedConcat_eq_mul]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.mul ih₁
      (isRegular_singleton_letter a)) ih₂

theorem IsSUL.isRegular {α : Type} {k : ℕ} {L : _root_.Language α} (hL : IsSUL α k L) :
    L.IsRegular := by
  induction hL with
  | of_sum h => exact h.isRegular
  | compl _ ih => exact Cslib.Language.IsRegular.compl ih
  | add _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.add ih₁ ih₂
  | inf _ _ ih₁ ih₂ => exact Cslib.Language.IsRegular.inf ih₁ ih₂

/-- The variety `DA_k` (`\FMVDA[k]`) of finite monoids generated by the syntactic monoids of
languages in `SUL_k` (Section 5, p. 19). -/
def daParamVariety (k : ℕ) : MonoidVariety :=
  sInf {V : MonoidVariety |
    ∀ (m : ℕ) (L : _root_.Language (Fin m)), IsSUL (Fin m) k L → V.Contains L.SyntacticMonoid}

theorem daParamVariety_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    daParamVariety k₁ ≤ daParamVariety k₂ := by
  refine le_sInf ?_
  intro V hV
  exact sInf_le fun m L hL ↦ hV m L (hL.mono h)

theorem daParamVariety_contains_syntacticMonoid {α : Type} [Finite α] {k : ℕ}
    {L : _root_.Language α} (hL : IsSUL α k L) :
    (daParamVariety k).Contains L.SyntacticMonoid := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let μ : _root_.Language.Hom (Fin (Fintype.card α)) α :=
    { toFun := List.map e
      map_nil' := rfl
      map_append' := fun _ _ ↦ List.map_append }
  let L' := L.preimage μ
  have hL'_SUL : IsSUL (Fin (Fintype.card α)) k L' := isSUL_preimage μ hL
  have hL'_reg : L'.IsRegular := hL'_SUL.isRegular
  have _ : Finite L'.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hL'_reg
  have hcongr : ∀ w₁ w₂ : List α,
      L'.homSyntacticMonoid (FreeMonoid.ofList (w₁.map e.symm)) =
        L'.homSyntacticMonoid (FreeMonoid.ofList (w₂.map e.symm)) ↔
      L.homSyntacticMonoid (FreeMonoid.ofList w₁) =
        L.homSyntacticMonoid (FreeMonoid.ofList w₂) := fun w₁ w₂ ↦ by
    simp only [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    constructor
    · intro h x y
      have h' := h (x.map e.symm) (y.map e.symm)
      change List.map e (x.map e.symm ++ w₁.map e.symm ++ y.map e.symm) ∈ L ↔
        List.map e (x.map e.symm ++ w₂.map e.symm ++ y.map e.symm) ∈ L at h'
      simpa [List.map_append, List.map_map, Function.comp_def] using h'
    · intro h x y
      change List.map e (x ++ w₁.map e.symm ++ y) ∈ L ↔
        List.map e (x ++ w₂.map e.symm ++ y) ∈ L
      simpa [List.map_append, List.map_map, Function.comp_def] using h (x.map e) (y.map e)
  have hsurjL : Function.Surjective (L.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun q ↦ by
    obtain ⟨w, rfl⟩ := Con.mk'_surjective q
    exact ⟨w.toList, by simp [FreeMonoid.ofList_toList]⟩
  have hsurjL' : Function.Surjective (L'.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun q ↦ by
    obtain ⟨w, rfl⟩ := Con.mk'_surjective q
    exact ⟨w.toList, by simp [FreeMonoid.ofList_toList]⟩
  let toF : L.SyntacticMonoid → L'.SyntacticMonoid :=
    fun q ↦ L'.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose (hsurjL q)).map e.symm))
  let invF : L'.SyntacticMonoid → L.SyntacticMonoid :=
    fun q ↦ L.homSyntacticMonoid (FreeMonoid.ofList ((Classical.choose (hsurjL' q)).map e))
  have htoF : ∀ w : List α,
      toF (L.homSyntacticMonoid (FreeMonoid.ofList w)) =
        L'.homSyntacticMonoid (FreeMonoid.ofList (w.map e.symm)) := fun w ↦
    (hcongr _ w).mpr (Classical.choose_spec (hsurjL (L.homSyntacticMonoid (FreeMonoid.ofList w))))
  have hinvF : ∀ w : List (Fin (Fintype.card α)),
      invF (L'.homSyntacticMonoid (FreeMonoid.ofList w)) =
        L.homSyntacticMonoid (FreeMonoid.ofList (w.map e)) := fun w ↦ by
    have h1 := Classical.choose_spec (hsurjL' (L'.homSyntacticMonoid (FreeMonoid.ofList w)))
    refine (hcongr _ _).mp ?_
    simpa [List.map_map, Function.comp_def] using h1
  let eqv : L.SyntacticMonoid ≃* L'.SyntacticMonoid :=
    { toFun := toF
      invFun := invF
      left_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := hsurjL q
        change invF (toF (L.homSyntacticMonoid (FreeMonoid.ofList w))) = _
        rw [htoF, hinvF]
        simp [List.map_map, Function.comp_def]
      right_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := hsurjL' q
        change toF (invF (L'.homSyntacticMonoid (FreeMonoid.ofList w))) = _
        rw [hinvF, htoF]
        simp [List.map_map, Function.comp_def]
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨w₁, rfl⟩ := hsurjL q₁
        obtain ⟨w₂, rfl⟩ := hsurjL q₂
        change toF (L.homSyntacticMonoid (FreeMonoid.ofList w₁) *
          L.homSyntacticMonoid (FreeMonoid.ofList w₂)) = _
        rw [← map_mul, ← FreeMonoid.ofList_append, htoF, htoF, htoF, List.map_append,
          FreeMonoid.ofList_append, map_mul] }
  obtain ⟨n, instN, ⟨eqvN⟩⟩ := MonoidVariety.exists_fin_mulEquiv L'.SyntacticMonoid
  let _ : Monoid (FinCarrier n) := instN
  have hmemN : (daParamVariety k).memFin n instN := fun V hV ↦
    (V.contains_fin_iff n instN).mp
      (V.contains_of_divides (hV (Fintype.card α) L' hL'_SUL) (MonoidDivides.of_mulEquiv eqvN))
  exact (daParamVariety k).contains_of_divides
    ((daParamVariety k).contains_of_divides
      ((daParamVariety k).contains_fin_iff n instN |>.mpr hmemN)
      (MonoidDivides.of_mulEquiv eqvN.symm))
    (MonoidDivides.of_mulEquiv eqv)

theorem isSUL_of_recognizes_daParamVariety {α : Type} [Finite α] {k : ℕ} {M : Type} [Monoid M]
    [Finite M] (hM : (daParamVariety k).Contains M) (φ : FreeMonoid α →* M) (F : Set M) :
    IsSUL α k ((φ ∘ FreeMonoid.ofList) ⁻¹' F : _root_.Language α) := by
  let Rec (N : Type) [Monoid N] [Finite N] : Prop :=
    ∀ (β : Type) [Finite β] (ψ : FreeMonoid β →* N) (S : Set N),
      IsSUL β k ((ψ ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language β)
  have hRec_unit : Rec Unit := by
    intro β _ ψ S
    let L₀ : _root_.Language β := (ψ ∘ FreeMonoid.ofList) ⁻¹' S
    change IsSUL β k L₀
    by_cases h1 : (() : Unit) ∈ S
    · have hEq : L₀ = ⊤ := by
        ext w; change ψ (FreeMonoid.ofList w) ∈ S ↔ True
        rw [Subsingleton.elim (ψ (FreeMonoid.ofList w)) ()]; simp [h1]
      rw [hEq]; exact isSUL_top β k
    · have hEq : L₀ = 0 := by
        ext w; change ψ (FreeMonoid.ofList w) ∈ S ↔ False
        rw [Subsingleton.elim (ψ (FreeMonoid.ofList w)) ()]; simp [h1]
      rw [hEq]; exact isSUL_zero β k
  have hRec_div : ∀ {N₁ N₂ : Type} [Monoid N₁] [Finite N₁] [Monoid N₂] [Finite N₂],
      Rec N₂ → MonoidDivides N₁ N₂ → Rec N₁ := by
    classical
    rintro N₁ N₂ _ _ _ _ h₂ ⟨U, g, hg⟩ β _ ψ S
    let liftU : β → U := fun b ↦ Classical.choose (hg (ψ (FreeMonoid.of b)))
    have hliftU : ∀ b, g (liftU b) = ψ (FreeMonoid.of b) :=
      fun b ↦ Classical.choose_spec (hg (ψ (FreeMonoid.of b)))
    let ψ₂ : FreeMonoid β →* N₂ := FreeMonoid.lift fun b ↦ (liftU b).1
    have hcomm : ∀ x : FreeMonoid β,
        ∃ u : U, ψ₂ x = u.1 ∧ g u = ψ x := fun x ↦ by
      induction x using FreeMonoid.inductionOn' with
      | one => exact ⟨1, map_one ψ₂, (map_one g).trans (map_one ψ).symm⟩
      | of_mul b x ih =>
        rcases ih with ⟨u, hu1, hu2⟩
        refine ⟨liftU b * u, ?_, ?_⟩
        · rw [map_mul, FreeMonoid.lift_eval_of, hu1]; rfl
        · rw [map_mul, hliftU, hu2, map_mul]
    let S₂ : Set N₂ := Subtype.val '' (g ⁻¹' S)
    have hEq : ((ψ ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language β) =
        ((ψ₂ ∘ FreeMonoid.ofList) ⁻¹' S₂ : _root_.Language β) := by
      ext w
      obtain ⟨u, hu1, hu2⟩ := hcomm (FreeMonoid.ofList w)
      change ψ (FreeMonoid.ofList w) ∈ S ↔ ψ₂ (FreeMonoid.ofList w) ∈ S₂
      rw [← hu2, hu1]
      simp [S₂]
    rw [hEq]
    exact h₂ β ψ₂ S₂
  have hRec_prod : ∀ {N₁ N₂ : Type} [Monoid N₁] [Finite N₁] [Monoid N₂] [Finite N₂],
      Rec N₁ → Rec N₂ → Rec (N₁ × N₂) := by
    intro N₁ N₂ _ _ _ _ h₁ h₂ β _ ψ S
    let Stype := {p : N₁ × N₂ // p ∈ S}
    let L₁ (p : Stype) : _root_.Language β :=
      (((MonoidHom.fst N₁ N₂).comp ψ ∘ FreeMonoid.ofList) ⁻¹' {p.1.1})
    let L₂ (p : Stype) : _root_.Language β :=
      (((MonoidHom.snd N₁ N₂).comp ψ ∘ FreeMonoid.ofList) ⁻¹' {p.1.2})
    have hEq : ((ψ ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language β) =
        ⨆ p : Stype, (L₁ p ⊓ L₂ p) := by
      refine Set.ext fun w ↦ ?_
      have hi : (w ∈ (⨆ p : Stype, (L₁ p ⊓ L₂ p) : _root_.Language β)) ↔
          ∃ p : Stype, w ∈ L₁ p ∧ w ∈ L₂ p := Set.mem_iUnion
      refine Iff.trans ?_ hi.symm
      constructor
      · intro hw
        exact ⟨⟨ψ (FreeMonoid.ofList w), hw⟩, rfl, rfl⟩
      · rintro ⟨⟨p, hp⟩, hp1, hp2⟩
        have hpeq : ψ (FreeMonoid.ofList w) = p := Prod.ext hp1 hp2
        change ψ (FreeMonoid.ofList w) ∈ S
        rwa [hpeq]
    rw [hEq]
    exact isSUL_iSup fun p ↦ .inf (h₁ β _ _) (h₂ β _ _)
  let V_rec : MonoidVariety := MonoidVariety.ofPred Rec hRec_unit hRec_div hRec_prod
  have hle : daParamVariety k ≤ V_rec := by
    refine sInf_le ?_
    intro m L hL
    classical
    have hreg : L.IsRegular := hL.isRegular
    have _ : Finite L.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    have hsurj : Function.Surjective (L.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun q ↦ by
      obtain ⟨x, rfl⟩ := Con.mk'_surjective q
      exact ⟨x.toList, by simp [FreeMonoid.ofList_toList]⟩
    let rep : L.SyntacticMonoid → List (Fin m) := fun q ↦ Classical.choose (hsurj q)
    have hrep : ∀ q, L.homSyntacticMonoid (FreeMonoid.ofList (rep q)) = q :=
      fun q ↦ Classical.choose_spec (hsurj q)
    have hsing : ∀ q : L.SyntacticMonoid,
        IsSUL (Fin m) k ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {q} :
          _root_.Language (Fin m)) := fun q ↦ by
      obtain ⟨w₀, rfl⟩ := hsurj q
      change IsSUL (Fin m) k ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
        {L.homSyntacticMonoid (FreeMonoid.ofList w₀)} : _root_.Language (Fin m))
      rw [PaperLib.Language.preimage_homSyntacticMonoid_singleton_eq L w₀ rep hrep]
      refine isSUL_iInf fun p ↦ ?_
      by_cases hmem : rep p.1 ++ w₀ ++ rep p.2 ∈ L
      · simp only [hmem, ↓reduceIte]
        exact isSUL_twoSidedQuotient _ _ hL
      · simp only [hmem, ↓reduceIte]
        exact (isSUL_twoSidedQuotient _ _ hL).compl
    have hRecL : Rec L.SyntacticMonoid := by
      intro β _ ψ S
      let μ : _root_.Language.Hom β (Fin m) :=
        { toFun := fun w ↦ w.flatMap (fun b ↦ rep (ψ (FreeMonoid.of b)))
          map_nil' := rfl
          map_append' := fun _ _ ↦ List.flatMap_append }
      have hμ : ∀ w : List β,
          L.homSyntacticMonoid (FreeMonoid.ofList (μ w)) = ψ (FreeMonoid.ofList w) := fun w ↦ by
        induction w with
        | nil => simp [μ]
        | cons b rest ih =>
          change L.homSyntacticMonoid (FreeMonoid.ofList (rep (ψ (FreeMonoid.of b)) ++ μ rest)) = _
          rw [FreeMonoid.ofList_append, map_mul, hrep, ih]
          have h1 : FreeMonoid.ofList (b :: rest) = FreeMonoid.of b * FreeMonoid.ofList rest := rfl
          rw [h1, map_mul]
      let Stype := {q : L.SyntacticMonoid // q ∈ S}
      let Lq (q : Stype) : _root_.Language β :=
        (((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {q.1} :
          _root_.Language (Fin m)).preimage μ)
      have hEq : ((ψ ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language β) = ⨆ q : Stype, Lq q := by
        refine Set.ext fun w ↦ ?_
        have hi : (w ∈ (⨆ q : Stype, Lq q : _root_.Language β)) ↔ ∃ q : Stype, w ∈ Lq q :=
          Set.mem_iUnion
        refine Iff.trans ?_ hi.symm
        constructor
        · intro hw
          exact ⟨⟨ψ (FreeMonoid.ofList w), hw⟩, hμ w⟩
        · rintro ⟨⟨q, hq⟩, hEq_q⟩
          have : ψ (FreeMonoid.ofList w) = q := (hμ w).symm.trans hEq_q
          change ψ (FreeMonoid.ofList w) ∈ S
          rwa [this]
      rw [hEq]
      exact isSUL_iSup fun q ↦ isSUL_preimage μ (hsing q.1)
    exact (MonoidVariety.contains_ofPred_iff L.SyntacticMonoid).mpr hRecL
  have hVM : V_rec.Contains M := MonoidVariety.contains_mono hle hM
  exact ((MonoidVariety.contains_ofPred_iff M).mp hVM) α φ F

/-- `L(V)`: regular languages over `α` whose syntactic monoid belongs to `V` (Section 2, p. 4). -/
@[expose]
def VarietyLang (α : Type) (V : MonoidVariety) : Set (_root_.Language α) :=
  {L | L.IsRegular ∧ V.Contains L.SyntacticMonoid}

/-- **Eilenberg characterization of `DA_k` (`\LVSUL[k] = \DLang{\FMVDA[k]}`, Section 5.1, p. 19)**:
over any finite alphabet `α`, a language belongs to `VarietyLang α (daParamVariety k)` if and only
if it belongs to `IsSUL α k`. -/
theorem mem_varietyLang_daParamVariety_iff {α : Type} [Finite α] (k : ℕ)
    (L : _root_.Language α) :
    L ∈ VarietyLang α (daParamVariety k) ↔ IsSUL α k L := by
  constructor
  · rintro ⟨hreg, hV⟩
    obtain ⟨M, _, _, hVM, f, S, rfl⟩ :=
      (PaperLib.Language.isRegular_and_contains_syntacticMonoid_iff (daParamVariety k) L).mp
        ⟨hreg, hV⟩
    exact isSUL_of_recognizes_daParamVariety hVM f S
  · intro hSUL
    exact ⟨hSUL.isRegular, daParamVariety_contains_syntacticMonoid hSUL⟩

end Papers.arxiv_2101_07495
