module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurelien Mekuko Yonta, Matias Núñez, Issofa
   Moyouwou, Nicolas Gabriel Andjiga, "An axiomatic derivation of Condorcet-consistent social
   decision rules", arXiv:2111.14417 (v1), https://arxiv.org/abs/2111.14417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.SocialChoice

import Mathlib.Data.Fintype.Card

/-!
# Definitions, Top-Shift Profiles, and Axiom System for `arXiv:2111.14417v1`

This module formalizes the notations, profile constructions, and axiomatic properties of social
decision rules from Section 2, Remark 1 (Section 3.3), and Section 5 of Aurelien Mekuko Yonta,
Matias Núñez, Issofa Moyouwou, and Nicolas Gabriel Andjiga, *An axiomatic derivation of
Condorcet-consistent social decision rules* (`arXiv:2111.14417v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_14417.lexSplitPref`, `Papers.arxiv_2111_14417.topShiftPref`,
  `Papers.arxiv_2111_14417.bottomShiftPref`, `Papers.arxiv_2111_14417.topShiftProfile`,
  `Papers.arxiv_2111_14417.bottomShiftProfile`: lexicographic partition concatenation
  `R_i|_{A_1} R_i|_{A_2}` and pair top-shift / bottom-shift profiles `R^{{x, y}}`.
- `Papers.arxiv_2111_14417.IsLinearProfile`, `Papers.arxiv_2111_14417.IsLScoringSDR`:
  profiles of linear orders `L^N` and `L`-scoring social decision rules (Definition 2).
- `Papers.arxiv_2111_14417.niceSet`, `Papers.arxiv_2111_14417.IsWeakTopConsistent`,
  `Papers.arxiv_2111_14417.IsTopConsistent`: the nice set `𝓝_C(R)`, weak top consistency
  (WTC, Definition 4), and top consistency (TC, Definition 5).
- `Papers.arxiv_2111_14417.IsTwoProfile`, `Papers.arxiv_2111_14417.IsTopNeutral`,
  `Papers.arxiv_2111_14417.IsTopAnonymous`, `Papers.arxiv_2111_14417.IsTopSymmetric`:
  `2`-profiles `W_2^N` and top neutrality (TN), top anonymity (TA), and top symmetry (TS)
  (Definition 6).
- `Papers.arxiv_2111_14417.IsAdditionalSupport`, `Papers.arxiv_2111_14417.IsTopMonotone`,
  `Papers.arxiv_2111_14417.IsTopRational`: additional support `R ⊳^{x, y} Q`, top monotonicity
  (TM, Definition 7), and top rationality (TR, Definition 8).
- `Papers.arxiv_2111_14417.condorcetWinners_topShiftProfile_cases`,
  `Papers.arxiv_2111_14417.condorcetWinners_topShiftProfile_nonempty`,
  `Papers.arxiv_2111_14417.apply_topShiftProfile_eq_condorcetWinners`: three-case classification
  and nonemptiness of `CW(R^{{x, y}})` (Remark 1).
- `Papers.arxiv_2111_14417.niceSetOn`, `Papers.arxiv_2111_14417.IsWeakTopConsistentOn`,
  `Papers.arxiv_2111_14417.IsTopConsistentOn`, `Papers.arxiv_2111_14417.IsTopNeutralOn`,
  `Papers.arxiv_2111_14417.IsTopAnonymousOn`, `Papers.arxiv_2111_14417.IsTopSymmetricOn`,
  `Papers.arxiv_2111_14417.IsTopMonotoneOn`, `Papers.arxiv_2111_14417.IsTopRationalOn`:
  corresponding axioms for restricted social decision rules on the Condorcet domain `W_*^N`
  (Section 5).

## Source correspondence

- Section 2 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 216–431):
  Definition 1 (`GameTheory.BeatsMajority`, `GameTheory.IsCondorcetWinner`,
  `GameTheory.condorcetWinners`, `GameTheory.IsCondorcetConsistent`), Definition 2
  (`IsLScoringSDR`), Definition 3 (`niceSet`), Definition 4 (`IsWeakTopConsistent`),
  Definition 5 (`IsTopConsistent`), Definition 6 (`IsTopNeutral`, `IsTopAnonymous`,
  `IsTopSymmetric`), Definition 7 (`IsTopMonotone`), and Definition 8 (`IsTopRational`).
- Section 3.3, Remark 1 (`\label{remark CW}`, lines 700–709):
  `condorcetWinners_topShiftProfile_cases`, `condorcetWinners_topShiftProfile_nonempty`,
  `apply_topShiftProfile_eq_condorcetWinners`.
- Section 5 (`001_11_2021_Condorcet_Axiomatic_Derivation.tex` lines 975–995):
  Definition 9 (`GameTheory.IsMaskinMonotone`, `GameTheory.IsMaskinMonotoneOn`) and Condorcet
  domain `W_*^N` (`GameTheory.condorcetDomain`).
-/

public section

namespace Papers.arxiv_2111_14417

open GameTheory

/-! ### Lexicographic Partition Concatenation and Top-Shift Profiles -/

section TopShift

variable {N A : Type*}

/-- Lexicographic concatenation `w₁|_S w₂|_{A \ S}` placing every alternative in `S` strictly
above every alternative outside `S`, ranking `S` by `w₁` and `A \ S` by `w₂`. -/
def lexSplitPref (S : Set A) (w₁ w₂ : WeakOrderPref A) : WeakOrderPref A where
  rel a b := (a ∈ S ∧ b ∉ S) ∨ (a ∈ S ∧ b ∈ S ∧ w₁ a b) ∨ (a ∉ S ∧ b ∉ S ∧ w₂ a b)
  isPreferenceRel := by
    refine Order.isPreferenceRel_iff.mpr ⟨?_, ?_⟩
    · intro a b
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · rcases w₁.complete a b with h | h
        · exact Or.inl (Or.inr (Or.inl ⟨ha, hb, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, h⟩))
      · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
      · rcases w₂.complete a b with h | h
        · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))
    · intro x y z hxy hyz
      by_cases hx : x ∈ S <;> by_cases hz : z ∈ S
      · have hy : y ∈ S := by
          rcases hyz with ⟨hy, hzn⟩ | ⟨hy, _, _⟩ | ⟨_, hzn, _⟩
          · exact absurd hz hzn
          · exact hy
          · exact absurd hz hzn
        have h1 : w₁ x y := by
          rcases hxy with ⟨_, hyn⟩ | ⟨_, _, h⟩ | ⟨hxn, _, _⟩
          · exact absurd hy hyn
          · exact h
          · exact absurd hx hxn
        have h2 : w₁ y z := by
          rcases hyz with ⟨_, hzn⟩ | ⟨_, _, h⟩ | ⟨hyn, _, _⟩
          · exact absurd hz hzn
          · exact h
          · exact absurd hy hyn
        exact Or.inr (Or.inl ⟨hx, hz, w₁.trans h1 h2⟩)
      · exact Or.inl ⟨hx, hz⟩
      · rcases hxy with ⟨hxs, _⟩ | ⟨hxs, _, _⟩ | ⟨_, hyn, _⟩
        · exact absurd hxs hx
        · exact absurd hxs hx
        · rcases hyz with ⟨hys, _⟩ | ⟨hys, _, _⟩ | ⟨_, hzn, _⟩
          · exact absurd hys hyn
          · exact absurd hys hyn
          · exact absurd hz hzn
      · have hy : y ∉ S := by
          rcases hxy with ⟨hxs, _⟩ | ⟨hxs, _, _⟩ | ⟨_, hyn, _⟩
          · exact absurd hxs hx
          · exact absurd hxs hx
          · exact hyn
        have h1 : w₂ x y := by
          rcases hxy with ⟨hxs, _⟩ | ⟨hxs, _, _⟩ | ⟨_, _, h⟩
          · exact absurd hxs hx
          · exact absurd hxs hx
          · exact h
        have h2 : w₂ y z := by
          rcases hyz with ⟨hys, _⟩ | ⟨hys, _, _⟩ | ⟨_, _, h⟩
          · exact absurd hys hy
          · exact absurd hys hy
          · exact h
        exact Or.inr (Or.inr ⟨hx, hz, w₂.trans h1 h2⟩)

theorem lexSplitPref_apply (S : Set A) (w₁ w₂ : WeakOrderPref A) (a b : A) :
    lexSplitPref S w₁ w₂ a b ↔
      (a ∈ S ∧ b ∉ S) ∨ (a ∈ S ∧ b ∈ S ∧ w₁ a b) ∨ (a ∉ S ∧ b ∉ S ∧ w₂ a b) := by rfl

theorem lexSplitPref_apply_of_mem {S : Set A} {w₁ w₂ : WeakOrderPref A} {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) : lexSplitPref S w₁ w₂ a b ↔ w₁ a b := by
  simp [lexSplitPref_apply, ha, hb]

theorem lexSplitPref_apply_of_notMem {S : Set A} {w₁ w₂ : WeakOrderPref A} {a b : A}
    (ha : a ∉ S) (hb : b ∉ S) : lexSplitPref S w₁ w₂ a b ↔ w₂ a b := by
  simp [lexSplitPref_apply, ha, hb]

theorem strict_lexSplitPref_of_mem_of_notMem {S : Set A} (w₁ w₂ : WeakOrderPref A) {a b : A}
    (ha : a ∈ S) (hb : b ∉ S) : (lexSplitPref S w₁ w₂).Strict a b := by
  rw [WeakOrderPref.strict_iff]
  simp [lexSplitPref_apply, ha, hb]

theorem strict_lexSplitPref_of_mem {S : Set A} {w₁ w₂ : WeakOrderPref A} {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) :
    (lexSplitPref S w₁ w₂).Strict a b ↔ w₁.Strict a b := by
  simp [WeakOrderPref.strict_iff, lexSplitPref_apply_of_mem ha hb,
    lexSplitPref_apply_of_mem hb ha]

theorem strict_lexSplitPref_of_notMem {S : Set A} {w₁ w₂ : WeakOrderPref A} {a b : A}
    (ha : a ∉ S) (hb : b ∉ S) :
    (lexSplitPref S w₁ w₂).Strict a b ↔ w₂.Strict a b := by
  simp [WeakOrderPref.strict_iff, lexSplitPref_apply_of_notMem ha hb,
    lexSplitPref_apply_of_notMem hb ha]

theorem indiff_lexSplitPref_of_mem {S : Set A} {w₁ w₂ : WeakOrderPref A} {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) :
    (lexSplitPref S w₁ w₂).Indiff a b ↔ w₁.Indiff a b := by
  simp [WeakOrderPref.indiff_iff, lexSplitPref_apply_of_mem ha hb,
    lexSplitPref_apply_of_mem hb ha]

theorem isLinear_lexSplitPref {S : Set A} {w₁ w₂ : WeakOrderPref A}
    (h₁ : w₁.IsLinear) (h₂ : w₂.IsLinear) : (lexSplitPref S w₁ w₂).IsLinear := by
  rw [WeakOrderPref.isLinear_iff]
  intro a b hab hba
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact WeakOrderPref.isLinear_iff.mp h₁ a b ((lexSplitPref_apply_of_mem ha hb).mp hab)
      ((lexSplitPref_apply_of_mem hb ha).mp hba)
  · exfalso
    have := strict_lexSplitPref_of_mem_of_notMem w₁ w₂ ha hb
    exact (WeakOrderPref.strict_iff.mp this).2 hba
  · exfalso
    have := strict_lexSplitPref_of_mem_of_notMem w₁ w₂ hb ha
    exact (WeakOrderPref.strict_iff.mp this).2 hab
  · exact WeakOrderPref.isLinear_iff.mp h₂ a b ((lexSplitPref_apply_of_notMem ha hb).mp hab)
      ((lexSplitPref_apply_of_notMem hb ha).mp hba)

/-- Moving subset `S` to the top of weak order `w` (`w|_S w|_{A \ S}`). -/
def topShiftPref (S : Set A) (w : WeakOrderPref A) : WeakOrderPref A :=
  lexSplitPref S w w

theorem topShiftPref_def (S : Set A) (w : WeakOrderPref A) :
    topShiftPref S w = lexSplitPref S w w := by rfl

/-- Moving subset `S` to the bottom of weak order `w` (`w|_{A \ S} w|_S`). -/
def bottomShiftPref (S : Set A) (w : WeakOrderPref A) : WeakOrderPref A :=
  lexSplitPref Sᶜ w w

theorem bottomShiftPref_def (S : Set A) (w : WeakOrderPref A) :
    bottomShiftPref S w = lexSplitPref Sᶜ w w := by rfl

@[simp]
theorem topShiftPref_idem (S : Set A) (w : WeakOrderPref A) :
    topShiftPref S (topShiftPref S w) = topShiftPref S w := by
  ext a b
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [topShiftPref_def, lexSplitPref_apply, ha, hb]

@[simp]
theorem topShiftPref_bottomShiftPref (S : Set A) (w : WeakOrderPref A) :
    topShiftPref S (bottomShiftPref S w) = topShiftPref S w := by
  ext a b
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [topShiftPref_def, bottomShiftPref_def, lexSplitPref_apply, ha, hb]

theorem isLinear_topShiftPref {S : Set A} {w : WeakOrderPref A} (hw : w.IsLinear) :
    (topShiftPref S w).IsLinear :=
  isLinear_lexSplitPref hw hw

/-- The top-shift profile `R^{{x, y}}` obtained by moving `{x, y}` to the top of every voter's
preference in `R` without altering relative rankings inside `{x, y}` or `A \ {x, y}`. -/
def topShiftProfile (R : N → WeakOrderPref A) (x y : A) : N → WeakOrderPref A :=
  fun i ↦ topShiftPref ({x, y} : Set A) (R i)

theorem topShiftProfile_def (R : N → WeakOrderPref A) (x y : A) :
    topShiftProfile R x y = fun i ↦ topShiftPref ({x, y} : Set A) (R i) := by rfl

@[simp]
theorem topShiftProfile_apply (R : N → WeakOrderPref A) (x y : A) (i : N) :
    topShiftProfile R x y i = topShiftPref ({x, y} : Set A) (R i) := by rfl

/-- The bottom-shift profile moving `{x, y}` to the bottom of every voter's preference in `R`. -/
def bottomShiftProfile (R : N → WeakOrderPref A) (x y : A) : N → WeakOrderPref A :=
  fun i ↦ bottomShiftPref ({x, y} : Set A) (R i)

theorem bottomShiftProfile_def (R : N → WeakOrderPref A) (x y : A) :
    bottomShiftProfile R x y = fun i ↦ bottomShiftPref ({x, y} : Set A) (R i) := by rfl

@[simp]
theorem bottomShiftProfile_apply (R : N → WeakOrderPref A) (x y : A) (i : N) :
    bottomShiftProfile R x y i = bottomShiftPref ({x, y} : Set A) (R i) := by rfl

theorem topShiftProfile_comm (R : N → WeakOrderPref A) (x y : A) :
    topShiftProfile R x y = topShiftProfile R y x := by
  funext i
  have hset : ({x, y} : Set A) = {y, x} := Set.pair_comm x y
  rw [topShiftProfile_apply, topShiftProfile_apply, hset]

@[simp]
theorem topShiftProfile_idem (R : N → WeakOrderPref A) (x y : A) :
    topShiftProfile (topShiftProfile R x y) x y = topShiftProfile R x y := by
  funext i
  exact topShiftPref_idem ({x, y} : Set A) (R i)

@[simp]
theorem topShiftProfile_bottomShiftProfile (R : N → WeakOrderPref A) (x y : A) :
    topShiftProfile (bottomShiftProfile R x y) x y = topShiftProfile R x y := by
  funext i
  exact topShiftPref_bottomShiftPref ({x, y} : Set A) (R i)

theorem topShiftProfile_rel_pair (R : N → WeakOrderPref A) (x y : A) (i : N)
    {a b : A} (ha : a ∈ ({x, y} : Set A)) (hb : b ∈ ({x, y} : Set A)) :
    topShiftProfile R x y i a b ↔ R i a b :=
  lexSplitPref_apply_of_mem ha hb

theorem topShiftProfile_strict_pair (R : N → WeakOrderPref A) (x y : A) (i : N)
    {a b : A} (ha : a ∈ ({x, y} : Set A)) (hb : b ∈ ({x, y} : Set A)) :
    (topShiftProfile R x y i).Strict a b ↔ (R i).Strict a b :=
  strict_lexSplitPref_of_mem ha hb

theorem topShiftProfile_strict_of_mem_of_notMem (R : N → WeakOrderPref A) (x y : A) (i : N)
    {a z : A} (ha : a ∈ ({x, y} : Set A)) (hz : z ∉ ({x, y} : Set A)) :
    (topShiftProfile R x y i).Strict a z :=
  strict_lexSplitPref_of_mem_of_notMem (R i) (R i) ha hz

@[simp]
theorem strictPrefCount_topShiftProfile_left (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount (topShiftProfile R x y) x y = strictPrefCount R x y := by
  rw [strictPrefCount_def, strictPrefCount_def]
  refine Nat.card_congr ?_
  have hx : x ∈ ({x, y} : Set A) := by simp
  have hy : y ∈ ({x, y} : Set A) := by simp
  exact
    { toFun := fun i ↦ ⟨i.1, (topShiftProfile_strict_pair R x y i.1 hx hy).mp i.2⟩
      invFun := fun i ↦ ⟨i.1, (topShiftProfile_strict_pair R x y i.1 hx hy).mpr i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem strictPrefCount_topShiftProfile_right (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount (topShiftProfile R x y) y x = strictPrefCount R y x := by
  rw [topShiftProfile_comm R x y]
  exact strictPrefCount_topShiftProfile_left R y x

theorem relabelProfile_topShiftProfile (σ : Equiv.Perm A) (R : N → WeakOrderPref A) (x y : A) :
    relabelProfile σ (topShiftProfile R x y) =
      topShiftProfile (relabelProfile σ R) (σ x) (σ y) := by
  funext i
  ext a b
  have hmem (u : A) : σ.symm u ∈ ({x, y} : Set A) ↔ u ∈ ({σ x, σ y} : Set A) := by
    simp [σ.symm_apply_eq]
  simp only [relabelProfile_apply, WeakOrderPref.relabel_apply, topShiftProfile_apply,
    topShiftPref_def, lexSplitPref_apply, hmem]

theorem permuteProfile_topShiftProfile (π : Equiv.Perm N) (R : N → WeakOrderPref A) (x y : A) :
    permuteProfile π (topShiftProfile R x y) = topShiftProfile (permuteProfile π R) x y := by
  rfl

/-- Top-shifting `{x, y}` is always a Maskin monotonic shift in favor of `x`. -/
theorem isMaskinShift_topShiftProfile_left (R : N → WeakOrderPref A) (x y : A) :
    IsMaskinShift R (topShiftProfile R x y) x := by
  rw [isMaskinShift_iff]
  intro i z
  have hx : x ∈ ({x, y} : Set A) := by simp
  by_cases hz : z ∈ ({x, y} : Set A)
  · refine ⟨fun hs ↦ (topShiftProfile_strict_pair R x y i hx hz).mpr hs, fun hi ↦ ?_⟩
    exact (topShiftProfile_rel_pair R x y i hx hz).mpr (WeakOrderPref.indiff_iff.mp hi).1
  · have htop := topShiftProfile_strict_of_mem_of_notMem R x y i hx hz
    exact ⟨fun _ ↦ htop, fun _ ↦ (WeakOrderPref.strict_iff.mp htop).1⟩

end TopShift

/-! ### Linear Profiles and `L`-Scoring Social Decision Rules (Definition 2) -/

section ScoringSDR

/-- A preference profile `R` belongs to `L^N` if every voter's preference is linear. -/
def IsLinearProfile {N A : Type*} (R : N → WeakOrderPref A) : Prop :=
  ∀ i : N, (R i).IsLinear

theorem isLinearProfile_def {N A : Type*} (R : N → WeakOrderPref A) :
    IsLinearProfile R = (∀ i : N, (R i).IsLinear) := by rfl

theorem isLinearProfile_iff {N A : Type*} {R : N → WeakOrderPref A} :
    IsLinearProfile R ↔ ∀ i : N, (R i).IsLinear := by rfl

theorem IsLinearProfile.topShiftProfile {N A : Type*} {R : N → WeakOrderPref A}
    (hR : IsLinearProfile R) (x y : A) : IsLinearProfile (topShiftProfile R x y) :=
  fun i ↦ isLinear_topShiftPref (hR i)

/-- An SDR `C` is an `L`-scoring SDR if there exists a scoring vector `α` such that
`C R = scoringWinners α R` for every linear-order profile `R ∈ L^N` (Definition 2). -/
def IsLScoringSDR {N A : Type*} [Fintype N] [Fintype A] (C : SocialDecisionRule N A) : Prop :=
  ∃ α : Fin (Fintype.card A) → ℝ, IsScoringVector α ∧
    ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R

theorem isLScoringSDR_def {N A : Type*} [Fintype N] [Fintype A]
    (C : SocialDecisionRule N A) :
    IsLScoringSDR C =
      (∃ α : Fin (Fintype.card A) → ℝ, IsScoringVector α ∧
        ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R) := by rfl

theorem isLScoringSDR_iff {N A : Type*} [Fintype N] [Fintype A]
    {C : SocialDecisionRule N A} :
    IsLScoringSDR C ↔
      ∃ α : Fin (Fintype.card A) → ℝ, IsScoringVector α ∧
        ∀ R : N → WeakOrderPref A, IsLinearProfile R → C R = scoringWinners α R := by rfl

end ScoringSDR

/-! ### Nice Set, Weak Top Consistency, and Top Consistency (Definitions 3–5) -/

section TopConsistencyAxioms

variable {N A : Type*}

/-- The nice set `𝓝_C(R) = {x ∈ A : ∀ y ∈ A \ {x}, x ∈ C(R^{{x, y}})}` of a profile `R` under
an SDR `C` (Definition 3). -/
def niceSet (C : SocialDecisionRule N A) (R : N → WeakOrderPref A) : Set A :=
  {x : A | ∀ y : A, y ≠ x → x ∈ C (topShiftProfile R x y)}

theorem niceSet_def (C : SocialDecisionRule N A) (R : N → WeakOrderPref A) :
    niceSet C R = {x : A | ∀ y : A, y ≠ x → x ∈ C (topShiftProfile R x y)} := by rfl

@[simp]
theorem mem_niceSet_iff {C : SocialDecisionRule N A} {R : N → WeakOrderPref A} {x : A} :
    x ∈ niceSet C R ↔ ∀ y : A, y ≠ x → x ∈ C (topShiftProfile R x y) := by rfl

/-- An SDR `C` satisfies weak top consistency (WTC) if `niceSet C R ⊆ C R` for every profile `R`
(Definition 4). -/
def IsWeakTopConsistent (C : SocialDecisionRule N A) : Prop :=
  ∀ R : N → WeakOrderPref A, niceSet C R ⊆ C R

theorem isWeakTopConsistent_def (C : SocialDecisionRule N A) :
    IsWeakTopConsistent C = (∀ R : N → WeakOrderPref A, niceSet C R ⊆ C R) := by rfl

theorem isWeakTopConsistent_iff {C : SocialDecisionRule N A} :
    IsWeakTopConsistent C ↔ ∀ R : N → WeakOrderPref A, niceSet C R ⊆ C R := by rfl

/-- An SDR `C` satisfies top consistency (TC) if `C R = niceSet C R` whenever `niceSet C R` is
nonempty (Definition 5). -/
def IsTopConsistent (C : SocialDecisionRule N A) : Prop :=
  ∀ R : N → WeakOrderPref A, (niceSet C R).Nonempty → C R = niceSet C R

theorem isTopConsistent_def (C : SocialDecisionRule N A) :
    IsTopConsistent C =
      (∀ R : N → WeakOrderPref A, (niceSet C R).Nonempty → C R = niceSet C R) := by rfl

theorem isTopConsistent_iff {C : SocialDecisionRule N A} :
    IsTopConsistent C ↔
      ∀ R : N → WeakOrderPref A, (niceSet C R).Nonempty → C R = niceSet C R := by rfl

/-- Every SDR satisfying top consistency (TC) also satisfies weak top consistency (WTC). -/
theorem IsTopConsistent.isWeakTopConsistent {C : SocialDecisionRule N A}
    (hTC : IsTopConsistent C) : IsWeakTopConsistent C := by
  intro R x hx
  rw [hTC R ⟨x, hx⟩]
  exact hx

end TopConsistencyAxioms

/-! ### `2`-Profiles and Top Symmetry Axioms (Definition 6) -/

section TwoProfilesAndSymmetry

variable {N A : Type*}

/-- A profile `R` belongs to `W_2^N` (`2`-profile) if there exist two distinct alternatives
`x ≠ y` unanimously strictly preferred to every `z ∈ A \ {x, y}`. -/
def IsTwoProfile (R : N → WeakOrderPref A) : Prop :=
  ∃ x y : A, x ≠ y ∧ ∀ z : A, z ∉ ({x, y} : Set A) → ∀ i : N,
    (R i).Strict x z ∧ (R i).Strict y z

theorem isTwoProfile_def (R : N → WeakOrderPref A) :
    IsTwoProfile R =
      (∃ x y : A, x ≠ y ∧ ∀ z : A, z ∉ ({x, y} : Set A) → ∀ i : N,
        (R i).Strict x z ∧ (R i).Strict y z) := by rfl

theorem isTwoProfile_iff {R : N → WeakOrderPref A} :
    IsTwoProfile R ↔
      ∃ x y : A, x ≠ y ∧ ∀ z : A, z ∉ ({x, y} : Set A) → ∀ i : N,
        (R i).Strict x z ∧ (R i).Strict y z := by rfl

/-- Every top-shift profile `R^{{x, y}}` with `x ≠ y` is a `2`-profile. -/
theorem isTwoProfile_topShiftProfile (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    IsTwoProfile (topShiftProfile R x y) := by
  refine ⟨x, y, hxy, fun z hz i ↦ ?_⟩
  exact ⟨topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hz,
    topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hz⟩

/-- Characterization of fixed points `R = R^{{x, y}}` of pair top-shifting. -/
theorem eq_topShiftProfile_iff {R : N → WeakOrderPref A} {x y : A} :
    R = topShiftProfile R x y ↔
      ∀ z : A, z ∉ ({x, y} : Set A) → ∀ i : N, (R i).Strict x z ∧ (R i).Strict y z := by
  constructor
  · intro h z hz i
    rw [h]
    exact ⟨topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hz,
      topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hz⟩
  · intro h
    funext i
    ext a b
    by_cases ha : a ∈ ({x, y} : Set A) <;> by_cases hb : b ∈ ({x, y} : Set A)
    · exact (topShiftProfile_rel_pair R x y i ha hb).symm
    · have hab : (R i).Strict a b := by
        rcases Set.mem_insert_iff.mp ha with rfl | ha'
        · exact (h b hb i).1
        · rw [Set.mem_singleton_iff.mp ha']
          exact (h b hb i).2
      have htop := topShiftProfile_strict_of_mem_of_notMem R x y i ha hb
      exact iff_of_true (WeakOrderPref.strict_iff.mp hab).1 (WeakOrderPref.strict_iff.mp htop).1
    · have hba : (R i).Strict b a := by
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · exact (h a ha i).1
        · rw [Set.mem_singleton_iff.mp hb']
          exact (h a ha i).2
      have htop := topShiftProfile_strict_of_mem_of_notMem R x y i hb ha
      exact iff_of_false (WeakOrderPref.strict_iff.mp hba).2 (WeakOrderPref.strict_iff.mp htop).2
    · exact (lexSplitPref_apply_of_notMem ha hb).symm

/-- `R` is a `2`-profile iff `R = R^{{x, y}}` for some distinct alternatives `x ≠ y`. -/
theorem isTwoProfile_iff_exists_eq_topShiftProfile {R : N → WeakOrderPref A} :
    IsTwoProfile R ↔ ∃ x y : A, x ≠ y ∧ R = topShiftProfile R x y := by
  simp only [isTwoProfile_iff, eq_topShiftProfile_iff]

/-- On a nonempty electorate `N`, the unordered top pair `{x, y}` witnessing `R = R^{{x, y}}`
(`x ≠ y`) is unique. -/
theorem pair_eq_of_eq_topShiftProfile [Nonempty N] {R : N → WeakOrderPref A}
    {x y u v : A} (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : R = topShiftProfile R x y) (h2 : R = topShiftProfile R u v) :
    ({x, y} : Set A) = {u, v} := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  have h1' := eq_topShiftProfile_iff.mp h1
  have h2' := eq_topShiftProfile_iff.mp h2
  by_contra hne
  have hex1 : ∃ w ∈ ({x, y} : Set A), w ∉ ({u, v} : Set A) := by
    by_contra hsub
    push Not at hsub
    have hex2 : ∃ z ∈ ({u, v} : Set A), z ∉ ({x, y} : Set A) := by
      by_contra hsub2
      push Not at hsub2
      exact hne (Set.Subset.antisymm hsub hsub2)
    rcases hex2 with ⟨z, hzuv, hzxy⟩
    rcases Set.mem_insert_iff.mp hzuv with rfl | hzv
    · have hsub' : ({x, y} : Set A) ⊆ {v} := fun t ht ↦ by
        rcases Set.mem_insert_iff.mp (hsub t ht) with rfl | htv
        · exact absurd ht hzxy
        · exact htv
      have hx : x = v := Set.mem_singleton_iff.mp (hsub' (by simp))
      have hy : y = v := Set.mem_singleton_iff.mp (hsub' (by simp))
      exact hxy (hx.trans hy.symm)
    · rw [Set.mem_singleton_iff.mp hzv] at hzxy
      have hsub' : ({x, y} : Set A) ⊆ {u} := fun t ht ↦ by
        rcases Set.mem_insert_iff.mp (hsub t ht) with rfl | htv
        · exact Set.mem_singleton_iff.mpr rfl
        · rw [Set.mem_singleton_iff.mp htv] at ht
          exact absurd ht hzxy
      have hx : x = u := Set.mem_singleton_iff.mp (hsub' (by simp))
      have hy : y = u := Set.mem_singleton_iff.mp (hsub' (by simp))
      exact hxy (hx.trans hy.symm)
  rcases hex1 with ⟨w, hwxy, hwuv⟩
  have hex2 : ∃ z ∈ ({u, v} : Set A), z ∉ ({x, y} : Set A) := by
    by_contra hsub2
    push Not at hsub2
    rcases Set.mem_insert_iff.mp hwxy with rfl | hwy
    · have hsub' : ({u, v} : Set A) ⊆ {y} := fun t ht ↦ by
        rcases Set.mem_insert_iff.mp (hsub2 t ht) with rfl | hty
        · exact absurd ht hwuv
        · exact hty
      have hu : u = y := Set.mem_singleton_iff.mp (hsub' (by simp))
      have hv : v = y := Set.mem_singleton_iff.mp (hsub' (by simp))
      exact huv (hu.trans hv.symm)
    · rw [Set.mem_singleton_iff.mp hwy] at hwuv
      have hsub' : ({u, v} : Set A) ⊆ {x} := fun t ht ↦ by
        rcases Set.mem_insert_iff.mp (hsub2 t ht) with rfl | hty
        · exact Set.mem_singleton_iff.mpr rfl
        · rw [Set.mem_singleton_iff.mp hty] at ht
          exact absurd ht hwuv
      have hu : u = x := Set.mem_singleton_iff.mp (hsub' (by simp))
      have hv : v = x := Set.mem_singleton_iff.mp (hsub' (by simp))
      exact huv (hu.trans hv.symm)
  rcases hex2 with ⟨z, hzuv, hzxy⟩
  have hwz : (R i₀).Strict w z := by
    rcases Set.mem_insert_iff.mp hwxy with rfl | hwy
    · exact (h1' z hzxy i₀).1
    · rw [Set.mem_singleton_iff.mp hwy]
      exact (h1' z hzxy i₀).2
  have hzw : (R i₀).Strict z w := by
    rcases Set.mem_insert_iff.mp hzuv with rfl | hzv
    · exact (h2' w hwuv i₀).1
    · rw [Set.mem_singleton_iff.mp hzv]
      exact (h2' w hwuv i₀).2
  exact WeakOrderPref.strict_asymm hwz hzw

theorem IsTwoProfile.relabelProfile {R : N → WeakOrderPref A} (hR : IsTwoProfile R)
    (σ : Equiv.Perm A) : IsTwoProfile (relabelProfile σ R) := by
  rcases isTwoProfile_iff_exists_eq_topShiftProfile.mp hR with ⟨x, y, hxy, hEq⟩
  refine isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨σ x, σ y, σ.injective.ne hxy, ?_⟩
  conv_lhs => rw [hEq]
  rw [relabelProfile_topShiftProfile]

theorem IsTwoProfile.permuteProfile {R : N → WeakOrderPref A} (hR : IsTwoProfile R)
    (π : Equiv.Perm N) : IsTwoProfile (permuteProfile π R) := by
  rcases isTwoProfile_iff_exists_eq_topShiftProfile.mp hR with ⟨x, y, hxy, hEq⟩
  refine isTwoProfile_iff_exists_eq_topShiftProfile.mpr ⟨x, y, hxy, ?_⟩
  conv_lhs => rw [hEq]
  rw [permuteProfile_topShiftProfile]

/-- Top neutrality (TN, Definition 6.1): alternative relabelings commute with `C` on all
`2`-profiles `W_2^N`. -/
def IsTopNeutral (C : SocialDecisionRule N A) : Prop :=
  ∀ (R : N → WeakOrderPref A), IsTwoProfile R →
    ∀ σ : Equiv.Perm A, C (relabelProfile σ R) = σ '' C R

theorem isTopNeutral_def (C : SocialDecisionRule N A) :
    IsTopNeutral C =
      (∀ (R : N → WeakOrderPref A), IsTwoProfile R →
        ∀ σ : Equiv.Perm A, C (relabelProfile σ R) = σ '' C R) := by rfl

theorem isTopNeutral_iff {C : SocialDecisionRule N A} :
    IsTopNeutral C ↔
      ∀ (R : N → WeakOrderPref A), IsTwoProfile R →
        ∀ σ : Equiv.Perm A, C (relabelProfile σ R) = σ '' C R := by rfl

/-- Top anonymity (TA, Definition 6.2): voter permutations preserve `C` on all `2`-profiles
`W_2^N`. -/
def IsTopAnonymous (C : SocialDecisionRule N A) : Prop :=
  ∀ (R : N → WeakOrderPref A), IsTwoProfile R →
    ∀ π : Equiv.Perm N, C (permuteProfile π R) = C R

theorem isTopAnonymous_def (C : SocialDecisionRule N A) :
    IsTopAnonymous C =
      (∀ (R : N → WeakOrderPref A), IsTwoProfile R →
        ∀ π : Equiv.Perm N, C (permuteProfile π R) = C R) := by rfl

theorem isTopAnonymous_iff {C : SocialDecisionRule N A} :
    IsTopAnonymous C ↔
      ∀ (R : N → WeakOrderPref A), IsTwoProfile R →
        ∀ π : Equiv.Perm N, C (permuteProfile π R) = C R := by rfl

/-- Top symmetry (TS, Definition 6.3): conjunction of top neutrality and top anonymity. -/
def IsTopSymmetric (C : SocialDecisionRule N A) : Prop :=
  IsTopNeutral C ∧ IsTopAnonymous C

theorem isTopSymmetric_def (C : SocialDecisionRule N A) :
    IsTopSymmetric C = (IsTopNeutral C ∧ IsTopAnonymous C) := by rfl

theorem isTopSymmetric_iff {C : SocialDecisionRule N A} :
    IsTopSymmetric C ↔ IsTopNeutral C ∧ IsTopAnonymous C := by rfl

end TwoProfilesAndSymmetry

/-! ### Additional Support, Top Monotonicity, and Top Rationality (Definitions 7–8) -/

section MonotonicityAndRationality

variable {N A : Type*}

/-- Additional support `R ⊳^{x, y} Q` of `x` against `y` from `R` to `Q` (Section 2): `Q` is a
Maskin monotonic shift for `x` from `R`, and at least one voter weakly preferred `y` to `x` in
`R` (`R i y x`) and strictly prefers `x` to `y` in `Q`. -/
def IsAdditionalSupport (R Q : N → WeakOrderPref A) (x y : A) : Prop :=
  IsMaskinShift R Q x ∧ ∃ i : N, R i y x ∧ (Q i).Strict x y

theorem isAdditionalSupport_def (R Q : N → WeakOrderPref A) (x y : A) :
    IsAdditionalSupport R Q x y =
      (IsMaskinShift R Q x ∧ ∃ i : N, R i y x ∧ (Q i).Strict x y) := by rfl

theorem isAdditionalSupport_iff {R Q : N → WeakOrderPref A} {x y : A} :
    IsAdditionalSupport R Q x y ↔
      IsMaskinShift R Q x ∧ ∃ i : N, R i y x ∧ (Q i).Strict x y := by rfl

/-- Under `IsAdditionalSupport R Q x y` on a finite electorate, `strictPrefCount R x y <
strictPrefCount Q x y` and `strictPrefCount Q y x ≤ strictPrefCount R y x`. -/
theorem strictPrefCount_lt_of_isAdditionalSupport [Finite N]
    {R Q : N → WeakOrderPref A} {x y : A} (h : IsAdditionalSupport R Q x y) :
    strictPrefCount R x y < strictPrefCount Q x y ∧
      strictPrefCount Q y x ≤ strictPrefCount R y x := by
  classical
  cases nonempty_fintype N
  rcases h with ⟨hM, i₀, hRyi, hQxy⟩
  refine ⟨?_, (strictPrefCount_mono_of_isMaskinShift hM y).2⟩
  rw [strictPrefCount_eq_card_filter, strictPrefCount_eq_card_filter]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hQxy⟩, ?_⟩
    simp [WeakOrderPref.strict_iff, hRyi]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (isMaskinShift_iff.mp hM i y).1 hi

/-- Top monotonicity (TM, Definition 7): for all profiles `R, Q`, distinct alternatives `x ≠ y`,
and `z ∈ A \ {x}`, if `x ∈ C(R^{{x, y}})` and `R ⊳^{x, z} Q`, then `x ∈ C(Q^{{x, y}})` and
`z ∉ C(Q^{{x, y}})`. -/
def IsTopMonotone (C : SocialDecisionRule N A) : Prop :=
  ∀ (R Q : N → WeakOrderPref A) {x y : A}, x ≠ y → ∀ z : A, z ≠ x →
    x ∈ C (topShiftProfile R x y) → IsAdditionalSupport R Q x z →
      x ∈ C (topShiftProfile Q x y) ∧ z ∉ C (topShiftProfile Q x y)

theorem isTopMonotone_def (C : SocialDecisionRule N A) :
    IsTopMonotone C =
      (∀ (R Q : N → WeakOrderPref A) {x y : A}, x ≠ y → ∀ z : A, z ≠ x →
        x ∈ C (topShiftProfile R x y) → IsAdditionalSupport R Q x z →
          x ∈ C (topShiftProfile Q x y) ∧ z ∉ C (topShiftProfile Q x y)) := by rfl

theorem isTopMonotone_iff {C : SocialDecisionRule N A} :
    IsTopMonotone C ↔
      ∀ (R Q : N → WeakOrderPref A) {x y : A}, x ≠ y → ∀ z : A, z ≠ x →
        x ∈ C (topShiftProfile R x y) → IsAdditionalSupport R Q x z →
          x ∈ C (topShiftProfile Q x y) ∧ z ∉ C (topShiftProfile Q x y) := by rfl

/-- Top rationality (TR, Definition 8): for every profile `R` and pair `{x, y}` (`x ≠ y`), at
least one of `x` or `y` is selected in `R^{{x, y}}`. -/
def IsTopRational (C : SocialDecisionRule N A) : Prop :=
  ∀ (R : N → WeakOrderPref A) {x y : A}, x ≠ y →
    (C (topShiftProfile R x y) ∩ {x, y}).Nonempty

theorem isTopRational_def (C : SocialDecisionRule N A) :
    IsTopRational C =
      (∀ (R : N → WeakOrderPref A) {x y : A}, x ≠ y →
        (C (topShiftProfile R x y) ∩ {x, y}).Nonempty) := by rfl

theorem isTopRational_iff {C : SocialDecisionRule N A} :
    IsTopRational C ↔
      ∀ (R : N → WeakOrderPref A) {x y : A}, x ≠ y →
        (C (topShiftProfile R x y) ∩ {x, y}).Nonempty := by rfl

end MonotonicityAndRationality

/-! ### Remark 1: Condorcet Winners of Top-Shift Profiles -/

section RemarkCW

/-- Membership of `x` in `CW(R^{{x, y}})` (`x ≠ y`) is equivalent to `n(y, x, R) ≤ n(x, y, R)`. -/
theorem mem_condorcetWinners_topShiftProfile_left_iff {N A : Type*} (R : N → WeakOrderPref A)
    {x y : A} (hxy : x ≠ y) :
    x ∈ condorcetWinners (topShiftProfile R x y) ↔
      strictPrefCount R y x ≤ strictPrefCount R x y := by
  rw [mem_condorcetWinners_iff, isCondorcetWinner_iff]
  constructor
  · intro hx
    have h := hx y hxy.symm
    simpa using h
  · intro hle z hzx
    by_cases hzy : z = y
    · subst hzy
      simpa using hle
    · have hznot : z ∉ ({x, y} : Set A) := by simp [hzx, hzy]
      have h0 : strictPrefCount (topShiftProfile R x y) z x = 0 :=
        strictPrefCount_eq_zero_of_forall_not fun i hzx' ↦
          WeakOrderPref.strict_asymm
            (topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hznot) hzx'
      rw [h0]
      exact Nat.zero_le _

theorem mem_condorcetWinners_topShiftProfile_right_iff {N A : Type*} (R : N → WeakOrderPref A)
    {x y : A} (hxy : x ≠ y) :
    y ∈ condorcetWinners (topShiftProfile R x y) ↔
      strictPrefCount R x y ≤ strictPrefCount R y x := by
  rw [topShiftProfile_comm R x y]
  exact mem_condorcetWinners_topShiftProfile_left_iff R hxy.symm

variable {N A : Type*} [Finite N] [Nonempty N]

/-- In `R^{{x, y}}` (`x ≠ y`), no alternative outside `{x, y}` can be a Condorcet winner. -/
theorem condorcetWinners_topShiftProfile_subset_pair (R : N → WeakOrderPref A)
    {x y : A} : condorcetWinners (topShiftProfile R x y) ⊆ {x, y} := by
  cases nonempty_fintype N
  intro z hz
  rw [mem_condorcetWinners_iff, isCondorcetWinner_iff] at hz
  by_contra hznot
  have h1 : strictPrefCount (topShiftProfile R x y) x z = Fintype.card N :=
    strictPrefCount_eq_card_of_forall fun i ↦
      topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hznot
  have h2 : strictPrefCount (topShiftProfile R x y) z x = 0 :=
    strictPrefCount_eq_zero_of_forall_not fun i hzx ↦
      WeakOrderPref.strict_asymm
        (topShiftProfile_strict_of_mem_of_notMem R x y i (by simp) hznot) hzx
  have hzx_ne : x ≠ z := fun h ↦ hznot (by simp [h])
  have hle := hz x hzx_ne
  rw [h1, h2] at hle
  exact absurd hle (Nat.not_le.mpr Fintype.card_pos)

/-- Remark 1: for any profile `R` and distinct alternatives `x ≠ y`,
`CW(R^{{x, y}})` is `{x}`, `{y}`, or `{x, y}`. -/
theorem condorcetWinners_topShiftProfile_cases (R : N → WeakOrderPref A)
    {x y : A} (hxy : x ≠ y) :
    condorcetWinners (topShiftProfile R x y) = {x} ∨
      condorcetWinners (topShiftProfile R x y) = {y} ∨
      condorcetWinners (topShiftProfile R x y) = {x, y} := by
  have hsub := condorcetWinners_topShiftProfile_subset_pair R (x := x) (y := y)
  rcases lt_trichotomy (strictPrefCount R y x) (strictPrefCount R x y) with hlt | heq | hgt
  · left
    ext z
    constructor
    · intro hz
      rcases hsub hz with rfl | hzy
      · rfl
      · rw [Set.mem_singleton_iff.mp hzy] at hz
        have := (mem_condorcetWinners_topShiftProfile_right_iff R hxy).mp hz
        omega
    · rintro rfl
      exact (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mpr (Nat.le_of_lt hlt)
  · right; right
    ext z
    constructor
    · exact fun hz ↦ hsub hz
    · intro hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzy
      · exact (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mpr (Nat.le_of_eq heq)
      · rw [Set.mem_singleton_iff.mp hzy]
        exact (mem_condorcetWinners_topShiftProfile_right_iff R hxy).mpr (Nat.le_of_eq heq.symm)
  · right; left
    ext z
    constructor
    · intro hz
      rcases hsub hz with rfl | hzy
      · have := (mem_condorcetWinners_topShiftProfile_left_iff R hxy).mp hz
        omega
      · exact hzy
    · intro hzy
      rw [Set.mem_singleton_iff.mp hzy]
      exact (mem_condorcetWinners_topShiftProfile_right_iff R hxy).mpr (Nat.le_of_lt hgt)

/-- Remark 1: `CW(R^{{x, y}})` is always nonempty when `x ≠ y`. -/
theorem condorcetWinners_topShiftProfile_nonempty (R : N → WeakOrderPref A)
    {x y : A} (hxy : x ≠ y) : (condorcetWinners (topShiftProfile R x y)).Nonempty := by
  rcases condorcetWinners_topShiftProfile_cases R hxy with h | h | h <;> rw [h] <;> simp

/-- Every `2`-profile belongs to the Condorcet domain `W_*^N`. -/
theorem IsTwoProfile.condorcetWinners_nonempty {R : N → WeakOrderPref A} (hR : IsTwoProfile R) :
    (condorcetWinners R).Nonempty := by
  rcases isTwoProfile_iff_exists_eq_topShiftProfile.mp hR with ⟨x, y, hxy, hEq⟩
  rw [hEq]
  exact condorcetWinners_topShiftProfile_nonempty R hxy

/-- Remark 1: any Condorcet-consistent SDR `C` satisfies
`C(R^{{x, y}}) = CW(R^{{x, y}})` for all `x ≠ y`. -/
theorem apply_topShiftProfile_eq_condorcetWinners {C : SocialDecisionRule N A}
    (hC : IsCondorcetConsistent C) (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    C (topShiftProfile R x y) = condorcetWinners (topShiftProfile R x y) :=
  isCondorcetConsistent_iff.mp hC (topShiftProfile R x y)
    (condorcetWinners_topShiftProfile_nonempty R hxy)

end RemarkCW

/-! ### Condorcet-Domain Counterparts for Section 5 (`W_*^N`) -/

section CondorcetDomainSymmetry

variable {N A : Type*}

/-- Top neutrality (TN) on `W_*^N`. -/
def IsTopNeutralOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ (R : condorcetDomain N A), IsTwoProfile R.1 →
    ∀ (σ : Equiv.Perm A) (hσ : relabelProfile σ R.1 ∈ condorcetDomain N A),
      C ⟨relabelProfile σ R.1, hσ⟩ = σ '' C R

theorem isTopNeutralOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopNeutralOn C ↔
      ∀ (R : condorcetDomain N A), IsTwoProfile R.1 →
        ∀ (σ : Equiv.Perm A) (hσ : relabelProfile σ R.1 ∈ condorcetDomain N A),
          C ⟨relabelProfile σ R.1, hσ⟩ = σ '' C R := by rfl

/-- Top anonymity (TA) on `W_*^N`. -/
def IsTopAnonymousOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ (R : condorcetDomain N A), IsTwoProfile R.1 →
    ∀ (π : Equiv.Perm N) (hπ : permuteProfile π R.1 ∈ condorcetDomain N A),
      C ⟨permuteProfile π R.1, hπ⟩ = C R

theorem isTopAnonymousOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopAnonymousOn C ↔
      ∀ (R : condorcetDomain N A), IsTwoProfile R.1 →
        ∀ (π : Equiv.Perm N) (hπ : permuteProfile π R.1 ∈ condorcetDomain N A),
          C ⟨permuteProfile π R.1, hπ⟩ = C R := by rfl

/-- Top symmetry (TS) on `W_*^N`. -/
def IsTopSymmetricOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  IsTopNeutralOn C ∧ IsTopAnonymousOn C

theorem isTopSymmetricOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopSymmetricOn C ↔ IsTopNeutralOn C ∧ IsTopAnonymousOn C := by rfl

end CondorcetDomainSymmetry

section CondorcetDomainAxioms

variable {N A : Type*} [Finite N] [Nonempty N]

/-- Top-shift profile `R^{{x, y}}` (`x ≠ y`) bundled as an element of `condorcetDomain N A`. -/
def topShiftCondorcetProfile (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    condorcetDomain N A :=
  ⟨topShiftProfile R x y,
    mem_condorcetDomain_iff.mpr (condorcetWinners_topShiftProfile_nonempty R hxy)⟩

@[simp]
theorem coe_topShiftCondorcetProfile (R : N → WeakOrderPref A) {x y : A} (hxy : x ≠ y) :
    (topShiftCondorcetProfile R hxy).1 = topShiftProfile R x y := by rfl

/-- Nice set `𝓝_C(R)` for a restricted SDR `C : RestrictedSDR (condorcetDomain N A)`. -/
def niceSetOn (C : RestrictedSDR (condorcetDomain N A)) (R : condorcetDomain N A) : Set A :=
  {x : A | ∀ (y : A) (hxy : x ≠ y), x ∈ C (topShiftCondorcetProfile R.1 hxy)}

@[simp]
theorem mem_niceSetOn_iff {C : RestrictedSDR (condorcetDomain N A)} {R : condorcetDomain N A}
    {x : A} :
    x ∈ niceSetOn C R ↔
      ∀ (y : A) (hxy : x ≠ y), x ∈ C (topShiftCondorcetProfile R.1 hxy) := by rfl

/-- Weak top consistency (WTC) on the Condorcet domain `W_*^N`. -/
def IsWeakTopConsistentOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ R : condorcetDomain N A, niceSetOn C R ⊆ C R

theorem isWeakTopConsistentOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsWeakTopConsistentOn C ↔ ∀ R : condorcetDomain N A, niceSetOn C R ⊆ C R := by rfl

/-- Top consistency (TC) on the Condorcet domain `W_*^N`. -/
def IsTopConsistentOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ R : condorcetDomain N A, (niceSetOn C R).Nonempty → C R = niceSetOn C R

theorem isTopConsistentOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopConsistentOn C ↔
      ∀ R : condorcetDomain N A, (niceSetOn C R).Nonempty → C R = niceSetOn C R := by rfl

theorem IsTopConsistentOn.isWeakTopConsistentOn {C : RestrictedSDR (condorcetDomain N A)}
    (hTC : IsTopConsistentOn C) : IsWeakTopConsistentOn C := by
  intro R x hx
  rw [hTC R ⟨x, hx⟩]
  exact hx

/-- Top monotonicity (TM) on `W_*^N`. -/
def IsTopMonotoneOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ (R Q : condorcetDomain N A) {x y : A} (hxy : x ≠ y) (z : A), z ≠ x →
    x ∈ C (topShiftCondorcetProfile R.1 hxy) → IsAdditionalSupport R.1 Q.1 x z →
      x ∈ C (topShiftCondorcetProfile Q.1 hxy) ∧ z ∉ C (topShiftCondorcetProfile Q.1 hxy)

theorem isTopMonotoneOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopMonotoneOn C ↔
      ∀ (R Q : condorcetDomain N A) {x y : A} (hxy : x ≠ y) (z : A), z ≠ x →
        x ∈ C (topShiftCondorcetProfile R.1 hxy) → IsAdditionalSupport R.1 Q.1 x z →
          x ∈ C (topShiftCondorcetProfile Q.1 hxy) ∧ z ∉ C (topShiftCondorcetProfile Q.1 hxy) := by
  rfl

/-- Top rationality (TR) on `W_*^N`. -/
def IsTopRationalOn (C : RestrictedSDR (condorcetDomain N A)) : Prop :=
  ∀ (R : condorcetDomain N A) {x y : A} (hxy : x ≠ y),
    (C (topShiftCondorcetProfile R.1 hxy) ∩ {x, y}).Nonempty

theorem isTopRationalOn_iff {C : RestrictedSDR (condorcetDomain N A)} :
    IsTopRationalOn C ↔
      ∀ (R : condorcetDomain N A) {x y : A} (hxy : x ≠ y),
        (C (topShiftCondorcetProfile R.1 hxy) ∩ {x, y}).Nonempty := by rfl

end CondorcetDomainAxioms

end Papers.arxiv_2111_14417
