module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Michel Dekking, "Sumsets and fixed
   points of substitutions", arXiv:2105.04959 (v1), https://arxiv.org/abs/2105.04959, DOI:
   https://doi.org/10.1090/bproc/132. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04959.GeneralProduct

/-!
# Sumsets of the Infinite von Neumann Word

This module formalizes Section 5 (``) of F. Michel Dekking, *Sumsets and fixed
points of substitutions* (`arXiv:2105.04959v1`), determining the sumsets `A + A` and `B + B` of the
1-based `0`- and `1`-position fibers of the infinite von Neumann word `u = 1101100110110...` under
standard Lean axioms.

## Main declarations

- **Substitution, fixed point, fibers, and 2D product**:
  `vonNeumannSubst`, `isProlongable_vonNeumannSubst`, `vonNeumannWord`, `vonNeumannA`,
  `vonNeumannB`, `initial_mem_vonNeumannA`, `initial_mem_vonNeumannB`,
  `three_le_of_mem_vonNeumannA`, `vonNeumannProdGrid`,
  `vonNeumannProdGrid_symA`..`vonNeumannProdGrid_symD` (in `Papers.arxiv_2105_04959`).
- **Forbidden factors, unique extensions, and prefix tree**:
  `not_isFactorOfInf_zero_one_zero`, `not_isFactorOfInf_one_one_one`,
  `not_isFactorOfInf_one_zero_one_one_zero_one`, `lem_words`, `lem_wordscases_one_one`,
  `lem_wordscases_one_zero_one`, `lem_wordscases_one_zero_one_one_zero`, `lem_wordscases`,
  `vonNeumannPrefixCases`, `vonNeumann_prefixTree_cases`,
  `isFactorOfInf_reverse_vonNeumannWord`.
- **Left-border 15-column crossing and sumsets**:
  `vonNeumann_figures_five_six_cases`, `vonNeumann_leftBorder_symA_of_ge_sixteen`,
  `symA_mem_diagWord₁_vonNeumann_of_ge_sixteen`, `symA_mem_diagWord₁_vonNeumann_le_fifteen`,
  `th_vN_AA_unrepaired_false`, `th_vN_AA`, `th_vN_AA_ge_two`,
  `exists_true_pair_iter_vonNeumann`, `th_vN_BB`, `th_vN`.

## Source correspondence

Corresponds to `Sumsets-fixed-points.tex`, Section 5
(``, lines 631–735):
- Lines 633–659 (`\nu`, `u`, `\psi`) — `vonNeumannSubst`, `vonNeumannWord`,
  `infPrefix_vonNeumannWord_thirteen`, `vonNeumannProdGrid`, `vonNeumannProdGrid_symA`..`symD`.
- Lemma 1 (``, lines 663–665) — `lem_words` and its three components.
- Lemma 2 (``, lines 672–674) — `lem_wordscases`, `infSlice_*_sub_*`.
- Figure 4 (``, lines 676–694) — `vonNeumannPrefixCases`,
  `vonNeumann_prefixTree_cases`.
- Figures 5 & 6 (``, ``) and Theorem 4 (``,
  lines 697–734) — `vonNeumannA`, `vonNeumannB`, `vonNeumann_figures_five_six_cases`,
  `symA_mem_diagWord₁_vonNeumann_of_ge_sixteen`, `th_vN_AA*`, `exists_true_pair_iter_vonNeumann`,
  `th_vN_BB`, `th_vN`.

## Formalization Notes

In Theorem 4 (``, `Sumsets-fixed-points.tex`,
line 699, `arXiv:2105.04959v1`), `A + A = \mathbb{N} \setminus \{2, 3, 4, 5, 7, 8, 11, 15\}`
omits `1` from the excluded set under `\mathbb{N} = \{1, 2, \dots\}` (cf. line 700
`B + B = \mathbb{N} \setminus \{1\}` and line 279 `A + A = \mathbb{N} \setminus \{1, 3\}`). Since
every element of `A` is at least `3`, `1 ∉ A + A`. This boundary omission is witnessed in
`th_vN_AA_unrepaired_false` and repaired sharply in `th_vN_AA` (and `th_vN_AA_ge_two`).
-/

public section

namespace Papers.arxiv_2105_04959

open PaperLib

section SubstitutionAndProduct

/-- The binary von Neumann substitution `false ↦ [false]`, `true ↦ [true, true, false]`. -/
@[expose] def vonNeumannSubst : WordMorphism Bool :=
  ⟨fun b ↦ if b then [true, true, false] else [false]⟩

/-- Definitional unfolding of `vonNeumannSubst`. -/
lemma vonNeumannSubst_def :
    vonNeumannSubst = ⟨fun b ↦ if b then [true, true, false] else [false]⟩ := by rfl
@[simp, grind =] lemma vonNeumannSubst_mapLetter_false :
    vonNeumannSubst.mapLetter false = [false] := by rfl
@[simp, grind =] lemma vonNeumannSubst_mapLetter_true :
    vonNeumannSubst.mapLetter true = [true, true, false] := by rfl

/-- The von Neumann substitution is prolongable at `true`. -/
theorem isProlongable_vonNeumannSubst : vonNeumannSubst.IsProlongable true :=
  WordMorphism.IsProlongable.of_nonerasing ⟨[true, false], rfl⟩ (by decide)
    fun b ↦ by cases b <;> decide

/-- Doubling-plus-zero recurrence for iterates of `true` under `vonNeumannSubst`. -/
theorem vonNeumannSubst_iterWord_true_succ (k : ℕ) :
    vonNeumannSubst.iterWord true (k + 1) =
      vonNeumannSubst.iterWord true k ++ vonNeumannSubst.iterWord true k ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [WordMorphism.iterWord_succ, ih]
    simp only [WordMorphism.expand_append, WordMorphism.expand_singleton,
      vonNeumannSubst_mapLetter_false, ← WordMorphism.iterWord_succ]

/-- The `k`-th iterate `vonNeumannSubst.iterWord true k` has length `2 ^ (k + 1) - 1`. -/
theorem length_vonNeumannSubst_iterWord_true (k : ℕ) :
    (vonNeumannSubst.iterWord true k).length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    rw [vonNeumannSubst_iterWord_true_succ, List.length_append, List.length_append,
      List.length_singleton, ih]; omega

/-- Explicit `15`-letter third iterate `ν^3(1) = 110110011011000`. -/
theorem vonNeumannSubst_iterWord_true_three :
    vonNeumannSubst.iterWord true 3 =
      [true, true, false, true, true, false, false,
       true, true, false, true, true, false, false, false] := by decide

/-- The third iterate `vonNeumannSubst.iterWord true 3` has length `15`. -/
theorem length_vonNeumannSubst_iterWord_true_three :
    (vonNeumannSubst.iterWord true 3).length = 15 := by decide

/-- The right-infinite von Neumann word `u : ℕ → Bool`, fixed point of `vonNeumannSubst` at
`true`. -/
noncomputable def vonNeumannWord : ℕ → Bool :=
  vonNeumannSubst.fixedPoint isProlongable_vonNeumannSubst

/-- Definitional unfolding of `vonNeumannWord`. -/
lemma vonNeumannWord_def :
    vonNeumannWord = vonNeumannSubst.fixedPoint isProlongable_vonNeumannSubst := by rfl

@[simp, grind =] lemma vonNeumannWord_zero : vonNeumannWord 0 = true :=
  WordMorphism.fixedPoint_zero isProlongable_vonNeumannSubst

/-- The initial `13`-letter prefix of `vonNeumannWord` is `1101100110110`. -/
theorem infPrefix_vonNeumannWord_thirteen :
    List.infPrefix vonNeumannWord 13 =
      [true, true, false, true, true, false, false, true, true, false, true, true, false] := by
  have h15 := WordMorphism.infPrefix_fixedPoint_iterWord isProlongable_vonNeumannSubst 3
  rw [← vonNeumannWord_def, length_vonNeumannSubst_iterWord_true_three,
    vonNeumannSubst_iterWord_true_three] at h15
  simpa [List.infPrefix_take] using congrArg (List.take 13) h15

/-- The 1-based set `A` of positions of `false` (`0`) in `vonNeumannWord`. -/
noncomputable def vonNeumannA : Set ℕ := List.fiberPos₁ vonNeumannWord false
/-- The 1-based set `B` of positions of `true` (`1`) in `vonNeumannWord`. -/
noncomputable def vonNeumannB : Set ℕ := List.fiberPos₁ vonNeumannWord true
/-- Definitional unfolding of `vonNeumannA`. -/
lemma vonNeumannA_def : vonNeumannA = List.fiberPos₁ vonNeumannWord false := by rfl
/-- Definitional unfolding of `vonNeumannB`. -/
lemma vonNeumannB_def : vonNeumannB = List.fiberPos₁ vonNeumannWord true := by rfl
@[simp, grind =] lemma mem_vonNeumannA_iff {n : ℕ} :
    n ∈ vonNeumannA ↔ 1 ≤ n ∧ vonNeumannWord (n - 1) = false := List.mem_fiberPos₁
@[simp, grind =] lemma mem_vonNeumannB_iff {n : ℕ} :
    n ∈ vonNeumannB ↔ 1 ≤ n ∧ vonNeumannWord (n - 1) = true := List.mem_fiberPos₁

private lemma vonNeumannWord_eq_iterWord_three_getElem {k : ℕ} (hk : k < 15) :
    vonNeumannWord k = (vonNeumannSubst.iterWord true 3)[k]'(by
      rw [length_vonNeumannSubst_iterWord_true_three]; exact hk) :=
  (WordMorphism.getElem_iterWord_eq_fixedPoint isProlongable_vonNeumannSubst 3
    (by rw [length_vonNeumannSubst_iterWord_true_three]; exact hk)).symm

/-- Initial positions `3, 6, 7, 10, 13` belong to `vonNeumannA`. -/
theorem initial_mem_vonNeumannA :
    3 ∈ vonNeumannA ∧ 6 ∈ vonNeumannA ∧ 7 ∈ vonNeumannA ∧
      10 ∈ vonNeumannA ∧ 13 ∈ vonNeumannA := by
  simp only [mem_vonNeumannA_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by rw [vonNeumannWord_eq_iterWord_three_getElem (by decide)]; decide⟩

/-- Initial positions `1, 2, 4, 5, 8, 9` belong to `vonNeumannB`. -/
theorem initial_mem_vonNeumannB :
    1 ∈ vonNeumannB ∧ 2 ∈ vonNeumannB ∧ 4 ∈ vonNeumannB ∧
      5 ∈ vonNeumannB ∧ 8 ∈ vonNeumannB ∧ 9 ∈ vonNeumannB := by
  simp only [mem_vonNeumannB_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by rw [vonNeumannWord_eq_iterWord_three_getElem (by decide)]; decide⟩

/-- Every position in `vonNeumannA` is at least `3`. -/
theorem three_le_of_mem_vonNeumannA {a : ℕ} (ha : a ∈ vonNeumannA) : 3 ≤ a := by
  rw [mem_vonNeumannA_iff] at ha; by_contra hlt
  rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
  · simp [vonNeumannWord_zero] at ha
  · rw [vonNeumannWord_eq_iterWord_three_getElem (by decide)] at ha; exact absurd ha.2 (by decide)

/-- The two-dimensional von Neumann direct product substitution `ψ = ν × ν`. -/
def vonNeumannProdGrid (p : Bool × Bool) : List (List (Bool × Bool)) :=
  directProdGrid vonNeumannSubst vonNeumannSubst p

/-- Definitional unfolding of `vonNeumannProdGrid`. -/
lemma vonNeumannProdGrid_def :
    vonNeumannProdGrid = directProdGrid vonNeumannSubst vonNeumannSubst := by rfl

/-- Image of `symA = (false, false)` under `vonNeumannProdGrid` (`1 × 1` block). -/
@[simp, grind =] theorem vonNeumannProdGrid_symA : vonNeumannProdGrid symA = [[symA]] := by rfl
/-- Image of `symB = (false, true)` under `vonNeumannProdGrid` (`1 × 3` column block). -/
@[simp, grind =] theorem vonNeumannProdGrid_symB :
    vonNeumannProdGrid symB = [[symB, symB, symA]] := by rfl
/-- Image of `symC = (true, false)` under `vonNeumannProdGrid` (`3 × 1` row block). -/
@[simp, grind =] theorem vonNeumannProdGrid_symC :
    vonNeumannProdGrid symC = [[symC], [symC], [symA]] := by rfl
/-- Image of `symD = (true, true)` under `vonNeumannProdGrid` (`3 × 3` block). -/
@[simp, grind =] theorem vonNeumannProdGrid_symD :
    vonNeumannProdGrid symD =
      [[symD, symD, symC], [symD, symD, symC], [symB, symB, symA]] := by rfl

end SubstitutionAndProduct

section LanguageAndPrefixTree

private lemma infix_cons_iff {α : Type*} {u : List α} {a : α} {l : List α} :
    u <:+: a :: l ↔ u <+: a :: l ∨ u <:+: l := by
  refine ⟨fun ⟨s, t, h⟩ ↦ ?_, ?_⟩
  · cases s with
    | nil => exact Or.inl ⟨t, h⟩
    | cons _ s' => simp only [List.cons_append, List.cons.injEq] at h; exact Or.inr ⟨s', t, h.2⟩
  · rintro (⟨t, h⟩ | ⟨s, t, h⟩) <;> [exact ⟨[], t, h⟩; exact ⟨a :: s, t, by simp [h]⟩]

private lemma not_prefix_true_false_expand (w : List Bool) :
    ¬ [true, false] <+: vonNeumannSubst.expand w := by
  rcases w with _ | ⟨_ | _, w⟩ <;> simp [WordMorphism.expand_cons]

private lemma eq_true_cons_of_prefix_true_expand {w : List Bool}
    (h : [true] <+: vonNeumannSubst.expand w) : ∃ w' : List Bool, w = true :: w' := by
  rcases w with _ | ⟨_ | _, w'⟩ <;> simp [WordMorphism.expand_cons] at h; exact ⟨w', rfl⟩

private lemma not_infix_zero_one_zero_expand (w : List Bool) :
    ¬ [false, true, false] <:+: vonNeumannSubst.expand w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [WordMorphism.expand_cons, vonNeumannSubst_mapLetter_false,
      vonNeumannSubst_mapLetter_true, List.cons_append, List.nil_append, infix_cons_iff,
      List.prefix_cons_inj]
    · exact not_or.mpr ⟨not_prefix_true_false_expand w, ih⟩
    · rintro (h | h | h | h) <;> [simp at h; simp at h;
        exact not_prefix_true_false_expand w h; exact ih h]

private lemma not_infix_one_one_one_expand (w : List Bool) :
    ¬ [true, true, true] <:+: vonNeumannSubst.expand w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [WordMorphism.expand_cons, vonNeumannSubst_mapLetter_false,
      vonNeumannSubst_mapLetter_true, List.cons_append, List.nil_append, infix_cons_iff]
    · rintro (h | h) <;> [simp at h; exact ih h]
    · rintro (h | h | h | h) <;> [simp at h; simp at h; simp at h; exact ih h]

private lemma infix_one_one_one_of_infix_six_expand {w : List Bool}
    (h : [true, false, true, true, false, true] <:+: vonNeumannSubst.expand w) :
    [true, true, true] <:+: w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b <;> simp only [WordMorphism.expand_cons, vonNeumannSubst_mapLetter_false,
      vonNeumannSubst_mapLetter_true, List.cons_append, List.nil_append, infix_cons_iff] at h
    · rcases h with h0 | h1
      · simp at h0
      · rcases ih h1 with ⟨s, t, hst⟩; exact ⟨false :: s, t, by simp [hst]⟩
    · rcases h with h0 | h1 | h2 | h3
      · simp at h0
      · simp only [List.prefix_cons_inj] at h1
        rcases w with _ | ⟨_ | _, w₁⟩
        · simp at h1
        · simp [WordMorphism.expand_cons] at h1
        · simp only [WordMorphism.expand_cons, vonNeumannSubst_mapLetter_true, List.cons_append,
            List.nil_append, List.prefix_cons_inj] at h1
          obtain ⟨w₂, rfl⟩ := eq_true_cons_of_prefix_true_expand h1; exact ⟨[], w₂, rfl⟩
      · simp at h2
      · rcases ih h3 with ⟨s, t, hst⟩; exact ⟨true :: s, t, by simp [hst]⟩

private lemma exists_iterWord_succ_infix_of_factor {u : List Bool}
    (hu : u.IsFactorOfInf vonNeumannWord) :
    ∃ n : ℕ, u <:+: vonNeumannSubst.expand (vonNeumannSubst.iterWord true n) := by
  rw [vonNeumannWord_def,
    WordMorphism.IsProlongable.isFactorOfInf_iff_exists_iterWord
      isProlongable_vonNeumannSubst] at hu
  obtain ⟨n, hn⟩ := hu
  have hp := isProlongable_vonNeumannSubst.iterWord_isPrefix_succ n
  rw [WordMorphism.iterWord_succ] at hp; exact ⟨n, hn.trans hp.isInfix⟩

/-- The word `010` (`[false, true, false]`) does not occur as a factor of `vonNeumannWord`. -/
theorem not_isFactorOfInf_zero_one_zero :
    ¬ ([false, true, false]).IsFactorOfInf vonNeumannWord := fun h ↦
  let ⟨_, hn⟩ := exists_iterWord_succ_infix_of_factor h; not_infix_zero_one_zero_expand _ hn

/-- The word `111` (`[true, true, true]`) does not occur as a factor of `vonNeumannWord`. -/
theorem not_isFactorOfInf_one_one_one :
    ¬ ([true, true, true]).IsFactorOfInf vonNeumannWord := fun h ↦
  let ⟨_, hn⟩ := exists_iterWord_succ_infix_of_factor h; not_infix_one_one_one_expand _ hn

/-- The word `101101` (`[true, false, true, true, false, true]`) does not occur as a factor of
`vonNeumannWord`. -/
theorem not_isFactorOfInf_one_zero_one_one_zero_one :
    ¬ ([true, false, true, true, false, true]).IsFactorOfInf vonNeumannWord := by
  rw [vonNeumannWord_def,
    WordMorphism.IsProlongable.isFactorOfInf_iff_exists_iterWord
      isProlongable_vonNeumannSubst]
  rintro ⟨n, hn⟩
  have hpref := isProlongable_vonNeumannSubst.iterWord_isPrefix_of_le (Nat.le_add_right n 2)
  rw [WordMorphism.iterWord_succ, WordMorphism.iterWord_succ] at hpref
  exact not_infix_one_one_one_expand _
    (infix_one_one_one_of_infix_six_expand (hn.trans hpref.isInfix))

/-- Forbidden-factor theorem for the von Neumann language: none of `010`, `111`, or `101101`
occurs as a factor of `vonNeumannWord`. -/
theorem lem_words :
    ¬ ([false, true, false]).IsFactorOfInf vonNeumannWord ∧
      ¬ ([true, true, true]).IsFactorOfInf vonNeumannWord ∧
      ¬ ([true, false, true, true, false, true]).IsFactorOfInf vonNeumannWord :=
  ⟨not_isFactorOfInf_zero_one_zero, not_isFactorOfInf_one_one_one,
    not_isFactorOfInf_one_zero_one_one_zero_one⟩

private lemma isFactorOfInf_of_infix_iterWord_three {u : List Bool}
    (hu : u <:+: vonNeumannSubst.iterWord true 3) : u.IsFactorOfInf vonNeumannWord := by
  rw [vonNeumannWord_def, isProlongable_vonNeumannSubst.isFactorOfInf_iff_exists_iterWord]
  exact ⟨3, hu⟩

/-- Among length-`3` words with suffix `11`, only `011` (`[false, true, true]`) is a factor of
`vonNeumannWord`. -/
theorem lem_wordscases_one_one {w : List Bool} (hlen : w.length = 3)
    (hsuf : [true, true] <:+ w) :
    w.IsFactorOfInf vonNeumannWord ↔ w = [false, true, true] := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸
    isFactorOfInf_of_infix_iterWord_three (by rw [vonNeumannSubst_iterWord_true_three]; decide)⟩
  rcases hsuf with ⟨s, rfl⟩; rcases s with _ | ⟨_ | _, _ | ⟨c, s⟩⟩
  all_goals try (simp at hlen; done)
  · rfl
  · exact absurd hw not_isFactorOfInf_one_one_one

/-- Among length-`6` words with suffix `101`, only `001101` (`[false, false, true, true, false,
true]`) is a factor of `vonNeumannWord`. -/
theorem lem_wordscases_one_zero_one {w : List Bool} (hlen : w.length = 6)
    (hsuf : [true, false, true] <:+ w) :
    w.IsFactorOfInf vonNeumannWord ↔ w = [false, false, true, true, false, true] := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸
    isFactorOfInf_of_infix_iterWord_three (by rw [vonNeumannSubst_iterWord_true_three]; decide)⟩
  rcases hsuf with ⟨s, rfl⟩; rcases s with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, s⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  cases b₂
  · exact absurd (hw.of_infix ⟨[b₀, b₁], [true], rfl⟩) not_isFactorOfInf_zero_one_zero
  · cases b₁
    · cases b₀ <;> [rfl; exact absurd hw not_isFactorOfInf_one_zero_one_one_zero_one]
    · exact absurd (hw.of_infix ⟨[b₀], [false, true], rfl⟩) not_isFactorOfInf_one_one_one

/-- Among length-`7` words with suffix `10110`, only `0110110`
(`[false, true, true, false, true, true, false]`) is a factor of `vonNeumannWord`. -/
theorem lem_wordscases_one_zero_one_one_zero {w : List Bool} (hlen : w.length = 7)
    (hsuf : [true, false, true, true, false] <:+ w) :
    w.IsFactorOfInf vonNeumannWord ↔ w = [false, true, true, false, true, true, false] := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸
    isFactorOfInf_of_infix_iterWord_three (by rw [vonNeumannSubst_iterWord_true_three]; decide)⟩
  rcases hsuf with ⟨s, rfl⟩; rcases s with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, s⟩⟩⟩
  all_goals try (simp at hlen; done)
  cases b₁
  · exact absurd (hw.of_infix ⟨[b₀], [true, true, false], rfl⟩) not_isFactorOfInf_zero_one_zero
  · cases b₀ <;>
      [rfl; exact absurd (hw.of_infix ⟨[], [false, true, true, false], rfl⟩)
        not_isFactorOfInf_one_one_one]

/-- Combined unique left-extension characterizations in the von Neumann language for `11`
(`011`), `101` (`001101`), and `10110` (`0110110`). -/
theorem lem_wordscases :
    (∀ w : List Bool, w.length = 3 → [true, true] <:+ w →
      (w.IsFactorOfInf vonNeumannWord ↔ w = [false, true, true])) ∧
    (∀ w : List Bool, w.length = 6 → [true, false, true] <:+ w →
      (w.IsFactorOfInf vonNeumannWord ↔ w = [false, false, true, true, false, true])) ∧
    (∀ w : List Bool, w.length = 7 → [true, false, true, true, false] <:+ w →
      (w.IsFactorOfInf vonNeumannWord ↔
        w = [false, true, true, false, true, true, false])) :=
  ⟨fun _ ↦ lem_wordscases_one_one, fun _ ↦ lem_wordscases_one_zero_one,
    fun _ ↦ lem_wordscases_one_zero_one_one_zero⟩

private lemma suffix_infSlice_sub {m d k : ℕ} {u : List Bool} (hm : d ≤ m)
    (h : List.infSlice vonNeumannWord m k = u) :
    u <:+ List.infSlice vonNeumannWord (m - d) (d + k) := by
  have hsplit := List.infSlice_add vonNeumannWord (m - d) d k
  rw [show m - d + d = m by omega, h] at hsplit
  exact ⟨List.infSlice vonNeumannWord (m - d) d, hsplit.symm⟩

/-- Positional left-extension of `11` in `vonNeumannWord` for `m ≥ 1`. -/
theorem infSlice_vonNeumannWord_sub_one_of_one_one {m : ℕ} (hm : 1 ≤ m)
    (h : List.infSlice vonNeumannWord m 2 = [true, true]) :
    List.infSlice vonNeumannWord (m - 1) 3 = [false, true, true] :=
  (lem_wordscases_one_one (List.length_infSlice _ _ _) (suffix_infSlice_sub hm h)).mp
    (List.isFactorOfInf_infSlice vonNeumannWord (m - 1) 3)

/-- Positional left-extension of `101` in `vonNeumannWord` for `m ≥ 3`. -/
theorem infSlice_vonNeumannWord_sub_three_of_one_zero_one {m : ℕ} (hm : 3 ≤ m)
    (h : List.infSlice vonNeumannWord m 3 = [true, false, true]) :
    List.infSlice vonNeumannWord (m - 3) 6 = [false, false, true, true, false, true] :=
  (lem_wordscases_one_zero_one (List.length_infSlice _ _ _) (suffix_infSlice_sub hm h)).mp
    (List.isFactorOfInf_infSlice vonNeumannWord (m - 3) 6)

/-- Positional left-extension of `10110` in `vonNeumannWord` for `m ≥ 2`. -/
theorem infSlice_vonNeumannWord_sub_two_of_one_zero_one_one_zero {m : ℕ} (hm : 2 ≤ m)
    (h : List.infSlice vonNeumannWord m 5 = [true, false, true, true, false]) :
    List.infSlice vonNeumannWord (m - 2) 7 = [false, true, true, false, true, true, false] :=
  (lem_wordscases_one_zero_one_one_zero (List.length_infSlice _ _ _) (suffix_infSlice_sub hm h)).mp
    (List.isFactorOfInf_infSlice vonNeumannWord (m - 2) 7)

/-- The six suffix leaves `00`, `11`, `001`, `101`, `00110`, and `10110` of the Figure 4 tree
partitioning the language of `vonNeumannWord` at length at least `6`. -/
@[expose] def vonNeumannPrefixCases : List (List Bool) :=
  [[false, false], [true, true], [false, false, true], [true, false, true],
   [false, false, true, true, false], [true, false, true, true, false]]

/-- Definitional unfolding of `vonNeumannPrefixCases`. -/
lemma vonNeumannPrefixCases_def :
    vonNeumannPrefixCases =
      [[false, false], [true, true], [false, false, true], [true, false, true],
       [false, false, true, true, false], [true, false, true, true, false]] := by rfl

private lemma length_le_six_of_mem_prefixCases {p : List Bool}
    (hp : p ∈ vonNeumannPrefixCases) : p.length ≤ 6 := by revert p; decide

private lemma suffix_iff_suffix_drop_six {p w : List Bool} (hp : p.length ≤ 6)
    (hw : 6 ≤ w.length) : p <:+ w ↔ p <:+ w.drop (w.length - 6) := by
  refine ⟨?_, fun h ↦ h.trans ⟨w.take (w.length - 6), List.take_append_drop _ _⟩⟩
  rintro ⟨s, rfl⟩
  have hle : (s ++ p).length - 6 ≤ s.length := by simp only [List.length_append]; omega
  rw [List.drop_append, Nat.sub_eq_zero_of_le hle, List.drop_zero]
  exact List.suffix_append _ _

private lemma prefixTree_bool_check :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
      ¬ [false, true, false] <:+: [b₀, b₁, b₂, b₃, b₄, b₅] →
      ¬ [true, true, true] <:+: [b₀, b₁, b₂, b₃, b₄, b₅] →
      ¬ [true, false, true, true, false, true] <:+: [b₀, b₁, b₂, b₃, b₄, b₅] →
      ∃ p ∈ vonNeumannPrefixCases, p <:+ [b₀, b₁, b₂, b₃, b₄, b₅] ∧
        ∀ q ∈ vonNeumannPrefixCases, q <:+ [b₀, b₁, b₂, b₃, b₄, b₅] → q = p := by decide

/-- Every factor `w` of `vonNeumannWord` of length at least `6` ends with a unique suffix from
`vonNeumannPrefixCases` (Figure 4). -/
theorem vonNeumann_prefixTree_cases {w : List Bool}
    (hw : w.IsFactorOfInf vonNeumannWord) (hlen : 6 ≤ w.length) :
    ∃! p : List Bool, p ∈ vonNeumannPrefixCases ∧ p <:+ w := by
  have hv_fac : (w.drop (w.length - 6)).IsFactorOfInf vonNeumannWord :=
    hw.of_infix ⟨w.take (w.length - 6), [], by rw [List.append_nil, List.take_append_drop]⟩
  have hv_len : (w.drop (w.length - 6)).length = 6 := by rw [List.length_drop]; omega
  rcases hdrop : w.drop (w.length - 6) with
    _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | ⟨b₅, _ | _⟩⟩⟩⟩⟩⟩
  all_goals simp only [hdrop, List.length_cons, List.length_nil] at hv_len; try omega
  rw [hdrop] at hv_fac
  obtain ⟨p, hp_mem, hp_suf, hp_uniq⟩ := prefixTree_bool_check b₀ b₁ b₂ b₃ b₄ b₅
    (fun h ↦ not_isFactorOfInf_zero_one_zero (hv_fac.of_infix h))
    (fun h ↦ not_isFactorOfInf_one_one_one (hv_fac.of_infix h))
    (fun h ↦ not_isFactorOfInf_one_zero_one_one_zero_one (hv_fac.of_infix h))
  refine ⟨p, ⟨hp_mem, ?_⟩, fun q ⟨hq_mem, hq_suf⟩ ↦ hp_uniq q hq_mem ?_⟩
  · rwa [suffix_iff_suffix_drop_six (length_le_six_of_mem_prefixCases hp_mem) hlen, hdrop]
  · rwa [suffix_iff_suffix_drop_six (length_le_six_of_mem_prefixCases hq_mem) hlen,
      hdrop] at hq_suf

private def vonNeumannPalin : ℕ → List Bool
  | 0 => [true]
  | k + 1 => vonNeumannPalin k ++ List.replicate k false ++ vonNeumannPalin k

private lemma iterWord_true_eq_palin (k : ℕ) :
    vonNeumannSubst.iterWord true k = vonNeumannPalin k ++ List.replicate k false := by
  induction k with
  | zero => simp [vonNeumannPalin]
  | succ k ih =>
    rw [vonNeumannSubst_iterWord_true_succ, ih]
    simp only [vonNeumannPalin, List.replicate_succ', List.append_assoc]

private lemma reverse_vonNeumannPalin (k : ℕ) :
    (vonNeumannPalin k).reverse = vonNeumannPalin k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [vonNeumannPalin, List.reverse_append, List.reverse_replicate, ih,
      List.append_assoc]

/-- The factor language of `vonNeumannWord` is closed under word reversal. -/
theorem isFactorOfInf_reverse_vonNeumannWord {u : List Bool}
    (hu : u.IsFactorOfInf vonNeumannWord) : u.reverse.IsFactorOfInf vonNeumannWord := by
  rw [vonNeumannWord_def,
    WordMorphism.IsProlongable.isFactorOfInf_iff_exists_iterWord
      isProlongable_vonNeumannSubst] at hu ⊢
  obtain ⟨k, hk⟩ := hu
  have hpal : vonNeumannPalin (k + 1) =
      vonNeumannSubst.iterWord true k ++ vonNeumannPalin k := by
    simp only [vonNeumannPalin, iterWord_true_eq_palin, List.append_assoc]
  have hrev : u.reverse <:+: vonNeumannPalin (k + 1) := by
    rw [← reverse_vonNeumannPalin (k + 1)]
    exact List.reverse_infix.mpr (hk.trans ⟨[], vonNeumannPalin k, hpal.symm⟩)
  refine ⟨k + 1, hrev.trans ?_⟩
  rw [iterWord_true_eq_palin (k + 1)]; exact (List.prefix_append _ _).isInfix

end LanguageAndPrefixTree

section LeftBorderAndSumsetAA

open scoped Pointwise

private lemma blockOffset_six_eq_fourteen :
    (vonNeumannSubst.expand (List.infPrefix vonNeumannWord 6)).length = 14 := by
  have h7 := WordMorphism.infPrefix_fixedPoint_iterWord isProlongable_vonNeumannSubst 2
  rw [← vonNeumannWord_def, (by decide : (vonNeumannSubst.iterWord true 2).length = 7)] at h7
  rw [show List.infPrefix vonNeumannWord 6 = (vonNeumannSubst.iterWord true 2).take 6 by
    simpa [List.infPrefix_take] using congrArg (List.take 6) h7]; decide

private lemma six_le_block_of_fourteen_le {y m r : ℕ} (hy14 : 14 ≤ y)
    (hr : r < (vonNeumannSubst.mapLetter (vonNeumannWord m)).length)
    (hy : y = (vonNeumannSubst.expand (List.infPrefix vonNeumannWord m)).length + r) : 6 ≤ m := by
  by_contra hlt
  have hexp : (vonNeumannSubst.expand (List.infPrefix vonNeumannWord (m + 1))).length =
      (vonNeumannSubst.expand (List.infPrefix vonNeumannWord m)).length +
        (vonNeumannSubst.mapLetter (vonNeumannWord m)).length := by
    rw [List.infPrefix_succ, WordMorphism.expand_append, WordMorphism.expand_singleton,
      List.length_append]
  have hle14 : (vonNeumannSubst.expand (List.infPrefix vonNeumannWord (m + 1))).length ≤ 14 :=
    blockOffset_six_eq_fourteen ▸ (vonNeumannSubst.expand_prefix_of_prefix
      (List.infPrefix_prefix_of_le (by omega : m + 1 ≤ 6))).length_le
  omega

private lemma length_expand_infSlice_seven {m : ℕ} (hm : 6 ≤ m) :
    (vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 7)).length =
      (vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 6)).length +
        (vonNeumannSubst.mapLetter (vonNeumannWord m)).length := by
  have hs7 := List.infSlice_succ vonNeumannWord (m - 6) 6
  rw [show m - 6 + 6 = m by omega] at hs7
  rw [hs7, WordMorphism.expand_append, WordMorphism.expand_singleton, List.length_append]

private lemma vonNeumannWord_sevenBlock_sub {m r i : ℕ} (hm : 6 ≤ m)
    (hr : r < (vonNeumannSubst.mapLetter (vonNeumannWord m)).length)
    (hi : i ≤ (vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 6)).length + r) :
    vonNeumannWord ((vonNeumannSubst.expand (List.infPrefix vonNeumannWord m)).length + r - i) =
      (vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 7))[
        (vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 6)).length + r - i]'(by
          rw [length_expand_infSlice_seven hm]; omega) := by
  set V := vonNeumannSubst.expand (List.infPrefix vonNeumannWord (m - 6))
  set u_prev := vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 6)
  set W := vonNeumannSubst.expand (List.infSlice vonNeumannWord (m - 6) 7)
  have hW_len : W.length = u_prev.length + (vonNeumannSubst.mapLetter (vonNeumannWord m)).length :=
    length_expand_infSlice_seven hm
  have hm_eq : List.infPrefix vonNeumannWord m =
      List.infPrefix vonNeumannWord (m - 6) ++ List.infSlice vonNeumannWord (m - 6) 6 := by
    simpa only [show m - 6 + 6 = m by omega] using List.infPrefix_add vonNeumannWord (m - 6) 6
  have hm1_eq : vonNeumannSubst.expand (List.infPrefix vonNeumannWord (m + 1)) = V ++ W := by
    rw [show List.infPrefix vonNeumannWord (m + 1) = List.infPrefix vonNeumannWord (m - 6) ++
      List.infSlice vonNeumannWord (m - 6) 7 by
        simpa only [show m - 6 + 7 = m + 1 by omega] using
          List.infPrefix_add vonNeumannWord (m - 6) 7, WordMorphism.expand_append]
  have hexp := WordMorphism.IsProlongable.expand_infPrefix_eq_infPrefix
    isProlongable_vonNeumannSubst (m + 1)
  rw [← vonNeumannWord_def] at hexp
  have hlen_m : (vonNeumannSubst.expand (List.infPrefix vonNeumannWord m)).length =
      V.length + u_prev.length := by rw [hm_eq, WordMorphism.expand_append, List.length_append]
  have hidx_lt : V.length + (u_prev.length + r - i) <
      (vonNeumannSubst.expand (List.infPrefix vonNeumannWord (m + 1))).length := by
    rw [hm1_eq, List.length_append]; omega
  have hget := congrArg (fun l ↦ l[V.length + (u_prev.length + r - i)]?) hexp
  rw [List.getElem?_eq_getElem hidx_lt,
    List.getElem?_eq_getElem (by rwa [List.length_infPrefix]), Option.some_inj,
    List.getElem_infPrefix] at hget
  rw [show (vonNeumannSubst.expand (List.infPrefix vonNeumannWord m)).length + r - i =
      V.length + (u_prev.length + r - i) by rw [hlen_m]; omega, ← hget]
  simp only [hm1_eq, List.getElem_append_right (Nat.le_add_right V.length _),
    Nat.add_sub_cancel_left, W, u_prev]

/-- Verification across all `7`-block contexts avoiding `010`, `111`, and `101101`: for each
leaf `p ∈ vonNeumannPrefixCases` matching the `6`-block suffix `[b₁, b₂, b₃, b₄, b₅, b₆]`, the
forced predecessor blocks from Lemma 2 hold and every local offset `r` hits `false` in both
`vonNeumannSubst.iterWord true 3` and `vonNeumannSubst.expand [b₀, b₁, b₂, b₃, b₄, b₅, b₆]` at a
column in `{2, 5, 6, 9, 12, 14}`. -/
theorem vonNeumann_figures_five_six_cases (b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool)
    (h010 : ¬ [false, true, false] <:+: [b₀, b₁, b₂, b₃, b₄, b₅, b₆])
    (h111 : ¬ [true, true, true] <:+: [b₀, b₁, b₂, b₃, b₄, b₅, b₆])
    (h101101 : ¬ [true, false, true, true, false, true] <:+: [b₀, b₁, b₂, b₃, b₄, b₅, b₆])
    (p : List Bool) (hp : p ∈ vonNeumannPrefixCases)
    (hsuf : p <:+ [b₁, b₂, b₃, b₄, b₅, b₆]) :
    ((p = [true, true] → b₄ = false) ∧
     (p = [true, false, true] →
        [b₁, b₂, b₃, b₄, b₅, b₆] = [false, false, true, true, false, true]) ∧
     (p = [true, false, true, true, false] →
        [b₀, b₁, b₂, b₃, b₄, b₅, b₆] = [false, true, true, false, true, true, false])) ∧
    ∀ r : Fin 3, r.1 < (vonNeumannSubst.mapLetter b₆).length →
      ∃ i ∈ ([2, 5, 6, 9, 12, 14] : List ℕ),
        i < 15 ∧ i ≤ (vonNeumannSubst.expand [b₀, b₁, b₂, b₃, b₄, b₅]).length + r.1 ∧
        (vonNeumannSubst.iterWord true 3)[i]? = some false ∧
        (vonNeumannSubst.expand [b₀, b₁, b₂, b₃, b₄, b₅, b₆])[
          (vonNeumannSubst.expand [b₀, b₁, b₂, b₃, b₄, b₅]).length + r.1 - i]? =
          some false := by
  simp only [vonNeumannPrefixCases_def, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert b₀ b₁ b₂ b₃ b₄ b₅ b₆ h010 h111 h101101 hsuf; decide)

private lemma infSlice_seven_eq_list (m : ℕ) :
    List.infSlice vonNeumannWord (m - 6) 7 =
      [vonNeumannWord (m - 6), vonNeumannWord (m - 6 + 1), vonNeumannWord (m - 6 + 2),
       vonNeumannWord (m - 6 + 3), vonNeumannWord (m - 6 + 4), vonNeumannWord (m - 6 + 5),
       vonNeumannWord (m - 6 + 6)] := by
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [List.length_infSlice] at hj₁; rw [List.getElem_infSlice]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- For every `n ≥ 16`, the antidiagonal `n` of `vonNeumannWord × vonNeumannWord` crosses `symA`
in one of the `15` leftmost columns `i ∈ {2, 5, 6, 9, 12, 14}` (`i < 15`). -/
theorem vonNeumann_leftBorder_symA_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) :
    ∃ i < 15, i < n - 1 ∧
      prodArray vonNeumannWord vonNeumannWord i (n - 2 - i) = symA := by
  obtain ⟨m, r, hr', hy'⟩ :=
    WordMorphism.IsProlongable.exists_fixedPoint_pow_blockOffset
      isProlongable_vonNeumannSubst (by decide : 0 < 1) (n - 2)
  rw [WordMorphism.iterWord_one, ← vonNeumannWord_def] at hr'
  rw [WordMorphism.pow_one, ← vonNeumannWord_def] at hy'
  have hm6 : 6 ≤ m := six_le_block_of_fourteen_le (by omega) hr' hy'
  have hr3 : r < 3 := by
    cases hbm : vonNeumannWord m <;> rw [hbm] at hr' <;> simp at hr' <;> omega
  have hw7_fac : (List.infSlice vonNeumannWord (m - 6) 7).IsFactorOfInf vonNeumannWord :=
    List.isFactorOfInf_infSlice vonNeumannWord (m - 6) 7
  have hw7_eq := infSlice_seven_eq_list m
  rw [show m - 6 + 6 = m by omega] at hw7_eq; rw [hw7_eq] at hw7_fac
  have hs6'_eq : List.infSlice vonNeumannWord (m - 5) 6 =
      [vonNeumannWord (m - 6 + 1), vonNeumannWord (m - 6 + 2), vonNeumannWord (m - 6 + 3),
       vonNeumannWord (m - 6 + 4), vonNeumannWord (m - 6 + 5), vonNeumannWord m] := by
    rw [show List.infSlice vonNeumannWord (m - 5) 6 = (List.infSlice vonNeumannWord
      (m - 6) 7).drop 1 by rw [List.infSlice_drop, show m - 6 + 1 = m - 5 by omega], hw7_eq]; rfl
  obtain ⟨p, ⟨hp_mem, hp_suf⟩, _⟩ := vonNeumann_prefixTree_cases
    (List.isFactorOfInf_infSlice vonNeumannWord (m - 5) 6) (by simp)
  rw [hs6'_eq] at hp_suf
  obtain ⟨i, _, hi15, hi_le, hcol, hrow⟩ := (vonNeumann_figures_five_six_cases
    (vonNeumannWord (m - 6)) (vonNeumannWord (m - 6 + 1)) (vonNeumannWord (m - 6 + 2))
    (vonNeumannWord (m - 6 + 3)) (vonNeumannWord (m - 6 + 4)) (vonNeumannWord (m - 6 + 5))
    (vonNeumannWord m)
    (fun h ↦ not_isFactorOfInf_zero_one_zero (hw7_fac.of_infix h))
    (fun h ↦ not_isFactorOfInf_one_one_one (hw7_fac.of_infix h))
    (fun h ↦ not_isFactorOfInf_one_zero_one_one_zero_one (hw7_fac.of_infix h))
    p hp_mem hp_suf).2 ⟨r, hr3⟩ hr'
  dsimp only at hi_le hrow
  have hs6_eq : List.infSlice vonNeumannWord (m - 6) 6 =
      [vonNeumannWord (m - 6), vonNeumannWord (m - 6 + 1), vonNeumannWord (m - 6 + 2),
       vonNeumannWord (m - 6 + 3), vonNeumannWord (m - 6 + 4), vonNeumannWord (m - 6 + 5)] := by
    simpa [List.infSlice_take] using congrArg (List.take 6) hw7_eq
  rw [← hs6_eq] at hi_le hrow; rw [← hw7_eq] at hrow
  have hcol_val : vonNeumannWord i = false := by
    rw [vonNeumannWord_eq_iterWord_three_getElem hi15]
    rw [List.getElem?_eq_getElem (by rwa [length_vonNeumannSubst_iterWord_true_three]),
      Option.some_inj] at hcol; exact hcol
  have hrow_val : vonNeumannWord (n - 2 - i) = false := by
    rw [hy', vonNeumannWord_sevenBlock_sub hm6 hr' hi_le]
    rw [List.getElem?_eq_getElem (by rw [length_expand_infSlice_seven hm6]; omega),
      Option.some_inj] at hrow; exact hrow
  exact ⟨i, hi15, by omega, by rw [prodArray_apply, hcol_val, hrow_val, symA_def]⟩

/-- For every `n ≥ 16`, `symA` occurs in the 1-based diagonal word
`List.diagWord₁ (prodArray vonNeumannWord vonNeumannWord) n`. -/
theorem symA_mem_diagWord₁_vonNeumann_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) :
    symA ∈ List.diagWord₁ (prodArray vonNeumannWord vonNeumannWord) n := by
  obtain ⟨i, _, hi_lt, hsym⟩ := vonNeumann_leftBorder_symA_of_ge_sixteen hn
  exact List.mem_diagWord₁.mpr ⟨i, hi_lt, hsym⟩

private lemma symA_mem_diagWord₁_vonNeumann_small_check : ∀ n : Fin 16,
    (symA ∈ (List.range (n.1 - 1)).filterMap (fun i ↦
      (directProdIter vonNeumannSubst vonNeumannSubst true true 3)[i]?.bind
        (·[n.1 - 2 - i]?))) ↔ n.1 ∈ ([6, 9, 10, 12, 13, 14] : List ℕ) := by decide

/-- Exact classification of `symA` in the initial diagonal words `d_n` for `n ≤ 15`. -/
theorem symA_mem_diagWord₁_vonNeumann_le_fifteen {n : ℕ} (hn : n ≤ 15) :
    symA ∈ List.diagWord₁ (prodArray vonNeumannWord vonNeumannWord) n ↔
      n ∈ ([6, 9, 10, 12, 13, 14] : List ℕ) := by
  rw [vonNeumannWord_def,
    diagWord₁_eq_directProdIter_diag isProlongable_vonNeumannSubst (k := 3)
      (by rw [length_vonNeumannSubst_iterWord_true_three]; omega)]
  exact symA_mem_diagWord₁_vonNeumann_small_check ⟨n, by omega⟩

/-- `1` does not belong to `vonNeumannA + vonNeumannA`. -/
theorem one_notMem_vonNeumannA_add : 1 ∉ vonNeumannA + vonNeumannA := by
  rw [vonNeumannA_def]; exact List.one_notMem_fiberPos₁_add _ _ false false

/-- Counterexample to the literal unrepaired `A + A` formula omitting `1` under positive-integer
indexing: `1` lies in `{n : ℕ | 1 ≤ n} \ {2, 3, 4, 5, 7, 8, 11, 15}` but not in
`vonNeumannA + vonNeumannA`. -/
theorem th_vN_AA_unrepaired_false :
    vonNeumannA + vonNeumannA ≠ {n : ℕ | 1 ≤ n} \ {2, 3, 4, 5, 7, 8, 11, 15} := fun heq ↦
  one_notMem_vonNeumannA_add (heq ▸ (by simp : 1 ∈ {n : ℕ | 1 ≤ n} \
    ({2, 3, 4, 5, 7, 8, 11, 15} : Set ℕ)))

/-- Exact determination of `A + A` for the von Neumann word:
`vonNeumannA + vonNeumannA = {n : ℕ | 1 ≤ n} \ {1, 2, 3, 4, 5, 7, 8, 11, 15}`. -/
theorem th_vN_AA :
    vonNeumannA + vonNeumannA = {n : ℕ | 1 ≤ n} \ {1, 2, 3, 4, 5, 7, 8, 11, 15} := by
  rw [vonNeumannA_def, fiberPos₁_false_add_self_eq_diagWord₁]; ext n
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hn15 : n ≤ 15
  · rw [symA_mem_diagWord₁_vonNeumann_le_fifteen hn15]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · exact ⟨fun _ ↦ by omega,
      fun _ ↦ ⟨by omega, symA_mem_diagWord₁_vonNeumann_of_ge_sixteen (by omega)⟩⟩

/-- Equivalent `{n : ℕ | 2 ≤ n}` form of `vonNeumannA + vonNeumannA`. -/
theorem th_vN_AA_ge_two :
    vonNeumannA + vonNeumannA = {n : ℕ | 2 ≤ n} \ {2, 3, 4, 5, 7, 8, 11, 15} := by
  rw [th_vN_AA]; ext n
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

end LeftBorderAndSumsetAA

section SumsetBBAndMainTheorem

open scoped Pointwise

private lemma iterWord_true_succ_getElem_left {k x : ℕ}
    (hx : x < (vonNeumannSubst.iterWord true k).length) :
    (vonNeumannSubst.iterWord true (k + 1))[x]'(by
      rw [vonNeumannSubst_iterWord_true_succ, List.length_append, List.length_append]; omega) =
      (vonNeumannSubst.iterWord true k)[x] := by
  simp only [vonNeumannSubst_iterWord_true_succ]
  rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hx]

private lemma iterWord_true_succ_getElem_mid {k x : ℕ}
    (hx : x < (vonNeumannSubst.iterWord true k).length) :
    (vonNeumannSubst.iterWord true (k + 1))[(vonNeumannSubst.iterWord true k).length + x]'(by
      rw [vonNeumannSubst_iterWord_true_succ, List.length_append, List.length_append]; omega) =
      (vonNeumannSubst.iterWord true k)[x] := by
  simp only [vonNeumannSubst_iterWord_true_succ]
  rw [List.getElem_append_left (by rw [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

/-- Self-similar `1`-pair covering on iterates of `vonNeumannSubst`: for every
`s ≤ 2^(k+1) - 2`, there exist indices `i, j < 2^(k+1) - 1` with `i + j = s` at both of which
`vonNeumannSubst.iterWord true k` has letter `true`. -/
theorem exists_true_pair_iter_vonNeumann (k : ℕ) {s : ℕ} (hs : s ≤ 2 ^ (k + 1) - 2) :
    ∃ (i j : ℕ) (hi : i < (vonNeumannSubst.iterWord true k).length)
      (hj : j < (vonNeumannSubst.iterWord true k).length),
      i + j = s ∧ (vonNeumannSubst.iterWord true k)[i] = true ∧
        (vonNeumannSubst.iterWord true k)[j] = true := by
  induction k generalizing s with
  | zero => obtain rfl : s = 0 := (by omega); exact ⟨0, 0, by decide, by decide, rfl, rfl, rfl⟩
  | succ k ih =>
    let L := (vonNeumannSubst.iterWord true k).length
    have hu_len : L = 2 ^ (k + 1) - 1 := length_vonNeumannSubst_iterWord_true k
    have hpow_ge : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.one_le_pow k 2 (by decide); rw [Nat.pow_succ]; omega
    have hpow_next := Nat.pow_succ 2 (k + 1)
    have hU_len : (vonNeumannSubst.iterWord true (k + 1)).length = 2 * L + 1 := by
      rw [vonNeumannSubst_iterWord_true_succ, List.length_append, List.length_append]
      simp only [List.length_singleton]; change L + L + 1 = 2 * L + 1; omega
    by_cases hs1 : s < L
    · obtain ⟨i, j, hi, hj, hij, hti, htj⟩ := ih (s := s) (by omega)
      exact ⟨i, j, by omega, by omega, hij,
        (iterWord_true_succ_getElem_left hi).trans hti,
        (iterWord_true_succ_getElem_left hj).trans htj⟩
    · by_cases hs2 : s < 2 * L
      · obtain ⟨i, j, hi, hj, hij, hti, htj⟩ := ih (s := s - L) (by omega)
        exact ⟨L + i, j, by omega, by omega, by omega,
          (iterWord_true_succ_getElem_mid hi).trans hti,
          (iterWord_true_succ_getElem_left hj).trans htj⟩
      · obtain ⟨i, _, hi, _, hij, hti, _⟩ := ih (s := 0) (Nat.zero_le _)
        obtain rfl : i = 0 := by omega
        exact ⟨L + 0, L + 0, by omega, by omega, by omega,
          (iterWord_true_succ_getElem_mid hi).trans hti,
          (iterWord_true_succ_getElem_mid hi).trans hti⟩

private lemma add_two_le_two_pow_add_two (s : ℕ) : s + 2 ≤ 2 ^ (s + 2) := by
  induction s with
  | zero => decide
  | succ s ih => rw [show s + 1 + 2 = s + 2 + 1 by omega, Nat.pow_succ]; omega

/-- Exact determination of `B + B` for the von Neumann word:
`vonNeumannB + vonNeumannB = {n : ℕ | 1 ≤ n} \ {1}`. -/
theorem th_vN_BB : vonNeumannB + vonNeumannB = {n : ℕ | 1 ≤ n} \ {1} := by
  ext n; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hn ↦ ?_, fun ⟨hn1, hne1⟩ ↦ ?_⟩
  · rw [vonNeumannB_def, fiberPos₁_true_add_self_eq_diagWord₁, Set.mem_ofPred_eq] at hn; omega
  · have hpow := add_two_le_two_pow_add_two (n - 2)
    rw [show n - 2 + 2 = n - 1 + 1 by omega] at hpow
    obtain ⟨i, j, hi, hj, hij, hti, htj⟩ :=
      exists_true_pair_iter_vonNeumann (n - 1) (s := n - 2) (by omega)
    have hwi : vonNeumannWord i = true :=
      (WordMorphism.getElem_iterWord_eq_fixedPoint
        isProlongable_vonNeumannSubst (n - 1) hi).symm.trans hti
    have hwj : vonNeumannWord j = true :=
      (WordMorphism.getElem_iterWord_eq_fixedPoint
        isProlongable_vonNeumannSubst (n - 1) hj).symm.trans htj
    exact Set.mem_add.mpr ⟨i + 1, (List.succ_mem_fiberPos₁ vonNeumannWord true i).mpr hwi,
      j + 1, (List.succ_mem_fiberPos₁ vonNeumannWord true j).mpr hwj, by omega⟩

/-- Sumsets of the von Neumann word:
`A + A = {n : ℕ | 1 ≤ n} \ {1, 2, 3, 4, 5, 7, 8, 11, 15}` and
`B + B = {n : ℕ | 1 ≤ n} \ {1}`. -/
theorem th_vN :
    vonNeumannA + vonNeumannA = {n : ℕ | 1 ≤ n} \ {1, 2, 3, 4, 5, 7, 8, 11, 15} ∧
      vonNeumannB + vonNeumannB = {n : ℕ | 1 ≤ n} \ {1} :=
  ⟨th_vN_AA, th_vN_BB⟩

end SumsetBBAndMainTheorem

end Papers.arxiv_2105_04959
