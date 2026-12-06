module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.InfiniteWord

/-!
# Balanced Binary Words, Mechanical Codings, and Rotation Realization

This module formalizes the foundational definitions and properties of balanced binary words over
$\{0, 1\}$ (`Bool`), lower and upper mechanical words, rotation coding via fractional parts, and
the simultaneous mechanical realization of finite balanced words:

1. **Finite, right-infinite, and bi-infinite binary words & balancedness**:
   `Papers.arxiv_2103_13619.IsFactorOfNatWord`, `Papers.arxiv_2103_13619.IsFactorOfIntWord`,
   `Papers.arxiv_2103_13619.IsBalancedWord`, `Papers.arxiv_2103_13619.IsBalancedNatWord`,
   `Papers.arxiv_2103_13619.IsBalancedIntWord`, `Papers.arxiv_2103_13619.balancedWords`, and
   `Papers.arxiv_2103_13619.IsSturmianNatWord`.
2. **Lower and upper mechanical codings & rotation coding**:
   `Papers.arxiv_2103_13619.lowerMechInt`, `Papers.arxiv_2103_13619.lowerMechSeq`,
   `Papers.arxiv_2103_13619.upperMechInt`, `Papers.arxiv_2103_13619.upperMechSeq`,
   `Papers.arxiv_2103_13619.lowerMechWord`, `Papers.arxiv_2103_13619.upperMechWord`,
   `Papers.arxiv_2103_13619.lowerMechWordShift`,
   `Papers.arxiv_2103_13619.upperMechWordShift`, integer-intercept periodicity
   `Papers.arxiv_2103_13619.lowerMechSeq_add_int` and
   `Papers.arxiv_2103_13619.upperMechSeq_add_int`, index-shift identities
   `Papers.arxiv_2103_13619.lowerMechWordShift_eq_lowerMechWord` and
   `Papers.arxiv_2103_13619.upperMechWordShift_eq_upperMechWord`, and the rotation coding
   characterizations `Papers.arxiv_2103_13619.lowerMechSeq_eq_true_iff_le_fract` and
   `Papers.arxiv_2103_13619.upperMechSeq_eq_true_iff_fract`.
3. **Balancedness of mechanical words & finite balanced word realization**:
   slice `1`-count formulas `Papers.arxiv_2103_13619.countTrue_infSlice_lowerMechSeq` and
   `Papers.arxiv_2103_13619.countTrue_infSlice_upperMechSeq`, balancedness of infinite and
   finite mechanical words `Papers.arxiv_2103_13619.isBalancedNatWord_lowerMechSeq`,
   `Papers.arxiv_2103_13619.isBalancedNatWord_upperMechSeq`,
   `Papers.arxiv_2103_13619.isBalancedWord_lowerMechWord`, and
   `Papers.arxiv_2103_13619.isBalancedWord_upperMechWord`, prefix/slice `1`-count helpers
   `Papers.arxiv_2103_13619.take_countTrue_add` and
   `Papers.arxiv_2103_13619.balanced_slope_ineq_aux`, and simultaneous realization of every
   finite balanced word by lower and upper mechanical words
   `Papers.arxiv_2103_13619.exists_mech_eq_of_isBalancedWord` and
   `Papers.arxiv_2103_13619.exists_mechShift_eq_of_isBalancedWord`.

## Main declarations

- `Papers.arxiv_2103_13619.IsFactorOfNatWord`, `Papers.arxiv_2103_13619.IsFactorOfIntWord`
- `Papers.arxiv_2103_13619.IsBalancedWord`, `Papers.arxiv_2103_13619.IsBalancedNatWord`,
  `Papers.arxiv_2103_13619.IsBalancedIntWord`, `Papers.arxiv_2103_13619.balancedWords`,
  `Papers.arxiv_2103_13619.IsSturmianNatWord`
- `Papers.arxiv_2103_13619.lowerMechInt`, `Papers.arxiv_2103_13619.lowerMechSeq`,
  `Papers.arxiv_2103_13619.upperMechInt`, `Papers.arxiv_2103_13619.upperMechSeq`,
  `Papers.arxiv_2103_13619.lowerMechWord`, `Papers.arxiv_2103_13619.upperMechWord`,
  `Papers.arxiv_2103_13619.lowerMechWordShift`, `Papers.arxiv_2103_13619.upperMechWordShift`
- `Papers.arxiv_2103_13619.lowerMechSeq_add_int`,
  `Papers.arxiv_2103_13619.upperMechSeq_add_int`,
  `Papers.arxiv_2103_13619.lowerMechWordShift_eq_lowerMechWord`,
  `Papers.arxiv_2103_13619.upperMechWordShift_eq_upperMechWord`
- `Papers.arxiv_2103_13619.lowerMechSeq_eq_true_iff_le_fract`,
  `Papers.arxiv_2103_13619.upperMechSeq_eq_true_iff_fract`
- `Papers.arxiv_2103_13619.countTrue_infSlice_lowerMechSeq`,
  `Papers.arxiv_2103_13619.countTrue_infSlice_upperMechSeq`,
  `Papers.arxiv_2103_13619.isBalancedNatWord_lowerMechSeq`,
  `Papers.arxiv_2103_13619.isBalancedNatWord_upperMechSeq`,
  `Papers.arxiv_2103_13619.isBalancedWord_lowerMechWord`,
  `Papers.arxiv_2103_13619.isBalancedWord_upperMechWord`
- `Papers.arxiv_2103_13619.take_countTrue_add`,
  `Papers.arxiv_2103_13619.balanced_slope_ineq_aux`,
  `Papers.arxiv_2103_13619.exists_mech_eq_of_isBalancedWord`,
  `Papers.arxiv_2103_13619.exists_mechShift_eq_of_isBalancedWord`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 39–65) and Section 2
  (lines 207–225):
  - Binary words, factors, balancedness, $\mathcal{B}(n)$, and Sturmian words (Section 1,
    lines 39–46): `Papers.arxiv_2103_13619.IsFactorOfNatWord`,
    `Papers.arxiv_2103_13619.IsFactorOfIntWord`, `Papers.arxiv_2103_13619.IsBalancedWord`,
    `Papers.arxiv_2103_13619.IsBalancedNatWord`, `Papers.arxiv_2103_13619.IsBalancedIntWord`,
    `Papers.arxiv_2103_13619.balancedWords`, `Papers.arxiv_2103_13619.IsSturmianNatWord`.
  - Lower and upper mechanical words $s_n(\alpha, \rho)$ and $\hat{s}_n(\alpha, \rho)$, their
    balancedness, and simultaneous mechanical realization of finite balanced words (Section 1,
    lines 49–65): `Papers.arxiv_2103_13619.lowerMechInt`,
    `Papers.arxiv_2103_13619.lowerMechSeq`, `Papers.arxiv_2103_13619.upperMechInt`,
    `Papers.arxiv_2103_13619.upperMechSeq`, `Papers.arxiv_2103_13619.lowerMechWord`,
    `Papers.arxiv_2103_13619.upperMechWord`, `Papers.arxiv_2103_13619.lowerMechWordShift`,
    `Papers.arxiv_2103_13619.upperMechWordShift`,
    `Papers.arxiv_2103_13619.isBalancedNatWord_lowerMechSeq`,
    `Papers.arxiv_2103_13619.isBalancedNatWord_upperMechSeq`,
    `Papers.arxiv_2103_13619.isBalancedWord_lowerMechWord`,
    `Papers.arxiv_2103_13619.isBalancedWord_upperMechWord`,
    `Papers.arxiv_2103_13619.exists_mech_eq_of_isBalancedWord`,
    `Papers.arxiv_2103_13619.exists_mechShift_eq_of_isBalancedWord`.
  - Rotation coding of mechanical words via $R(x) = x + \alpha \pmod{1}$ (Section 2,
    lines 207–225): `Papers.arxiv_2103_13619.lowerMechSeq_eq_true_iff_le_fract`,
    `Papers.arxiv_2103_13619.upperMechSeq_eq_true_iff_fract`.

## Formalization Notes

None.
-/

public section

open List Finset Set Real

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Finite and Infinite Binary Words, Factors, and Balancedness -/

section WordsAndBalance

/-- A finite binary word `u : List Bool` is a factor of a right-infinite binary word
`w : ℕ → Bool` if `u` occurs as a contiguous slice `InfiniteWord.infSlice w i u.length`. -/
@[expose, nolint defsWithUnderscore]
def IsFactorOfNatWord (u : List Bool) (w : ℕ → Bool) : Prop :=
  ∃ i : ℕ, InfiniteWord.infSlice w i u.length = u

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsFactorOfNatWord`. -/
theorem isFactorOfNatWord_def (u : List Bool) (w : ℕ → Bool) :
    IsFactorOfNatWord u w = ∃ i : ℕ, InfiniteWord.infSlice w i u.length = u := rfl

/-- Characterization of `Papers.arxiv_2103_13619.IsFactorOfNatWord` via `List.ofFn`. -/
@[simp, grind =]
theorem isFactorOfNatWord_iff {u : List Bool} {w : ℕ → Bool} :
    IsFactorOfNatWord u w ↔ ∃ i : ℕ, List.ofFn (fun k : Fin u.length ↦ w (i + k)) = u := Iff.rfl

/-- A finite binary word `u : List Bool` is a factor of a bi-infinite binary word
`w : ℤ → Bool` if `u` occurs as a contiguous slice `InfiniteWord.biSlice w i u.length`. -/
@[expose, nolint defsWithUnderscore]
def IsFactorOfIntWord (u : List Bool) (w : ℤ → Bool) : Prop :=
  ∃ i : ℤ, InfiniteWord.biSlice w i u.length = u

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsFactorOfIntWord`. -/
theorem isFactorOfIntWord_def (u : List Bool) (w : ℤ → Bool) :
    IsFactorOfIntWord u w = ∃ i : ℤ, InfiniteWord.biSlice w i u.length = u := rfl

/-- Characterization of `Papers.arxiv_2103_13619.IsFactorOfIntWord`. -/
@[simp, grind =]
theorem isFactorOfIntWord_iff {u : List Bool} {w : ℤ → Bool} :
    IsFactorOfIntWord u w ↔ ∃ i : ℤ, InfiniteWord.biSlice w i u.length = u := Iff.rfl

/-- A finite binary word `x : List Bool` is balanced if any two factors `u, v <:+: x` of equal
length have `1`-counts differing by at most `1`. -/
@[expose, nolint defsWithUnderscore]
def IsBalancedWord (x : List Bool) : Prop :=
  ∀ u v : List Bool, u <:+: x → v <:+: x → u.length = v.length →
    |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsBalancedWord`. -/
theorem isBalancedWord_def (x : List Bool) :
    IsBalancedWord x = (∀ u v : List Bool, u <:+: x → v <:+: x → u.length = v.length →
      |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) := rfl

/-- Characterization of `Papers.arxiv_2103_13619.IsBalancedWord` via slice indices. -/
theorem isBalancedWord_iff_slices {x : List Bool} :
    IsBalancedWord x ↔
      ∀ i j k : ℕ, i + k ≤ x.length → j + k ≤ x.length →
        |(((x.drop i).take k).countTrue : ℤ) - (((x.drop j).take k).countTrue : ℤ)| ≤ 1 := by
  constructor
  · intro hx i j k hi hj
    have hu : (x.drop i).take k <:+: x := (List.take_prefix k (x.drop i)).isInfix.trans
      (List.drop_suffix i x).isInfix
    have hv : (x.drop j).take k <:+: x := (List.take_prefix k (x.drop j)).isInfix.trans
      (List.drop_suffix j x).isInfix
    have hlen : ((x.drop i).take k).length = ((x.drop j).take k).length := by
      simp only [List.length_take, List.length_drop]; omega
    exact hx _ _ hu hv hlen
  · intro hs u v hu hv huv
    rcases hu with ⟨a, b, rfl⟩
    rcases hv with ⟨c, d, hcd⟩
    have hlen_eq : (a ++ u ++ b).length = (c ++ v ++ d).length := congrArg List.length hcd.symm
    have hau : a.length + u.length ≤ (a ++ u ++ b).length := by simp
    have hcv : c.length + u.length ≤ (a ++ u ++ b).length := by
      rw [hlen_eq, huv]; simp
    have hu_eq : ((a ++ u ++ b).drop a.length).take u.length = u := by
      rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
    have hv_eq : ((a ++ u ++ b).drop c.length).take u.length = v := by
      rw [← hcd, List.append_assoc, List.drop_left' rfl, huv, List.take_left' rfl]
    rw [← hu_eq, ← hv_eq]
    exact hs a.length c.length u.length hau hcv

/-- Decidability of `Papers.arxiv_2103_13619.IsBalancedWord`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsBalancedWord : DecidablePred IsBalancedWord := fun x ↦
  decidable_of_iff
    (((List.range (x.length + 1)).all fun i ↦
      (List.range (x.length + 1)).all fun j ↦
        (List.range (x.length + 1)).all fun k ↦
          decide (i + k ≤ x.length → j + k ≤ x.length →
            ((((x.drop i).take k).countTrue : ℤ) -
              (((x.drop j).take k).countTrue : ℤ)).natAbs ≤ 1)) = true)
    ⟨fun h ↦ isBalancedWord_iff_slices.2 fun i j k hi hj ↦ by
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
        have hna := h i (by omega) j (by omega) k (by omega) hi hj
        rw [abs_le]; omega,
      fun h ↦ by
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        intro i _ j _ k _ hi hj
        have habs := abs_le.1 (isBalancedWord_iff_slices.1 h i j k hi hj)
        omega⟩

/-- A right-infinite binary word `w : ℕ → Bool` is balanced if any two factors of `w` of equal
length have `1`-counts differing by at most `1`. -/
@[expose, nolint defsWithUnderscore]
def IsBalancedNatWord (w : ℕ → Bool) : Prop :=
  ∀ u v : List Bool, IsFactorOfNatWord u w → IsFactorOfNatWord v w → u.length = v.length →
    |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsBalancedNatWord`. -/
theorem isBalancedNatWord_def (w : ℕ → Bool) :
    IsBalancedNatWord w = (∀ u v : List Bool, IsFactorOfNatWord u w → IsFactorOfNatWord v w →
      u.length = v.length → |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) := rfl

/-- Characterization of `Papers.arxiv_2103_13619.IsBalancedNatWord` via
`InfiniteWord.infSlice`. -/
@[simp, grind =]
theorem isBalancedNatWord_iff {w : ℕ → Bool} :
    IsBalancedNatWord w ↔
      ∀ i j k : ℕ,
        |((InfiniteWord.infSlice w i k).countTrue : ℤ) -
          ((InfiniteWord.infSlice w j k).countTrue : ℤ)| ≤ 1 := by
  constructor
  · intro hw i j k
    refine hw _ _ ⟨i, by simp⟩ ⟨j, by simp⟩ (by simp)
  · rintro hw u v ⟨i, hi⟩ ⟨j, hj⟩ huv
    have hlu : (InfiniteWord.infSlice w i u.length).length = u.length :=
      InfiniteWord.length_infSlice w i u.length
    rw [← hi, ← hj, huv]
    exact hw i j v.length

/-- A bi-infinite binary word `w : ℤ → Bool` is balanced if any two factors of `w` of equal
length have `1`-counts differing by at most `1`. -/
@[expose, nolint defsWithUnderscore]
def IsBalancedIntWord (w : ℤ → Bool) : Prop :=
  ∀ u v : List Bool, IsFactorOfIntWord u w → IsFactorOfIntWord v w → u.length = v.length →
    |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsBalancedIntWord`. -/
theorem isBalancedIntWord_def (w : ℤ → Bool) :
    IsBalancedIntWord w = (∀ u v : List Bool, IsFactorOfIntWord u w → IsFactorOfIntWord v w →
      u.length = v.length → |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) := rfl

/-- Characterization of `Papers.arxiv_2103_13619.IsBalancedIntWord` via `InfiniteWord.biSlice`. -/
@[simp, grind =]
theorem isBalancedIntWord_iff {w : ℤ → Bool} :
    IsBalancedIntWord w ↔
      ∀ i j : ℤ, ∀ k : ℕ,
        |((InfiniteWord.biSlice w i k).countTrue : ℤ) -
          ((InfiniteWord.biSlice w j k).countTrue : ℤ)| ≤ 1 := by
  constructor
  · intro hw i j k
    refine hw _ _ ⟨i, by simp⟩ ⟨j, by simp⟩ (by simp)
  · rintro hw u v ⟨i, hi⟩ ⟨j, hj⟩ huv
    rw [← hi, ← hj, huv]
    exact hw i j v.length

/-- The finite set $\mathcal{B}(n)$ of all balanced binary words of length `n`. -/
@[expose, nolint defsWithUnderscore]
def balancedWords (n : ℕ) : Finset (List Bool) :=
  (List.wordsOfLength Bool n).filter IsBalancedWord

/-- Definitional unfolding of `Papers.arxiv_2103_13619.balancedWords`. -/
theorem balancedWords_def (n : ℕ) :
    balancedWords n = (List.wordsOfLength Bool n).filter IsBalancedWord := rfl

/-- Membership characterization for `Papers.arxiv_2103_13619.balancedWords`. -/
@[simp, grind =]
theorem mem_balancedWords_iff {n : ℕ} {x : List Bool} :
    x ∈ balancedWords n ↔ x.length = n ∧ IsBalancedWord x := by
  rw [balancedWords_def, Finset.mem_filter, List.mem_wordsOfLength]

/-- A right-infinite binary word `w : ℕ → Bool` is Sturmian if it has exactly `n + 1` distinct
factors of length `n` for every `n : ℕ`. -/
@[expose, nolint defsWithUnderscore]
def IsSturmianNatWord (w : ℕ → Bool) : Prop :=
  ∀ n : ℕ, (InfiniteWord.oneSidedLanguageOfLength w n).ncard = n + 1

/-- Definitional unfolding of `Papers.arxiv_2103_13619.IsSturmianNatWord`. -/
theorem isSturmianNatWord_def (w : ℕ → Bool) :
    IsSturmianNatWord w =
      ∀ n : ℕ, (InfiniteWord.oneSidedLanguageOfLength w n).ncard = n + 1 := rfl

/-- Equivalence characterization of `Papers.arxiv_2103_13619.IsSturmianNatWord`. -/
@[simp, grind =]
theorem isSturmianNatWord_iff {w : ℕ → Bool} :
    IsSturmianNatWord w ↔ ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = n + 1 := Iff.rfl

end WordsAndBalance

/-! ### Section 2: Lower and Upper Mechanical Words and Rotation Coding -/

section MechanicalWords

/-- Integer-valued lower mechanical difference
$\lfloor \alpha(n+1)+\rho \rfloor - \lfloor \alpha n+\rho \rfloor$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerMechInt (α ρ : ℝ) (n : ℕ) : ℤ :=
  ⌊α * ((n + 1 : ℕ) : ℝ) + ρ⌋ - ⌊α * (n : ℝ) + ρ⌋

/-- Definitional unfolding of `Papers.arxiv_2103_13619.lowerMechInt`. -/
theorem lowerMechInt_def (α ρ : ℝ) (n : ℕ) :
    lowerMechInt α ρ n = ⌊α * ((n + 1 : ℕ) : ℝ) + ρ⌋ - ⌊α * (n : ℝ) + ρ⌋ := rfl

/-- Lower mechanical sequence $s_n(\alpha, \rho)$ on `Bool` (`true` iff the floor difference is
`1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerMechSeq (α ρ : ℝ) (n : ℕ) : Bool :=
  decide (lowerMechInt α ρ n = 1)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.lowerMechSeq`. -/
theorem lowerMechSeq_def (α ρ : ℝ) (n : ℕ) :
    lowerMechSeq α ρ n = decide (⌊α * ((n + 1 : ℕ) : ℝ) + ρ⌋ - ⌊α * (n : ℝ) + ρ⌋ = 1) := rfl

/-- Evaluation lemma for `Papers.arxiv_2103_13619.lowerMechSeq`. -/
@[simp, grind =]
theorem lowerMechSeq_apply (α ρ : ℝ) (n : ℕ) :
    lowerMechSeq α ρ n = decide (lowerMechInt α ρ n = 1) := rfl

/-- Integer-valued upper mechanical difference
$\lceil \alpha(n+1)+\rho \rceil - \lceil \alpha n+\rho \rceil$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperMechInt (α ρ : ℝ) (n : ℕ) : ℤ :=
  ⌈α * ((n + 1 : ℕ) : ℝ) + ρ⌉ - ⌈α * (n : ℝ) + ρ⌉

/-- Definitional unfolding of `Papers.arxiv_2103_13619.upperMechInt`. -/
theorem upperMechInt_def (α ρ : ℝ) (n : ℕ) :
    upperMechInt α ρ n = ⌈α * ((n + 1 : ℕ) : ℝ) + ρ⌉ - ⌈α * (n : ℝ) + ρ⌉ := rfl

/-- Upper mechanical sequence $\hat{s}_n(\alpha, \rho)$ on `Bool` (`true` iff the ceiling
difference is `1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperMechSeq (α ρ : ℝ) (n : ℕ) : Bool :=
  decide (upperMechInt α ρ n = 1)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.upperMechSeq`. -/
theorem upperMechSeq_def (α ρ : ℝ) (n : ℕ) :
    upperMechSeq α ρ n = decide (⌈α * ((n + 1 : ℕ) : ℝ) + ρ⌉ - ⌈α * (n : ℝ) + ρ⌉ = 1) := rfl

/-- Evaluation lemma for `Papers.arxiv_2103_13619.upperMechSeq`. -/
@[simp, grind =]
theorem upperMechSeq_apply (α ρ : ℝ) (n : ℕ) :
    upperMechSeq α ρ n = decide (upperMechInt α ρ n = 1) := rfl

/-- For $\alpha \in [0, 1]$, `Papers.arxiv_2103_13619.lowerMechInt α ρ n` takes values in
`{0, 1}`. -/
theorem lowerMechInt_mem_pair {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (n : ℕ) :
    lowerMechInt α ρ n ∈ ({0, 1} : Set ℤ) := by
  have h1 : α * (n : ℝ) + ρ ≤ α * ((n + 1 : ℕ) : ℝ) + ρ := by
    push_cast; linarith [hα.1]
  have h2 : α * ((n + 1 : ℕ) : ℝ) + ρ < ((⌊α * (n : ℝ) + ρ⌋ + 2 : ℤ) : ℝ) := by
    push_cast; linarith [hα.2, Int.lt_floor_add_one (α * (n : ℝ) + ρ)]
  have hlo : ⌊α * (n : ℝ) + ρ⌋ ≤ ⌊α * ((n + 1 : ℕ) : ℝ) + ρ⌋ := Int.floor_mono h1
  have hhi : ⌊α * ((n + 1 : ℕ) : ℝ) + ρ⌋ < ⌊α * (n : ℝ) + ρ⌋ + 2 := Int.floor_lt.2 h2
  rw [lowerMechInt_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- For $\alpha \in [0, 1]$, `Papers.arxiv_2103_13619.lowerMechInt α ρ n` equals
`if lowerMechSeq α ρ n then 1 else 0`. -/
theorem lowerMechInt_eq_ite {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (n : ℕ) :
    lowerMechInt α ρ n = if lowerMechSeq α ρ n then 1 else 0 := by
  rcases lowerMechInt_mem_pair hα ρ n with h | h
  · simp [lowerMechSeq_apply, h]
  · simp only [Set.mem_singleton_iff] at h; simp [lowerMechSeq_apply, h]

/-- For $\alpha \in [0, 1]$, `Papers.arxiv_2103_13619.upperMechInt α ρ n` takes values in
`{0, 1}`. -/
theorem upperMechInt_mem_pair {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (n : ℕ) :
    upperMechInt α ρ n ∈ ({0, 1} : Set ℤ) := by
  have h1 : α * (n : ℝ) + ρ ≤ α * ((n + 1 : ℕ) : ℝ) + ρ := by
    push_cast; linarith [hα.1]
  have h2 : ((⌈α * (n : ℝ) + ρ⌉ : ℤ) : ℝ) - 1 < α * (n : ℝ) + ρ := by
    linarith [Int.ceil_lt_add_one (α * (n : ℝ) + ρ)]
  have h3 : α * ((n + 1 : ℕ) : ℝ) + ρ ≤ ((⌈α * (n : ℝ) + ρ⌉ + 1 : ℤ) : ℝ) := by
    push_cast; linarith [hα.2, Int.le_ceil (α * (n : ℝ) + ρ)]
  have hlo : ⌈α * (n : ℝ) + ρ⌉ ≤ ⌈α * ((n + 1 : ℕ) : ℝ) + ρ⌉ := Int.ceil_mono h1
  have hhi : ⌈α * ((n + 1 : ℕ) : ℝ) + ρ⌉ ≤ ⌈α * (n : ℝ) + ρ⌉ + 1 := Int.ceil_le.2 h3
  rw [upperMechInt_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- For $\alpha \in [0, 1]$, `Papers.arxiv_2103_13619.upperMechInt α ρ n` equals
`if upperMechSeq α ρ n then 1 else 0`. -/
theorem upperMechInt_eq_ite {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (n : ℕ) :
    upperMechInt α ρ n = if upperMechSeq α ρ n then 1 else 0 := by
  rcases upperMechInt_mem_pair hα ρ n with h | h
  · simp [upperMechSeq_apply, h]
  · simp only [Set.mem_singleton_iff] at h; simp [upperMechSeq_apply, h]

/-- The 0-indexed finite lower mechanical word of length `n` with slope `α` and intercept `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerMechWord (n : ℕ) (α ρ : ℝ) : List Bool :=
  List.ofFn (fun k : Fin n ↦ lowerMechSeq α ρ k)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.lowerMechWord`. -/
theorem lowerMechWord_def (n : ℕ) (α ρ : ℝ) :
    lowerMechWord n α ρ = List.ofFn (fun k : Fin n ↦ lowerMechSeq α ρ k) := rfl

/-- Length of `Papers.arxiv_2103_13619.lowerMechWord`. -/
@[simp, grind =]
theorem length_lowerMechWord (n : ℕ) (α ρ : ℝ) :
    (lowerMechWord n α ρ).length = n := by simp [lowerMechWord_def]

/-- Indexing into `Papers.arxiv_2103_13619.lowerMechWord`. -/
@[simp, grind =]
theorem getElem_lowerMechWord (n : ℕ) (α ρ : ℝ) {k : ℕ} (hk : k < (lowerMechWord n α ρ).length) :
    (lowerMechWord n α ρ)[k] = lowerMechSeq α ρ k := by simp [lowerMechWord_def]

/-- The 0-indexed finite upper mechanical word of length `n` with slope `α` and intercept `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperMechWord (n : ℕ) (α ρ : ℝ) : List Bool :=
  List.ofFn (fun k : Fin n ↦ upperMechSeq α ρ k)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.upperMechWord`. -/
theorem upperMechWord_def (n : ℕ) (α ρ : ℝ) :
    upperMechWord n α ρ = List.ofFn (fun k : Fin n ↦ upperMechSeq α ρ k) := rfl

/-- Length of `Papers.arxiv_2103_13619.upperMechWord`. -/
@[simp, grind =]
theorem length_upperMechWord (n : ℕ) (α ρ : ℝ) :
    (upperMechWord n α ρ).length = n := by simp [upperMechWord_def]

/-- Indexing into `Papers.arxiv_2103_13619.upperMechWord`. -/
@[simp, grind =]
theorem getElem_upperMechWord (n : ℕ) (α ρ : ℝ) {k : ℕ} (hk : k < (upperMechWord n α ρ).length) :
    (upperMechWord n α ρ)[k] = upperMechSeq α ρ k := by simp [upperMechWord_def]

/-- The 1-indexed finite lower mechanical word of length `n` with slope `α` and intercept `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerMechWordShift (n : ℕ) (α ρ : ℝ) : List Bool :=
  List.ofFn (fun k : Fin n ↦ lowerMechSeq α ρ (k + 1))

/-- Definitional unfolding of `Papers.arxiv_2103_13619.lowerMechWordShift`. -/
theorem lowerMechWordShift_def (n : ℕ) (α ρ : ℝ) :
    lowerMechWordShift n α ρ = List.ofFn (fun k : Fin n ↦ lowerMechSeq α ρ (k + 1)) := rfl

/-- The 1-indexed finite upper mechanical word of length `n` with slope `α` and intercept `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperMechWordShift (n : ℕ) (α ρ : ℝ) : List Bool :=
  List.ofFn (fun k : Fin n ↦ upperMechSeq α ρ (k + 1))

/-- Definitional unfolding of `Papers.arxiv_2103_13619.upperMechWordShift`. -/
theorem upperMechWordShift_def (n : ℕ) (α ρ : ℝ) :
    upperMechWordShift n α ρ = List.ofFn (fun k : Fin n ↦ upperMechSeq α ρ (k + 1)) := rfl

/-- Adding an integer to the intercept leaves `Papers.arxiv_2103_13619.lowerMechSeq` unchanged. -/
theorem lowerMechSeq_add_int (α ρ : ℝ) (m : ℤ) (k : ℕ) :
    lowerMechSeq α (ρ + (m : ℝ)) k = lowerMechSeq α ρ k := by
  simp only [lowerMechSeq_apply, lowerMechInt_def, ← add_assoc, Int.floor_add_intCast]
  congr 1; ring_nf

/-- Adding an integer to the intercept leaves `Papers.arxiv_2103_13619.upperMechSeq` unchanged. -/
theorem upperMechSeq_add_int (α ρ : ℝ) (m : ℤ) (k : ℕ) :
    upperMechSeq α (ρ + (m : ℝ)) k = upperMechSeq α ρ k := by
  simp only [upperMechSeq_apply, upperMechInt_def, ← add_assoc, Int.ceil_add_intCast]
  congr 1; ring_nf

/-- Shifting the index of `lowerMechWord` by `1` is equivalent to replacing `ρ` by
`Int.fract (ρ + α)`. -/
theorem lowerMechWordShift_eq_lowerMechWord (n : ℕ) (α ρ : ℝ) :
    lowerMechWordShift n α ρ = lowerMechWord n α (Int.fract (ρ + α)) := by
  refine List.ext_getElem (by simp [lowerMechWordShift_def]) fun i hi _ ↦ ?_
  simp only [lowerMechWordShift_def, List.getElem_ofFn, getElem_lowerMechWord]
  have h1 : lowerMechSeq α ρ (i + 1) = lowerMechSeq α (ρ + α) i := by
    simp only [lowerMechSeq_apply, lowerMechInt_def]
    congr 2; push_cast; ring_nf
  rw [h1]
  have h2 := lowerMechSeq_add_int α (Int.fract (ρ + α)) ⌊ρ + α⌋ i
  rwa [Int.fract_add_floor] at h2

/-- Shifting the index of `upperMechWord` by `1` is equivalent to replacing `ρ` by
`Int.fract (ρ + α)`. -/
theorem upperMechWordShift_eq_upperMechWord (n : ℕ) (α ρ : ℝ) :
    upperMechWordShift n α ρ = upperMechWord n α (Int.fract (ρ + α)) := by
  refine List.ext_getElem (by simp [upperMechWordShift_def]) fun i hi _ ↦ ?_
  simp only [upperMechWordShift_def, List.getElem_ofFn, getElem_upperMechWord]
  have h1 : upperMechSeq α ρ (i + 1) = upperMechSeq α (ρ + α) i := by
    simp only [upperMechSeq_apply, upperMechInt_def]
    congr 2; push_cast; ring_nf
  rw [h1]
  have h2 := upperMechSeq_add_int α (Int.fract (ρ + α)) ⌊ρ + α⌋ i
  rwa [Int.fract_add_floor] at h2

/-- **Rotation coding identity**: for $\alpha \in [0, 1]$, `lowerMechSeq α ρ k = true` holds
if and only if `1 - α ≤ Int.fract (ρ + k * α)`. -/
theorem lowerMechSeq_eq_true_iff_le_fract {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) (k : ℕ) :
    lowerMechSeq α ρ k = true ↔ 1 - α ≤ Int.fract (ρ + (k : ℝ) * α) := by
  rw [lowerMechSeq_apply, decide_eq_true_eq, lowerMechInt_def]
  set z : ℝ := α * (k : ℝ) + ρ
  have hz : ρ + (k : ℝ) * α = z := by ring
  have hz1 : α * ((k + 1 : ℕ) : ℝ) + ρ = z + α := by push_cast; ring
  rw [hz, hz1]
  have hfr : Int.fract z = z - ⌊z⌋ := rfl
  have hmem := lowerMechInt_mem_pair hα ρ k
  rw [lowerMechInt_def, hz1] at hmem
  constructor
  · intro h
    have hlt : ((⌊z⌋ + 1 : ℤ) : ℝ) ≤ z + α := by
      have : ⌊z⌋ + 1 ≤ ⌊z + α⌋ := by omega
      exact_mod_cast le_trans (Int.cast_le.mpr this) (Int.floor_le (z + α))
    push_cast at hlt
    linarith [hfr]
  · intro hle
    have hge : ⌊z⌋ + 1 ≤ ⌊z + α⌋ := Int.le_floor.2 (by push_cast; linarith [hfr])
    rcases hmem with h0 | h1
    · exfalso; change ⌊z + α⌋ - ⌊z⌋ = 0 at h0; omega
    · exact h1

/-- Rotation coding characterization of `upperMechSeq`: for $\alpha \in (0, 1]$,
`upperMechSeq α ρ k = true` iff `1 - α < Int.fract (ρ + k * α) ∨ Int.fract (ρ + k * α) = 0`. -/
theorem upperMechSeq_eq_true_iff_fract {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (ρ : ℝ) (k : ℕ) :
    upperMechSeq α ρ k = true ↔
      1 - α < Int.fract (ρ + (k : ℝ) * α) ∨ Int.fract (ρ + (k : ℝ) * α) = 0 := by
  rw [upperMechSeq_apply, decide_eq_true_eq, upperMechInt_def]
  set z : ℝ := α * (k : ℝ) + ρ
  have hz : ρ + (k : ℝ) * α = z := by ring
  have hz1 : α * ((k + 1 : ℕ) : ℝ) + ρ = z + α := by push_cast; ring
  rw [hz, hz1]
  have hfr_nn : 0 ≤ Int.fract z := Int.fract_nonneg z
  have hfr_lt : Int.fract z < 1 := Int.fract_lt_one z
  have hff : Int.fract z + ⌊z⌋ = z := Int.fract_add_floor z
  by_cases h0 : Int.fract z = 0
  · have hc1 : ⌈z⌉ = ⌊z⌋ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
    have hc2 : ⌈z + α⌉ = ⌊z⌋ + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hα.1],
      by push_cast; linarith [hα.2]⟩
    simp [h0, hc1, hc2]
  · have hpos : 0 < Int.fract z := lt_of_le_of_ne hfr_nn (Ne.symm h0)
    have hc1 : ⌈z⌉ = ⌊z⌋ + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    constructor
    · intro h
      left
      by_contra hle
      rw [not_lt] at hle
      have hc2 : ⌈z + α⌉ = ⌊z⌋ + 1 := Int.ceil_eq_iff.2
        ⟨by push_cast; linarith [hα.1], by push_cast; linarith⟩
      omega
    · rintro (hlt | heq)
      · have hc2 : ⌈z + α⌉ = ⌊z⌋ + 2 := Int.ceil_eq_iff.2
          ⟨by push_cast; linarith, by push_cast; linarith [hα.2]⟩
        omega
      · exact absurd heq h0

end MechanicalWords

/-! ### Section 3: Balancedness and Realization of Finite Balanced Words -/

section BalancedRealization

private lemma countTrue_ofFn_sum {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).countTrue =
      ∑ i ∈ Finset.range n, if h : i < n then (if f ⟨i, h⟩ then 1 else 0) else 0 := by
  induction n with
  | zero => simp [List.countTrue_nil]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.countTrue_append, List.countTrue_cons,
      List.countTrue_nil, Finset.sum_range_succ]
    simp only [Nat.lt_add_one, ↓reduceDIte]
    have hsum : ∑ i ∈ Finset.range n,
        (if h : i < n + 1 then if f ⟨i, h⟩ then 1 else 0 else 0) =
        ∑ i ∈ Finset.range n,
        (if h : i < n then if f (Fin.castSucc ⟨i, h⟩) then 1 else 0 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hin : i < n := Finset.mem_range.1 hi; simp [hin, Nat.lt_succ_of_lt hin]
    rw [hsum, ← ih (fun i : Fin n ↦ f i.castSucc)]
    have hlast : f (Fin.last n) = f ⟨n, Nat.lt_add_one n⟩ := rfl
    rw [hlast]; cases f ⟨n, Nat.lt_add_one n⟩ <;> simp

/-- For $\alpha \in [0, 1]$, the `1`-count of a length-`k` slice of `lowerMechSeq α ρ` starting
at `i` equals $\lfloor \alpha(i + k) + \rho \rfloor - \lfloor \alpha i + \rho \rfloor$. -/
theorem countTrue_infSlice_lowerMechSeq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ρ : ℝ) (i k : ℕ) :
    ((InfiniteWord.infSlice (lowerMechSeq α ρ) i k).countTrue : ℤ) =
      ⌊α * ((i + k : ℕ) : ℝ) + ρ⌋ - ⌊α * (i : ℝ) + ρ⌋ := by
  rw [InfiniteWord.infSlice_def, countTrue_ofFn_sum, Nat.cast_sum]
  have hsum : ∑ r ∈ Finset.range k,
      ((if h : r < k then (if lowerMechSeq α ρ (i + r) then 1 else 0) else 0 : ℕ) : ℤ) =
      ∑ r ∈ Finset.range k,
        (⌊α * ((i + r + 1 : ℕ) : ℝ) + ρ⌋ - ⌊α * ((i + r : ℕ) : ℝ) + ρ⌋) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r < k := Finset.mem_range.1 hr
    simp only [hrk, ↓reduceDIte]
    have hite := lowerMechInt_eq_ite hα ρ (i + r)
    rw [lowerMechInt_def] at hite
    rw [hite]
    cases lowerMechSeq α ρ (i + r) <;> simp
  rw [hsum]
  clear hsum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
    ring

/-- For $\alpha \in [0, 1]$, the `1`-count of a length-`k` slice of `upperMechSeq α ρ` starting
at `i` equals $\lceil \alpha(i + k) + \rho \rceil - \lceil \alpha i + \rho \rceil$. -/
theorem countTrue_infSlice_upperMechSeq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ρ : ℝ) (i k : ℕ) :
    ((InfiniteWord.infSlice (upperMechSeq α ρ) i k).countTrue : ℤ) =
      ⌈α * ((i + k : ℕ) : ℝ) + ρ⌉ - ⌈α * (i : ℝ) + ρ⌉ := by
  rw [InfiniteWord.infSlice_def, countTrue_ofFn_sum, Nat.cast_sum]
  have hsum : ∑ r ∈ Finset.range k,
      ((if h : r < k then (if upperMechSeq α ρ (i + r) then 1 else 0) else 0 : ℕ) : ℤ) =
      ∑ r ∈ Finset.range k,
        (⌈α * ((i + r + 1 : ℕ) : ℝ) + ρ⌉ - ⌈α * ((i + r : ℕ) : ℝ) + ρ⌉) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r < k := Finset.mem_range.1 hr
    simp only [hrk, ↓reduceDIte]
    have hite := upperMechInt_eq_ite hα ρ (i + r)
    rw [upperMechInt_def] at hite
    rw [hite]
    cases upperMechSeq α ρ (i + r) <;> simp
  rw [hsum]
  clear hsum
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
    ring

/-- Every lower mechanical sequence of slope $\alpha \in [0, 1]$ is balanced. -/
theorem isBalancedNatWord_lowerMechSeq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) :
    IsBalancedNatWord (lowerMechSeq α ρ) := by
  rw [isBalancedNatWord_iff]
  intro i j k
  rw [countTrue_infSlice_lowerMechSeq hα, countTrue_infSlice_lowerMechSeq hα]
  have hbound : ∀ m : ℕ,
      ⌊α * (k : ℝ)⌋ ≤ ⌊α * ((m + k : ℕ) : ℝ) + ρ⌋ - ⌊α * (m : ℝ) + ρ⌋ ∧
        ⌊α * ((m + k : ℕ) : ℝ) + ρ⌋ - ⌊α * (m : ℝ) + ρ⌋ ≤ ⌊α * (k : ℝ)⌋ + 1 := fun m ↦ by
    have hlo : ((⌊α * (m : ℝ) + ρ⌋ + ⌊α * (k : ℝ)⌋ : ℤ) : ℝ) ≤ α * ((m + k : ℕ) : ℝ) + ρ := by
      push_cast; linarith [Int.floor_le (α * (m : ℝ) + ρ), Int.floor_le (α * (k : ℝ))]
    have hhi : α * ((m + k : ℕ) : ℝ) + ρ < ((⌊α * (m : ℝ) + ρ⌋ + ⌊α * (k : ℝ)⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one (α * (m : ℝ) + ρ), Int.lt_floor_add_one (α * (k : ℝ))]
    have := Int.le_floor.2 hlo
    have := Int.floor_lt.2 hhi
    omega
  have hi := hbound i
  have hj := hbound j
  rw [abs_le]
  omega

/-- Every upper mechanical sequence of slope $\alpha \in [0, 1]$ is balanced. -/
theorem isBalancedNatWord_upperMechSeq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ) :
    IsBalancedNatWord (upperMechSeq α ρ) := by
  rw [isBalancedNatWord_iff]
  intro i j k
  rw [countTrue_infSlice_upperMechSeq hα, countTrue_infSlice_upperMechSeq hα]
  have hbound : ∀ m : ℕ,
      ⌈α * (k : ℝ)⌉ - 1 ≤ ⌈α * ((m + k : ℕ) : ℝ) + ρ⌉ - ⌈α * (m : ℝ) + ρ⌉ ∧
        ⌈α * ((m + k : ℕ) : ℝ) + ρ⌉ - ⌈α * (m : ℝ) + ρ⌉ ≤ ⌈α * (k : ℝ)⌉ := fun m ↦ by
    have hlo : ((⌈α * (m : ℝ) + ρ⌉ + ⌈α * (k : ℝ)⌉ - 2 : ℤ) : ℝ) < α * ((m + k : ℕ) : ℝ) + ρ := by
      push_cast; linarith [Int.ceil_lt_add_one (α * (m : ℝ) + ρ), Int.ceil_lt_add_one (α * (k : ℝ))]
    have hhi : α * ((m + k : ℕ) : ℝ) + ρ ≤ ((⌈α * (m : ℝ) + ρ⌉ + ⌈α * (k : ℝ)⌉ : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil (α * (m : ℝ) + ρ), Int.le_ceil (α * (k : ℝ))]
    have := Int.lt_ceil.2 hlo
    have := Int.ceil_le.2 hhi
    omega
  have hi := hbound i
  have hj := hbound j
  rw [abs_le]
  omega

private lemma isBalancedWord_of_isBalancedNatWord {w : ℕ → Bool}
    (hw : IsBalancedNatWord w) (n : ℕ) : IsBalancedWord (List.ofFn fun k : Fin n ↦ w k) := by
  rw [isBalancedWord_iff_slices]
  intro i j k hi hj
  rw [List.length_ofFn] at hi hj
  have hslice : ∀ m : ℕ, m + k ≤ n →
      (((List.ofFn fun r : Fin n ↦ w r).drop m).take k) = InfiniteWord.infSlice w m k :=
    fun m hm ↦ by
      refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
      simp only [List.length_take, List.length_drop, List.length_ofFn] at hr
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, InfiniteWord.getElem_infSlice]
  rw [hslice i hi, hslice j hj]
  exact isBalancedNatWord_iff.1 hw i j k

/-- Every finite lower mechanical word of slope $\alpha \in [0, 1]$ is balanced. -/
theorem isBalancedWord_lowerMechWord {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (ρ : ℝ) :
    IsBalancedWord (lowerMechWord n α ρ) :=
  isBalancedWord_of_isBalancedNatWord (isBalancedNatWord_lowerMechSeq hα ρ) n

/-- Every finite upper mechanical word of slope $\alpha \in [0, 1]$ is balanced. -/
theorem isBalancedWord_upperMechWord {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (ρ : ℝ) :
    IsBalancedWord (upperMechWord n α ρ) :=
  isBalancedWord_of_isBalancedNatWord (isBalancedNatWord_upperMechSeq hα ρ) n

private lemma take_add_eq_take_append (x : List Bool) (i k : ℕ) :
    x.take (i + k) = x.take i ++ (x.drop i).take k := List.take_add

/-- The `1`-count of a prefix of length `i + k` splits into the `1`-count of the length-`i`
prefix plus the `1`-count of the subsequent slice of length `k`. -/
theorem take_countTrue_add (x : List Bool) (i k : ℕ) :
    (x.take (i + k)).countTrue = (x.take i).countTrue + ((x.drop i).take k).countTrue := by
  have := congrArg List.countTrue (take_add_eq_take_append x i k)
  rwa [List.countTrue_append] at this

private lemma drop_take_add (x : List Bool) (i a b : ℕ) :
    (x.drop i).take (a + b) = (x.drop i).take a ++ (x.drop (i + a)).take b := by
  rw [List.take_add, List.drop_drop]

/-- Cross-multiplied slope inequality comparing `1`-counts of any two nonempty slices of a
finite balanced binary word. -/
theorem balanced_slope_ineq_aux (x : List Bool) (hx : IsBalancedWord x) :
    ∀ s : ℕ, ∀ i₁ k₁ i₂ k₂ : ℕ, k₁ + k₂ = s → 0 < k₁ → 0 < k₂ →
      i₁ + k₁ ≤ x.length → i₂ + k₂ ≤ x.length →
      k₂ * ((x.drop i₁).take k₁).countTrue <
        k₁ * ((x.drop i₂).take k₂).countTrue + k₁ + k₂ := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i₁ k₁ i₂ k₂ hs hk₁ hk₂ hi₁ hi₂
    set c₁ := ((x.drop i₁).take k₁).countTrue
    set c₂ := ((x.drop i₂).take k₂).countTrue
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hbal := isBalancedWord_iff_slices.1 hx i₁ i₂ k₁ hi₁ (by omega)
      have hc_le : c₁ ≤ ((x.drop i₂).take k₁).countTrue + 1 := by
        rw [abs_le] at hbal; omega
      have hsplit2 : c₂ =
          ((x.drop i₂).take k₁).countTrue + ((x.drop (i₂ + k₁)).take (k₂ - k₁)).countTrue := by
        have hd := congrArg List.countTrue (drop_take_add x i₂ k₁ (k₂ - k₁))
        rw [show k₁ + (k₂ - k₁) = k₂ by omega, List.countTrue_append] at hd
        exact hd
      have hred := ih (k₁ + (k₂ - k₁)) (by omega) i₁ k₁ (i₂ + k₁) (k₂ - k₁) rfl hk₁ (by omega)
        hi₁ (by omega)
      change (k₂ - k₁) * c₁ <
        k₁ * ((x.drop (i₂ + k₁)).take (k₂ - k₁)).countTrue + k₁ + (k₂ - k₁) at hred
      have hmul1 : k₁ * c₁ ≤ k₁ * ((x.drop i₂).take k₁).countTrue + k₁ :=
        Nat.mul_le_mul_left k₁ hc_le
      have hmul2 : (k₂ - k₁) * c₁ + k₁ * c₁ = k₂ * c₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      rw [← hmul2, hsplit2, Nat.mul_add]
      omega
    · have hbal := isBalancedWord_iff_slices.1 hx i₁ i₂ k₁ hi₁ hi₂
      have hc_le : c₁ ≤ c₂ + 1 := by rw [abs_le] at hbal; omega
      have hmul := Nat.mul_le_mul_left k₁ hc_le
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hbal := isBalancedWord_iff_slices.1 hx i₁ i₂ k₂ (by omega) hi₂
      have hc_le : ((x.drop i₁).take k₂).countTrue ≤ c₂ + 1 := by
        rw [abs_le] at hbal; omega
      have hsplit1 : c₁ =
          ((x.drop i₁).take k₂).countTrue + ((x.drop (i₁ + k₂)).take (k₁ - k₂)).countTrue := by
        have hd := congrArg List.countTrue (drop_take_add x i₁ k₂ (k₁ - k₂))
        rw [show k₂ + (k₁ - k₂) = k₁ by omega, List.countTrue_append] at hd
        exact hd
      have hred := ih ((k₁ - k₂) + k₂) (by omega) (i₁ + k₂) (k₁ - k₂) i₂ k₂ rfl (by omega) hk₂
        (by omega) hi₂
      change k₂ * ((x.drop (i₁ + k₂)).take (k₁ - k₂)).countTrue <
        (k₁ - k₂) * c₂ + (k₁ - k₂) + k₂ at hred
      have hmul1 : (k₁ - k₂) * c₂ + k₂ * c₂ = k₁ * c₂ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hgt.le]
      have hmul2 : k₂ * ((x.drop i₁).take k₂).countTrue ≤ k₂ * c₂ + k₂ := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left k₂ hc_le
      rw [hsplit1, Nat.mul_add, ← hmul1]
      omega

/-- Every finite balanced word is realized simultaneously by a lower and an upper mechanical word
with slope $\alpha \in [0, 1]$ and intercept $\rho \in [0, 1)$, and conversely. -/
theorem exists_mech_eq_of_isBalancedWord (x : List Bool) :
    IsBalancedWord x ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
        x = lowerMechWord x.length α ρ ∧ x = upperMechWord x.length α ρ := by
  constructor
  · intro hx
    let n : ℕ := x.length
    let p : ℕ → ℕ := fun k ↦ (x.take k).countTrue
    let loSet : Finset ℝ :=
      insert (0 : ℝ) (((Finset.range n).biUnion fun i ↦ (Finset.Ioc i n).image fun j ↦
        (((p j : ℝ) - (p i : ℝ) - 1) / ((j : ℝ) - (i : ℝ)))))
    let hiSet : Finset ℝ :=
      insert (1 : ℝ) (((Finset.range n).biUnion fun i ↦ (Finset.Ioc i n).image fun j ↦
        (((p j : ℝ) - (p i : ℝ) + 1) / ((j : ℝ) - (i : ℝ)))))
    have hloNe : loSet.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hhiNe : hiSet.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    set αlo : ℝ := loSet.max' hloNe
    set αhi : ℝ := hiSet.min' hhiNe
    have hlo_lt_hi : αlo < αhi := by
      have hmax_mem : αlo ∈ loSet := Finset.max'_mem loSet hloNe
      have hmin_mem : αhi ∈ hiSet := Finset.min'_mem hiSet hhiNe
      rcases Finset.mem_insert.1 hmax_mem with h0 | h1
      · rcases Finset.mem_insert.1 hmin_mem with h1' | h2'
        · linarith
        · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, Finset.mem_image] at h2'
          rcases h2' with ⟨i, _, j, ⟨hij, _⟩, hαhi⟩
          rw [h0, ← hαhi]
          have hpij : p i ≤ p j := by
            have := take_countTrue_add x i (j - i)
            rw [show i + (j - i) = j by omega] at this
            change p j = p i + ((x.drop i).take (j - i)).countTrue at this; omega
          have hden : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
            have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; linarith
          exact div_pos (by
            have : (p i : ℝ) ≤ (p j : ℝ) := Nat.cast_le.2 hpij; linarith) hden
      · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, Finset.mem_image] at h1
        rcases h1 with ⟨i₁, _, j₁, ⟨hij₁, hj₁n⟩, hαlo⟩
        rcases Finset.mem_insert.1 hmin_mem with h1' | h2'
        · rw [h1', ← hαlo]
          have hsub : p j₁ - p i₁ ≤ j₁ - i₁ := by
            have hc := take_countTrue_add x i₁ (j₁ - i₁)
            rw [show i₁ + (j₁ - i₁) = j₁ by omega] at hc
            have hle_len := List.countTrue_le_length ((x.drop i₁).take (j₁ - i₁))
            simp only [List.length_take, List.length_drop] at hle_len
            change p j₁ = p i₁ + ((x.drop i₁).take (j₁ - i₁)).countTrue at hc
            omega
          have hpij : p i₁ ≤ p j₁ := by
            have hc := take_countTrue_add x i₁ (j₁ - i₁)
            rw [show i₁ + (j₁ - i₁) = j₁ by omega] at hc
            change p j₁ = p i₁ + _ at hc; omega
          have hden : (0 : ℝ) < (j₁ : ℝ) - (i₁ : ℝ) := by
            have : (i₁ : ℝ) < (j₁ : ℝ) := Nat.cast_lt.2 hij₁; linarith
          rw [div_lt_one hden]
          have : (p j₁ : ℝ) - (p i₁ : ℝ) ≤ (j₁ : ℝ) - (i₁ : ℝ) := by
            have hle : p j₁ + i₁ ≤ p i₁ + j₁ := by omega
            have hreal : (p j₁ : ℝ) + (i₁ : ℝ) ≤ (p i₁ : ℝ) + (j₁ : ℝ) := by exact_mod_cast hle
            linarith
          linarith
        · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc, Finset.mem_image] at h2'
          rcases h2' with ⟨i₂, _, j₂, ⟨hij₂, hj₂n⟩, hαhi⟩
          rw [← hαlo, ← hαhi]
          have hden₁ : (0 : ℝ) < (j₁ : ℝ) - (i₁ : ℝ) := by
            have : (i₁ : ℝ) < (j₁ : ℝ) := Nat.cast_lt.2 hij₁; linarith
          have hden₂ : (0 : ℝ) < (j₂ : ℝ) - (i₂ : ℝ) := by
            have : (i₂ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.2 hij₂; linarith
          rw [div_lt_div_iff₀ hden₁ hden₂]
          have hbal := balanced_slope_ineq_aux x hx ((j₁ - i₁) + (j₂ - i₂))
            i₁ (j₁ - i₁) i₂ (j₂ - i₂) rfl (by omega) (by omega) (by omega) (by omega)
          have hc₁ := take_countTrue_add x i₁ (j₁ - i₁)
          have hc₂ := take_countTrue_add x i₂ (j₂ - i₂)
          rw [show i₁ + (j₁ - i₁) = j₁ by omega] at hc₁
          rw [show i₂ + (j₂ - i₂) = j₂ by omega] at hc₂
          set d₁ := ((x.drop i₁).take (j₁ - i₁)).countTrue
          set d₂ := ((x.drop i₂).take (j₂ - i₂)).countTrue
          change p j₁ = p i₁ + d₁ at hc₁
          change p j₂ = p i₂ + d₂ at hc₂
          have hz : ((j₂ - i₂ : ℕ) : ℝ) * ((d₁ : ℝ) - 1) <
              ((j₁ - i₁ : ℕ) : ℝ) * ((d₂ : ℝ) + 1) := by
            have hnat : (j₂ - i₂) * d₁ < (j₁ - i₁) * d₂ + (j₁ - i₁) + (j₂ - i₂) := hbal
            have hreal : ((j₂ - i₂ : ℕ) : ℝ) * (d₁ : ℝ) <
                ((j₁ - i₁ : ℕ) : ℝ) * (d₂ : ℝ) + ((j₁ - i₁ : ℕ) : ℝ) + ((j₂ - i₂ : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith
          have hp₁ : (p j₁ : ℝ) - (p i₁ : ℝ) = (d₁ : ℝ) := by
            have : (p j₁ : ℝ) = (p i₁ : ℝ) + (d₁ : ℝ) := by exact_mod_cast hc₁
            linarith
          have hp₂ : (p j₂ : ℝ) - (p i₂ : ℝ) = (d₂ : ℝ) := by
            have : (p j₂ : ℝ) = (p i₂ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hc₂
            linarith
          have hj₁_cast : ((j₁ - i₁ : ℕ) : ℝ) = (j₁ : ℝ) - (i₁ : ℝ) := Nat.cast_sub hij₁.le
          have hj₂_cast : ((j₂ - i₂ : ℕ) : ℝ) = (j₂ : ℝ) - (i₂ : ℝ) := Nat.cast_sub hij₂.le
          rw [hp₁, hp₂, ← hj₁_cast, ← hj₂_cast]
          linarith
    set α : ℝ := (αlo + αhi) / 2
    have h0_le_αlo : (0 : ℝ) ≤ αlo := Finset.le_max' loSet 0 (Finset.mem_insert_self _ _)
    have hαhi_le_1 : αhi ≤ (1 : ℝ) := Finset.min'_le hiSet 1 (Finset.mem_insert_self _ _)
    have hα_lo : αlo < α := by dsimp [α]; linarith
    have hα_hi : α < αhi := by dsimp [α]; linarith
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let rLo : Finset ℝ := (Finset.range (n + 1)).image fun j ↦ (p j : ℝ) - α * (j : ℝ)
    let rHi : Finset ℝ := (Finset.range (n + 1)).image fun i ↦ (p i : ℝ) + 1 - α * (i : ℝ)
    have hrLoNe : rLo.Nonempty :=
      ⟨0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp [p]⟩⟩
    have hrHiNe : rHi.Nonempty :=
      ⟨1, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp [p]⟩⟩
    set ρlo : ℝ := rLo.max' hrLoNe
    set ρhi : ℝ := rHi.min' hrHiNe
    have hρ_lt : ρlo < ρhi := by
      rcases Finset.mem_image.1 (Finset.max'_mem rLo hrLoNe) with ⟨j, hj, hj_eq⟩
      rcases Finset.mem_image.1 (Finset.min'_mem rHi hrHiNe) with ⟨i, hi, hi_eq⟩
      dsimp only [ρlo, ρhi]
      rw [← hj_eq, ← hi_eq]
      rw [Finset.mem_range] at hj hi
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hmem : (((p j : ℝ) - (p i : ℝ) - 1) / ((j : ℝ) - (i : ℝ))) ∈ loSet :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
            Finset.mem_image.2 ⟨j, Finset.mem_Ioc.2 ⟨hij, by omega⟩, rfl⟩⟩)
        have hlt : ((p j : ℝ) - (p i : ℝ) - 1) / ((j : ℝ) - (i : ℝ)) < α :=
          lt_of_le_of_lt (Finset.le_max' loSet _ hmem) hα_lo
        have hden : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
          have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; linarith
        rw [div_lt_iff₀ hden, mul_sub] at hlt
        linarith
      · linarith
      · have hmem : (((p i : ℝ) - (p j : ℝ) + 1) / ((i : ℝ) - (j : ℝ))) ∈ hiSet :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega),
            Finset.mem_image.2 ⟨i, Finset.mem_Ioc.2 ⟨hji, by omega⟩, rfl⟩⟩)
        have hlt : α < ((p i : ℝ) - (p j : ℝ) + 1) / ((i : ℝ) - (j : ℝ)) :=
          lt_of_lt_of_le hα_hi (Finset.min'_le hiSet _ hmem)
        have hden : (0 : ℝ) < (i : ℝ) - (j : ℝ) := by
          have : (j : ℝ) < (i : ℝ) := Nat.cast_lt.2 hji; linarith
        rw [lt_div_iff₀ hden, mul_sub] at hlt
        linarith
    set ρ : ℝ := (ρlo + ρhi) / 2
    have h0_le_ρlo : (0 : ℝ) ≤ ρlo := by
      have h0_mem : (0 : ℝ) ∈ rLo :=
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp [p]⟩
      exact Finset.le_max' rLo 0 h0_mem
    have hρhi_le_1 : ρhi ≤ (1 : ℝ) := by
      have h1_mem : (1 : ℝ) ∈ rHi :=
        Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp [p]⟩
      exact Finset.min'_le rHi 1 h1_mem
    have hρ_mem : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
    have hstrict : ∀ k ≤ n, (p k : ℝ) < α * (k : ℝ) + ρ ∧ α * (k : ℝ) + ρ < (p k : ℝ) + 1 := by
      intro k hk
      have hlo_k : (p k : ℝ) - α * (k : ℝ) ≤ ρlo :=
        Finset.le_max' rLo _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
      have hhi_k : ρhi ≤ (p k : ℝ) + 1 - α * (k : ℝ) :=
        Finset.min'_le rHi _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
      dsimp [ρ]; constructor <;> linarith
    have hfl : ∀ k ≤ n, ⌊α * (k : ℝ) + ρ⌋ = (p k : ℤ) := fun k hk ↦ by
      have hs := hstrict k hk
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hcl : ∀ k ≤ n, ⌈α * (k : ℝ) + ρ⌉ = (p k : ℤ) + 1 := fun k hk ↦ by
      have hs := hstrict k hk
      exact Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hp_step : ∀ k (hk : k < n), ((p (k + 1) : ℤ) - (p k : ℤ)) = if x[k] then 1 else 0 := by
      intro k hk
      have htk := take_countTrue_add x k 1
      have hslice1 : (x.drop k).take 1 = [x[k]] := by
        refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
        simp only [List.length_take, List.length_drop] at hr ⊢
        have hr0 : r = 0 := by omega
        subst hr0
        rw [List.getElem_take, List.getElem_drop, List.getElem_singleton]
        simp only [Nat.add_zero]
      rw [hslice1, List.countTrue_cons, List.countTrue_nil] at htk
      change p (k + 1) = p k + (0 + if x[k] then 1 else 0) at htk
      have hk_cast : ((p (k + 1) : ℤ) - (p k : ℤ)) = ((if x[k] then 1 else 0 : ℕ) : ℤ) := by
        omega
      rw [hk_cast]
      cases x[k] <;> simp
    refine ⟨α, hα_mem, ρ, hρ_mem, ?_, ?_⟩
    · refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      rw [getElem_lowerMechWord, lowerMechSeq_apply, lowerMechInt_def, hfl (k + 1) hk,
        hfl k (by omega), hp_step k hk]
      cases x[k] <;> simp
    · refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      rw [getElem_upperMechWord, upperMechSeq_apply, upperMechInt_def, hcl (k + 1) hk,
        hcl k (by omega)]
      have hdiff : ((p (k + 1) : ℤ) + 1 - ((p k : ℤ) + 1)) = (p (k + 1) : ℤ) - (p k : ℤ) := by
        omega
      rw [hdiff, hp_step k hk]
      cases x[k] <;> simp
  · rintro ⟨α, hα, ρ, _, hx, _⟩
    rw [hx]
    exact isBalancedWord_lowerMechWord hα x.length ρ

/-- Shifted (1-indexed) mechanical realization of every finite balanced word. -/
theorem exists_mechShift_eq_of_isBalancedWord (x : List Bool) :
    IsBalancedWord x ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
        x = lowerMechWordShift x.length α ρ ∧ x = upperMechWordShift x.length α ρ := by
  constructor
  · intro hx
    obtain ⟨α, hα, ρ, hρ, hlow, hup⟩ := (exists_mech_eq_of_isBalancedWord x).1 hx
    refine ⟨α, hα, Int.fract (ρ - α), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rw [lowerMechWordShift_eq_lowerMechWord]
      have hfr : Int.fract (Int.fract (ρ - α) + α) = ρ := by
        have hadd : Int.fract (ρ - α) + α = (ρ - ⌊ρ - α⌋) := by
          have := Int.fract_add_floor (ρ - α); linarith
        rw [hadd, sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast,
          Int.fract_eq_iff.2 ⟨hρ.1, hρ.2, ⟨0, by simp⟩⟩]
      rwa [hfr]
    · rw [upperMechWordShift_eq_upperMechWord]
      have hfr : Int.fract (Int.fract (ρ - α) + α) = ρ := by
        have hadd : Int.fract (ρ - α) + α = (ρ - ⌊ρ - α⌋) := by
          have := Int.fract_add_floor (ρ - α); linarith
        rw [hadd, sub_eq_add_neg, ← Int.cast_neg, Int.fract_add_intCast,
          Int.fract_eq_iff.2 ⟨hρ.1, hρ.2, ⟨0, by simp⟩⟩]
      rwa [hfr]
  · rintro ⟨α, hα, ρ, _, hx, _⟩
    rw [hx, lowerMechWordShift_eq_lowerMechWord]
    exact isBalancedWord_lowerMechWord hα x.length (Int.fract (ρ + α))

end BalancedRealization

end Papers.arxiv_2103_13619
