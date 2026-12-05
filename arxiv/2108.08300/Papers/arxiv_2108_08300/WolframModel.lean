module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Rodríguez Caballero,
   "Renormalized Wolfram model exhibiting non-relativistic quantum behavior", arXiv:2108.08300
   (v1), https://arxiv.org/abs/2108.08300. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.FreeMonoid.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Defs

/-!
# The Wolfram Model Multiway System

This module formalizes Section 2 and Figure 1 of `JMRCaballero.tex`
(`arXiv:2108.08300v1`), defining the alphabet $\Sigma = \{a_0, \dots, a_K\}$ as `Fin (K + 1)`,
words over $\Sigma$ as `FreeMonoid (Fin (K + 1))`, the non-deterministic right-concatenation
evolution rule $\Omega$, and the multiway levels starting from a word $w_0$ (in particular $a_0$),
together with their structural properties and the explicit $K = 2$ multiway tree up to level $3$.

## Main declarations

- `Papers.arxiv_2108_08300.wolframRuleList`, `Papers.arxiv_2108_08300.wolframStep`:
  one-step non-deterministic right-concatenation rule $\Omega$ as a `List` and `Multiset`.
- `Papers.arxiv_2108_08300.wolframLevelList`, `Papers.arxiv_2108_08300.wolframLevel`:
  level-$k$ multiway states from an initial word $w_0$ as a `List` and `Multiset`.
- `Papers.arxiv_2108_08300.initWord`: the initial one-letter word $a_0$.
- `Papers.arxiv_2108_08300.wolframLevel_card`,
  `Papers.arxiv_2108_08300.mem_wolframLevel_iff`,
  `Papers.arxiv_2108_08300.toList_length_mem_wolframLevel`,
  `Papers.arxiv_2108_08300.wolframLevel_nodup`,
  `Papers.arxiv_2108_08300.count_last_initWord`: structural properties of multiway levels and
  occurrence count of $a_K$ in $a_0$.

## Source correspondence

- `JMRCaballero.tex` (`arXiv:2108.08300v1`), Section 2
  ("Definition of the Wolfram model", lines 46–65) and Figure 1 (`pic1.png`):
  - Alphabet $\Sigma = \{a_0, \dots, a_K\}$ (`Fin (K + 1)`), words (`FreeMonoid (Fin (K + 1))`),
    and evolution rule $\Omega$: `wolframRuleList`, `wolframStep`, `wolframRuleList_def`,
    `wolframStep_def`, `coe_wolframRuleList`, `wolframStep_card`, `wolframStep_nodup`,
    `mem_wolframStep_iff`.
  - Multiway levels and initial word $a_0$: `wolframLevelList`, `wolframLevel`, `initWord`,
    `wolframLevelList_def`, `wolframLevel_def`, `initWord_def`, `wolframLevelList_zero`,
    `wolframLevelList_succ`, `coe_wolframLevelList`, `wolframLevel_zero`, `wolframLevel_succ`,
    `wolframLevel_card`, `toList_length_mem_wolframLevel`, `mem_wolframLevel_iff`,
    `wolframLevel_nodup`, `count_last_initWord`.
  - Concrete $K = 2$, $w_0 = a_0$ multiway system (levels $0$ to $3$):
    `wolframLevel_two_initWord_zero_card`, `wolframLevel_two_initWord_one_card`,
    `wolframLevel_two_initWord_two_card`, `wolframLevel_two_initWord_three_card`,
    `wolframLevelList_two_initWord_zero`, `wolframLevelList_two_initWord_one`,
    `wolframLevelList_two_initWord_two`, `wolframLevelList_two_initWord_three`,
    `mem_wolframLevel_two_initWord_three_iff`,
    `toList_length_mem_wolframLevel_two_initWord_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08300

section Definitions

/-- The list of one-step right-concatenations `w * FreeMonoid.of j` for `j : Fin (K + 1)`. -/
def wolframRuleList (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    List (FreeMonoid (Fin (K + 1))) :=
  (List.finRange (K + 1)).map (fun j ↦ w * FreeMonoid.of j)

/-- Unfolding identity for `wolframRuleList`. -/
theorem wolframRuleList_def (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    wolframRuleList K w = (List.finRange (K + 1)).map (fun j ↦ w * FreeMonoid.of j) := by
  rfl

/-- The multiset of words reachable from `w` in one step under the Wolfram evolution rule. -/
def wolframStep (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    Multiset (FreeMonoid (Fin (K + 1))) :=
  ↑(wolframRuleList K w)

/-- Unfolding identity for `wolframStep`. -/
theorem wolframStep_def (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    wolframStep K w = ↑(wolframRuleList K w) := by
  rfl

/-- Coercing `wolframRuleList` to `Multiset` yields `wolframStep`. -/
@[simp]
theorem coe_wolframRuleList (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    (wolframRuleList K w : Multiset (FreeMonoid (Fin (K + 1)))) = wolframStep K w := by
  rfl

/-- The list of words at level `k` of the multiway system generated from `w₀`. -/
def wolframLevelList (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) :
    ℕ → List (FreeMonoid (Fin (K + 1)))
  | 0 => [w₀]
  | k + 1 => (wolframLevelList K w₀ k).flatMap (wolframRuleList K)

/-- Recursion identity for `wolframLevelList`. -/
theorem wolframLevelList_def (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) :
    wolframLevelList K w₀ =
      Nat.rec [w₀] (fun _ acc ↦ acc.flatMap (wolframRuleList K)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [wolframLevelList, ih]

/-- Level `0` of `wolframLevelList` is the singleton list `[w₀]`. -/
@[simp]
theorem wolframLevelList_zero (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) :
    wolframLevelList K w₀ 0 = [w₀] := by
  rfl

/-- Level `k + 1` of `wolframLevelList` expands level `k` by `wolframRuleList`. -/
@[simp]
theorem wolframLevelList_succ (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    wolframLevelList K w₀ (k + 1) = (wolframLevelList K w₀ k).flatMap (wolframRuleList K) := by
  rfl

/-- The multiset of words at level `k` of the multiway system generated from `w₀`. -/
def wolframLevel (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    Multiset (FreeMonoid (Fin (K + 1))) :=
  ↑(wolframLevelList K w₀ k)

/-- Unfolding identity for `wolframLevel`. -/
theorem wolframLevel_def (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    wolframLevel K w₀ k = ↑(wolframLevelList K w₀ k) := by
  rfl

/-- Coercing `wolframLevelList` to `Multiset` yields `wolframLevel`. -/
@[simp]
theorem coe_wolframLevelList (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    (wolframLevelList K w₀ k : Multiset (FreeMonoid (Fin (K + 1)))) =
      wolframLevel K w₀ k := by
  rfl

/-- Level `0` of `wolframLevel` is the singleton multiset `{w₀}`. -/
@[simp]
theorem wolframLevel_zero (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) :
    wolframLevel K w₀ 0 = {w₀} := by
  rfl

/-- Level `k + 1` of `wolframLevel` is obtained by binding `wolframStep` over level `k`. -/
@[simp]
theorem wolframLevel_succ (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    wolframLevel K w₀ (k + 1) = (wolframLevel K w₀ k).bind (wolframStep K) := by
  rw [wolframLevel_def, wolframLevelList_succ, ← Multiset.coe_bind]
  rfl

/-- The initial single-letter word `a_0` over `Fin (K + 1)`. -/
def initWord (K : ℕ) : FreeMonoid (Fin (K + 1)) :=
  FreeMonoid.of 0

/-- Unfolding identity for `initWord`. -/
theorem initWord_def (K : ℕ) : initWord K = FreeMonoid.of 0 := by
  rfl

end Definitions

section StructuralProperties

/-- Each one-step evolution list has length `K + 1`. -/
@[simp]
theorem wolframRuleList_length (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    (wolframRuleList K w).length = K + 1 := by
  rw [wolframRuleList_def, List.length_map, List.length_finRange]

/-- Each one-step evolution list has no duplicate words. -/
theorem wolframRuleList_nodup (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    (wolframRuleList K w).Nodup := by
  rw [wolframRuleList_def]
  refine (List.nodup_finRange (K + 1)).map ?_
  intro j₁ j₂ h
  exact FreeMonoid.of_injective (mul_left_cancel h)

/-- Membership in `wolframRuleList K w` characterizes single-symbol right-concatenations. -/
@[simp]
theorem mem_wolframRuleList_iff (K : ℕ) (w w' : FreeMonoid (Fin (K + 1))) :
    w' ∈ wolframRuleList K w ↔ ∃ j : Fin (K + 1), w' = w * FreeMonoid.of j := by
  rw [wolframRuleList_def, List.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, List.mem_finRange j, rfl⟩

/-- Each one-step evolution multiset has cardinality `K + 1`. -/
@[simp]
theorem wolframStep_card (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    (wolframStep K w).card = K + 1 := by
  rw [wolframStep_def, Multiset.coe_card, wolframRuleList_length]

/-- Each one-step evolution multiset has no duplicate words. -/
theorem wolframStep_nodup (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    (wolframStep K w).Nodup := by
  rw [wolframStep_def, Multiset.coe_nodup]
  exact wolframRuleList_nodup K w

/-- Membership in `wolframStep K w` characterizes single-symbol right-concatenations. -/
@[simp]
theorem mem_wolframStep_iff (K : ℕ) (w w' : FreeMonoid (Fin (K + 1))) :
    w' ∈ wolframStep K w ↔ ∃ j : Fin (K + 1), w' = w * FreeMonoid.of j := by
  rw [wolframStep_def, Multiset.mem_coe, mem_wolframRuleList_iff]

/-- Level `k` of `wolframLevelList` has length `(K + 1) ^ k`. -/
@[simp]
theorem wolframLevelList_length (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    (wolframLevelList K w₀ k).length = (K + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wolframLevelList_succ, List.length_flatMap]
    have hconst : (wolframLevelList K w₀ k).map (fun w ↦ (wolframRuleList K w).length) =
        List.replicate (wolframLevelList K w₀ k).length (K + 1) := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi₁ hi₂
        simp
    rw [hconst, List.sum_replicate, smul_eq_mul, ih, pow_succ]

/-- Level `k` of `wolframLevel` has cardinality `(K + 1) ^ k`. -/
@[simp]
theorem wolframLevel_card (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    (wolframLevel K w₀ k).card = (K + 1) ^ k := by
  rw [wolframLevel_def, Multiset.coe_card, wolframLevelList_length]

/-- Membership in `wolframLevel K w₀ k` holds if and only if `w = w₀ * u` for some word `u`
of length `k`. -/
theorem mem_wolframLevel_iff (K : ℕ) (w₀ w : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    w ∈ wolframLevel K w₀ k ↔
      ∃ u : FreeMonoid (Fin (K + 1)), u.toList.length = k ∧ w = w₀ * u := by
  induction k generalizing w with
  | zero =>
    rw [wolframLevel_zero, Multiset.mem_singleton]
    constructor
    · intro hw
      exact ⟨1, by simp, by simp [hw]⟩
    · rintro ⟨u, hu, rfl⟩
      have hu1 : u = 1 := by
        rw [← FreeMonoid.ofList_toList u, List.length_eq_zero_iff.mp hu, FreeMonoid.ofList_nil]
      rw [hu1, mul_one]
  | succ k ih =>
    rw [wolframLevel_succ, Multiset.mem_bind]
    constructor
    · rintro ⟨w', hw', hstep⟩
      rcases (ih w').mp hw' with ⟨v, hvlen, rfl⟩
      rcases (mem_wolframStep_iff K (w₀ * v) w).mp hstep with ⟨j, rfl⟩
      refine ⟨v * FreeMonoid.of j, ?_, mul_assoc w₀ v (FreeMonoid.of j)⟩
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
        hvlen]
    · rintro ⟨u, hu, rfl⟩
      have hrev : u.toList.reverse.length = k + 1 := by simpa using hu
      rcases List.exists_of_length_succ _ hrev with ⟨j, r, hr⟩
      have hut : u.toList = r.reverse ++ [j] := by
        have h := congrArg List.reverse hr
        simpa [List.reverse_cons] using h
      let v : FreeMonoid (Fin (K + 1)) := FreeMonoid.ofList r.reverse
      have hvlen : v.toList.length = k := by
        have hrlen : r.length = k := by
          have := congrArg List.length hr
          simpa [hrev] using this.symm
        simp [v, hrlen]
      have hu_eq : u = v * FreeMonoid.of j := by
        rw [← FreeMonoid.ofList_toList u, hut, FreeMonoid.ofList_append,
          FreeMonoid.ofList_singleton]
      refine ⟨w₀ * v, (ih (w₀ * v)).mpr ⟨v, hvlen, rfl⟩, ?_⟩
      rw [mem_wolframStep_iff]
      exact ⟨j, by rw [hu_eq, mul_assoc]⟩

/-- Every word at level `k` starting from `w₀` has list length `w₀.toList.length + k`. -/
theorem toList_length_mem_wolframLevel (K : ℕ) {w₀ w : FreeMonoid (Fin (K + 1))} {k : ℕ}
    (hw : w ∈ wolframLevel K w₀ k) :
    w.toList.length = w₀.toList.length + k := by
  rcases (mem_wolframLevel_iff K w₀ w k).mp hw with ⟨u, hu, rfl⟩
  rw [FreeMonoid.toList_mul, List.length_append, hu]

private theorem disjoint_wolframStep_of_ne {K : ℕ} {w₁ w₂ : FreeMonoid (Fin (K + 1))}
    (hne : w₁ ≠ w₂) : Disjoint (wolframStep K w₁) (wolframStep K w₂) := by
  rw [Multiset.disjoint_left]
  intro z hz₁ hz₂
  rcases (mem_wolframStep_iff K w₁ z).mp hz₁ with ⟨j₁, rfl⟩
  rcases (mem_wolframStep_iff K w₂ _).mp hz₂ with ⟨j₂, hj₂⟩
  have hlist : w₁.toList ++ [j₁] = w₂.toList ++ [j₂] := by
    have h := congrArg FreeMonoid.toList hj₂
    simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using h
  have hlen : ([j₁] : List (Fin (K + 1))).length = ([j₂] : List (Fin (K + 1))).length := rfl
  have hwlist : w₁.toList = w₂.toList := (List.append_inj' hlist hlen).1
  exact hne (FreeMonoid.toListEquiv.injective hwlist)

/-- Every level `wolframLevel K w₀ k` has no duplicate words. -/
theorem wolframLevel_nodup (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    (wolframLevel K w₀ k).Nodup := by
  induction k with
  | zero => simp [Multiset.nodup_singleton]
  | succ k ih =>
    rw [wolframLevel_succ, Multiset.nodup_bind]
    refine ⟨fun w _ ↦ wolframStep_nodup K w, ?_⟩
    exact Multiset.Nodup.pairwise (fun _ _ _ _ hne ↦ disjoint_wolframStep_of_ne hne) ih

/-- Every level list `wolframLevelList K w₀ k` has no duplicate words. -/
theorem wolframLevelList_nodup (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    (wolframLevelList K w₀ k).Nodup := by
  rw [← Multiset.coe_nodup, coe_wolframLevelList]
  exact wolframLevel_nodup K w₀ k

/-- For `K > 0`, the symbol `a_K` (`Fin.last K`) does not occur in the initial word `a_0`. -/
theorem count_last_initWord (K : ℕ) (hK : 0 < K) :
    (FreeMonoid.count (Fin.last K) (initWord K)).toAdd = 0 := by
  rw [initWord_def, FreeMonoid.count_apply, toAdd_ofAdd, FreeMonoid.toList_of]
  have hne : (0 : Fin (K + 1)) ≠ Fin.last K := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    exact Nat.ne_of_lt hK hv
  simp [hne]

end StructuralProperties

section ExampleK2

private theorem list_finRange_three :
    List.finRange 3 = [(0 : Fin 3), 1, 2] :=
  rfl

private theorem wolframRuleList_two_ofList (xs : List (Fin 3)) :
    wolframRuleList 2 (FreeMonoid.ofList xs) =
      [FreeMonoid.ofList (xs ++ [0]), FreeMonoid.ofList (xs ++ [1]),
        FreeMonoid.ofList (xs ++ [2])] := by
  rw [wolframRuleList_def, list_finRange_three]
  simp only [List.map_cons, List.map_nil]
  simp only [← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_append]

/-- Level `0` of the `K = 2`, `w₀ = a_0` multiway system has cardinality `1`. -/
theorem wolframLevel_two_initWord_zero_card :
    (wolframLevel 2 (initWord 2) 0).card = 1 := by
  rw [wolframLevel_card]
  rfl

/-- Level `1` of the `K = 2`, `w₀ = a_0` multiway system has cardinality `3`. -/
theorem wolframLevel_two_initWord_one_card :
    (wolframLevel 2 (initWord 2) 1).card = 3 := by
  rw [wolframLevel_card]
  rfl

/-- Level `2` of the `K = 2`, `w₀ = a_0` multiway system has cardinality `9`. -/
theorem wolframLevel_two_initWord_two_card :
    (wolframLevel 2 (initWord 2) 2).card = 9 := by
  rw [wolframLevel_card]
  rfl

/-- Level `3` of the `K = 2`, `w₀ = a_0` multiway system has cardinality `27`. -/
theorem wolframLevel_two_initWord_three_card :
    (wolframLevel 2 (initWord 2) 3).card = 27 := by
  rw [wolframLevel_card]
  rfl

/-- Explicit word list at level `0` for `K = 2` and initial word `a_0`. -/
theorem wolframLevelList_two_initWord_zero :
    wolframLevelList 2 (initWord 2) 0 = [FreeMonoid.ofList [0]] := by
  rw [wolframLevelList_zero, initWord_def, FreeMonoid.ofList_singleton]

/-- Explicit word list at level `1` for `K = 2` and initial word `a_0`. -/
theorem wolframLevelList_two_initWord_one :
    wolframLevelList 2 (initWord 2) 1 =
      [FreeMonoid.ofList [0, 0], FreeMonoid.ofList [0, 1], FreeMonoid.ofList [0, 2]] := by
  rw [wolframLevelList_succ, wolframLevelList_two_initWord_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, wolframRuleList_two_ofList]
  rfl

/-- Explicit word list at level `2` for `K = 2` and initial word `a_0`. -/
theorem wolframLevelList_two_initWord_two :
    wolframLevelList 2 (initWord 2) 2 =
      [ FreeMonoid.ofList [0, 0, 0], FreeMonoid.ofList [0, 0, 1], FreeMonoid.ofList [0, 0, 2],
        FreeMonoid.ofList [0, 1, 0], FreeMonoid.ofList [0, 1, 1], FreeMonoid.ofList [0, 1, 2],
        FreeMonoid.ofList [0, 2, 0], FreeMonoid.ofList [0, 2, 1],
        FreeMonoid.ofList [0, 2, 2] ] := by
  rw [wolframLevelList_succ, wolframLevelList_two_initWord_one]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wolframRuleList_two_ofList,
    List.cons_append, List.nil_append]

/-- Explicit word list of all `27` vertices at level `3` for `K = 2` and `a_0`. -/
theorem wolframLevelList_two_initWord_three :
    wolframLevelList 2 (initWord 2) 3 =
      [ FreeMonoid.ofList [0, 0, 0, 0], FreeMonoid.ofList [0, 0, 0, 1],
        FreeMonoid.ofList [0, 0, 0, 2], FreeMonoid.ofList [0, 0, 1, 0],
        FreeMonoid.ofList [0, 0, 1, 1], FreeMonoid.ofList [0, 0, 1, 2],
        FreeMonoid.ofList [0, 0, 2, 0], FreeMonoid.ofList [0, 0, 2, 1],
        FreeMonoid.ofList [0, 0, 2, 2], FreeMonoid.ofList [0, 1, 0, 0],
        FreeMonoid.ofList [0, 1, 0, 1], FreeMonoid.ofList [0, 1, 0, 2],
        FreeMonoid.ofList [0, 1, 1, 0], FreeMonoid.ofList [0, 1, 1, 1],
        FreeMonoid.ofList [0, 1, 1, 2], FreeMonoid.ofList [0, 1, 2, 0],
        FreeMonoid.ofList [0, 1, 2, 1], FreeMonoid.ofList [0, 1, 2, 2],
        FreeMonoid.ofList [0, 2, 0, 0], FreeMonoid.ofList [0, 2, 0, 1],
        FreeMonoid.ofList [0, 2, 0, 2], FreeMonoid.ofList [0, 2, 1, 0],
        FreeMonoid.ofList [0, 2, 1, 1], FreeMonoid.ofList [0, 2, 1, 2],
        FreeMonoid.ofList [0, 2, 2, 0], FreeMonoid.ofList [0, 2, 2, 1],
        FreeMonoid.ofList [0, 2, 2, 2] ] := by
  rw [wolframLevelList_succ, wolframLevelList_two_initWord_two]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wolframRuleList_two_ofList,
    List.cons_append, List.nil_append]

/-- Level `3` of the `K = 2`, `w₀ = a_0` multiway system consists precisely of the four-letter
words over `{0, 1, 2}` beginning with `0`. -/
theorem mem_wolframLevel_two_initWord_three_iff (w : FreeMonoid (Fin 3)) :
    w ∈ wolframLevel 2 (initWord 2) 3 ↔
      ∃ a b c : Fin 3, w = FreeMonoid.ofList [0, a, b, c] := by
  rw [mem_wolframLevel_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases List.length_eq_three.mp hu with ⟨a, b, c, htu⟩
    refine ⟨a, b, c, ?_⟩
    rw [initWord_def, ← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_toList u, htu,
      ← FreeMonoid.ofList_append]
    rfl
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨FreeMonoid.ofList [a, b, c], by simp, ?_⟩
    rw [initWord_def, ← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_append]
    rfl

/-- Every word at level `3` of the `K = 2`, `w₀ = a_0` multiway system has length `4`. -/
theorem toList_length_mem_wolframLevel_two_initWord_three {w : FreeMonoid (Fin 3)}
    (hw : w ∈ wolframLevel 2 (initWord 2) 3) :
    w.toList.length = 4 := by
  rw [toList_length_mem_wolframLevel 2 hw, initWord_def, FreeMonoid.toList_of,
    List.length_singleton]

end ExampleK2

end Papers.arxiv_2108_08300
