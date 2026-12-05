module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_09450.Binomial
public import Papers.arxiv_2107_09450.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal 2-Colorings of Balanced Complete Multipartite Uniform Hypergraphs

This module formalizes the exact extremal characterization of 2-colorings minimizing the number of
monochromatic edges in balanced complete $k$-partite $r$-uniform hypergraphs with $n \ge r \ge 3$
vertices per class and $k \ge 2$ classes, together with uniqueness up to color and class
permutations and the tripartite $3$-uniform specialization solving Muaengwaeng's problem.

## Main declarations

- **Canonical extremal coloring & characterization**: `thm1CanonicalColoring`,
  `thm1CanonicalColoring_def`, `colorClassCount_thm1CanonicalColoring`,
  `colorClassCount_thm1CanonicalColoring_one`, `colorCount_thm1CanonicalColoring`,
  `colorCount_thm1CanonicalColoring_one`, `IsThm1Extremal`, `isThm1Extremal_def`,
  `isThm1Extremal_thm1CanonicalColoring`, `isThm1Extremal_iff_isBalancedOn`,
  `isThm1Extremal_iff_coloringEquiv`.
- **Fixed-red-count minimization**: `AtMostOnePolychromaticClass`,
  `atMostOnePolychromaticClass_def`, `atMostOnePolychromaticClass_iff`,
  `theorem_one_fixed_red_min_iff`, `theorem_one_fixed_red_unique_perm`.
- **Strict monotonicity in red count**: `theorem_one_canonical_step_lt`.
- **Main extremal theorem & Muaengwaeng's problem**: `theorem_one_isMin_iff`,
  `theorem_one_balanced_min`, `theorem_one_balanced_unique_iff`, `problem_one_muaengwaeng`,
  `problem_one_muaengwaeng_three`.

## Source correspondence

Formalizes Problem 1, Theorem 1, and Section 3 of Teeradej
Kittipassorn and Boonpipop Sirirojrattana, *Monochromatic Edges in Complete Multipartite
Hypergraphs*, `arXiv:2107.09450v1` (`main.tex`, lines 91–104 and
223–293):
- Claim (line 249): `theorem_one_fixed_red_min_iff`, `theorem_one_fixed_red_unique_perm`.
- Monotonicity between canonical fixed-$X$ colorings (lines 263–288):
  `theorem_one_canonical_step_lt`.
- Theorem 1 (`\label{thm:1}`, lines 95–102): `theorem_one_isMin_iff`, `theorem_one_balanced_min`,
  `theorem_one_balanced_unique_iff`.
- Problem 1 (lines 92–94): `problem_one_muaengwaeng`, `problem_one_muaengwaeng_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti.UniformHypergraph
open scoped Finset

/-! ## Canonical Coloring and Extremal Characterization -/

section CanonicalColoring

/-- Canonical extremal 2-coloring of `Fin k × Fin n`: the first `k / 2` classes are colored `0`,
the last `k / 2` classes are colored `1`, and when `k` is odd the middle class has `n / 2` vertices
of color `0` and `n - n / 2` vertices of color `1`. -/
def thm1CanonicalColoring (k n : ℕ) : Fin k × Fin n → Fin 2 :=
  fun p ↦
    if p.1.val < k / 2 then 0
    else if p.1.val = k / 2 ∧ k % 2 = 1 then (if p.2.val < n / 2 then 0 else 1)
    else 1

/-- Definitional unfolding of `thm1CanonicalColoring`. -/
theorem thm1CanonicalColoring_def (k n : ℕ) (p : Fin k × Fin n) :
    thm1CanonicalColoring k n p =
      if p.1.val < k / 2 then 0
      else if p.1.val = k / 2 ∧ k % 2 = 1 then (if p.2.val < n / 2 then 0 else 1)
      else 1 :=
  rfl

private lemma card_fin_filter_lt (n m : ℕ) (hm : m ≤ n) :
    #(Finset.univ.filter (fun j : Fin n ↦ j.val < m)) = m := by
  refine (Finset.card_bij (s := Finset.univ.filter (fun j : Fin n ↦ j.val < m))
    (t := (Finset.univ : Finset (Fin m)))
    (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, by simp [x.isLt], by ext; rfl⟩)).trans
    (Finset.card_fin m)

/-- Exact color-`0` class count of `thm1CanonicalColoring k n` in class `i`. -/
@[simp]
theorem colorClassCount_thm1CanonicalColoring (k n : ℕ) (i : Fin k) :
    colorClassCount Prod.fst (thm1CanonicalColoring k n) 0 i =
      if i.val < k / 2 then n else if i.val = k / 2 ∧ k % 2 = 1 then n / 2 else 0 := by
  rw [colorClassCount_def]
  have hbij :
      #(Finset.univ.filter (fun v : Fin k × Fin n ↦ v.1 = i ∧ thm1CanonicalColoring k n v = 0)) =
        #(Finset.univ.filter (fun j : Fin n ↦ thm1CanonicalColoring k n (i, j) = 0)) :=
    Finset.card_bij (fun v _ ↦ v.2)
      (fun ⟨a, b⟩ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1 ▸ h.2)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (h₁.1.trans h₂.1.symm) hEq)
      (fun b hb ↦ ⟨(i, b), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb, rfl⟩)
  rw [hbij]
  by_cases h1 : i.val < k / 2
  · simp [h1, thm1CanonicalColoring_def]
  · by_cases h2 : i.val = k / 2 ∧ k % 2 = 1
    · have hfilt : Finset.univ.filter (fun j : Fin n ↦ thm1CanonicalColoring k n (i, j) = 0) =
          Finset.univ.filter (fun j : Fin n ↦ j.val < n / 2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, thm1CanonicalColoring_def, h2,
          and_self, ↓reduceIte]
        by_cases hj : j.val < n / 2 <;> simp [hj]
      rw [hfilt, card_fin_filter_lt n (n / 2) (Nat.div_le_self n 2),
        ite_eq_right h1, ite_eq_left h2]
    · have hemp :
          Finset.univ.filter (fun j : Fin n ↦ thm1CanonicalColoring k n (i, j) = 0) = ∅ := by
        ext j; simp [thm1CanonicalColoring_def, h1, h2]
      rw [hemp, Finset.card_empty, ite_eq_right h1, ite_eq_right h2]

/-- Exact color-`1` class count of `thm1CanonicalColoring k n` in class `i`. -/
@[simp]
theorem colorClassCount_thm1CanonicalColoring_one (k n : ℕ) (i : Fin k) :
    colorClassCount Prod.fst (thm1CanonicalColoring k n) 1 i =
      if i.val < k / 2 then 0 else if i.val = k / 2 ∧ k % 2 = 1 then n - n / 2 else n := by
  rw [colorClassCount_fin2_one, classSize_prod_fst, colorClassCount_thm1CanonicalColoring]
  split_ifs <;> omega

private def finRevPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun i := ⟨k - 1 - i.val, by omega⟩
  invFun i := ⟨k - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

private def canonicalCount (k n : ℕ) (i : Fin k) : ℕ :=
  if i.val < k / 2 then n else if i.val = k / 2 ∧ k % 2 = 1 then n / 2 else 0

private def canonicalCountAlt (k n : ℕ) (i : Fin k) : ℕ :=
  if i.val < k / 2 then n else if i.val = k / 2 ∧ k % 2 = 1 then n - n / 2 else 0

private lemma canonicalCountAlt_add_rev (k n : ℕ) (i : Fin k) :
    canonicalCountAlt k n i + canonicalCount k n (finRevPerm k i) = n := by
  dsimp only [canonicalCountAlt, canonicalCount, finRevPerm, Equiv.coe_fn_mk]
  split_ifs <;> omega

private lemma sum_canonicalCount (k n : ℕ) : ∑ i : Fin k, canonicalCount k n i = k * n / 2 := by
  have hsplit : ∑ i : Fin k, canonicalCount k n i =
      ∑ i : Fin k, (if i.val < k / 2 then n else 0) +
        ∑ i : Fin k, (if i.val = k / 2 ∧ k % 2 = 1 then n / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [canonicalCount]; split_ifs <;> omega
  have h1 : ∑ i : Fin k, (if i.val < k / 2 then n else 0) = (k / 2) * n := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul,
      card_fin_filter_lt k (k / 2) (Nat.div_le_self k 2)]
  have h2 : ∑ i : Fin k, (if i.val = k / 2 ∧ k % 2 = 1 then n / 2 else 0) =
      if k % 2 = 1 then n / 2 else 0 := by
    by_cases hodd : k % 2 = 1
    · let mid : Fin k := ⟨k / 2, by omega⟩
      rw [ite_eq_left hodd, Finset.sum_eq_single mid]
      · simp [mid, hodd]
      · intro i _ hne; have hval : i.val ≠ k / 2 := fun h ↦ hne (Fin.ext h); simp [hval]
      · exact fun h ↦ absurd (Finset.mem_univ mid) h
    · simp [hodd]
  rw [hsplit, h1, h2]
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  have hkn : k * n = 2 * ((k / 2) * n) + (k % 2) * n := by
    calc k * n = (2 * (k / 2) + k % 2) * n := congrArg (· * n) hdiv
      _ = 2 * ((k / 2) * n) + (k % 2) * n := by ring
  rw [hkn]; rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> rw [hm] <;> simp; omega

private lemma sum_canonicalCountAlt (k n : ℕ) :
    ∑ i : Fin k, canonicalCountAlt k n i = k * n - k * n / 2 := by
  have h1 := sum_canonicalCount k n
  have htot : ∑ i : Fin k, canonicalCountAlt k n i + ∑ i : Fin k, canonicalCount k n i = k * n := by
    rw [← Equiv.sum_comp (finRevPerm k) (canonicalCount k n), ← Finset.sum_add_distrib]
    simp [canonicalCountAlt_add_rev]
  omega

/-- Total number of color-`0` vertices in `thm1CanonicalColoring k n`. -/
@[simp]
theorem colorCount_thm1CanonicalColoring (k n : ℕ) :
    colorCount (thm1CanonicalColoring k n) 0 = k * n / 2 := by
  rw [← sum_colorClassCount_over_classes (Prod.fst : Fin k × Fin n → Fin k)]
  simp only [colorClassCount_thm1CanonicalColoring]
  exact sum_canonicalCount k n

/-- Total number of color-`1` vertices in `thm1CanonicalColoring k n`. -/
@[simp]
theorem colorCount_thm1CanonicalColoring_one (k n : ℕ) :
    colorCount (thm1CanonicalColoring k n) 1 = k * n - k * n / 2 := by
  rw [colorCount_fin2_one, colorCount_thm1CanonicalColoring]; simp

/-- Structural characterization of extremal 2-colorings of a balanced $k$-partite hypergraph with
class size $n$: up to a permutation of classes, `k / 2` classes are all color `0`, `k / 2` classes
are all color `1`, and when `k` is odd the remaining class has either `n / 2` or `n - n / 2`
vertices of color `0`. -/
def IsThm1Extremal {V : Type*} {k : ℕ} [Fintype V]
    (cls : V → Fin k) (n : ℕ) (c : V → Fin 2) : Prop :=
  ∃ π : Equiv.Perm (Fin k),
    (∀ i : Fin k, i.val < k / 2 → colorClassCount cls c 0 (π i) = n) ∧
    (∀ i : Fin k, k / 2 < i.val ∨ (i.val = k / 2 ∧ k % 2 = 0) →
      colorClassCount cls c 0 (π i) = 0) ∧
    (∀ i : Fin k, i.val = k / 2 → k % 2 = 1 →
      colorClassCount cls c 0 (π i) = n / 2 ∨ colorClassCount cls c 0 (π i) = n - n / 2)

/-- Definitional unfolding of `IsThm1Extremal`. -/
theorem isThm1Extremal_def {V : Type*} {k : ℕ} [Fintype V]
    (cls : V → Fin k) (n : ℕ) (c : V → Fin 2) :
    IsThm1Extremal cls n c =
      ∃ π : Equiv.Perm (Fin k),
        (∀ i : Fin k, i.val < k / 2 → colorClassCount cls c 0 (π i) = n) ∧
        (∀ i : Fin k, k / 2 < i.val ∨ (i.val = k / 2 ∧ k % 2 = 0) →
          colorClassCount cls c 0 (π i) = 0) ∧
        (∀ i : Fin k, i.val = k / 2 → k % 2 = 1 →
          colorClassCount cls c 0 (π i) = n / 2 ∨ colorClassCount cls c 0 (π i) = n - n / 2) :=
  rfl

private lemma isThm1Extremal_iff_exists_perm_canonical {V : Type*} {k n : ℕ} [Fintype V]
    (cls : V → Fin k) (c : V → Fin 2) :
    IsThm1Extremal cls n c ↔
      ∃ π : Equiv.Perm (Fin k),
        (∀ i, colorClassCount cls c 0 (π i) = canonicalCount k n i) ∨
        (∀ i, colorClassCount cls c 0 (π i) = canonicalCountAlt k n i) := by
  rw [isThm1Extremal_def]
  constructor
  · rintro ⟨π, hred, hblue, hmid⟩; refine ⟨π, ?_⟩
    by_cases hodd : k % 2 = 1
    · let m : Fin k := ⟨k / 2, by omega⟩
      rcases hmid m rfl hodd with hm | hm
      · refine Or.inl fun i ↦ ?_; dsimp only [canonicalCount]
        split_ifs with h1 h2
        · exact hred i h1
        · exact (show i = m from Fin.ext h2.1) ▸ hm
        · exact hblue i (by omega)
      · refine Or.inr fun i ↦ ?_; dsimp only [canonicalCountAlt]
        split_ifs with h1 h2
        · exact hred i h1
        · exact (show i = m from Fin.ext h2.1) ▸ hm
        · exact hblue i (by omega)
    · refine Or.inl fun i ↦ ?_; dsimp only [canonicalCount]
      split_ifs with h1 h2
      · exact hred i h1
      · omega
      · exact hblue i (by omega)
  · rintro ⟨π, h | h⟩
    · exact ⟨π, fun i hi ↦ by rw [h i]; exact ite_eq_left hi,
        fun i hi ↦ by rw [h i]; dsimp only [canonicalCount]; split_ifs <;> omega,
        fun i hi hodd ↦ Or.inl <| by
          rw [h i]; dsimp only [canonicalCount]
          rw [ite_eq_right (by omega), ite_eq_left ⟨hi, hodd⟩]⟩
    · exact ⟨π, fun i hi ↦ by rw [h i]; exact ite_eq_left hi,
        fun i hi ↦ by rw [h i]; dsimp only [canonicalCountAlt]; split_ifs <;> omega,
        fun i hi hodd ↦ Or.inr <| by
          rw [h i]; dsimp only [canonicalCountAlt]
          rw [ite_eq_right (by omega), ite_eq_left ⟨hi, hodd⟩]⟩

/-- The canonical coloring `thm1CanonicalColoring k n` satisfies `IsThm1Extremal`. -/
theorem isThm1Extremal_thm1CanonicalColoring (k n : ℕ) :
    IsThm1Extremal (Prod.fst : Fin k × Fin n → Fin k) n (thm1CanonicalColoring k n) :=
  (isThm1Extremal_iff_exists_perm_canonical Prod.fst _).mpr
    ⟨Equiv.refl (Fin k), Or.inl fun i ↦ by simp [canonicalCount]⟩

/-- For a balanced partition `∀ i, classSize cls i = n`, the middle-class condition in
`IsThm1Extremal` is equivalent to balanced color counts `Optimization.IsBalancedOn Finset.univ`
between the two colors in that class. -/
theorem isThm1Extremal_iff_isBalancedOn {V : Type*} {k n : ℕ} [Fintype V]
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin 2) :
    IsThm1Extremal cls n c ↔
      ∃ π : Equiv.Perm (Fin k),
        (∀ i : Fin k, i.val < k / 2 → colorClassCount cls c 0 (π i) = n) ∧
        (∀ i : Fin k, k / 2 < i.val ∨ (i.val = k / 2 ∧ k % 2 = 0) →
          colorClassCount cls c 0 (π i) = 0) ∧
        (∀ i : Fin k, i.val = k / 2 → k % 2 = 1 →
          Optimization.IsBalancedOn (Finset.univ : Finset (Fin 2))
            (fun γ ↦ colorClassCount cls c γ (π i))) := by
  have hmid : ∀ j : Fin k,
      (colorClassCount cls c 0 j = n / 2 ∨ colorClassCount cls c 0 j = n - n / 2) ↔
        Optimization.IsBalancedOn (Finset.univ : Finset (Fin 2))
          (fun γ ↦ colorClassCount cls c γ j) := by
    intro j
    have hsum : colorClassCount cls c 0 j + colorClassCount cls c 1 j = n := by
      rw [colorClassCount_fin2_add, hbal j]
    rw [Optimization.isBalancedOn_iff]
    refine ⟨fun h γ₁ _ γ₂ _ ↦ ?_, fun h ↦ ?_⟩
    · have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h2 γ₁ with rfl | rfl <;> rcases h2 γ₂ with rfl | rfl <;> omega
    · have := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
      have := h 1 (Finset.mem_univ _) 0 (Finset.mem_univ _); omega
  rw [isThm1Extremal_def]
  exact ⟨fun ⟨π, h1, h2, h3⟩ ↦ ⟨π, h1, h2, fun i hi ho ↦ (hmid (π i)).mp (h3 i hi ho)⟩,
    fun ⟨π, h1, h2, h3⟩ ↦ ⟨π, h1, h2, fun i hi ho ↦ (hmid (π i)).mpr (h3 i hi ho)⟩⟩

/-- On `Fin k × Fin n`, a 2-coloring satisfies `IsThm1Extremal` if and only if it is equivalent
(up to color and class permutations) to `thm1CanonicalColoring k n`. -/
theorem isThm1Extremal_iff_coloringEquiv {k n : ℕ} (c : Fin k × Fin n → Fin 2) :
    IsThm1Extremal (Prod.fst : Fin k × Fin n → Fin k) n c ↔
      ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c (thm1CanonicalColoring k n) := by
  have hcan : ∀ i : Fin k,
      colorClassCount Prod.fst (thm1CanonicalColoring k n) 0 i = canonicalCount k n i := fun i ↦
    colorClassCount_thm1CanonicalColoring k n i
  have hle : ∀ j : Fin k, colorClassCount Prod.fst c 0 j ≤ n := fun j ↦ by
    simpa [classSize_prod_fst] using colorClassCount_le_classSize Prod.fst c 0 j
  rw [isThm1Extremal_iff_exists_perm_canonical, coloringEquiv_balanced_fin2_iff]
  constructor
  · rintro ⟨π, h | h⟩
    · exact ⟨π.symm, Or.inl fun j ↦ by
        rw [hcan, ← h (π.symm j), Equiv.apply_symm_apply]⟩
    · refine ⟨π.symm.trans (finRevPerm k), Or.inr fun j ↦ ?_⟩
      rw [Equiv.trans_apply, hcan]
      have h1 := canonicalCountAlt_add_rev k n (π.symm j)
      have h2 := h (π.symm j); rw [Equiv.apply_symm_apply] at h2; omega
  · rintro ⟨π, h | h⟩
    · exact ⟨π.symm, Or.inl fun i ↦ by
        have := h (π.symm i); rw [Equiv.apply_symm_apply, hcan] at this; exact this.symm⟩
    · refine ⟨(finRevPerm k).trans π.symm, Or.inr fun i ↦ ?_⟩
      have h0 := h (π.symm (finRevPerm k i)); rw [Equiv.apply_symm_apply, hcan] at h0
      have h1 := canonicalCountAlt_add_rev k n i
      have h2 := hle (π.symm (finRevPerm k i)); rw [Equiv.trans_apply]; omega

end CanonicalColoring

/-! ## Fixed Red Count Minimization -/

section FixedRedCount

/-- A coloring `c` of `(V, cls)` has *at most one polychromatic class* if any two polychromatic
classes are equal. -/
def AtMostOnePolychromaticClass {V ι C : Type*} (cls : V → ι) (c : V → C) : Prop :=
  ∀ i j, IsPolychromaticClass cls c i → IsPolychromaticClass cls c j → i = j

/-- Definitional unfolding of `AtMostOnePolychromaticClass`. -/
theorem atMostOnePolychromaticClass_def {V ι C : Type*} (cls : V → ι) (c : V → C) :
    AtMostOnePolychromaticClass cls c =
      (∀ i j, IsPolychromaticClass cls c i → IsPolychromaticClass cls c j → i = j) :=
  rfl

/-- Characterization of `AtMostOnePolychromaticClass` in terms of pairs of polychromatic classes. -/
@[grind =]
theorem atMostOnePolychromaticClass_iff {V ι C : Type*} {cls : V → ι} {c : V → C} :
    AtMostOnePolychromaticClass cls c ↔
      ∀ i j, IsPolychromaticClass cls c i → IsPolychromaticClass cls c j → i = j :=
  Iff.rfl

private lemma isPolychromaticClass_fin2_iff {V ι : Type*} [Fintype V] [DecidableEq ι]
    {cls : V → ι} {c : V → Fin 2} {i : ι} :
    IsPolychromaticClass cls c i ↔
      0 < colorClassCount cls c 0 i ∧ colorClassCount cls c 0 i < classSize cls i := by
  have hsum := colorClassCount_fin2_add cls c i
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rw [isPolychromaticClass_iff_exists_two_colors_pos]
  refine ⟨fun ⟨γ₁, γ₂, hne, h1, h2'⟩ ↦ ?_, fun ⟨hp, hlt⟩ ↦ ⟨0, 1, by decide, hp, by omega⟩⟩
  rcases h2 γ₁ with rfl | rfl <;> rcases h2 γ₂ with rfl | rfl
  · exact absurd rfl hne
  · omega
  · omega
  · exact absurd rfl hne

private lemma exists_perm_of_card_filter_eq {k : ℕ} {f g : Fin k → ℕ}
    (h : ∀ m : ℕ, #(Finset.univ.filter (fun i ↦ f i = m)) =
      #(Finset.univ.filter (fun i ↦ g i = m))) :
    ∃ π : Equiv.Perm (Fin k), ∀ i, g (π i) = f i := by
  let e : ∀ m : ℕ, {i : Fin k // f i = m} ≃ {j : Fin k // g j = m} := fun m ↦
    Classical.choice ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, h m])⟩
  exact ⟨((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv g), fun i ↦ (e (f i) ⟨i, rfl⟩).2⟩

private lemma card_filter_of_atMostOne_mid {k n : ℕ} (hn : 1 ≤ n) {f : Fin k → ℕ}
    (hbound : ∀ i, f i ≤ n) (hone : ∀ i j, (0 < f i ∧ f i < n) → (0 < f j ∧ f j < n) → i = j)
    (X : ℕ) (hX : ∑ i : Fin k, f i = X) (m : ℕ) :
    #(Finset.univ.filter (fun i : Fin k ↦ f i = m)) =
      (if m = n then X / n else 0) +
      (if m = X % n ∧ X % n ≠ 0 then 1 else 0) +
      (if m = 0 then k - X / n - (if X % n ≠ 0 then 1 else 0) else 0) := by
  subst hX; set X := ∑ i : Fin k, f i
  let R := Finset.univ.filter (fun i : Fin k ↦ f i = n)
  let B := Finset.univ.filter (fun i : Fin k ↦ f i = 0)
  let P := Finset.univ.filter (fun i : Fin k ↦ 0 < f i ∧ f i < n)
  have hdisjRB : Disjoint R B := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [R, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hdisjRP : Disjoint R P := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [R, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hdisjBP : Disjoint B P := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [B, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : R ∪ (B ∪ P) = Finset.univ := by
    ext i; simp only [R, B, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; have := hbound i; omega
  have hcard_tot : #R + #B + #P = k := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisjRB, hdisjRP⟩),
      Finset.card_union_of_disjoint hdisjBP, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hsumX : X = #R * n + ∑ i ∈ P, f i := by
    rw [show X = ∑ i ∈ R ∪ (B ∪ P), f i by rw [hunion],
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisjRB, hdisjRP⟩),
      Finset.sum_union hdisjBP,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      Nat.nsmul_eq_mul, Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2, zero_add]
  have hdivmod : X / n = #R ∧ #P = (if X % n ≠ 0 then 1 else 0) ∧
      (∀ i ∈ P, f i = X % n) := by
    rcases P.eq_empty_or_nonempty with hPemp | ⟨i₀, hi₀⟩
    · have hXmul : X = #R * n := by rw [hsumX, hPemp, Finset.sum_empty, add_zero]
      have hmod : X % n = 0 := by rw [hXmul, Nat.mul_mod_left]
      exact ⟨by rw [hXmul, Nat.mul_div_cancel _ (by omega)], by simp [hPemp, hmod],
        fun i hi ↦ absurd (hPemp ▸ hi) (Finset.notMem_empty i)⟩
    · have hPeq : P = {i₀} := by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun hi ↦ hone i i₀ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi₀).2,
          fun h ↦ h ▸ hi₀⟩
      have hb : 0 < f i₀ ∧ f i₀ < n := (Finset.mem_filter.mp hi₀).2
      have hXeq : X = n * #R + f i₀ := by rw [hsumX, hPeq, Finset.sum_singleton, Nat.mul_comm]
      have hmod : X % n = f i₀ := by rw [hXeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hb.2]
      refine ⟨by rw [hXeq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb.2, add_zero],
        by rw [hPeq, Finset.card_singleton, ite_eq_left (by omega)], fun i hi ↦ ?_⟩
      rw [hPeq, Finset.mem_singleton] at hi; rw [hi, hmod]
  obtain ⟨hdiv, hPcard, hPval⟩ := hdivmod
  have hrem_lt : X % n < n := Nat.mod_lt X (by omega)
  by_cases hmn : m = n
  · subst hmn; change #R = _; rw [hdiv]; split_ifs <;> omega
  · by_cases hm0 : m = 0
    · subst hm0; change #B = _; rw [hdiv, ← hPcard]; split_ifs <;> omega
    · by_cases hmrem : m = X % n ∧ X % n ≠ 0
      · have hset : Finset.univ.filter (fun i : Fin k ↦ f i = m) = P := by
          ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ by have := hbound i; omega,
            fun h ↦ (hPval i (by simp [P, h])).trans hmrem.1.symm⟩
        rw [hset, hPcard]; split_ifs <;> omega
      · have hemp : Finset.univ.filter (fun i : Fin k ↦ f i = m) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; intro hEq
          have hiP : i ∈ P := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; have := hbound i; omega
          have := hPval i hiP; omega
        rw [hemp, Finset.card_empty, ite_eq_right hmn, ite_eq_right hmrem, ite_eq_right hm0]

private lemma card_filter_atMostOnePolychromaticClass {V : Type*} {k n : ℕ} [Fintype V]
    (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 2) (hpoly : AtMostOnePolychromaticClass cls c) (m : ℕ) :
    #(Finset.univ.filter (fun i : Fin k ↦ colorClassCount cls c 0 i = m)) =
      (if m = n then colorCount c 0 / n else 0) +
      (if m = colorCount c 0 % n ∧ colorCount c 0 % n ≠ 0 then 1 else 0) +
      (if m = 0 then k - colorCount c 0 / n -
        (if colorCount c 0 % n ≠ 0 then 1 else 0) else 0) := by
  exact card_filter_of_atMostOne_mid hn (f := fun i : Fin k ↦ colorClassCount cls c 0 i)
    (fun i ↦ by simpa [hbal i] using colorClassCount_le_classSize cls c 0 i)
    (fun i j hi hj ↦ atMostOnePolychromaticClass_iff.mp hpoly i j
      (isPolychromaticClass_fin2_iff.mpr (by rw [hbal i]; exact hi))
      (isPolychromaticClass_fin2_iff.mpr (by rw [hbal j]; exact hj)))
    (colorCount c 0) (sum_colorClassCount_over_classes cls c 0) m

private lemma exists_classPerm_of_colorClassCount_eq {V ι C : Type*} [Fintype V] [DecidableEq ι]
    [DecidableEq C] (cls : V → ι) (c₁ c₂ : V → C) (π : Equiv.Perm ι)
    (hcnt : ∀ γ i, colorClassCount cls c₂ γ (π i) = colorClassCount cls c₁ γ i) :
    ∃ e : Equiv.Perm V, (∀ v, cls (e v) = π (cls v)) ∧ ∀ v, c₂ (e v) = c₁ v := by
  let g₁ : V → C × ι := fun v ↦ (c₁ v, cls v)
  let g₂ : V → C × ι := fun w ↦ (c₂ w, π.symm (cls w))
  let f : ∀ p : C × ι, {v : V // g₁ v = p} ≃ {w : V // g₂ w = p} := fun ⟨γ, i⟩ ↦
    Classical.choice ⟨Fintype.equivOfCardEq <| by
      rw [Fintype.card_subtype, Fintype.card_subtype,
        show #(Finset.univ.filter (fun v : V ↦ g₁ v = (γ, i))) = colorClassCount cls c₁ γ i by
          rw [colorClassCount_def]; congr 1; ext v; simp [g₁, and_comm],
        show #(Finset.univ.filter (fun w : V ↦ g₂ w = (γ, i))) = colorClassCount cls c₂ γ (π i) by
          rw [colorClassCount_def]; congr 1; ext w; simp [g₂, Equiv.symm_apply_eq, and_comm],
        hcnt γ i]⟩
  exact ⟨((Equiv.sigmaFiberEquiv g₁).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv g₂),
    fun v ↦ (Equiv.symm_apply_eq π).mp (congrArg Prod.snd (f (g₁ v) ⟨v, rfl⟩).2),
    fun v ↦ congrArg Prod.fst (f (g₁ v) ⟨v, rfl⟩).2⟩

/-- Any two 2-colorings of a balanced $k$-partite hypergraph that have the same total number of
color-`0` vertices and each have at most one polychromatic class are equivalent up to a
color-preserving permutation of classes and vertices. -/
theorem theorem_one_fixed_red_unique_perm {V : Type*} {k n : ℕ} [Fintype V]
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c₁ c₂ : V → Fin 2} (hX : colorCount c₁ 0 = colorCount c₂ 0)
    (h₁ : AtMostOnePolychromaticClass cls c₁) (h₂ : AtMostOnePolychromaticClass cls c₂) :
    ∃ (π : Equiv.Perm (Fin k)) (e : Equiv.Perm V),
      (∀ v, cls (e v) = π (cls v)) ∧ ∀ v, c₂ (e v) = c₁ v := by
  have hperm0 : ∃ π : Equiv.Perm (Fin k),
      ∀ i, colorClassCount cls c₂ 0 (π i) = colorClassCount cls c₁ 0 i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨Equiv.refl (Fin k), fun i ↦ ?_⟩
      have := colorClassCount_le_classSize cls c₁ 0 i
      have := colorClassCount_le_classSize cls c₂ 0 i; rw [hbal i] at *; simp; omega
    · exact exists_perm_of_card_filter_eq fun m ↦ by
        rw [card_filter_atMostOnePolychromaticClass hn cls hbal c₁ h₁ m,
          card_filter_atMostOnePolychromaticClass hn cls hbal c₂ h₂ m, hX]
  obtain ⟨π, hπ0⟩ := hperm0
  have hcnt : ∀ γ i, colorClassCount cls c₂ γ (π i) = colorClassCount cls c₁ γ i := fun γ i ↦ by
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) γ with rfl | rfl
    · exact hπ0 i
    · have := colorClassCount_fin2_add cls c₁ i; have := colorClassCount_fin2_add cls c₂ (π i)
      rw [hbal i] at *; rw [hbal (π i)] at *; have := hπ0 i; omega
  obtain ⟨e, hcls, hc⟩ := exists_classPerm_of_colorClassCount_eq cls c₁ c₂ π hcnt
  exact ⟨π, e, hcls, hc⟩

private lemma monochromaticEdgeCount_eq_of_atMostOne {V : Type*} {k n r : ℕ} [Fintype V]
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) {c₁ c₂ : V → Fin 2}
    (hX : colorCount c₁ 0 = colorCount c₂ 0)
    (h₁ : AtMostOnePolychromaticClass cls c₁) (h₂ : AtMostOnePolychromaticClass cls c₂) :
    monochromaticEdgeCount (completeMultipartite r cls) c₁ =
      monochromaticEdgeCount (completeMultipartite r cls) c₂ := by
  obtain ⟨π, e, hcls, hc⟩ := theorem_one_fixed_red_unique_perm cls hbal hX h₁ h₂
  have heq : ColoringEquiv cls c₁ c₂ := ⟨Equiv.refl (Fin 2), π, e, hcls, hc⟩
  exact heq.monochromaticEdgeCount_eq

private lemma exists_fin2_coloring_of_redCounts {V : Type*} {k n : ℕ} [Fintype V]
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (f : Fin k → ℕ) (hf : ∀ i, f i ≤ n) :
    ∃ c : V → Fin 2, ∀ i, colorClassCount cls c 0 i = f i := by
  let a : Fin 2 → Fin k → ℕ := fun γ i ↦ if γ = 0 then f i else n - f i
  have ha : ∀ i, ∑ γ : Fin 2, a γ i = classSize cls i := fun i ↦ by
    rw [Fin.sum_univ_two, hbal i]
    simp only [a, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]; have := hf i; omega
  obtain ⟨c, hc⟩ := exists_coloring_of_colorClassCount cls a ha
  exact ⟨c, fun i ↦ by simpa [a] using hc 0 i⟩

private lemma exists_better_counts_step {k n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    {x : Fin k → ℕ} (hle : ∀ i, x i ≤ n) {i j : Fin k} (hij : i ≠ j)
    (hi : 0 < x i ∧ x i < n) (hj : 0 < x j ∧ x j < n) (hji : x j ≤ x i) :
    ∃ x' : Fin k → ℕ, (∀ l, x' l ≤ n) ∧ (∑ l, x' l = ∑ l, x l) ∧
      #(Finset.univ.filter (fun l ↦ 0 < x' l ∧ x' l < n)) <
        #(Finset.univ.filter (fun l ↦ 0 < x l ∧ x l < n)) ∧
      ∑ l, ((x l).choose r + (n - x l).choose r) <
        ∑ l, ((x' l).choose r + (n - x' l).choose r) := by
  let a := x i; let b := x j; let t := min (n - a) b
  have ht : 1 ≤ t ∧ a + t ≤ n ∧ t ≤ b ∧ (a + t = n ∨ b - t = 0) := by simp only [t]; omega
  let x' : Fin k → ℕ := Function.update (Function.update x i (a + t)) j (b - t)
  have hx'i : x' i = a + t := by simp [x', Function.update_of_ne hij]
  have hx'j : x' j = b - t := by simp [x']
  have hx'o : ∀ l, l ≠ i → l ≠ j → x' l = x l := fun l hli hlj ↦ by
    simp [x', Function.update_of_ne hlj, Function.update_of_ne hli]
  have hle' : ∀ l, x' l ≤ n := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; rw [hx'j]; omega
    · by_cases hli : l = i
      · subst hli; rw [hx'i]; omega
      · rw [hx'o l hli hlj]; exact hle l
  have hsplit_eq : ∀ (g : ℕ → ℕ), ∑ l : Fin k, g (x' l) + g a + g b =
      ∑ l : Fin k, g (x l) + g (a + t) + g (b - t) := fun g ↦ by
    have hj_mem : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, g (x' l) =
        ∑ l ∈ (Finset.univ.erase i).erase j, g (x l) := Finset.sum_congr rfl fun l hl ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hl; rw [hx'o l hl.2.1 hl.1]
    rw [← Finset.add_sum_erase _ (fun l ↦ g (x' l)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l ↦ g (x' l)) hj_mem,
      ← Finset.add_sum_erase _ (fun l ↦ g (x l)) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l ↦ g (x l)) hj_mem, hx'i, hx'j, hrest]
    change g (a + t) + (g (b - t) + _) + g a + g b = g a + (g b + _) + g (a + t) + g (b - t)
    omega
  have hsum' : ∑ l, x' l = ∑ l, x l := by have := hsplit_eq (fun m ↦ m); omega
  have hred_le := choose_add_choose_le (r := r) (by omega) (by omega : b - t ≤ b)
    (by omega : b ≤ a) (by omega : a ≤ a + t) (by omega)
  have hblue_le := choose_add_choose_le (r := r) (by omega) (by omega : n - (a + t) ≤ n - a)
    (by omega : n - a ≤ n - b) (by omega : n - b ≤ n - (b - t)) (by omega)
  have hpair_lt : (a.choose r + (n - a).choose r) + (b.choose r + (n - b).choose r) <
      ((a + t).choose r + (n - (a + t)).choose r) +
        ((b - t).choose r + (n - (b - t)).choose r) := by
    rcases ht.2.2.2 with hat | hbt
    · have := choose_add_choose_lt (r := r) hr (by omega : b - t ≤ b) (by omega : b ≤ a)
        (by omega : a ≤ a + t) (by omega) (by omega) (by omega); omega
    · have := choose_add_choose_lt (r := r) hr (by omega : n - (a + t) ≤ n - a)
        (by omega : n - a ≤ n - b) (by omega : n - b ≤ n - (b - t))
        (by omega) (by omega) (by omega); omega
  have hchoose_lt : ∑ l, ((x l).choose r + (n - x l).choose r) <
      ∑ l, ((x' l).choose r + (n - x' l).choose r) := by
    have := hsplit_eq (fun m ↦ m.choose r + (n - m).choose r); omega
  have hcard_lt : #(Finset.univ.filter (fun l ↦ 0 < x' l ∧ x' l < n)) <
      #(Finset.univ.filter (fun l ↦ 0 < x l ∧ x l < n)) := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun l hl ↦ ?_, fun hEq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      by_cases hlj : l = j
      · subst hlj; exact hj
      · by_cases hli : l = i
        · subst hli; exact hi
        · rwa [hx'o l hli hlj] at hl
    · rcases ht.2.2.2 with hat | hbt
      · have hmem : i ∈ Finset.univ.filter (fun l ↦ 0 < x' l ∧ x' l < n) := by rw [hEq]; simp [hi]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx'i] at hmem; omega
      · have hmem : j ∈ Finset.univ.filter (fun l ↦ 0 < x' l ∧ x' l < n) := by rw [hEq]; simp [hj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx'j] at hmem; omega
  exact ⟨x', hle', hsum', hcard_lt, hchoose_lt⟩

private lemma exists_atMostOne_better_counts {k n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    ∀ m : ℕ, ∀ x : Fin k → ℕ, (∀ i, x i ≤ n) →
      #(Finset.univ.filter (fun l ↦ 0 < x l ∧ x l < n)) = m → 2 ≤ m →
      ∃ x' : Fin k → ℕ, (∀ i, x' i ≤ n) ∧ (∑ i, x' i = ∑ i, x i) ∧
        (∀ i j, (0 < x' i ∧ x' i < n) → (0 < x' j ∧ x' j < n) → i = j) ∧
        ∑ i, ((x i).choose r + (n - x i).choose r) <
          ∑ i, ((x' i).choose r + (n - x' i).choose r) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hle hm hm2
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega :
      1 < #(Finset.univ.filter (fun l ↦ 0 < x l ∧ x l < n)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    obtain ⟨x₁, hle₁, hsum₁, hcard₁, hlt₁⟩ : ∃ x₁ : Fin k → ℕ,
        (∀ l, x₁ l ≤ n) ∧ (∑ l, x₁ l = ∑ l, x l) ∧
        #(Finset.univ.filter (fun l ↦ 0 < x₁ l ∧ x₁ l < n)) < m ∧
        ∑ l, ((x l).choose r + (n - x l).choose r) <
          ∑ l, ((x₁ l).choose r + (n - x₁ l).choose r) := by
      rcases le_total (x j) (x i) with hji | hij_le
      · rw [← hm]; exact exists_better_counts_step hr hn hle hij hi hj hji
      · rw [← hm]; exact exists_better_counts_step hr hn hle hij.symm hj hi hij_le
    set m₁ := #(Finset.univ.filter (fun l ↦ 0 < x₁ l ∧ x₁ l < n))
    by_cases hm₁ : 2 ≤ m₁
    · obtain ⟨x₂, hle₂, hsum₂, hone₂, hlt₂⟩ := ih m₁ hcard₁ x₁ hle₁ rfl hm₁
      exact ⟨x₂, hle₂, hsum₂.trans hsum₁, hone₂, lt_trans hlt₁ hlt₂⟩
    · refine ⟨x₁, hle₁, hsum₁, fun a b ha hb ↦ by_contra fun hab ↦ ?_, hlt₁⟩
      have hcard2 : 2 ≤ m₁ := (Finset.card_pair hab) ▸ Finset.card_le_card fun l hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [ha, hb]
      omega

private lemma monochromaticEdgeCount_lt_of_not_atMostOne {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hn : r ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 2) (hnot : ¬AtMostOnePolychromaticClass cls c) :
    ∃ c' : V → Fin 2, colorCount c' 0 = colorCount c 0 ∧
      AtMostOnePolychromaticClass cls c' ∧
      monochromaticEdgeCount (completeMultipartite r cls) c' <
        monochromaticEdgeCount (completeMultipartite r cls) c := by
  let x : Fin k → ℕ := fun i ↦ colorClassCount cls c 0 i
  have hle : ∀ i, x i ≤ n := fun i ↦ by
    simpa [x, hbal i] using colorClassCount_le_classSize cls c 0 i
  rw [atMostOnePolychromaticClass_iff] at hnot; push Not at hnot
  obtain ⟨i, j, hi, hj, hij⟩ := hnot
  rw [isPolychromaticClass_fin2_iff, hbal i] at hi
  rw [isPolychromaticClass_fin2_iff, hbal j] at hj
  have hm2 : 2 ≤ #(Finset.univ.filter (fun l ↦ 0 < x l ∧ x l < n)) :=
    (Finset.card_pair hij) ▸ Finset.card_le_card fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [x, hi, hj]
  obtain ⟨x', hle', hsum', hone', hlt⟩ := exists_atMostOne_better_counts hr hn _ x hle rfl hm2
  obtain ⟨c', hc'0⟩ := exists_fin2_coloring_of_redCounts cls hbal x' hle'
  have hc'1 : ∀ l, colorClassCount cls c' 1 l = n - x' l := fun l ↦ by
    rw [colorClassCount_fin2_one, hbal l, hc'0 l]
  have hXeq : colorCount c' 0 = colorCount c 0 := by
    rw [← sum_colorClassCount_over_classes cls c' 0, ← sum_colorClassCount_over_classes cls c 0]
    simpa only [hc'0] using hsum'
  have hX1eq : colorCount c' 1 = colorCount c 1 := by
    rw [colorCount_fin2_one, colorCount_fin2_one, hXeq]
  have hpoly' : AtMostOnePolychromaticClass cls c' := fun u v hu hv ↦ by
    rw [isPolychromaticClass_fin2_iff, hbal u, hc'0 u] at hu
    rw [isPolychromaticClass_fin2_iff, hbal v, hc'0 v] at hv; exact hone' u v hu hv
  have hZ1 := monochromaticEdgeCount_completeMultipartite_two_int (by omega : 1 ≤ r) cls c
  have hZ2 := monochromaticEdgeCount_completeMultipartite_two_int (by omega : 1 ≤ r) cls c'
  have hc1 : ∀ l, colorClassCount cls c 1 l = n - x l := fun l ↦ by
    rw [colorClassCount_fin2_one, hbal l]
  have hsumZ :
      ∑ l : Fin k, ((x l).choose r : ℤ) + ∑ l : Fin k, ((n - x l).choose r : ℤ) <
      ∑ l : Fin k, ((x' l).choose r : ℤ) + ∑ l : Fin k, ((n - x' l).choose r : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact_mod_cast hlt
  simp only [hc1, hc'0, hc'1, hXeq, hX1eq] at hZ1 hZ2
  have hZlt : (monochromaticEdgeCount (completeMultipartite r cls) c' : ℤ) <
      (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) := by
    change _ = _ - ∑ l, ((x l).choose r : ℤ) + _ at hZ1; linarith
  exact ⟨c', hXeq, hpoly', by exact_mod_cast hZlt⟩

/-- Among all 2-colorings of a balanced complete $k$-partite $r$-uniform hypergraph
($3 \le r \le n$) with a fixed total number of color-`0` vertices, a coloring minimizes the number
of monochromatic edges if and only if it has at most one polychromatic class. -/
theorem theorem_one_fixed_red_min_iff {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 2) :
    (∀ c' : V → Fin 2, colorCount c' 0 = colorCount c 0 →
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      AtMostOnePolychromaticClass cls c := by
  constructor
  · intro hmin; by_contra hnot
    obtain ⟨c', hX, _, hlt⟩ :=
      monochromaticEdgeCount_lt_of_not_atMostOne (by omega) hn cls hbal c hnot
    have := hmin c' hX; omega
  · intro hpoly c' hX
    by_cases hpoly' : AtMostOnePolychromaticClass cls c'
    · exact le_of_eq (monochromaticEdgeCount_eq_of_atMostOne cls hbal hX.symm hpoly hpoly')
    · obtain ⟨c'', hX'', hpoly'', hlt⟩ :=
        monochromaticEdgeCount_lt_of_not_atMostOne (by omega) hn cls hbal c' hpoly'
      rw [monochromaticEdgeCount_eq_of_atMostOne cls hbal (hX.symm.trans hX''.symm) hpoly hpoly'']
      exact le_of_lt hlt

end FixedRedCount

/-! ## Strict Monotonicity Along Canonical Colorings -/

section CanonicalMonotonicity

private lemma choose_step_lt_of_canonical {k n r' X x kstar : ℕ}
    (hr' : 2 ≤ r') (hn : r' + 1 ≤ n) (hk : 2 ≤ k)
    (hX : X < k * n / 2) (hxi : x < n) (hdecomp : X = kstar * n + x) :
    X.choose r' + (n - x - 1).choose r' < (k * n - X - 1).choose r' + x.choose r' := by
  have h2X : 2 * X + 2 ≤ k * n := by omega
  have hdn : n ≤ k * n - X - 1 := by have := Nat.mul_le_mul_right n hk; omega
  by_cases hcase : n - x - 1 < x
  · have := choose_lt_choose_of_lt (r := r') (by omega) (by omega : X < k * n - X - 1) (by omega)
    have := Nat.choose_le_choose r' (by omega : n - x - 1 ≤ x); omega
  · have hkstar : 2 * kstar + 1 ≤ k := by
      have := Nat.lt_of_mul_lt_mul_right (show 2 * kstar * n < k * n by nlinarith); omega
    have hsum : X + (n - x - 1) ≤ x + (k * n - X - 1) := by
      have hmul : (2 * kstar + 1) * n ≤ k * n := Nat.mul_le_mul_right n hkstar
      have : 2 * (kstar * n) + n ≤ k * n := by linarith
      omega
    have := choose_add_choose_lt_of_bounds hr' (by omega : x ≤ X) (by omega : x ≤ n - x - 1)
      (by omega : X ≤ k * n - X - 1) (by omega : n - x - 1 ≤ k * n - X - 1) hsum
      (by omega) (by omega : r' ≤ k * n - X - 1); omega

/-- Strict monotonicity between canonical 2-colorings with adjacent color-`0` counts: for
$3 \le r \le n$, $2 \le k$, and $X < \lfloor kn / 2 \rfloor$, any 2-coloring with at most one
polychromatic class and $X + 1$ color-`0` vertices has strictly fewer monochromatic edges than any
2-coloring with at most one polychromatic class and $X$ color-`0` vertices. -/
theorem theorem_one_canonical_step_lt {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk : 2 ≤ k) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c₁ c₂ : V → Fin 2} (h₁ : AtMostOnePolychromaticClass cls c₁)
    (h₂ : AtMostOnePolychromaticClass cls c₂)
    (hX : colorCount c₁ 0 < k * n / 2) (hstep : colorCount c₂ 0 = colorCount c₁ 0 + 1) :
    monochromaticEdgeCount (completeMultipartite r cls) c₂ <
      monochromaticEdgeCount (completeMultipartite r cls) c₁ := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hcardV : Fintype.card V = k * n := by rw [← sum_classSize_eq_card cls]; simp [hbal]
  set X := colorCount c₁ 0
  have h2X : 2 * X + 2 ≤ k * n := by omega
  have hpick : ∃ i : Fin k, colorClassCount cls c₁ 0 i < n ∧
      ∀ j, j ≠ i → ¬IsPolychromaticClass cls c₁ j := by
    by_cases hex : ∃ i : Fin k, IsPolychromaticClass cls c₁ i
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i, by have := (isPolychromaticClass_fin2_iff.mp hi).2; rwa [hbal i] at this,
        fun j hji hj ↦ hji (atMostOnePolychromaticClass_iff.mp h₁ j i hj hi)⟩
    · push Not at hex
      have hex_lt : ∃ i : Fin k, colorClassCount cls c₁ 0 i < n := by
        by_contra hall; push Not at hall
        have hsum : k * n ≤ X := by
          rw [show X = ∑ j : Fin k, colorClassCount cls c₁ 0 j from
            (sum_colorClassCount_over_classes cls c₁ 0).symm]
          simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hall j
        omega
      obtain ⟨i, hi⟩ := hex_lt; exact ⟨i, hi, fun j _ ↦ hex j⟩
  obtain ⟨i, hxi, hother⟩ := hpick
  have hblue_pos : 0 < colorClassCount cls c₁ 1 i := by
    have := colorClassCount_fin2_add cls c₁ i; rw [hbal i] at this; omega
  rw [colorClassCount_def] at hblue_pos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hblue_pos
  obtain ⟨hvi, hv1⟩ : cls v = i ∧ c₁ v = 1 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv
  let c₁' : V → Fin 2 := Function.update c₁ v 0
  have hc₁'_X : colorCount c₁' 0 = X + 1 := by simp [c₁', colorCount_update, hv1, X]
  have hc₁'_poly : AtMostOnePolychromaticClass cls c₁' := by
    have hnot : ∀ j, j ≠ i → ¬IsPolychromaticClass cls c₁' j := fun j hji hj ↦ by
      apply hother j hji; rw [isPolychromaticClass_fin2_iff] at hj ⊢
      rwa [show colorClassCount cls c₁' 0 j = colorClassCount cls c₁ 0 j by
        simp [c₁', colorClassCount_update, hvi, hji.symm]] at hj
    intro a b ha hb
    exact (by_contra fun hne ↦ hnot a hne ha).trans (by_contra fun hne ↦ hnot b hne hb).symm
  rw [monochromaticEdgeCount_eq_of_atMostOne cls hbal (hstep.trans hc₁'_X.symm) h₂ hc₁'_poly]
  have hsub := recolor_monochromaticEdgeCount_sub (r := r') cls c₁ v 0 (by rw [hv1]; decide)
  rw [hvi, hv1, colorCount_fin2_one, hcardV, colorClassCount_fin2_one, hbal i] at hsub
  let R := Finset.univ.filter (fun j : Fin k ↦ colorClassCount cls c₁ 0 j = n)
  have hdecomp : X = #R * n + colorClassCount cls c₁ 0 i := by
    rw [show X = ∑ j : Fin k, colorClassCount cls c₁ 0 j from
        (sum_colorClassCount_over_classes cls c₁ 0).symm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hRsub : R ⊆ Finset.univ.erase i := fun j hj ↦ by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨fun hji ↦ by subst hji; omega, Finset.mem_univ j⟩
    rw [← Finset.sum_sdiff hRsub, Finset.sum_eq_zero fun j hj ↦ ?_, zero_add,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
      Nat.nsmul_eq_mul, add_comm]
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, R,
      Finset.mem_filter, true_and] at hj
    have hnp := hother j hj.1; rw [isPolychromaticClass_fin2_iff, hbal j] at hnp
    have hle := colorClassCount_le_classSize cls c₁ 0 j; rw [hbal j] at hle; omega
  have hltZ : ((X.choose r' + (n - colorClassCount cls c₁ 0 i - 1).choose r' : ℕ) : ℤ) <
      (((k * n - X - 1).choose r' + (colorClassCount cls c₁ 0 i).choose r' : ℕ) : ℤ) := by
    exact_mod_cast choose_step_lt_of_canonical (by omega) hn hk hX hxi hdecomp
  push_cast at hltZ; change _ - _ = _ at hsub; exact_mod_cast (by linarith :
    (monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c₁' : ℤ) <
      (monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c₁ : ℤ))

end CanonicalMonotonicity

/-! ## Main Extremal Theorem and Tripartite Specialization -/

section MainTheorem

private lemma exists_atMostOnePolychromaticClass_colorCount {V : Type*} {k n : ℕ} [Fintype V]
    (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) {X : ℕ} (hX : X ≤ k * n) :
    ∃ c : V → Fin 2, AtMostOnePolychromaticClass cls c ∧ colorCount c 0 = X := by
  let q := X / n; let rem := X % n
  have hrem_lt : rem < n := Nat.mod_lt X (by omega)
  have hq_le : q ≤ k := by
    by_contra hgt
    have h1 : (k + 1) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
    have h2 : q * n ≤ X := Nat.div_mul_le_self X n; nlinarith
  have hq_lt : rem ≠ 0 → q < k := fun hne ↦ by
    by_contra hge; have hdm : n * q + rem = X := Nat.div_add_mod X n
    rw [show q = k by omega, Nat.mul_comm] at hdm; omega
  let f : Fin k → ℕ := fun i ↦ if i.val < q then n else if i.val = q then rem else 0
  obtain ⟨c, hc0⟩ := exists_fin2_coloring_of_redCounts cls hbal f
    fun i ↦ by dsimp only [f]; split_ifs <;> omega
  refine ⟨c, fun i j hi hj ↦ ?_, ?_⟩
  · rw [isPolychromaticClass_fin2_iff, hbal i, hc0 i] at hi
    rw [isPolychromaticClass_fin2_iff, hbal j, hc0 j] at hj
    have hiq : i.val = q := by dsimp only [f] at hi; split_ifs at hi <;> omega
    have hjq : j.val = q := by dsimp only [f] at hj; split_ifs at hj <;> omega
    exact Fin.ext (hiq.trans hjq.symm)
  · rw [← sum_colorClassCount_over_classes cls c 0]; simp only [hc0]
    have hsplit : ∑ i : Fin k, f i = ∑ i : Fin k, (if i.val < q then n else 0) +
        ∑ i : Fin k, (if i.val = q then rem else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; split_ifs <;> omega
    have h1 : ∑ i : Fin k, (if i.val < q then n else 0) = q * n := by
      rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, card_fin_filter_lt k q hq_le]
    have h2 : ∑ i : Fin k, (if i.val = q then rem else 0) = rem := by
      by_cases hrem0 : rem = 0
      · simp [hrem0]
      · let i₀ : Fin k := ⟨q, hq_lt hrem0⟩
        rw [Finset.sum_eq_single i₀
          (fun i _ hne ↦ by simp [show i.val ≠ q from fun h ↦ hne (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [i₀]
    rw [hsplit, h1, h2, Nat.mul_comm]; exact Nat.div_add_mod X n

private lemma isThm1Extremal_iff_atMostOne_and_count {V : Type*} {k n : ℕ} [Fintype V]
    (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin 2) :
    IsThm1Extremal cls n c ↔
      AtMostOnePolychromaticClass cls c ∧
        (colorCount c 0 = k * n / 2 ∨ colorCount c 0 = k * n - k * n / 2) := by
  have hprof : ∀ (g : Fin k → ℕ) (S : ℕ),
      (∀ i, g i ≤ n) → (∀ i, 0 < g i ∧ g i < n → i.val = k / 2) → (∑ i : Fin k, g i = S) →
      ((∃ π : Equiv.Perm (Fin k), ∀ i, colorClassCount cls c 0 (π i) = g i) ↔
        AtMostOnePolychromaticClass cls c ∧ colorCount c 0 = S) := by
    intro g S hgle hgmid hgsum
    constructor
    · rintro ⟨π, h⟩
      refine ⟨fun j₁ j₂ hj₁ hj₂ ↦ ?_, ?_⟩
      · have hv : ∀ j, IsPolychromaticClass cls c j → (π.symm j).val = k / 2 := fun j hj ↦ by
          rw [isPolychromaticClass_fin2_iff, hbal j] at hj
          have h0 := h (π.symm j); rw [Equiv.apply_symm_apply] at h0; exact hgmid _ (h0 ▸ hj)
        exact π.symm.injective (Fin.ext ((hv j₁ hj₁).trans (hv j₂ hj₂).symm))
      · rw [← sum_colorClassCount_over_classes cls c 0, ← Equiv.sum_comp π]; simp only [h, hgsum]
    · rintro ⟨hpoly, hX⟩
      exact exists_perm_of_card_filter_eq (f := g)
        (g := fun i : Fin k ↦ colorClassCount cls c 0 i) fun m ↦ by
        rw [card_filter_of_atMostOne_mid hn hgle
            (fun i j hi hj ↦ Fin.ext ((hgmid i hi).trans (hgmid j hj).symm))
            (colorCount c 0) (hgsum.trans hX.symm) m,
          card_filter_atMostOnePolychromaticClass hn cls hbal c hpoly m]
  have h1 := hprof (canonicalCount k n) (k * n / 2)
    (fun i ↦ by dsimp only [canonicalCount]; split_ifs <;> omega)
    (fun i hi ↦ by dsimp only [canonicalCount] at hi; split_ifs at hi <;> omega)
    (sum_canonicalCount k n)
  have h2 := hprof (canonicalCountAlt k n) (k * n - k * n / 2)
    (fun i ↦ by dsimp only [canonicalCountAlt]; split_ifs <;> omega)
    (fun i hi ↦ by dsimp only [canonicalCountAlt] at hi; split_ifs at hi <;> omega)
    (sum_canonicalCountAlt k n)
  rw [isThm1Extremal_iff_exists_perm_canonical, exists_or, h1, h2, ← and_or_left]

private lemma theorem_one_canonical_lt_of_lt {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk : 2 ≤ k) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) :
    ∀ d : ℕ, ∀ c₁ c₂ : V → Fin 2,
      AtMostOnePolychromaticClass cls c₁ → AtMostOnePolychromaticClass cls c₂ →
      colorCount c₂ 0 = colorCount c₁ 0 + (d + 1) → colorCount c₂ 0 ≤ k * n / 2 →
      monochromaticEdgeCount (completeMultipartite r cls) c₂ <
        monochromaticEdgeCount (completeMultipartite r cls) c₁ := by
  intro d; induction d with
  | zero => exact fun c₁ c₂ h₁ h₂ hstep hle ↦
      theorem_one_canonical_step_lt hr hn hk cls hbal h₁ h₂ (by omega) hstep
  | succ d ih =>
    intro c₁ c₂ h₁ h₂ hstep hle
    obtain ⟨cm, hm_poly, hm_X⟩ := exists_atMostOnePolychromaticClass_colorCount
      (by omega) cls hbal (show colorCount c₁ 0 + 1 ≤ k * n by omega)
    exact lt_trans (ih cm c₂ hm_poly h₂ (by omega) hle)
      (theorem_one_canonical_step_lt hr hn hk cls hbal h₁ hm_poly (by omega) hm_X)

/-- Exact characterization of 2-colorings minimizing the number of monochromatic edges in a
balanced complete $k$-partite $r$-uniform hypergraph with $3 \le r \le n$ and $2 \le k$: a
2-coloring achieves the minimum if and only if it satisfies `IsThm1Extremal`. -/
theorem theorem_one_isMin_iff {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk : 2 ≤ k) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 2) :
    (∀ c' : V → Fin 2,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      IsThm1Extremal cls n c := by
  have hcardV : Fintype.card V = k * n := by rw [← sum_classSize_eq_card cls]; simp [hbal]
  have hopt_le : k * n / 2 ≤ k * n := Nat.div_le_self _ 2
  obtain ⟨copt, hopt_poly, hopt_X⟩ :=
    exists_atMostOnePolychromaticClass_colorCount (by omega) cls hbal hopt_le
  have hcmp : ∀ g : V → Fin 2,
      monochromaticEdgeCount (completeMultipartite r cls) copt ≤
        monochromaticEdgeCount (completeMultipartite r cls) g ∧
      (monochromaticEdgeCount (completeMultipartite r cls) g =
        monochromaticEdgeCount (completeMultipartite r cls) copt ↔
        IsThm1Extremal cls n g) := fun g ↦ by
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let gs : V → Fin 2 := if colorCount g 0 ≤ k * n / 2 then g else σ ∘ g
    have hswap0 : colorCount (σ ∘ g) 0 = k * n - colorCount g 0 := by
      rw [show colorCount (σ ∘ g) 0 = colorCount g 1 by
        simpa [σ] using colorCount_comp_equiv g σ 1, colorCount_fin2_one, hcardV]
    have htot : colorCount g 0 ≤ k * n := by
      have := colorCount_fin2_add g; rw [hcardV] at this; omega
    have hgs_M : monochromaticEdgeCount (completeMultipartite r cls) gs =
        monochromaticEdgeCount (completeMultipartite r cls) g := by
      dsimp only [gs]; split_ifs
      · rfl
      · exact monochromaticEdgeCount_comp_equiv (completeMultipartite r cls) g σ
    have hgs_X_le : colorCount gs 0 ≤ k * n / 2 := by dsimp only [gs]; split_ifs <;> omega
    have hgs_X_eq : colorCount gs 0 = k * n / 2 ↔
        colorCount g 0 = k * n / 2 ∨ colorCount g 0 = k * n - k * n / 2 := by
      dsimp only [gs]; split_ifs <;> omega
    have hgs_poly : AtMostOnePolychromaticClass cls gs ↔ AtMostOnePolychromaticClass cls g := by
      dsimp only [gs]; split_ifs
      · exact Iff.rfl
      · have hps : ∀ i : Fin k,
            IsPolychromaticClass cls (σ ∘ g) i ↔ IsPolychromaticClass cls g i := fun i ↦ by
          rw [isPolychromaticClass_fin2_iff, isPolychromaticClass_fin2_iff, hbal i,
            show colorClassCount cls (σ ∘ g) 0 i = colorClassCount cls g 1 i by
              simpa [σ] using colorClassCount_comp_equiv cls g σ 1 i,
            colorClassCount_fin2_one, hbal i]
          have := colorClassCount_le_classSize cls g 0 i; rw [hbal i] at this; omega
        simp only [atMostOnePolychromaticClass_iff, hps]
    rw [isThm1Extremal_iff_atMostOne_and_count (by omega) cls hbal g, ← hgs_M, ← hgs_poly,
      ← hgs_X_eq]
    obtain ⟨ccan, hcan_poly, hcan_X⟩ := exists_atMostOnePolychromaticClass_colorCount
      (by omega) cls hbal (le_trans hgs_X_le hopt_le)
    have hcan_le_gs := (theorem_one_fixed_red_min_iff hr hn cls hbal ccan).mpr hcan_poly gs
      hcan_X.symm
    have hopt_le_can : monochromaticEdgeCount (completeMultipartite r cls) copt ≤
        monochromaticEdgeCount (completeMultipartite r cls) ccan := by
      rcases eq_or_lt_of_le hgs_X_le with hEq | hlt
      · exact le_of_eq (monochromaticEdgeCount_eq_of_atMostOne cls hbal
          (hopt_X.trans (hcan_X.trans hEq).symm) hopt_poly hcan_poly)
      · exact le_of_lt (theorem_one_canonical_lt_of_lt hr hn hk cls hbal
          (k * n / 2 - colorCount gs 0 - 1) ccan copt hcan_poly hopt_poly (by omega) (by omega))
    refine ⟨le_trans hopt_le_can hcan_le_gs, fun hMeq ↦ ?_, fun ⟨hp, hX⟩ ↦
      monochromaticEdgeCount_eq_of_atMostOne cls hbal (hX.trans hopt_X.symm) hp hopt_poly⟩
    have hpoly_gs : AtMostOnePolychromaticClass cls gs := by_contra fun hnot ↦ by
      obtain ⟨c', hX', _, hlt'⟩ :=
        monochromaticEdgeCount_lt_of_not_atMostOne (by omega) hn cls hbal gs hnot
      have := (theorem_one_fixed_red_min_iff hr hn cls hbal ccan).mpr hcan_poly c'
        (hX'.trans hcan_X.symm); omega
    have hX_gs : colorCount gs 0 = k * n / 2 := by_contra fun hne ↦ by
      have := theorem_one_canonical_lt_of_lt hr hn hk cls hbal
        (k * n / 2 - colorCount gs 0 - 1) gs copt hpoly_gs hopt_poly (by omega) (by omega); omega
    exact ⟨hpoly_gs, hX_gs⟩
  exact ⟨fun hmin ↦ (hcmp c).2.mp (le_antisymm (hmin copt) (hcmp c).1),
    fun hext c' ↦ by rw [(hcmp c).2.mpr hext]; exact (hcmp c').1⟩

/-- On `balancedCompleteMultipartite k n r` ($3 \le r \le n$, $2 \le k$),
`thm1CanonicalColoring k n` minimizes the number of monochromatic edges among all 2-colorings. -/
theorem theorem_one_balanced_min {k n r : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) (hk : 2 ≤ k)
    (c : Fin k × Fin n → Fin 2) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) (thm1CanonicalColoring k n) ≤
      monochromaticEdgeCount (balancedCompleteMultipartite k n r) c := by
  rw [balancedCompleteMultipartite_def]
  exact (theorem_one_isMin_iff hr hn hk Prod.fst (classSize_prod_fst k n)
    (thm1CanonicalColoring k n)).mpr (isThm1Extremal_thm1CanonicalColoring k n) c

/-- On `balancedCompleteMultipartite k n r` ($3 \le r \le n$, $2 \le k$), a 2-coloring achieves the
minimum number of monochromatic edges if and only if it is equivalent to `thm1CanonicalColoring k n`
up to a permutation of colors and classes. -/
theorem theorem_one_balanced_unique_iff {k n r : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) (hk : 2 ≤ k)
    (c : Fin k × Fin n → Fin 2) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) c =
        monochromaticEdgeCount (balancedCompleteMultipartite k n r) (thm1CanonicalColoring k n) ↔
      ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c (thm1CanonicalColoring k n) := by
  rw [← isThm1Extremal_iff_coloringEquiv,
    ← theorem_one_isMin_iff hr hn hk Prod.fst (classSize_prod_fst k n) c]
  refine ⟨fun hEq c' ↦ ?_, fun hmin ↦ ?_⟩
  · rw [← balancedCompleteMultipartite_def, hEq]; exact theorem_one_balanced_min hr hn hk c'
  · rw [balancedCompleteMultipartite_def]
    exact le_antisymm (hmin (thm1CanonicalColoring k n))
      (by rw [← balancedCompleteMultipartite_def]; exact theorem_one_balanced_min hr hn hk c)

/-- Solution to Muaengwaeng's problem for all class sizes $n \ge 3$: a 2-coloring of the balanced
complete tripartite 3-uniform hypergraph `balancedCompleteMultipartite 3 n 3` minimizes the number
of monochromatic edges if and only if it is equivalent up to color and class permutations to
`thm1CanonicalColoring 3 n` (one class all color `0`, one class all color `1`, and one balanced
class with `n / 2` vertices of color `0` and `n - n / 2` vertices of color `1`). -/
theorem problem_one_muaengwaeng {n : ℕ} (hn : 3 ≤ n) (c : Fin 3 × Fin n → Fin 2) :
    (∀ c' : Fin 3 × Fin n → Fin 2,
      monochromaticEdgeCount (balancedCompleteMultipartite 3 n 3) c ≤
        monochromaticEdgeCount (balancedCompleteMultipartite 3 n 3) c') ↔
      ColoringEquiv (Prod.fst : Fin 3 × Fin n → Fin 3) c (thm1CanonicalColoring 3 n) := by
  rw [← theorem_one_balanced_unique_iff (by decide : 3 ≤ 3) hn (by decide : 2 ≤ 3) c]
  exact ⟨fun hmin ↦ le_antisymm (hmin (thm1CanonicalColoring 3 n))
    (theorem_one_balanced_min (by decide) hn (by decide) c),
    fun hEq c' ↦ hEq.symm ▸ theorem_one_balanced_min (by decide) hn (by decide) c'⟩

/-- Concrete intended-domain check for the balanced complete tripartite 3-uniform hypergraph with
3 vertices per class: every 2-coloring has at least 12 monochromatic edges, with equality if and
only if it is equivalent to `thm1CanonicalColoring 3 3` up to color and class permutations. -/
theorem problem_one_muaengwaeng_three (c : Fin 3 × Fin 3 → Fin 2) :
    12 ≤ monochromaticEdgeCount (balancedCompleteMultipartite 3 3 3) c ∧
      (monochromaticEdgeCount (balancedCompleteMultipartite 3 3 3) c = 12 ↔
        ColoringEquiv (Prod.fst : Fin 3 × Fin 3 → Fin 3) c (thm1CanonicalColoring 3 3)) := by
  have h12 : monochromaticEdgeCount (balancedCompleteMultipartite 3 3 3)
      (thm1CanonicalColoring 3 3) = 12 := by
    rw [monochromaticEdgeCount_balanced_two (by decide : 1 ≤ 3), Fin.sum_univ_three,
      Fin.sum_univ_three, colorCount_thm1CanonicalColoring, colorClassCount_thm1CanonicalColoring,
      colorClassCount_thm1CanonicalColoring, colorClassCount_thm1CanonicalColoring]; decide
  rw [← h12]
  exact ⟨theorem_one_balanced_min (by decide) (by decide) (by decide) c,
    theorem_one_balanced_unique_iff (by decide) (by decide) (by decide) c⟩

end MainTheorem

end Papers.arxiv_2107_09450
