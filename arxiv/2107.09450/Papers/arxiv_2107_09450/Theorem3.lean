module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_09450.ThreeColorSwap

import Papers.arxiv_2107_09450.PrelimCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal 3-Colorings of Balanced Complete Multipartite Uniform Hypergraphs

This module completes the classification of minimum 3-colorings of balanced complete $k$-partite
$r$-uniform hypergraphs when $k \equiv 0, 1 \pmod 3$ and $n \ge r \ge 3$, $k \ge 3$, eliminating
all non-extremal canonical forms ($F_4, F_3, F_5, F_2$, and unbalanced $F_1$) when
$k \equiv 1 \pmod 3$, proving uniqueness up to permutations of colors and classes, and exhibiting a
counterexample to the color-only uniqueness wording in the source theorem statement.

## Main declarations

- **Canonical coloring & extremal characterization**: `thm3CanonicalColoring`,
  `thm3CanonicalColoring_def`, `colorClassCount_thm3CanonicalColoring`, `IsThm3Extremal`,
  `isThm3Extremal_def`, `isThm3Extremal_iff_coloringEquiv`.
- **Main extremal theorems**: `theorem_three_mod_zero_isMin_iff`,
  `theorem_three_mod_one_isMin_iff`, `theorem_three_isMin_iff`, `theorem_three_balanced_min`,
  `theorem_three_balanced_unique_iff`.
- **Uniqueness statement discrepancy witness**: `thm3_erratum_class_perm`.

## Source correspondence

Formalizes Theorem 3 and the second half of Section 5 of
Teeradej Kittipassorn and Boonpipop Sirirojrattana, *Monochromatic Edges in Complete Multipartite
Hypergraphs*, `arXiv:2107.09450v1` (`main.tex`, lines 118–131 and
928–1053):
- Elimination of canonical form $F_4$ (line 928) and Cases 0 and 1.1–1.4 (lines 932–1053):
  `theorem_three_mod_zero_isMin_iff`, `theorem_three_mod_one_isMin_iff`.
- Theorem 3 (`\label{thm:3}`, lines 118–131): `thm3CanonicalColoring`, `IsThm3Extremal`,
  `isThm3Extremal_iff_coloringEquiv`, `theorem_three_isMin_iff`, `theorem_three_balanced_min`,
  `theorem_three_balanced_unique_iff`.

## Formalization Notes

1. In the statement of Theorem 3 (`main.tex` line 130), uniqueness of the extremal 3-coloring is
   stated "up to a permutation of colors", omitting permutations of vertex classes (which are
   explicitly included at the end of the proof on line 1052: "unique up to a permutation of colors
   and classes"). On `balancedCompleteMultipartite 4 3 3` ($k = 4 \equiv 1 \pmod 3$, $n = r = 3$),
   `thm3_erratum_class_perm` exhibits two optimal 3-colorings both achieving the global minimum $9$
   monochromatic edges that are not equivalent by any permutation of colors alone (`¬ ColorEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti.UniformHypergraph
open scoped Finset

/-! ## Canonical Coloring and Extremal Characterization -/

section CanonicalAndEquiv

/-- Canonical 3-coloring of `Fin k × Fin n`: the first `k / 3` classes receive color `0`, the next
`k / 3` receive `1`, the next `k / 3` receive `2`, and any remaining class (in particular the last
class when `k % 3 = 1`) cycles colors across its vertices via `p.2.val % 3`. -/
def thm3CanonicalColoring (k n : ℕ) : Fin k × Fin n → Fin 3 :=
  fun p ↦
    if p.1.val < k / 3 then 0
    else if p.1.val < 2 * (k / 3) then 1
    else if p.1.val < 3 * (k / 3) then 2
    else ⟨p.2.val % 3, Nat.mod_lt p.2.val (by decide)⟩

/-- Definitional unfolding of `thm3CanonicalColoring`. -/
theorem thm3CanonicalColoring_def (k n : ℕ) (p : Fin k × Fin n) :
    thm3CanonicalColoring k n p =
      if p.1.val < k / 3 then 0
      else if p.1.val < 2 * (k / 3) then 1
      else if p.1.val < 3 * (k / 3) then 2
      else ⟨p.2.val % 3, Nat.mod_lt p.2.val (by decide)⟩ :=
  rfl

private lemma card_fin_mod_three (n : ℕ) (γ : Fin 3) :
    #(Finset.univ.filter (fun j : Fin n ↦ j.val % 3 = γ.val)) =
      n / 3 + if γ.val < n % 3 then 1 else 0 := by
  let t : ℕ := n / 3 + if γ.val < n % 3 then 1 else 0
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin t)))
    (fun j hj_mem ↦ ⟨j.val / 3, by
      have hj : j.val < n := j.isLt
      have hmod : j.val % 3 = γ.val := (Finset.mem_filter.mp hj_mem).2
      have hdm := Nat.div_add_mod j.val 3
      have hndm := Nat.div_add_mod n 3
      dsimp only [t]; split_ifs <;> omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have hq : j₁.val / 3 = j₂.val / 3 := congrArg Fin.val h
      have hr₁ : j₁.val % 3 = γ.val := (Finset.mem_filter.mp hj₁).2
      have hr₂ : j₂.val % 3 = γ.val := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega))
    (fun m _ ↦ ?_)).trans (Finset.card_fin t)
  have hm : m.val < t := m.isLt
  have hlt : 3 * m.val + γ.val < n := by
    have hγ := γ.isLt; dsimp only [t] at hm; split_ifs at hm <;> omega
  refine ⟨⟨3 * m.val + γ.val, hlt⟩, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hγ := γ.isLt; omega
  · ext; dsimp only; have hγ := γ.isLt; omega

/-- Color-class counts of `thm3CanonicalColoring k n`. -/
theorem colorClassCount_thm3CanonicalColoring (k n : ℕ) (γ : Fin 3) (i : Fin k) :
    colorClassCount Prod.fst (thm3CanonicalColoring k n) γ i =
      if i.val < k / 3 then (if γ = 0 then n else 0)
      else if i.val < 2 * (k / 3) then (if γ = 1 then n else 0)
      else if i.val < 3 * (k / 3) then (if γ = 2 then n else 0)
      else n / 3 + if γ.val < n % 3 then 1 else 0 := by
  rw [colorClassCount_def]
  have hbij : #(Finset.univ.filter
      (fun v : Fin k × Fin n ↦ v.1 = i ∧ thm3CanonicalColoring k n v = γ)) =
      #(Finset.univ.filter (fun j : Fin n ↦ thm3CanonicalColoring k n (i, j) = γ)) :=
    Finset.card_bij (fun v _ ↦ v.2)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hv.1]; exact hv.2)
      (fun u hu v hv huv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        exact Prod.ext (hu.1.trans hv.1.symm) huv)
      (fun j hj ↦ ⟨(i, j), by simpa using hj, rfl⟩)
  rw [hbij]
  simp only [thm3CanonicalColoring_def]
  by_cases hi1 : i.val < k / 3
  · simp only [hi1, ↓reduceIte]
    by_cases hγ : γ = 0
    · subst hγ; simp
    · simp [hγ, Ne.symm hγ]
  · by_cases hi2 : i.val < 2 * (k / 3)
    · simp only [hi1, hi2, ↓reduceIte]
      by_cases hγ : γ = 1
      · subst hγ; simp
      · simp [hγ, Ne.symm hγ]
    · by_cases hi3 : i.val < 3 * (k / 3)
      · simp only [hi1, hi2, hi3, ↓reduceIte]
        by_cases hγ : γ = 2
        · subst hγ; simp
        · simp [hγ, Ne.symm hγ]
      · simp only [hi1, hi2, hi3, ↓reduceIte]
        have hfeq : Finset.univ.filter
            (fun j : Fin n ↦ (⟨j.val % 3, Nat.mod_lt j.val (by decide)⟩ : Fin 3) = γ) =
            Finset.univ.filter (fun j : Fin n ↦ j.val % 3 = γ.val) := by
          ext j; simp [Fin.ext_iff]
        rw [hfeq, card_fin_mod_three]

/-- Extremal 3-coloring predicate for balanced complete `k`-partite hypergraphs with class size `n`
when `k % 3 = 0` or `k % 3 = 1`:
- if `k % 3 = 0`, every class is monochromatic and each color appears on `k / 3 * n` vertices;
- otherwise (`k % 3 = 1`), there is a unique class `i₀` whose color counts are balanced on `Fin 3`,
  every other class is monochromatic, and each of the three colors occurs on exactly `k / 3`
  monochromatic classes outside `i₀`. -/
def IsThm3Extremal {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k) (n : ℕ)
    (c : V → Fin 3) : Prop :=
  if k % 3 = 0 then
    (∀ γ : Fin 3, colorCount c γ = k / 3 * n) ∧ (∀ i : Fin k, IsMonochromaticClass cls c i)
  else
    ∃ i₀ : Fin k,
      Optimization.IsBalancedOn Finset.univ (fun γ : Fin 3 ↦ colorClassCount cls c γ i₀) ∧
      (∀ i : Fin k, i ≠ i₀ → IsMonochromaticClass cls c i) ∧
      (∀ γ : Fin 3, #(Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧
        colorClassCount cls c γ i = n)) = k / 3)

/-- Definitional unfolding of `IsThm3Extremal`. -/
theorem isThm3Extremal_def {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k) (n : ℕ)
    (c : V → Fin 3) :
    IsThm3Extremal cls n c =
      if k % 3 = 0 then
        (∀ γ : Fin 3, colorCount c γ = k / 3 * n) ∧ (∀ i : Fin k, IsMonochromaticClass cls c i)
      else
        ∃ i₀ : Fin k,
          Optimization.IsBalancedOn Finset.univ (fun γ : Fin 3 ↦ colorClassCount cls c γ i₀) ∧
          (∀ i : Fin k, i ≠ i₀ → IsMonochromaticClass cls c i) ∧
          (∀ γ : Fin 3, #(Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧
            colorClassCount cls c γ i = n)) = k / 3) :=
  rfl

private lemma fin3_exists_third {α β : Fin 3} (hαβ : α ≠ β) :
    ∃ δ : Fin 3, δ ≠ α ∧ δ ≠ β ∧ ∀ γ : Fin 3, γ = α ∨ γ = β ∨ γ = δ :=
  (show ∀ a b : Fin 3, a ≠ b →
      ∃ d : Fin 3, d ≠ a ∧ d ≠ b ∧ ∀ g : Fin 3, g = a ∨ g = b ∨ g = d by decide) α β hαβ

private lemma fin3_sum_perm {M : Type*} [AddCommMonoid M] {α β δ : Fin 3}
    (hαβ : α ≠ β) (hαδ : α ≠ δ) (hβδ : β ≠ δ) (f : Fin 3 → M) :
    ∑ γ : Fin 3, f γ = f α + f β + f δ := by
  have hset : (Finset.univ : Finset (Fin 3)) = {α, β, δ} := by
    have h := (show ∀ g a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d →
        g = a ∨ g = b ∨ g = d by decide)
    ext γ; simp [h γ α β δ hαβ hαδ hβδ]
  rw [hset, Finset.sum_insert (by simp [hαβ, hαδ]), Finset.sum_insert (by simp [hβδ]),
    Finset.sum_singleton, add_assoc]

private lemma sum_two_colors_le_classSize {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k)
    (c : V → Fin 3) {α β : Fin 3} (hαβ : α ≠ β) (i : Fin k) :
    colorClassCount cls c α i + colorClassCount cls c β i ≤ classSize cls i := by
  rw [← sum_colorClassCount_over_colors cls c i,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩)]
  omega

private lemma exists_perm_of_isThm3Extremal_mod_zero {V : Type*} {k n : ℕ} [Fintype V]
    (hn : 1 ≤ n) (hk : k % 3 = 0) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c₁ c₂ : V → Fin 3} (h₁ : IsThm3Extremal cls n c₁) (h₂ : IsThm3Extremal cls n c₂) :
    ColoringEquiv cls c₁ c₂ := by
  classical
  rw [isThm3Extremal_def] at h₁ h₂
  simp only [hk, ↓reduceIte] at h₁ h₂
  obtain ⟨hcnt₁, hmono₁⟩ := h₁
  obtain ⟨hcnt₂, hmono₂⟩ := h₂
  have huniq : ∀ (c : V → Fin 3), (∀ i : Fin k, IsMonochromaticClass cls c i) →
      ∀ i : Fin k, ∃! γ : Fin 3, colorClassCount cls c γ i = n := fun c hm i ↦ by
    obtain ⟨γ₀, hγ₀⟩ := (isMonochromaticClass_iff_exists_eq_classSize cls c i).mp (hm i)
    rw [hbal i] at hγ₀
    exact ⟨γ₀, hγ₀, fun γ hγ ↦
      (isMonochromaticClass_iff_atMostOnePos cls c i).mp (hm i) γ γ₀ (by omega) (by omega)⟩
  let f₁ : Fin k → Fin 3 := fun i ↦ Classical.choose (huniq c₁ hmono₁ i)
  let f₂ : Fin k → Fin 3 := fun i ↦ Classical.choose (huniq c₂ hmono₂ i)
  have hf₁ : ∀ i, colorClassCount cls c₁ (f₁ i) i = n := fun i ↦
    (Classical.choose_spec (huniq c₁ hmono₁ i)).1
  have hf₂ : ∀ i, colorClassCount cls c₂ (f₂ i) i = n := fun i ↦
    (Classical.choose_spec (huniq c₂ hmono₂ i)).1
  have hz₁ : ∀ γ i, γ ≠ f₁ i → colorClassCount cls c₁ γ i = 0 := fun γ i hne ↦ by
    have hle := sum_two_colors_le_classSize cls c₁ hne i; rw [hbal i, hf₁ i] at hle; omega
  have hz₂ : ∀ γ i, γ ≠ f₂ i → colorClassCount cls c₂ γ i = 0 := fun γ i hne ↦ by
    have hle := sum_two_colors_le_classSize cls c₂ hne i; rw [hbal i, hf₂ i] at hle; omega
  have hfib : ∀ (c : V → Fin 3) (f : Fin k → Fin 3),
      (∀ γ, colorCount c γ = k / 3 * n) → (∀ i, colorClassCount cls c (f i) i = n) →
      (∀ γ i, γ ≠ f i → colorClassCount cls c γ i = 0) →
      ∀ γ : Fin 3, #(Finset.univ.filter (fun i : Fin k ↦ f i = γ)) = k / 3 := by
    intro c f hcnt hf hz γ
    have hsum := sum_colorClassCount_over_classes cls c γ
    rw [hcnt γ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ f i = γ)]
      at hsum
    have hp1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i = γ), colorClassCount cls c γ i =
        #(Finset.univ.filter (fun i : Fin k ↦ f i = γ)) * n := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2, hf i],
        Finset.sum_const, Nat.nsmul_eq_mul]
    have hp2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬f i = γ), colorClassCount cls c γ i =
        0 := Finset.sum_eq_zero fun i hi ↦ hz γ i (Ne.symm (Finset.mem_filter.mp hi).2)
    rw [hp1, hp2, add_zero] at hsum
    exact Nat.eq_of_mul_eq_mul_right hn hsum
  have hfib_eq : ∀ γ : Fin 3,
      Nonempty ({i : Fin k // f₁ i = γ} ≃ {j : Fin k // f₂ j = γ}) := fun γ ↦
    ⟨Fintype.equivOfCardEq <| by
      rw [Fintype.card_subtype, Fintype.card_subtype,
        hfib c₁ f₁ hcnt₁ hf₁ hz₁ γ, hfib c₂ f₂ hcnt₂ hf₂ hz₂ γ]⟩
  let eFib := fun γ ↦ Classical.choice (hfib_eq γ)
  let g₁ : Fin k ≃ (γ : Fin 3) × {i : Fin k // f₁ i = γ} :=
    { toFun := fun i ↦ ⟨f₁ i, ⟨i, rfl⟩⟩, invFun := fun p ↦ p.2.1,
      left_inv := fun _ ↦ rfl, right_inv := by rintro ⟨γ, ⟨i, rfl⟩⟩; rfl }
  let g₂ : Fin k ≃ (γ : Fin 3) × {j : Fin k // f₂ j = γ} :=
    { toFun := fun j ↦ ⟨f₂ j, ⟨j, rfl⟩⟩, invFun := fun p ↦ p.2.1,
      left_inv := fun _ ↦ rfl, right_inv := by rintro ⟨γ, ⟨j, rfl⟩⟩; rfl }
  let π : Equiv.Perm (Fin k) := (g₁.trans (Equiv.sigmaCongrRight eFib)).trans g₂.symm
  have hπ : ∀ i : Fin k, f₂ (π i) = f₁ i := fun i ↦ (eFib (f₁ i) ⟨i, rfl⟩).2
  refine (coloringEquiv_iff_exists_perm_counts cls c₁ c₂).mpr
    ⟨Equiv.refl (Fin 3), π, fun γ i ↦ ?_⟩
  by_cases hγ : γ = f₁ i
  · subst hγ; rw [Equiv.refl_apply, hf₁ i, ← hπ i, hf₂ (π i)]
  · simp [hz₁ γ i hγ, hz₂ γ (π i) (by rw [hπ i]; exact hγ)]

private lemma exists_perm_of_isThm3Extremal_mod_one {V : Type*} {k n : ℕ} [Fintype V]
    (hn : 1 ≤ n) (hk : k % 3 = 1) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c₁ c₂ : V → Fin 3} (h₁ : IsThm3Extremal cls n c₁) (h₂ : IsThm3Extremal cls n c₂) :
    ColoringEquiv cls c₁ c₂ := by
  classical
  rw [isThm3Extremal_def] at h₁ h₂
  simp only [show ¬(k % 3 = 0) by omega, ↓reduceIte] at h₁ h₂
  obtain ⟨i₁, hbal₁, hmono₁, hk₁⟩ := h₁
  obtain ⟨i₂, hbal₂, hmono₂, hk₂⟩ := h₂
  have hsum₁ : ∑ γ : Fin 3, colorClassCount cls c₁ γ i₁ = n := by
    rw [sum_colorClassCount_over_colors, hbal i₁]
  have hsum₂ : ∑ γ : Fin 3, colorClassCount cls c₂ γ i₂ = n := by
    rw [sum_colorClassCount_over_colors, hbal i₂]
  have hr₁ : ∀ γ : Fin 3,
      colorClassCount cls c₁ γ i₁ = n / 3 ∨ colorClassCount cls c₁ γ i₁ = n / 3 + 1 :=
    fun γ ↦ (Optimization.isBalancedOn_iff_eq_div_or_succ (Finset.card_fin 3) (by decide)
      hsum₁).mp hbal₁ γ (Finset.mem_univ _)
  have hcard₁ :
      #(Finset.univ.filter (fun γ : Fin 3 ↦ colorClassCount cls c₁ γ i₁ = n / 3 + 1)) = n % 3 :=
    hbal₁.card_filter_eq_div_add_one (Finset.card_fin 3) (by decide) hsum₁
  have hr₂ : ∀ γ : Fin 3,
      colorClassCount cls c₂ γ i₂ = n / 3 ∨ colorClassCount cls c₂ γ i₂ = n / 3 + 1 :=
    fun γ ↦ (Optimization.isBalancedOn_iff_eq_div_or_succ (Finset.card_fin 3) (by decide)
      hsum₂).mp hbal₂ γ (Finset.mem_univ _)
  have hcard₂ :
      #(Finset.univ.filter (fun γ : Fin 3 ↦ colorClassCount cls c₂ γ i₂ = n / 3 + 1)) = n % 3 :=
    hbal₂.card_filter_eq_div_add_one (Finset.card_fin 3) (by decide) hsum₂
  set A₁ := Finset.univ.filter (fun γ : Fin 3 ↦ colorClassCount cls c₁ γ i₁ = n / 3 + 1)
  set A₂ := Finset.univ.filter (fun γ : Fin 3 ↦ colorClassCount cls c₂ γ i₂ = n / 3 + 1)
  have heqA : Nonempty ({γ : Fin 3 // γ ∈ A₁} ≃ {γ : Fin 3 // γ ∈ A₂}) :=
    ⟨Fintype.equivOfCardEq <| by rw [Fintype.card_coe, Fintype.card_coe, hcard₁, hcard₂]⟩
  have heqAc : Nonempty ({γ : Fin 3 // γ ∉ A₁} ≃ {γ : Fin 3 // γ ∉ A₂}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have c1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (p := fun γ ↦ γ ∈ A₁)
    have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (p := fun γ ↦ γ ∈ A₂)
    have f1 : Finset.univ.filter (fun γ : Fin 3 ↦ γ ∈ A₁) = A₁ := by ext x; simp
    have f2 : Finset.univ.filter (fun γ : Fin 3 ↦ γ ∈ A₂) = A₂ := by ext x; simp
    rw [f1] at c1; rw [f2] at c2; omega
  let σ : Equiv.Perm (Fin 3) :=
    (Equiv.sumCompl (fun γ : Fin 3 ↦ γ ∈ A₁)).symm.trans
      ((Equiv.sumCongr (Classical.choice heqA) (Classical.choice heqAc)).trans
        (Equiv.sumCompl (fun γ : Fin 3 ↦ γ ∈ A₂)))
  have hσ_i : ∀ γ : Fin 3, colorClassCount cls c₂ (σ γ) i₂ = colorClassCount cls c₁ γ i₁ := by
    intro γ
    by_cases hγ : γ ∈ A₁
    · have hσm : σ γ ∈ A₂ := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hγ, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (Classical.choice heqA ⟨γ, hγ⟩).2
      rw [(Finset.mem_filter.mp hγ).2, (Finset.mem_filter.mp hσm).2]
    · have hσm : σ γ ∉ A₂ := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hγ, Equiv.sumCongr_apply,
          Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (Classical.choice heqAc ⟨γ, hγ⟩).2
      have h1 : colorClassCount cls c₁ γ i₁ = n / 3 :=
        (hr₁ γ).resolve_right (by simpa [A₁] using hγ)
      have h2 : colorClassCount cls c₂ (σ γ) i₂ = n / 3 :=
        (hr₂ (σ γ)).resolve_right (by simpa [A₂] using hσm)
      rw [h1, h2]
  have huniq : ∀ (c : V → Fin 3) (i₀ : Fin k),
      (∀ i : Fin k, i ≠ i₀ → IsMonochromaticClass cls c i) →
      ∀ i : Fin k, i ≠ i₀ → ∃! γ : Fin 3, colorClassCount cls c γ i = n := by
    intro c i₀ hm i hi
    obtain ⟨γ₀, hγ₀⟩ := (isMonochromaticClass_iff_exists_eq_classSize cls c i).mp (hm i hi)
    rw [hbal i] at hγ₀
    exact ⟨γ₀, hγ₀, fun γ hγ ↦
      (isMonochromaticClass_iff_atMostOnePos cls c i).mp (hm i hi) γ γ₀ (by omega) (by omega)⟩
  let f₁ : {i : Fin k // i ≠ i₁} → Fin 3 := fun x ↦ Classical.choose (huniq c₁ i₁ hmono₁ x.1 x.2)
  let f₂ : {i : Fin k // i ≠ i₂} → Fin 3 := fun x ↦ Classical.choose (huniq c₂ i₂ hmono₂ x.1 x.2)
  have hf₁ : ∀ x, colorClassCount cls c₁ (f₁ x) x.1 = n := fun x ↦
    (Classical.choose_spec (huniq c₁ i₁ hmono₁ x.1 x.2)).1
  have hf₂ : ∀ x, colorClassCount cls c₂ (f₂ x) x.1 = n := fun x ↦
    (Classical.choose_spec (huniq c₂ i₂ hmono₂ x.1 x.2)).1
  have hfib_card : ∀ (c : V → Fin 3) (i₀ : Fin k) (hm : ∀ i, i ≠ i₀ → IsMonochromaticClass cls c i)
      (γ : Fin 3),
      Fintype.card {x : {i : Fin k // i ≠ i₀} // Classical.choose (huniq c i₀ hm x.1 x.2) = γ} =
        #(Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧ colorClassCount cls c γ i = n)) := by
    intro c i₀ hm γ
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨x.2, hx ▸ (Classical.choose_spec (huniq c i₀ hm x.1 x.2)).1⟩)
      (fun x _ y _ h ↦ Subtype.ext h)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((Classical.choose_spec (huniq c i₀ hm i hi.1)).2 γ hi.2).symm)
  have hfib_eq : ∀ γ : Fin 3,
      Nonempty ({x : {i : Fin k // i ≠ i₁} // f₁ x = γ} ≃
        {y : {i : Fin k // i ≠ i₂} // f₂ y = σ γ}) := fun γ ↦
    ⟨Fintype.equivOfCardEq <| by rw [hfib_card c₁ i₁ hmono₁ γ, hfib_card c₂ i₂ hmono₂ (σ γ),
      hk₁ γ, hk₂ (σ γ)]⟩
  let eFib := fun γ ↦ Classical.choice (hfib_eq γ)
  let g₁ : {i : Fin k // i ≠ i₁} ≃ (γ : Fin 3) × {x : {i : Fin k // i ≠ i₁} // f₁ x = γ} :=
    { toFun := fun x ↦ ⟨f₁ x, ⟨x, rfl⟩⟩, invFun := fun p ↦ p.2.1,
      left_inv := fun _ ↦ rfl, right_inv := by rintro ⟨γ, ⟨x, rfl⟩⟩; rfl }
  let g₂ : {i : Fin k // i ≠ i₂} ≃ (γ : Fin 3) × {y : {i : Fin k // i ≠ i₂} // f₂ y = σ γ} :=
    { toFun := fun y ↦ ⟨σ.symm (f₂ y), ⟨y, (Equiv.apply_symm_apply σ (f₂ y)).symm⟩⟩,
      invFun := fun p ↦ p.2.1, left_inv := fun _ ↦ rfl,
      right_inv := by
        rintro ⟨γ, ⟨y, hy⟩⟩
        have h1 : σ.symm (f₂ y) = γ := by rw [hy, Equiv.symm_apply_apply]
        refine Sigma.ext h1 ?_; cases h1; rfl }
  let eRest : {i : Fin k // i ≠ i₁} ≃ {i : Fin k // i ≠ i₂} :=
    (g₁.trans (Equiv.sigmaCongrRight eFib)).trans g₂.symm
  have heRest_col : ∀ x : {i : Fin k // i ≠ i₁}, f₂ (eRest x) = σ (f₁ x) := fun x ↦
    (eFib (f₁ x) ⟨x, rfl⟩).2
  let π : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ if hi : i = i₁ then i₂ else (eRest ⟨i, hi⟩).1
      invFun := fun j ↦ if hj : j = i₂ then i₁ else (eRest.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i = i₁
        · subst hi; simp
        · have hj : (eRest ⟨i, hi⟩).1 ≠ i₂ := (eRest ⟨i, hi⟩).2
          simp [hi, hj]
      right_inv := fun j ↦ by
        by_cases hj : j = i₂
        · subst hj; simp
        · have hi : (eRest.symm ⟨j, hj⟩).1 ≠ i₁ := (eRest.symm ⟨j, hj⟩).2
          simp [hj, hi] }
  refine (coloringEquiv_iff_exists_perm_counts cls c₁ c₂).mpr ⟨σ, π, fun γ i ↦ ?_⟩
  by_cases hi : i = i₁
  · subst hi
    have hπi : π i = i₂ := by simp [π]
    rw [hπi, hσ_i γ]
  · have hπi : π i = (eRest ⟨i, hi⟩).1 := by simp [π, hi]
    rw [hπi]
    by_cases hγ : γ = f₁ ⟨i, hi⟩
    · subst hγ
      rw [hf₁ ⟨i, hi⟩, ← heRest_col ⟨i, hi⟩, hf₂ (eRest ⟨i, hi⟩)]
    · have h0₁ : colorClassCount cls c₁ γ i = 0 := by
        have hle := sum_two_colors_le_classSize cls c₁ hγ i
        rw [hbal i, hf₁ ⟨i, hi⟩] at hle; omega
      have hγ' : σ γ ≠ f₂ (eRest ⟨i, hi⟩) := by
        rw [heRest_col]; exact fun h ↦ hγ (σ.injective h)
      have h0₂ : colorClassCount cls c₂ (σ γ) (eRest ⟨i, hi⟩).1 = 0 := by
        have hle := sum_two_colors_le_classSize cls c₂ hγ' (eRest ⟨i, hi⟩).1
        rw [hbal _, hf₂ (eRest ⟨i, hi⟩)] at hle; omega
      rw [h0₁, h0₂]

private lemma isThm3Extremal_of_coloringEquiv {V : Type*} {k n : ℕ} [Fintype V]
    (cls : V → Fin k) {c₁ c₂ : V → Fin 3} (heq : ColoringEquiv cls c₁ c₂)
    (h₂ : IsThm3Extremal cls n c₂) : IsThm3Extremal cls n c₁ := by
  obtain ⟨σ, π, hcnt⟩ := (coloringEquiv_iff_exists_perm_counts cls c₁ c₂).mp heq
  have hmono_tr : ∀ i : Fin k, IsMonochromaticClass cls c₂ (π i) →
      IsMonochromaticClass cls c₁ i := fun i hm ↦ by
    rw [isMonochromaticClass_iff_atMostOnePos] at hm ⊢
    intro γ₁ γ₂ h₁ h₂
    exact σ.injective (hm (σ γ₁) (σ γ₂) (by rwa [hcnt]) (by rwa [hcnt]))
  rw [isThm3Extremal_def] at h₂ ⊢
  split_ifs at h₂ ⊢ with h0
  · refine ⟨fun γ ↦ ?_, fun i ↦ hmono_tr i (h₂.2 (π i))⟩
    rw [← sum_colorClassCount_over_classes cls c₁ γ, ← h₂.1 (σ γ),
      ← sum_colorClassCount_over_classes cls c₂ (σ γ),
      ← Equiv.sum_comp π (fun j ↦ colorClassCount cls c₂ (σ γ) j)]
    exact Finset.sum_congr rfl fun i _ ↦ (hcnt γ i).symm
  · obtain ⟨i₂, hbal₂, hmono₂, hk₂⟩ := h₂
    refine ⟨π.symm i₂, fun α _ β _ ↦ ?_, fun i hi ↦ ?_, fun γ ↦ ?_⟩
    · have ha := hcnt α (π.symm i₂); have hb := hcnt β (π.symm i₂)
      rw [Equiv.apply_symm_apply] at ha hb
      dsimp only; rw [← ha, ← hb]
      exact hbal₂ (σ α) (Finset.mem_univ _) (σ β) (Finset.mem_univ _)
    · exact hmono_tr i (hmono₂ (π i) fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply]))
    · rw [← hk₂ (σ γ)]
      exact Finset.card_bij (fun i _ ↦ π i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨fun h ↦ hi.1 (by rw [← h, Equiv.symm_apply_apply]),
            (hcnt γ i).trans hi.2⟩)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨π.symm j, ?_, Equiv.apply_symm_apply π j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          refine ⟨fun h ↦ hj.1 (π.symm.injective h), ?_⟩
          have hc := hcnt γ (π.symm j); rw [Equiv.apply_symm_apply] at hc
          exact hc.symm.trans hj.2)

private lemma thm3CanonicalColoring_isExtremal {k n : ℕ} (hn : 1 ≤ n)
    (hk : k % 3 = 0 ∨ k % 3 = 1) :
    IsThm3Extremal (Prod.fst : Fin k × Fin n → Fin k) n (thm3CanonicalColoring k n) := by
  rw [isThm3Extremal_def]
  have hcard_seg : ∀ a : ℕ, a * (k / 3) + k / 3 ≤ k →
      #(Finset.univ.filter (fun i : Fin k ↦ a * (k / 3) ≤ i.val ∧
        i.val < a * (k / 3) + k / 3)) = k / 3 := fun a ha ↦
    (Finset.card_bij (t := (Finset.univ : Finset (Fin (k / 3))))
      (fun i hi ↦ ⟨i.val - a * (k / 3), by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.val - a * (k / 3) = i₂.val - a * (k / 3) := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨a * (k / 3) + j.val, by have := j.isLt; omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega,
        by ext; dsimp; omega⟩)).trans (Finset.card_fin (k / 3))
  split_ifs with h0
  · have h3 : 3 * (k / 3) = k := by omega
    refine ⟨fun γ ↦ ?_, fun i ↦ ?_⟩
    · rw [← sum_colorClassCount_over_classes (Prod.fst : Fin k × Fin n → Fin k)]
      simp only [colorClassCount_thm3CanonicalColoring]
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) γ with rfl | rfl | rfl
      · have hsum : ∑ i : Fin k,
            (if i.val < k / 3 then n else if i.val < 2 * (k / 3) then 0
              else if i.val < 3 * (k / 3) then 0
              else n / 3 + if (0 : Fin 3).val < n % 3 then 1 else 0) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 * (k / 3) ≤ i.val ∧
              i.val < 0 * (k / 3) + k / 3), n := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin k ↦ 0 * (k / 3) ≤ i.val ∧ i.val < 0 * (k / 3) + k / 3)]
          have hp1 := Finset.sum_congr
            (s₁ := Finset.univ.filter (fun i : Fin k ↦ 0 * (k / 3) ≤ i.val ∧
              i.val < 0 * (k / 3) + k / 3)) rfl fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2
              change (if i.val < k / 3 then n else if i.val < 2 * (k / 3) then 0
                else if i.val < 3 * (k / 3) then 0
                else n / 3 + if (0 : Fin 3).val < n % 3 then 1 else 0) = n
              split_ifs <;> omega
          have hp2 := Finset.sum_eq_zero
            (s := Finset.univ.filter (fun i : Fin k ↦ ¬(0 * (k / 3) ≤ i.val ∧
              i.val < 0 * (k / 3) + k / 3))) fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2; have := i.isLt
              change (if i.val < k / 3 then n else if i.val < 2 * (k / 3) then 0
                else if i.val < 3 * (k / 3) then 0
                else n / 3 + if (0 : Fin 3).val < n % 3 then 1 else 0) = 0
              split_ifs <;> omega
          rw [hp1, hp2, add_zero]
        rw [Finset.sum_const, Nat.nsmul_eq_mul, hcard_seg 0 (by omega)] at hsum
        exact hsum
      · have hsum : ∑ i : Fin k,
            (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then n
              else if i.val < 3 * (k / 3) then 0
              else n / 3 + if (1 : Fin 3).val < n % 3 then 1 else 0) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ 1 * (k / 3) ≤ i.val ∧
              i.val < 1 * (k / 3) + k / 3), n := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin k ↦ 1 * (k / 3) ≤ i.val ∧ i.val < 1 * (k / 3) + k / 3)]
          have hp1 := Finset.sum_congr
            (s₁ := Finset.univ.filter (fun i : Fin k ↦ 1 * (k / 3) ≤ i.val ∧
              i.val < 1 * (k / 3) + k / 3)) rfl fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2
              change (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then n
                else if i.val < 3 * (k / 3) then 0
                else n / 3 + if (1 : Fin 3).val < n % 3 then 1 else 0) = n
              split_ifs <;> omega
          have hp2 := Finset.sum_eq_zero
            (s := Finset.univ.filter (fun i : Fin k ↦ ¬(1 * (k / 3) ≤ i.val ∧
              i.val < 1 * (k / 3) + k / 3))) fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2; have := i.isLt
              change (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then n
                else if i.val < 3 * (k / 3) then 0
                else n / 3 + if (1 : Fin 3).val < n % 3 then 1 else 0) = 0
              split_ifs <;> omega
          rw [hp1, hp2, add_zero]
        rw [Finset.sum_const, Nat.nsmul_eq_mul, hcard_seg 1 (by omega)] at hsum
        exact hsum
      · have hsum : ∑ i : Fin k,
            (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then 0
              else if i.val < 3 * (k / 3) then n
              else n / 3 + if (2 : Fin 3).val < n % 3 then 1 else 0) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin k ↦ 2 * (k / 3) ≤ i.val ∧
              i.val < 2 * (k / 3) + k / 3), n := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin k ↦ 2 * (k / 3) ≤ i.val ∧ i.val < 2 * (k / 3) + k / 3)]
          have hp1 := Finset.sum_congr
            (s₁ := Finset.univ.filter (fun i : Fin k ↦ 2 * (k / 3) ≤ i.val ∧
              i.val < 2 * (k / 3) + k / 3)) rfl fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2
              change (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then 0
                else if i.val < 3 * (k / 3) then n
                else n / 3 + if (2 : Fin 3).val < n % 3 then 1 else 0) = n
              split_ifs <;> omega
          have hp2 := Finset.sum_eq_zero
            (s := Finset.univ.filter (fun i : Fin k ↦ ¬(2 * (k / 3) ≤ i.val ∧
              i.val < 2 * (k / 3) + k / 3))) fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2; have := i.isLt
              change (if i.val < k / 3 then 0 else if i.val < 2 * (k / 3) then 0
                else if i.val < 3 * (k / 3) then n
                else n / 3 + if (2 : Fin 3).val < n % 3 then 1 else 0) = 0
              split_ifs <;> omega
          rw [hp1, hp2, add_zero]
        rw [Finset.sum_const, Nat.nsmul_eq_mul, hcard_seg 2 (by omega)] at hsum
        exact hsum
    · rw [isMonochromaticClass_iff]
      intro u v hu hv
      have hlt : i.val < 3 * (k / 3) := by have := i.isLt; omega
      simp only [thm3CanonicalColoring_def, hu, hv]
      split_ifs <;> omega
  · have hk1 : k % 3 = 1 := hk.resolve_left h0
    let i₀ : Fin k := ⟨k - 1, by omega⟩
    refine ⟨i₀, ?_, ?_, ?_⟩
    · intro α _ β _
      simp only [colorClassCount_thm3CanonicalColoring, i₀]
      split_ifs <;> omega
    · intro i hi
      rw [isMonochromaticClass_iff]
      intro u v hu hv
      have hlt : i.val < 3 * (k / 3) := by
        have := i.isLt; have hne : i.val ≠ k - 1 := fun h ↦ hi (Fin.ext h); omega
      simp only [thm3CanonicalColoring_def, hu, hv]
      split_ifs <;> omega
    · intro γ
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) γ with rfl | rfl | rfl
      · have hfeq : Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧
            colorClassCount Prod.fst (thm3CanonicalColoring k n) 0 i = n) =
            Finset.univ.filter (fun i : Fin k ↦ 0 * (k / 3) ≤ i.val ∧
              i.val < 0 * (k / 3) + k / 3) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            colorClassCount_thm3CanonicalColoring, i₀, ne_eq, Fin.ext_iff]
          have := i.isLt; split_ifs <;> omega
        rw [hfeq, hcard_seg 0 (by omega)]
      · have hfeq : Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧
            colorClassCount Prod.fst (thm3CanonicalColoring k n) 1 i = n) =
            Finset.univ.filter (fun i : Fin k ↦ 1 * (k / 3) ≤ i.val ∧
              i.val < 1 * (k / 3) + k / 3) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            colorClassCount_thm3CanonicalColoring, i₀, ne_eq, Fin.ext_iff]
          have := i.isLt; split_ifs <;> omega
        rw [hfeq, hcard_seg 1 (by omega)]
      · have hfeq : Finset.univ.filter (fun i : Fin k ↦ i ≠ i₀ ∧
            colorClassCount Prod.fst (thm3CanonicalColoring k n) 2 i = n) =
            Finset.univ.filter (fun i : Fin k ↦ 2 * (k / 3) ≤ i.val ∧
              i.val < 2 * (k / 3) + k / 3) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            colorClassCount_thm3CanonicalColoring, i₀, ne_eq, Fin.ext_iff]
          have := i.isLt; split_ifs <;> omega
        rw [hfeq, hcard_seg 2 (by omega)]

/-- For `1 ≤ n` and `k % 3 = 0 ∨ k % 3 = 1`, a 3-coloring of `Fin k × Fin n` satisfies
`IsThm3Extremal` if and only if it is equivalent up to color and class permutations to
`thm3CanonicalColoring k n`. -/
theorem isThm3Extremal_iff_coloringEquiv {k n : ℕ} (hn : 1 ≤ n) (hk : k % 3 = 0 ∨ k % 3 = 1)
    (c : Fin k × Fin n → Fin 3) :
    IsThm3Extremal (Prod.fst : Fin k × Fin n → Fin k) n c ↔
      ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c (thm3CanonicalColoring k n) := by
  have hcan := thm3CanonicalColoring_isExtremal hn hk
  refine ⟨fun hc ↦ ?_, fun heq ↦ isThm3Extremal_of_coloringEquiv Prod.fst heq hcan⟩
  rcases hk with h0 | h1
  · exact exists_perm_of_isThm3Extremal_mod_zero hn h0 Prod.fst (classSize_prod_fst k n) hc hcan
  · exact exists_perm_of_isThm3Extremal_mod_one hn h1 Prod.fst (classSize_prod_fst k n) hc hcan

end CanonicalAndEquiv

/-! ## Elimination of Non-Extremal Canonical Forms when `k % 3 = 1` -/

section CaseOneElimination

private lemma exists_recolor_vertex_lt {V : Type*} [Fintype V] {k r : ℕ}
    (cls : V → Fin k) (c : V → Fin 3) {i : Fin k} {α γ : Fin 3} (hαγ : α ≠ γ)
    (hpos : 1 ≤ colorClassCount cls c α i)
    (hlt : (colorCount c γ).choose r + (colorClassCount cls c α i - 1).choose r <
      (colorCount c α - 1).choose r + (colorClassCount cls c γ i).choose r) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  classical
  have hcard : 0 < #(Finset.univ.filter (fun v : V ↦ cls v = i ∧ c v = α)) := by
    rw [← colorClassCount_def]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  let c' := Function.update c v γ
  have hd := recolor_monochromaticEdgeCount_sub (r := r) cls c v γ (by rw [hv.2]; exact hαγ)
  rw [hv.1, hv.2] at hd
  have hltZ : (((colorCount c γ).choose r + (colorClassCount cls c α i - 1).choose r : ℕ) : ℤ) <
      (((colorCount c α - 1).choose r + (colorClassCount cls c γ i).choose r : ℕ) : ℤ) :=
    Nat.cast_lt.mpr hlt
  push_cast at hltZ
  change (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' : ℤ) - _ = _ at hd
  exact ⟨c', by omega⟩

private lemma exists_recolor_monoClass_lt {V : Type*} [Fintype V] {k n r : ℕ}
    (hr : 1 ≤ r) (cls : V → Fin k) (c : V → Fin 3) {i_m : Fin k} {μ ν : Fin 3}
    (hμν : μ ≠ ν) (hsize : classSize cls i_m = n) (hmono : colorClassCount cls c μ i_m = n)
    (h1 : colorCount c ν < colorCount c ν + n)
    (h2 : colorCount c ν < colorCount c μ - n)
    (h3 : colorCount c ν + n < colorCount c μ)
    (hbig : r + 1 ≤ colorCount c μ) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  obtain ⟨_, hd⟩ := recolor_monoClass_monochromaticEdgeCount_sub (r := r) cls c hμν hsize hmono
  have hlt := choose_add_choose_lt_of_bounds (r := r + 1) (by omega)
    (a := colorCount c μ - n) (b := colorCount c ν + n)
    (c := colorCount c ν) (d := colorCount c μ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbig
  have hltZ :
      (((colorCount c μ - n).choose (r + 1) + (colorCount c ν + n).choose (r + 1) : ℕ) : ℤ) <
      (((colorCount c ν).choose (r + 1) + (colorCount c μ).choose (r + 1) : ℕ) : ℤ) :=
    Nat.cast_lt.mpr hlt
  push_cast at hltZ
  exact ⟨fun v ↦ if cls v = i_m then ν else c v, by omega⟩

private lemma exists_unique_missing_color {V : Type*} [Fintype V] {k : ℕ}
    (cls : V → Fin k) (c : V → Fin 3) (hno : NoTwoCommonColors cls c)
    {i j : Fin k} (hij : i ≠ j) (hi : IsPolychromaticClass cls c i)
    (hj : IsPolychromaticClass cls c j) :
    ∃! δ : Fin 3, colorClassCount cls c δ i = 0 := by
  obtain ⟨αj, βj, hαβj, h1j, h2j⟩ := (isPolychromaticClass_iff_exists_two_colors_pos cls c j).mp hj
  obtain ⟨αi, βi, hαβi, h1i, h2i⟩ := (isPolychromaticClass_iff_exists_two_colors_pos cls c i).mp hi
  obtain ⟨δi, hδαi, hδβi, h3i⟩ := fin3_exists_third hαβi
  have hnot_all3 : ¬(∀ γ : Fin 3, 1 ≤ colorClassCount cls c γ i) := fun hall ↦
    hno i j hij αj βj hαβj ⟨hall αj, hall βj, h1j, h2j⟩
  have hδi_zero : colorClassCount cls c δi i = 0 := by
    by_contra hpos
    exact hnot_all3 fun γ ↦ by
      rcases h3i γ with rfl | rfl | rfl <;> omega
  refine ⟨δi, hδi_zero, fun γ hγ ↦ ?_⟩
  rcases h3i γ with rfl | rfl | rfl
  · omega
  · omega
  · rfl

private lemma mono_classes_partition_outside {V : Type*} [Fintype V] {k n : ℕ}
    (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n) (c : V → Fin 3)
    (P : Finset (Fin k)) (hmono : ∀ j : Fin k, j ∉ P → IsMonochromaticClass cls c j) :
    let kc : Fin 3 → ℕ := fun ξ ↦
      #(Finset.univ.filter (fun j : Fin k ↦ j ∉ P ∧ colorClassCount cls c ξ j = n))
    (∑ ξ : Fin 3, kc ξ = k - #P) ∧
    (∀ ξ : Fin 3, colorCount c ξ = kc ξ * n + ∑ j ∈ P, colorClassCount cls c ξ j) := by
  intro kc
  classical
  have huniq : ∀ j : Fin k, j ∉ P → ∃! ξ : Fin 3, colorClassCount cls c ξ j = n := fun j hj ↦ by
    obtain ⟨ξ₀, hξ₀⟩ := (isMonochromaticClass_iff_exists_eq_classSize cls c j).mp (hmono j hj)
    rw [hbal j] at hξ₀
    exact ⟨ξ₀, hξ₀, fun ξ hξ ↦
      (isMonochromaticClass_iff_atMostOnePos cls c j).mp (hmono j hj) ξ ξ₀ (by omega) (by omega)⟩
  let col : {j : Fin k // j ∉ P} → Fin 3 := fun x ↦ Classical.choose (huniq x.1 x.2)
  have hcol_eq : ∀ (ξ : Fin 3),
      kc ξ = #(Finset.univ.filter (fun x : {j : Fin k // j ∉ P} ↦ col x = ξ)) := fun ξ ↦
    Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2.1⟩)
      (fun j hj ↦ by
        have h := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((Classical.choose_spec (huniq j h.1)).2 ξ h.2).symm)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, by
        have h := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.2, h ▸ (Classical.choose_spec (huniq x.1 x.2)).1⟩, rfl⟩)
  have hsum_kc : ∑ ξ : Fin 3, kc ξ = k - #P := by
    simp only [hcol_eq]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset {j : Fin k // j ∉ P})) (t := (Finset.univ : Finset (Fin 3)))
      (f := col) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart, Finset.card_univ, Fintype.card_subtype]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j ↦ j ∈ P)
    have hf : Finset.univ.filter (fun j : Fin k ↦ j ∈ P) = P := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  refine ⟨hsum_kc, fun ξ ↦ ?_⟩
  rw [← sum_colorClassCount_over_classes cls c ξ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j ∈ P)]
  have hfP : Finset.univ.filter (fun j : Fin k ↦ j ∈ P) = P := by ext j; simp
  rw [hfP]
  have hout : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ∉ P), colorClassCount cls c ξ j =
      kc ξ * n := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin k ↦ j ∉ P)) (fun j ↦ colorClassCount cls c ξ j = n)]
    have hf1 : (Finset.univ.filter (fun j : Fin k ↦ j ∉ P)).filter
        (fun j ↦ colorClassCount cls c ξ j = n) =
        Finset.univ.filter (fun j : Fin k ↦ j ∉ P ∧ colorClassCount cls c ξ j = n) := by
      ext j; simp
    rw [hf1]
    have hp1 : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ∉ P ∧ colorClassCount cls c ξ j = n),
        colorClassCount cls c ξ j = kc ξ * n := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.2,
        Finset.sum_const, Nat.nsmul_eq_mul]
    have hp2 : ∑ j ∈ (Finset.univ.filter (fun j : Fin k ↦ j ∉ P)).filter
        (fun j ↦ ¬colorClassCount cls c ξ j = n), colorClassCount cls c ξ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨ξ₀, hξ₀, _⟩ := huniq j hj.1
        have hne : ξ ≠ ξ₀ := fun h ↦ hj.2 (h ▸ hξ₀)
        have hle := sum_two_colors_le_classSize cls c hne j
        rw [hbal j, hξ₀] at hle; omega
    rw [hp1, hp2, add_zero]
  omega

private lemma fin3_exists_max_min (f : Fin 3 → ℕ) :
    ∃ α γ : Fin 3, (∀ ξ : Fin 3, f ξ ≤ f α) ∧ (∀ ξ : Fin 3, f γ ≤ f ξ) := by
  obtain ⟨α, _, hα⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  obtain ⟨γ, _, hγ⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  exact ⟨α, γ, fun ξ ↦ hα ξ (Finset.mem_univ ξ), fun ξ ↦ hγ ξ (Finset.mem_univ ξ)⟩

private lemma exists_lt_of_F4 {V : Type*} [Fintype V] {k n r : ℕ}
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n)
    (c : V → Fin 3) (hno : NoTwoCommonColors cls c)
    (P : Finset (Fin k))
    (hP_def : ∀ j : Fin k, j ∈ P ↔ IsPolychromaticClass cls c j)
    (hcardP : 3 ≤ #P) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  classical
  have hex_other : ∀ i ∈ P, ∃ j ∈ P, i ≠ j := fun i hi ↦ by
    have hgt : 1 < #P := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases hia : i = a
    · exact ⟨b, hb, hia ▸ hab⟩
    · exact ⟨a, ha, hia⟩
  have hmiss : ∀ i ∈ P, ∃! δ : Fin 3, colorClassCount cls c δ i = 0 := fun i hi ↦ by
    obtain ⟨j, hj, hij⟩ := hex_other i hi
    exact exists_unique_missing_color cls c hno hij ((hP_def i).mp hi) ((hP_def j).mp hj)
  let miss : Fin k → Fin 3 := fun i ↦
    if hi : i ∈ P then Classical.choose (hmiss i hi) else 0
  have hmiss_zero : ∀ i (hi : i ∈ P), colorClassCount cls c (miss i) i = 0 := fun i hi ↦ by
    simp only [miss, hi, ↓reduceDIte]; exact (Classical.choose_spec (hmiss i hi)).1
  have hmiss_pos : ∀ i (hi : i ∈ P) (γ : Fin 3), γ ≠ miss i →
      1 ≤ colorClassCount cls c γ i := fun i hi γ hne ↦ by
    by_contra h0
    have hz : colorClassCount cls c γ i = 0 := by omega
    simp only [miss, hi, ↓reduceDIte] at hne
    exact hne ((Classical.choose_spec (hmiss i hi)).2 γ hz)
  have hmiss_inj : Set.InjOn miss (P : Set (Fin k)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    by_contra hne
    obtain ⟨α, β, hαβ, h3⟩ : ∃ α β : Fin 3, α ≠ β ∧ α ≠ miss i₁ ∧ β ≠ miss i₁ := by
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (miss i₁) with h | h | h
      · exact ⟨1, 2, by decide, by omega, by omega⟩
      · exact ⟨0, 2, by decide, by omega, by omega⟩
      · exact ⟨0, 1, by decide, by omega, by omega⟩
    exact hno i₁ i₂ hne α β hαβ
      ⟨hmiss_pos i₁ hi₁ α h3.1, hmiss_pos i₁ hi₁ β h3.2,
       hmiss_pos i₂ hi₂ α (heq ▸ h3.1), hmiss_pos i₂ hi₂ β (heq ▸ h3.2)⟩
  have hcard_im : #(P.image miss) = #P := Finset.card_image_of_injOn hmiss_inj
  have him_le : #(P.image miss) ≤ 3 :=
    le_trans (Finset.card_le_univ _) (by decide)
  have hcardP_eq : #P = 3 := by omega
  have him_univ : P.image miss = Finset.univ :=
    Finset.eq_univ_of_card _ (by change #(P.image miss) = 3; omega)
  let S : Finset (Fin k × Fin 3) :=
    (P ×ˢ Finset.univ).filter (fun p ↦ 1 ≤ colorClassCount cls c p.2 p.1)
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #P)
    obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin 3, α₀ ≠ miss i₀ :=
      ⟨if miss i₀ = 0 then 1 else 0, by
        split_ifs with h
        · rw [h]; decide
        · exact Ne.symm h⟩
    exact ⟨(i₀, α₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hi₀, Finset.mem_univ _⟩, hmiss_pos i₀ hi₀ α₀ hα₀⟩⟩
  obtain ⟨⟨i, α⟩, hiα_mem, hiα_max⟩ :=
    Finset.exists_max_image S (fun p ↦ colorClassCount cls c p.2 p.1) hS_ne
  have hiP : i ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hiα_mem).1).1
  have hα_pos : 1 ≤ colorClassCount cls c α i := (Finset.mem_filter.mp hiα_mem).2
  let β := miss i
  have hαβ : α ≠ β := fun h ↦ by
    have hz := hmiss_zero i hiP; dsimp [β] at h; rw [h] at hα_pos; omega
  obtain ⟨δ, hδα, hδβ, _⟩ := fin3_exists_third hαβ
  have hδ_pos : 1 ≤ colorClassCount cls c δ i := hmiss_pos i hiP δ hδβ
  have hsum_i := sum_colorClassCount_over_colors cls c i
  rw [hbal i, fin3_sum_perm hαβ hδα.symm hδβ.symm, hmiss_zero i hiP] at hsum_i
  have hδ_mem : δ ∈ P.image miss := by rw [him_univ]; exact Finset.mem_univ δ
  obtain ⟨i', hi'P, hmiss_i'⟩ := Finset.mem_image.mp hδ_mem
  have hii' : i' ≠ i := fun h ↦ hδβ (hmiss_i'.symm.trans (congrArg miss h))
  have hβ_i'_pos : 1 ≤ colorClassCount cls c β i' :=
    hmiss_pos i' hi'P β (by rw [hmiss_i']; exact hδβ.symm)
  have hα_i'_pos : 1 ≤ colorClassCount cls c α i' :=
    hmiss_pos i' hi'P α (by rw [hmiss_i']; exact hδα.symm)
  have hsum_i' := sum_colorClassCount_over_colors cls c i'
  rw [hbal i', fin3_sum_perm hαβ.symm hδβ.symm hδα.symm, ← hmiss_i', hmiss_zero i' hi'P]
    at hsum_i'
  have hβ_le_α : colorClassCount cls c β i' ≤ colorClassCount cls c α i :=
    hiα_max (i', β) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hi'P, Finset.mem_univ _⟩, hβ_i'_pos⟩)
  obtain ⟨c', _, _, hlt⟩ := lemma_twelve_threeColor_totalSwap_lt (r := r) (by omega) cls c
    hii' hαβ.symm hβ_i'_pos hβ_le_α (Or.inl (by omega)) (Or.inl (by omega))
  exact ⟨c', hlt⟩

private lemma exists_lt_of_F3 {V : Type*} [Fintype V] {k n r : ℕ}
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hk : 3 ≤ k) (hk1 : k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n) (c : V → Fin 3)
    (hno : NoTwoCommonColors cls c) (P : Finset (Fin k))
    (hP_def : ∀ j : Fin k, j ∈ P ↔ IsPolychromaticClass cls c j)
    (hcardP : #P = 2) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  classical
  obtain ⟨i₁, i₂, hi₁₂, hP_eq⟩ := Finset.card_eq_two.mp hcardP
  have hi₁_poly : IsPolychromaticClass cls c i₁ := (hP_def i₁).mp (by simp [hP_eq])
  have hi₂_poly : IsPolychromaticClass cls c i₂ := (hP_def i₂).mp (by simp [hP_eq])
  obtain ⟨β, hβ_zero, hβ_uniq⟩ :=
    exists_unique_missing_color cls c hno hi₁₂ hi₁_poly hi₂_poly
  obtain ⟨α, hα_zero, hα_uniq⟩ :=
    exists_unique_missing_color cls c hno hi₁₂.symm hi₂_poly hi₁_poly
  have hpos₁ : ∀ ξ : Fin 3, ξ ≠ β → 1 ≤ colorClassCount cls c ξ i₁ := fun ξ hne ↦ by
    by_contra h0; exact hne (hβ_uniq ξ (by omega))
  have hpos₂ : ∀ ξ : Fin 3, ξ ≠ α → 1 ≤ colorClassCount cls c ξ i₂ := fun ξ hne ↦ by
    by_contra h0; exact hne (hα_uniq ξ (by omega))
  have hαβ : α ≠ β := fun h ↦ by
    subst h
    obtain ⟨ξ₁, ξ₂, hξ₁₂, hξ₁, hξ₂⟩ : ∃ ξ₁ ξ₂ : Fin 3, ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ α ∧ ξ₂ ≠ α := by
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) α with rfl | rfl | rfl
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    exact hno i₁ i₂ hi₁₂ ξ₁ ξ₂ hξ₁₂
      ⟨hpos₁ ξ₁ hξ₁, hpos₁ ξ₂ hξ₂, hpos₂ ξ₁ hξ₁, hpos₂ ξ₂ hξ₂⟩
  obtain ⟨γ, hγα, hγβ, h3col⟩ := fin3_exists_third hαβ
  set r₁ := colorClassCount cls c α i₁
  set g₁ := colorClassCount cls c γ i₁
  set b₂ := colorClassCount cls c β i₂
  set g₂ := colorClassCount cls c γ i₂
  have hr₁_pos : 1 ≤ r₁ := hpos₁ α hαβ
  have hg₁_pos : 1 ≤ g₁ := hpos₁ γ hγβ
  have hb₂_pos : 1 ≤ b₂ := hpos₂ β hαβ.symm
  have hg₂_pos : 1 ≤ g₂ := hpos₂ γ hγα
  have hsum₁ := sum_colorClassCount_over_colors cls c i₁
  rw [hbal i₁, fin3_sum_perm hαβ hγα.symm hγβ.symm, hβ_zero] at hsum₁
  change r₁ + 0 + g₁ = n at hsum₁
  have hsum₂ := sum_colorClassCount_over_colors cls c i₂
  rw [hbal i₂, fin3_sum_perm hαβ hγα.symm hγβ.symm, hα_zero] at hsum₂
  change 0 + b₂ + g₂ = n at hsum₂
  by_cases hg₂_ge : r₁ ≤ g₂
  · obtain ⟨c', _, _, hlt⟩ := lemma_twelve_threeColor_totalSwap_lt (r := r) (by omega) cls c
      hi₁₂ hγα.symm hr₁_pos hg₂_ge (Or.inl (by omega)) (Or.inl (by omega))
    exact ⟨c', hlt⟩
  by_cases hg₁_ge : b₂ ≤ g₁
  · obtain ⟨c', _, _, hlt⟩ := lemma_twelve_threeColor_totalSwap_lt (r := r) (by omega) cls c
      hi₁₂.symm hγβ.symm hb₂_pos hg₁_ge (Or.inl (by omega)) (Or.inl (by omega))
    exact ⟨c', hlt⟩
  have hg₂_lt : g₂ < r₁ := by omega
  have hg₁_lt : g₁ < b₂ := by omega
  by_cases htot₁ : r₁ < g₁ + g₂ ∧ r + 1 ≤ g₁ + g₂
  · obtain ⟨c', _, _, hlt⟩ := lemma_twelve_threeColor_totalSwap_lt (r := r) (by omega) cls c
      hi₁₂.symm hγα hg₂_pos (by omega) (Or.inr (by omega)) (Or.inr (by omega))
    exact ⟨c', hlt⟩
  by_cases htot₂ : b₂ < g₁ + g₂ ∧ r + 1 ≤ g₁ + g₂
  · obtain ⟨c', _, _, hlt⟩ := lemma_twelve_threeColor_totalSwap_lt (r := r) (by omega) cls c
      hi₁₂ hγβ hg₁_pos (by omega) (Or.inr (by omega)) (Or.inr (by omega))
    exact ⟨c', hlt⟩
  have hmono_out : ∀ j : Fin k, j ∉ P → IsMonochromaticClass cls c j := fun j hj ↦ by
    by_contra hnm; exact hj ((hP_def j).mpr hnm)
  obtain ⟨hsum_kc, hcol_kc⟩ := mono_classes_partition_outside (by omega) cls hbal c P hmono_out
  set kc : Fin 3 → ℕ := fun ξ ↦
    #(Finset.univ.filter (fun j : Fin k ↦ j ∉ P ∧ colorClassCount cls c ξ j = n))
  have hsumP : ∀ ξ : Fin 3,
      ∑ j ∈ P, colorClassCount cls c ξ j =
        colorClassCount cls c ξ i₁ + colorClassCount cls c ξ i₂ := fun ξ ↦ by
    rw [hP_eq, Finset.sum_pair hi₁₂]
  have hCα : colorCount c α = kc α * n + r₁ := by
    rw [hcol_kc α, hsumP α, hα_zero]; rfl
  have hCβ : colorCount c β = kc β * n + b₂ := by
    rw [hcol_kc β, hsumP β, hβ_zero, zero_add]
  have hCγ : colorCount c γ = kc γ * n + (g₁ + g₂) := by
    rw [hcol_kc γ, hsumP γ]
  have hp_bounds : ∀ ξ : Fin 3, 1 ≤ ∑ j ∈ P, colorClassCount cls c ξ j ∧
      ∑ j ∈ P, colorClassCount cls c ξ j < n := fun ξ ↦ by
    rcases h3col ξ with hξ | hξ | hξ
    · rw [hξ, hsumP α, hα_zero]; omega
    · rw [hξ, hsumP β, hβ_zero]; omega
    · rw [hξ, hsumP γ]; change 1 ≤ g₁ + g₂ ∧ g₁ + g₂ < n; omega
  by_cases hunbal : ∃ μ ν : Fin 3, kc ν + 2 ≤ kc μ
  · obtain ⟨μ, ν, hμν_gap⟩ := hunbal
    have hμν : μ ≠ ν := fun h ↦ by subst h; omega
    have hpos_kc : 0 < kc μ := by omega
    obtain ⟨i_m, him⟩ := Finset.card_pos.mp hpos_kc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at him
    have hCμ := hcol_kc μ; have hCν := hcol_kc ν
    have hpμ := hp_bounds μ; have hpν := hp_bounds ν
    have hge2n : 2 * n ≤ kc μ * n := Nat.mul_le_mul_right n (by omega)
    have hgap_n : kc ν * n + 2 * n ≤ kc μ * n := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right n hμν_gap
    exact exists_recolor_monoClass_lt (by omega) cls c hμν (hbal i_m) him.2
      (by omega) (by omega) (by omega) (by omega)
  · push Not at hunbal
    let q := k / 3
    have hq_pos : 1 ≤ q := by omega
    have hk_eq : k = 3 * q + 1 := by omega
    have hsum_kc3 : kc α + kc β + kc γ = k - 2 := by
      simpa only [fin3_sum_perm hαβ hγα.symm hγβ.symm, hcardP] using hsum_kc
    have hb1 := hunbal α β; have hb2 := hunbal β α
    have hb3 := hunbal α γ; have hb4 := hunbal γ α
    have hb5 := hunbal β γ; have hb6 := hunbal γ β
    have h3cases : (kc α = q - 1 ∧ kc β = q ∧ kc γ = q) ∨
        (kc α = q ∧ kc β = q - 1 ∧ kc γ = q) ∨
        (kc α = q ∧ kc β = q ∧ kc γ = q - 1) := by omega
    have hchoose_g1 : (g₁ - 1).choose r ≤ r₁.choose r := by
      by_cases hle : g₁ + g₂ ≤ r₁
      · exact Nat.choose_le_choose r (by omega)
      · have hlt_r : g₁ - 1 < r := by omega
        rw [Nat.choose_eq_zero_of_lt hlt_r]; exact Nat.zero_le _
    have hchoose_g2 : (g₂ - 1).choose r ≤ b₂.choose r := by
      by_cases hle : g₁ + g₂ ≤ b₂
      · exact Nat.choose_le_choose r (by omega)
      · have hlt_r : g₂ - 1 < r := by omega
        rw [Nat.choose_eq_zero_of_lt hlt_r]; exact Nat.zero_le _
    have hqn : n ≤ q * n := Nat.le_mul_of_pos_left n hq_pos
    have hsub : (q - 1) * n = q * n - n := by rw [Nat.sub_mul, one_mul]
    rcases h3cases with ⟨hka, _, hkg⟩ | ⟨_, hkb, hkg⟩ | ⟨hka, _, hkg⟩
    · refine exists_recolor_vertex_lt cls c hγα hg₁_pos ?_
      have h1 : (colorCount c α).choose r < (colorCount c γ - 1).choose r := by
        rw [hCα, hCγ, hka, hkg, hsub]
        exact choose_lt_choose_of_lt (by omega) (by omega) (by omega)
      change (colorCount c α).choose r + (g₁ - 1).choose r <
        (colorCount c γ - 1).choose r + r₁.choose r
      omega
    · refine exists_recolor_vertex_lt cls c hγβ hg₂_pos ?_
      have h1 : (colorCount c β).choose r < (colorCount c γ - 1).choose r := by
        rw [hCβ, hCγ, hkb, hkg, hsub]
        exact choose_lt_choose_of_lt (by omega) (by omega) (by omega)
      change (colorCount c β).choose r + (g₂ - 1).choose r <
        (colorCount c γ - 1).choose r + b₂.choose r
      omega
    · by_cases hrg : r₁ < g₁ + g₂
      · have hsmall : g₁ + g₂ < r + 1 := by omega
        refine exists_recolor_vertex_lt cls c hγα.symm hr₁_pos ?_
        have hz1 : (r₁ - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : g₁.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h1 : (colorCount c γ).choose r < (colorCount c α - 1).choose r := by
          rw [hCγ, hCα, hkg, hka, hsub]
          exact choose_lt_choose_of_lt (by omega) (by omega) (by omega)
        change (colorCount c γ).choose r + (r₁ - 1).choose r <
          (colorCount c α - 1).choose r + g₁.choose r
        omega
      · have hg_le_r : g₁ + g₂ ≤ r₁ := by omega
        have hpos_ka : 0 < kc α := by omega
        obtain ⟨i_m, him⟩ := Finset.card_pos.mp hpos_ka
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at him
        have him_ne1 : i_m ≠ i₁ := fun h ↦ him.1 (by simp [h, hP_eq])
        obtain ⟨hc1_cnt, hd1⟩ := recolor_monoClass_monochromaticEdgeCount_sub (r := r) cls c
          hγα.symm (hbal i_m) him.2
        let c₁ : V → Fin 3 := fun v ↦ if cls v = i_m then γ else c v
        have hle_bin := choose_add_choose_le_of_bounds (r := r + 1) (by omega)
          (a := colorCount c α - n) (b := colorCount c γ + n)
          (c := colorCount c γ) (d := colorCount c α)
          (by rw [hCα, hCγ, hka, hkg, hsub]; omega)
          (by omega)
          (by omega)
          (by rw [hCα, hCγ, hka, hkg, hsub]; omega)
          (by rw [hCα, hCγ, hka, hkg, hsub]; omega)
        have hleZ :
            (((colorCount c α - n).choose (r + 1) +
              (colorCount c γ + n).choose (r + 1) : ℕ) : ℤ) ≤
            (((colorCount c γ).choose (r + 1) + (colorCount c α).choose (r + 1) : ℕ) : ℤ) :=
          Nat.cast_le.mpr hle_bin
        push_cast at hleZ
        have hM1_le : monochromaticEdgeCount (completeMultipartite (r + 1) cls) c₁ ≤
            monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
          change (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c₁ : ℤ) - _ = _ at hd1
          omega
        have hc₁_i₁ : ∀ ξ : Fin 3, colorClassCount cls c₁ ξ i₁ = colorClassCount cls c ξ i₁ :=
          fun ξ ↦ by simp [c₁, hc1_cnt ξ i₁, him_ne1.symm]
        have hC₁α : colorCount c₁ α = (q - 1) * n + r₁ := by
          rw [← sum_colorClassCount_over_classes cls c₁ α,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i_m)]
          have hrest : ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c₁ α j =
              ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c α j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [c₁, hc1_cnt α j, (Finset.mem_erase.mp hj).1]
          have htot_c := sum_colorClassCount_over_classes cls c α
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_m), him.2, hCα, hka] at htot_c
          have hc1_m : colorClassCount cls c₁ α i_m = 0 := by simp [c₁, hc1_cnt α i_m, hγα.symm]
          rw [hc1_m, hrest, hsub]; omega
        have hC₁γ : colorCount c₁ γ = q * n + (g₁ + g₂) := by
          rw [← sum_colorClassCount_over_classes cls c₁ γ,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i_m)]
          have hrest : ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c₁ γ j =
              ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c γ j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [c₁, hc1_cnt γ j, (Finset.mem_erase.mp hj).1]
          have htot_c := sum_colorClassCount_over_classes cls c γ
          have hc_γm : colorClassCount cls c γ i_m = 0 := by
            have hle := sum_two_colors_le_classSize cls c hγα i_m
            rw [hbal i_m, him.2] at hle; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_m), hc_γm, hCγ, hkg] at htot_c
          have hc1_m : colorClassCount cls c₁ γ i_m = n := by simp [c₁, hc1_cnt γ i_m]
          rw [hsub] at htot_c; rw [hc1_m, hrest]; omega
        obtain ⟨c₂, hlt₂⟩ := exists_recolor_vertex_lt (r := r) cls c₁ hγα
          (by rw [hc₁_i₁ γ]; exact hg₁_pos) (by
            rw [hc₁_i₁ γ, hc₁_i₁ α, hC₁α, hC₁γ, hsub]
            have hlt_c : (q * n - n + r₁).choose r < (q * n + (g₁ + g₂) - 1).choose r :=
              choose_lt_choose_of_lt (by omega) (by omega) (by omega)
            change (q * n - n + r₁).choose r + (g₁ - 1).choose r <
              (q * n + (g₁ + g₂) - 1).choose r + r₁.choose r
            omega)
        exact ⟨c₂, lt_of_lt_of_le hlt₂ hM1_le⟩

private lemma exists_lt_of_F5 {V : Type*} [Fintype V] {k n r : ℕ}
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hk : 3 ≤ k) (hk1 : k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n) (c : V → Fin 3)
    (hmono : ∀ j : Fin k, IsMonochromaticClass cls c j) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  obtain ⟨hsum_kc, hcol_kc⟩ := mono_classes_partition_outside (by omega) cls hbal c ∅
    (fun j _ ↦ hmono j)
  set kc : Fin 3 → ℕ := fun ξ ↦
    #(Finset.univ.filter (fun j : Fin k ↦ j ∉ (∅ : Finset (Fin k)) ∧
      colorClassCount cls c ξ j = n))
  obtain ⟨α, γ, hmax, hmin⟩ := fin3_exists_max_min kc
  have hsum3 : kc 0 + kc 1 + kc 2 = k := by simpa [Fin.sum_univ_three] using hsum_kc
  have hα0 := hmax 0; have hα1 := hmax 1; have hα2 := hmax 2
  have hγ0 := hmin 0; have hγ1 := hmin 1; have hγ2 := hmin 2
  have hα_val : kc α = kc 0 ∨ kc α = kc 1 ∨ kc α = kc 2 := by
    rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) α with rfl | rfl | rfl <;> simp
  have hγ_val : kc γ = kc 0 ∨ kc γ = kc 1 ∨ kc γ = kc 2 := by
    rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) γ with rfl | rfl | rfl <;> simp
  have hkα_ge2 : 2 ≤ kc α := by omega
  have hgap : kc γ + 1 ≤ kc α := by omega
  have hαγ : α ≠ γ := fun h ↦ by subst h; omega
  obtain ⟨i_m, him⟩ := Finset.card_pos.mp (by omega : 0 < kc α)
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
    true_and] at him
  have hγ_im : colorClassCount cls c γ i_m = 0 := by
    have hle := sum_two_colors_le_classSize cls c hαγ.symm i_m
    rw [hbal i_m, him] at hle; omega
  have hCα : colorCount c α = kc α * n := by simpa using hcol_kc α
  have hCγ : colorCount c γ = kc γ * n := by simpa using hcol_kc γ
  refine exists_recolor_vertex_lt cls c hαγ (by rw [him]; omega) ?_
  rw [hCα, hCγ, him, hγ_im]
  have hle_γ : (kc γ * n).choose r ≤ ((kc α - 1) * n).choose r :=
    Nat.choose_le_choose r (Nat.mul_le_mul_right n (by omega))
  have hge_2n : 2 * n ≤ kc α * n := Nat.mul_le_mul_right n hkα_ge2
  have hge_1n : n ≤ (kc α - 1) * n := Nat.le_mul_of_pos_left n (by omega)
  have hsum_eq : (kc α - 1) * n + n = kc α * n := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by omega)]
  have hlt := choose_add_choose_lt_of_bounds hr
    (a := (kc α - 1) * n) (b := n - 1) (c := 0) (d := kc α * n - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

private lemma exists_lt_of_F1_F2 {V : Type*} [Fintype V] {k n r : ℕ}
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hk : 3 ≤ k) (hk1 : k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n) (c : V → Fin 3)
    (hnot_ext : ¬ IsThm3Extremal cls n c)
    (P : Finset (Fin k))
    (hP_def : ∀ j : Fin k, j ∈ P ↔ IsPolychromaticClass cls c j)
    (hcardP : #P = 1) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  obtain ⟨i₀, hP_eq⟩ := Finset.card_eq_one.mp hcardP
  have hi₀_poly : IsPolychromaticClass cls c i₀ := (hP_def i₀).mp (by simp [hP_eq])
  have hmono_out : ∀ j : Fin k, j ∉ P → IsMonochromaticClass cls c j := fun j hj ↦ by
    by_contra hnm; exact hj ((hP_def j).mpr hnm)
  have hmono_ne : ∀ j : Fin k, j ≠ i₀ → IsMonochromaticClass cls c j := fun j hj ↦
    hmono_out j (by simp [hP_eq, hj])
  obtain ⟨hsum_kc, hcol_kc⟩ := mono_classes_partition_outside (by omega) cls hbal c P hmono_out
  set kc : Fin 3 → ℕ := fun ξ ↦
    #(Finset.univ.filter (fun j : Fin k ↦ j ∉ P ∧ colorClassCount cls c ξ j = n))
  have hkc_eq : ∀ ξ : Fin 3,
      #(Finset.univ.filter (fun j : Fin k ↦ j ≠ i₀ ∧ colorClassCount cls c ξ j = n)) = kc ξ :=
    fun ξ ↦ by simp [kc, hP_eq]
  have hC : ∀ ξ : Fin 3, colorCount c ξ = kc ξ * n + colorClassCount cls c ξ i₀ := fun ξ ↦ by
    simpa [hP_eq] using hcol_kc ξ
  have hi₀_lt : ∀ ξ : Fin 3, colorClassCount cls c ξ i₀ < n := fun ξ ↦ by
    have hle := colorClassCount_le_classSize cls c ξ i₀
    rw [hbal i₀] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      exact hi₀_poly ((isMonochromaticClass_iff_exists_eq_classSize cls c i₀).mpr
        ⟨ξ, by rw [hbal i₀]; exact heq⟩)
  let q := k / 3
  have hq_pos : 1 ≤ q := by omega
  have hsum3 : kc 0 + kc 1 + kc 2 = 3 * q := by
    rw [hcardP] at hsum_kc
    have : k - 1 = 3 * q := by omega
    simpa [Fin.sum_univ_three, this] using hsum_kc
  by_cases hkc_all : ∀ ξ : Fin 3, kc ξ = q
  · have hnot_bal :
        ¬ Optimization.IsBalancedOn Finset.univ (fun γ : Fin 3 ↦ colorClassCount cls c γ i₀) :=
      fun hbal_i₀ ↦ hnot_ext (by
        rw [isThm3Extremal_def]
        simp only [show ¬(k % 3 = 0) by omega, ↓reduceIte]
        exact ⟨i₀, hbal_i₀, hmono_ne, fun γ ↦ (hkc_eq γ).trans (hkc_all γ)⟩)
    simp only [Optimization.isBalancedOn_iff, Finset.mem_univ, forall_true_left] at hnot_bal
    push Not at hnot_bal
    obtain ⟨α, γ, hgap⟩ := hnot_bal
    have hαγ : α ≠ γ := fun h ↦ by subst h; omega
    refine exists_recolor_vertex_lt (i := i₀) cls c hαγ (by omega) ?_
    rw [hC α, hC γ, hkc_all α, hkc_all γ]
    have hqn : n ≤ q * n := Nat.le_mul_of_pos_left n hq_pos
    generalize q * n = qn at hqn ⊢
    rw [Nat.add_comm ((qn + colorClassCount cls c α i₀ - 1).choose r)]
    exact choose_add_choose_lt_of_bounds hr
      (a := qn + colorClassCount cls c γ i₀)
      (b := colorClassCount cls c α i₀ - 1)
      (c := colorClassCount cls c γ i₀)
      (d := qn + colorClassCount cls c α i₀ - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · push Not at hkc_all
    obtain ⟨ξ₀, hξ₀⟩ := hkc_all
    obtain ⟨α, γ, hmax, hmin⟩ := fin3_exists_max_min kc
    have hα0 := hmax 0; have hα1 := hmax 1; have hα2 := hmax 2
    have hγ0 := hmin 0; have hγ1 := hmin 1; have hγ2 := hmin 2
    have hα_val : kc α = kc 0 ∨ kc α = kc 1 ∨ kc α = kc 2 := by
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) α with rfl | rfl | rfl <;> simp
    have hγ_val : kc γ = kc 0 ∨ kc γ = kc 1 ∨ kc γ = kc 2 := by
      rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) γ with rfl | rfl | rfl <;> simp
    have hξ_cases : ξ₀ = 0 ∨ ξ₀ = 1 ∨ ξ₀ = 2 :=
      (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) ξ₀
    have hgap2 : kc γ + 2 ≤ kc α := by
      rcases hξ_cases with rfl | rfl | rfl <;> omega
    have hkα_ge2 : 2 ≤ kc α := by omega
    have hαγ : α ≠ γ := fun h ↦ by subst h; omega
    obtain ⟨i_m, him⟩ := Finset.card_pos.mp (by omega : 0 < kc α)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at him
    have hCα := hC α; have hCγ := hC γ
    have hiα := hi₀_lt α; have hiγ := hi₀_lt γ
    have hge2n : 2 * n ≤ kc α * n := Nat.mul_le_mul_right n hkα_ge2
    have hgap_n : kc γ * n + 2 * n ≤ kc α * n := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right n hgap2
    exact exists_recolor_monoClass_lt (by omega) cls c hαγ (hbal i_m) him.2
      (by omega) (by omega) (by omega) (by omega)

private lemma exists_lt_of_noTwoCommonColors_not_isThm3Extremal {V : Type*} [Fintype V]
    {k n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hk : 3 ≤ k) (hk1 : k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ j, classSize cls j = n) (c : V → Fin 3)
    (hno : NoTwoCommonColors cls c) (hnot_ext : ¬ IsThm3Extremal cls n c) :
    ∃ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  classical
  let P := Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c j)
  have hP_def : ∀ j : Fin k, j ∈ P ↔ IsPolychromaticClass cls c j := fun j ↦ by simp [P]
  by_cases h3 : 3 ≤ #P
  · exact exists_lt_of_F4 hr hn cls hbal c hno P hP_def h3
  by_cases h2 : #P = 2
  · exact exists_lt_of_F3 hr hn hk hk1 cls hbal c hno P hP_def h2
  by_cases h1 : #P = 1
  · exact exists_lt_of_F1_F2 hr hn hk hk1 cls hbal c hnot_ext P hP_def h1
  have h0 : #P = 0 := by omega
  have hmono : ∀ j : Fin k, IsMonochromaticClass cls c j := fun j ↦ by
    by_contra hnm
    have hjP : j ∈ P := (hP_def j).mpr hnm
    rw [Finset.card_eq_zero.mp h0] at hjP
    exact Finset.notMem_empty j hjP
  exact exists_lt_of_F5 hr hn hk hk1 cls hbal c hmono

end CaseOneElimination

/-! ## Main Extremal Theorems and Uniqueness Discrepancy Witness -/

section MainTheorems

/-- Case 0 of Theorem 3 (`k % 3 = 0`): for `3 ≤ r ≤ n`, a 3-coloring minimizes the monochromatic
edge count of `completeMultipartite r cls` if and only if `IsThm3Extremal cls n c`. -/
theorem theorem_three_mod_zero_isMin_iff {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk0 : k % 3 = 0)
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin 3) :
    (∀ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      IsThm3Extremal cls n c := by
  rw [isThm3Extremal_def]
  simp only [hk0, ↓reduceIte]
  exact balanced_divisible_isMin_iff (m := 3) (by omega) (by decide)
    (Nat.dvd_of_mod_eq_zero hk0) hn cls hbal c

/-- Case 1 of Theorem 3 (`k % 3 = 1`): for `3 ≤ r ≤ n` and `3 ≤ k`, a 3-coloring minimizes the
monochromatic edge count of `completeMultipartite r cls` if and only if `IsThm3Extremal cls n c`. -/
theorem theorem_three_mod_one_isMin_iff {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk : 3 ≤ k) (hk1 : k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin 3) :
    (∀ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      IsThm3Extremal cls n c := by
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
  have hr' : 2 ≤ r' := by omega
  have hisExt_of_min : ∀ g : V → Fin 3,
      (∀ c' : V → Fin 3,
        monochromaticEdgeCount (completeMultipartite (r' + 1) cls) g ≤
          monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c') →
      IsThm3Extremal cls n g := fun g hg_min ↦ by
    obtain ⟨g₁, hg₁_no, _, hg₁_le, hg₁_strict⟩ :=
      exists_noTwoCommonColors_le hr' hn cls hbal g
    have hg₁_min : ∀ c' : V → Fin 3,
        monochromaticEdgeCount (completeMultipartite (r' + 1) cls) g₁ ≤
          monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c' :=
      fun c' ↦ le_trans hg₁_le (hg_min c')
    have hg₁_ext : IsThm3Extremal cls n g₁ := by_contra fun hnot ↦ by
      obtain ⟨g₂, hlt⟩ := exists_lt_of_noTwoCommonColors_not_isThm3Extremal hr' hn hk hk1 cls
        hbal g₁ hg₁_no hnot
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hg₁_min g₂))
    have hg_no : NoTwoCommonColors cls g := by_contra fun hnot_no ↦ by
      have hex_i₀ : ∃ i₀ : Fin k, ∀ j : Fin k, j ≠ i₀ → IsMonochromaticClass cls g₁ j := by
        rw [isThm3Extremal_def] at hg₁_ext
        simp only [show ¬(k % 3 = 0) by omega, ↓reduceIte] at hg₁_ext
        obtain ⟨i₀, _, hm, _⟩ := hg₁_ext
        exact ⟨i₀, hm⟩
      exact Nat.lt_irrefl _ (lt_of_lt_of_le (hg₁_strict hnot_no hex_i₀) (hg_min g₁))
    by_contra hnot_g
    obtain ⟨g₂, hlt⟩ := exists_lt_of_noTwoCommonColors_not_isThm3Extremal hr' hn hk hk1 cls
      hbal g hg_no hnot_g
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hg_min g₂))
  refine ⟨hisExt_of_min c, fun hc_ext ↦ ?_⟩
  classical
  have hne_univ : (Finset.univ : Finset (V → Fin 3)).Nonempty :=
    ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  obtain ⟨c_min, _, hc_min⟩ := Finset.exists_min_image Finset.univ
    (monochromaticEdgeCount (completeMultipartite (r' + 1) cls)) hne_univ
  have hmin_all : ∀ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c_min ≤
        monochromaticEdgeCount (completeMultipartite (r' + 1) cls) c' :=
    fun c' ↦ hc_min c' (Finset.mem_univ c')
  have heq : ColoringEquiv cls c c_min :=
    exists_perm_of_isThm3Extremal_mod_one (by omega) hk1 cls hbal hc_ext
      (hisExt_of_min c_min hmin_all)
  intro c'
  rw [heq.monochromaticEdgeCount_eq]
  exact hmin_all c'

/-- Unified extremal characterization for Theorem 3 (`k % 3 = 0 ∨ k % 3 = 1`, `3 ≤ r ≤ n`,
`3 ≤ k`): a 3-coloring minimizes `monochromaticEdgeCount` on `completeMultipartite r cls` if and
only if `IsThm3Extremal cls n c`. -/
theorem theorem_three_isMin_iff {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 3 ≤ r) (hn : r ≤ n) (hk : 3 ≤ k) (hmod : k % 3 = 0 ∨ k % 3 = 1)
    (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin 3) :
    (∀ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      IsThm3Extremal cls n c := by
  rcases hmod with h0 | h1
  · exact theorem_three_mod_zero_isMin_iff hr hn h0 cls hbal c
  · exact theorem_three_mod_one_isMin_iff hr hn hk h1 cls hbal c

/-- On `balancedCompleteMultipartite k n r` (`3 ≤ r ≤ n`, `3 ≤ k`, `k % 3 = 0 ∨ k % 3 = 1`),
`thm3CanonicalColoring k n` minimizes `monochromaticEdgeCount` among all 3-colorings. -/
theorem theorem_three_balanced_min {k n r : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) (hk : 3 ≤ k)
    (hmod : k % 3 = 0 ∨ k % 3 = 1) (c : Fin k × Fin n → Fin 3) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) (thm3CanonicalColoring k n) ≤
      monochromaticEdgeCount (balancedCompleteMultipartite k n r) c := by
  rw [balancedCompleteMultipartite_def]
  exact (theorem_three_isMin_iff hr hn hk hmod Prod.fst (classSize_prod_fst k n)
    (thm3CanonicalColoring k n)).mpr (thm3CanonicalColoring_isExtremal (by omega) hmod) c

/-- On `balancedCompleteMultipartite k n r` (`3 ≤ r ≤ n`, `3 ≤ k`, `k % 3 = 0 ∨ k % 3 = 1`), a
3-coloring achieves the minimum monochromatic edge count if and only if it is equivalent to
`thm3CanonicalColoring k n` up to permutations of colors and classes. -/
theorem theorem_three_balanced_unique_iff {k n r : ℕ} (hr : 3 ≤ r) (hn : r ≤ n) (hk : 3 ≤ k)
    (hmod : k % 3 = 0 ∨ k % 3 = 1) (c : Fin k × Fin n → Fin 3) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) c =
        monochromaticEdgeCount (balancedCompleteMultipartite k n r) (thm3CanonicalColoring k n) ↔
      ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c (thm3CanonicalColoring k n) := by
  rw [← isThm3Extremal_iff_coloringEquiv (by omega) hmod c,
    ← theorem_three_isMin_iff hr hn hk hmod Prod.fst (classSize_prod_fst k n) c]
  refine ⟨fun hEq c' ↦ ?_, fun hmin ↦ ?_⟩
  · rw [← balancedCompleteMultipartite_def, hEq]
    exact theorem_three_balanced_min hr hn hk hmod c'
  · rw [balancedCompleteMultipartite_def]
    exact le_antisymm (hmin (thm3CanonicalColoring k n))
      (by rw [← balancedCompleteMultipartite_def]; exact theorem_three_balanced_min hr hn hk hmod c)

/-- Counterexample showing that class permutations are needed in the uniqueness clause of Theorem 3:
on `balancedCompleteMultipartite 4 3 3` (`k = 4 ≡ 1 (mod 3)`, `n = r = 3`), both
`thm3CanonicalColoring 4 3` (whose class `3` has counts `(1, 1, 1)`) and the class-swapped coloring
exchanging classes `0` and `3` (whose class `3` is monochromatic of count `3`) achieve the global
minimum `9` of `monochromaticEdgeCount`, yet are neither `ColorEquiv` nor related in per-class
counts by any color permutation alone. -/
theorem thm3_erratum_class_perm :
    4 % 3 = 1 ∧
    ∃ c₁ c₂ : Fin 4 × Fin 3 → Fin 3,
      (∀ γ : Fin 3, colorClassCount Prod.fst c₁ γ 3 = 1) ∧
      colorClassCount Prod.fst c₂ 0 3 = 3 ∧
      monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₁ = 9 ∧
      monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₂ = 9 ∧
      (∀ c' : Fin 4 × Fin 3 → Fin 3,
        monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₁ ≤
          monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c') ∧
      (∀ c' : Fin 4 × Fin 3 → Fin 3,
        monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₂ ≤
          monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c') ∧
      ¬ ColorEquiv c₁ c₂ ∧
      ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ γ : Fin 3, ∀ i : Fin 4,
          colorClassCount Prod.fst c₂ (σ γ) i = colorClassCount Prod.fst c₁ γ i := by
  let c₁ : Fin 4 × Fin 3 → Fin 3 := thm3CanonicalColoring 4 3
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let c₂ : Fin 4 × Fin 3 → Fin 3 := fun p ↦ c₁ (π p.1, p.2)
  have hm1 : monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₁ = 9 := by
    rw [monochromaticEdgeCount_balanced_three (by decide : 1 ≤ 3)]
    have hc0 : colorCount c₁ 0 = 4 := by decide
    have hc1 : colorCount c₁ 1 = 4 := by decide
    have hc2 : colorCount c₁ 2 = 4 := by decide
    rw [hc0, hc1, hc2]
    decide
  have hm2 : monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₂ = 9 := by
    rw [monochromaticEdgeCount_balanced_three (by decide : 1 ≤ 3)]
    have hc0 : colorCount c₂ 0 = 4 := by decide
    have hc1 : colorCount c₂ 1 = 4 := by decide
    have hc2 : colorCount c₂ 2 = 4 := by decide
    rw [hc0, hc1, hc2]
    decide
  have hmin1 : ∀ c' : Fin 4 × Fin 3 → Fin 3,
      monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c₁ ≤
        monochromaticEdgeCount (balancedCompleteMultipartite 4 3 3) c' :=
    theorem_three_balanced_min (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hcnt1 : ∀ γ : Fin 3, colorClassCount Prod.fst c₁ γ 3 = 1 := by decide
  have hcnt2_0 : colorClassCount Prod.fst c₂ 0 3 = 3 := by decide
  have hcnt2_1 : colorClassCount Prod.fst c₂ 1 3 = 0 := by decide
  have hcnt2_2 : colorClassCount Prod.fst c₂ 2 3 = 0 := by decide
  refine ⟨by decide, c₁, c₂, hcnt1, hcnt2_0, hm1, hm2, hmin1,
    fun c' ↦ by rw [hm2, ← hm1]; exact hmin1 c', ?_, ?_⟩
  · rw [colorEquiv_def]
    rintro ⟨σ, hσ⟩
    have ha : (0 : Fin 3) = σ 0 := by simpa [c₁, c₂, π, thm3CanonicalColoring_def] using hσ (0, 0)
    have hb : (1 : Fin 3) = σ 0 := by simpa [c₁, c₂, π, thm3CanonicalColoring_def] using hσ (0, 1)
    exact absurd (ha.trans hb.symm) (by decide)
  · rintro ⟨σ, hσ⟩
    have h3 := hσ 0 3
    rw [hcnt1 0] at h3
    have hfin3 : ∀ g : Fin 3, g = 0 ∨ g = 1 ∨ g = 2 := by decide
    rcases hfin3 (σ 0) with hs | hs | hs <;> rw [hs] at h3 <;> omega

end MainTheorems

end Papers.arxiv_2107_09450
