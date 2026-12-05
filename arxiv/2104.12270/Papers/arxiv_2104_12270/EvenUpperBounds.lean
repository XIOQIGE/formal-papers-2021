module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import Papers.arxiv_2104_12270.Background
public import PaperLib.Combinatorics.Grid.GridRotationGluing
public import PaperLib.Combinatorics.Grid.GridGenus
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import PaperLib.Combinatorics.Grid.AllOddCube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genus Upper Bounds for Even-Parameter 3D Grid Graphs and General $k$-Grids

Formalizes Subsection `subsec:upperbounds` of Millichap and Salinas (*Embedding Grid Graphs on
Surfaces*, `arXiv:2104.12270`) inside `namespace Papers.arxiv_2104_12270`:

- `Papers.arxiv_2104_12270.prop_3dcase3_oneEven`,
  `Papers.arxiv_2104_12270.prop_3dcase3_twoEven`,
  `Papers.arxiv_2104_12270.prop_3dcase3_allEven`, and
  `Papers.arxiv_2104_12270.prop_3dcase3`: the three parity-case genus upper bounds for
  3-dimensional grid graphs with at least one even parameter (`prop:3dcase3`).
- `Papers.arxiv_2104_12270.remark_3dcase3_closedForm_oneEven`,
  `Papers.arxiv_2104_12270.remark_3dcase3_closedForm_twoEven`, and
  `Papers.arxiv_2104_12270.remark_3dcase3_closedForm_allEven`: closed-form rational genus upper
  bounds in terms of the grid parameters.
- `Papers.arxiv_2104_12270.cor_perimeter_counterexample_one_one_one`,
  `Papers.arxiv_2104_12270.cor_perimeter_counterexample_allOdd`, and
  `Papers.arxiv_2104_12270.cor_perimeter_repaired`: refutation of the all-odd case of the
  outer-perimeter genus formula (with explicit counterexample `(1, 1, 1)` and general all-odd
  refutation) and its repaired realization when at least one parameter is even.
- `Papers.arxiv_2104_12270.lem_badgenusupperbound` and
  `Papers.arxiv_2104_12270.lem_badgenusupperbound_k_eq_one`: general inductive genus upper
  bound for $k$-dimensional grid graphs (`lem:badgenusupperbound`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section ThreeDimEvenUpperBounds

/-- Genus upper bound for a positive 3-dimensional grid graph with two odd parameters and an even
third parameter (`prop:3dcase3`, first parity case). -/
theorem prop_3dcase3_oneEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1) (h2 : α 2 % 2 = 0) :
    (Combinatorics.Grid.gridGraph α).graphGenus ≤
      (Combinatorics.Grid.gridGraph ![α 0, α 1, α 2 - 1]).graphGenus +
        (α 0 + 1) * (α 1 + 1) / 4 - 1 :=
  Combinatorics.Grid.graphGenus_gridGraph_le_one_even_two_odd α h0 h1 h2 (hα.one_le 2)

/-- Genus upper bound for a positive 3-dimensional grid graph with an odd first parameter and even
second and third parameters (`prop:3dcase3`, second parity case). -/
theorem prop_3dcase3_twoEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0) :
    (Combinatorics.Grid.gridGraph α).graphGenus ≤
      (Combinatorics.Grid.gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus +
        (α 0 + 1) * (α 1 + α 2) / 4 - 1 :=
  Combinatorics.Grid.graphGenus_gridGraph_le_two_even_one_odd α h0 h1 h2
    (hα.one_le 1) (hα.one_le 2)

/-- Genus upper bound for a positive 3-dimensional grid graph with all three parameters even
(`prop:3dcase3`, third parity case). -/
theorem prop_3dcase3_allEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h : ∀ i : Fin 3, α i % 2 = 0) :
    (Combinatorics.Grid.gridGraph α).graphGenus ≤
      (Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
        (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1 :=
  Combinatorics.Grid.graphGenus_gridGraph_le_all_even α h fun i ↦ hα.one_le i

/-- Permutation-invariant three-case genus upper bound for 3-dimensional grid graphs with at least
one even parameter (`prop:3dcase3`). -/
theorem prop_3dcase3 (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α) :
    (∀ e : Fin 3 ≃ Fin 3,
      (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 1 → (α ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph α).graphGenus ≤
          (Combinatorics.Grid.gridGraph
            ![(α ∘ e) 0, (α ∘ e) 1, (α ∘ e) 2 - 1]).graphGenus +
            ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + 1) / 4 - 1) ∧
    (∀ e : Fin 3 ≃ Fin 3,
      (α ∘ e) 0 % 2 = 1 → (α ∘ e) 1 % 2 = 0 → (α ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph α).graphGenus ≤
          (Combinatorics.Grid.gridGraph
            ![(α ∘ e) 0, (α ∘ e) 1 - 1, (α ∘ e) 2 - 1]).graphGenus +
            ((α ∘ e) 0 + 1) * ((α ∘ e) 1 + (α ∘ e) 2) / 4 - 1) ∧
    ((∀ i : Fin 3, α i % 2 = 0) →
      (Combinatorics.Grid.gridGraph α).graphGenus ≤
        (Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus +
          (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 - 1) := by
  refine ⟨fun e h0 h1 h2 ↦ ?_, fun e h0 h1 h2 ↦ ?_, fun h ↦ prop_3dcase3_allEven α hα h⟩
  · rw [← (Combinatorics.Grid.gridGraphCongr e α).graphGenus_eq]
    exact prop_3dcase3_oneEven (α ∘ e) (hα.comp e) h0 h1 h2
  · rw [← (Combinatorics.Grid.gridGraphCongr e α).graphGenus_eq]
    exact prop_3dcase3_twoEven (α ∘ e) (hα.comp e) h0 h1 h2

end ThreeDimEvenUpperBounds

section ClosedFormRemark

private lemma card_gridGraph_three (a b c : ℕ) :
    Fintype.card (∀ i : Fin 3, Fin (![a, b, c] i + 1)) = (a + 1) * (b + 1) * (c + 1) ∧
      (Combinatorics.Grid.gridGraph ![a, b, c]).edgeFinset.card =
        a * ((b + 1) * (c + 1)) + b * ((a + 1) * (c + 1)) + c * ((a + 1) * (b + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Combinatorics.Grid.card_gridGraph_vertex, Fin.prod_univ_three]; simp
  · rw [Combinatorics.Grid.card_edgeFinset_gridGraph, Fin.sum_univ_three]
    simp only [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp

private lemma graphGenus_gridGraph_three_odd_closedForm {a b c : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) :
    ((Combinatorics.Grid.gridGraph ![a, b, c]).graphGenus : ℚ) =
      ((a : ℚ) * b * c - a - b - c + 2) / 4 := by
  have hodd : ∀ i : Fin 3, ![a, b, c] i % 2 = 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hq := Combinatorics.Grid.graphGenus_gridGraph_three_odd ![a, b, c] hodd
  obtain ⟨hV, hE⟩ := card_gridGraph_three a b c
  rw [hq, hV, hE]
  push_cast
  ring

/-- Closed-form rational genus upper bound for a positive 3-dimensional grid graph with two odd
parameters and an even third parameter. -/
theorem remark_3dcase3_closedForm_oneEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1) (h2 : α 2 % 2 = 0) :
    ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      (α 2 : ℚ) * ((α 0 : ℚ) * (α 1 : ℚ) - 1) / 4 := by
  have hbound := (prop_3dcase3 α hα).1 (Equiv.refl (Fin 3)) h0 h1 h2
  change (Combinatorics.Grid.gridGraph α).graphGenus ≤
    (Combinatorics.Grid.gridGraph ![α 0, α 1, α 2 - 1]).graphGenus +
      (α 0 + 1) * (α 1 + 1) / 4 - 1 at hbound
  have h2pos : 1 ≤ α 2 := hα.one_le 2
  have h0pos : 1 ≤ α 0 := hα.one_le 0
  have h1pos : 1 ≤ α 1 := hα.one_le 1
  have hdiv : (α 0 + 1) * (α 1 + 1) / 4 = ((α 0 + 1) / 2) * ((α 1 + 1) / 2) := by
    set q0 := (α 0 + 1) / 2
    set q1 := (α 1 + 1) / 2
    have hq0 : α 0 + 1 = 2 * q0 := by omega
    have hq1 : α 1 + 1 = 2 * q1 := by omega
    rw [hq0, hq1, show 2 * q0 * (2 * q1) = 4 * (q0 * q1) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hge1 : 1 ≤ (α 0 + 1) * (α 1 + 1) / 4 := by
    rw [hdiv]
    exact Nat.mul_pos (by omega) (by omega)
  have hboundQ : ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      ((Combinatorics.Grid.gridGraph ![α 0, α 1, α 2 - 1]).graphGenus : ℚ) +
        (((α 0 + 1) * (α 1 + 1) / 4 : ℕ) : ℚ) - 1 := by
    have h1 := (Nat.cast_le (α := ℚ)).mpr hbound
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
  have hdivQ : (((α 0 + 1) * (α 1 + 1) / 4 : ℕ) : ℚ) =
      ((α 0 : ℚ) + 1) * ((α 1 : ℚ) + 1) / 4 := by
    have hq0 : (α 0 : ℚ) + 1 = 2 * (((α 0 + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 0 + 1 = 2 * ((α 0 + 1) / 2))
    have hq1 : (α 1 : ℚ) + 1 = 2 * (((α 1 + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 1 + 1 = 2 * ((α 1 + 1) / 2))
    rw [hdiv, Nat.cast_mul, hq0, hq1]
    ring
  have hodd := graphGenus_gridGraph_three_odd_closedForm h0 h1 (by omega : (α 2 - 1) % 2 = 1)
  rw [Nat.cast_sub h2pos, Nat.cast_one] at hodd
  linarith

/-- Closed-form rational genus upper bound for a positive 3-dimensional grid graph with an odd
first parameter and even second and third parameters. -/
theorem remark_3dcase3_closedForm_twoEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0) :
    ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      (α 0 : ℚ) * (α 1 : ℚ) * (α 2 : ℚ) / 4 := by
  have hbound := (prop_3dcase3 α hα).2.1 (Equiv.refl (Fin 3)) h0 h1 h2
  change (Combinatorics.Grid.gridGraph α).graphGenus ≤
    (Combinatorics.Grid.gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus +
      (α 0 + 1) * (α 1 + α 2) / 4 - 1 at hbound
  have h0pos : 1 ≤ α 0 := hα.one_le 0
  have h1pos : 1 ≤ α 1 := hα.one_le 1
  have h2pos : 1 ≤ α 2 := hα.one_le 2
  have hdiv : (α 0 + 1) * (α 1 + α 2) / 4 = ((α 0 + 1) / 2) * (α 1 / 2 + α 2 / 2) := by
    set q0 := (α 0 + 1) / 2
    set q1 := α 1 / 2
    set q2 := α 2 / 2
    have hq0 : α 0 + 1 = 2 * q0 := by omega
    have hq1 : α 1 = 2 * q1 := by omega
    have hq2 : α 2 = 2 * q2 := by omega
    rw [hq0, hq1, hq2, show 2 * q0 * (2 * q1 + 2 * q2) = 4 * (q0 * (q1 + q2)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hge1 : 1 ≤ (α 0 + 1) * (α 1 + α 2) / 4 := by
    rw [hdiv]
    exact Nat.mul_pos (by omega) (by omega)
  have hboundQ : ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      ((Combinatorics.Grid.gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus : ℚ) +
        (((α 0 + 1) * (α 1 + α 2) / 4 : ℕ) : ℚ) - 1 := by
    have h1 := (Nat.cast_le (α := ℚ)).mpr hbound
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
  have hdivQ : (((α 0 + 1) * (α 1 + α 2) / 4 : ℕ) : ℚ) =
      ((α 0 : ℚ) + 1) * ((α 1 : ℚ) + (α 2 : ℚ)) / 4 := by
    have hq0 : (α 0 : ℚ) + 1 = 2 * (((α 0 + 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 0 + 1 = 2 * ((α 0 + 1) / 2))
    have hq1 : (α 1 : ℚ) = 2 * ((α 1 / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 1 = 2 * (α 1 / 2))
    have hq2 : (α 2 : ℚ) = 2 * ((α 2 / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 2 = 2 * (α 2 / 2))
    rw [hdiv, Nat.cast_mul, Nat.cast_add, hq0, hq1, hq2]
    ring
  have hodd := graphGenus_gridGraph_three_odd_closedForm h0
    (by omega : (α 1 - 1) % 2 = 1) (by omega : (α 2 - 1) % 2 = 1)
  rw [Nat.cast_sub h1pos, Nat.cast_sub h2pos, Nat.cast_one] at hodd
  linarith

/-- Closed-form rational genus upper bound for a positive 3-dimensional grid graph with all three
parameters even. -/
theorem remark_3dcase3_closedForm_allEven (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (h : ∀ i : Fin 3, α i % 2 = 0) :
    ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      (α 0 : ℚ) * (α 1 : ℚ) * (α 2 : ℚ) / 4 := by
  have hbound := (prop_3dcase3 α hα).2.2 h
  have h0pos : 1 ≤ α 0 := hα.one_le 0
  have h1pos : 1 ≤ α 1 := hα.one_le 1
  have h2pos : 1 ≤ α 2 := hα.one_le 2
  have he0 : α 0 % 2 = 0 := h 0
  have he1 : α 1 % 2 = 0 := h 1
  have he2 : α 2 % 2 = 0 := h 2
  have hdiv : (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 =
      (α 0 / 2) * (α 1 / 2) + (α 0 / 2) * (α 2 / 2) + (α 1 / 2) * (α 2 / 2) := by
    set q0 := α 0 / 2
    set q1 := α 1 / 2
    set q2 := α 2 / 2
    have hq0 : α 0 = 2 * q0 := by omega
    have hq1 : α 1 = 2 * q1 := by omega
    have hq2 : α 2 = 2 * q2 := by omega
    rw [hq0, hq1, hq2, show 2 * q0 * (2 * q1) + 2 * q0 * (2 * q2) + 2 * q1 * (2 * q2) =
      4 * (q0 * q1 + q0 * q2 + q1 * q2) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hge1 : 1 ≤ (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 := by
    rw [hdiv]
    have h12 : 1 ≤ (α 0 / 2) * (α 1 / 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hboundQ : ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) ≤
      ((Combinatorics.Grid.gridGraph ![α 0 - 1, α 1 - 1, α 2 - 1]).graphGenus : ℚ) +
        (((α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 : ℕ) : ℚ) - 1 := by
    have h1 := (Nat.cast_le (α := ℚ)).mpr hbound
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
  have hdivQ : (((α 0 * α 1 + α 0 * α 2 + α 1 * α 2) / 4 : ℕ) : ℚ) =
      ((α 0 : ℚ) * (α 1 : ℚ) + (α 0 : ℚ) * (α 2 : ℚ) + (α 1 : ℚ) * (α 2 : ℚ)) / 4 := by
    have hq0 : (α 0 : ℚ) = 2 * ((α 0 / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 0 = 2 * (α 0 / 2))
    have hq1 : (α 1 : ℚ) = 2 * ((α 1 / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 1 = 2 * (α 1 / 2))
    have hq2 : (α 2 : ℚ) = 2 * ((α 2 / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : α 2 = 2 * (α 2 / 2))
    rw [hdiv, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hq0, hq1, hq2]
    ring
  have hodd := graphGenus_gridGraph_three_odd_closedForm
    (by omega : (α 0 - 1) % 2 = 1) (by omega : (α 1 - 1) % 2 = 1) (by omega : (α 2 - 1) % 2 = 1)
  rw [Nat.cast_sub h0pos, Nat.cast_sub h1pos, Nat.cast_sub h2pos, Nat.cast_one] at hodd
  linarith

end ClosedFormRemark

section OuterPerimeterGenusFormula

/-- Explicit `(1, 1, 1)` counterexample to the unconditioned outer-perimeter genus corollary:
for `α = ![1, 1, 1]`, `outerPerimeter α = 0`, the corollary's RHS evaluates to `-1 / 2`, and no
orientable closed 2-cell embedding can have genus `-1 / 2`. -/
theorem cor_perimeter_counterexample_one_one_one :
    1 / 2 + ((Combinatorics.Grid.gridGraph ![1, 1, 1]).edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin 3, Fin (![1, 1, 1] i + 1)) : ℚ) / 2 +
        (outerPerimeter ![1, 1, 1] : ℚ) / 8 = (-1 / 2 : ℚ) ∧
      ¬ ∃ Φ : (Combinatorics.Grid.gridGraph ![1, 1, 1]).SurfaceEmbedding,
        Φ.IsOrientable ∧
          (Φ.genus : ℚ) =
            1 / 2 + ((Combinatorics.Grid.gridGraph ![1, 1, 1]).edgeFinset.card : ℚ) / 4 -
              (Fintype.card (∀ i : Fin 3, Fin (![1, 1, 1] i + 1)) : ℚ) / 2 +
              (outerPerimeter ![1, 1, 1] : ℚ) / 8 := by
  obtain ⟨hV, hE⟩ := card_gridGraph_three 1 1 1
  have hP : outerPerimeter ![1, 1, 1] = 0 :=
    outerPerimeter_all_odd fun i ↦ by fin_cases i <;> rfl
  have hrhs :
      1 / 2 + ((Combinatorics.Grid.gridGraph ![1, 1, 1]).edgeFinset.card : ℚ) / 4 -
          (Fintype.card (∀ i : Fin 3, Fin (![1, 1, 1] i + 1)) : ℚ) / 2 +
          (outerPerimeter ![1, 1, 1] : ℚ) / 8 = (-1 / 2 : ℚ) := by
    rw [hV, hE, hP]
    norm_num
  refine ⟨hrhs, ?_⟩
  rintro ⟨Φ, _, hgen⟩
  rw [hrhs] at hgen
  have hnonneg : (0 : ℚ) ≤ (Φ.genus : ℚ) := Nat.cast_nonneg _
  linarith

/-- General refutation of the all-odd case of the outer-perimeter genus corollary: whenever all
three parameters are odd, `outerPerimeter α = 0` and `1 + |E| / 4 - |V| / 2` is the integer
`graphGenus`, so `1 / 2 + |E| / 4 - |V| / 2 + P / 8` is a half-integer and cannot equal `Φ.genus`
for any closed orientable 2-cell embedding `Φ`. -/
theorem cor_perimeter_counterexample_allOdd (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    ¬ ∃ Φ : (Combinatorics.Grid.gridGraph α).SurfaceEmbedding,
      Φ.IsOrientable ∧
        (Φ.genus : ℚ) =
          1 / 2 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
            (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 +
            (outerPerimeter α : ℚ) / 8 := by
  have hwhite := (thm_kdimgenus1 (by decide : 3 ≤ 3) α hα
    ⟨0, 1, 2, by decide, by decide, by decide, hodd 0, hodd 1, hodd 2⟩).2
  have hcnt := lemma_verticesforgrids α
  have hV : (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) =
      ∏ i : Fin 3, ((α i : ℚ) + 1) := by
    exact_mod_cast hcnt.1
  have hquad : ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) =
      1 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 := by
    rw [hwhite, hV, hcnt.2]
    ring
  have hP : outerPerimeter α = 0 := outerPerimeter_all_odd hodd
  rintro ⟨Φ, _, hgen⟩
  rw [hP, Nat.cast_zero, zero_div, add_zero] at hgen
  have hhalf : (2 : ℚ) * (Φ.genus : ℚ) =
      2 * ((Combinatorics.Grid.gridGraph α).graphGenus : ℚ) - 1 := by
    linarith
  have hint : (2 : ℤ) * (Φ.genus : ℤ) =
      2 * ((Combinatorics.Grid.gridGraph α).graphGenus : ℤ) - 1 := by
    exact_mod_cast hhalf
  omega

private lemma nonempty_gridGraph_dart {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℕ}
    (hα : IsPositiveGridParam α) : Nonempty (Combinatorics.Grid.gridGraph α).Dart := by
  let i₀ : Fin k := ⟨0, hk⟩
  let x : ∀ i : Fin k, Fin (α i + 1) := fun _ ↦ 0
  let y : ∀ i : Fin k, Fin (α i + 1) := Function.update x i₀ ⟨1, Nat.lt_succ_of_le (hα.one_le i₀)⟩
  have hadj : (Combinatorics.Grid.gridGraph α).Adj x y := by
    rw [Combinatorics.Grid.gridGraph_adj]
    refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
    · rw [SimpleGraph.pathGraph_adj]
      simp [x, y, Function.update_self]
    · simp [y, Function.update_of_ne hj]
  exact ⟨⟨(x, y), hadj⟩⟩

private lemma exists_perm_parity_canonical (α : Fin 3 → ℕ)
    (heven : ∃ i : Fin 3, α i % 2 = 0) :
    ∃ e : Fin 3 ≃ Fin 3,
      ((α ∘ e) 0 % 2 = 1 ∧ (α ∘ e) 1 % 2 = 1 ∧ (α ∘ e) 2 % 2 = 0) ∨
      ((α ∘ e) 0 % 2 = 1 ∧ (α ∘ e) 1 % 2 = 0 ∧ (α ∘ e) 2 % 2 = 0) ∨
      (∀ i : Fin 3, (α ∘ e) i % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one (α 0) with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (α 1) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (α 2) with h2 | h2
  · exact ⟨Equiv.refl _, Or.inr (Or.inr fun i ↦ by fin_cases i <;> assumption)⟩
  · refine ⟨Equiv.swap 0 2, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
    · simpa using h2
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h1
    · simpa using h0
  · refine ⟨Equiv.swap 0 1, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
    · simpa using h1
    · simpa using h0
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h2
  · refine ⟨Equiv.swap 0 2, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simpa using h2
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h1
    · simpa using h0
  · exact ⟨Equiv.refl _, Or.inr (Or.inl ⟨h0, h1, h2⟩)⟩
  · refine ⟨Equiv.swap 1 2, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact h0
    · simpa using h2
    · simpa using h1
  · exact ⟨Equiv.refl _, Or.inl ⟨h0, h1, h2⟩⟩
  · exfalso
    rcases heven with ⟨i, hi⟩
    fin_cases i <;> simp_all

private lemma exists_rotation_outerPerimeter_face (α : Fin 3 → ℕ)
    (hα : IsPositiveGridParam α) (heven : ∃ i : Fin 3, α i % 2 = 0) :
    ∃ ρ : Equiv.Perm (Combinatorics.Grid.gridGraph α).Dart,
      SimpleGraph.IsGraphRotation (Combinatorics.Grid.gridGraph α) ρ ∧
      ∃ f₀ : SimpleGraph.RotationFace (Combinatorics.Grid.gridGraph α) ρ,
        SimpleGraph.rotationFaceDegree (Combinatorics.Grid.gridGraph α) ρ f₀ =
          outerPerimeter α ∧
        ∀ f ≠ f₀, SimpleGraph.rotationFaceDegree (Combinatorics.Grid.gridGraph α) ρ f = 4 := by
  obtain ⟨e, hcase⟩ := exists_perm_parity_canonical α heven
  let β := α ∘ e
  have hβpos : IsPositiveGridParam β := hα.comp e
  have hd : Nonempty (Combinatorics.Grid.gridGraph β).Dart :=
    nonempty_gridGraph_dart (by decide : 1 ≤ 3) hβpos
  have hP : outerPerimeter β = outerPerimeter α := outerPerimeter_comp α e
  have hex_rot :
      ∃ ρ₀ : Equiv.Perm (Combinatorics.Grid.gridGraph β).Dart,
        SimpleGraph.IsGraphRotation (Combinatorics.Grid.gridGraph β) ρ₀ ∧
        ∃ f₀ : SimpleGraph.RotationFace (Combinatorics.Grid.gridGraph β) ρ₀,
          SimpleGraph.rotationFaceDegree (Combinatorics.Grid.gridGraph β) ρ₀ f₀ =
            outerPerimeter β ∧
          ∀ f ≠ f₀,
            SimpleGraph.rotationFaceDegree (Combinatorics.Grid.gridGraph β) ρ₀ f = 4 := by
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | hall
    · obtain ⟨ρ₀, hρ₀, _, f₀, hf₀, hfne⟩ :=
        Combinatorics.Grid.exists_rotation_gridGraph_one_even_two_odd β h0 h1 h2 (hβpos.one_le 2)
      refine ⟨ρ₀, hρ₀, f₀, ?_, hfne⟩
      rw [hf₀, outerPerimeter_one_even h0 h1 h2]
    · obtain ⟨ρ₀, hρ₀, _, f₀, hf₀, hfne⟩ :=
        Combinatorics.Grid.exists_rotation_gridGraph_two_even_one_odd β h0 h1 h2
          (hβpos.one_le 1) (hβpos.one_le 2)
      refine ⟨ρ₀, hρ₀, f₀, ?_, hfne⟩
      rw [hf₀, outerPerimeter_two_even h0 h1 h2]
    · obtain ⟨ρ₀, hρ₀, _, f₀, hf₀, hfne⟩ :=
        Combinatorics.Grid.exists_rotation_gridGraph_all_even β hall fun i ↦ hβpos.one_le i
      refine ⟨ρ₀, hρ₀, f₀, ?_, hfne⟩
      rw [hf₀, outerPerimeter_all_even hall]
  obtain ⟨ρ₀, hρ₀, f₀, hf₀, hfne⟩ := hex_rot
  obtain ⟨ρ, hρ, _, f₀', hf₀', hfne'⟩ :=
    Combinatorics.Grid.exists_rotation_of_iso (Combinatorics.Grid.gridGraphCongr e α)
      (Combinatorics.Grid.connected_gridGraph β) (Combinatorics.Grid.connected_gridGraph α)
      hd hρ₀ f₀ (outerPerimeter β) hf₀ hfne
  exact ⟨ρ, hρ, f₀', hf₀'.trans hP, hfne'⟩

private lemma rotationGenus_rat_of_one_outer_face {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hd : Nonempty G.Dart)
    {ρ : Equiv.Perm G.Dart} (hρ : SimpleGraph.IsGraphRotation G ρ)
    (f₀ : SimpleGraph.RotationFace G ρ) (P : ℕ)
    (hf₀ : SimpleGraph.rotationFaceDegree G ρ f₀ = P)
    (hfne : ∀ f ≠ f₀, SimpleGraph.rotationFaceDegree G ρ f = 4) :
    (SimpleGraph.rotationGenus G ρ : ℚ) =
      1 / 2 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 + (P : ℚ) / 8 := by
  have heuler := SimpleGraph.euler_formula_of_isGraphRotation hconn hd hρ
  have hsum := SimpleGraph.sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  have hsplit :
      SimpleGraph.rotationFaceDegree G ρ f₀ +
          ∑ f ∈ Finset.univ.erase f₀, SimpleGraph.rotationFaceDegree G ρ f =
        2 * G.edgeFinset.card := by
    rwa [Finset.add_sum_erase Finset.univ (SimpleGraph.rotationFaceDegree G ρ) (Finset.mem_univ f₀)]
  have hrest : ∑ f ∈ Finset.univ.erase f₀, SimpleGraph.rotationFaceDegree G ρ f =
      4 * (Fintype.card (SimpleGraph.RotationFace G ρ) - 1) := by
    have hcongr : ∑ f ∈ Finset.univ.erase f₀, SimpleGraph.rotationFaceDegree G ρ f =
        ∑ _f ∈ Finset.univ.erase f₀, (4 : ℕ) :=
      Finset.sum_congr rfl fun f hf ↦ hfne f (Finset.ne_of_mem_erase hf)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hFpos : 1 ≤ Fintype.card (SimpleGraph.RotationFace G ρ) :=
    Fintype.card_pos_iff.mpr ⟨f₀⟩
  have hface : P + 4 * (Fintype.card (SimpleGraph.RotationFace G ρ) - 1) =
      2 * G.edgeFinset.card := by
    rw [← hf₀, ← hrest]
    exact hsplit
  have heulerQ : (Fintype.card V : ℚ) - (G.edgeFinset.card : ℚ) +
      (Fintype.card (SimpleGraph.RotationFace G ρ) : ℚ) =
      2 - 2 * (SimpleGraph.rotationGenus G ρ : ℚ) := by
    exact_mod_cast heuler
  have hfaceQ : (P : ℚ) + 4 * ((Fintype.card (SimpleGraph.RotationFace G ρ) : ℚ) - 1) =
      2 * (G.edgeFinset.card : ℚ) := by
    have h2 : ((P + 4 * (Fintype.card (SimpleGraph.RotationFace G ρ) - 1) : ℕ) : ℚ) =
        ((2 * G.edgeFinset.card : ℕ) : ℚ) := congrArg Nat.cast hface
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hFpos, Nat.cast_one, Nat.cast_mul] at h2
    exact h2
  linarith

/-- Repaired outer-perimeter genus corollary: whenever a positive 3-dimensional grid graph
`gridGraph α` has at least one even parameter, it admits an orientable closed 2-cell surface
embedding `Φ` whose genus equals `1 / 2 + |E| / 4 - |V| / 2 + outerPerimeter α / 8`. -/
theorem cor_perimeter_repaired (α : Fin 3 → ℕ) (hα : IsPositiveGridParam α)
    (heven : ∃ i : Fin 3, α i % 2 = 0) :
    ∃ Φ : (Combinatorics.Grid.gridGraph α).SurfaceEmbedding,
      Φ.IsOrientable ∧
        (Φ.genus : ℚ) =
          1 / 2 + ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) / 4 -
            (Fintype.card (∀ i : Fin 3, Fin (α i + 1)) : ℚ) / 2 +
            (outerPerimeter α : ℚ) / 8 := by
  classical
  let _ : Nontrivial (∀ i : Fin 3, Fin (α i + 1)) :=
    nontrivial_gridGraph_vertex (by decide : 1 ≤ 3) hα
  have hconn := Combinatorics.Grid.connected_gridGraph α
  have hd : Nonempty (Combinatorics.Grid.gridGraph α).Dart :=
    nonempty_gridGraph_dart (by decide : 1 ≤ 3) hα
  obtain ⟨ρ, hρ, f₀, hf₀, hfne⟩ := exists_rotation_outerPerimeter_face α hα heven
  let Φ₀ := hρ.toSurfaceEmbedding hconn
  refine ⟨Φ₀.reindexFace Equiv.ulift,
    (Φ₀.reindexFace_isOrientable_iff Equiv.ulift).mpr (hρ.toSurfaceEmbedding_isOrientable hconn),
    ?_⟩
  rw [Φ₀.reindexFace_genus Equiv.ulift, hρ.toSurfaceEmbedding_genus hconn]
  exact rotationGenus_rat_of_one_outer_face hconn hd hρ f₀ (outerPerimeter α) hf₀ hfne

end OuterPerimeterGenusFormula

section GeneralDimensionUpperBound

/-- General inductive genus upper bound for $k$-dimensional grid graphs (`2 ≤ k`) obtained by
peeling off the first coordinate layer (`lem:badgenusupperbound`). -/
theorem lem_badgenusupperbound {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).graphGenus ≤
      (Combinatorics.Grid.gridGraph
        (Function.update α ⟨0, by omega⟩ (α ⟨0, by omega⟩ - 1))).graphGenus +
        (Combinatorics.Grid.gridGraph
          (fun i : Fin (k - 1) ↦ α ⟨i.val + 1, by omega⟩)).graphGenus +
        (∏ i : Fin (k - 1), (α ⟨i.val + 1, by omega⟩ + 1)) - 1 := by
  let β : Fin (k - 1) → ℕ := fun i ↦ α ⟨i.val + 1, by omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let n : ℕ := α i₀
  have hn : 1 ≤ n := hα.one_le i₀
  let e : Fin ((k - 1) + 1) ≃ Fin k :=
    { toFun := fun i ↦ if h : i.val < k - 1 then ⟨i.val + 1, by omega⟩ else i₀
      invFun := fun j ↦ if h : j.val = 0 then Fin.last (k - 1) else ⟨j.val - 1, by omega⟩
      left_inv := fun i ↦ i.lastCases
        (by simp [i₀])
        (fun j ↦ Fin.ext (by simp))
      right_inv := fun j ↦ Fin.ext (by
        dsimp only
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte, Fin.val_last, lt_self_iff_false, i₀]
        · have hlt : j.val - 1 < k - 1 := by omega
          simp only [hj, ↓reduceDIte, hlt]
          omega) }
  have he_snoc : Fin.snoc β n = α ∘ e := by
    funext i
    refine i.lastCases ?_ fun j ↦ ?_
    · simp [e, n]
    · simp [e, β]
  have he_snoc_pred : Fin.snoc β (n - 1) = Function.update α i₀ (n - 1) ∘ e := by
    funext i
    refine i.lastCases ?_ fun j ↦ ?_
    · simp [e]
    · have hne : (⟨j.val + 1, by omega⟩ : Fin k) ≠ i₀ := by
        simp [i₀, Fin.ext_iff]
      simp [e, hne, β]
  have hsnoc := Combinatorics.Grid.graphGenus_gridGraph_snoc_le β n hn
  rw [he_snoc, (Combinatorics.Grid.gridGraphCongr e α).graphGenus_eq, he_snoc_pred,
    (Combinatorics.Grid.gridGraphCongr e (Function.update α i₀ (n - 1))).graphGenus_eq]
    at hsnoc
  exact hsnoc

/-- Completeness case `k = 1` of `lem_badgenusupperbound`: `0 ≤ 0 + 0 + 1 - 1`. -/
theorem lem_badgenusupperbound_k_eq_one (α : Fin 1 → ℕ) (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).graphGenus ≤
      (Combinatorics.Grid.gridGraph (Function.update α 0 (α 0 - 1))).graphGenus +
        (Combinatorics.Grid.gridGraph (Fin.tail α)).graphGenus +
        (∏ i : Fin 0, (Fin.tail α i + 1)) - 1 := by
  have he : Fin.snoc (Fin.tail α) (α 0) = α := by
    funext i
    refine i.lastCases ?_ fun j ↦ Fin.elim0 j
    rw [Fin.snoc_last]
    rfl
  have he_pred : Fin.snoc (Fin.tail α) (α 0 - 1) = Function.update α 0 (α 0 - 1) := by
    funext i
    refine i.lastCases ?_ fun j ↦ Fin.elim0 j
    rw [Fin.snoc_last]
    exact (Function.update_self (0 : Fin 1) (α 0 - 1) α).symm
  have hsnoc := Combinatorics.Grid.graphGenus_gridGraph_snoc_le (Fin.tail α) (α 0) (hα.one_le 0)
  rwa [he, he_pred] at hsnoc

end GeneralDimensionUpperBound

end Papers.arxiv_2104_12270
